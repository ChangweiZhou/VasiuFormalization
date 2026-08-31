#!/usr/bin/env bash

set -euo pipefail

ROOT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
RUNNER="$ROOT_DIR/scripts/run_vasiu_target_m.sh"
TEST_ROOT="$(mktemp -d "${TMPDIR:-/tmp}/vasiu-runner-test.XXXXXX")"
FAKE_CODEX="$TEST_ROOT/fake-codex"
DAEMON_SCREEN_NAME="vasiu-target-m-daemon-test-$$"

cleanup() {
  local pid_file candidate_pid

  screen -S "$DAEMON_SCREEN_NAME" -X quit >/dev/null 2>&1 || true
  for pid_file in "$TEST_ROOT"/*.pid; do
    [[ -f "$pid_file" ]] || continue
    candidate_pid="$(cat "$pid_file" 2>/dev/null || true)"
    if [[ "$candidate_pid" =~ ^[0-9]+$ ]]; then
      kill -KILL "$candidate_pid" 2>/dev/null || true
    fi
  done
  rm -rf "$TEST_ROOT"
}
trap cleanup EXIT

cat > "$FAKE_CODEX" <<'EOF'
#!/usr/bin/env bash

set -u

if [[ "${1:-}" == "--version" ]]; then
  printf 'codex-cli fake-test\n'
  exit 0
fi

prompt_seen=0
probe_workflow_seen=0
prompt_argument=''
workspace_write_seen=0
private_tmp_seen=0
approval_never_seen=0
model_seen=0
high_seen=0
ephemeral_seen=0
expect_sandbox_value=0
expect_add_dir_value=0
expect_model_value=0
for argument in "$@"; do
  if ((expect_sandbox_value == 1)); then
    [[ "$argument" == workspace-write ]] && workspace_write_seen=1
    expect_sandbox_value=0
  fi
  if ((expect_add_dir_value == 1)); then
    [[ "$argument" == /private/tmp ]] && private_tmp_seen=1
    expect_add_dir_value=0
  fi
  if ((expect_model_value == 1)); then
    [[ "$argument" == gpt-5.6-sol ]] && model_seen=1
    expect_model_value=0
  fi
  case "$argument" in
    --sandbox)
      expect_sandbox_value=1
      ;;
    --add-dir)
      expect_add_dir_value=1
      ;;
    --model)
      expect_model_value=1
      ;;
    --ephemeral)
      ephemeral_seen=1
      ;;
    'approval_policy="never"')
      approval_never_seen=1
      ;;
    'model_reasoning_effort="high"')
      high_seen=1
      ;;
    'Continue the Vasiu/Moonen formalization'*)
      prompt_seen=1
      prompt_argument="$argument"
      if [[ "$argument" == *'Never target /private/tmp with apply_patch'* &&
            "$argument" == *'.codex-runs/probes'* ]]; then
        probe_workflow_seen=1
      fi
      ;;
  esac
done
if ((workspace_write_seen == 0 || private_tmp_seen == 0 || approval_never_seen == 0 ||
      model_seen == 0 || high_seen == 0 || ephemeral_seen == 0)); then
  printf 'error: unattended runner ephemeral/model/sandbox/scratch/approval contract is incomplete\n' >&2
  exit 2
fi
if ((prompt_seen == 1 && probe_workflow_seen == 0)); then
  printf 'error: unattended runner probe-edit workflow is incomplete\n' >&2
  exit 2
fi
if ((prompt_seen == 0)); then
  if [[ -n "${VASIU_FAKE_PREFLIGHT_LOG:-}" ]]; then
    printf 'preflight\n' >> "$VASIU_FAKE_PREFLIGHT_LOG"
  fi
  if [[ "${VASIU_FAKE_MODE:-success}" == preflight-failure ]]; then
    printf "error: the argument '--bad-flag' cannot be used with '--sandbox'\n" >&2
    exit 2
  fi
  printf 'Reading prompt from stdin...\n' >&2
  printf 'No prompt provided via stdin.\n' >&2
  exit 1
fi
if [[ -n "${VASIU_FAKE_PROMPT_LOG:-}" ]]; then
  printf '%s\n---\n' "$prompt_argument" >> "$VASIU_FAKE_PROMPT_LOG"
fi

case "${VASIU_FAKE_MODE:-success}" in
  success)
    printf '{"type":"thread.started"}\n'
    printf '{"type":"turn.completed"}\n'
    exit 0
    ;;
  failure)
    printf '{"type":"turn.failed"}\n'
    exit 7
    ;;
  usage)
    printf 'error: invalid Codex CLI argument combination\n' >&2
    exit 2
    ;;
  progress-then-usage)
    if [[ ! -e "$VASIU_FAKE_PROGRESS_MARKER" ]]; then
      printf '\n-- focused mathematical source checkpoint\n' \
        >> "$VASIU_FAKE_PROGRESS_FILE"
      : > "$VASIU_FAKE_PROGRESS_MARKER"
      printf '{"type":"thread.started"}\n'
      printf '{"type":"turn.completed"}\n'
      exit 0
    fi
    printf 'error: invalid Codex CLI argument combination\n' >&2
    exit 2
    ;;
  temporary-failure-then-usage)
    if [[ ! -e "$VASIU_FAKE_TEMPFAIL_MARKER" ]]; then
      : > "$VASIU_FAKE_TEMPFAIL_MARKER"
      printf '{"type":"turn.failed"}\n'
      exit 75
    fi
    printf 'error: invalid Codex CLI argument combination\n' >&2
    exit 2
    ;;
  active)
    printf '{"type":"thread.started"}\n'
    sleep 1
    printf '{"type":"item.completed"}\n'
    sleep 1
    printf '{"type":"turn.completed"}\n'
    exit 0
    ;;
  large-event)
    printf '{"type":"item.completed","item":{"type":"command_execution","aggregated_output":"'
    awk 'BEGIN { for (i = 0; i < 12000; i++) printf "x" }'
    printf '","exit_code":0,"status":"completed"}}\n'
    printf '{"type":"turn.completed"}\n'
    exit 0
    ;;
  silent)
    trap '' TERM HUP
    printf '%s\n' "$$" > "$VASIU_FAKE_PARENT_PID_FILE"
    sleep 300 &
    printf '%s\n' "$!" > "$VASIU_FAKE_CHILD_PID_FILE"
    while :; do
      sleep 300
    done
    ;;
  *)
    exit 64
    ;;
esac
EOF
chmod +x "$FAKE_CODEX"

run_case() {
  local name="$1"
  local expected_status="$2"
  local idle_timeout="$3"
  local state_dir="$TEST_ROOT/state-$name"
  local output_file="$TEST_ROOT/$name.output"
  local actual_status

  mkdir -p "$state_dir"
  set +e
  VASIU_CODEX_BIN="$FAKE_CODEX" \
  VASIU_FAKE_MODE="$name" \
  VASIU_FAKE_PARENT_PID_FILE="$TEST_ROOT/$name-parent.pid" \
  VASIU_FAKE_CHILD_PID_FILE="$TEST_ROOT/$name-child.pid" \
  VASIU_RUNNER_STATE_DIR="$state_dir" \
  VASIU_RUNNER_IDLE_TIMEOUT_SECONDS="$idle_timeout" \
  VASIU_RUNNER_HARD_TIMEOUT_SECONDS=15 \
  VASIU_RUNNER_WATCHDOG_POLL_SECONDS=1 \
  VASIU_RUNNER_TERMINATION_GRACE_SECONDS=1 \
  VASIU_RUNNER_LOG_MAX_BYTES=1048576 \
    /bin/bash "$RUNNER" --worker-once > "$output_file" 2>&1
  actual_status=$?
  set -e

  if [[ "$actual_status" != "$expected_status" ]]; then
    printf 'FAIL %s: expected status %s, got %s\n' \
      "$name" "$expected_status" "$actual_status" >&2
    sed -n '1,160p' "$output_file" >&2
    return 1
  fi
  if find "$state_dir" -type d -name 'vasiu-target-m-cycle.*' -print -quit | grep -q .; then
    printf 'FAIL %s: cycle runtime directory was not removed\n' "$name" >&2
    return 1
  fi
  printf 'PASS %s (status %s)\n' "$name" "$actual_status"
}

run_public_once_case() {
  local state_dir="$TEST_ROOT/state-public-once"
  local output_file="$TEST_ROOT/public-once.output"

  mkdir -p "$state_dir"
  VASIU_CODEX_BIN="$FAKE_CODEX" \
  VASIU_FAKE_MODE=success \
  VASIU_RUNNER_STATE_DIR="$state_dir" \
  VASIU_RUNNER_SCREEN_NAME="vasiu-target-m-test-$$" \
  VASIU_RUNNER_IDLE_TIMEOUT_SECONDS=3 \
  VASIU_RUNNER_HARD_TIMEOUT_SECONDS=15 \
  VASIU_RUNNER_WATCHDOG_POLL_SECONDS=1 \
  VASIU_RUNNER_TERMINATION_GRACE_SECONDS=1 \
    /bin/bash "$RUNNER" --once > "$output_file" 2>&1
  grep -q 'One-shot cycle finished successfully' "$output_file"
  printf 'PASS public-once (no recursive caffeinate)\n'
}

run_bounded_context_case() {
  local state_dir="$TEST_ROOT/state-bounded-context"
  local task_state_file="$TEST_ROOT/bounded-TASK_STATE.md"
  local context_file="$state_dir/current-context.md"
  local prompt_log="$TEST_ROOT/bounded-context.prompt"
  local output_file="$TEST_ROOT/bounded-context.output"
  local line_number

  mkdir -p "$state_dir"
  {
    printf '# Persistent Task State\n\n'
    printf '**Updated:** fixture\n\n'
    printf '**Authoritative roadmap:** fixture\n\n'
    printf '## Current checkpoint (fixture)\n'
    for line_number in $(seq 1 80); do
      printf 'checkpoint-%s\n' "$line_number"
    done
    printf '## Historical cycle\nold-history-must-not-load\n'
  } > "$task_state_file"

  VASIU_CODEX_BIN="$FAKE_CODEX" \
  VASIU_FAKE_MODE=success \
  VASIU_FAKE_PROMPT_LOG="$prompt_log" \
  VASIU_RUNNER_STATE_DIR="$state_dir" \
  VASIU_RUNNER_TASK_STATE_FILE="$task_state_file" \
  VASIU_RUNNER_CONTEXT_FILE="$context_file" \
  VASIU_RUNNER_CONTEXT_MAX_LINES=20 \
  VASIU_RUNNER_IDLE_TIMEOUT_SECONDS=3 \
  VASIU_RUNNER_HARD_TIMEOUT_SECONDS=15 \
  VASIU_RUNNER_WATCHDOG_POLL_SECONDS=1 \
  VASIU_RUNNER_TERMINATION_GRACE_SECONDS=1 \
    /bin/bash "$RUNNER" --once > "$output_file" 2>&1

  grep -q 'Runner omitted' "$context_file"
  grep -q '^checkpoint-80$' "$context_file"
  if grep -q '^checkpoint-1$' "$context_file" || \
      grep -q 'old-history-must-not-load' "$context_file"; then
    printf 'FAIL bounded-context: historical checkpoint content leaked into handoff\n' >&2
    return 1
  fi
  grep -Fq "$context_file" "$prompt_log"
  printf 'PASS bounded-current-state-handoff\n'
}

run_event_truncation_case() {
  local state_dir="$TEST_ROOT/state-event-truncation"
  local output_file="$TEST_ROOT/event-truncation.output"
  local log_file="$state_dir/vasiu-target-m-runner.log"
  local log_bytes

  mkdir -p "$state_dir"
  VASIU_CODEX_BIN="$FAKE_CODEX" \
  VASIU_FAKE_MODE=large-event \
  VASIU_RUNNER_STATE_DIR="$state_dir" \
  VASIU_RUNNER_EVENT_MAX_CHARS=1024 \
  VASIU_RUNNER_IDLE_TIMEOUT_SECONDS=10 \
  VASIU_RUNNER_HARD_TIMEOUT_SECONDS=30 \
  VASIU_RUNNER_WATCHDOG_POLL_SECONDS=1 \
  VASIU_RUNNER_TERMINATION_GRACE_SECONDS=1 \
    /bin/bash "$RUNNER" --worker-once > "$output_file" 2>&1

  grep -q 'runner event truncated; original=' "$log_file"
  grep -q '"exit_code":0,"status":"completed"' "$log_file"
  log_bytes="$(wc -c < "$log_file" | tr -d '[:space:]')"
  if ((log_bytes >= 5000)); then
    printf 'FAIL event-truncation: compact log is still %s bytes\n' "$log_bytes" >&2
    return 1
  fi
  printf 'PASS oversized-JSON-events-are-compacted\n'
}

run_preflight_failure_case() {
  local state_dir="$TEST_ROOT/state-preflight-failure"
  local output_file="$TEST_ROOT/preflight-failure.output"
  local actual_status

  mkdir -p "$state_dir"
  set +e
  VASIU_CODEX_BIN="$FAKE_CODEX" \
  VASIU_FAKE_MODE=preflight-failure \
  VASIU_RUNNER_STATE_DIR="$state_dir" \
    /bin/bash "$RUNNER" --check > "$output_file" 2>&1
  actual_status=$?
  set -e
  if [[ "$actual_status" != 78 ]]; then
    printf 'FAIL preflight-failure: expected 78, got %s\n' "$actual_status" >&2
    return 1
  fi
  grep -q 'runner preflight failed' "$output_file"
  if [[ -d "$state_dir/vasiu-target-m-runner.lock" ]]; then
    printf 'FAIL preflight-failure: preflight created a runner lock\n' >&2
    return 1
  fi
  printf 'PASS preflight-failure-is-nonretryable\n'
}

run_nonretryable_supervisor_case() {
  local state_dir="$TEST_ROOT/state-nonretryable-supervisor"
  local output_file="$TEST_ROOT/nonretryable-supervisor.output"
  local actual_status

  mkdir -p "$state_dir"
  set +e
  VASIU_CODEX_BIN="$FAKE_CODEX" \
  VASIU_FAKE_MODE=usage \
  VASIU_RUNNER_STATE_DIR="$state_dir" \
  VASIU_RUNNER_SCREEN_NAME="vasiu-target-m-test-$$" \
  VASIU_RUNNER_IDLE_TIMEOUT_SECONDS=3 \
  VASIU_RUNNER_HARD_TIMEOUT_SECONDS=15 \
  VASIU_RUNNER_WATCHDOG_POLL_SECONDS=1 \
  VASIU_RUNNER_TERMINATION_GRACE_SECONDS=1 \
  VASIU_RUNNER_FAILURE_RETRY_SECONDS=0 \
    /bin/bash "$RUNNER" --supervisor > "$output_file" 2>&1
  actual_status=$?
  set -e
  if [[ "$actual_status" != 78 ]]; then
    printf 'FAIL nonretryable-supervisor: expected 78, got %s\n' \
      "$actual_status" >&2
    return 1
  fi
  grep -q 'Non-retryable Codex CLI usage error' "$output_file"
  grep -q 'supervisor is stopping' "$output_file"
  if [[ -d "$state_dir/vasiu-target-m-runner.lock" ]]; then
    printf 'FAIL nonretryable-supervisor: supervisor left a lock\n' >&2
    return 1
  fi
  printf 'PASS nonretryable-usage-stops-supervisor\n'
}

run_mathematical_stall_case() {
  local state_dir="$TEST_ROOT/state-mathematical-stall"
  local progress_root="$TEST_ROOT/progress-mathematical-stall"
  local output_file="$TEST_ROOT/mathematical-stall.output"
  local prompt_log="$TEST_ROOT/mathematical-stall.prompts"
  local preflight_log="$TEST_ROOT/mathematical-stall.preflights"
  local actual_status cycle_count preflight_count

  mkdir -p "$state_dir" "$progress_root"
  printf 'theorem seed : True := True.intro\n' > "$progress_root/Seed.lean"
  set +e
  VASIU_CODEX_BIN="$FAKE_CODEX" \
  VASIU_FAKE_MODE=success \
  VASIU_FAKE_PROMPT_LOG="$prompt_log" \
  VASIU_FAKE_PREFLIGHT_LOG="$preflight_log" \
  VASIU_RUNNER_STATE_DIR="$state_dir" \
  VASIU_RUNNER_PROGRESS_ROOT="$progress_root" \
  VASIU_RUNNER_MAX_NO_PROGRESS_CYCLES=2 \
  VASIU_RUNNER_IDLE_TIMEOUT_SECONDS=3 \
  VASIU_RUNNER_HARD_TIMEOUT_SECONDS=15 \
  VASIU_RUNNER_WATCHDOG_POLL_SECONDS=1 \
  VASIU_RUNNER_TERMINATION_GRACE_SECONDS=1 \
  VASIU_RUNNER_FAILURE_RETRY_SECONDS=0 \
    /bin/bash "$RUNNER" --supervisor > "$output_file" 2>&1
  actual_status=$?
  set -e

  if [[ "$actual_status" != 79 ]]; then
    printf 'FAIL mathematical-stall: expected 79, got %s\n' \
      "$actual_status" >&2
    sed -n '1,200p' "$output_file" >&2
    return 1
  fi
  grep -q 'without a RequestProject Lean source delta (1/2)' "$output_file"
  grep -q 'Mathematical stall: 2/2' "$output_file"
  grep -q 'supervisor is stopping' "$output_file"
  grep -q 'MANDATORY STALL-RECOVERY MODE' "$prompt_log"
  grep -q 'Current Lean source outranks every status file' "$prompt_log"
  grep -q 'BOUNDED RUNNER HANDOFF FOR THIS CYCLE' "$prompt_log"
  if grep -q 'Read MATH_FIRST_DIRECTIVE.md if present, AGENTS.md, PROJECT_STATUS.md' \
      "$prompt_log"; then
    printf 'FAIL mathematical-stall: prompt still mandates wholesale state reads\n' >&2
    return 1
  fi
  if grep -q 'The exact closure currently has' "$prompt_log"; then
    printf 'FAIL mathematical-stall: prompt retained a hard-coded frontier\n' >&2
    return 1
  fi
  cycle_count="$(grep -c '^Continue the Vasiu/Moonen formalization' "$prompt_log")"
  if [[ "$cycle_count" != 2 ]]; then
    printf 'FAIL mathematical-stall: expected 2 cycles, got %s\n' \
      "$cycle_count" >&2
    return 1
  fi
  preflight_count="$(wc -l < "$preflight_log" | tr -d '[:space:]')"
  if [[ "$preflight_count" != 1 ]]; then
    printf 'FAIL mathematical-stall: expected one cached preflight, got %s\n' \
      "$preflight_count" >&2
    return 1
  fi
  if [[ -d "$state_dir/vasiu-target-m-runner.lock" ]]; then
    printf 'FAIL mathematical-stall: supervisor left a lock\n' >&2
    return 1
  fi
  printf 'PASS repeated-source-neutral-cycles-stop (status 79)\n'
}

run_progress_reset_case() {
  local state_dir="$TEST_ROOT/state-progress-reset"
  local progress_root="$TEST_ROOT/progress-reset"
  local progress_file="$progress_root/Progress.lean"
  local progress_marker="$TEST_ROOT/progress-reset.marker"
  local output_file="$TEST_ROOT/progress-reset.output"
  local actual_status

  mkdir -p "$state_dir" "$progress_root"
  printf 'theorem seed : True := True.intro\n' > "$progress_file"
  set +e
  VASIU_CODEX_BIN="$FAKE_CODEX" \
  VASIU_FAKE_MODE=progress-then-usage \
  VASIU_FAKE_PROGRESS_FILE="$progress_file" \
  VASIU_FAKE_PROGRESS_MARKER="$progress_marker" \
  VASIU_RUNNER_STATE_DIR="$state_dir" \
  VASIU_RUNNER_PROGRESS_ROOT="$progress_root" \
  VASIU_RUNNER_MAX_NO_PROGRESS_CYCLES=2 \
  VASIU_RUNNER_IDLE_TIMEOUT_SECONDS=3 \
  VASIU_RUNNER_HARD_TIMEOUT_SECONDS=15 \
  VASIU_RUNNER_WATCHDOG_POLL_SECONDS=1 \
  VASIU_RUNNER_TERMINATION_GRACE_SECONDS=1 \
  VASIU_RUNNER_FAILURE_RETRY_SECONDS=0 \
    /bin/bash "$RUNNER" --supervisor > "$output_file" 2>&1
  actual_status=$?
  set -e

  if [[ "$actual_status" != 78 ]]; then
    printf 'FAIL progress-reset: expected terminal fixture status 78, got %s\n' \
      "$actual_status" >&2
    sed -n '1,200p' "$output_file" >&2
    return 1
  fi
  grep -q 'RequestProject Lean source delta; mathematical no-progress streak reset' \
    "$output_file"
  if grep -q 'Mathematical stall:' "$output_file"; then
    printf 'FAIL progress-reset: a source delta was counted as a stall\n' >&2
    return 1
  fi
  grep -q 'focused mathematical source checkpoint' "$progress_file"
  if [[ -d "$state_dir/vasiu-target-m-runner.lock" ]]; then
    printf 'FAIL progress-reset: supervisor left a lock\n' >&2
    return 1
  fi
  printf 'PASS Lean-source-delta-resets-stall-counter\n'
}

run_reserved_status_collision_case() {
  local state_dir="$TEST_ROOT/state-reserved-status"
  local output_file="$TEST_ROOT/reserved-status.output"
  local marker="$TEST_ROOT/reserved-status.marker"
  local actual_status

  mkdir -p "$state_dir"
  set +e
  VASIU_CODEX_BIN="$FAKE_CODEX" \
  VASIU_FAKE_MODE=temporary-failure-then-usage \
  VASIU_FAKE_TEMPFAIL_MARKER="$marker" \
  VASIU_RUNNER_STATE_DIR="$state_dir" \
  VASIU_RUNNER_IDLE_TIMEOUT_SECONDS=3 \
  VASIU_RUNNER_HARD_TIMEOUT_SECONDS=15 \
  VASIU_RUNNER_WATCHDOG_POLL_SECONDS=1 \
  VASIU_RUNNER_TERMINATION_GRACE_SECONDS=1 \
  VASIU_RUNNER_FAILURE_RETRY_SECONDS=0 \
    /bin/bash "$RUNNER" --supervisor > "$output_file" 2>&1
  actual_status=$?
  set -e

  if [[ "$actual_status" != 78 ]]; then
    printf 'FAIL reserved-status: expected terminal fixture status 78, got %s\n' \
      "$actual_status" >&2
    sed -n '1,200p' "$output_file" >&2
    return 1
  fi
  grep -q 'Retrying after failure in 0 seconds (exit status 75)' "$output_file"
  if grep -q 'mandatory mathematical stall recovery' "$output_file"; then
    printf 'FAIL reserved-status: Codex exit 75 was treated as runner recovery\n' >&2
    return 1
  fi
  if [[ -d "$state_dir/vasiu-target-m-runner.lock" ]]; then
    printf 'FAIL reserved-status: supervisor left a lock\n' >&2
    return 1
  fi
  printf 'PASS Codex-status-75-does-not-collide-with-recovery\n'
}

run_telemetry_status_case() {
  local state_dir="$TEST_ROOT/state-telemetry-status"
  local lock_dir="$state_dir/vasiu-target-m-runner.lock"
  local status_output="$TEST_ROOT/telemetry.status"
  local stop_output="$TEST_ROOT/telemetry.stop"
  local stop_status

  mkdir -p "$lock_dir"
  printf '999999\n' > "$lock_dir/pid"
  printf '999998\n' > "$lock_dir/worker_pid"
  printf '999997\n' > "$lock_dir/cycle_pid"
  printf 'supervisor-v3\n' > "$lock_dir/mode"
  printf 'codex-cli telemetry-test\n' > "$lock_dir/codex_version"
  date +%s > "$lock_dir/started_epoch"

  VASIU_CODEX_BIN="$FAKE_CODEX" \
  VASIU_RUNNER_STATE_DIR="$state_dir" \
  VASIU_RUNNER_SCREEN_NAME="vasiu-target-m-telemetry-test-$$" \
    /bin/bash "$RUNNER" --status > "$status_output"
  grep -q 'runner=active-telemetry' "$status_output"
  grep -q 'worker=unverified:999998' "$status_output"
  grep -q 'cycle=unverified:999997' "$status_output"
  grep -q 'screen=unknown' "$status_output"

  date +%s > "$lock_dir/last_activity_epoch"
  set +e
  VASIU_CODEX_BIN="$FAKE_CODEX" \
  VASIU_RUNNER_STATE_DIR="$state_dir" \
  VASIU_RUNNER_SCREEN_NAME="vasiu-target-m-telemetry-test-$$" \
    /bin/bash "$RUNNER" --stop > "$stop_output" 2>&1
  stop_status=$?
  set -e
  if [[ "$stop_status" != 1 ]]; then
    printf 'FAIL telemetry-status: expected protected stop status 1, got %s\n' \
      "$stop_status" >&2
    return 1
  fi
  grep -q 'runner telemetry is active' "$stop_output"
  [[ -d "$lock_dir" ]] || {
    printf 'FAIL telemetry-status: protected stop removed the live lock\n' >&2
    return 1
  }
  printf 'PASS telemetry-status-protects-live-lock\n'
}

run_daemon_case() {
  local state_dir="$TEST_ROOT/state-daemon"
  local daemon_output="$TEST_ROOT/daemon.output"
  local status_output="$TEST_ROOT/daemon.status"
  local stop_output="$TEST_ROOT/daemon.stop"

  mkdir -p "$state_dir"
  env \
    VASIU_CODEX_BIN="$FAKE_CODEX" \
    VASIU_FAKE_MODE=active \
    VASIU_RUNNER_STATE_DIR="$state_dir" \
    VASIU_RUNNER_SCREEN_NAME="$DAEMON_SCREEN_NAME" \
    VASIU_RUNNER_IDLE_TIMEOUT_SECONDS=3 \
    VASIU_RUNNER_HARD_TIMEOUT_SECONDS=15 \
    VASIU_RUNNER_WATCHDOG_POLL_SECONDS=1 \
    VASIU_RUNNER_TERMINATION_GRACE_SECONDS=1 \
    VASIU_RUNNER_FAILURE_RETRY_SECONDS=1 \
      /bin/bash "$RUNNER" --daemon > "$daemon_output" 2>&1
  grep -q 'runner=active' "$daemon_output"

  env \
    VASIU_CODEX_BIN="$FAKE_CODEX" \
    VASIU_RUNNER_STATE_DIR="$state_dir" \
    VASIU_RUNNER_SCREEN_NAME="$DAEMON_SCREEN_NAME" \
    VASIU_RUNNER_IDLE_TIMEOUT_SECONDS=3 \
    VASIU_RUNNER_HARD_TIMEOUT_SECONDS=15 \
    VASIU_RUNNER_WATCHDOG_POLL_SECONDS=1 \
    VASIU_RUNNER_TERMINATION_GRACE_SECONDS=1 \
      /bin/bash "$RUNNER" --status > "$status_output"
  grep -q 'runner=active' "$status_output"

  env \
    VASIU_CODEX_BIN="$FAKE_CODEX" \
    VASIU_RUNNER_STATE_DIR="$state_dir" \
    VASIU_RUNNER_SCREEN_NAME="$DAEMON_SCREEN_NAME" \
    VASIU_RUNNER_IDLE_TIMEOUT_SECONDS=3 \
    VASIU_RUNNER_HARD_TIMEOUT_SECONDS=15 \
    VASIU_RUNNER_WATCHDOG_POLL_SECONDS=1 \
    VASIU_RUNNER_TERMINATION_GRACE_SECONDS=1 \
      /bin/bash "$RUNNER" --stop > "$stop_output" 2>&1
  if [[ -d "$state_dir/vasiu-target-m-runner.lock" ]]; then
    printf 'FAIL daemon: stop left the detached runner lock\n' >&2
    return 1
  fi
  printf 'PASS daemon-screen-start-status-stop\n'
}

run_supervisor_case() {
  local state_dir="$TEST_ROOT/state-supervisor"
  local output_file="$TEST_ROOT/supervisor.output"
  local status_output="$TEST_ROOT/supervisor.status"
  local supervisor_pid deadline

  mkdir -p "$state_dir"
  env \
    VASIU_CODEX_BIN="$FAKE_CODEX" \
    VASIU_FAKE_MODE=silent \
    VASIU_FAKE_PARENT_PID_FILE="$TEST_ROOT/supervisor-parent.pid" \
    VASIU_FAKE_CHILD_PID_FILE="$TEST_ROOT/supervisor-child.pid" \
    VASIU_RUNNER_STATE_DIR="$state_dir" \
    VASIU_RUNNER_SCREEN_NAME="vasiu-target-m-test-$$" \
    VASIU_RUNNER_IDLE_TIMEOUT_SECONDS=2 \
    VASIU_RUNNER_HARD_TIMEOUT_SECONDS=15 \
    VASIU_RUNNER_WATCHDOG_POLL_SECONDS=1 \
    VASIU_RUNNER_TERMINATION_GRACE_SECONDS=1 \
    VASIU_RUNNER_FAILURE_RETRY_SECONDS=1 \
    /bin/bash "$RUNNER" --supervisor > "$output_file" 2>&1 &
  supervisor_pid=$!
  printf '%s\n' "$supervisor_pid" > "$TEST_ROOT/supervisor.pid"

  deadline=$(($(date +%s) + 10))
  until grep -q 'Retrying after failure' "$output_file" 2>/dev/null &&
      grep -q 'Reloading the worker script before the next cycle' \
        "$output_file" 2>/dev/null; do
    if ! kill -0 "$supervisor_pid" 2>/dev/null; then
      printf 'FAIL supervisor: exited before watchdog retry\n' >&2
      sed -n '1,200p' "$output_file" >&2
      return 1
    fi
    if (($(date +%s) >= deadline)); then
      printf 'FAIL supervisor: watchdog retry was not observed in 10s\n' >&2
      return 1
    fi
    sleep 1
  done

  env \
    VASIU_CODEX_BIN="$FAKE_CODEX" \
    VASIU_RUNNER_STATE_DIR="$state_dir" \
    VASIU_RUNNER_SCREEN_NAME="vasiu-target-m-test-$$" \
    VASIU_RUNNER_IDLE_TIMEOUT_SECONDS=2 \
    VASIU_RUNNER_HARD_TIMEOUT_SECONDS=15 \
    VASIU_RUNNER_WATCHDOG_POLL_SECONDS=1 \
    VASIU_RUNNER_TERMINATION_GRACE_SECONDS=1 \
    /bin/bash "$RUNNER" --status > "$status_output"
  grep -q 'runner=active' "$status_output"
  grep -q 'codex=codex-cli fake-test' "$status_output"

  env \
    VASIU_CODEX_BIN="$FAKE_CODEX" \
    VASIU_RUNNER_STATE_DIR="$state_dir" \
    VASIU_RUNNER_SCREEN_NAME="vasiu-target-m-test-$$" \
    VASIU_RUNNER_IDLE_TIMEOUT_SECONDS=2 \
    VASIU_RUNNER_HARD_TIMEOUT_SECONDS=15 \
    VASIU_RUNNER_WATCHDOG_POLL_SECONDS=1 \
    VASIU_RUNNER_TERMINATION_GRACE_SECONDS=1 \
    /bin/bash "$RUNNER" --stop >> "$output_file" 2>&1
  wait "$supervisor_pid" 2>/dev/null || true
  if [[ -d "$state_dir/vasiu-target-m-runner.lock" ]]; then
    printf 'FAIL supervisor: stop left a runner lock\n' >&2
    return 1
  fi
  printf 'PASS supervisor-watchdog-status-stop\n'
}

assert_pid_stopped() {
  local label="$1"
  local pid_file="$2"
  local candidate_pid

  [[ -r "$pid_file" ]] || {
    printf 'FAIL %s: missing PID fixture %s\n' "$label" "$pid_file" >&2
    return 1
  }
  candidate_pid="$(cat "$pid_file")"
  if kill -0 "$candidate_pid" 2>/dev/null; then
    printf 'FAIL %s: PID %s survived watchdog termination\n' \
      "$label" "$candidate_pid" >&2
    return 1
  fi
}

run_case success 0 3
run_case failure 7 3
run_case active 0 3
run_case silent 124 2
grep -q 'Watchdog: no Codex event' "$TEST_ROOT/silent.output"
assert_pid_stopped silent-parent "$TEST_ROOT/silent-parent.pid"
assert_pid_stopped silent-child "$TEST_ROOT/silent-child.pid"
run_public_once_case
run_bounded_context_case
run_event_truncation_case
run_preflight_failure_case
run_nonretryable_supervisor_case
run_mathematical_stall_case
run_progress_reset_case
run_reserved_status_collision_case
run_telemetry_status_case
run_daemon_case
run_supervisor_case

printf 'All focused Vasiu runner tests passed.\n'
