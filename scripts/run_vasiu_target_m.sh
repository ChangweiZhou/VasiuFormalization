#!/usr/bin/env bash

set -euo pipefail

ROOT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
SCRIPT_PATH="$ROOT_DIR/scripts/run_vasiu_target_m.sh"
STATE_DIR="${VASIU_RUNNER_STATE_DIR:-$ROOT_DIR/.codex-runs}"
LOCK_DIR="$STATE_DIR/vasiu-target-m-runner.lock"
LOG_FILE="${VASIU_RUNNER_LOG_FILE:-$STATE_DIR/vasiu-target-m-runner.log}"
CONSOLE_LOG_FILE="${VASIU_RUNNER_CONSOLE_LOG_FILE:-$STATE_DIR/vasiu-target-m-runner.console.log}"
SCREEN_NAME="${VASIU_RUNNER_SCREEN_NAME:-vasiu-target-m}"
DEFAULT_INTERVAL_SECONDS=0
DEFAULT_FAILURE_RETRY_SECONDS=15
DEFAULT_IDLE_TIMEOUT_SECONDS=540
DEFAULT_HARD_TIMEOUT_SECONDS=14400
DEFAULT_WATCHDOG_POLL_SECONDS=5
DEFAULT_TERMINATION_GRACE_SECONDS=10
DEFAULT_LOG_MAX_BYTES=52428800
CONFIG_ERROR_STATUS=78
INTERVAL_SECONDS="${VASIU_RUNNER_INTERVAL_SECONDS:-$DEFAULT_INTERVAL_SECONDS}"
FAILURE_RETRY_SECONDS="${VASIU_RUNNER_FAILURE_RETRY_SECONDS:-$DEFAULT_FAILURE_RETRY_SECONDS}"
IDLE_TIMEOUT_SECONDS="${VASIU_RUNNER_IDLE_TIMEOUT_SECONDS:-$DEFAULT_IDLE_TIMEOUT_SECONDS}"
HARD_TIMEOUT_SECONDS="${VASIU_RUNNER_HARD_TIMEOUT_SECONDS:-$DEFAULT_HARD_TIMEOUT_SECONDS}"
WATCHDOG_POLL_SECONDS="${VASIU_RUNNER_WATCHDOG_POLL_SECONDS:-$DEFAULT_WATCHDOG_POLL_SECONDS}"
TERMINATION_GRACE_SECONDS="${VASIU_RUNNER_TERMINATION_GRACE_SECONDS:-$DEFAULT_TERMINATION_GRACE_SECONDS}"
LOG_MAX_BYTES="${VASIU_RUNNER_LOG_MAX_BYTES:-$DEFAULT_LOG_MAX_BYTES}"
CODEX_BIN="${VASIU_CODEX_BIN:-}"
ONCE=0
MODE=daemon

active_cycle_pid=""
active_reader_pid=""
active_cycle_dir=""

usage() {
  cat <<'EOF'
Usage: scripts/run_vasiu_target_m.sh [MODE] [--interval SECONDS]

Run theorem-gated Vasiu Target M continuation cycles continuously. With no
mode, start a detached screen supervisor. The supervisor restarts its
caffeinated worker after every abnormal exit. A silent Codex cycle is stopped
after 9 minutes, leaving time to force cleanup and retry within 10 minutes.

Modes:
  --daemon       Start the detached supervisor (default).
  --foreground   Run the supervisor in this terminal.
  --once         Run exactly one caffeinated continuation cycle.
  --check        Validate the installed Codex CLI contract without a cycle.
  --status       Report supervisor, worker-lock, and screen state.
  --stop         Stop the detached or foreground supervisor cleanly.

Environment:
  VASIU_RUNNER_INTERVAL_SECONDS  Delay between repeat cycles (default: 0).
  VASIU_RUNNER_FAILURE_RETRY_SECONDS
                                 Delay after a failed cycle (default: 15).
  VASIU_RUNNER_IDLE_TIMEOUT_SECONDS
                                 Maximum silence before cleanup (default: 540).
  VASIU_RUNNER_HARD_TIMEOUT_SECONDS
                                 Maximum cycle runtime (default: 14400).
  VASIU_RUNNER_WATCHDOG_POLL_SECONDS
                                 Watchdog polling interval (default: 5).
  VASIU_RUNNER_TERMINATION_GRACE_SECONDS
                                 TERM-to-KILL grace period (default: 10).
  VASIU_RUNNER_LOG_MAX_BYTES      Rotate the event log at this size
                                 (default: 52428800; 0 disables rotation).
  VASIU_RUNNER_SCREEN_NAME        Detached screen session name override.
  VASIU_CODEX_BIN                 Codex executable override for testing.
EOF
}

while (($# > 0)); do
  case "$1" in
    --once)
      ONCE=1
      if [[ "$MODE" != worker ]]; then
        MODE=once
      fi
      shift
      ;;
    --daemon)
      MODE=daemon
      shift
      ;;
    --foreground)
      MODE=foreground
      shift
      ;;
    --status)
      MODE=status
      shift
      ;;
    --check)
      MODE=check
      shift
      ;;
    --stop)
      MODE=stop
      shift
      ;;
    --supervisor)
      MODE=supervisor
      shift
      ;;
    --worker)
      MODE=worker
      shift
      ;;
    --worker-once)
      ONCE=1
      MODE=worker
      shift
      ;;
    --interval)
      (($# >= 2)) || { echo "--interval requires seconds" >&2; exit 2; }
      INTERVAL_SECONDS="$2"
      shift 2
      ;;
    --help|-h)
      usage
      exit 0
      ;;
    *)
      echo "unknown argument: $1" >&2
      usage >&2
      exit 2
      ;;
  esac
done

[[ "$INTERVAL_SECONDS" =~ ^[0-9]+$ ]] || {
  echo "interval must be a non-negative integer number of seconds" >&2
  exit 2
}

[[ "$FAILURE_RETRY_SECONDS" =~ ^[0-9]+$ ]] || {
  echo "failure retry interval must be a non-negative integer number of seconds" >&2
  exit 2
}

[[ "$IDLE_TIMEOUT_SECONDS" =~ ^[1-9][0-9]*$ ]] || {
  echo "idle timeout must be a positive integer number of seconds" >&2
  exit 2
}

[[ "$HARD_TIMEOUT_SECONDS" =~ ^[1-9][0-9]*$ ]] || {
  echo "hard timeout must be a positive integer number of seconds" >&2
  exit 2
}

[[ "$WATCHDOG_POLL_SECONDS" =~ ^[1-9][0-9]*$ ]] || {
  echo "watchdog polling interval must be a positive integer number of seconds" >&2
  exit 2
}

[[ "$TERMINATION_GRACE_SECONDS" =~ ^[1-9][0-9]*$ ]] || {
  echo "termination grace period must be a positive integer number of seconds" >&2
  exit 2
}

[[ "$LOG_MAX_BYTES" =~ ^[0-9]+$ ]] || {
  echo "log size limit must be a non-negative integer number of bytes" >&2
  exit 2
}

RUNNER_PROMPT='Continue the Vasiu/Moonen formalization for exactly one autonomous continuation cycle in the current project.

Read MATH_FIRST_DIRECTIVE.md if present, AGENTS.md, PROJECT_STATUS.md, CURRENT_FRONTIER.md, TASK_STATE.md, docs/VASIU_FULL_FORMALIZATION_ROADMAP.md, git status, and recent git history before acting. Treat current source and authoritative state files as controlling over old reports. Preserve unrelated user changes.

Work on the shortest unresolved mathematical dependency toward Target M. Determine the current stage mechanically from the modular M1Production signatures and source fields. Start with the exact represented modular Zariski-closure/reductivity obligation unless its caller premise has genuinely disappeared. Construct actual represented objects and prove honest mathematics at exact dependent indices. Do not advance a stage because a helper theorem, wrapper, renamed assumption, or roadmap entry exists.

Use /private/tmp/*Probe.lean for risky proof exploration first, importing current .olean files. Never target /private/tmp with apply_patch. Create and edit the probe mirror under .codex-runs/probes with apply_patch, copy it to /private/tmp, and run Lean on the temporary copy. The runner also authorizes /private/tmp as an additional writable root for temporary shell operations. Use focused lake env lean checks. Refresh a named .olean only when a downstream import genuinely needs it. Do not run a repository-wide lake build, retired global audit/gate subsystem, or competing Lean builds. Prefer explicit rw, calc, and narrow compatibility lemmas over broad automation.

Keep command output narrow enough for a long autonomous run. Scope repository and Mathlib searches to the relevant files and patterns, cap diagnostic output, and never dump large generated files, build logs, or runner logs into the model context. In zsh, never assign to the reserved variable status; use cmd_status. For process inspection use ps -axo rather than pgrep, which is unavailable in the macOS runner sandbox.

Do not add sorry, admit, axioms, unsafe shortcuts, HEq context tags, theorem-shaped fake predicates, conclusion-bearing wrappers, unrelated adapters, generic refactors, global IsReductive cleanup, premature Crystalline/R3 work, or D_n^H work before the M1 exit. Flatness is not reductivity. A trusted imported theorem is usable only if it already has an honest reductive-group-scheme conclusion for the actual represented object; never turn a missing theorem into a new caller assumption.

The exact closure currently has HasCompleteSplitA1Presentation, not an independently certified reductivity theorem. First prove the honest reductivity bridge at the represented GL2/Z_(p) closure, then genuine unramified-model and hyperspecial-level certificates for fixed GL2, represented PGL2, and GL2 x G_m. Next fix good-embedding semantics and Corollary 5.8.6 at the exact modular context, removing arbitrary E and corollary586. Do not reintroduce the malformed universal Vasiu 6.5.1.1(b) carrier: its former derived subgroup was caller selected, and the modular transfer already constructs the exact derived maps it consumes. After those edges, strengthen the canonical-model interface to require algebraic uniformization, Galois and Hecke equivariance, reciprocity for all relevant special pairs, uniqueness, and one fixed healthy-regular test class. Use a neat principal level N >= 3 for the production finite-etale tower; the coarse full-level j-line is auxiliary. Only after these edges are closed, construct Va3Lemma623SourceData field by field in the fixed order E -> C -> I -> A -> K -> Q -> H -> R -> P -> hrestrict -> N -> SFF -> T -> G -> hp2 -> V -> F. Wire each proved field into its producer immediately, then continue toward a nonconstant tower, nontrivial transfer, modularHonestM1Witness, and actualTargetMSpine.

At the end of this cycle, update TASK_STATE.md with mathematical progress, the exact theorem/frontier, failed approaches worth remembering, verification level, and the exact next mathematical action. Update other authoritative files only for real mathematical changes. During unattended cycles, do not attempt git commits, pushes, network access, Vasiu2 synchronization, or writes outside the project other than /private/tmp proof probes. Leave genuine checkpoints documented and ready for manual synchronization. Do not create .codex-runs/TARGET_M_COMPLETE unless Target M and its required dependency chain are actually complete and verified. Create .codex-runs/NEEDS_USER only when information or action genuinely available only from the user is required. Otherwise create neither marker. Do not ask whether to continue; leave recoverable progress at the ordinary stopping point.'

CODEX_EXEC_ARGS=(
  --json
  --color never
  -C "$ROOT_DIR"
  --add-dir /private/tmp
  --sandbox workspace-write
  -c 'approval_policy="never"'
)

log_line() {
  mkdir -p "$STATE_DIR"
  printf '[%s] %s\n' "$(date '+%Y-%m-%d %H:%M:%S %Z')" "$*" | tee -a "$LOG_FILE"
}

rotate_file_if_needed() {
  local file_path="$1"
  local file_size

  ((LOG_MAX_BYTES > 0)) || return 0
  [[ -f "$file_path" ]] || return 0
  file_size="$(wc -c < "$file_path" | tr -d '[:space:]')"
  [[ "$file_size" =~ ^[0-9]+$ ]] || return 0
  if ((file_size >= LOG_MAX_BYTES)); then
    mv -f "$file_path" "$file_path.1"
  fi
}

resolve_codex_bin() {
  local resolved_bin

  if [[ -z "$CODEX_BIN" ]]; then
    CODEX_BIN="$(command -v codex 2>/dev/null || true)"
  elif [[ "$CODEX_BIN" != */* ]]; then
    resolved_bin="$(command -v "$CODEX_BIN" 2>/dev/null || true)"
    CODEX_BIN="$resolved_bin"
  fi
  if [[ -z "$CODEX_BIN" || ! -x "$CODEX_BIN" ]]; then
    echo "codex CLI is required but was not found or is not executable" >&2
    return 127
  fi
}

validate_codex_exec_contract() {
  local preflight_output preflight_status

  set +e
  preflight_output="$("$CODEX_BIN" exec "${CODEX_EXEC_ARGS[@]}" < /dev/null 2>&1)"
  preflight_status=$?
  set -e
  if ((preflight_status == 1)) && \
      [[ "$preflight_output" == *"No prompt provided via stdin."* ]]; then
    return 0
  fi

  printf 'Codex runner preflight failed (status %s).\n' "$preflight_status" >&2
  printf '%s\n' "$preflight_output" >&2
  printf 'The runner was not started; update CODEX_EXEC_ARGS for this CLI version.\n' >&2
  return "$CONFIG_ERROR_STATUS"
}

record_codex_metadata() {
  local codex_version

  [[ -d "$LOCK_DIR" ]] || return 0
  codex_version="$("$CODEX_BIN" --version 2>/dev/null | tail -n 1 || true)"
  printf '%s\n' "$CODEX_BIN" > "$LOCK_DIR/codex_path"
  printf '%s\n' "${codex_version:-unknown}" > "$LOCK_DIR/codex_version"
}

read_lock_pid() {
  local lock_pid=""
  if [[ -r "$LOCK_DIR/pid" ]]; then
    read -r lock_pid < "$LOCK_DIR/pid" || true
  fi
  printf '%s' "$lock_pid"
}

pid_is_alive() {
  local candidate_pid="$1"
  [[ "$candidate_pid" =~ ^[0-9]+$ ]] && kill -0 "$candidate_pid" 2>/dev/null
}

process_group_is_alive() {
  local group_id="$1"
  [[ "$group_id" =~ ^[0-9]+$ ]] && kill -0 -- "-$group_id" 2>/dev/null
}

terminate_process_group() {
  local group_id="$1"
  local deadline now

  [[ "$group_id" =~ ^[0-9]+$ ]] || return 0
  [[ "$group_id" != "1" && "$group_id" != "$$" ]] || return 1
  process_group_is_alive "$group_id" || return 0

  kill -TERM -- "-$group_id" 2>/dev/null || true
  deadline=$(($(date +%s) + TERMINATION_GRACE_SECONDS))
  while process_group_is_alive "$group_id"; do
    now="$(date +%s)"
    ((now < deadline)) || break
    sleep 1
  done
  if process_group_is_alive "$group_id"; then
    kill -KILL -- "-$group_id" 2>/dev/null || true
  fi
}

screen_session_is_alive() {
  command -v screen >/dev/null || return 1
  screen -ls 2>/dev/null | rg -q "[.]${SCREEN_NAME}([[:space:]]|$)"
}

remove_stale_lock() {
  local force="${1:-0}"
  local lock_pid
  lock_pid="$(read_lock_pid)"
  if pid_is_alive "$lock_pid"; then
    return 1
  fi
  if ((force == 0)) && runner_telemetry_is_recent; then
    return 1
  fi
  if [[ -d "$LOCK_DIR" ]]; then
    log_line "Removing stale runner lock${lock_pid:+ for dead PID $lock_pid}"
    rm -f "$LOCK_DIR/pid" "$LOCK_DIR/worker_pid" \
      "$LOCK_DIR/worker_group_pid" "$LOCK_DIR/cycle_pid" \
      "$LOCK_DIR/mode" "$LOCK_DIR/started_at" "$LOCK_DIR/started_epoch" \
      "$LOCK_DIR/cycle_started_epoch" "$LOCK_DIR/last_activity_epoch" \
      "$LOCK_DIR/codex_path" "$LOCK_DIR/codex_version"
    rmdir "$LOCK_DIR" 2>/dev/null || return 1
  fi
}

acquire_supervisor_lock() {
  local lock_pid
  mkdir -p "$(dirname "$LOCK_DIR")"
  if ! mkdir "$LOCK_DIR" 2>/dev/null; then
    lock_pid="$(read_lock_pid)"
    if pid_is_alive "$lock_pid"; then
      echo "another Vasiu Target M supervisor is active (PID $lock_pid)" >&2
      return 1
    fi
    remove_stale_lock || {
      echo "could not remove stale runner lock: $LOCK_DIR" >&2
      return 1
    }
    mkdir "$LOCK_DIR" || return 1
  fi
  printf '%s\n' "$$" > "$LOCK_DIR/pid"
  printf '%s\n' "supervisor-v3" > "$LOCK_DIR/mode"
  date -u '+%Y-%m-%dT%H:%M:%SZ' > "$LOCK_DIR/started_at"
  date +%s > "$LOCK_DIR/started_epoch"
}

cleanup_supervisor_lock() {
  local lock_pid
  lock_pid="$(read_lock_pid)"
  if [[ "$lock_pid" == "$$" ]]; then
    rm -f "$LOCK_DIR/pid" "$LOCK_DIR/worker_pid" \
      "$LOCK_DIR/worker_group_pid" "$LOCK_DIR/cycle_pid" \
      "$LOCK_DIR/mode" "$LOCK_DIR/started_at" "$LOCK_DIR/started_epoch" \
      "$LOCK_DIR/cycle_started_epoch" "$LOCK_DIR/last_activity_epoch" \
      "$LOCK_DIR/codex_path" "$LOCK_DIR/codex_version"
    rmdir "$LOCK_DIR" 2>/dev/null || true
  fi
}

stream_cycle_output() {
  local fifo_path="$1"
  local activity_file="$2"
  local telemetry_activity_file="$3"
  local line now

  while IFS= read -r line || [[ -n "$line" ]]; do
    now="$(date +%s)"
    printf '%s\n' "$now" > "$activity_file"
    if [[ -n "$telemetry_activity_file" && -d "$LOCK_DIR" ]]; then
      printf '%s\n' "$now" > "$telemetry_activity_file"
    fi
    printf '%s\n' "$line" || true
    printf '%s\n' "$line" >> "$LOG_FILE" || true
  done < "$fifo_path"
}

read_epoch_file() {
  local file_path="$1"
  local epoch="0"

  if [[ -r "$file_path" ]]; then
    read -r epoch < "$file_path" || epoch=0
  fi
  if [[ "$epoch" =~ ^[0-9]+$ ]]; then
    printf '%s' "$epoch"
  else
    printf '0'
  fi
}

runner_telemetry_is_recent() {
  local last_activity now max_age

  last_activity="$(read_epoch_file "$LOCK_DIR/last_activity_epoch")"
  if ((last_activity > 0)); then
    max_age=$((IDLE_TIMEOUT_SECONDS + WATCHDOG_POLL_SECONDS +
      TERMINATION_GRACE_SECONDS + FAILURE_RETRY_SECONDS + 30))
  else
    last_activity="$(read_epoch_file "$LOCK_DIR/started_epoch")"
    ((last_activity > 0)) || return 1
    max_age=60
  fi
  now="$(date +%s)"
  ((now >= last_activity)) || return 1
  ((now - last_activity <= max_age))
}

cleanup_cycle_files() {
  if [[ -n "$active_cycle_dir" && -d "$active_cycle_dir" ]]; then
    rm -f "$active_cycle_dir/events.fifo" \
      "$active_cycle_dir/last_activity_epoch"
    rmdir "$active_cycle_dir" 2>/dev/null || true
  fi
  if [[ -d "$LOCK_DIR" ]]; then
    rm -f "$LOCK_DIR/cycle_pid" "$LOCK_DIR/cycle_started_epoch"
  fi
}

wait_for_reader() {
  local deadline now

  pid_is_alive "$active_reader_pid" || {
    wait "$active_reader_pid" 2>/dev/null || true
    return 0
  }
  deadline=$(($(date +%s) + TERMINATION_GRACE_SECONDS))
  while pid_is_alive "$active_reader_pid"; do
    now="$(date +%s)"
    ((now < deadline)) || break
    sleep 1
  done
  if pid_is_alive "$active_reader_pid"; then
    kill -TERM "$active_reader_pid" 2>/dev/null || true
  fi
  wait "$active_reader_pid" 2>/dev/null || true
}

cleanup_active_cycle() {
  if process_group_is_alive "$active_cycle_pid"; then
    terminate_process_group "$active_cycle_pid" || true
  fi
  if [[ -n "$active_cycle_pid" ]]; then
    wait "$active_cycle_pid" 2>/dev/null || true
  fi
  if pid_is_alive "$active_reader_pid"; then
    kill -TERM "$active_reader_pid" 2>/dev/null || true
  fi
  if [[ -n "$active_reader_pid" ]]; then
    wait "$active_reader_pid" 2>/dev/null || true
  fi
  cleanup_cycle_files
  active_cycle_pid=""
  active_reader_pid=""
  active_cycle_dir=""
}

worker_exit_cleanup() {
  local worker_pid

  cleanup_active_cycle
  worker_pid="$(cat "$LOCK_DIR/worker_pid" 2>/dev/null || true)"
  if [[ "$worker_pid" == "$$" ]]; then
    rm -f "$LOCK_DIR/worker_pid"
  fi
}

worker_signal_exit() {
  local exit_status="$1"

  trap - INT TERM HUP
  cleanup_active_cycle
  exit "$exit_status"
}

run_cycle() {
  local cycle_status command_status timeout_status
  local cycle_group_id
  local cycle_started now last_activity idle_seconds elapsed_seconds
  local sleep_seconds idle_remaining hard_remaining
  local fifo_path activity_file telemetry_activity_file

  rotate_file_if_needed "$LOG_FILE"
  mkdir -p "$STATE_DIR"
  mkdir -p "$ROOT_DIR/.codex-runs/probes"
  active_cycle_dir="$STATE_DIR/vasiu-target-m-cycle.$$.$(date +%s)"
  mkdir "$active_cycle_dir"
  fifo_path="$active_cycle_dir/events.fifo"
  activity_file="$active_cycle_dir/last_activity_epoch"
  telemetry_activity_file=""
  mkfifo "$fifo_path"
  cycle_started="$(date +%s)"
  printf '%s\n' "$cycle_started" > "$activity_file"
  if [[ -d "$LOCK_DIR" ]]; then
    telemetry_activity_file="$LOCK_DIR/last_activity_epoch"
    printf '%s\n' "$cycle_started" > "$LOCK_DIR/cycle_started_epoch"
    printf '%s\n' "$cycle_started" > "$telemetry_activity_file"
  fi

  log_line "Starting one Vasiu Target M continuation cycle"
  stream_cycle_output "$fifo_path" "$activity_file" "$telemetry_activity_file" &
  active_reader_pid=$!
  set -m
  (
    cd "$ROOT_DIR" || exit 127
    exec "$CODEX_BIN" exec "${CODEX_EXEC_ARGS[@]}" "$RUNNER_PROMPT"
  ) > "$fifo_path" 2>&1 &
  active_cycle_pid=$!
  cycle_group_id="$active_cycle_pid"
  set +m
  if [[ -d "$LOCK_DIR" ]]; then
    printf '%s\n' "$active_cycle_pid" > "$LOCK_DIR/cycle_pid"
  fi

  timeout_status=0
  while pid_is_alive "$active_cycle_pid"; do
    now="$(date +%s)"
    last_activity="$(read_epoch_file "$activity_file")"
    idle_seconds=$((now - last_activity))
    elapsed_seconds=$((now - cycle_started))
    if ((idle_seconds >= IDLE_TIMEOUT_SECONDS)); then
      log_line "Watchdog: no Codex event for ${idle_seconds}s; terminating the stalled cycle tree"
      timeout_status=124
      break
    fi
    if ((elapsed_seconds >= HARD_TIMEOUT_SECONDS)); then
      log_line "Watchdog: cycle reached the ${HARD_TIMEOUT_SECONDS}s hard limit; terminating its process tree"
      timeout_status=125
      break
    fi
    sleep_seconds="$WATCHDOG_POLL_SECONDS"
    idle_remaining=$((IDLE_TIMEOUT_SECONDS - idle_seconds))
    hard_remaining=$((HARD_TIMEOUT_SECONDS - elapsed_seconds))
    ((idle_remaining < sleep_seconds)) && sleep_seconds="$idle_remaining"
    ((hard_remaining < sleep_seconds)) && sleep_seconds="$hard_remaining"
    ((sleep_seconds > 0)) || sleep_seconds=1
    sleep "$sleep_seconds"
  done

  if ((timeout_status != 0)); then
    terminate_process_group "$active_cycle_pid" || true
  fi
  if wait "$active_cycle_pid"; then
    command_status=0
  else
    command_status=$?
  fi
  if process_group_is_alive "$cycle_group_id"; then
    log_line "Cycle leader exited while descendants remained; terminating the residual process group"
    terminate_process_group "$cycle_group_id" || true
  fi

  if ((timeout_status != 0)); then
    cycle_status="$timeout_status"
  else
    cycle_status="$command_status"
  fi

  wait_for_reader
  active_cycle_pid=""
  active_reader_pid=""
  cleanup_cycle_files
  active_cycle_dir=""

  if ((cycle_status == 0)); then
    log_line "Cycle finished successfully"
  elif ((cycle_status == 124)); then
    log_line "Cycle stopped after ${IDLE_TIMEOUT_SECONDS}s without a Codex event"
  elif ((cycle_status == 125)); then
    log_line "Cycle stopped at the ${HARD_TIMEOUT_SECONDS}s hard runtime limit"
  else
    log_line "Cycle failed with exit status $cycle_status"
  fi
  return "$cycle_status"
}

run_worker() {
  local cycle_status

  if [[ -d "$LOCK_DIR" ]]; then
    printf '%s\n' "$$" > "$LOCK_DIR/worker_pid"
  fi
  trap worker_exit_cleanup EXIT
  trap 'worker_signal_exit 130' INT
  trap 'worker_signal_exit 143' TERM
  trap 'worker_signal_exit 129' HUP
  record_codex_metadata
  log_line "Worker started with PID $$; idle watchdog ${IDLE_TIMEOUT_SECONDS}s; hard limit ${HARD_TIMEOUT_SECONDS}s; success interval ${INTERVAL_SECONDS}s; failure retry ${FAILURE_RETRY_SECONDS}s"
  if ((ONCE)); then
    run_cycle
    return $?
  fi

  if run_cycle; then
    if ((INTERVAL_SECONDS > 0)); then
      log_line "Sleeping $INTERVAL_SECONDS seconds before the next cycle"
      sleep "$INTERVAL_SECONDS"
    else
      log_line "Starting the next cycle immediately"
    fi
  else
    cycle_status=$?
    if ((cycle_status == 2)); then
      log_line "Non-retryable Codex CLI usage error; worker is stopping"
      return "$CONFIG_ERROR_STATUS"
    fi
    log_line "Retrying after failure in $FAILURE_RETRY_SECONDS seconds (exit status $cycle_status)"
    if ((FAILURE_RETRY_SECONDS > 0)); then
      sleep "$FAILURE_RETRY_SECONDS"
    fi
  fi

  log_line "Reloading the worker script before the next cycle"
  exec /bin/bash "$SCRIPT_PATH" --worker --interval "$INTERVAL_SECONDS"
}

supervisor_child_pid=""

stop_supervisor() {
  local exit_status="$1"
  if process_group_is_alive "$supervisor_child_pid"; then
    terminate_process_group "$supervisor_child_pid" || true
    wait "$supervisor_child_pid" 2>/dev/null || true
  fi
  cleanup_supervisor_lock
  exit "$exit_status"
}

run_supervisor() {
  local worker_status
  acquire_supervisor_lock
  trap cleanup_supervisor_lock EXIT
  trap 'stop_supervisor 130' INT
  trap 'stop_supervisor 143' TERM
  trap 'stop_supervisor 129' HUP
  log_line "Supervisor started with PID $$; detached restart protection active"

  while :; do
    log_line "Launching caffeinated worker"
    set -m
    caffeinate -dimsu -- /bin/bash "$SCRIPT_PATH" --worker \
      --interval "$INTERVAL_SECONDS" &
    supervisor_child_pid=$!
    printf '%s\n' "$supervisor_child_pid" > "$LOCK_DIR/worker_group_pid"
    set +m
    if wait "$supervisor_child_pid"; then
      worker_status=0
    else
      worker_status=$?
    fi
    supervisor_child_pid=""
    rm -f "$LOCK_DIR/worker_group_pid"
    if ((worker_status == CONFIG_ERROR_STATUS)); then
      log_line "Worker reported a non-retryable runner configuration error; supervisor is stopping"
      return "$CONFIG_ERROR_STATUS"
    fi
    log_line "Worker exited with status $worker_status; supervisor will restart it in ${FAILURE_RETRY_SECONDS}s"
    if ((FAILURE_RETRY_SECONDS > 0)); then
      sleep "$FAILURE_RETRY_SECONDS"
    fi
  done
}

report_status() {
  local lock_pid lock_mode worker_pid worker_state screen_state
  local cycle_pid cycle_state last_activity idle_seconds idle_state now
  local codex_version telemetry_recent=0
  lock_pid="$(read_lock_pid)"
  lock_mode="$(cat "$LOCK_DIR/mode" 2>/dev/null || true)"
  worker_pid="$(cat "$LOCK_DIR/worker_pid" 2>/dev/null || true)"
  cycle_pid="$(cat "$LOCK_DIR/cycle_pid" 2>/dev/null || true)"
  codex_version="$(cat "$LOCK_DIR/codex_version" 2>/dev/null || true)"
  if runner_telemetry_is_recent; then
    telemetry_recent=1
  fi
  if pid_is_alive "$worker_pid"; then
    worker_state="alive:$worker_pid"
  elif [[ -n "$worker_pid" ]] && ((telemetry_recent)); then
    worker_state="unverified:$worker_pid"
  elif [[ -n "$worker_pid" ]]; then
    worker_state="dead:$worker_pid"
  else
    worker_state=absent
  fi
  if pid_is_alive "$cycle_pid"; then
    cycle_state="alive:$cycle_pid"
    last_activity="$(read_epoch_file "$LOCK_DIR/last_activity_epoch")"
    now="$(date +%s)"
    if ((last_activity > 0 && now >= last_activity)); then
      idle_seconds=$((now - last_activity))
      idle_state="${idle_seconds}s"
    else
      idle_state=unknown
    fi
  elif [[ -n "$cycle_pid" ]] && ((telemetry_recent)); then
    cycle_state="unverified:$cycle_pid"
    last_activity="$(read_epoch_file "$LOCK_DIR/last_activity_epoch")"
    now="$(date +%s)"
    idle_seconds=$((now - last_activity))
    idle_state="${idle_seconds}s"
  elif [[ -n "$cycle_pid" ]]; then
    cycle_state="dead:$cycle_pid"
    idle_state=unknown
  else
    cycle_state=absent
    idle_state=none
  fi
  if screen_session_is_alive; then
    screen_state=alive
  elif pid_is_alive "$lock_pid" || ((telemetry_recent)); then
    screen_state=unknown
  else
    screen_state=absent
  fi
  if pid_is_alive "$lock_pid"; then
    printf 'runner=active supervisor_pid=%s worker=%s cycle=%s idle=%s mode=%s screen=%s codex=%s\n' \
      "$lock_pid" "$worker_state" "$cycle_state" "$idle_state" \
      "${lock_mode:-legacy}" "$screen_state" "${codex_version:-unknown}"
    return 0
  fi
  if ((telemetry_recent)); then
    printf 'runner=active-telemetry supervisor_pid=%s worker=%s cycle=%s idle=%s mode=%s screen=%s codex=%s\n' \
      "${lock_pid:-unknown}" "$worker_state" "$cycle_state" "$idle_state" \
      "${lock_mode:-legacy}" "$screen_state" "${codex_version:-unknown}"
    return 0
  fi
  if [[ -d "$LOCK_DIR" ]]; then
    printf 'runner=stopped stale_lock_pid=%s screen=%s\n' "${lock_pid:-unknown}" "$screen_state"
    return 1
  fi
  printf 'runner=stopped lock=absent screen=%s\n' "$screen_state"
  return 1
}

stop_runner() {
  local lock_pid lock_mode worker_group_pid deadline now telemetry_recent=0
  lock_pid="$(read_lock_pid)"
  lock_mode="$(cat "$LOCK_DIR/mode" 2>/dev/null || true)"
  worker_group_pid="$(cat "$LOCK_DIR/worker_group_pid" 2>/dev/null || true)"
  if runner_telemetry_is_recent; then
    telemetry_recent=1
  fi
  if screen_session_is_alive; then
    screen -S "$SCREEN_NAME" -X quit || true
    if pid_is_alive "$lock_pid"; then
      kill -TERM "$lock_pid" 2>/dev/null || true
    fi
  elif pid_is_alive "$lock_pid" && \
      [[ "$lock_mode" == supervisor-v2 || "$lock_mode" == supervisor-v3 ]]; then
    kill -TERM "$lock_pid" 2>/dev/null || true
  elif ((telemetry_recent)); then
    echo "runner telemetry is active, but this environment cannot signal its supervisor; run --stop from the terminal that launched it" >&2
    return 1
  elif pid_is_alive "$lock_pid"; then
    echo "refusing to terminate unverified legacy PID $lock_pid" >&2
    return 1
  fi
  deadline=$(($(date +%s) + TERMINATION_GRACE_SECONDS + 5))
  while pid_is_alive "$lock_pid"; do
    now="$(date +%s)"
    ((now < deadline)) || break
    sleep 1
  done
  if pid_is_alive "$lock_pid" && \
      [[ "$lock_mode" == supervisor-v2 || "$lock_mode" == supervisor-v3 ]]; then
    terminate_process_group "$worker_group_pid" || true
    kill -KILL "$lock_pid" 2>/dev/null || true
  fi
  if ! pid_is_alive "$lock_pid"; then
    remove_stale_lock 1 || true
  fi
  log_line "Runner stopped"
}

case "$MODE" in
  status)
    report_status
    exit $?
    ;;
  stop)
    stop_runner
    exit $?
    ;;
esac

resolve_codex_bin
command -v caffeinate >/dev/null || {
  echo "macOS caffeinate is required but was not found on PATH" >&2
  exit 127
}
validate_codex_exec_contract

if [[ "$MODE" == check ]]; then
  printf 'runner preflight=passed codex=%s sandbox=workspace-write scratch=/private/tmp approval=never json=enabled\n' \
    "$("$CODEX_BIN" --version 2>/dev/null | tail -n 1)"
  exit 0
fi

case "$MODE" in
  daemon)
    command -v screen >/dev/null || {
      echo "screen is required for detached supervision" >&2
      exit 127
    }
    if report_status >/dev/null 2>&1; then
      echo "Vasiu Target M runner is already active"
      exit 0
    fi
    remove_stale_lock || true
    screen -dmS "$SCREEN_NAME" /bin/bash -lc 'exec "$@"' \
      vasiu-target-m-supervisor /bin/bash "$SCRIPT_PATH" --supervisor \
      --interval "$INTERVAL_SECONDS"
    sleep 1
    if ! report_status; then
      log_line "screen supervisor did not stay active; falling back to nohup"
      rotate_file_if_needed "$CONSOLE_LOG_FILE"
      nohup /bin/bash "$SCRIPT_PATH" --supervisor --interval "$INTERVAL_SECONDS" \
        >> "$CONSOLE_LOG_FILE" 2>&1 < /dev/null &
      sleep 1
      report_status || {
        echo "detached supervisor failed to stay active; inspect $LOG_FILE" >&2
        exit 1
      }
    fi
    echo "log: $LOG_FILE"
    ;;
  foreground)
    exec /bin/bash "$SCRIPT_PATH" --supervisor --interval "$INTERVAL_SECONDS"
    ;;
  once)
    if report_status >/dev/null 2>&1; then
      echo "refusing to start a competing one-shot cycle while the supervisor is active" >&2
      exit 1
    fi
    remove_stale_lock || true
    exec caffeinate -dimsu -- /bin/bash "$SCRIPT_PATH" --worker-once \
      --interval "$INTERVAL_SECONDS"
    ;;
  supervisor)
    run_supervisor
    ;;
  worker)
    run_worker
    ;;
esac
