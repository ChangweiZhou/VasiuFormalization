#!/usr/bin/env bash

set -euo pipefail

ROOT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
SCRIPT_PATH="$ROOT_DIR/scripts/run_vasiu_target_m.sh"
LOCK_DIR="$ROOT_DIR/.codex-runs/vasiu-target-m-runner.lock"
LOG_FILE="$ROOT_DIR/.codex-runs/vasiu-target-m-runner.log"
CONSOLE_LOG_FILE="$ROOT_DIR/.codex-runs/vasiu-target-m-runner.console.log"
SCREEN_NAME="vasiu-target-m"
DEFAULT_INTERVAL_SECONDS=0
DEFAULT_FAILURE_RETRY_SECONDS=15
INTERVAL_SECONDS="${VASIU_RUNNER_INTERVAL_SECONDS:-$DEFAULT_INTERVAL_SECONDS}"
FAILURE_RETRY_SECONDS="${VASIU_RUNNER_FAILURE_RETRY_SECONDS:-$DEFAULT_FAILURE_RETRY_SECONDS}"
ONCE=0
MODE=daemon

usage() {
  cat <<'EOF'
Usage: scripts/run_vasiu_target_m.sh [MODE] [--interval SECONDS]

Run theorem-gated Vasiu Target M continuation cycles continuously. With no
mode, start a detached screen supervisor. The supervisor restarts its
caffeinated worker after every abnormal exit.

Modes:
  --daemon       Start the detached supervisor (default).
  --foreground   Run the supervisor in this terminal.
  --once         Run exactly one caffeinated continuation cycle.
  --status       Report supervisor, worker-lock, and screen state.
  --stop         Stop the detached or foreground supervisor cleanly.

Environment:
  VASIU_RUNNER_INTERVAL_SECONDS  Delay between repeat cycles (default: 0).
  VASIU_RUNNER_FAILURE_RETRY_SECONDS
                                 Delay after a failed cycle (default: 15).
EOF
}

while (($# > 0)); do
  case "$1" in
    --once)
      ONCE=1
      MODE=once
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

RUNNER_PROMPT='Continue the Vasiu/Moonen formalization for exactly one autonomous continuation cycle in the current project.

Read MATH_FIRST_DIRECTIVE.md if present, AGENTS.md, PROJECT_STATUS.md, CURRENT_FRONTIER.md, TASK_STATE.md, docs/VASIU_FULL_FORMALIZATION_ROADMAP.md, git status, and recent git history before acting. Treat current source and authoritative state files as controlling over old reports. Preserve unrelated user changes.

Work on the shortest unresolved mathematical dependency toward Target M. Determine the current stage mechanically from the modular M1Production signatures and source fields. Start with the exact represented modular Zariski-closure/reductivity obligation unless its caller premise has genuinely disappeared. Construct actual represented objects and prove honest mathematics at exact dependent indices. Do not advance a stage because a helper theorem, wrapper, renamed assumption, or roadmap entry exists.

Use /private/tmp/*Probe.lean for risky proof exploration first, importing current .olean files. Use focused lake env lean checks. Refresh a named .olean only when a downstream import genuinely needs it. Do not run a repository-wide lake build, retired global audit/gate subsystem, or competing Lean builds. Prefer explicit rw, calc, and narrow compatibility lemmas over broad automation.

Do not add sorry, admit, axioms, unsafe shortcuts, HEq context tags, theorem-shaped fake predicates, conclusion-bearing wrappers, unrelated adapters, generic refactors, global IsReductive cleanup, premature Crystalline/R3 work, or D_n^H work before the M1 exit. Flatness is not reductivity. A trusted imported theorem is usable only if it already has an honest reductive-group-scheme conclusion for the actual represented object; never turn a missing theorem into a new caller assumption.

If the current closure edge is closed, replace the arbitrary genericShimuraVariety boundary with an actual modular canonical-model object indexed by the represented group, datum, reflex field, and exact level. Only after that edge is closed, construct Va3Lemma623SourceData field by field in the fixed order E -> C -> I -> A -> K -> Q -> H -> R -> P -> hrestrict -> N -> SFF -> T -> G -> hp2 -> V -> F. Wire each proved field into its producer immediately, then continue toward a nonconstant tower, nontrivial transfer, modularHonestM1Witness, and actualTargetMSpine.

At the end of this cycle, update TASK_STATE.md with mathematical progress, the exact theorem/frontier, failed approaches worth remembering, verification level, and the exact next mathematical action. Update other authoritative files only for real mathematical changes. Commit only at a genuine mathematical checkpoint. Do not create .codex-runs/TARGET_M_COMPLETE unless Target M and its required dependency chain are actually complete and verified. Create .codex-runs/NEEDS_USER only when information or action genuinely available only from the user is required. Otherwise create neither marker. Do not ask whether to continue; leave recoverable progress at the ordinary stopping point.'

log_line() {
  printf '[%s] %s\n' "$(date '+%Y-%m-%d %H:%M:%S %Z')" "$*" | tee -a "$LOG_FILE"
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

screen_session_is_alive() {
  command -v screen >/dev/null || return 1
  screen -ls 2>/dev/null | rg -q "[.]${SCREEN_NAME}([[:space:]]|$)"
}

remove_stale_lock() {
  local lock_pid
  lock_pid="$(read_lock_pid)"
  if pid_is_alive "$lock_pid"; then
    return 1
  fi
  if [[ -d "$LOCK_DIR" ]]; then
    log_line "Removing stale runner lock${lock_pid:+ for dead PID $lock_pid}"
    rm -f "$LOCK_DIR/pid" "$LOCK_DIR/worker_pid" "$LOCK_DIR/mode" \
      "$LOCK_DIR/started_at"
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
  printf '%s\n' "supervisor-v2" > "$LOCK_DIR/mode"
  date -u '+%Y-%m-%dT%H:%M:%SZ' > "$LOCK_DIR/started_at"
}

cleanup_supervisor_lock() {
  local lock_pid
  lock_pid="$(read_lock_pid)"
  if [[ "$lock_pid" == "$$" ]]; then
    rm -f "$LOCK_DIR/pid" "$LOCK_DIR/worker_pid" "$LOCK_DIR/mode" \
      "$LOCK_DIR/started_at"
    rmdir "$LOCK_DIR" 2>/dev/null || true
  fi
}

run_cycle() {
  local cycle_status

  log_line "Starting one Vasiu Target M continuation cycle"
  if (
    cd "$ROOT_DIR"
    codex exec -C "$ROOT_DIR" -s workspace-write "$RUNNER_PROMPT"
  ) 2>&1 | tee -a "$LOG_FILE"; then
    cycle_status=0
  else
    cycle_status=${PIPESTATUS[0]}
  fi

  if ((cycle_status == 0)); then
    log_line "Cycle finished successfully"
  else
    log_line "Cycle failed with exit status $cycle_status"
  fi
  return "$cycle_status"
}

run_worker() {
  if [[ -d "$LOCK_DIR" ]]; then
    printf '%s\n' "$$" > "$LOCK_DIR/worker_pid"
    trap 'worker_pid=$(cat "$LOCK_DIR/worker_pid" 2>/dev/null || true); if [[ "$worker_pid" == "$$" ]]; then rm -f "$LOCK_DIR/worker_pid"; fi' EXIT
  fi
  log_line "Worker started with PID $$; success interval ${INTERVAL_SECONDS}s; failure retry ${FAILURE_RETRY_SECONDS}s"
  if ((ONCE)); then
    run_cycle
    return $?
  fi

  while :; do
    if run_cycle; then
      if ((INTERVAL_SECONDS > 0)); then
        log_line "Sleeping $INTERVAL_SECONDS seconds before the next cycle"
        sleep "$INTERVAL_SECONDS"
      else
        log_line "Starting the next cycle immediately"
      fi
    else
      cycle_status=$?
      log_line "Retrying after failure in $FAILURE_RETRY_SECONDS seconds (exit status $cycle_status)"
      if ((FAILURE_RETRY_SECONDS > 0)); then
        sleep "$FAILURE_RETRY_SECONDS"
      fi
    fi
  done
}

supervisor_child_pid=""

stop_supervisor() {
  local exit_status="$1"
  if pid_is_alive "$supervisor_child_pid"; then
    kill -TERM "$supervisor_child_pid" 2>/dev/null || true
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
    caffeinate -dimsu -- /bin/bash "$SCRIPT_PATH" --worker \
      --interval "$INTERVAL_SECONDS" &
    supervisor_child_pid=$!
    if wait "$supervisor_child_pid"; then
      worker_status=0
    else
      worker_status=$?
    fi
    supervisor_child_pid=""
    log_line "Worker exited with status $worker_status; supervisor will restart it in ${FAILURE_RETRY_SECONDS}s"
    if ((FAILURE_RETRY_SECONDS > 0)); then
      sleep "$FAILURE_RETRY_SECONDS"
    fi
  done
}

report_status() {
  local lock_pid lock_mode worker_pid worker_state screen_state
  lock_pid="$(read_lock_pid)"
  lock_mode="$(cat "$LOCK_DIR/mode" 2>/dev/null || true)"
  worker_pid="$(cat "$LOCK_DIR/worker_pid" 2>/dev/null || true)"
  if pid_is_alive "$worker_pid"; then
    worker_state="alive:$worker_pid"
  elif [[ -n "$worker_pid" ]]; then
    worker_state="dead:$worker_pid"
  else
    worker_state=absent
  fi
  if screen_session_is_alive; then
    screen_state=alive
  else
    screen_state=absent
  fi
  if pid_is_alive "$lock_pid"; then
    printf 'runner=active supervisor_pid=%s worker=%s mode=%s screen=%s\n' \
      "$lock_pid" "$worker_state" "${lock_mode:-legacy}" "$screen_state"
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
  local lock_pid lock_mode
  lock_pid="$(read_lock_pid)"
  lock_mode="$(cat "$LOCK_DIR/mode" 2>/dev/null || true)"
  if screen_session_is_alive; then
    screen -S "$SCREEN_NAME" -X quit
  elif pid_is_alive "$lock_pid" && [[ "$lock_mode" == supervisor-v2 ]]; then
    kill -TERM "$lock_pid"
  elif pid_is_alive "$lock_pid"; then
    echo "refusing to terminate unverified legacy PID $lock_pid" >&2
    return 1
  fi
  sleep 1
  if ! pid_is_alive "$lock_pid"; then
    remove_stale_lock || true
  fi
  log_line "Runner stopped"
}

case "$MODE" in
  status)
    report_status
    ;;
  stop)
    stop_runner
    ;;
esac

command -v codex >/dev/null || {
  echo "codex CLI is required but was not found on PATH" >&2
  exit 127
}
command -v caffeinate >/dev/null || {
  echo "macOS caffeinate is required but was not found on PATH" >&2
  exit 127
}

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
    exec caffeinate -dimsu -- /bin/bash "$SCRIPT_PATH" --worker --once \
      --interval "$INTERVAL_SECONDS"
    ;;
  supervisor)
    run_supervisor
    ;;
  worker)
    run_worker
    ;;
esac
