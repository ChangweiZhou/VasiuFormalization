#!/usr/bin/env bash

set -euo pipefail

ROOT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
LOCK_DIR="$ROOT_DIR/.codex-runs/vasiu-target-m-runner.lock"
LOG_FILE="$ROOT_DIR/.codex-runs/vasiu-target-m-runner.log"
DEFAULT_INTERVAL_SECONDS=0
DEFAULT_FAILURE_RETRY_SECONDS=15
INTERVAL_SECONDS="${VASIU_RUNNER_INTERVAL_SECONDS:-$DEFAULT_INTERVAL_SECONDS}"
FAILURE_RETRY_SECONDS="${VASIU_RUNNER_FAILURE_RETRY_SECONDS:-$DEFAULT_FAILURE_RETRY_SECONDS}"
ONCE=0

usage() {
  cat <<'EOF'
Usage: scripts/run_vasiu_target_m.sh [--once] [--interval SECONDS]

Run one theorem-gated Vasiu Target M continuation cycle, or repeat cycles
continuously under macOS caffeinate. The runner changes only the current
project checkout.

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

command -v codex >/dev/null || {
  echo "codex CLI is required but was not found on PATH" >&2
  exit 127
}

command -v caffeinate >/dev/null || {
  echo "macOS caffeinate is required but was not found on PATH" >&2
  exit 127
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

if [[ "${VASIU_CAFFEINATE_ACTIVE:-0}" != 1 ]]; then
  export VASIU_CAFFEINATE_ACTIVE=1
  child_args=(--interval "$INTERVAL_SECONDS")
  if ((ONCE)); then
    child_args=(--once "${child_args[@]}")
  fi
  # Execute through Bash because macOS background services may reject direct
  # execution of scripts located under Downloads with status 126.
  exec caffeinate -dimsu -- /bin/bash "$0" "${child_args[@]}"
fi

# Acquire the lock only in the caffeinate child. The parent execs into
# caffeinate before this point; acquiring it earlier makes the child reject
# its own inherited lock as a second runner.
mkdir -p "$(dirname "$LOCK_DIR")"
if ! mkdir "$LOCK_DIR" 2>/dev/null; then
  lock_pid=""
  if [[ -r "$LOCK_DIR/pid" ]]; then
    read -r lock_pid < "$LOCK_DIR/pid" || true
  fi

  if [[ "$lock_pid" =~ ^[0-9]+$ ]] && kill -0 "$lock_pid" 2>/dev/null; then
    echo "another Vasiu Target M shell runner is already active (PID $lock_pid)" >&2
    exit 1
  fi

  echo "removing stale Vasiu Target M runner lock${lock_pid:+ for PID $lock_pid}" >&2
  rm -f "$LOCK_DIR/pid"
  rmdir "$LOCK_DIR" 2>/dev/null || {
    echo "could not remove stale runner lock: $LOCK_DIR" >&2
    exit 1
  }
  mkdir "$LOCK_DIR" || {
    echo "could not acquire runner lock after stale-lock cleanup: $LOCK_DIR" >&2
    exit 1
  }
fi

printf '%s\n' "$$" > "$LOCK_DIR/pid"

cleanup_lock() {
  local lock_pid=""

  if [[ -r "$LOCK_DIR/pid" ]]; then
    read -r lock_pid < "$LOCK_DIR/pid" || true
  fi
  if [[ "$lock_pid" == "$$" ]]; then
    rm -f "$LOCK_DIR/pid"
    rmdir "$LOCK_DIR" 2>/dev/null || true
  fi
}

trap cleanup_lock EXIT
trap 'exit 130' INT
trap 'exit 143' TERM
trap 'exit 129' HUP

log_line "Runner started with PID $$; success interval ${INTERVAL_SECONDS}s; failure retry ${FAILURE_RETRY_SECONDS}s"

if ((ONCE)); then
  if run_cycle; then
    exit 0
  else
    exit $?
  fi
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
