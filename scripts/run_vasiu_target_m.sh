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
DEFAULT_IDLE_TIMEOUT_SECONDS=600
DEFAULT_HARD_TIMEOUT_SECONDS=14400
DEFAULT_DEEP_RECOVERY_CYCLES=2
DEFAULT_STALL_COOLDOWN_SECONDS=600
DEFAULT_MAX_STALL_COOLDOWNS=0
DEFAULT_FAILURE_BACKOFF_MAX_SECONDS=600
DEFAULT_POSTCHECK_ENABLED=1
DEFAULT_POSTCHECK_TARGET=RequestProject/Vasiu/M1Production.lean
DEFAULT_CHECKPOINT_MAX_COUNT=24
DEFAULT_SOURCE_AUDIT_GUARD=1
DEFAULT_WATCHDOG_POLL_SECONDS=5
DEFAULT_TERMINATION_GRACE_SECONDS=10
DEFAULT_LOG_MAX_BYTES=10485760
DEFAULT_EVENT_MAX_CHARS=8192
DEFAULT_CONTEXT_MAX_LINES=120
DEFAULT_ROADMAP_MAX_LINES=96
DEFAULT_LAST_MESSAGE_MAX_LINES=60
DEFAULT_ECHO_EVENTS=0
DEFAULT_MAX_NO_PROGRESS_CYCLES=3
DEFAULT_RUNNER_MODEL=gpt-5.6-sol
DEFAULT_RUNNER_REASONING_EFFORT=high
PREFLIGHT_CONTRACT_VERSION=3
NO_PROGRESS_STATUS=75
DEEP_RECOVERY_STATUS=76
POSTCHECK_FAILURE_STATUS=77
CONFIG_ERROR_STATUS=78
MATHEMATICAL_STALL_STATUS=79
INTERVAL_SECONDS="${VASIU_RUNNER_INTERVAL_SECONDS:-$DEFAULT_INTERVAL_SECONDS}"
FAILURE_RETRY_SECONDS="${VASIU_RUNNER_FAILURE_RETRY_SECONDS:-$DEFAULT_FAILURE_RETRY_SECONDS}"
IDLE_TIMEOUT_SECONDS="${VASIU_RUNNER_IDLE_TIMEOUT_SECONDS:-$DEFAULT_IDLE_TIMEOUT_SECONDS}"
HARD_TIMEOUT_SECONDS="${VASIU_RUNNER_HARD_TIMEOUT_SECONDS:-$DEFAULT_HARD_TIMEOUT_SECONDS}"
DEEP_RECOVERY_CYCLES="${VASIU_RUNNER_DEEP_RECOVERY_CYCLES:-$DEFAULT_DEEP_RECOVERY_CYCLES}"
STALL_COOLDOWN_SECONDS="${VASIU_RUNNER_STALL_COOLDOWN_SECONDS:-$DEFAULT_STALL_COOLDOWN_SECONDS}"
MAX_STALL_COOLDOWNS="${VASIU_RUNNER_MAX_STALL_COOLDOWNS:-$DEFAULT_MAX_STALL_COOLDOWNS}"
FAILURE_BACKOFF_MAX_SECONDS="${VASIU_RUNNER_FAILURE_BACKOFF_MAX_SECONDS:-$DEFAULT_FAILURE_BACKOFF_MAX_SECONDS}"
POSTCHECK_ENABLED="${VASIU_RUNNER_POSTCHECK_ENABLED:-$DEFAULT_POSTCHECK_ENABLED}"
POSTCHECK_TARGET="${VASIU_RUNNER_POSTCHECK_TARGET:-$DEFAULT_POSTCHECK_TARGET}"
CHECKPOINT_MAX_COUNT="${VASIU_RUNNER_CHECKPOINT_MAX_COUNT:-$DEFAULT_CHECKPOINT_MAX_COUNT}"
SOURCE_AUDIT_GUARD="${VASIU_RUNNER_SOURCE_AUDIT_GUARD:-$DEFAULT_SOURCE_AUDIT_GUARD}"
WATCHDOG_POLL_SECONDS="${VASIU_RUNNER_WATCHDOG_POLL_SECONDS:-$DEFAULT_WATCHDOG_POLL_SECONDS}"
TERMINATION_GRACE_SECONDS="${VASIU_RUNNER_TERMINATION_GRACE_SECONDS:-$DEFAULT_TERMINATION_GRACE_SECONDS}"
LOG_MAX_BYTES="${VASIU_RUNNER_LOG_MAX_BYTES:-$DEFAULT_LOG_MAX_BYTES}"
EVENT_MAX_CHARS="${VASIU_RUNNER_EVENT_MAX_CHARS:-$DEFAULT_EVENT_MAX_CHARS}"
CONTEXT_MAX_LINES="${VASIU_RUNNER_CONTEXT_MAX_LINES:-$DEFAULT_CONTEXT_MAX_LINES}"
ROADMAP_MAX_LINES="${VASIU_RUNNER_ROADMAP_MAX_LINES:-$DEFAULT_ROADMAP_MAX_LINES}"
LAST_MESSAGE_MAX_LINES="${VASIU_RUNNER_LAST_MESSAGE_MAX_LINES:-$DEFAULT_LAST_MESSAGE_MAX_LINES}"
ECHO_EVENTS="${VASIU_RUNNER_ECHO_EVENTS:-$DEFAULT_ECHO_EVENTS}"
MAX_NO_PROGRESS_CYCLES="${VASIU_RUNNER_MAX_NO_PROGRESS_CYCLES:-$DEFAULT_MAX_NO_PROGRESS_CYCLES}"
PROGRESS_ROOT="${VASIU_RUNNER_PROGRESS_ROOT:-$ROOT_DIR/RequestProject}"
TASK_STATE_FILE="${VASIU_RUNNER_TASK_STATE_FILE:-$ROOT_DIR/TASK_STATE.md}"
ROADMAP_FILE="${VASIU_RUNNER_ROADMAP_FILE:-$ROOT_DIR/docs/VASIU_FULL_FORMALIZATION_ROADMAP.md}"
CONTEXT_FILE="${VASIU_RUNNER_CONTEXT_FILE:-$STATE_DIR/vasiu-target-m-current-context.md}"
LAST_MESSAGE_FILE="${VASIU_RUNNER_LAST_MESSAGE_FILE:-$STATE_DIR/vasiu-target-m-last-successful-message.md}"
LAST_POSTCHECK_FILE="${VASIU_RUNNER_LAST_POSTCHECK_FILE:-$STATE_DIR/vasiu-target-m-last-postcheck-failure.log}"
CHECKPOINT_ROOT="${VASIU_RUNNER_CHECKPOINT_ROOT:-$STATE_DIR/checkpoints}"
GOOD_EMBEDDING_SOURCE_FILE="${VASIU_RUNNER_GOOD_EMBEDDING_SOURCE_FILE:-$ROOT_DIR/RequestProject/Vasiu/StandardModularGoodEmbedding.lean}"
RANK_TWO_GOOD_EMBEDDING_SOURCE_FILE="${VASIU_RUNNER_RANK_TWO_GOOD_EMBEDDING_SOURCE_FILE:-$ROOT_DIR/RequestProject/Vasiu/Va3RankTwoGoodEmbedding.lean}"
TRANSFER_SOURCE_FILE="${VASIU_RUNNER_TRANSFER_SOURCE_FILE:-$ROOT_DIR/RequestProject/Conditional/CorrectedPreabelianTransferSourceData.lean}"
CANONICAL_INDEX_SOURCE_FILE="${VASIU_RUNNER_CANONICAL_INDEX_SOURCE_FILE:-$ROOT_DIR/RequestProject/Vasiu/StandardModularCanonicalModelIndex.lean}"
PRINCIPAL_LEVEL_SOURCE_FILE="${VASIU_RUNNER_PRINCIPAL_LEVEL_SOURCE_FILE:-$ROOT_DIR/RequestProject/Vasiu/StandardModularGL2PrincipalLevel.lean}"
PRIME_TO_P_NEATNESS_SOURCE_FILE="${VASIU_RUNNER_PRIME_TO_P_NEATNESS_SOURCE_FILE:-$ROOT_DIR/RequestProject/Vasiu/StandardModularPrimeToPLevelNeatness.lean}"
FINE_LEVEL_THREE_SCHEME_SOURCE_FILE="${VASIU_RUNNER_FINE_LEVEL_THREE_SCHEME_SOURCE_FILE:-$ROOT_DIR/RequestProject/Vasiu/StandardModularFineLevelThreeScheme.lean}"
LITERAL_SEMANTICS_SOURCE_FILE="${VASIU_RUNNER_LITERAL_SEMANTICS_SOURCE_FILE:-$ROOT_DIR/RequestProject/Vasiu/ModularCurveLiteralSemantics.lean}"
M1_PRODUCTION_SOURCE_FILE="${VASIU_RUNNER_M1_PRODUCTION_SOURCE_FILE:-$ROOT_DIR/RequestProject/Vasiu/M1Production.lean}"
LAKE_GUARD_SCRIPT="$ROOT_DIR/scripts/vasiu_runner_lake_guard.sh"
RUNNER_BIN_DIR="$STATE_DIR/vasiu-target-m-bin"
RUNNER_MODEL="${VASIU_RUNNER_MODEL:-$DEFAULT_RUNNER_MODEL}"
RUNNER_REASONING_EFFORT="${VASIU_RUNNER_REASONING_EFFORT:-$DEFAULT_RUNNER_REASONING_EFFORT}"
CODEX_BIN="${VASIU_CODEX_BIN:-}"
LAKE_BIN="${VASIU_LAKE_BIN:-}"
ONCE=0
MODE=daemon

active_cycle_pid=""
active_reader_pid=""
active_cycle_dir=""
real_lake_bin=""

usage() {
  cat <<'EOF'
Usage: scripts/run_vasiu_target_m.sh [MODE] [--interval SECONDS]

Run theorem-gated Vasiu Target M continuation cycles while they pursue the
current mathematical frontier. With no mode, start a detached screen supervisor. The
supervisor restarts its caffeinated worker after recoverable failures. A silent
Codex cycle is stopped by the configurable idle watchdog, and every cycle also
has a hard runtime limit. Repeated source-neutral cycles escalate to a deeper
same-edge recovery strategy and then enter a cooldown before a fresh retry,
instead of hammering the same theorem or stopping permanently. Each cycle uses
an ephemeral Codex session, a
section-aware current-state handoff, cached final-message continuity, guarded
  Lean invocations, and compact event logging so old history, duplicate checks,
  and large Lean output do not accumulate into later cycles.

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
                                 Maximum silence before cleanup (default: 600).
  VASIU_RUNNER_HARD_TIMEOUT_SECONDS
                                 Maximum cycle runtime (default: 14400).
  VASIU_RUNNER_DEEP_RECOVERY_CYCLES
                                 Additional same-frontier recovery cycles before
                                 entering cooldown (default: 2).
  VASIU_RUNNER_STALL_COOLDOWN_SECONDS
                                 Cooldown after a mathematical stall before a
                                 fresh retry (default: 600).
  VASIU_RUNNER_MAX_STALL_COOLDOWNS
                                 Maximum cooldown episodes before stopping;
                                 0 means unlimited (default: 0).
  VASIU_RUNNER_FAILURE_BACKOFF_MAX_SECONDS
                                 Cap for exponential retry backoff after actual
                                 command/postcheck failures (default: 600).
  VASIU_RUNNER_WATCHDOG_POLL_SECONDS
                                 Watchdog polling interval (default: 5).
  VASIU_RUNNER_TERMINATION_GRACE_SECONDS
                                 TERM-to-KILL grace period (default: 10).
  VASIU_RUNNER_LOG_MAX_BYTES      Rotate the event log at this size
                                 (default: 10485760; 0 disables rotation).
  VASIU_RUNNER_EVENT_MAX_CHARS    Maximum characters retained per JSON event
                                 (default: 8192; 0 disables truncation).
  VASIU_RUNNER_CONTEXT_MAX_LINES  Maximum lines retained from named sections
                                 of the leading TASK_STATE checkpoint
                                 (default: 120).
  VASIU_RUNNER_ROADMAP_MAX_LINES  Maximum permitted length of the complete
                                 active roadmap section (default: 96).
  VASIU_RUNNER_LAST_MESSAGE_MAX_LINES
                                 Maximum lines retained from the previous
                                 successful cycle summary (default: 60).
  VASIU_RUNNER_ECHO_EVENTS        Echo compact JSON events to the console as
                                 well as the event log (default: 0).
  VASIU_RUNNER_TASK_STATE_FILE    TASK_STATE source for the bounded handoff.
  VASIU_RUNNER_ROADMAP_FILE       Authoritative roadmap containing the marked
                                 Immediate Mathematical Action section.
  VASIU_RUNNER_CONTEXT_FILE       Generated handoff path (default: runner
                                 state directory/current-context file).
  VASIU_RUNNER_LAST_MESSAGE_FILE  Last successful cycle summary used for
                                 lightweight continuity.
  VASIU_RUNNER_MAX_NO_PROGRESS_CYCLES
                                 Enter deep same-edge recovery after this many
                                 consecutive successful cycles without a
                                 RequestProject Lean change (default: 3).
  VASIU_RUNNER_PROGRESS_ROOT      Lean source root used by the mathematical
                                 progress guard (default: RequestProject).
  VASIU_RUNNER_POSTCHECK_ENABLED    Enforce a runner-owned Lean postcheck after
                                 every source-changing successful cycle (default: 1).
  VASIU_RUNNER_POSTCHECK_TARGET     Lean production root checked after source
                                 changes (default: RequestProject/Vasiu/M1Production.lean).
  VASIU_RUNNER_CHECKPOINT_MAX_COUNT Number of verified rollback snapshots to
                                 retain (default: 24).
  VASIU_RUNNER_SOURCE_AUDIT_GUARD   Inject live-source hostile-audit overrides
                                 ahead of stale roadmap prose (default: 1).
  VASIU_LAKE_BIN                    Real Lake executable override for testing.
  VASIU_RUNNER_MODEL              Codex model for continuation cycles
                                 (default: gpt-5.6-sol).
  VASIU_RUNNER_REASONING_EFFORT   Codex reasoning effort (default: high).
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

[[ "$DEEP_RECOVERY_CYCLES" =~ ^[0-9]+$ ]] || {
  echo "deep recovery cycles must be a non-negative integer" >&2
  exit 2
}
[[ "$STALL_COOLDOWN_SECONDS" =~ ^[0-9]+$ ]] || {
  echo "stall cooldown must be a non-negative integer number of seconds" >&2
  exit 2
}
[[ "$MAX_STALL_COOLDOWNS" =~ ^[0-9]+$ ]] || {
  echo "maximum stall cooldowns must be a non-negative integer" >&2
  exit 2
}
[[ "$FAILURE_BACKOFF_MAX_SECONDS" =~ ^[0-9]+$ ]] || {
  echo "failure backoff cap must be a non-negative integer number of seconds" >&2
  exit 2
}
[[ "$POSTCHECK_ENABLED" == 0 || "$POSTCHECK_ENABLED" == 1 ]] || {
  echo "postcheck setting must be 0 or 1" >&2
  exit 2
}
[[ "$CHECKPOINT_MAX_COUNT" =~ ^[1-9][0-9]*$ ]] || {
  echo "checkpoint retention count must be a positive integer" >&2
  exit 2
}
[[ "$SOURCE_AUDIT_GUARD" == 0 || "$SOURCE_AUDIT_GUARD" == 1 ]] || {
  echo "source audit guard setting must be 0 or 1" >&2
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

[[ "$EVENT_MAX_CHARS" =~ ^[0-9]+$ ]] && \
    ((EVENT_MAX_CHARS == 0 || EVENT_MAX_CHARS >= 256)) || {
  echo "event size limit must be 0 or an integer of at least 256 characters" >&2
  exit 2
}

[[ "$CONTEXT_MAX_LINES" =~ ^[0-9]+$ ]] && ((CONTEXT_MAX_LINES >= 16)) || {
  echo "context line limit must be an integer of at least 16 lines" >&2
  exit 2
}

[[ "$ROADMAP_MAX_LINES" =~ ^[0-9]+$ ]] && ((ROADMAP_MAX_LINES >= 16)) || {
  echo "roadmap line limit must be an integer of at least 16 lines" >&2
  exit 2
}

[[ "$LAST_MESSAGE_MAX_LINES" =~ ^[0-9]+$ ]] && \
    ((LAST_MESSAGE_MAX_LINES >= 8)) || {
  echo "last-message line limit must be an integer of at least 8 lines" >&2
  exit 2
}

[[ "$ECHO_EVENTS" == 0 || "$ECHO_EVENTS" == 1 ]] || {
  echo "event echo setting must be 0 or 1" >&2
  exit 2
}

[[ "$MAX_NO_PROGRESS_CYCLES" =~ ^[1-9][0-9]*$ ]] || {
  echo "maximum no-progress cycles must be a positive integer" >&2
  exit 2
}

[[ -n "$RUNNER_MODEL" ]] || {
  echo "runner model must not be empty" >&2
  exit 2
}

case "$RUNNER_REASONING_EFFORT" in
  none|minimal|low|medium|high|xhigh|max|ultra) ;;
  *)
    echo "unsupported runner reasoning effort: $RUNNER_REASONING_EFFORT" >&2
    exit 2
    ;;
esac

RUNNER_PROMPT='Continue the Vasiu/Moonen formalization for exactly one autonomous continuation cycle in the current project.

Read MATH_FIRST_DIRECTIVE.md if present, AGENTS.md, and the bounded runner handoff whose absolute path appears at the end of this prompt exactly once. The handoff contains a roadmap execution brief selected fresh for this cycle, the previous successful cycle summary when available, named sections from the newest complete TASK_STATE checkpoint, a bounded dirty-file summary, and recent commit subjects. Do not reopen TASK_STATE.md, PROJECT_STATUS.md, CURRENT_FRONTIER.md, the handoff, or the full roadmap during discovery. Consult at most one specifically relevant source subsection only when the live code leaves an actual ambiguity. At final checkpointing, patch only the explicitly marked controlling TASK_STATE checkpoint when markers exist, otherwise the named newest complete checkpoint from the handoff; never print or reread the whole historical file. Inspect exact live production signatures before trusting status prose, and preserve unrelated user changes.

The handoff may contain a Source-derived audit guard generated from exact live source patterns. When present, that guard has priority over the roadmap until its stated source defect disappears. Otherwise the roadmap Immediate Mathematical Action is the stage-specific supervisor policy. Follow the active guard/roadmap before later work. Live Lean source remains authoritative: if source, audit guard, roadmap action, and checkpoint disagree, correct the roadmap and checkpoint from exact source evidence before proceeding. TASK_STATE supplies continuity but never overrides the active source-derived guard or roadmap order. Construct actual represented objects and prove honest mathematics at exact dependent indices; a helper theorem, wrapper, renamed assumption, or prose claim does not close a gate until its stated exit holds at the production consumer.

When the current gate exit is proved and consumed, synchronize the roadmap status and Immediate Mathematical Action. The next cycle will load that new action automatically. Never edit this runner to advance a gate or stage.

Do not spend a cycle merely rediscovering a missing API, repeating a source search, reconstructing an already recorded obstruction, or adding another obstruction-only probe. One bounded discovery pass is enough at an unchanged frontier. A probe-only or TASK_STATE-only cycle is discovery, not mathematical progress. On the next cycle, implement the first honest reusable prerequisite in a focused RequestProject module and check it, even when the complete source theorem is large. If the direct frontier genuinely cannot yet be formalized, pivot to its closest unresolved prerequisite on the same dependency path and implement that theorem; do not skip the active item or relabel a weaker result. Before reporting a successful mathematical checkpoint, name either the exact production caller premise that disappeared or the exact nearest-prerequisite theorem that now passes a focused Lean check and state how it feeds the active roadmap item. A RequestProject Lean source delta is only a supervisor liveness signal, not evidence that a roadmap item closed.

Use /private/tmp/*Probe.lean for risky proof exploration first, importing current .olean files. Never target /private/tmp with apply_patch. Create and edit the probe mirror under .codex-runs/probes with apply_patch, copy it to /private/tmp, and run Lean on the temporary copy. The runner also authorizes /private/tmp as an additional writable root for temporary shell operations. Use focused lake env lean checks. The runner serializes Lake invocations and reuses an identical successful check only while all RequestProject Lean sources and the checked file are unchanged. Keep exactly one Lean or Lake command in flight: wait for its tool result, never launch a competing poll, sleep, process inspection, or duplicate check, and never rerun an unchanged passing target. Refresh a named .olean only after a focused downstream Lean check actually fails because that import is missing or stale, and run at most one named lake build in the cycle. Do not run a repository-wide lake build or the retired global audit/gate subsystem. Prefer explicit rw, calc, and narrow compatibility lemmas over broad automation.

Keep command output narrow enough for a long autonomous run. Scope repository and Mathlib searches to the relevant files and patterns, cap diagnostic output, and never dump large generated files, build logs, or runner logs into the model context. For any Lean or Lake command that may emit more than 80 lines, redirect its complete output to a file under .codex-runs or /private/tmp, then report only the exit status and final 80 lines. In zsh, never assign to the reserved variable status; use cmd_status. For process inspection use ps -axo rather than pgrep, which is unavailable in the macOS runner sandbox.

Treat the following as a hard per-cycle performance budget. Before the first production edit, use no more than six shell discovery commands total; batch related rg and sed queries, and cap every search or file read at 80 output lines. After six discovery commands, stop searching and implement the nearest honest prerequisite using the evidence already collected. Do not use top, poll logs while a synchronous tool call is pending, or issue sleep-only commands. A cycle should contain one focused proof/edit/check loop and then checkpoint; do not widen it into a second independent theorem. If the exact frontier is genuinely blocked after that bounded pass, record the concrete blocker and finish instead of accumulating more tool history.

Do not add sorry, admit, axioms, unsafe shortcuts, identity-only context tags, theorem-shaped fake predicates, conclusion-bearing wrappers, unrelated adapters, or generic refactors. A trusted imported theorem is usable only when its conclusion honestly matches the actual represented object; never turn a missing theorem into a new caller assumption. Follow the active roadmap dependency and exit condition, and wire every exact theorem into its production consumer as soon as it passes.

At the end of this cycle, update the newest checkpoint in TASK_STATE.md with mathematical progress, the exact theorem/frontier, failed approaches worth remembering, verification level, and the exact next mathematical action. Use narrow marker searches and targeted patches; do not read more than 80 TASK_STATE lines total during checkpointing. Consolidate that checkpoint; never append a near-identical no-progress report. End your final message with a compact next-cycle handoff containing those same five fields, because the runner saves that final message directly for the next ephemeral cycle. Update other authoritative files only for real mathematical changes or a verified roadmap transition. During unattended cycles, do not attempt git commits, pushes, network access, Vasiu2 synchronization, or writes outside the project other than /private/tmp proof probes. Leave genuine checkpoints documented and ready for manual synchronization. Do not create .codex-runs/TARGET_M_COMPLETE unless Target M and its required dependency chain are actually complete and verified. Create .codex-runs/NEEDS_USER only when information or action genuinely available only from the user is required. Otherwise create neither marker. Do not ask whether to continue; leave recoverable progress at the ordinary stopping point.'

CODEX_EXEC_ARGS=(
  --json
  --color never
  --ephemeral
  --model "$RUNNER_MODEL"
  -c "model_reasoning_effort=\"$RUNNER_REASONING_EFFORT\""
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

resolve_lake_bin() {
  local resolved_bin
  if [[ -z "$LAKE_BIN" ]]; then
    LAKE_BIN="$(command -v lake 2>/dev/null || true)"
  elif [[ "$LAKE_BIN" != */* ]]; then
    resolved_bin="$(command -v "$LAKE_BIN" 2>/dev/null || true)"
    LAKE_BIN="$resolved_bin"
  fi
  if [[ -z "$LAKE_BIN" || ! -x "$LAKE_BIN" ]]; then
    echo "lake is required but was not found or is not executable" >&2
    return 127
  fi
}

validate_runtime_dependencies() {
  local command_name postcheck_path
  local required_commands=(git jq rg shasum awk sed find mkfifo caffeinate)
  for command_name in "${required_commands[@]}"; do
    command -v "$command_name" >/dev/null 2>&1 || {
      echo "required unattended-runner command is missing: $command_name" >&2
      return 127
    }
  done
  [[ -x "$LAKE_GUARD_SCRIPT" ]] || {
    echo "runner Lake guard is missing or not executable: $LAKE_GUARD_SCRIPT" >&2
    return 127
  }
  git -C "$ROOT_DIR" rev-parse --is-inside-work-tree >/dev/null 2>&1 || {
    echo "runner root is not a Git working tree: $ROOT_DIR" >&2
    return 2
  }
  resolve_lake_bin
  if ((POSTCHECK_ENABLED)); then
    if [[ "$POSTCHECK_TARGET" == /* ]]; then
      postcheck_path="$POSTCHECK_TARGET"
    else
      postcheck_path="$ROOT_DIR/$POSTCHECK_TARGET"
    fi
    [[ -f "$postcheck_path" ]] || {
      echo "postcheck target does not exist: $postcheck_path" >&2
      return 2
    }
  fi
  if [[ "$MODE" == daemon ]]; then
    command -v screen >/dev/null 2>&1 || {
      echo "screen is required for detached supervision" >&2
      return 127
    }
  fi
}

prepare_lake_guard() {
  [[ -x "$LAKE_GUARD_SCRIPT" ]] || {
    echo "runner Lake guard is missing or not executable: $LAKE_GUARD_SCRIPT" >&2
    return 127
  }
  resolve_lake_bin
  real_lake_bin="$LAKE_BIN"
  mkdir -p "$RUNNER_BIN_DIR"
  ln -sf "$LAKE_GUARD_SCRIPT" "$RUNNER_BIN_DIR/lake"
}

validate_codex_exec_contract() {
  local preflight_output preflight_status preflight_last_message

  preflight_last_message="$(mktemp "${TMPDIR:-/private/tmp}/vasiu-runner-preflight.XXXXXX")"

  set +e
  preflight_output="$("$CODEX_BIN" exec "${CODEX_EXEC_ARGS[@]}" \
    --output-last-message "$preflight_last_message" < /dev/null 2>&1)"
  preflight_status=$?
  set -e
  rm -f "$preflight_last_message"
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
  printf '%s\n' "$RUNNER_MODEL" > "$LOCK_DIR/model"
  printf '%s\n' "$RUNNER_REASONING_EFFORT" > "$LOCK_DIR/reasoning_effort"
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
      "$LOCK_DIR/codex_path" "$LOCK_DIR/codex_version" \
      "$LOCK_DIR/model" "$LOCK_DIR/reasoning_effort" \
      "$LOCK_DIR/no_progress_streak" "$LOCK_DIR/failure_streak" \
      "$LOCK_DIR/stall_cooldown_count" "$LOCK_DIR/last_cycle_outcome"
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
  printf '%s\n' "supervisor-v5" > "$LOCK_DIR/mode"
  date -u '+%Y-%m-%dT%H:%M:%SZ' > "$LOCK_DIR/started_at"
  date +%s > "$LOCK_DIR/started_epoch"
  printf '0\n' > "$LOCK_DIR/no_progress_streak"
  printf '0\n' > "$LOCK_DIR/failure_streak"
  printf '0\n' > "$LOCK_DIR/stall_cooldown_count"
  printf 'starting\n' > "$LOCK_DIR/last_cycle_outcome"
}

cleanup_supervisor_lock() {
  local lock_pid
  lock_pid="$(read_lock_pid)"
  if [[ "$lock_pid" == "$$" ]]; then
    rm -f "$LOCK_DIR/pid" "$LOCK_DIR/worker_pid" \
      "$LOCK_DIR/worker_group_pid" "$LOCK_DIR/cycle_pid" \
      "$LOCK_DIR/mode" "$LOCK_DIR/started_at" "$LOCK_DIR/started_epoch" \
      "$LOCK_DIR/cycle_started_epoch" "$LOCK_DIR/last_activity_epoch" \
      "$LOCK_DIR/codex_path" "$LOCK_DIR/codex_version" \
      "$LOCK_DIR/model" "$LOCK_DIR/reasoning_effort" \
      "$LOCK_DIR/no_progress_streak" "$LOCK_DIR/failure_streak" \
      "$LOCK_DIR/stall_cooldown_count" "$LOCK_DIR/last_cycle_outcome"
    rmdir "$LOCK_DIR" 2>/dev/null || true
  fi
}

compact_cycle_event() {
  local event_line="$1"
  local event_bytes compacted compacted_bytes
  local LC_ALL=C

  event_bytes="${#event_line}"
  if ((EVENT_MAX_CHARS == 0 || event_bytes <= EVENT_MAX_CHARS)); then
    COMPACT_EVENT_LINE="$event_line"
    return 0
  fi

  compacted="$(printf '%s\n' "$event_line" | jq -c \
    --argjson max "$EVENT_MAX_CHARS" --argjson original "$event_bytes" '
      def clip($n):
        . as $text
        | ($text | utf8bytelength) as $bytes
        | if $bytes > $n then
            (($n - 96) | if . < 0 then 0 else . end) as $head
            | (($n / 16) | floor) as $tail
            | $text[:$head]
              + " ... [runner field truncated; original=\($bytes) bytes] ... "
              + (if $tail > 0 then $text[-$tail:] else "" end)
          else $text
          end;
      if (.item? | type) == "object" then
        .item |= (
          if (.aggregated_output? | type) == "string" then
            .aggregated_output |= clip(($max / 2 | floor))
          else . end
          | if (.text? | type) == "string" then
              .text |= clip(($max / 2 | floor))
            else . end
          | if (.command? | type) == "string" then
              .command |= clip(($max / 8 | floor))
            else . end)
      else . end
      | if (.message? | type) == "string" then
          .message |= clip(($max / 2 | floor))
        else . end
      | .runner_truncation =
          "runner event truncated; original=\($original) bytes"
    ' 2>/dev/null || true)"

  compacted_bytes="${#compacted}"
  if [[ -z "$compacted" ]] || ((compacted_bytes > EVENT_MAX_CHARS)); then
    compacted="$(printf '%s\n' "$event_line" | jq -c \
      --argjson original "$event_bytes" '
        if (.item? | type) == "object" then
          {type: .type,
           item: {id: .item.id, type: .item.type,
                  exit_code: .item.exit_code, status: .item.status},
           runner_truncation:
             "runner event truncated; original=\($original) bytes"}
        else
          {type: (.type // "runner.event"), usage: .usage,
           runner_truncation:
             "runner event truncated; original=\($original) bytes"}
        end
      ' 2>/dev/null || true)"
  fi
  if [[ -z "$compacted" ]]; then
    compacted="{\"type\":\"runner.event_truncated\",\"runner_truncation\":\"runner event truncated; original=${event_bytes} bytes\"}"
  fi
  COMPACT_EVENT_LINE="$compacted"
}

stream_cycle_output() {
  local fifo_path="$1"
  local activity_file="$2"
  local line event_count=0 log_bytes=0 event_bytes
  local LC_ALL=C

  if [[ -f "$LOG_FILE" ]]; then
    log_bytes="$(wc -c < "$LOG_FILE" | tr -d '[:space:]')"
    [[ "$log_bytes" =~ ^[0-9]+$ ]] || log_bytes=0
  fi
  exec 3>> "$LOG_FILE"

  while IFS= read -r line || [[ -n "$line" ]]; do
    event_count=$((event_count + 1))
    printf '%s\n' "$event_count" > "$activity_file"
    compact_cycle_event "$line"
    if ((ECHO_EVENTS)); then
      printf '%s\n' "$COMPACT_EVENT_LINE" || true
    fi
    printf '%s\n' "$COMPACT_EVENT_LINE" >&3 || true
    event_bytes=$((${#COMPACT_EVENT_LINE} + 1))
    log_bytes=$((log_bytes + event_bytes))
    if ((LOG_MAX_BYTES > 0 && log_bytes >= LOG_MAX_BYTES)); then
      exec 3>&-
      mv -f "$LOG_FILE" "$LOG_FILE.1"
      : > "$LOG_FILE"
      exec 3>> "$LOG_FILE"
      log_bytes=0
    fi
  done < "$fifo_path"
  exec 3>&-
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

lean_source_fingerprint() {
  if [[ ! -d "$PROGRESS_ROOT" ]]; then
    printf 'missing:%s' "$PROGRESS_ROOT"
    return 0
  fi
  find "$PROGRESS_ROOT" -type f -name '*.lean' \
      -exec shasum -a 256 {} + | LC_ALL=C sort | shasum -a 256 | awk '{print $1}'
}

progress_guard_enabled() {
  [[ -d "$LOCK_DIR" ]] && ((ONCE == 0))
}

emit_bounded_section() {
  local section_file="$1"
  local line_limit="$2"
  local retain_mode="$3"
  local section_lines retained_lines

  [[ -s "$section_file" ]] || return 0
  section_lines="$(wc -l < "$section_file" | tr -d '[:space:]')"
  [[ "$section_lines" =~ ^[0-9]+$ ]] || section_lines=0
  if ((section_lines <= line_limit)); then
    cat "$section_file"
  elif [[ "$retain_mode" == tail ]]; then
    retained_lines=$((line_limit - 2))
    sed -n '1p' "$section_file"
    printf '[Runner omitted %s older lines from this section.]\n' \
      "$((section_lines - line_limit + 2))"
    tail -n "$retained_lines" "$section_file"
  else
    retained_lines=$((line_limit - 1))
    head -n "$retained_lines" "$section_file"
    printf '[Runner omitted %s later lines from this section.]\n' \
      "$((section_lines - retained_lines))"
  fi
}

build_roadmap_action() {
  local output_file="$1"
  local output_tmp="$output_file.tmp.$$"
  local heading_count action_lines

  [[ -r "$ROADMAP_FILE" ]] || {
    printf 'runner roadmap is unavailable: %s\n' "$ROADMAP_FILE" >&2
    return 1
  }
  heading_count="$(awk '$0 == "## Immediate Mathematical Action" { n++ }
    END { print n + 0 }' "$ROADMAP_FILE")" || return 1
  [[ "$heading_count" == 1 ]] || {
    printf 'runner roadmap must contain exactly one Immediate Mathematical Action section: %s\n' \
      "$ROADMAP_FILE" >&2
    return 1
  }
  awk '
    $0 == "## Immediate Mathematical Action" { capture = 1 }
    capture {
      if (printed && /^## /) exit
      print
      printed = 1
    }
  ' "$ROADMAP_FILE" > "$output_tmp" || return 1
  action_lines="$(wc -l < "$output_tmp" | tr -d '[:space:]')" || return 1
  if [[ ! "$action_lines" =~ ^[0-9]+$ ]] || ((action_lines < 2)); then
    printf 'runner roadmap Immediate Mathematical Action is empty: %s\n' \
      "$ROADMAP_FILE" >&2
    rm -f "$output_tmp"
    return 1
  fi
  if ((action_lines > ROADMAP_MAX_LINES)); then
    printf 'runner roadmap Immediate Mathematical Action exceeds %s lines: %s\n' \
      "$ROADMAP_MAX_LINES" "$ROADMAP_FILE" >&2
    rm -f "$output_tmp"
    return 1
  fi
  mv -f "$output_tmp" "$output_file"
}

validate_roadmap_action() {
  local validation_file

  validation_file="$(mktemp "${TMPDIR:-/private/tmp}/vasiu-runner-roadmap.XXXXXX")" || \
    return 1
  if build_roadmap_action "$validation_file"; then
    rm -f "$validation_file"
    return 0
  fi
  rm -f "$validation_file" "$validation_file.tmp.$$"
  return 1
}

build_source_audit_guard() {
  local output_file="$1"
  local boundary_tmp="$active_cycle_dir/source-audit-boundary.tmp"
  local rank_two_tmp="$active_cycle_dir/source-audit-rank-two.tmp"
  local transfer_tmp="$active_cycle_dir/source-audit-transfer.tmp"
  local canonical_index_tmp="$active_cycle_dir/source-audit-canonical-index.tmp"
  local principal_level_tmp="$active_cycle_dir/source-audit-principal-level.tmp"
  local has_issue=0

  : > "$output_file"
  ((SOURCE_AUDIT_GUARD)) || return 0

  if [[ -r "$GOOD_EMBEDDING_SOURCE_FILE" ]]; then
    awk '/def rankTwoBoundary/,/theorem exactClosure_isReductiveWithRespectTo/' \
      "$GOOD_EMBEDDING_SOURCE_FILE" > "$boundary_tmp" || return 1
    if grep -Fq 'Function.Bijective embedding.f' "$boundary_tmp"; then
      has_issue=1
      cat >> "$output_file" <<'EOF'
## Source-derived audit guard

MANDATORY SOURCE-SEMANTICS REPAIR BEFORE LATER ROADMAP WORK:
The live `StandardModularGoodEmbedding.rankTwoBoundary` still defines the
source-facing good-embedding predicate by `Function.Bijective embedding.f`.
Do not treat Gate 3C as source-faithfully closed from this definition alone.
Replace it by the actual Va3 §5.1/§5.8.1 rank-two good-embedding condition, or
isolate the narrow exact source theorem genuinely required at the modular
indices. Preserve the already removed caller `E`, reductivity premise, and
caller Corollary 5.8.6 inputs; do not move them into another structure.
EOF
    fi
  fi

  if [[ -r "$TRANSFER_SOURCE_FILE" ]]; then
    awk '/^structure CorrectedPreabelianTransferData /,/^namespace CorrectedPreabelianTransferData/' \
      "$TRANSFER_SOURCE_FILE" > "$transfer_tmp" || return 1
    if ! grep -Eq '^[[:space:]]+targetIntegralModel_isUnramifiedAtP[[:space:]]*:' \
        "$transfer_tmp"; then
      if ((has_issue == 0)); then
        printf '%s\n\n' '## Source-derived audit guard' >> "$output_file"
      fi
      has_issue=1
      cat >> "$output_file" <<'EOF'
MANDATORY SOURCE-API REPAIR:
The live `CorrectedPreabelianTransferData` structure still has no exact
`targetIntegralModel_isUnramifiedAtP` field. The existing
`targetPAdicLevel_isHyperspecial` field only identifies a subgroup with model
integral points and does not certify smoothness, reductive geometric fibres,
or the generic fibre. Add the smallest honest dependent certificate and
instantiate it internally on the modular path; do not add a new modular caller
assumption.
EOF
    fi
  fi

  if [[ -r "$RANK_TWO_GOOD_EMBEDDING_SOURCE_FILE" ]]; then
    awk '/noncomputable def genericMap /,/noncomputable def genericImageIdeal /' \
      "$RANK_TWO_GOOD_EMBEDDING_SOURCE_FILE" > "$rank_two_tmp" || return 1
    if ! grep -Fq 'D.form' "$rank_two_tmp" || ! grep -Fq 'D.basis' "$rank_two_tmp"; then
      if ((has_issue == 0)); then
        printf '%s\n\n' '## Source-derived audit guard' >> "$output_file"
      fi
      has_issue=1
      cat >> "$output_file" <<'EOF'
MANDATORY RANK-TWO SEMANTIC HARDENING:
The live `Va3RankTwoGoodEmbedding.genericMap` still does not visibly consume
the actual enveloping datum's `D.form` and `D.basis`. Prove the represented
based `GSp(D.M,D.form) ≅ GL₂/D.R` theorem and route the generic map through it.
This is one focused hardening theorem; do not reopen Gate 3C or replace the
kernel-contraction calculation by another certificate structure.
EOF
    fi
  fi

  if [[ -r "$PRINCIPAL_LEVEL_SOURCE_FILE" ]]; then
    awk '/def ModularPrincipalLevelIndex/,/theorem ModularPrincipalLevelIndex.ne_zero/' \
      "$PRINCIPAL_LEVEL_SOURCE_FILE" > "$principal_level_tmp" || return 1
  fi

  if [[ -r "$CANONICAL_INDEX_SOURCE_FILE" ]]; then
    awk '/def principalComplexIndex/,/^end StandardModularCanonicalModel/' \
      "$CANONICAL_INDEX_SOURCE_FILE" > "$canonical_index_tmp" || return 1
  fi

  if [[ ! -r "$PRINCIPAL_LEVEL_SOURCE_FILE" ]] || \
      ! grep -Fq 'Nat.Coprime N p' "$principal_level_tmp" || \
      [[ ! -r "$PRIME_TO_P_NEATNESS_SOURCE_FILE" ]] || \
      ! grep -Fq 'def IsConjugateRationallyTorsionFreeLevel' \
        "$PRIME_TO_P_NEATNESS_SOURCE_FILE" || \
      ! grep -Fq 'standardModularCoverPrimeToPLevelThree_isConjugateRationallyTorsionFree' \
        "$PRIME_TO_P_NEATNESS_SOURCE_FILE" || \
      [[ ! -r "$CANONICAL_INDEX_SOURCE_FILE" ]] || \
      ! grep -Fq 'level := standardModularCoverPrimeToPFiniteAdelicLevel' \
        "$canonical_index_tmp" || \
      ! grep -Fq 'principalComplexIndex_level_isConjugateRationallyTorsionFree' \
        "$canonical_index_tmp" || \
      [[ ! -r "$LITERAL_SEMANTICS_SOURCE_FILE" ]] || \
      ! grep -Fq 'standardModularCoverPrimeToPFiniteAdelicLevel' \
        "$LITERAL_SEMANTICS_SOURCE_FILE" || \
      ! grep -Fq 'standardModularAdjointPrimeToPFiniteAdelicLevel' \
        "$LITERAL_SEMANTICS_SOURCE_FILE" || \
      ! grep -Fq 'toricTargetPrimeToPFiniteAdelicLevel' \
        "$LITERAL_SEMANTICS_SOURCE_FILE" || \
      [[ ! -r "$M1_PRODUCTION_SOURCE_FILE" ]] || \
      ! grep -Fq 'standardModularCoverPrimeToPFiniteAdelicLevel' \
        "$M1_PRODUCTION_SOURCE_FILE" || \
      ! grep -Fq 'standardModularAdjointPrimeToPFiniteAdelicLevel' \
        "$M1_PRODUCTION_SOURCE_FILE" || \
      ! grep -Fq 'toricTargetPrimeToPFiniteAdelicLevel' \
        "$M1_PRODUCTION_SOURCE_FILE"; then
      if ((has_issue == 0)); then
        printf '%s\n\n' '## Source-derived audit guard' >> "$output_file"
      fi
      has_issue=1
      cat >> "$output_file" <<'EOF'
MANDATORY PRODUCTION-LEVEL REPAIR BEFORE CANONICAL-MODEL WORK:
The live sources do not yet jointly exhibit every required fine-level fact:
an index carrying `Nat.Coprime N p`, the exact assembled `H_p K^p(3)` level,
the all-conjugates rational torsion-freeness theorem, its attachment to
`principalComplexIndex`, and consumption of the cover/adjoint/target fine
levels by both `ModularCurveLiteralSemantics` and `M1Production`. Direct
rational torsion-freeness is not a substitute for the all-conjugates theorem.
Repair the first missing exact source fact before canonical-model work.
EOF
  fi

  if [[ ! -r "$FINE_LEVEL_THREE_SCHEME_SOURCE_FILE" ]] || \
      ! grep -Fq 'noncomputable def scheme : RationalScheme' \
        "$FINE_LEVEL_THREE_SCHEME_SOURCE_FILE" || \
      ! grep -Fq 'def universalCurve : WeierstrassCurve CoordinateRing' \
        "$FINE_LEVEL_THREE_SCHEME_SOURCE_FILE" || \
      ! grep -Fq 'theorem universalCurve_isElliptic' \
        "$FINE_LEVEL_THREE_SCHEME_SOURCE_FILE" || \
      ! grep -Fq 'theorem firstLevelPoint_psiThree' \
        "$FINE_LEVEL_THREE_SCHEME_SOURCE_FILE" || \
      ! grep -Fq 'theorem secondLevelPoint_psiThree' \
        "$FINE_LEVEL_THREE_SCHEME_SOURCE_FILE" || \
      ! grep -Fq 'theorem levelPoints_ne' \
        "$FINE_LEVEL_THREE_SCHEME_SOURCE_FILE"; then
    if ((has_issue == 0)); then
      printf '%s\n\n' '## Source-derived audit guard' >> "$output_file"
    fi
    has_issue=1
    cat >> "$output_file" <<'EOF'
MANDATORY FIXED-SCHEME PREREQUISITE REPAIR:
The live sources no longer exhibit the fixed nonzero affine level-three
scheme, its elliptic universal family, and the two distinct universal
three-division sections proved in
`StandardModularFineLevelThreeScheme`. Restore or repair that focused
mathematics before attempting the canonical-model characterization. Do not
replace it by `ModelGeometryBoundary.genericShimuraVariety` or a caller field.
EOF
  else
    cat >> "$output_file" <<'EOF'
## Source-derived completed prerequisite

The live `StandardModularFineLevelThreeScheme` already constructs the fixed
nonzero affine level-three scheme, its elliptic universal family, and two
distinct sections on `Psi_3`. Reuse this object; do not reconstruct another
arbitrary scheme. Gate 3E remains open. The 4e159af audit found that subgroup
fixedness does not define a genuine special pair and that the former
all-pairs reciprocity certificate forces trivial Galois action. First follow
docs/CANONICAL_MODEL_CONTRACT_REPAIR.md. Reuse the proved exact centralizer
Hodge lift, identity/scalar exclusion, actual standard cocharacter coefficient
field Q(i), represented complex torus splitting, standard represented pair,
generic geometric-Frobenius convention adapter, and cocharacter descent to
Q(i) in ModularCurveCMCocharacterDescent. The ordered one-third-period points,
full three-torsion basis, and fixed-scheme coordinate-ring map with curve and
both section equations are proved in StandardModularMarkedPeriodComparison.
Reuse periodThreeTorsionEquiv and markedPeriodClassifyingMap_spec.
Next descend through the exact principal-level quotient without discarding
the finite-adelic marking. General CM arithmetic is not a prerequisite for
this geometric bridge. Port Artin only at an identified arithmetic consumer;
the donor presupposes an abelian extension, not a constructed modular-point field.
The norm and Artin constructions alone do not prove the CM Galois equation. Do not restore the
retired contract or count its removal as a proved canonical-model theorem.
Reuse existing exact-order, coordinate-moduli and FLT period-order results;
do not mistake them for intrinsic elliptic-family or geometric kernel
identifications. After contract repair, resume the marked adelic comparison
with the explicit inverse Miller/component convention, then genuine Hecke,
reciprocity and uniqueness proofs. Production counters remain unchanged.
EOF
  fi

  if ((has_issue)); then
    cat >> "$output_file" <<'EOF'

The mandatory repair paragraphs above are source-pattern driven and disappear
automatically once the offending live-source patterns are repaired. Until
then they override any roadmap sentence claiming the corresponding
source-faithful gate is closed.
EOF
  fi
}

write_cycle_context() {
  local context_dir context_tmp checkpoint_tmp checkpoint_lines
  local section_prefix bounded_checkpoint_tmp retained_tail_lines
  local header_budget progress_budget frontier_budget failed_budget
  local verification_budget next_budget last_message_lines roadmap_brief_tmp
  local audit_guard_tmp begin_count end_count

  context_dir="$(dirname "$CONTEXT_FILE")" || return 1
  context_tmp="$CONTEXT_FILE.tmp.$$"
  checkpoint_tmp="$active_cycle_dir/current-checkpoint.md"
  section_prefix="$active_cycle_dir/checkpoint-section"
  bounded_checkpoint_tmp="$active_cycle_dir/bounded-current-checkpoint.md"
  roadmap_brief_tmp="$active_cycle_dir/roadmap-brief.md"
  audit_guard_tmp="$active_cycle_dir/source-audit-guard.md"
  mkdir -p "$context_dir" || return 1

  build_roadmap_action "$roadmap_brief_tmp" || return 1
  build_source_audit_guard "$audit_guard_tmp" || return 1

  if [[ -r "$TASK_STATE_FILE" ]]; then
    begin_count="$(grep -Fc '<!-- VASIU_RUNNER_CURRENT_CHECKPOINT_BEGIN -->' "$TASK_STATE_FILE" || true)"
    end_count="$(grep -Fc '<!-- VASIU_RUNNER_CURRENT_CHECKPOINT_END -->' "$TASK_STATE_FILE" || true)"
    if [[ "$begin_count" == 1 && "$end_count" == 1 ]]; then
      awk '
        /<!-- VASIU_RUNNER_CURRENT_CHECKPOINT_BEGIN -->/ { capture = 1; next }
        /<!-- VASIU_RUNNER_CURRENT_CHECKPOINT_END -->/ { capture = 0; exit }
        capture { print }
      ' "$TASK_STATE_FILE" > "$checkpoint_tmp" || return 1
    else
    awk '
      function clear_current(i) {
        for (i in current) delete current[i]
      }
      function clear_best(i) {
        for (i in best) delete best[i]
      }
      function finish_section(i) {
        if (current_lines > 0 && has_frontier && has_next) {
          clear_best()
          best_lines = current_lines
          for (i = 1; i <= current_lines; i++) best[i] = current[i]
        }
      }
      NR <= 5 { header[NR] = $0 }
      /^## / {
        finish_section()
        clear_current()
        current_lines = 0
        has_frontier = 0
        has_next = 0
        capture = 1
      }
      capture {
        current[++current_lines] = $0
        if ($0 ~ /^Exact current theorem\/frontier:/) has_frontier = 1
        if ($0 ~ /^Exact next mathematical action:/) has_next = 1
      }
      END {
        finish_section()
        for (i = 1; i <= 5; i++) if (i in header) print header[i]
        if (best_lines > 0) {
          print ""
          for (i = 1; i <= best_lines; i++) print best[i]
        }
      }
    ' "$TASK_STATE_FILE" > "$checkpoint_tmp" || return 1
    fi
    checkpoint_lines="$(wc -l < "$checkpoint_tmp" | tr -d '[:space:]')" || \
      return 1
    if [[ ! "$checkpoint_lines" =~ ^[0-9]+$ ]] || ((checkpoint_lines <= 5)); then
      sed -n "1,${CONTEXT_MAX_LINES}p" "$TASK_STATE_FILE" > "$checkpoint_tmp" || \
        return 1
      checkpoint_lines="$(wc -l < "$checkpoint_tmp" | tr -d '[:space:]')" || \
        return 1
    fi
  else
    printf 'TASK_STATE source is unavailable: %s\n' "$TASK_STATE_FILE" \
      > "$checkpoint_tmp" || return 1
    checkpoint_lines=1
  fi

  if ((checkpoint_lines > CONTEXT_MAX_LINES)); then
    if ((CONTEXT_MAX_LINES >= 96)); then
      awk -v prefix="$section_prefix" '
        BEGIN { section = "header" }
        /^Mathematical\/API progress:/ { section = "progress" }
        /^Exact current theorem\/frontier:/ { section = "frontier" }
        /^Failed approaches/ { section = "failed" }
        /^Verification level:/ { section = "verification" }
        /^Exact next mathematical action:/ { section = "next" }
        { print >> (prefix "." section) }
      ' "$checkpoint_tmp" || return 1

      if [[ -s "$section_prefix.frontier" && -s "$section_prefix.next" ]]; then
        header_budget=$((CONTEXT_MAX_LINES / 5))
        progress_budget=$((CONTEXT_MAX_LINES / 5))
        frontier_budget=$((CONTEXT_MAX_LINES / 6))
        failed_budget=$((CONTEXT_MAX_LINES / 8))
        verification_budget=$((CONTEXT_MAX_LINES / 6))
        next_budget=$((CONTEXT_MAX_LINES / 10))
        {
          emit_bounded_section "$section_prefix.header" "$header_budget" head
          printf '\n'
          emit_bounded_section "$section_prefix.progress" "$progress_budget" tail
          printf '\n'
          emit_bounded_section "$section_prefix.frontier" "$frontier_budget" head
          printf '\n'
          emit_bounded_section "$section_prefix.failed" "$failed_budget" tail
          printf '\n'
          emit_bounded_section "$section_prefix.verification" \
            "$verification_budget" tail
          printf '\n'
          emit_bounded_section "$section_prefix.next" "$next_budget" head
        } > "$bounded_checkpoint_tmp" || return 1
      else
        retained_tail_lines=$((CONTEXT_MAX_LINES - 7))
        {
          sed -n '1,6p' "$checkpoint_tmp"
          printf '\n[Runner omitted %s older checkpoint lines; retaining the newest %s lines.]\n\n' \
            "$((checkpoint_lines - CONTEXT_MAX_LINES))" "$retained_tail_lines"
          tail -n "$retained_tail_lines" "$checkpoint_tmp"
        } > "$bounded_checkpoint_tmp" || return 1
      fi
    else
      retained_tail_lines=$((CONTEXT_MAX_LINES - 7))
      {
        sed -n '1,6p' "$checkpoint_tmp"
        printf '\n[Runner omitted %s older checkpoint lines; retaining the newest %s lines.]\n\n' \
          "$((checkpoint_lines - CONTEXT_MAX_LINES))" "$retained_tail_lines"
        tail -n "$retained_tail_lines" "$checkpoint_tmp"
      } > "$bounded_checkpoint_tmp" || return 1
    fi
  else
    cp "$checkpoint_tmp" "$bounded_checkpoint_tmp" || return 1
  fi

  [[ -r "$roadmap_brief_tmp" && -r "$bounded_checkpoint_tmp" ]] || return 1

  {
    printf '# Bounded Vasiu runner handoff\n\n'
    printf 'Generated: %s\n\n' "$(date -u '+%Y-%m-%dT%H:%M:%SZ')"
    printf 'This is the single current-cycle bootstrap. Do not reopen it or read historical state wholesale. Live Lean source remains authoritative.\n\n'
    if [[ -s "$audit_guard_tmp" ]]; then
      cat "$audit_guard_tmp"
      printf '\n'
    fi
    printf '## Roadmap immediate action\n\n'
    cat "$roadmap_brief_tmp"
    printf '\n'
    if [[ -r "$LAST_POSTCHECK_FILE" && -s "$LAST_POSTCHECK_FILE" ]]; then
      printf '## Previous runner-owned postcheck failure

```text
'
      tail -n 80 "$LAST_POSTCHECK_FILE"
      printf '```

'
    fi
    if [[ -r "$LAST_MESSAGE_FILE" && -s "$LAST_MESSAGE_FILE" ]]; then
      printf '## Previous successful cycle summary\n\n'
      last_message_lines="$(wc -l < "$LAST_MESSAGE_FILE" | tr -d '[:space:]')"
      if [[ "$last_message_lines" =~ ^[0-9]+$ ]] && \
          ((last_message_lines > LAST_MESSAGE_MAX_LINES)); then
        sed -n '1,4p' "$LAST_MESSAGE_FILE"
        printf '\n[Runner omitted %s middle summary lines.]\n\n' \
          "$((last_message_lines - LAST_MESSAGE_MAX_LINES + 2))"
        tail -n "$((LAST_MESSAGE_MAX_LINES - 6))" "$LAST_MESSAGE_FILE"
      else
        cat "$LAST_MESSAGE_FILE"
      fi
      printf '\n'
    fi
    printf '## Newest complete TASK_STATE checkpoint\n\n'
    cat "$bounded_checkpoint_tmp"
    printf '\n## Bounded working-tree summary\n\n```text\n'
    git -C "$ROOT_DIR" status --short | sed -n '1,120p' || true
    printf '```\n\n## Recent commit subjects\n\n```text\n'
    git -C "$ROOT_DIR" log -8 --oneline --decorate 2>/dev/null || true
    printf '```\n'
  } > "$context_tmp" || return 1
  mv -f "$context_tmp" "$CONTEXT_FILE" || return 1
  rm -f "$checkpoint_tmp" "$bounded_checkpoint_tmp" "$roadmap_brief_tmp" \
    "$audit_guard_tmp" "$active_cycle_dir/source-audit-boundary.tmp" \
    "$active_cycle_dir/source-audit-transfer.tmp" "$section_prefix.header" "$section_prefix.progress" \
    "$section_prefix.frontier" "$section_prefix.failed" \
    "$section_prefix.verification" "$section_prefix.next" || return 1
}

build_cycle_prompt() {
  local no_progress_streak last_cycle_outcome deep_threshold

  no_progress_streak="$(read_epoch_file "$LOCK_DIR/no_progress_streak")"
  last_cycle_outcome="$(cat "$LOCK_DIR/last_cycle_outcome" 2>/dev/null || true)"
  deep_threshold=$((MAX_NO_PROGRESS_CYCLES + DEEP_RECOVERY_CYCLES))
  printf '%s\n\n' "$RUNNER_PROMPT"
  printf 'BOUNDED RUNNER HANDOFF FOR THIS CYCLE: read `%s` before acting. Do not replace this bounded bootstrap with a wholesale read of the historical state files.\n' \
    "$CONTEXT_FILE"
  if [[ "$last_cycle_outcome" == postcheck-failure ]]; then
    printf '\n%s\n' "MANDATORY POSTCHECK-REPAIR MODE: the previous cycle changed Lean source but the runner-owned production postcheck failed. Read the bounded postcheck tail in the handoff, repair that exact failure first, and do not advance the roadmap until the production root passes."
  fi
  if ((no_progress_streak == 0)); then
    return 0
  fi
  printf '\n'
  if ((no_progress_streak < MAX_NO_PROGRESS_CYCLES)); then
    printf '%s\n' "MANDATORY STALL-RECOVERY MODE: the previous ${no_progress_streak} successful Codex cycle(s) changed no Lean source under RequestProject. Do not repeat source/API searches, obstruction probes, false-boundary examples, signature recounts, or another TASK_STATE-only report. Use the already-recorded findings. Implement the first honest focused prerequisite in RequestProject and run its focused Lean check."
  else
    printf '%s\n' "DEEP STALL-RECOVERY MODE: ${no_progress_streak} consecutive successful cycles have changed no Lean source. Do not attack the identical proof shape again. Move exactly one dependency backward on the SAME roadmap edge, prove the nearest independently useful prerequisite, wire it toward the blocked theorem, and check it. Do not switch projects or unrelated stages. The runner will enter a ${STALL_COOLDOWN_SECONDS}s cooldown after ${deep_threshold} source-neutral cycles instead of terminating permanently."
  fi
}

run_production_postcheck() {
  local postcheck_log="$STATE_DIR/vasiu-target-m-postcheck.current.log"
  local postcheck_status

  ((POSTCHECK_ENABLED)) || {
    rm -f "$LAST_POSTCHECK_FILE"
    return 0
  }
  log_line "Running runner-owned postcheck: lake env lean $POSTCHECK_TARGET"
  set +e
  (
    cd "$ROOT_DIR" || exit 127
    env PATH="$RUNNER_BIN_DIR:$PATH" \
      VASIU_REAL_LAKE_BIN="$real_lake_bin" \
      VASIU_LAKE_GUARD_STATE_DIR="$STATE_DIR/lake-guard" \
      VASIU_LAKE_GUARD_PROJECT_ROOT="$ROOT_DIR" \
      lake env lean "$POSTCHECK_TARGET"
  ) > "$postcheck_log" 2>&1
  postcheck_status=$?
  set -e
  if ((postcheck_status == 0)); then
    rm -f "$LAST_POSTCHECK_FILE" "$postcheck_log"
    log_line "Runner-owned production postcheck passed"
    return 0
  fi
  {
    printf 'postcheck_status=%s target=%s time=%s
' \
      "$postcheck_status" "$POSTCHECK_TARGET" "$(date -u '+%Y-%m-%dT%H:%M:%SZ')"
    tail -n 80 "$postcheck_log"
  } > "$LAST_POSTCHECK_FILE"
  rm -f "$postcheck_log"
  log_line "Runner-owned production postcheck failed with status $postcheck_status"
  return "$postcheck_status"
}

prune_verified_checkpoints() {
  local checkpoint_count remove_count checkpoint_path i
  local -a checkpoint_paths=()
  [[ -d "$CHECKPOINT_ROOT" ]] || return 0
  while IFS= read -r checkpoint_path; do
    checkpoint_paths+=("$checkpoint_path")
  done < <(find "$CHECKPOINT_ROOT" -mindepth 1 -maxdepth 1 -type d -print | LC_ALL=C sort)
  checkpoint_count=${#checkpoint_paths[@]}
  ((checkpoint_count > CHECKPOINT_MAX_COUNT)) || return 0
  remove_count=$((checkpoint_count - CHECKPOINT_MAX_COUNT))
  for ((i = 0; i < remove_count; i++)); do
    rm -rf "${checkpoint_paths[$i]}"
  done
}

create_verified_checkpoint() {
  local checkpoint_id checkpoint_dir path
  mkdir -p "$CHECKPOINT_ROOT"
  checkpoint_id="$(date -u '+%Y%m%dT%H%M%SZ').$$"
  checkpoint_dir="$(mktemp -d "$CHECKPOINT_ROOT/${checkpoint_id}.XXXXXX")" || return 1
  mkdir -p "$checkpoint_dir/untracked"
  git -C "$ROOT_DIR" rev-parse HEAD > "$checkpoint_dir/head.txt" 2>/dev/null || true
  git -C "$ROOT_DIR" status --short > "$checkpoint_dir/status.txt" 2>/dev/null || true
  git -C "$ROOT_DIR" diff --binary > "$checkpoint_dir/worktree.patch" 2>/dev/null || true
  git -C "$ROOT_DIR" diff --cached --binary > "$checkpoint_dir/index.patch" 2>/dev/null || true
  lean_source_fingerprint > "$checkpoint_dir/requestproject-lean.sha256"
  printf 'verified_postcheck_target=%s
created=%s
' \
    "$POSTCHECK_TARGET" "$(date -u '+%Y-%m-%dT%H:%M:%SZ')" > "$checkpoint_dir/metadata.txt"
  [[ -s "$LAST_MESSAGE_FILE" ]] && cp "$LAST_MESSAGE_FILE" "$checkpoint_dir/last-message.md"
  while IFS= read -r -d '' path; do
    case "$path" in
      RequestProject/*.lean|docs/*.md|scripts/*.sh|TASK_STATE.md|CURRENT_FRONTIER.md|PROJECT_STATUS.md|MATH_FIRST_DIRECTIVE.md|AGENTS.md)
        mkdir -p "$checkpoint_dir/untracked/$(dirname "$path")"
        cp -p "$ROOT_DIR/$path" "$checkpoint_dir/untracked/$path" 2>/dev/null || true
        ;;
    esac
  done < <(git -C "$ROOT_DIR" ls-files --others --exclude-standard -z 2>/dev/null || true)
  printf '%s
' "$checkpoint_dir" > "$STATE_DIR/vasiu-target-m-latest-checkpoint"
  prune_verified_checkpoints
  log_line "Saved verified rollback checkpoint: $checkpoint_dir"
}

reset_failure_streak() {
  [[ -d "$LOCK_DIR" ]] && printf '0
' > "$LOCK_DIR/failure_streak"
}

next_failure_backoff() {
  local failure_streak delay exponent
  failure_streak="$(read_epoch_file "$LOCK_DIR/failure_streak")"
  failure_streak=$((failure_streak + 1))
  printf '%s
' "$failure_streak" > "$LOCK_DIR/failure_streak"
  if ((FAILURE_RETRY_SECONDS == 0)); then
    printf '0'
    return 0
  fi
  delay="$FAILURE_RETRY_SECONDS"
  exponent=1
  while ((exponent < failure_streak)); do
    if ((FAILURE_BACKOFF_MAX_SECONDS > 0 && delay >= FAILURE_BACKOFF_MAX_SECONDS)); then
      delay="$FAILURE_BACKOFF_MAX_SECONDS"
      break
    fi
    delay=$((delay * 2))
    exponent=$((exponent + 1))
  done
  if ((FAILURE_BACKOFF_MAX_SECONDS > 0 && delay > FAILURE_BACKOFF_MAX_SECONDS)); then
    delay="$FAILURE_BACKOFF_MAX_SECONDS"
  fi
  printf '%s' "$delay"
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
      "$active_cycle_dir/activity_sequence" \
      "$active_cycle_dir/last-message.md" \
      "$active_cycle_dir/current-checkpoint.md" \
      "$active_cycle_dir/bounded-current-checkpoint.md" \
      "$active_cycle_dir/roadmap-brief.md" \
      "$active_cycle_dir/source-audit-guard.md" \
      "$active_cycle_dir/source-audit-boundary.tmp" \
      "$active_cycle_dir/source-audit-transfer.tmp" \
      "$active_cycle_dir/roadmap-brief.md.tmp.$$" \
      "$active_cycle_dir/roadmap-brief.md.plan.$$" \
      "$active_cycle_dir/roadmap-brief.md.titles.$$" \
      "$active_cycle_dir/roadmap-brief.md.section.$$" \
      "$active_cycle_dir/checkpoint-section.header" \
      "$active_cycle_dir/checkpoint-section.progress" \
      "$active_cycle_dir/checkpoint-section.frontier" \
      "$active_cycle_dir/checkpoint-section.failed" \
      "$active_cycle_dir/checkpoint-section.verification" \
      "$active_cycle_dir/checkpoint-section.next"
    rmdir "$active_cycle_dir" 2>/dev/null || true
  fi
  rm -f "$CONTEXT_FILE.tmp.$$"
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
  local fifo_path activity_file telemetry_activity_file cycle_last_message_file
  local activity_sequence last_activity_sequence=0
  local effective_prompt source_fingerprint_before source_fingerprint_after
  local no_progress_streak deep_threshold progress_guard=0

  rotate_file_if_needed "$LOG_FILE"
  mkdir -p "$STATE_DIR"
  mkdir -p "$ROOT_DIR/.codex-runs/probes"
  active_cycle_dir="$STATE_DIR/vasiu-target-m-cycle.$$.$(date +%s)"
  mkdir "$active_cycle_dir"
  fifo_path="$active_cycle_dir/events.fifo"
  activity_file="$active_cycle_dir/activity_sequence"
  cycle_last_message_file="$active_cycle_dir/last-message.md"
  telemetry_activity_file=""
  mkfifo "$fifo_path"
  cycle_started="$(date +%s)"
  last_activity="$cycle_started"
  printf '0\n' > "$activity_file"
  if [[ -d "$LOCK_DIR" ]]; then
    telemetry_activity_file="$LOCK_DIR/last_activity_epoch"
    printf '%s\n' "$cycle_started" > "$LOCK_DIR/cycle_started_epoch"
    printf '%s\n' "$cycle_started" > "$telemetry_activity_file"
  fi
  if ! write_cycle_context; then
    log_line "Runner configuration error: roadmap execution plan is invalid"
    cleanup_cycle_files
    active_cycle_dir=""
    return "$CONFIG_ERROR_STATUS"
  fi
  effective_prompt="$(build_cycle_prompt)"
  if progress_guard_enabled; then
    progress_guard=1
    source_fingerprint_before="$(lean_source_fingerprint)"
  fi

  log_line "Starting one Vasiu Target M continuation cycle"
  stream_cycle_output "$fifo_path" "$activity_file" &
  active_reader_pid=$!
  set -m
  (
    cd "$ROOT_DIR" || exit 127
    exec env \
      PATH="$RUNNER_BIN_DIR:$PATH" \
      VASIU_REAL_LAKE_BIN="$real_lake_bin" \
      VASIU_LAKE_GUARD_STATE_DIR="$STATE_DIR/lake-guard" \
      VASIU_LAKE_GUARD_PROJECT_ROOT="$ROOT_DIR" \
      "$CODEX_BIN" exec "${CODEX_EXEC_ARGS[@]}" \
      --output-last-message "$cycle_last_message_file" "$effective_prompt"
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
    activity_sequence="$(read_epoch_file "$activity_file")"
    if [[ "$activity_sequence" != "$last_activity_sequence" ]]; then
      last_activity_sequence="$activity_sequence"
      last_activity="$now"
      if [[ -n "$telemetry_activity_file" && -d "$LOCK_DIR" ]]; then
        printf '%s\n' "$now" > "$telemetry_activity_file"
      fi
    fi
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
  if ((cycle_status == 0)) && [[ -s "$cycle_last_message_file" ]]; then
    mv -f "$cycle_last_message_file" "$LAST_MESSAGE_FILE"
  fi
  active_cycle_pid=""
  active_reader_pid=""
  cleanup_cycle_files
  active_cycle_dir=""

  if ((cycle_status == 0 && progress_guard == 1)); then
    source_fingerprint_after="$(lean_source_fingerprint)"
    if [[ "$source_fingerprint_after" != "$source_fingerprint_before" ]]; then
      if run_production_postcheck; then
        printf '0
' > "$LOCK_DIR/no_progress_streak"
        printf '0
' > "$LOCK_DIR/stall_cooldown_count"
        printf 'lean-source-verified
' > "$LOCK_DIR/last_cycle_outcome"
        reset_failure_streak
        create_verified_checkpoint
        log_line "Cycle finished with a verified RequestProject Lean source delta; source-activity and stall counters reset"
      else
        printf 'postcheck-failure
' > "$LOCK_DIR/last_cycle_outcome"
        cycle_status="$POSTCHECK_FAILURE_STATUS"
      fi
    else
      no_progress_streak="$(read_epoch_file "$LOCK_DIR/no_progress_streak")"
      no_progress_streak=$((no_progress_streak + 1))
      printf '%s
' "$no_progress_streak" > "$LOCK_DIR/no_progress_streak"
      deep_threshold=$((MAX_NO_PROGRESS_CYCLES + DEEP_RECOVERY_CYCLES))
      if ((no_progress_streak >= deep_threshold)); then
        printf 'source-neutral-stall
' > "$LOCK_DIR/last_cycle_outcome"
        log_line "Source-neutral stall: ${no_progress_streak}/${deep_threshold} consecutive successful cycles changed no RequestProject Lean source"
        cycle_status="$MATHEMATICAL_STALL_STATUS"
      elif ((no_progress_streak >= MAX_NO_PROGRESS_CYCLES)); then
        printf 'deep-recovery-required
' > "$LOCK_DIR/last_cycle_outcome"
        log_line "Cycle remains source-neutral (${no_progress_streak}/${deep_threshold}); deep same-edge recovery mode is next"
        cycle_status="$DEEP_RECOVERY_STATUS"
      else
        printf 'no-lean-source-activity
' > "$LOCK_DIR/last_cycle_outcome"
        log_line "Cycle completed without a RequestProject Lean source delta (${no_progress_streak}/${deep_threshold}); mandatory recovery mode is next"
        cycle_status="$NO_PROGRESS_STATUS"
      fi
    fi
  elif ((cycle_status == 0)); then
    log_line "One-shot cycle finished successfully; persistent mathematical progress guard was not active"
  elif ((cycle_status == 124)); then
    [[ -d "$LOCK_DIR" ]] && printf 'idle-timeout\n' > "$LOCK_DIR/last_cycle_outcome"
    log_line "Cycle stopped after ${IDLE_TIMEOUT_SECONDS}s without a Codex event"
  elif ((cycle_status == 125)); then
    [[ -d "$LOCK_DIR" ]] && printf 'hard-timeout\n' > "$LOCK_DIR/last_cycle_outcome"
    log_line "Cycle stopped at the ${HARD_TIMEOUT_SECONDS}s hard runtime limit"
  else
    [[ -d "$LOCK_DIR" ]] && printf 'command-failure\n' > "$LOCK_DIR/last_cycle_outcome"
    log_line "Cycle failed with exit status $cycle_status"
  fi
  return "$cycle_status"
}

run_worker() {
  local cycle_status cycle_outcome failure_delay

  if [[ -d "$LOCK_DIR" ]]; then
    printf '%s\n' "$$" > "$LOCK_DIR/worker_pid"
  fi
  trap worker_exit_cleanup EXIT
  trap 'worker_signal_exit 130' INT
  trap 'worker_signal_exit 143' TERM
  trap 'worker_signal_exit 129' HUP
  prepare_lake_guard
  record_codex_metadata
  log_line "Worker started with PID $$; idle watchdog ${IDLE_TIMEOUT_SECONDS}s; hard limit ${HARD_TIMEOUT_SECONDS}s; success interval ${INTERVAL_SECONDS}s; failure retry base ${FAILURE_RETRY_SECONDS}s; postcheck=${POSTCHECK_ENABLED}:${POSTCHECK_TARGET}"
  if ((ONCE)); then
    run_cycle
    return $?
  fi

  if run_cycle; then
    reset_failure_streak
    if ((INTERVAL_SECONDS > 0)); then
      log_line "Sleeping $INTERVAL_SECONDS seconds before the next cycle"
      sleep "$INTERVAL_SECONDS"
    else
      log_line "Starting the next cycle immediately"
    fi
  else
    cycle_status=$?
    cycle_outcome="$(cat "$LOCK_DIR/last_cycle_outcome" 2>/dev/null || true)"
    if ((cycle_status == NO_PROGRESS_STATUS)) && \
        [[ "$cycle_outcome" == no-lean-source-activity ]]; then
      reset_failure_streak
      log_line "Reloading immediately with mandatory mathematical stall recovery"
    elif ((cycle_status == DEEP_RECOVERY_STATUS)) && \
        [[ "$cycle_outcome" == deep-recovery-required ]]; then
      reset_failure_streak
      log_line "Reloading immediately with deep same-edge recovery"
    elif ((cycle_status == MATHEMATICAL_STALL_STATUS)) && \
        [[ "$cycle_outcome" == source-neutral-stall ]]; then
      reset_failure_streak
      log_line "Source-neutral stall threshold reached; handing control to supervisor cooldown"
      return "$MATHEMATICAL_STALL_STATUS"
    elif ((cycle_status == 2)); then
      log_line "Non-retryable Codex CLI usage error; worker is stopping"
      return "$CONFIG_ERROR_STATUS"
    else
      failure_delay="$(next_failure_backoff)"
      log_line "Retrying after failure in ${failure_delay} seconds (exit status $cycle_status)"
      if ((failure_delay > 0)); then
        sleep "$failure_delay"
      fi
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
  local worker_status stall_cooldown_count
  acquire_supervisor_lock
  trap cleanup_supervisor_lock EXIT
  trap 'stop_supervisor 130' INT
  trap 'stop_supervisor 143' TERM
  trap 'stop_supervisor 129' HUP
  log_line "Supervisor started with PID $$; detached restart protection active"

  while :; do
    log_line "Launching caffeinated worker"
    set -m
    caffeinate -ims -- /bin/bash "$SCRIPT_PATH" --worker \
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
    if ((worker_status == MATHEMATICAL_STALL_STATUS)); then
      stall_cooldown_count="$(read_epoch_file "$LOCK_DIR/stall_cooldown_count")"
      stall_cooldown_count=$((stall_cooldown_count + 1))
      printf '%s
' "$stall_cooldown_count" > "$LOCK_DIR/stall_cooldown_count"
      if ((MAX_STALL_COOLDOWNS > 0 && stall_cooldown_count > MAX_STALL_COOLDOWNS)); then
        log_line "Mathematical stall cooldown limit exceeded ($((stall_cooldown_count - 1))/${MAX_STALL_COOLDOWNS}); supervisor is stopping"
        return "$MATHEMATICAL_STALL_STATUS"
      fi
      printf '0
' > "$LOCK_DIR/no_progress_streak"
      log_line "Worker reported a mathematical stall; cooling down for ${STALL_COOLDOWN_SECONDS}s before a fresh same-roadmap retry (episode ${stall_cooldown_count})"
      if ((STALL_COOLDOWN_SECONDS > 0)); then
        sleep "$STALL_COOLDOWN_SECONDS"
      fi
      continue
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
  local codex_version runner_model runner_reasoning_effort
  local no_progress_streak failure_streak stall_cooldown_count last_cycle_outcome telemetry_recent=0
  lock_pid="$(read_lock_pid)"
  lock_mode="$(cat "$LOCK_DIR/mode" 2>/dev/null || true)"
  worker_pid="$(cat "$LOCK_DIR/worker_pid" 2>/dev/null || true)"
  cycle_pid="$(cat "$LOCK_DIR/cycle_pid" 2>/dev/null || true)"
  codex_version="$(cat "$LOCK_DIR/codex_version" 2>/dev/null || true)"
  runner_model="$(cat "$LOCK_DIR/model" 2>/dev/null || true)"
  runner_reasoning_effort="$(cat "$LOCK_DIR/reasoning_effort" 2>/dev/null || true)"
  [[ -n "$runner_model" ]] || runner_model="pending:$RUNNER_MODEL"
  [[ -n "$runner_reasoning_effort" ]] || \
    runner_reasoning_effort="pending:$RUNNER_REASONING_EFFORT"
  no_progress_streak="$(read_epoch_file "$LOCK_DIR/no_progress_streak")"
  failure_streak="$(read_epoch_file "$LOCK_DIR/failure_streak")"
  stall_cooldown_count="$(read_epoch_file "$LOCK_DIR/stall_cooldown_count")"
  last_cycle_outcome="$(cat "$LOCK_DIR/last_cycle_outcome" 2>/dev/null || true)"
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
    printf 'runner=active supervisor_pid=%s worker=%s cycle=%s idle=%s no_progress=%s/%s failures=%s stall_cooldowns=%s outcome=%s model=%s effort=%s session=ephemeral event_cap=%s context_lines=%s mode=%s screen=%s codex=%s\n' \
      "$lock_pid" "$worker_state" "$cycle_state" "$idle_state" \
      "$no_progress_streak" "$((MAX_NO_PROGRESS_CYCLES + DEEP_RECOVERY_CYCLES))" \
      "$failure_streak" "$stall_cooldown_count" "${last_cycle_outcome:-unknown}" "$runner_model" \
      "$runner_reasoning_effort" "$EVENT_MAX_CHARS" "$CONTEXT_MAX_LINES" \
      "${lock_mode:-legacy}" \
      "$screen_state" "${codex_version:-unknown}"
    return 0
  fi
  if ((telemetry_recent)); then
    printf 'runner=active-telemetry supervisor_pid=%s worker=%s cycle=%s idle=%s no_progress=%s/%s failures=%s stall_cooldowns=%s outcome=%s model=%s effort=%s session=ephemeral event_cap=%s context_lines=%s mode=%s screen=%s codex=%s\n' \
      "${lock_pid:-unknown}" "$worker_state" "$cycle_state" "$idle_state" \
      "$no_progress_streak" "$((MAX_NO_PROGRESS_CYCLES + DEEP_RECOVERY_CYCLES))" \
      "$failure_streak" "$stall_cooldown_count" "${last_cycle_outcome:-unknown}" "$runner_model" \
      "$runner_reasoning_effort" "$EVENT_MAX_CHARS" "$CONTEXT_MAX_LINES" \
      "${lock_mode:-legacy}" \
      "$screen_state" "${codex_version:-unknown}"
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
      [[ "$lock_mode" == supervisor-v2 || "$lock_mode" == supervisor-v3 ||
        "$lock_mode" == supervisor-v4 || "$lock_mode" == supervisor-v5 ]]; then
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
  # The supervisor may exit before its independently spawned worker group.
  # Always drain that group before discarding the lock metadata that identifies it.
  terminate_process_group "$worker_group_pid" || true
  if pid_is_alive "$lock_pid" && \
      [[ "$lock_mode" == supervisor-v2 || "$lock_mode" == supervisor-v3 ||
        "$lock_mode" == supervisor-v4 || "$lock_mode" == supervisor-v5 ]]; then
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

if ! validate_roadmap_action; then
  exit "$CONFIG_ERROR_STATUS"
fi
resolve_codex_bin
validate_runtime_dependencies
prepare_lake_guard
if [[ "$MODE" == check ||
      "${VASIU_RUNNER_PREFLIGHT_CONTRACT:-}" != "$PREFLIGHT_CONTRACT_VERSION" ]]; then
  validate_codex_exec_contract
  export VASIU_RUNNER_PREFLIGHT_CONTRACT="$PREFLIGHT_CONTRACT_VERSION"
fi

if [[ "$MODE" == check ]]; then
  printf 'runner preflight=passed codex=%s model=%s effort=%s session=ephemeral sandbox=workspace-write scratch=/private/tmp approval=never json=enabled event_cap=%s context_lines=%s roadmap=validated roadmap_lines=%s progress_guard=RequestProject-Lean max_no_progress=%s deep_recovery=%s stall_cooldown=%s postcheck=%s checkpoint_retention=%s\n' \
    "$("$CODEX_BIN" --version 2>/dev/null | tail -n 1)" \
    "$RUNNER_MODEL" "$RUNNER_REASONING_EFFORT" \
    "$EVENT_MAX_CHARS" "$CONTEXT_MAX_LINES" "$ROADMAP_MAX_LINES" \
    "$MAX_NO_PROGRESS_CYCLES" "$DEEP_RECOVERY_CYCLES" \
    "$STALL_COOLDOWN_SECONDS" "$POSTCHECK_TARGET" "$CHECKPOINT_MAX_COUNT"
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
    exec caffeinate -ims -- /bin/bash "$SCRIPT_PATH" --worker-once \
      --interval "$INTERVAL_SECONDS"
    ;;
  supervisor)
    run_supervisor
    ;;
  worker)
    run_worker
    ;;
esac
