#!/usr/bin/env bash

set -euo pipefail

REAL_LAKE_BIN="${VASIU_REAL_LAKE_BIN:-}"
GUARD_STATE_DIR="${VASIU_LAKE_GUARD_STATE_DIR:-}"
PROJECT_ROOT="${VASIU_LAKE_GUARD_PROJECT_ROOT:-$PWD}"
LOCK_DIR="$GUARD_STATE_DIR/in-flight.lock"
CACHE_DIR="$GUARD_STATE_DIR/success-cache"

[[ -n "$REAL_LAKE_BIN" && -x "$REAL_LAKE_BIN" ]] || {
  echo "Vasiu runner Lake guard: VASIU_REAL_LAKE_BIN is missing or not executable" >&2
  exit 127
}
[[ -n "$GUARD_STATE_DIR" ]] || {
  echo "Vasiu runner Lake guard: VASIU_LAKE_GUARD_STATE_DIR is required" >&2
  exit 2
}

mkdir -p "$GUARD_STATE_DIR" "$CACHE_DIR"

release_lock() {
  local owner_pid

  owner_pid="$(cat "$LOCK_DIR/pid" 2>/dev/null || true)"
  if [[ "$owner_pid" == "$$" ]]; then
    rm -f "$LOCK_DIR/pid"
    rmdir "$LOCK_DIR" 2>/dev/null || true
  fi
}

waiting_reported=0
while ! mkdir "$LOCK_DIR" 2>/dev/null; do
  owner_pid="$(cat "$LOCK_DIR/pid" 2>/dev/null || true)"
  if [[ "$owner_pid" =~ ^[0-9]+$ ]] && ! kill -0 "$owner_pid" 2>/dev/null; then
    rm -f "$LOCK_DIR/pid"
    rmdir "$LOCK_DIR" 2>/dev/null || true
    continue
  fi
  if ((waiting_reported == 0)); then
    echo "Vasiu runner Lake guard: waiting for the in-flight Lean/Lake command" >&2
    waiting_reported=1
  fi
  sleep 1
done
printf '%s\n' "$$" > "$LOCK_DIR/pid"
trap release_lock EXIT
trap 'exit 130' INT
trap 'exit 143' TERM
trap 'exit 129' HUP

command_key="$(printf '%s\0' "$@" | shasum -a 256 | awk '{print $1}')"
cache_file="$CACHE_DIR/$command_key.sha256"

input_fingerprint() {
  local argument candidate

  {
    if [[ -d "$PROJECT_ROOT/RequestProject" ]]; then
      find "$PROJECT_ROOT/RequestProject" -type f -name '*.lean' \
        -exec shasum -a 256 {} +
    fi
    for candidate in "$PROJECT_ROOT/lakefile.lean" \
        "$PROJECT_ROOT/lakefile.toml" "$PROJECT_ROOT/lake-manifest.json" \
        "$PROJECT_ROOT/lean-toolchain"; do
      [[ -f "$candidate" ]] && shasum -a 256 "$candidate"
    done
    for argument in "$@"; do
      if [[ "$argument" == /* ]]; then
        candidate="$argument"
      else
        candidate="$PWD/$argument"
      fi
      [[ -f "$candidate" ]] && shasum -a 256 "$candidate"
    done
    true
  } | LC_ALL=C sort | shasum -a 256 | awk '{print $1}'
}

current_fingerprint="$(input_fingerprint "$@")"
cached_fingerprint="$(cat "$cache_file" 2>/dev/null || true)"
if [[ "${VASIU_LAKE_GUARD_DISABLE_CACHE:-0}" != 1 &&
      -n "$cached_fingerprint" &&
      "$cached_fingerprint" == "$current_fingerprint" ]]; then
  printf 'Vasiu runner Lake guard: reused unchanged successful command: lake'
  printf ' %q' "$@"
  printf '\n'
  exit 0
fi

set +e
"$REAL_LAKE_BIN" "$@"
lake_status=$?
set -e
if ((lake_status == 0)); then
  cache_tmp="$cache_file.tmp.$$"
  printf '%s\n' "$(input_fingerprint "$@")" > "$cache_tmp"
  mv -f "$cache_tmp" "$cache_file"
fi
exit "$lake_status"
