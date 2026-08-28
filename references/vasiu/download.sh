#!/usr/bin/env bash
set -euo pipefail

script_dir="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"
catalog="$script_dir/catalog.tsv"
archives_dir="$script_dir/archives"
extracted_dir="$script_dir/extracted"

mkdir -p "$archives_dir" "$extracted_dir"

download_source() {
  local key="$1"
  local filename="$2"
  local url="$3"
  local archive="$archives_dir/$filename"
  local temporary="$archive.part"
  local destination="$extracted_dir/$key"
  local marker="$destination/.extracted-from"

  if [[ -s "$archive" ]]; then
    printf 'present   %s\n' "$filename"
  else
    printf 'fetching  %s\n' "$filename"
    curl --location --fail --retry 4 --retry-delay 3 \
      --user-agent 'VasiuLeanFormalization/1.0 (arXiv source retrieval)' \
      --output "$temporary" "$url"
    gzip -t "$temporary"
    mv -- "$temporary" "$archive"
  fi

  if [[ -f "$marker" ]] && grep -qxF "$filename" "$marker"; then
    printf 'extracted %s\n' "$key"
    return 0
  fi

  mkdir -p "$destination"
  if tar -tzf "$archive" >/dev/null 2>&1; then
    if ! tar -tzf "$archive" | awk '
      /^\// || /(^|\/)\.\.($|\/)/ { bad = 1 }
      END { exit bad }
    '; then
      printf 'Unsafe path in archive: %s\n' "$filename" >&2
      return 1
    fi
    tar -xzf "$archive" -C "$destination"
  else
    gzip -dc "$archive" > "$destination/source.tex"
  fi
  printf '%s\n' "$filename" > "$marker"
  printf 'unpacked  %s\n' "$key"
}

while IFS=$'\t' read -r priority key title arxiv_id selected_version \
    submitted_versions filename source_url author_index arxiv_page relevance; do
  [[ "$priority" == priority ]] && continue
  [[ -z "$filename" ]] && continue
  download_source "$key" "$filename" "$source_url"
done < "$catalog"

printf '\nVerifying archive checksums:\n'
(
  cd "$archives_dir"
  shasum -a 256 -c "$script_dir/checksums.sha256"
)

printf '\nLocal source corpus:\n'
du -sh "$archives_dir" "$extracted_dir"
