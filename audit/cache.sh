#!/usr/bin/env bash
# Run from the project root. Pass --list to inspect the requested modules.
set -euo pipefail
imports=()
while IFS= read -r module; do
  imports+=("$module")
done < <(LC_ALL=C grep -rhE '^((public |private |meta )?import )Mathlib\.' \
          Canon Positive Correspondence ./*.lean |
         awk '{print ($1 == "import" ? $2 : $3)}' | LC_ALL=C sort -u)
if [[ "${#imports[@]}" = 0 ]]; then
  echo "Run from the directory containing lakefile.lean." >&2
  exit 1
fi
if [[ "${1:-}" = --list ]]; then
  printf '%s\n' "${imports[@]}"
  exit 0
fi
if [[ -f local-packages.json ]]; then
  echo 'For bundled dependencies, use lake --no-cache build.' >&2
  exit 1
fi
lake exe cache get "${imports[@]}"
