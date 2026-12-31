#!/usr/bin/env bash
# Reproduce the source and statement checks. Use a fresh checkout or unzip.
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-2}
if [[ -f local-packages.json ]]; then
  mkdir -p .lake
  if [[ ! -f .lake/package-overrides.json ]]; then
    cp local-packages.json .lake/package-overrides.json
  fi
fi
python3 -B audit/sources.py
lake --no-cache build
python3 -B audit/dependencies.py
lake --no-cache env lean --version
lake --no-cache env lean audit/Statements.lean
lake --no-cache env lean --run TraceMarked.lean full
echo "Source, statement, axiom and proof-dependency checks passed."
