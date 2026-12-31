#!/usr/bin/env bash
# Regenerate the sampled theorem types and definitions from a compiled source
# build. Neither reference is imported by the mathematical proof.
set -euo pipefail
cd "$(dirname "$0")/.."
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-2}
mkdir -p local-check
lake --no-cache build Theorem11
(cd replay && lake build)
lake --no-cache env bash -c '
  set -euo pipefail
  export LEAN_PATH="$PWD/replay/.lake/build/lib/lean:$LEAN_PATH"
  lean --run audit/Signature.lean local-check/claims.ndjson
  lean --run audit/Signature.lean --full local-check/theorem11-claims.ndjson
'
cmp local-check/claims.ndjson replay/claims.ndjson
cmp local-check/theorem11-claims.ndjson replay/theorem11-claims.ndjson
echo "Both kernel references agree with the local build."
