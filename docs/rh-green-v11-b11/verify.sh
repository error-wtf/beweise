#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c INPUTS.sha256
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
export LEAN_PATH="$tmp:${LEAN_PATH:?set pinned Mathlib LEAN_PATH}"
python3 -IB verify_b11.py --out "$tmp/cert"
cmp "$tmp/cert" certificate_b11.json
lean -DwarningAsError=true -o "$tmp/DeterministicPrimeSplit.olean" DeterministicPrimeSplit.lean
lean -DwarningAsError=true CheckB11.lean > "$tmp/types"
diff -u <(LC_ALL=C sort lean.txt) <(LC_ALL=C sort "$tmp/types")
grep 'ALL_GREEN11_B11_CONSTANTS=75 AXIOM_BAD=0 DEP_BAD=0' "$tmp/types"
leanchecker DeterministicPrimeSplit
python3 -IB independent.py > "$tmp/nano"
grep '^NANODA_OK 17 ' "$tmp/nano"
