#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c INPUTS.sha256
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
export LEAN_PATH="$tmp:${LEAN_PATH:?set pinned Mathlib LEAN_PATH}"
python3 -B check.py
cp ../../forschung/riemann/ptatg/MoebiusProducerReduction.lean "$tmp/"
(cd "$tmp" && lean -o MoebiusProducerReduction.olean MoebiusProducerReduction.lean)
lean -DwarningAsError=true -o "$tmp/VaughanLocalization.olean" VaughanLocalization.lean
lean -DwarningAsError=true CheckB13.lean > "$tmp/types"
diff -u <(LC_ALL=C sort lean.txt) <(LC_ALL=C sort "$tmp/types")
grep 'ALL_GREEN11_B13_CONSTANTS=36 AXIOM_BAD=0 DEP_BAD=0' "$tmp/types"
leanchecker VaughanLocalization
python3 -IB independent.py > "$tmp/nano"
grep '^NANODA_OK 19 ' "$tmp/nano"
