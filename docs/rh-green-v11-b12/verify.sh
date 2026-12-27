#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c INPUTS.sha256
python3 -IB check.py
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
export LEAN_PATH="$tmp:${LEAN_PATH:?set LEAN_PATH from the pinned Mathlib workspace}"
mods=(PrimeDilationOperators LargestPrimeFactorSplit SignedLogarithmicMoments AbsoluteMomentGrowth SignedMomentGrowth QuantitativeSectorRemainder PTATGProducerClosure PTATGMain)
for m in "${mods[@]}"; do
  echo "lean $m"
  lean -DwarningAsError=true -o "$tmp/$m.olean" "$m.lean"
done
lean -DwarningAsError=true CheckB12.lean > "$tmp/log"
grep 'ALL_GREEN11_B12_CONSTANTS=.* AXIOM_BAD=0 DEP_BAD=0' "$tmp/log"
test "$(grep -c 'depends on axioms:' "$tmp/log")" = 26
diff -u <(LC_ALL=C sort lean.txt) <(LC_ALL=C sort "$tmp/log")
for m in "${mods[@]}"; do
  leanchecker "$m"
  echo "leanchecker $m OK"
done
