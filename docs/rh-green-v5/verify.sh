#!/usr/bin/env bash
set -euo pipefail

HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
LEAN_BIN="${LEAN_BIN:-lean}"
PYTHON="${PYTHON:-python3}"
OUT="$(mktemp -d)"
BUILD="${BUILD_DIR:-$OUT/build}"
mkdir -p "$BUILD"

trap 'rm -rf "$OUT"' EXIT

echo "[1/4] Verifying SHA-256 checksums of Revision 5 inputs..."
(cd "$HERE" && sha256sum -c INPUTS.sha256)

echo "[2/4] Compiling all six Lean 4 modules with -DwarningAsError=true..."
BASE_LP="${LEAN_PATH:-}"
if [ -z "$BASE_LP" ] && command -v lake >/dev/null 2>&1; then
  BASE_LP="$(lake env printenv LEAN_PATH)"
fi
export LEAN_PATH="$BUILD${BASE_LP:+:$BASE_LP}"

MODULES=(
  GreenOrientationNoGo
  DoubleExponentialCountermodel
  CountermodelSchurPositivity
  GaussianCoshCountermodel
  FourierPerturbationStability
  ArithmeticThetaSeparation
)

for mod in "${MODULES[@]}"; do
  echo "  - $mod.lean"
  "$LEAN_BIN" --root="$HERE" -DwarningAsError=true -o "$BUILD/$mod.olean" "$HERE/$mod.lean"
done

echo "[3/4] Running CheckV5.lean and comparing sorted output against lean.txt..."
"$LEAN_BIN" --root="$HERE" -DwarningAsError=true "$HERE/CheckV5.lean" > "$OUT/lean.txt"
diff -u <(sort "$HERE/lean.txt") <(sort "$OUT/lean.txt")
echo "  lean.txt byte-identical (up to DEPS ordering)."

echo "[4/4] Replaying check_v5.py and comparing certificate_v5.json..."
"$PYTHON" "$HERE/check_v5.py" "$OUT/certificate_v5.json"
cmp "$HERE/certificate_v5.json" "$OUT/certificate_v5.json"
echo "  certificate_v5.json byte-identical."

echo "ALL REVISION 5 CHECKS PASSED."
