#!/usr/bin/env bash
set -euo pipefail

HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
BASE_WS="${LEAN_BASE_WS:-$HOME/proof-finder-workspaces/_base}"
V5_BUILD="${V5_BUILD_DIR:-/mnt/Volume/ssz-audit-clones/rh-green-v5-build}"
V6_BUILD="${V6_BUILD_DIR:-/mnt/Volume/ssz-audit-clones/rh-green-v6-build}"
V7_BUILD="${V7_BUILD_DIR:-/mnt/Volume/ssz-audit-clones/rh-green-v7-build}"
V8_BUILD="${V8_BUILD_DIR:-/mnt/Volume/ssz-audit-clones/rh-green-v8-build}"
A11_BUILD="${A11_BUILD_DIR:-/mnt/Volume/ssz-audit-clones/rh-a11-build}"
PY="${PYTHON_BIN:-$HOME/.venv/bin/python}"

mkdir -p "$V8_BUILD"
if [ ! -f "$V5_BUILD/ArithmeticThetaSeparation.olean" ] || \
   [ ! -f "$V6_BUILD/ExactThetaTailGluing.olean" ] || \
   [ ! -f "$V7_BUILD/DirectThetaMoebiusInversion.olean" ] || \
   [ ! -f "$A11_BUILD/A11DirectClosure.olean" ]; then
  echo "ERROR: Rev 5 / Rev 6 / Rev 7 / RH_A11 build directories missing" >&2
  exit 1
fi

BASE_TC="$(cat "$BASE_WS/lean-toolchain" 2>/dev/null || echo "")"
LEAN_BIN="${LEAN_BIN:-$(command -v lean || true)}"
LEANCHECKER_BIN="${LEANCHECKER_BIN:-$(command -v leanchecker || true)}"
if [ -n "$BASE_TC" ] && command -v elan >/dev/null 2>&1; then
  TC_DIR="$(echo "$BASE_TC" | sed 's|/|--|g; s|:|---|g')"
  if [ -x "$HOME/.elan/toolchains/$TC_DIR/bin/lean" ]; then
    LEAN_BIN="$HOME/.elan/toolchains/$TC_DIR/bin/lean"
  fi
  if [ -x "$HOME/.elan/toolchains/$TC_DIR/bin/leanchecker" ]; then
    LEANCHECKER_BIN="$HOME/.elan/toolchains/$TC_DIR/bin/leanchecker"
  fi
fi

BASE_LP="$(env -C "$BASE_WS" lake env printenv LEAN_PATH)"
export PATH="$(dirname "$LEAN_BIN"):$PATH"
export LEAN_PATH="$V8_BUILD:$V7_BUILD:$V6_BUILD:$V5_BUILD:$A11_BUILD:$BASE_LP"

MODULES=(
  SmoothMellinFactorization
  SmallDivisorPowerClosure
  InfiniteConvolutionGevrey
  InfiniteMellinProduct
  ArithmeticPoissonAndLogClosure
  LargeDivisorNoGoAndBridge
  SmoothBSplineExactIBP
  SmoothLandauClosure
  InfiniteConvolutionRealized
)

for m in "${MODULES[@]}"; do
  echo "=== lean $m ==="
  "$LEAN_BIN" --root="$HERE" -DwarningAsError=true -o "$V8_BUILD/$m.olean" "$HERE/$m.lean"
done

if [ -f "$HERE/CheckV8.lean" ]; then
  echo "=== lean CheckV8 ==="
  "$LEAN_BIN" --root="$HERE" -DwarningAsError=true "$HERE/CheckV8.lean" > "$HERE/lean.txt"
fi

echo "=== leanchecker (replay only; does NOT by itself reject sorry/axiom) ==="
for m in "${MODULES[@]}"; do
  echo "--- leanchecker $m ---"
  "$LEANCHECKER_BIN" "$m"
done

echo "=== check_v8.py ==="
"$PY" "$HERE/check_v8.py"

echo "=== verify_audit_fixes.py ==="
"$PY" "$HERE/verify_audit_fixes.py"

echo "=== sorry / axiom / admit / native_decide & private-path check ==="
if grep -rnE '\bsorry\b|\baxiom\b|\badmit\b|\bnative_decide\b' "$HERE"/*.lean | grep -vE '^\s*--|^[^:]+:[0-9]+:\s*/-|zero `sorry`|Zero `sorry`|no `sorry`|No `sorry`|zero sorry|Zero sorry|NO `sorry`|print axioms|standard axioms|Standard axioms|Axiom, Type|standard Lean axioms'; then
  echo "ERROR: unexpected sorry/axiom/admit/native_decide match above" >&2
  exit 1
fi
if grep -rnE '/home/|/root/|/tmp/' "$HERE"/*.lean "$HERE"/*.md "$HERE"/*.json "$HERE"/*.py 2>/dev/null; then
  echo "ERROR: private path detected" >&2
  exit 1
fi

echo "=== sha256sum ==="
(cd "$HERE" && sha256sum "${MODULES[@]/%/.lean}" CheckV8.lean check_v8.py certificate_v8.json verify_audit_fixes.py certificate_v8_audit_fixes.json lean.txt verify.sh > INPUTS.sha256)
echo "VERIFY_V8_OK"
