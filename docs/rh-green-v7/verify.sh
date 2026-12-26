#!/usr/bin/env bash
set -euo pipefail

HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
BASE_WS="${LEAN_BASE_WS:-$HOME/proof-finder-workspaces/_base}"
V5_BUILD="${V5_BUILD_DIR:-/mnt/Volume/ssz-audit-clones/rh-green-v5-build}"
V6_BUILD="${V6_BUILD_DIR:-/mnt/Volume/ssz-audit-clones/rh-green-v6-build}"
V7_BUILD="${V7_BUILD_DIR:-/mnt/Volume/ssz-audit-clones/rh-green-v7-build}"
PY="${PYTHON_BIN:-$HOME/.venv/bin/python}"

mkdir -p "$V7_BUILD"
if [ ! -f "$V5_BUILD/ArithmeticThetaSeparation.olean" ] || [ ! -f "$V6_BUILD/ExactThetaTailGluing.olean" ]; then
  echo "ERROR: Rev 5 / Rev 6 build directories missing" >&2
  exit 1
fi

BASE_TC="$(cat "$BASE_WS/lean-toolchain" 2>/dev/null || echo "")"
LEAN_BIN="${LEAN_BIN:-$(command -v lean)}"
LEANCHECKER_BIN="${LEANCHECKER_BIN:-$(command -v leanchecker)}"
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
export LEAN_PATH="$V7_BUILD:$V6_BUILD:$V5_BUILD:$BASE_LP"

MODULES=(
  CoupledKernelCurvature
  TruncatedMoebiusDivisorSeam
  PeriodicBernoulliPrimitive
  PrimeChannelAndGcdCorrelation
  SmoothTwoMomentProducer
  DirectThetaMoebiusInversion
)

for m in "${MODULES[@]}"; do
  echo "=== lean $m ==="
  "$LEAN_BIN" --root="$HERE" -DwarningAsError=true -o "$V7_BUILD/$m.olean" "$HERE/$m.lean"
done

if [ -f "$HERE/CheckV7.lean" ]; then
  echo "=== lean CheckV7 ==="
  "$LEAN_BIN" --root="$HERE" -DwarningAsError=true "$HERE/CheckV7.lean" > "$HERE/lean.txt"
fi

echo "=== leanchecker ==="
for m in "${MODULES[@]}"; do
  echo "--- leanchecker $m ---"
  "$LEANCHECKER_BIN" "$m"
done

echo "=== check_v7.py ==="
"$PY" "$HERE/check_v7.py"

echo "=== sorry & private-path check ==="
if grep -rnE '\bsorry\b|\baxiom\b|\badmit\b' "$HERE"/*.lean | grep -vE '^\s*--|^[^:]+:[0-9]+:\s*/-|zero `sorry`|Zero `sorry`|no `sorry`|No `sorry`'; then
  echo "ERROR: unexpected sorry/axiom/admit match above" >&2
  exit 1
fi
if grep -rnE '/home/|/root/|/tmp/' "$HERE"/*.lean "$HERE"/*.md "$HERE"/certificate_v7.json 2>/dev/null; then
  echo "ERROR: private path detected" >&2
  exit 1
fi

echo "=== sha256sum ==="
(cd "$HERE" && sha256sum "${MODULES[@]/%/.lean}" CheckV7.lean check_v7.py certificate_v7.json lean.txt verify.sh > INPUTS.sha256)
echo "VERIFY_V7_OK"
