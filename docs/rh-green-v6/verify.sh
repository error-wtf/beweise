#!/usr/bin/env bash
set -euo pipefail

HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO_ROOT="$(cd "$HERE/../.." && pwd)"
BASE_WS="${LEAN_BASE_WS:-$HOME/proof-finder-workspaces/_base}"
V5_BUILD="${V5_BUILD_DIR:-/mnt/Volume/ssz-audit-clones/rh-green-v5-build}"
V6_BUILD="${V6_BUILD_DIR:-/mnt/Volume/ssz-audit-clones/rh-green-v6-build}"
PY="${PYTHON_BIN:-$HOME/.venv/bin/python}"

mkdir -p "$V6_BUILD"
if [ ! -f "$V5_BUILD/ArithmeticThetaSeparation.olean" ]; then
  echo "ERROR: Rev 5 build directory missing at $V5_BUILD" >&2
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
export LEAN_PATH="$V6_BUILD:$V5_BUILD:$BASE_LP"

MODULES=(
  MoebiusRotationNoGo
  MoebiusCoupledTrapezoid
  DirectedArithmeticRemainder
  ExactThetaTailGluing
  LogSlopeInterpolation
  GluedGreenPositivity
  ExactTailFourierStability
  ExactThetaTailNoGo
)

for m in "${MODULES[@]}"; do
  echo "=== lean $m ==="
  "$LEAN_BIN" --root="$HERE" -DwarningAsError=true -o "$V6_BUILD/$m.olean" "$HERE/$m.lean"
done

if [ -f "$HERE/CheckV6.lean" ]; then
  echo "=== lean CheckV6 ==="
  "$LEAN_BIN" --root="$HERE" -DwarningAsError=true "$HERE/CheckV6.lean" > "$HERE/lean.txt"
fi

echo "=== leanchecker ==="
for m in "${MODULES[@]}"; do
  echo "--- leanchecker $m ---"
  "$LEANCHECKER_BIN" "$m"
done

echo "=== check_v6.py ==="
"$PY" "$HERE/check_v6.py"

echo "=== sorry & private-path check ==="
if grep -rnE '\bsorry\b' "$HERE"/*.lean | grep -vE '^\s*--|^[^:]+:[0-9]+:\s*/-|zero `sorry`|Zero `sorry`|no `sorry`|No `sorry`'; then
  echo "WARNING: inspect sorry matches above"
fi
if grep -rnE '/home/|/root/|/tmp/' "$HERE"/*.lean "$HERE"/*.md "$HERE"/certificate_v6.json 2>/dev/null; then
  echo "ERROR: private path detected" >&2
  exit 1
fi

echo "=== sha256sum ==="
(cd "$HERE" && sha256sum "${MODULES[@]/%/.lean}" CheckV6.lean check_v6.py certificate_v6.json lean.txt verify.sh > INPUTS.sha256)
echo "VERIFY_V6_OK"
