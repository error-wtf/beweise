#!/usr/bin/env bash
set -euo pipefail

HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
BASE_WS="${LEAN_BASE_WS:-$HOME/proof-finder-workspaces/_base}"
V5_BUILD="${V5_BUILD_DIR:-/mnt/Volume/ssz-audit-clones/rh-green-v5-build}"
V6_BUILD="${V6_BUILD_DIR:-/mnt/Volume/ssz-audit-clones/rh-green-v6-build}"
V7_BUILD="${V7_BUILD_DIR:-/mnt/Volume/ssz-audit-clones/rh-green-v7-build}"
V8_BUILD="${V8_BUILD_DIR:-/mnt/Volume/ssz-audit-clones/rh-green-v8-build}"
V9_BUILD="${V9_BUILD_DIR:-/mnt/Volume/ssz-audit-clones/rh-green-v9-build}"
A11_BUILD="${A11_BUILD_DIR:-/mnt/Volume/ssz-audit-clones/rh-a11-build}"
PY="${PYTHON_BIN:-$HOME/.venv/bin/python}"

mkdir -p "$V9_BUILD"
if [ ! -f "$V5_BUILD/ArithmeticThetaSeparation.olean" ] || \
   [ ! -f "$V6_BUILD/ExactThetaTailGluing.olean" ] || \
   [ ! -f "$V7_BUILD/DirectThetaMoebiusInversion.olean" ] || \
   [ ! -f "$V8_BUILD/InfiniteConvolutionRealized.olean" ] || \
   [ ! -f "$V8_BUILD/SmoothBSplineExactIBP.olean" ] || \
   [ ! -f "$A11_BUILD/A11DirectClosure.olean" ]; then
  echo "ERROR: Rev 5 / Rev 6 / Rev 7 / Rev 8 / RH_A11 build directories missing" >&2
  exit 1
fi

if [ -d "$HOME/.elan/bin" ]; then
  export PATH="$HOME/.elan/bin:$PATH"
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
export LEAN_PATH="$V9_BUILD:$V8_BUILD:$V7_BUILD:$V6_BUILD:$V5_BUILD:$A11_BUILD:$BASE_LP"

MODULES=(
  MultiplicativeCountermodel
  HankelMoments
  HankelCountermodel
)

for m in "${MODULES[@]}"; do
  echo "=== lean $m ==="
  "$LEAN_BIN" --root="$HERE" -DwarningAsError=true -o "$V9_BUILD/$m.olean" "$HERE/$m.lean"
done

echo "=== lean CheckV9 ==="
"$LEAN_BIN" --root="$HERE" -DwarningAsError=true "$HERE/CheckV9.lean" > "$HERE/lean.txt"

echo "=== axiom audit ==="
"$PY" - "$HERE/lean.txt" <<'PY'
import re, sys, pathlib
txt = pathlib.Path(sys.argv[1]).read_text()
allowed = {"propext", "Classical.choice", "Quot.sound"}
lines = re.findall(r"^'([^']+)' depends on axioms: \[([^\]]*)\]", txt, re.M)
bad = []
for name, ax in lines:
    used = {a.strip() for a in ax.split(",") if a.strip()}
    extra = used - allowed
    if extra:
        bad.append((name, sorted(extra)))
print(f"AXIOM_ENTRIES={len(lines)} BAD={len(bad)}")
if len(lines) != 78 or bad:
    print("BAD:", bad, file=sys.stderr)
    sys.exit(1)
PY

echo "=== leanchecker (replay only; does NOT by itself reject sorry/axiom) ==="
for m in "${MODULES[@]}"; do
  echo "--- leanchecker $m ---"
  "$LEANCHECKER_BIN" "$m"
done

UPDATE_HASHES=0
if [ "${1:-}" = "--update-hashes" ]; then
  UPDATE_HASHES=1
fi

echo "=== verify_v9.py (hard numerical gates) ==="
TMP_CERT="$(mktemp)"
trap 'rm -f "$TMP_CERT"' EXIT
if [ "$UPDATE_HASHES" -eq 1 ]; then
  "$PY" "$HERE/verify_v9.py" --out "$HERE/certificate_v9.json"
else
  EXPECTED_CERT_SHA="$(awk '$2 == "certificate_v9.json" {print $1}' "$HERE/INPUTS.sha256")"
  if [ -z "$EXPECTED_CERT_SHA" ]; then
    echo "ERROR: certificate_v9.json entry missing in INPUTS.sha256" >&2
    exit 1
  fi
  "$PY" "$HERE/verify_v9.py" --out "$TMP_CERT" --expected-sha256 "$EXPECTED_CERT_SHA"
  cmp -s "$TMP_CERT" "$HERE/certificate_v9.json" || {
    echo "ERROR: generated certificate differs from committed certificate_v9.json" >&2
    exit 1
  }
fi

echo "=== sorry / axiom / admit / native_decide & private-path check ==="
if grep -rnE '\bsorry\b|\baxiom\b|\badmit\b|\bnative_decide\b' "$HERE"/*.lean | grep -vE '^\s*--|^[^:]+:[0-9]+:\s*/-|zero `sorry`|Zero `sorry`|no `sorry`|No `sorry`|zero sorry|Zero sorry|NO `sorry`|print axioms|standard axioms|Standard axioms|Axiom, Type|standard Lean axioms|reject sorry/axiom'; then
  echo "ERROR: unexpected sorry/axiom/admit/native_decide match above" >&2
  exit 1
fi
if grep -rnE '/home/|/root/|/tmp/' "$HERE"/*.lean "$HERE"/*.md "$HERE"/*.json "$HERE"/*.py 2>/dev/null; then
  echo "ERROR: private path detected" >&2
  exit 1
fi

echo "=== sha256sum ==="
if [ "$UPDATE_HASHES" -eq 1 ]; then
  (cd "$HERE" && sha256sum "${MODULES[@]/%/.lean}" CheckV9.lean verify_v9.py certificate_v9.json lean.txt verify.sh > INPUTS.sha256)
  echo "INPUTS_SHA256_UPDATED"
else
  (cd "$HERE" && sha256sum -c INPUTS.sha256)
fi
echo "VERIFY_V9_OK (kernel_axioms=78/78_bad=0, leanchecker=3/3_replay_only, numeric_gates=pass)"
