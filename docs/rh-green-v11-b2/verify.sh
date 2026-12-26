#!/usr/bin/env bash
set -euo pipefail

HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
BASE_WS="${LEAN_BASE_WS:-$HOME/proof-finder-workspaces/_base}"
B1_BUILD="${B1_BUILD_DIR:-/mnt/Volume/ssz-audit-clones/rh-green-v11-b1-build}"
B2_BUILD="${B2_BUILD_DIR:-/mnt/Volume/ssz-audit-clones/rh-green-v11-b2-build}"
PY="${PYTHON_BIN:-$HOME/.venv/bin/python}"

mkdir -p "$B2_BUILD"
if [ ! -f "$B1_BUILD/RationalProductFormula.olean" ] || \
   [ ! -f "$B1_BUILD/RationalFamilyHeight.olean" ] || \
   [ ! -f "$B1_BUILD/ArithmeticTensorVolume.olean" ] || \
   [ ! -f "$B1_BUILD/RationalTwistedLattice.olean" ]; then
  echo "ERROR: B1 build directory missing required .olean files" >&2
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
# Mathlib + B1 only — zero dependency on GreenV5..V10, RH_A11, or grh-lean.
export LEAN_PATH="$B2_BUILD:$B1_BUILD:$BASE_LP"

MODULES=(
  GraphLiftPrimitive
  QuadraticPrimeChannels
)

for m in "${MODULES[@]}"; do
  echo "=== lean $m ==="
  "$LEAN_BIN" --root="$HERE" -DwarningAsError=true -o "$B2_BUILD/$m.olean" "$HERE/$m.lean"
done

echo "=== lean CheckB2 ==="
"$LEAN_BIN" --root="$HERE" -DwarningAsError=true "$HERE/CheckB2.lean" > "$HERE/lean.txt"

echo "=== axiom & dependency audit ==="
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
m = re.search(r"ALL_GREEN11_B2_CONSTANTS=(\d+) AXIOM_BAD=(\d+) DEP_BAD=(\d+)", txt)
if not m:
    print("ERROR: ALL_GREEN11_B2_CONSTANTS summary line missing", file=sys.stderr)
    sys.exit(1)
total_c, ax_bad, dep_bad = int(m.group(1)), int(m.group(2)), int(m.group(3))
print(f"AXIOM_ENTRIES={len(lines)} BAD={len(bad)} ALL_CONSTANTS={total_c} AXIOM_BAD={ax_bad} DEP_BAD={dep_bad}")
if len(lines) != 30 or bad or total_c < 30 or ax_bad != 0 or dep_bad != 0:
    print("BAD:", bad, file=sys.stderr)
    sys.exit(1)
PY

echo "=== leanchecker (replay only; nanoda unavailable) ==="
for m in "${MODULES[@]}"; do
  echo "--- leanchecker $m ---"
  "$LEANCHECKER_BIN" "$m"
done

UPDATE_HASHES=0
if [ "${1:-}" = "--update-hashes" ]; then
  UPDATE_HASHES=1
fi

echo "=== verify_b2.py (hard exact/numeric gates) ==="
TMP_CERT="$(mktemp)"
trap 'rm -f "$TMP_CERT"' EXIT
if [ "$UPDATE_HASHES" -eq 1 ]; then
  "$PY" "$HERE/verify_b2.py" --out "$HERE/certificate_b2.json"
else
  EXPECTED_CERT_SHA="$(awk '$2 == "certificate_b2.json" {print $1}' "$HERE/INPUTS.sha256")"
  if [ -z "$EXPECTED_CERT_SHA" ]; then
    echo "ERROR: certificate_b2.json entry missing in INPUTS.sha256" >&2
    exit 1
  fi
  "$PY" "$HERE/verify_b2.py" --out "$TMP_CERT" --expected-sha256 "$EXPECTED_CERT_SHA"
  cmp -s "$TMP_CERT" "$HERE/certificate_b2.json" || {
    echo "ERROR: generated certificate differs from committed certificate_b2.json" >&2
    exit 1
  }
fi

echo "=== sorry / axiom / admit / native_decide & private-path check ==="
if grep -rnE '\bsorry\b|\baxiom\b|\badmit\b|\bnative_decide\b|\bunsafe\b|\bpartial\b|\bopaque\b|\bimplemented_by\b|\bextern\b|\bmaxHeartbeats\b' "$HERE"/*.lean | grep -vE 'zero `sorry`|Zero `sorry`|no `sorry`|No `sorry`|zero sorry|Zero sorry|print axioms|standard axioms|Standard axioms|extra axioms|no extra axioms|Zero extra axioms'; then
  echo "ERROR: unexpected forbidden token match above" >&2
  exit 1
fi
PATH_PAT='/ho''me/|/ro''ot/|/tm''p/'
if grep -rnE "$PATH_PAT" "$HERE"/*.lean "$HERE"/*.md "$HERE"/*.json "$HERE"/*.py "$HERE"/*.sh 2>/dev/null; then
  echo "ERROR: private path detected" >&2
  exit 1
fi

echo "=== sha256sum ==="
if [ "$UPDATE_HASHES" -eq 1 ]; then
  (cd "$HERE" && sha256sum "${MODULES[@]/%/.lean}" CheckB2.lean verify_b2.py certificate_b2.json lean.txt verify.sh E1_E2_E3_AND_HYBRID_AUDIT.md > INPUTS.sha256)
  echo "INPUTS_SHA256_UPDATED"
else
  (cd "$HERE" && sha256sum -c INPUTS.sha256)
fi

echo "VERIFY_B2_OK (kernel_axioms=30/30_bad=0, leanchecker=2/2_replay_only, numeric_gates=pass)"
