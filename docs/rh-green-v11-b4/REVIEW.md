# Review- & Auditprotokoll — Revision 11 (B4, eigenständiger Teil)

## Status

- `KERNEL_SOUNDNESS`: Lean `v4.35.0-rc4`, `-DwarningAsError=true`, fehler- und warnungsfrei.
- `AXIOMS`: `20/20` öffentliche Theoreme (`#print axioms`) und `72/72` `GreenV11.B4`-Konstanten (`Lean.collectAxioms`) ausschließlich auf `[propext, Classical.choice, Quot.sound]`; `AXIOM_BAD=0`, `DEP_BAD=0`.
- `LEANCHECKER`: `1/1` (nur Replay; `nanoda` nicht verfügbar).
- `NUMERIC_EXACT_GATES`: `CERT_B4_OK sha256=9d4e287c2a223894baa016d5f67f5ede82bfb4d921938c4b68ace08f2f6fe619`.
- `MODEL_REVIEW`: `NOT_REVIEWED` (keine unabhängige Zweitmodell- oder Human-Prüfung).
- `HYBRID_BUILD_GRH_COMPACT`: **ABGESCHLOSSEN** (`grh-compact@72fead1`, `leanprover/lean4:v4.35.0`, Mathlib `56a00585`, `lake build New.Main`: `9839` Jobs, `EXIT=0`).
- `HYBRID_ADAPTER_18480`: **GRÜN** (`hybrid/HybridAdapter18480.lean`, `EXIT=0`, `visited=207729`, `axioms=[propext, Classical.choice, Quot.sound]`, `extra=[]`, `forbiddenHits=[]`, `BAD=0`, `leanchecker=NOT RUN`).
- `STANDALONE_RH`: **OFFEN**.

## Isolierte Mutantentests (B4)

| Fall | Mutation | Exit-Code | Ergebnis |
| --- | --- | ---: | --- |
| `C0` | Unveränderte Kopie | `0` | `VERIFY_B4_OK`, `certificate_b4.json` byte-identisch (`YES`) |
| `M1` | `require(a1 < a0` → `require(a1 > a0` in `verify_b4.py` | `1` | `GATE_FAIL: Not strictly decreasing at p=3, k=0` |
| `M2` | `expected_vc` um `+1/2` verschoben in `verify_b4.py` | `1` | `GATE_FAIL: Case A k=0: v_3(coeff 0) = 0 != 1/2` |
| `M3` | `certificate_b4.json`: `"allGatesPassed": false` | `1` | `ERROR: generated certificate differs from committed certificate_b4.json` |
| `M4` | `certificate_b4.json`: `"nonUnitNegativeControlShift": 0` | `1` | `ERROR: generated certificate differs from committed certificate_b4.json` |

## Nicht-Veränderungen

- `main` / `origin/main` (`92aa70f`), `fe6e485`, `e4efeb3`, `ea3069c`, `2a26d12`, `3ab2c82`, `8f83f55` unverändert.
- Geparktes Verzeichnis `docs/rh-green-v10/` unberührt.
