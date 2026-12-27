# Review- & Auditprotokoll — Revision 11 (B5)

## Status

- `KERNEL_SOUNDNESS`: Lean `v4.35.0-rc4`, `-DwarningAsError=true`, fehler- und warnungsfrei.
- `AXIOMS`: `37/37` öffentliche Theoreme (`#print axioms`) und `87/87` `GreenV11.B5`-Konstanten (`Lean.collectAxioms`) ausschließlich auf `[propext, Classical.choice, Quot.sound]`; `AXIOM_BAD=0`, `DEP_BAD=0`.
- `LEANCHECKER`: `2/2` (nur Replay; `nanoda` nicht verfügbar).
- `NUMERIC_EXACT_GATES`: `CERT_B5_OK sha256=9327ee374dc90c7ed4d9dd540ec0c0f02f2e0d87248efde6cdfebe5609063d97`.
- `MODEL_REVIEW`: `NOT_REVIEWED` (keine unabhängige Zweitmodell- oder Human-Prüfung).
- `HYBRID_CLOSURE_POINTER`: Bereits abgeschlossen unter Commit `55e7c15` (`docs/rh-green-v11-b4/hybrid/`, `grh-compact@72fead1`, `New.Main` `9839` Jobs, `EXIT=0`, `visited=207729`, `forbiddenHits=[]`, `BAD=0`).
- `STANDALONE_RH`: **OFFEN**.

## Isolierte Mutantentests (B5)

Alle Läufe in frischen temporären Kopien via `bash verify.sh` (ohne `--update-hashes`).

| Fall | Mutation | Exit-Code | Ergebnis |
| --- | --- | ---: | --- |
| `C0` | Unveränderte Kopie | `0` | `VERIFY_B5_OK`, `certificate_b5.json` byte-identisch (`YES`) |
| `M1` | `require(lhs <= n[t],` → `require(lhs < 0,` in `verify_b5.py` | `1` | `GATE_FAILED: packing capacity failed at t=0: 8 > 11` |
| `M2` | `require(best_val_F <= bound_F,` → `require(best_val_F < bound_F,` in `verify_b5.py` | `1` | `GATE_FAILED: F split bound failed: -1 > -1` |
| `M3` | `certificate_b5.json`: `"v3_coeff_alpha_Q": "0"` → `"1"` | `1` | `ERROR: generated certificate differs from committed certificate_b5.json` |
| `M4` | `certificate_b5.json`: `"negativeControlCancelled": true` → `false` | `1` | `ERROR: generated certificate differs from committed certificate_b5.json` |

## Nicht-Veränderungen

- `main` / `origin/main` (`92aa70f`), `fe6e485`, `e4efeb3`, `ea3069c`, `2a26d12`, `3ab2c82`, `8f83f55`, `4e9224b`, `55e7c15` unverändert.
- Geparktes Verzeichnis `docs/rh-green-v10/` unberührt.
