# Review- & Auditprotokoll — Revision 11 (B7)

## Status

- `KERNEL_SOUNDNESS`: Lean `v4.35.0-rc4`, `-DwarningAsError=true`, fehler- und warnungsfrei.
- `AXIOMS`: `16/16` öffentliche Theoreme (`#print axioms`) und `54/54` `GreenV11.B7`-Konstanten (`Lean.collectAxioms`) ausschließlich auf `[propext, Classical.choice, Quot.sound]`; `AXIOM_BAD=0`, `DEP_BAD=0`.
- `LEANCHECKER`: `1/1` (nur Replay; `nanoda` nicht verfügbar).
- `NUMERIC_EXACT_GATES`: `CERT_B7_OK sha256=b9a33bbb427d50a23030c6fee12095f4e58af057d2f9b4ad93fc97d150969824`.
- `MODEL_REVIEW`: `NOT_REVIEWED` (keine unabhängige Zweitmodell- oder Human-Prüfung).
- `HYBRID_CLOSURE_PROVENANCE`: Abgeschlossen unter Commit `55e7c15` (`docs/rh-green-v11-b4/hybrid/HybridAdapter18480.lean`, `grh-compact@72fead1`, Lean `v4.35.0`, `9.839` Jobs, `visited=207729`, `extra=[]`, `forbiddenHits=[]`, `BAD=0`). `leanchecker` auf `grh-compact`: `NOT RUN`.
- `STANDALONE_RH`: **OFFEN**.

## Isolierte Mutantentests (B7)

Alle Läufe in frischen temporären Kopien (mit eigenen Build-Verzeichnissen) via `bash verify.sh` (ohne `--update-hashes`), nachdem der Umleitungsfehler `> INPUTS.sha256` → `> "$HERE/INPUTS.sha256"` in `verify.sh` behoben wurde.

| Fall | Mutation | Exit-Code | Ergebnis |
| --- | --- | ---: | --- |
| `C0` | Unveränderte Kopie | `0` | `VERIFY_B7_OK`, `certificate_b7.json` byte-identisch (`YES`) |
| `M1` | `require(phi == 3840,` → `require(phi == 3841,` in `verify_b7.py` | `1` | `GATE_FAILED: phi(18480) != 3840: 3840` |
| `M2` | `require(best_shat <= 0,` → `require(best_shat < -1,` in `verify_b7.py` | `1` | `GATE_FAILED: ultrametric Fourier selection failed: 0 > 0` |
| `M3` | `certificate_b7.json`: `"mr": "10"` → `"6"` | `1` | `ERROR: generated certificate differs from committed certificate_b7.json` |
| `M4` | `certificate_b7.json`: `"violated": true` → `false` | `1` | `ERROR: generated certificate differs from committed certificate_b7.json` |

## Nicht-Veränderungen

- `main` / `origin/main` (`92aa70f`), `55e7c15`, `dfd0129`, `4b3642d` unverändert.
- Geparktes Verzeichnis `docs/rh-green-v10/` unberührt.
