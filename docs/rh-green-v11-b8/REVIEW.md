# Review- & Auditprotokoll — Revision 11 (B8)

## Status

- `KERNEL_SOUNDNESS`: Lean `v4.35.0-rc4`, `-DwarningAsError=true`, fehler- und warnungsfrei.
- `AXIOMS`: `15/15` öffentliche Theoreme (`#print axioms`) und `69/69` `GreenV11.B8`-Konstanten (`Lean.collectAxioms`) ausschließlich auf `[propext, Classical.choice, Quot.sound]`; `AXIOM_BAD=0`, `DEP_BAD=0`.
- `LEANCHECKER`: `1/1` (nur Replay; `nanoda` nicht verfügbar).
- `NUMERIC_EXACT_GATES`: `CERT_B8_OK sha256=6136554a6971575c1da92bfbaa08626ae26ad9c3b7ae69ab155f44e72f181d07`.
- `MODEL_REVIEW`: `NOT_REVIEWED` (keine unabhängige Zweitmodell- oder Human-Prüfung).
- `HYBRID_CLOSURE_POINTER`: Unverändert unter Commit `55e7c15` (`HybridB4.hybrid_riemannHypothesis : RiemannHypothesis`, `grh-compact@72fead1`).
- `STANDALONE_RH`: **OFFEN** (`katz_divisibility_limit_core` ist unter expliziten Formalgruppen- und Frobenius-Parameter-Voraussetzungen geschlossen; `CMLattice.exists_formal_parameter` selbst bleibt offen).

## Isolierte Mutantentests (B8)

Alle Läufe in frischen temporären Kopien (mit eigenen Build-Verzeichnissen) via `bash verify.sh` (ohne `--update-hashes`).

| Fall | Mutation | Exit-Code | Ergebnis |
| --- | --- | ---: | --- |
| `C0` | Unveränderte Kopie | `0` | `VERIFY_B8_OK`, `certificate_b8.json` byte-identisch (`YES`) |
| `M1` | `require(diff == expected,` → `require(diff != expected,` in `verify_b8.py` | `1` | `GATE_FAILED: S - S^9 != X mod 3` |
| `M2` | `require(v_M[n + m] >= v_M[n] + v_M[m],` → `>` in `verify_b8.py` | `1` | `GATE_FAILED: submult violated at (0,0): 0 < 0 + 0` |
| `M3` | `certificate_b8.json`: `"mr_tight": "323/24"` → `"12"` | `1` | `ERROR: generated certificate differs from committed certificate_b8.json` |
| `M4` | `certificate_b8.json`: `"all_submultiplicative": true` → `false` | `1` | `ERROR: generated certificate differs from committed certificate_b8.json` |

## Nicht-Veränderungen

- `main` / `origin/main` (`92aa70f`), `55e7c15`, `dfd0129`, `4b3642d`, `143064a` unverändert.
- Geparktes Verzeichnis `docs/rh-green-v10/` unberührt.
