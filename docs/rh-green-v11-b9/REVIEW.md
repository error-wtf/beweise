# Review- & Auditprotokoll — Revision 11 (B9)

## Status

- `KERNEL_SOUNDNESS`: Lean `v4.35.0-rc4`, `-DwarningAsError=true`, fehler- und warnungsfrei.
- `AXIOMS`: `17/17` öffentliche Theoreme (`#print axioms`) und `67/67` `GreenV11.B9`-Konstanten (`Lean.collectAxioms`) ausschließlich auf `[propext, Classical.choice, Quot.sound]`; `AXIOM_BAD=0`, `DEP_BAD=0`.
- `LEANCHECKER`: `2/2` (`LubinTateFrobenius`, `PTATGWindowLandau`, nur Replay; `nanoda` nicht verfügbar).
- `NUMERIC_EXACT_GATES`: `CERT_B9_OK sha256=89217a5d355a8d689d6952af3adc978491618c99a71aa2506f52b5d9fac4669e`.
- `MODEL_REVIEW`: `NOT_REVIEWED` (keine unabhängige Zweitmodell- oder Human-Prüfung).
- `HYBRID_CLOSURE_POINTER`: Unverändert unter Commit `55e7c15` (`HybridB4.hybrid_riemannHypothesis : RiemannHypothesis`, `grh-compact@72fead1`; `grh-compact` `leanchecker`: `NOT RUN`).
- `STANDALONE_RH`: **OFFEN** — sowohl für den direkten PTATG-Weg (offene Hauptverpflichtung `(PT)`) als auch für den eigenständigen CM-Theta-Weg (konkrete CM-Realisierung & Testform-Transfer).

## Isolierte Mutantentests (B9)

Alle Läufe in frischen temporären Kopien (mit eigenen Build-Verzeichnissen) via `bash verify.sh` (ohne `--update-hashes`).

| Fall | Mutation | Exit-Code | Ergebnis |
| --- | --- | ---: | --- |
| `C0` | Unveränderte Kopie | `0` | `VERIFY_B9_OK`, `certificate_b9.json` byte-identisch (`YES`) |
| `M1` | `c2` → `(c2 + 1)` in `lhs` von `verify_b9.py` | `1` | `GATE_FAILED: S + 2 S^5 != X in F_5[[X]]/(X^126)` |
| `M2` | `rhs -= mobius(a) * mobius(b)` → `+=` in `verify_b9.py` | `1` | `GATE_FAILED: window identity failed at n=41: -1 != 1` |
| `M3` | `certificate_b9.json`: `"M2_norm_sq": "5/4"` → `"1"` | `1` | `ERROR: generated certificate differs from committed certificate_b9.json` |
| `M4` | `certificate_b9.json`: `"window_checked": 11` → `10` | `1` | `ERROR: generated certificate differs from committed certificate_b9.json` |

## Nicht-Veränderungen & Provenienz

- `main` / `origin/main` (`92aa70f`), `ea3069c`, `2a26d12`, `3ab2c82`, `8f83f55`, `4e9224b`, `55e7c15`, `dfd0129`, `4b3642d`, `143064a`, `35a8cab` unverändert.
- Geparktes Verzeichnis `docs/rh-green-v10/` unberührt.
- Provenienz, Autorenschaft (`AUTHORS.md`) und Vergleich mit `openai/math`: [PROVENANCE_AND_AUTHORSHIP.md](PROVENANCE_AND_AUTHORSHIP.md).
