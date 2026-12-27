# Review- & Auditprotokoll — Revision 11 (B10)

## Status

- `KERNEL_SOUNDNESS`: Lean `v4.35.0-rc4`, `-DwarningAsError=true`, fehler- und warnungsfrei.
- `AXIOMS`: `15/15` öffentliche Theoreme (`#print axioms`) und `70/70` `GreenV11.B10`-Konstanten (`Lean.collectAxioms`) ausschließlich auf `[propext, Classical.choice, Quot.sound]`; `AXIOM_BAD=0`, `DEP_BAD=0`.
- `LEANCHECKER`: `1/1` (`QuantitativePrimeTorus`, nur Replay; `nanoda` nicht verfügbar).
- `NUMERIC_EXACT_GATES`: `CERT_B10_OK sha256=ca9723f80969c813dff5ac9f6cf01167cdbfa6cb80661fdd53a163a57a2838d7`.
- `MODEL_REVIEW`: `NOT_REVIEWED` (keine unabhängige Zweitmodell- oder Human-Prüfung).
- `HYBRID_CLOSURE_POINTER`: Unverändert unter Commit `55e7c15` (`HybridB4.hybrid_riemannHypothesis : RiemannHypothesis`, `grh-compact@72fead1`; `grh-compact` `leanchecker`: `NOT RUN`).
- `STANDALONE_RH`: **OFFEN** (`(PT)` am arithmetischen Ursprung `z = 1` bleibt streng offen; B10 formalisiert die Haar-Orthogonalität, Momente, Markov-Exponenten, Ableitungsschranke und das Ausnahme-Phasen-Gegenbeispiel `z_p* = -p^{iτ}`).

## Isolierte Mutantentests (B10)

Alle Läufe in frischen temporären Kopien (mit eigenen Build-Verzeichnissen) via `bash verify.sh` (ohne `--update-hashes`).

| Fall | Mutation | Exit-Code | Ergebnis |
| --- | --- | ---: | --- |
| `C0` | Unveränderte Kopie | `0` | `VERIFY_B10_OK`, `certificate_b10.json` byte-identisch (`YES`) |
| `M1` | `energy == expected_energy == Fraction(13, 9)` → `energy == Fraction(1, 1)` in `verify_b10.py` | `1` | `GATE_FAILED: energy mismatch: 13/9 != 13/9` |
| `M2` | `lhs_mom <= rhs_mom` → `lhs_mom > rhs_mom` in `verify_b10.py` | `1` | `GATE_FAILED: higher moment bound failed: 39241/135000 > 37249/101250` |
| `M3` | `certificate_b10.json`: `"quadratic_energy_P235": "13/9"` → `"1"` | `1` | `ERROR: generated certificate differs from committed certificate_b10.json` |
| `M4` | `certificate_b10.json`: `"markov_eps_1_10_A_2_k": 20` → `19` | `1` | `ERROR: generated certificate differs from committed certificate_b10.json` |

## Nicht-Veränderungen

- `main` / `origin/main` (`92aa70f`), `ea3069c`..`8f34032`, `55e7c15`, `quellen/riemann-suite/` und `register/` unverändert.
- Geparktes Verzeichnis `docs/rh-green-v10/` unberührt.
- Provenienz & Deduplizierung der Screenshots: [PROVENANCE_GALLERY.md](PROVENANCE_GALLERY.md).
