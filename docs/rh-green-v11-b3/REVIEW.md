# Review- & Auditprotokoll — Revision 11 (B3)

## Status

- `KERNEL_SOUNDNESS`: Lean `v4.35.0-rc4`, `-DwarningAsError=true`, beide Module fehler- und warnungsfrei.
- `AXIOMS`: `26/26` öffentliche Theoreme (`#print axioms`) und `99/99` `GreenV11.B3`-Konstanten (`Lean.collectAxioms`) ausschließlich auf `[propext, Classical.choice, Quot.sound]`; `AXIOM_BAD=0`, `DEP_BAD=0` (keine Abhängigkeiten von `GreenV5..V10`, `RH`, `New`, `RiemannHypothesis`).
- `LEANCHECKER`: `2/2` (nur Replay; `nanoda` nicht verfügbar).
- `NUMERIC_EXACT_GATES`: `CERT_B3_OK sha256=8ed74763bdd3c35c8f6d9479307a915f0bf55e1bc69362bf0217aafd9cf9db9f`.
- `MODEL_REVIEW`: `NOT_REVIEWED` (keine unabhängige Zweitmodell- oder Drittinstanz-Prüfung).
- `EXTERNAL_HYBRID_BUILD`: `NOT RUN` (weder `grh/` noch `grh-compact/` besitzen `.lake/build/lib/lean`-`.olean`-Dateien; Toolchain `v4.35.0` getrennt installiert).
- `STANDALONE_RH`: **OFFEN**.

## Isolierte Mutantentests (B3)

Ausgeführt in isolierten temporären Kopien mit frischen `B3_BUILD_DIR`-Verzeichnissen:

| Fall | Mutation | Exit-Code | Ergebnis |
| --- | --- | ---: | --- |
| `C0` | Unveränderte Kopie | `0` | `VERIFY_B3_OK`, `certificate_b3.json` byte-identisch (`YES`) |
| `M1` | Legendre-Gate `(p - 1) * vp == n - sp + 1` in `verify_b3.py` | `1` | `GATE_FAIL: Legendre failed for p=3, n=0` |
| `M2` | Fourier-Fehler `+ 1e-6` in `verify_b3.py` | `1` | `GATE_FAIL: CT_eq_fourier error too large: 0.000001...` |
| `M3` | `certificate_b3.json`: `"allGatesPassed": false` | `1` | `ERROR: generated certificate differs from committed certificate_b3.json` |
| `M4` | `certificate_b3.json`: `"dps": 51` (stille Änderung) | `1` | `ERROR: generated certificate differs from committed certificate_b3.json` |

## Saubere `git archive`-Replays vorheriger Commits

*(Hinweis: Durchgeführt in isolierten temporären Verzeichnissen mit frischen Build-Ordnern durch denselben Agenten — **kein** unabhängiges Zweitmodell- oder Human-Audit.)*

| Commit | Stand | Exit-Code | Ergebnis |
| --- | --- | ---: | --- |
| `ea3069c` | Rev 9 Zertifikatsreparatur | `0` | `VERIFY_V9_OK (kernel_axioms=78/78_bad=0, leanchecker=3/3_replay_only, numeric_gates=pass)` |
| `2a26d12` | Rev 11 B1 | `0` | `VERIFY_B1_OK (kernel_axioms=89/89_bad=0, leanchecker=5/5_replay_only, numeric_gates=pass)`, `CERT_B1_OK sha256=ace30ce233a62ee42d7bd317b501bfc1602188650b837c52efb58a2d3326687b` |
| `3ab2c82` | Rev 11 B2 (gegen frisch gebautes B1) | `0` | `VERIFY_B2_OK (kernel_axioms=30/30_bad=0, leanchecker=2/2_replay_only, numeric_gates=pass)`, `CERT_B2_OK sha256=aa38098e7d334a2980ab02626b9eb317a45d97cf4082c90dda8872d58d7e7b78` |

## Nicht-Veränderungen

- `main` (`92aa70f`), `fe6e485`, `e4efeb3`, `ea3069c`, `2a26d12`, `3ab2c82` unverändert.
- Geparktes Verzeichnis `docs/rh-green-v10/` unberührt.
- Kein Push oder Merge nach `main`.
