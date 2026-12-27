# Review- & Auditprotokoll — Revision 11 (B6)

## Status

- `KERNEL_SOUNDNESS`: Lean `v4.35.0-rc4`, `-DwarningAsError=true`, fehler- und warnungsfrei.
- `AXIOMS`: `38/38` öffentliche Theoreme (`#print axioms`) und `116/116` `GreenV11.B6`-Konstanten (`Lean.collectAxioms`) ausschließlich auf `[propext, Classical.choice, Quot.sound]`; `AXIOM_BAD=0`, `DEP_BAD=0`.
- `LEANCHECKER`: `2/2` (nur Replay; `nanoda` nicht verfügbar).
- `NUMERIC_EXACT_GATES`: `CERT_B6_OK sha256=c11853445ead9f1cba50f31103fb6a360b57f01b086f35cfc846f88f0a3202ac`.
- `MODEL_REVIEW`: `NOT_REVIEWED` (keine unabhängige Zweitmodell- oder Human-Prüfung).
- `HYBRID_CLOSURE_PROVENANCE`: Abgeschlossen unter Commit `55e7c15` (`docs/rh-green-v11-b4/hybrid/HybridAdapter18480.lean`, `grh-compact@72fead1`, `New.Main` `9839` Jobs, `EXIT=0`, `visited=207729`, `forbiddenHits=[]`, `BAD=0`). Verwendet `New.eventually_primeError_le_rpow` **und** `New.entireL_ne_zero_of_primeError_le` (nicht unseren früheren A11-Consumer) plus Funktionalgleichung von `ζ`.
- `SUITE_ORIENTATION_AUDIT`: Für `Riemann-Zeta-Zero-Finding-Suite` (`2ec72af`, `docs/RH_PROOF_CANDIDATE_COMPLETE.md`, §§5–6) gilt in nach außen gerichteten Koordinaten `M_-(0) - M_+(0) = E_+ - E_-` statt `E_- + E_+`; mangels lokalem Klon nicht upstream geändert.
- `STANDALONE_RH`: **OFFEN**.

## Isolierte Mutantentests (B6)

Alle Läufe in frischen temporären Kopien (mit eigenen Build-Verzeichnissen) via `bash verify.sh` (ohne `--update-hashes`).

| Fall | Mutation | Exit-Code | Ergebnis |
| --- | --- | ---: | --- |
| `C0` | Unveränderte Kopie | `0` | `VERIFY_B6_OK`, `certificate_b6.json` byte-identisch (`YES`) |
| `M1` | `require(p + 1 < mod, ...)` → `require(p + 1 > mod, ...)` in `verify_b6.py` | `1` | `GATE_FAILED: require p + 1 < 2^s` |
| `M2` | `require(lhs == rhs, ...)` → `require(lhs != rhs, ...)` in `verify_b6.py` | `1` | `GATE_FAILED: spectral diag mismatch: 15 != 15` |
| `M3` | `certificate_b6.json`: `"alpha_p": "3/8"` → `"1/2"` | `1` | `ERROR: generated certificate differs from committed certificate_b6.json` |
| `M4` | `certificate_b6.json`: `"orientationCorrected": true` → `false` | `1` | `ERROR: generated certificate differs from committed certificate_b6.json` |

## Nicht-Veränderungen

- `main` / `origin/main` (`92aa70f`), `fe6e485`, `e4efeb3`, `ea3069c`, `2a26d12`, `3ab2c82`, `8f83f55`, `4e9224b`, `55e7c15`, `dfd0129` unverändert.
- Geparktes Verzeichnis `docs/rh-green-v10/` unberührt.
