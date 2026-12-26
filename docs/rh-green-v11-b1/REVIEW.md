# REVIEW — Revision 11 (B1): Arithmetic Height and Tensor Lattice Core

**Prüfstatus:** Intern verifiziert (Replay-only via `leanchecker`, **noch kein** unabhängiger Zweit-Audit und **kein** Modell-Zweitmeinungsreview / `NOT_REVIEWED`).

## 1. Objektive Prüfergebnisse

- **Build:** Alle 5 Lean-Module mit `v4.35.0-rc4` und `-DwarningAsError=true` ohne Fehler, ohne Warnungen, ohne Hints gebaut.
- **Axiom- und Abhängigkeitsprüfung (`CheckB1.lean` → `lean.txt`):**
  - `AXIOM_ENTRIES=89 BAD=0` (alle 89 öffentlichen Theoreme: `32 + 19 + 14 + 12 + 12`).
  - `ALL_CONSTANTS=197 AXIOM_BAD=0 DEP_BAD=0` (vollständiger `Lean.collectAxioms`-Sweep über alle `GreenV11`-Konstanten inkl. der 3 privaten Theoreme und aller Definitionen/Hilfskonstanten; ausschließlich `[propext, Classical.choice, Quot.sound]`).
  - Keine Abhängigkeit von `GreenV5..V10`, `RH`, `New` oder `RiemannHypothesis`.
- **Replay:** `leanchecker` `5/5` Exit `0` (**Caveat:** Replay-only gegen vorhandene `.olean`-Bibliotheken; `nanoda` ist lokal nicht installiert).
- **Statische Hygiene:** 0 Treffer für unerlaubtes `sorry`/`axiom`/`admit`/`native_decide`/`unsafe`/`partial`/`opaque`/`implemented_by`/`extern`/`maxHeartbeats` und 0 private Pfade.
- **Exakt-/Numerik-Gates (`verify_b1.py`):**
  - `CERT_B1_OK sha256=ace30ce233a62ee42d7bd317b501bfc1602188650b837c52efb58a2d3326687b`
  - Hinweis: `certificate_b1.json` besteht aus exakten `Fraction`- und 50-dps-Regressionstests; dies sind **keine** formalen Beweise.

## 2. Isolierte Mutantentests (Exit-Code-Nachweis der Gates)

Durchgeführt in isolierten Kopien mit eigenem Build-Verzeichnis (`C0`) bzw. direkter Gate-/Hash-Prüfung (`M1`–`M4`):

| Fall | Manipulation | Exit-Code | Befund |
| --- | --- | ---: | --- |
| `C0` | Unveränderte Kopie, Standardmodus von `verify.sh` | `0` | `C0_CERT_BYTE_IDENTICAL=YES`, `VERIFY_B1_OK` |
| `M1` | `cancel_sum` in `verify_b1.py` um `+1e-6` verschoben | `1` | `GATE_FAIL: Scaling cancellation failed: 0.000001` |
| `M2` | `Z123_expected` um `+1` verfälscht | `1` | `GATE_FAIL: 3-factor Kronecker mismatch: ...` |
| `M3` | `certificate_b1.json` (`allGatesPassed`: `true` → `false`) manipuliert | `1` | `ERROR: generated certificate differs from committed certificate_b1.json` |
| `M4` | Stille Ausgabeänderung (`"dps": 50` → `51`) | `1` | `GATE_FAIL: certificate sha256 mismatch: ...` |

## 3. Abgrenzung, Grenzen und Anti-Zirkularität

1. **Rationale Spezialisierung:** B1 formalisiert die elementare rationale Spezialisierung (`ℚ`, `padicValRat`, endlicher Bewertungsträger), nicht die vollständige algebraische Zahlkörper-/Alle-Einbettungen-Konstruktion aus `grh-lean@72fead1`.
2. **Vorzeichenbehaftete Höhe:** `HeightLe` darf negativ sein (formal bewiesen in `familyHeight_neg_example`: `y_2=8, y_3=9 → -log 72`, `H_* = 1/72`). Sie wird nicht mit der nichtnegativen Weil-Höhe verwechselt.
3. **Keine versteckte Volumenannahme:** In `covolume_add_index_nonneg` wird `b_volume` direkt aus den lokalen Liftoperatoren berechnet. In `lower_bound_from_volume_height` ist `h_volume : b_volume ≤ D * (b + E - h)` ausdrücklich eine **Hypothese**.
4. **Anti-Zirkularität:** `scaled_cancellation_exact` (`2δ + b_volume = 0`), `scaled_cancellation_lower_bound` (`0 ≤ 2δ + b_volume` für beliebiges zulässiges `C`) und `general_scalar_rescaling_invariant` schließen künstliche Primzahlgewinne durch reine Skalierung aus.
5. **Revisionsgrenzen:** `research/rh-green-v9-hankel-countermodel` (`e4efeb3`), `research/rh-green-v8-audit-fixes` (`fe6e485`) und `main` (`92aa70f`) sind unberührt; die Rev-9-Zertifikatsreparatur liegt separat unter `ea3069c` (`research/rh-green-v9-cert-fix`).
6. **Nicht beansprucht:** Kein Beweis von E1–E3 für PTATG/eigene Lifts, kein Hybrid-Build von `grh-lean@72fead1`, kein Beweis von `RiemannHypothesis`.

## 4. Bekannte Prozesshinweise

- Während der Entwicklung deckte das harte Gate in `verify_b1.py` zwei reale Autorenfehler auf (nicht `3`-integrales `C_p[3] = I_2`, korrigiert zu `[[1,0],[-1,3]]`; Vorzeichenfehler `+` statt `-` vor `ν_p(Z₁/Z₂)` in `general_scalar_rescaling_invariant`, sowohl in Lean als auch in Python korrigiert).
- Eine unabhängige Reproduktion dieses Commits in einer sauberen Kopie steht noch aus.
