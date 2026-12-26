# Revision 11 — B3: CM-Frobenius-Normalform, `localAsk`-Identität & Torus-Fourier-Darstellung

Eigenständige Mathlib-only Lean-4-Formalisierung (ohne Abhängigkeit von `GreenV5..V10`, `RH_A11` oder `grh-lean`) sowie vollständiges Quellenaudit der E3-Kette und beider Hybrid-Editionen (`grh/` und `grh-compact/`) am gepinnten Referenz-Commit `72fead102f663d5c7a407964a13dc0cf9d977207`.

## Module & Theoremumfang

| Modul | Öffentliche Theoreme | Inhalt |
| --- | ---: | --- |
| `FrobeniusNormalForm.lean` (`GreenV11.B3.Frobenius`) | 16 | Charakteristik-`p`-Potenzkoeffizienten, explizite Lösung `frobSeries R p = ∑_{j≥0} X^{p^{2j}}` von `S - S^{p^2} = X` samt Eindeutigkeit (ohne Nullteilerfreiheits-Annahme), ungerade Frobenius-Kopplungen in `S^p · S`, Legendre-Formel `(p-1) v_p(n!) = n - s_p(n)`, Integralität von `exp(κπ R(X))` (`s_p(n)/(p-1) ≥ 0`) sowie Grad-`(p+1)`-Bewertung `1/(p-1)`. |
| `LocalAskTorusFourier.lean` (`GreenV11.B3.TorusAsk`) | 10 | Exakte Definitionen `localAsk` / `forcedPart` (analog `grh-compact/src/New/Curve/LiveSum.lean:19-24`), Split-/Inert-/Ramified-Spezialfälle, exakte Primzahlpotenz-Identität mit `Λ(n)(1 - χ(n))` und `legendreSym d`, zweistufige Übergangszählung `C_T` (ohne Invertibilitätsannahme) sowie endliche abelsche Fourier-Darstellungen (`1 - Re θ(g)` und `2 sin²(arg(θ(g))/2)`). |
| **Gesamt B3** | **26** | **99** `GreenV11.B3`-Konstanten via `Lean.collectAxioms` geprüft (`AXIOM_BAD=0`, `DEP_BAD=0`). |

Dokumentierte Summe öffentlicher Theoreme **V6–V9 + B1 + B2 + B3**: `489 + 89 + 30 + 26 = 634` (ohne das noch nicht vollständig inventarisierte V5 und ohne das geparkte V10).

## Verifikation

- **Befehl:** `bash docs/rh-green-v11-b3/verify.sh`
- **Ergebnis:** `VERIFY_B3_OK (kernel_axioms=26/26_bad=0, leanchecker=2/2_replay_only, numeric_gates=pass)`
- **Axiome:** ausschließlich `propext`, `Classical.choice`, `Quot.sound` (sowohl für alle 26 öffentlichen Theoreme via `#print axioms` als auch für alle 99 `GreenV11.B3`-Konstanten via `Lean.collectAxioms`).
- **Kernel-Replay:** `leanchecker` 2/2 (nur Replay; `nanoda` nicht verfügbar).
- **Zertifikat (`certificate_b3.json`):** `CERT_B3_OK sha256=8ed74763bdd3c35c8f6d9479307a915f0bf55e1bc69362bf0217aafd9cf9db9f` (Exakt-/50-dps-Regressionsprüfungen, kein formaler Beweis).
  - Frobenius-Teleskopierung und eindeutige ungerade Kopplungen für `p ∈ {3, 5, 7, 13}`.
  - `804` exakte Legendre- und `exp(κπ)`-Prüfungen (`n ∈ [0, 200]`).
  - `two_mul_sum_forcedPart_eq_vonMangoldt` & `forcedPart_twoLevel_eq` für `d = 9239` (invertierbare und nichtinvertierbare Wirkung auf `ℤ/16ℤ`) sowie verzweigtes Spielbeispiel `d_toy = 5` (Fehler `≤ 1.37e-48`).
  - `CT_eq_fourier` / `CT_eq_fourier_sin_sq` auf `ℤ/16ℤ` über alle 16 Verschiebungen (max. Fehler `7.48e-50` bzw. `6.95e-50`, alle Summanden `≥ 0`, trivialer Charakter `0`).

## E3-Quellenaudit & Hybrid-Editionen

Siehe `E3_FROBENIUS_TO_HECKHEIGHT_AUDIT.md`.

Beide Editionen des Referenz-Commits `72fead1` liegen getrennt lokal unter Toolchain `leanprover/lean4:v4.35.0` vor (lokaler Projekt-Build: `v4.35.0-rc4`):
- `grh/` (`src/New/Reduction/OneSidedBound.lean:200`): `eventually_primeRemainder_le_rpow`, Exponent `-1/2 + ε`.
- `grh-compact/` (`src/New/Main.lean:149`): `eventually_primeError_le_rpow`, Exponent `8ε + 2⁻¹ - 1`.

Für beide Editionen existieren **keine** vorab gebauten `.lake/build/lib/lean`-`.olean`-Dateien; der mehrstündige Vollbuild wurde in diesem Lauf ausdrücklich **nicht** gestartet (`NOT RUN`).

## Ehrliche Abgrenzung (offene Lücken)

- `CT_eq_fourier` ist eine **symmetrische Autokorrelation** auf einer endlichen abelschen Gruppe (mit invertierbarer Wirkung). Nichtinvertierbare Restklassen (`gcd(p, M) > 1`) und verzweigte Primzahlen (`p = d`) werden gesondert behandelt.
- `FrobeniusNormalForm.lean` behandelt den Exponentialfaktor `E(X) = exp(κ ψ(X))` der Normalform, **nicht** die Auslöschungskontrolle der vollständigen Theta-Jets.
- Weiterhin **streng offen** für einen eigenständigen Beweis:
  1. eigene CM-Theta-Reihen und Vergleichsformen (`AuxPair.IsTestForm`),
  2. `IsFrobPacking` / `exists_null_coupling_frames` / Hecke-Transfer für eine eigene Konstruktion,
  3. `HeightLe (6 B₀ - dirCost) (ρ⁻¹)` und `heightLe_liftVolume_ratio`,
  4. `RiemannHypothesis`.
