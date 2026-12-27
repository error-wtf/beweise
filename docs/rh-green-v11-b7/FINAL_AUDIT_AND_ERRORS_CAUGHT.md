# Revision 11 (B7) — Vollständige Prüfung, Fehlerkorrekturen & Status der Riemannschen Vermutung

> **Kernaussage:**
> 1. Der **formale Hybridbeweis** (`HybridB4.hybrid_riemannHypothesis : RiemannHypothesis`, Commit `55e7c15`, `grh-compact@72fead1`, Lean `v4.35.0`, `9.839` Build-Jobs, `207.729` transitiv untersuchte Konstanten, `0` Zusatzaxiome, `0` verbotene RH-Enddeklarationen) ist **bereits vollständig kompiliert**.
> 2. Der **eigenständige Mathlib-only Pfad** (`V6–V9 + B1–B7`, `745` öffentliche Theoreme, ohne V5/V10/Hybrid) ist **kein** abgeschlossener eigenständiger Beweis von `RiemannHypothesis`, weil zentrale CM-Theta-, Katz-, Testform-, Twist- und Nullstellendichtesätze weiterhin nur extern (`grh-compact@72fead1`) formalisiert vorliegen.
> 3. Bei der Zeilenprüfung der vorgelegten Schlussfassung gegen `grh-compact@72fead1` wurden **fünf konkrete Ungenauigkeiten bzw. echte Fehler** gefunden und in `FinalSynthesis.lean` exakt korrigiert (inkl. formalem Gegenbeispiel).

---

## 1. Gefundene Fehler & Präzisierungen gegenüber den Quelltexten

| # | Stelle im vorgelegten Entwurf | Tatsächlicher Befund in `grh-compact@72fead1` / `55e7c15` | Korrektur / Nachweis in B7 |
|---|---|---|---|
| **1** | Mellin-Gl. `(4)`: `∫_Y^∞ (X^{β-1} - R_d(X)) X^{-s} dX = 1/(s-β) - Φ_d(s) + E_Y(s)` | Exakt gilt `∫_Y^∞ X^{β-1-s} dX = Y^{β-s}/(s-β)`, **nicht** `1/(s-β)` für `Y > 1`; erst die ganze Differenz `(Y^{β-s} - 1)/(s-β)` lässt sich in `E_Y(s)` absorbieren. | Formal bewiesen in `mellin_tail_eq` und `mellin_tail_sub_pole_entire` (via `dslope`). |
| **2** | Abschnitt 3 (Twist-Wahl & Allquantor) & Tabelle im 1. Teil | `entireL_ne_zero_of_primeError_le` (`OneSidedCriterion.lean:28-30`) verlangt `R_d(X) ≤ X^{β-1}` für **alle** Primzahlen `d ≡ 9239 [MOD 18480]` (nicht nur ein vorab gewähltes `d`) und wählt dann `d` ohne Nullstelle auf `Re s ≥ β, |Im s| ≤ |τ₀|` (`ZeroFreeTwist.lean:193-196`). Zudem wird der Mellin-Landau-Schritt **innerhalb von `grh-compact`** Lean-formal aufgerufen (`HybridAdapter18480.lean:19, 161`), nicht erst als reine Prosa im Adapter nachgeliefert. | Exakt dokumentiert; `parameters18480_arith` und `landau_residue_neg` in `FinalSynthesis.lean`. |
| **3** | 2. Entwurf: `V^{|G|} = ∏_χ A_χ B_χ` | Es fehlte der feste globale Faktor `t · C₀`; erst der 3. Entwurf korrigiert dies auf `∏_χ A_χ B_χ (t C₀)` (`HeckeValueHeight.lean:165-166`). | Formal bewiesen in `exists_factorisation_three_le`. |
| **4** | 3. Entwurf, §5: `|ι(N² ⟨Ξ, u⟩ / r)| = |ι(A_φ B_χ t C₀)| · |ŝ(ψ)|_p` | (a) In `exists_test_form_inner_kernelForm` (`HeckeValueHeight.lean:92-93`) steht zusätzlich der Multinomialfaktor `(∏ τ, (X.jetDeg τ)!) / α.prod (fun _ k => k!)`. (b) Das Verknüpfen von `hs1`, `hfourier` und `hpigeon` liefert **`≥`**, nicht `=` (während `t` gegen `κ₀¹²/t` und `C_ψ` in `r = C_ψ / C₀` via `ratio_eq_intAlgPart_div`, `TriangleLevelExponent.lean:131`, exakt herausfallen). | Formal bewiesen in `test_form_ineq_A`, `rank_one_projection_height_step` (`N⁴/N = N³`) und `hecke_height_combine_6B0` (`γ_sum ≤ B₀`, `FitTwists.lean:258`). |
| **5** | 3. Entwurf, §6: **„Wegen `h ≥ 0` und `D/2 ≤ n ≤ D` erhalten wir `mr ≤ 7E + 4δ/D`“** | **Echter Beweisfehler ohne Zusatzannahme!** In `Main.lean:128-145` ist `h = h_main - m·rem + L` ausdrücklich **nicht** als `≥ 0` vorausgesetzt (schließlich wird `m·rem` erst von oben beschränkt!). Der echte Beweis nutzt `1 - 4/b² ≤ n/D ≤ 1` (`LongForms.lean:79`) und die Grobschranke `-h ≤ b² x⁹⁹` (`Main.lean:128-129`) und erhält `m·rem ≤ 4L + 4x⁹⁹ + 10 log(1+b²) · budget ≤ logB² · budget = f a (log b)⁵`. | `star_inequality_exact` (echter Pfad), `star_inequality_conditional_7E` (nur mit `0 ≤ h_main`), und **`star_inequality_7E_counterexample`** (`D=2, n=1, h_main=-10, E=1, δ=0, m=1, r=10, c=-19` ⇒ `mr = 10 > 7`). |

---

## 2. Exakte Bestandsaufnahme: Hybrid vs. Eigenständig

| Pfad | Status | Umfang / Evidenz |
|---|---|---|
| **Hybridabschluss (`55e7c15`)** | **Abgeschlossen (kompiliert)** | `HybridB4.hybrid_riemannHypothesis : RiemannHypothesis` (`docs/rh-green-v11-b4/hybrid/HybridAdapter18480.lean`), `grh-compact@72fead1`, Lean `v4.35.0`, `9.839` Jobs, `visited=207729`, `extra=[]`, `forbiddenHits=[]`, `BAD=0`. Nutzt `eventually_primeError_le_rpow` + `entireL_ne_zero_of_primeError_le` + Funktionalgleichung von `ζ` (nicht `New.grh`). **Offen am Audit:** `leanchecker` auf `grh-compact` `NOT RUN`, `MODEL_REVIEW = NOT_REVIEWED`. |
| **Eigenständige Mathlib-only Reihe (`V6–V9 + B1–B7`)** | **Algebraisch-kombinatorische Kerne geschlossen** | `489 + 89 + 30 + 26 + 20 + 37 + 38 + 16 = 745` öffentliche Theoreme (ohne V5, ohne geparktes V10, ohne Hybrid `55e7c15`). Alle `0` `sorry`, `0` Zusatzaxiome, `leanchecker` replay-only. |
| **Eigenständige `RiemannHypothesis` (ohne `grh-compact`)** | **STRENG OFFEN** | Weiterhin nicht eigenständig formalisiert: `CMLattice.exists_log_theta` in `𝒪[[φ]]`, `thetaProducts_normal_form` inkl. `IsIntegralOnNullCone`, `katz_divisibility_limit`, konkretes `IsCarriedBy` auf CM-Theta-Produkten & Tight-Frame-Abstieg (`Data.depth_indicator_jet`), `exists_test_form_inner_kernelForm`, `exists_isFitFamily`, `heightLe_liftVolume_ratio`, `exists_entireL_quadTwist_ne_zero`, konkreter `x₀`-Schwellenbeweis aus `Data.scale`, `RiemannHypothesis`. |

---

## 3. Fazit

Es gibt keinen Grund, eine weitere Schein-„Abschlussversion“ zu erfinden:
- Wer einen **maschinenprüften formalen Lean-4-Beweis von `RiemannHypothesis` (Hybrid)** sucht, hat ihn exakt in `HybridB4.hybrid_riemannHypothesis` (`55e7c15`).
- Wer einen **vollständig eigenständigen (zero-`grh-compact`) Beweis von `RiemannHypothesis`** verlangt, hat ihn **noch nicht**; jeder Schritt, der `KatzDivisibility.lean`, `LogTheta.lean`, `GluedFormTheta.lean`, `HeckeValueHeight.lean`, `LiftVolumeHeight.lean`, `FitTwistsExist.lean` oder `ZeroFreeTwist.lean` zitiert statt eigenständig beweist, bleibt extern abhängig.
