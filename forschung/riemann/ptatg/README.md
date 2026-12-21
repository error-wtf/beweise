# Prime Torus Arithmetic Tensor Geometry (PTATG) und exakte Producer-Reduktion

Stand 19. Dezember 2026. Drei Module, neu formalisiert am 18./19. Dezember 2026. Keine Entwurfsvorlage: Aussagen und
Beweise sind in diesem Verzeichnis entstanden (KI-gestützte Formalisierung: Orchestrierung durch ZCode, Beweisarbeit
durch Unteragenten derselben Modellfamilie; Rollen nach [AUTHORS.md](../../../AUTHORS.md)). Die Aussagen wurden vor der
Beweisarbeit als Skelett eingefroren. RH-Arbeit und SSZ-Arbeit sind getrennt: Diese Module stehen in keiner Beziehung
zu den SSZ-Modulen.

**Keines dieser Module ist ein Beweis der Riemannschen Vermutung und keine Abschätzung.** Bewiesen sind exakte
Identitäten, eine Konvergenz-Trichotomie und eine Umformulierung der RH; die RH selbst bleibt offen (Mathlib-Definition
`RiemannHypothesis`, im Satz `ptatg_RH_reformulation` als Voraussetzung auf beiden Seiten der Äquivalenz).
Maßgeblich sind allein die Typen im [Satzregister](../../SATZREGISTER.md) und die
[Quittung](../../belege/quittung.json).

## PrimeTorusTensor (12 Aussagen)

Für eine endliche Primzahlmenge `p : ι → ℕ` und `s = σ + it` wird der Tensor `T_P(σ,t) = ⊗_{p∈P} (1, z_p)` mit
`z_p = p^{-σ} e^{-it·ln p}` betrachtet; die Komponente zur Teilmenge `S ⊆ P` ist `∏_{p∈S} z_p = (∏_{p∈S} p)^{-s}`.

| Satz | Aussage |
|---|---|
| `primeComponent_norm`, `primeComponent_cpow` | `‖z_p‖ = p^{-σ}` und `z_p = p^{-(σ+it)}` (für `p > 0`) |
| `primeTensor_norm_sq` | `‖T_P‖² = ∑_S ‖T_S‖² = ∏_{p∈P} (1 + p^{-2σ})` – exakt |
| `primeTensor_phase_blind` | `‖T_P(σ,t₁)‖ = ‖T_P(σ,t₂)‖`: Die euklidische Tensornorm ist **phasenblind** und kann keine Zeta-Nullstellen lokalisieren |
| `primeTensor_norm_sq_critical` | Auf der kritischen Geraden `σ = 1/2`: `‖T_P‖² = ∏(1 + 1/p)` |
| `primeTensor_sum`, `primeTensor_cpow` | Die phasensensitive Kontraktion (Summe aller Komponenten) ist `∏(1 + z_p)`; die Komponenten sind die Potenzen quadratfreier Zahlen |
| `prime_tprod` | Grenzprodukt über alle Primzahlen: `∏'_p (1 + p^{-s}) = ζ(s)/ζ(2s)` für `Re s > 1` |
| `prod_primesBelow_converges`, `prod_primesBelow_mono`, `prod_primesBelow_diverges` | Trichotomie der Norm: beschränkt für `σ > 1/2`, unbegrenzt für `σ ≤ 1/2` |
| `ptatg_RH_reformulation` | `RiemannHypothesis ↔ ∀ s, 1/2 < Re s → s ≠ 1 → ζ(s)/ζ(2s) ≠ 0` |

Die Trichotomie ist bis auf die asymptotische Wachstumsform bewiesen. Der Konvergenzpunkt `σ = 1/2` ist die Polstelle
von `ζ(2σ)` bei `2σ = 1`; das ist eine Aussage über den Nenner `ζ(2s)`, keine über Nullstellen von `ζ(s)`. Nicht
formalisiert ist die Mertens-Asymptotik `∏_{p≤x} (1 + 1/p) ~ (6e^γ/π²)·ln x` (nur numerisch geprüft). Die
Umformulierung ist eine Äquivalenz, kein Fortschritt im Beweis von RH.

## MoebiusProducerReduction (12 Aussagen) und MoebiusProducerReductionErratum (1 Aussage)

Ergänzung zum Vaughan–Fourier–Mellin-Anschluss (Auftrag „RH – Ergänzung", Abschnitt E). Für ein Fenster
`W : ℝ → ℂ` mit Träger in `[1, R]`, `X > R > 1` und `H = ⌊√(RX)⌋` wird *ohne Restglied* bewiesen die exakte Identität

    T_W(X) = Σ_{n≥1} μ(n)/n · W(n/X) = − Σ_{a,b ≤ H} μ(a)μ(b)/(ab) · K_W(ab/X),   K_W(y) = Σ_{m≥1} W(my)/m,

hergeleitet aus der exakten Dirichlet-Zerlegung `μ = 2μ≤H − μ≤H ∗ μ≤H ∗ 1 + μ>H ∗ μ>H ∗ 1`. `K_W` ist die Definition
des Repos (`vaughanK`). Die offene Verpflichtung – eine hinreichend starke Abschätzung der bilinearen Summe – bleibt
offen; bewiesen ist nur die exakte Identität, die sie isoliert. Die Vorzeichenkonvention `−B = S = I` wird nicht berührt.

**Widerlegte Aussage.** `vaughanK_eq_sum_Icc` war in der eingefrorenen Fassung falsch: Aus `R·X/y < N` folgt ohne
untere Schranke an `X` nicht, dass die Reihe `K_W(y)` schon vor `N + 1` endet. Gegenbeispiel: `W` der Indikator von
`6/5`, `R = 2`, `X = 1/2`, `y = 1/10`, `N = 11` – links `1/12`, rechts `0`. Die Negation der ursprünglichen Aussage ist
bewiesen (`vaughanK_eq_sum_Icc_original_false`); die korrigierte Aussage trägt die zusätzliche Hypothese `1 ≤ X`.
Das ist eine berichtigte Aussage mit neuem Beweis, kein Beweis der ursprünglichen Behauptung.

## Grenzen

* Kein Beweis, kein Gegenbeweis und keine Abschätzung zur Riemannschen Vermutung.
* Die numerische Gegenprobe mit sympy vor der Formalisierung (51 von 51 Prüfungen für das Tensor-Modul bestanden) ist
  eine Gegenprobe zur Formalisierung, kein Beweis.
* Keine unabhängige Modellkritik durch einen anderen Modelldienst; geprüft ist die Korrektheit der Aussagen unter
  ihren Voraussetzungen durch Lean, leanchecker und Nanoda.
* Kein Vergleich mit den RH-Formalisierungen von Alpöge/Sernau ([docs/ALPOEGE.md](../../../docs/ALPOEGE.md)): Diese
  arbeiten mit Dirichlet-`L`-Funktionen und einem einseitigen arithmetischen Grenzwertsatz; der hier formalisierte
  Tensor ist ein anderes Objekt.
