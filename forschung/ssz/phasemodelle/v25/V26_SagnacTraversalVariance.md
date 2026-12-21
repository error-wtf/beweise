# V26: `SagnacTraversalVariance` — Gewichteter Varianzsatz für nichtuniforme Sagnac-Profile

- **Lean-Datei:** [`beweisversuche/V26_SagnacClosure/SagnacTraversalVariance.lean`](../../../abdeckung/dossiers/beweisversuche/V26_SagnacClosure/SagnacTraversalVariance.lean)
- **Axiom-/Compile-Protokoll:** [`SagnacTraversalVariance.compile.log`](../../../abdeckung/dossiers/beweisversuche/V26_SagnacClosure/SagnacTraversalVariance.compile.log)
- **Prüfstand:** Exit 0 unter Lean 4 `v4.35.0-rc4` mit `-DwarningAsError=true`, **0 `sorry`**, `#print axioms`: ausschließlich Standardaxiome (`propext`, `Classical.choice`, `Quot.sound`). *(Außerhalb des zentralen Voll-Replays, sodass `quittung.json` und `Release`-CI unverändert grün bleiben.)*

## 1. Endliche Segmentfolgen

Für eine endliche Segmentmenge `s : Finset ι` mit positiven Längen $\ell_i > 0$, lokalen Geschwindigkeiten $|\beta_i| < 1$, konstanter Ausbreitungsgeschwindigkeit $c > 0$ und Gewichten $w_i = (1 - \beta_i^2)^{-1}$:
$$t_+ = \sum_{i \in s} \frac{\ell_i}{c(1 - \beta_i)}, \qquad t_- = \sum_{i \in s} \frac{\ell_i}{c(1 + \beta_i)}, \qquad L = \sum_{i \in s} \ell_i,$$
$$T_H = \frac{2 t_+ t_-}{t_+ + t_-}, \qquad \beta_{\mathrm{eff}} = \frac{t_+ - t_-}{t_+ + t_-}, \qquad D_{\mathrm{eff}} = \frac{2 \sqrt{t_+ t_-}}{t_+ + t_-}.$$

Bewiesene Hauptsätze:
1. **`betaEff_eq_weighted_avg`:** $\beta_{\mathrm{eff}} = \dfrac{\sum_i \ell_i w_i \beta_i}{\sum_i \ell_i w_i}$.
2. **`effective_unit_circle`:** $\beta_{\mathrm{eff}}^2 + D_{\mathrm{eff}}^2 = 1$.
3. **`harmonic_time_sub_rest_eq_variance` (zentraler Varianzsatz):**
   $$T_H - \frac{L}{c} = \frac{1}{c} \sum_{i \in s} \ell_i w_i (\beta_i - \beta_{\mathrm{eff}})^2.$$
4. **`harmonic_time_ge_rest`:** $L/c \le T_H$.
5. **`harmonic_time_eq_rest_iff_const`:** $T_H = L/c \iff \forall i \in s,\; \beta_i = \beta_{\mathrm{eff}}$.
6. **`two_seg_zero_beta_eff_counterexample`:** Für zwei gleich lange Segmente mit $\beta = (b, -b)$ und $0 < |b| < 1$ gilt $\beta_{\mathrm{eff}} = 0$ und $D_{\mathrm{eff}} = 1$, aber $T_H = (L/c)/(1 - b^2) > L/c$.
7. **`distinct_profiles_same_traversal_times`:** Verschiedene Profile $((b, -b)$ vs. $(-b, b))$ liefern exakt dieselben Gesamtlaufzeiten $(t_+, t_-)$ (Nicht-Eindeutigkeit der Rekonstruktion aus zwei Skalaren).

## 2. Allgemeine endliche Maßräume (Integralformalismus)

Für einen endlichen Maßraum $(X, \mu)$ mit $\mu(X) \ne 0$, f.ü. stark messbarem $\beta : X \to \mathbb{R}$ mit $|\beta(x)| < 1$ und integrierbarem Gewicht $w(\beta(x)) = (1 - \beta(x)^2)^{-1}$:
1. **`integral_betaEff_eq_weighted_avg`:** $\beta_{\mathrm{eff}} = \dfrac{\int w(\beta)\beta\,d\mu}{\int w(\beta)\,d\mu}$.
2. **`integral_harmonic_time_sub_rest_eq_variance`:**
   $$T_H - \frac{\mu(X)}{c} = \frac{1}{c} \int_X w(\beta(x))\bigl(\beta(x) - \beta_{\mathrm{eff}}\bigr)^2\,d\mu(x).$$
3. **`integral_harmonic_time_ge_rest`:** $\mu(X)/c \le T_H$.
4. **`integral_harmonic_time_eq_rest_iff_ae_const`:** $T_H = \mu(X)/c \iff \beta =_{\text{f.ü.}} \beta_{\mathrm{eff}}$.

## 3. Grenzen und offene Verpflichtungen

- Alle Sätze gelten für **stationäre** Profile $\beta(s)$, bei denen Hin- und Rückweg dasselbe lokale Gewicht $w(s)$ durchlaufen. Zeitabhängige Rotationsprofile erfordern getrennte Raumzeitereignisse und sind damit nicht abgedeckt.
- Die Identifikation von $D_{\mathrm{eff}}$ mit einer materiellen Eigenzeitrate folgt **nicht** allein aus der Sagnac-Faktorisierung (vgl. Galileisches Gegenbeispiel in `SagnacFactorization.lean`).
