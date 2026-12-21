# M1_PlateauRecovery — Glatte radiale Recovery-Sequenz und gleichmäßige obere Schranke (T09)

- **Lean-Datei:** [`../korrektur/M1PlateauRecovery.lean`](../korrektur/M1PlateauRecovery.lean)
- **Zugehöriges Ziel:** **T09** (`FinitePlateauTarget`, **noch in Arbeit**)
- **Prüfstand:** Exit 0 unter Lean 4 v4.35.0-rc4 mit `-DwarningAsError=true`, 0 `sorry`, Axiome laut `#print axioms`: `[propext, Classical.choice, Quot.sound]`. *(Noch nicht im älteren Voll-Replay vom 15.12.2026 in `forschung/module.json` registriert.)*

## Mathematischer Inhalt

Dieses Modul beweist eine **völlig unbedingte, gleichmäßige obere Schranke** an das quartische Infimum für alle Ladungen $Q > 0$:

1. **Elementare 3D-Integrierbarkeits- und AM-GM-Schranken:**
   - 1D-Lorentz-Integral $\int_{-\infty}^\infty (1 + (t/\ell)^2)^{-1}\,dt = \pi \ell$ und 3D-Produkt-Majorante $(|x|^2 + \ell^2)^{-3} \le \ell^{-6} \prod_i (1 + (x_i/\ell)^2)^{-1}$.
   - 3D-AM-GM-Ungleichung $3 (|x_0||x_1||x_2|)^{2/3} \le x_0^2 + x_1^2 + x_2^2$ zur elementaren Schranke $\int_{[-\ell,\ell]^3} |x|^{-2}\,dx \le 72 \ell$.

2. **Glatte radiale Kernfamilie `smoothCoreSeg`:**
   - $y_\varepsilon(x) = \frac{1}{2} \log\frac{|x|^2 + \varepsilon^2}{|x|^2 + \varepsilon^2 + \ell^2}$ ist für jedes $\varepsilon > 0$ glatt auf ganz $\mathbb{R}^3$, liegt in $L^6(\mathbb{R}^3)$ (`smoothCoreY_memLp6`) mit schwachem Gradienten `smoothCoreGrad` in $L^2(\mathbb{R}^3)$ (`smoothCoreGrad_memLp2`, `smoothCoreY_weak`).
   - Gleichmäßige Feldschranke (`smoothCoreSeg_W2_add_W4_le`), unabhängig von $\varepsilon$:
     $$W_2(y_\varepsilon) + W_4(y_\varepsilon) \le \frac{(72 + 2\pi^3)\ell}{4\pi G}.$$

3. **Skalierte Materiebeule und Haupttheorem:**
   - Produkt-`ContDiffBump`-Funktion $\varphi_\varepsilon(x) = \varphi(\varepsilon^{-1} x)$ mit Träger in $[-\varepsilon, \varepsilon]^3$.
   - Alle drei Materiebeiträge $Q^2/(4J_4)$, $T$ und $V$ skalieren linear als $O(\varepsilon) \to 0$.
   - `quarticInfimum_uniform_upper`:
     $$\forall Q > 0,\quad \mathrm{quarticInfimum}(p, Q) \le \frac{(72 + 2\pi^3)\ell}{4\pi G}.$$
