# M1_BoundedT08 — Gewichtete quartische Unterhalbstetigkeit unter `BoundedField d M` (T09)

- **Lean-Datei:** [`../korrektur/M1BoundedT08.lean`](../korrektur/M1BoundedT08.lean)
- **Zugehöriges Ziel:** **T09** (`FinitePlateauTarget`, **noch in Arbeit**)
- **Prüfstand:** Exit 0 unter Lean 4 v4.35.0-rc4 mit `-DwarningAsError=true`, 0 `sorry`, Axiome laut `#print axioms`: `[propext, Classical.choice, Quot.sound]`. *(Noch nicht im älteren Voll-Replay vom 15.12.2026 in `forschung/module.json` registriert.)*

## Mathematischer Inhalt

Dieses Modul verallgemeinert die `L²`/`L⁴`-Abschlussbausteine von `SafeField` ($1/4 \le e^y \le 4$) auf beliebige gleichmäßige Feldschranken `BoundedField d M y` ($0 < d \le e^{y/2} \le M$ f.ü.):

- `boundedField_W4_nonneg`: $0 \le W_4(p, y)$.
- `boundedField_of_ae_tendsto`: `BoundedField d M` bleibt unter f.ü.-Konvergenz $y_n \to y$ erhalten.
- `boundedField_gradL4_integrable`, `boundedField_gradL4_integral_le`: Aus $W_4(y) \le C$ folgt $\int |\nabla y|^4 \le \frac{8\pi G}{\ell^2 d^4} C$.
- `exp_half_mul_memLp2`: Für $g \in L^2$ liegt $e^{y/2} g$ in $L^2$.
- `weighted_grad_weak_L2`: Aus `BoundedField d M (y_n)`, $y_n \to y$ f.ü., gleichmäßiger $L^2$-Gradientenschranke und schwacher Konvergenz $\nabla y_n \rightharpoonup \nabla y$ folgt (über dominierte Konvergenz von $e^{y_n/2} v \to e^{y/2} v$ in $L^2$ und Cauchy–Schwarz) schwache $L^2$-Konvergenz $e^{y_n/2} \nabla y_n \rightharpoonup e^{y/2} \nabla y$.
- `weighted_W4_lsc_of_bounded`: Über `M1QuarticLSC.quartic_lsc_of_weak_L2` folgen sowohl `Integrable (e^{2y} |\nabla y|^4)` als auch $W_4(p, y) \le C$ aus $\forall n,\; W_4(p, y_n) \le C$.
