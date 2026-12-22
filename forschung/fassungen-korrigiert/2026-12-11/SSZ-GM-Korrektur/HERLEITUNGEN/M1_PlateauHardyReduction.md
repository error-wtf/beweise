# M1_PlateauHardyReduction — Skaleninvariante 3D-Hardy-Reduktion für T09 & `CAP-DEFICIT`-Obstruktion

- **Lean-Datei:** [`beweisversuche/T09_Vorarbeiten/M1PlateauHardyReduction.lean`](../../../../abdeckung/dossiers/beweisversuche/T09_Vorarbeiten/M1PlateauHardyReduction.lean)
- **Compile-Log:** [`M1PlateauHardyReduction.compile.log`](../../../../abdeckung/dossiers/beweisversuche/T09_Vorarbeiten/M1PlateauHardyReduction.compile.log)
- **Zugehöriges Ziel:** **T09** (`FinitePlateauTarget`, **OPEN / in Arbeit**)
- **Prüfstand:** Exit 0 unter Lean 4 v4.35.0-rc4 mit `-DwarningAsError=true`, `0 sorry`, ausschließlich Standardaxiome `[propext, Classical.choice, Quot.sound]`.

## Mathematischer Kern

Die bisherige Reduktion [`M1PlateauGravityReduction.lean`](../../../../abdeckung/dossiers/beweisversuche/T09_Vorarbeiten/M1PlateauGravityReduction.lean) erforderte `CAP-DEFICIT` in der Form $E_* - (W_2 + W_4) \le C \cdot c$ ($c \le e^y$). Unter der exakten Substitution $w(x) = e^{y(x)/2}$ wird der quartische Term jedoch zum 3D-4-Laplace-Funktional (`W4_density_eq_16_grad_w_four`):
$$e^{2y}|\nabla y|^4 = 16\,|\nabla w|^4.$$

Dessen singuläre Fundamentallösung $w(r) = (r/\ell)^{1/3}$ ($y(r) = \frac23\log(r/\ell)$, abgeschnitten bei $\log c$, Radius $r_0 = \ell c^{3/2}$) liefert ein Defizit $d(c) = \Theta(\sqrt c)$ statt $O(c)$.

## Bewiesene Sätze

1. **`radSq_nonneg`** und **`W4_density_eq_16_grad_w_four`**: exakte Transformation der $W_4$-Energiedichte.
2. **`hardy_product_scale_invariant`**: Für **jedes** Potenzprofil $e^y = (r/\ell)^\alpha$ ($\alpha > 1/2$) mit $r_0 = \ell c^{1/\alpha}$ und $d = \kappa c^{2-1/\alpha}$ hebt sich $c$ exakt weg:
   $$r_0^2 c^{-4} d^2 = (\ell\kappa)^2.$$
3. **`cap_deficit_exponent_obstruction`**: Für das 3D-4-Laplace-Profil ($\alpha = 2/3$, $d(c) = \kappa\sqrt c$) existiert **kein** $C \in \mathbb{R}$ mit $\kappa\sqrt c \le C c$ für alle $c > 0$, während das Hardy-Produkt $r_0^2 c^{-4} d(c)^2 = (\ell\kappa)^2$ identisch konstant bleibt.
4. **`coord_ibp_hardy`**, **`hardy_3d_smooth_reg`**, **`hardy_3d_smooth`**: Elementarer vollständiger Beweis der **3D-Hardy-Ungleichung** für alle $f \in C_c^1(\mathbb{R}^3)$ (über $\operatorname{div}\!\bigl(\mathbf x / (|\mathbf x|^2 + \varepsilon^2)\bigr) = (|\mathbf x|^2 + 3\varepsilon^2)/(|\mathbf x|^2 + \varepsilon^2)^2$, Koordinaten-FTC, punktweise quadratische Ergänzung ohne `sqrt`/Hölder und Fatou-Grenzwert $\varepsilon \downarrow 0$):
   $$\int_{\mathbb{R}^3} \frac{f(\mathbf x)^2}{|\mathbf x|^2 + \varepsilon^2}\,d\mathbf x \le 4\int_{\mathbb{R}^3} |\nabla f(\mathbf x)|^2\,d\mathbf x.$$
5. **`deficit_of_hardy_envelope`** & **`finitePlateauTarget_of_hardy_envelope`**: Aus der skaleninvarianten kritischen Hardy-Hülle $\kappa |\mathbf x - \mathbf x_0| d \le e^{2y(\mathbf x)}$ (unabhängig von $c = \inf e^y$) und der 3D-Hardy-Schranke folgt unmittelbar
   $$4 J_4(p, u)\,(E_* - H_4(p, u)) \le \frac{4}{\kappa^2}$$
   und bei Existenz subkritischer Minimierer der unveränderte Zieltyp `FinitePlateauTarget p`.

## Ehrlicher Status

Die Reduktion ersetzt die zu starke $O(c)$-Bedingung durch die exakt 4-Laplace-kompatible skaleninvariante 3D-Hardy-Hülle. Die globale 3D-`W^{1,4}`-Kapazitätsschranke selbst (der Nachweis der Hülle bzw. einer äquivalenten Fefferman–Phong-Schranke für beliebige $u \in \mathrm{QuarticDomain}\,p$), die obere Feldschranke, Straffheit und `FinitePlateauTarget p` bleiben weiterhin **offen**.
