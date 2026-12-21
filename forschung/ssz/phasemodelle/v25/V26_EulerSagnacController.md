# V26: `EulerSagnacController` — Euler–Cayley–Differential–Spiral-Controller (J1–J5)

- **Lean-Datei:** [`beweisversuche/V26_SagnacClosure/EulerSagnacController.lean`](../../../abdeckung/dossiers/beweisversuche/V26_SagnacClosure/EulerSagnacController.lean)
- **Axiom-/Compile-Protokoll:** [`EulerSagnacController.compile.log`](../../../abdeckung/dossiers/beweisversuche/V26_SagnacClosure/EulerSagnacController.compile.log)
- **Prüfstand:** Exit 0 unter Lean 4 `v4.35.0-rc4` mit `-DwarningAsError=true`, **0 `sorry`**, `#print axioms`: ausschließlich Standardaxiome (`propext`, `Classical.choice`, `Quot.sound`). *(Im Bereich `beweisversuche/V26_SagnacClosure/` außerhalb des zentralen Voll-Replays.)*
- **Hinweis zur Herkunft:** `SSZ_V26_Euler_Lean_Addendum.zip` war auf diesem Rechner nicht vorhanden; das Modul wurde direkt nach der mathematischen Spezifikation J1–J5 neu formalisiert und vollständig kernelgeprüft.

## Bewiesene Bausteine

### J1 — Komplexe Cayley-Rekonstruktion & Bijektionen
- `beta_sq_add_clockD_sq`: $\beta^2 + D^2 = 1$
- `beta_eq_ratioQ`, `clockD_eq_ratioQ`, `scale_mul_ratioQ`, `scale_div_ratioQ`
- **`eulerZ_eq_cayleyZ`**: $z = \beta + iD = \dfrac{q + i}{q - i}$
- **`invCayley_cayleyZ`**: $i \dfrac{z + 1}{z - 1} = (q : \mathbb{C})$ (exakte positive reelle Rücktransformation)
- `cayleyZ_norm_eq_one` ($\|z\| = 1$), `cayleyZ_im_pos` ($\operatorname{Im}(z) > 0$)
- `eulerAngle_mem_Ioo` ($\theta_E(\eta) \in (0, \pi)$), `cos_eulerAngle` ($\cos\theta_E = \tanh\eta$), `sin_eulerAngle` ($\sin\theta_E = \operatorname{sech}\eta$), `exp_I_eulerAngle` ($e^{i\theta_E} = \operatorname{cayleyZ}(e^\eta)$)
- `eulerAngle_neg` ($\theta_E(-\eta) = \pi - \theta_E(\eta)$), `cot_half_eulerAngle` ($\cot(\theta_E/2) = e^\eta$), `log_cot_half_eulerAngle` ($\eta = \log\cot(\theta_E/2)$)
- **Explizite `Equiv`-Strukturen:** `timesEquivScaleRatio`, `ratioEquivRapidity`, `rapidityEquivEulerAngle`

### J2 — Differentialcontroller (`HasDerivAt`-Beweise)
- `hasDerivAt_beta_rapidity`: $\frac{d\beta}{d\eta} = \operatorname{sech}^2\eta = D^2$
- `hasDerivAt_clockD_rapidity`: $\frac{dD}{d\eta} = -\tanh\eta \operatorname{sech}\eta = -\beta D$
- `hasDerivAt_eulerAngle_rapidity`: $\frac{d\theta_E}{d\eta} = -\operatorname{sech}\eta = -D$
- `hasDerivAt_eulerAngle_beta`: $\frac{d\theta_E}{d\beta} = -\frac{1}{\sqrt{1-\beta^2}}$
- `hasDerivAt_rapidity_beta`: $\frac{d\eta}{d\beta} = \frac{1}{1-\beta^2}$
- `hasDerivAt_clockD_beta`: $\frac{dD}{d\beta} = -\frac{\beta}{\sqrt{1-\beta^2}}$
- `hasDerivAt_circle_invariant`, `hasDerivAt_lightcone_invariant`: Ableitung gleich $0$

### J3 — Kreis- und Boost-Generatoren
- `genJ_sq` ($J^2 = -I$), `genK_sq` ($K^2 = I$)
- **`genJ_not_similar_genK`**: $J$ und $K$ sind über $\mathbb{R}$ nicht ähnlich
- `complex_cos_I_mul` ($\cos(i\eta) = \cosh\eta$), `complex_sin_I_mul` ($\sin(i\eta) = i\sinh\eta$)

### J4 — Goldene Euler-Transposition
- `goldenSpiral_quarter`: $Z(\alpha + \pi/2) = i\varphi Z(\alpha)$
- `goldenSpiral_norm`: $\|Z(\alpha)\| = R_0 \exp(\frac{2\log\varphi}{\pi}\alpha)$
- `unit_circle_proj_not_injective`: $\alpha \mapsto e^{i\alpha}$ verliert Windungsinformation
- `goldenSpiral_injective`: für $R_0 > 0$ ist $Z$ injektiv
- `golden_step_one`: $\beta_1 = 1/\sqrt{5}$, $D_1 = 2/\sqrt{5}$

### J5 — Transportiertes Euler-Kompositionsgesetz auf $(0, \pi)$
- `eulerComp_identity` (Identität $\pi/2$), `eulerComp_inverse` (Inverse $\pi - \theta$), `eulerComp_ne_add` (nicht identisch mit gewöhnlicher Winkeladdition)

## Offene Abgrenzung
- Die Identifikation des strukturellen Phasenwinkels $\alpha$ mit dem kinematischen Euler-Winkel $\theta_E$ bzw. die physikalische Selektion von $D_{\mathrm{in}} = 1/\cosh\eta$ aus der Dynamik bleibt **ausdrücklich offen**.
- Ein interaktives Offline-HTML-Tool (`SSZ_Euler_Transformation_Controller.html`), ein separates `EulerClosureGate.lean` und die Nanoda-Einbindung ins Voll-Replay stehen als nächste Ausbaustufen aus.
