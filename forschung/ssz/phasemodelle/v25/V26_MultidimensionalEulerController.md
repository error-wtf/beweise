# V26: `MultidimensionalEulerController` — Räumliche Richtung & `S³₊`-Halbsphäre

- **Lean-Datei:** [`beweisversuche/V26_SagnacClosure/MultidimensionalEulerController.lean`](../../../abdeckung/dossiers/beweisversuche/V26_SagnacClosure/MultidimensionalEulerController.lean)
- **Axiom-/Compile-Protokoll:** [`MultidimensionalEulerController.compile.log`](../../../abdeckung/dossiers/beweisversuche/V26_SagnacClosure/MultidimensionalEulerController.compile.log)
- **Prüfstand:** Exit 0 unter Lean 4 `v4.35.0-rc4` mit `-DwarningAsError=true`, **0 `sorry`**, `#print axioms`: ausschließlich `[propext, Classical.choice, Quot.sound]`.

## Bewiesene Sätze

- **`speed_sq_rotation_invariant`:** $v_x^2 + v_y^2 = (c\beta)^2$ für alle räumlichen Bewegungswinkel $\alpha$.
- **`sphere_invariant_2d` & `sphere_invariant_3d`:** $v_x^2/c^2 + v_y^2/c^2 + D^2 = 1$ sowie $(v_0^2+v_1^2+v_2^2)/c^2 + D^2 = 1$.
- **`openBallEquivUpperHemisphere`:** explizite `Equiv`-Bijektion zwischen dem offenen 3D-Einheitsball und der offenen oberen Einheitshalbsphäre $S^3_+$.
- **`direction_singular_at_zero`:** Koordinatensingularität der Bewegungsrichtung $\alpha$ bei $\beta = 0$.
- **`preset_relativistic`:** exakte Kontrolle für $\beta = 3/5 \Rightarrow D = 4/5, \gamma = 5/4, \Sigma/T_0 = 25/8$.

## Grenzen
- Der räumliche Bewegungswinkel $\alpha$ und der kinematische Euler-Winkel $\theta_E$ sind strikt getrennt.
- Eine kompakte `S³₊`-Parametrisierung ist für sich genommen keine Herleitung der Raumzeitmetrik.
