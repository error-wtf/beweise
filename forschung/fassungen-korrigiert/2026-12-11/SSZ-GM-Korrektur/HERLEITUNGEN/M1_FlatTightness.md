# M1_FlatTightness — Nichtverschwinden und Tightness für das flache Funktional (T04/T01)

- **Lean-Datei:** [`../korrektur/M1FlatTightness.lean`](../korrektur/M1FlatTightness.lean)
- **Zugehöriges Ziel:** T04 (`FlatCompactnessTarget`) und T01 (`FlatThresholdTarget`) im Modell M1 (Testklasse $C_c^\infty(\mathbb{R}^3)$)
- **Prüfstand:** Exit 0 unter Lean 4 v4.35.0-rc4 mit `-DwarningAsError=true`, 0 `sorry`, 0 eigene `axiom`-Deklarationen. *(Noch nicht im älteren Voll-Replay vom 15.12.2026 in `forschung/module.json` registriert.)*

## Mathematischer Inhalt

Dieses Modul stellt die grundlegenden a-priori-Schranken und die Konzentrationsabschätzung (Nichtverschwinden) für Minimierungsfolgen des flachen Funktionals bereit:

1. **Zulässigkeit & Energie-zu-Norm-Schranken:**
   - `vacuum_safe`: Das Vakuumprofil $y \equiv 0$ erfüllt `SafeField`.
   - `flat_nonempty`: `FlatDomain p` ist nichtleer.
   - `flat_shell_integrable`, `flat_shell_integral`: Integrierbarkeit und exaktes Integral der Schalen-/Manteldichte.
   - `flat_bounds_of_le`: Gleichmäßige Schranken an $\|\nabla f\|_{L^2}^2$, $\|f\|_{L^2}^2$ und das Potentialintegral aus einer Energieschranke $E$.
   - `flat_density_sq_integrable`, `flat_density_cube_bound`: $L^2$- und $L^3$-Kontrolle der Dichte $\rho = |f|^2$.

2. **Gewinndichte `flatGain` und Defekt `flatDefect`:**
   - `flatGain p f x`, `flatDefect p t f x`: Messen den streng sublinearen Potentialgewinn gegenüber der Massengeraden $m^2 \rho$.
   - `flatGain_nn`, `flatGain_le_linear`, `flatGain_integrable`, `flatGain_lower`: Für Energien $e < mQ$ erzwingt `flatGain_lower` eine strikt positive Gewinndichte.
   - `logGain_le_sq`, `flatGain_le_sq`: Quadratische obere Schranke an den logarithmischen Gewinn für die Ausschlussargumente im Kleindichte-Bereich (Nichtverschwinden / Lions-Konzentration).

## Rolle in der Beweiskette

`M1FlatTightness.lean` bildet die analytische Grundlage für [`M1FlatClosure.lean`](M1_FlatClosure.md) (T04) und indirekt für [`M1FlatThreshold.lean`](M1_FlatThreshold.md) (T01).
