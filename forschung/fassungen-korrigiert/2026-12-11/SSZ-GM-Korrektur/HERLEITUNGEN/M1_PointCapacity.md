# M1_PointCapacity — Radiale Punktkapazität und zweiseitige Schranken (T09)

- **Lean-Datei:** [`../korrektur/M1PointCapacity.lean`](../korrektur/M1PointCapacity.lean)
- **Zugehöriges Ziel:** **T09** (`FinitePlateauTarget`, **noch in Arbeit**)
- **Prüfstand:** Exit 0 unter Lean 4 v4.35.0-rc4 mit `-DwarningAsError=true`, 0 `sorry`, Axiome laut `#print axioms`: `[propext, Classical.choice, Quot.sound]`. *(Noch nicht im älteren Voll-Replay vom 15.12.2026 in `forschung/module.json` registriert.)*

## Mathematischer Inhalt

Dieses Modul definiert die 1D-radiale Kapazitätsklasse und beweist exakte positive und endliche Schranken an die Punktkapazität:

- `CapacityProfile1D`: Radiales Profil $w = e^{y/2}$ mit $w(0) = 0$, $0 < w(r) \le 1$, $w(r) \to 1$, sowie $D_2 = \int r^2 (w'/w)^2\,dr$ und $D_4 = \int r^2 (w')^4\,dr$ (inkl. quantitativer Morrey-/Cauchy-Schranken).
- `pointCapEnergy p c = 2 D_2 / G + 8 \ell^2 D_4 / G`: Exakte 3D-Feldenergie $W_2 + W_4$ in Kugelkoordinaten.
- `pointCapacity p := sInf { pointCapEnergy p c | c }`.
- `pointCap_morrey_lower`: Untere Morrey-Schranke $\frac{\ell}{3\sqrt{3}\,G} \le \mathrm{pointCapEnergy}(p, c)$ für jedes Profil.
- `halfPowerCapProfile`, `halfPowerCapProfile_energy`: Explizites Vergleichsprofil $w(r) = \min(1, \sqrt{r/\ell})$ mit exakter Energie $\ell/G$.
- `pointCapacity_bounds`, `pointCapacity_pos`:
  $$0 < \frac{\ell}{3\sqrt{3}\,G} \le \mathrm{pointCapacity}(p) \le \frac{\ell}{G} < \infty.$$
