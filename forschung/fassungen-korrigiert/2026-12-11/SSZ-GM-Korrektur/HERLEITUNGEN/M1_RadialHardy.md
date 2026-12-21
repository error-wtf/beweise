# M1_RadialHardy — Kernersatz, radiale Hardy-Ungleichung und Kapazitätsabstand (T09)

- **Lean-Datei:** [`../korrektur/M1RadialHardy.lean`](../korrektur/M1RadialHardy.lean)
- **Zugehöriges Ziel:** **T09** (`FinitePlateauTarget`, **noch in Arbeit**)
- **Prüfstand:** Exit 0 unter Lean 4 v4.35.0-rc4 mit `-DwarningAsError=true`, 0 `sorry`, Axiome laut `#print axioms`: `[propext, Classical.choice, Quot.sound]`. *(Noch nicht im älteren Voll-Replay vom 15.12.2026 in `forschung/module.json` registriert.)*

## Mathematischer Inhalt

Dieses Modul formalisiert die zentralen 1D-Ungleichungen für das Plateau-Argument (V5-Dossier):

1. **Kernersatz-Konstanten und exakte Energie:**
   - `coreA p = 2 / (9 G)`, `coreB p = 8 ℓ² / (27 G)`.
   - `core_W2_alpha`, `core_W4_alpha`, `core_energy_third`, `core_energy_half`: Exakte Feldenergie des radialen Potenzkerns $w(s) = z(s/r)^\alpha$ für $\alpha > 1/4$ sowie Spezialfälle $\alpha = 1/3$ und $\alpha = 1/2$.
   - `core_gap_lower_on_inner`: Aus $\Delta \le A r + B z^4/r$ folgt $(\Delta / (2B)) r \le z^4$ auf $(0, \Delta/(2A)]$.

2. **Radiale Hardy-Ungleichung (Exponent 4):**
   - `young_three_four`: Elementare Young-Ungleichung $4 u^3 v \le 3 u^4 + v^4$.
   - `hardy_pointwise_young`: Punktwertige Young-Abschätzung für $F^3 F' / r$.
   - `radial_hardy_four_Icc`: Auf jedem kompakten Intervall $[a, b]$ mit $0 < a \le b$ gilt
     $$\int_a^b \frac{F(r)^4}{r^2}\,dr \le 4\frac{F(a)^4}{a} + 256 \int_a^b r^2 F'(r)^4\,dr.$$

3. **Logarithmische untere Feldschranke und obere Ladungsschranke:**
   - `capacity_distance_field_lower`: Aus $c r \le w(r)^4$ auf $(0, r_0]$ und $\int_{r_1}^{r_0} (w(r)-a)^4/r^2\,dr \le 256 D_4$ folgt $a > 0$ und
     $$a^4 \ge \frac{c r_0}{16} \exp\!\left(-\frac{4096 D_4}{c}\right).$$
   - `plateauQbar`, `plateauQbar_pos`, `plateau_energy_lower_of_HG`: Aus der Hardy-Materieabschätzung `(HG)` folgt $E^* \le Q^2/(4J) + T + V + W$ für alle $Q \ge \bar{Q}$.
