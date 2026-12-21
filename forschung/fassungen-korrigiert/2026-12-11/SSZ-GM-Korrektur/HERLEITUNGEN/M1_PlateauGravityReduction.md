# M1_PlateauGravityReduction — Reduktion beider T09-Bedingungen auf eine reine Gravitationsfeldschranke

- **Lean-Datei:** [`beweisversuche/T09_Vorarbeiten/M1PlateauGravityReduction.lean`](../../../../abdeckung/dossiers/beweisversuche/T09_Vorarbeiten/M1PlateauGravityReduction.lean)
- **Zugehöriges Ziel:** **T09** (`FinitePlateauTarget`, **OPEN / in Arbeit**)
- **Prüfstand:** Exit 0 unter Lean 4 v4.35.0-rc4 mit `-DwarningAsError=true`, 0 `sorry`, Axiome laut `#print axioms`: `[propext, Classical.choice, Quot.sound]`. *(Im Bereich `beweisversuche/T09_Vorarbeiten/` außerhalb des zentralen Voll-Replays.)*

## Inhalt und bewiesene Sätze

Dieses Modul eliminiert sowohl das Materiefeld $f$ als auch die Ladung $Q$ aus den beiden offenen Bedingungen von `M1PlateauDeficit.finitePlateauTarget_iff`:

1. **`J4_le_weightedV_of_exp_lower`**
   Aus $0 < c \le e^{y(x)}$ für alle $x \in \mathbb{R}^3$ folgt punktweise
   $$e^{-4y(x)} \rho(x) \le \frac{1}{m_*^2 c^2} \, e^{-2y(x)} \operatorname{pot}(\rho(x))$$
   und damit integriert
   $$J_4(p, u) \le \frac{V(p, f, y)}{m_*^2 c^2}.$$

2. **`deficit_of_gravity_cap_bound`**
   Gilt die reine Gravitationsfeldschranke
   $$E_* - (W_2(y) + W_4(y)) \le C \cdot c$$
   mit $0 < c \le e^{y(x)}$, so folgt (für $d \le 0$ trivial, für $d > 0$ über `M1PlateauMatterPos.deficit_of_matter_weighted_bound`) die gleichmäßige Defizitschranke mit der expliziten Konstante $B = C^2 / m_*^2$:
   $$4 J_4(p, u) (E_* - H_4(p, u)) \le \frac{C^2}{m_*^2}.$$

3. **`uniform_exp_half_lower_of_gravity_cap_bound`**
   Dieselbe Gravitationsfeldschranke liefert für jedes subkritische Profil mit $\mathcal{E}_Q^{(4)}(u) \le E_* - \delta$ unmittelbar die gleichmäßige punktweise untere Feldschranke
   $$\sqrt{\frac{\delta}{C}} \le e^{y(x)/2} \qquad \forall x \in \mathbb{R}^3.$$

4. **`finitePlateauTarget_of_gravity_cap_bound`**
   Bündelt den Anschluss an `M1PlateauDeficit.finitePlateauTarget_iff`: Eine einzige gleichmäßige Gravitationsfeldschranke (`CAP-DEFICIT`) zusammen mit der Existenz subkritischer Minimierer (unter Nutzung der daraus folgenden unteren Feldschranke) impliziert `FinitePlateauTarget p`.

## Was weiterhin offen bleibt

- Die **reine Gravitationsfeldschranke (`CAP-DEFICIT`)** selbst:
  `∃ C, ∀ u, ∃ c > 0, (∀ x, c ≤ exp (u.1.2.y x)) ∧ E* - (W2 + W4) ≤ C * c`.
  (Analytischer Kern: 3D-Gleichheit $E_* = E_{\mathrm{cap}}$ sowie ein 3D-Erweiterungs-/Kappungslemma mit Kosten $O(c) = O(\inf e^{y})$, z. B. über radiale Umordnung / Pólya–Szegő.)
- Die **gleichmäßige obere Feldschranke** und **Straffheit** für subkritische Minimierungsfolgen zur Anwendung von `M1BoundedTightMin.bounded_tight_quartic_global_min`.
- **T09 (`FinitePlateauTarget`)** ist durch dieses Modul präziser reduziert, aber **noch nicht bewiesen**.
