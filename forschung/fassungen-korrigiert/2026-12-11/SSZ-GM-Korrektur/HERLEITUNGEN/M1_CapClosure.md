# M1_CapClosure — Abschluss von T05 (`CapCompactnessTarget`) und T03 (`CappedGravityExistenceTarget`)

- **Lean-Datei:** [`../korrektur/M1CapClosure.lean`](../korrektur/M1CapClosure.lean)
- **Bewiesene Hauptziele:**
  - **T05:** `SSZ.M1.cap_compactness_target (p : Parameters) : CapCompactnessTarget p`
  - **T03:** `SSZ.M1.capped_gravity_existence_target (p : Parameters) : CappedGravityExistenceTarget p`
  - Beide Zieltypen wortgleich unverändert; Axiome laut `#print axioms`: `[propext, Classical.choice, Quot.sound]`.
- **Prüfstand:** Exit 0 unter Lean 4 v4.35.0-rc4 mit `-DwarningAsError=true`, 0 `sorry`, 0 eigene `axiom`-Deklarationen. *(Noch nicht im älteren Voll-Replay vom 15.12.2026 in `forschung/module.json` registriert.)*

## Mathematischer Inhalt und Schlüsselvereinfachung

Statt einer kubischen Kettenregel auf $y_n^3$ nutzt `M1CapClosure.lean` einen direkten, saubereren Schluss:

1. **Lokale f.ü.-Konvergenz durch Cantor-Diagonalisierung:**
   - Auf kompakten radialen Abschneidefunktionen $\chi_R \cdot y_n$ wird `M1H1Compactness.h1_tight_weak_implies_strong_L2` angewendet.
   - Diagonalisierung über $R \in \mathbb{N}$ liefert eine Teilfolge mit $y_n \to y$ f.ü. auf $\mathbb{R}^3$.
   - Fatou auf `ENNReal.ofReal (y ^ 6)` liefert $y \in L^6(\mathbb{R}^3)$; dominierte Konvergenz überträgt den schwachen Gradienten sowie die gewichteten Integrale $J$ und $V$ (unter der gleichmäßigen Deckelschranke $-\mathrm{cap} \le y_n \le 0$).

2. **Haupttheoreme:**
   - `cap_compactness_target` (**T05**): Jede Minimierungsfolge besitzt nach Translation eine Teilfolge, die in `matterDistanceSq + fieldDistanceSq` gegen einen globalen Minimierer konvergiert.
   - `capped_gravity_existence_target` (**T03**): Für alle $\mathrm{cap} > 0$, $Q > 0$ existiert ein Infimumszeuge $e \in [m^* e^{-\mathrm{cap}} Q, m Q)$ und ein globaler Minimierer.
