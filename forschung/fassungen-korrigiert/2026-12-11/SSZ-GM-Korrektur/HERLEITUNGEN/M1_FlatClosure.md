# M1_FlatClosure — Abschluss von T04 (`FlatCompactnessTarget`)

- **Lean-Datei:** [`../korrektur/M1FlatClosure.lean`](../korrektur/M1FlatClosure.lean)
- **Bewiesenes Hauptziel:** **T04** — `SSZ.M1.flat_compactness_target (p : Parameters) : FlatCompactnessTarget p` (Zieltyp wortgleich unverändert)
- **Prüfstand:** Exit 0 unter Lean 4 v4.35.0-rc4 mit `-DwarningAsError=true`, 0 `sorry`, 0 eigene `axiom`-Deklarationen. *(Noch nicht im älteren Voll-Replay vom 15.12.2026 in `forschung/module.json` registriert.)*

## Mathematischer Inhalt

Aus den a-priori-Schranken und der Konzentrations-/Tightness-Analyse ([`M1FlatTightness.lean`](M1_FlatTightness.md)) schließt dieses Modul den direkten Beweis der Kompaktheit modulo Translationen für das flache Funktional bei Energien $e < mQ$:

1. **Stetigkeit / Lipschitz-Kontrolle des Potentials:**
   - `flat_potential_lipschitz`: Gleichmäßige Lipschitz-Schranke für `potential p` auf $[0, \infty)$.
   - `flat_density_L1_tendsto_of_L2`: Aus starker $L^2$-Konvergenz von `re.f` und `im.f` folgt $L^1$-Konvergenz der Dichte $\rho_n \to \rho$.

2. **Unterhalbstetigkeit und starke Konvergenz aus Normkonvergenz:**
   - `flat_l2_norm_sq_lsc`: Schwache Unterhalbstetigkeit der quadrierten Hilbertraumnorm.
   - `flat_tendsto_of_sum_and_lsc`: Aus Konvergenz einer endlichen Summe nichtnegativer Terme und gliedweiser Unterhalbstetigkeit folgt gliedweise Konvergenz.
   - `flat_l2_sq_tendsto_of_weak_and_norm`: Schwache Konvergenz + Normkonvergenz $\implies$ starke $L^2$-Konvergenz.
   - `extract_weak_L2_fin3`: Extraktion einer gemeinsam schwach konvergenten Teilfolge für alle drei Gradientenkomponenten.

3. **Haupttheorem:**
   - `flat_compactness_target`: Für jede Ladung $Q > 0$, jedes $e < mQ$ und jede Minimierungsfolge `seq` existieren ein globaler Minimierer `f : FlatDomain p`, eine streng monotone Teilfolge `index` und Translationen `shift`, sodass `matterDistanceSq (seq (index n)).1 f.1 (shift n) → 0`.

## Rolle in der Beweiskette

T04 (`flat_compactness_target`) wird direkt in [`M1FlatThreshold.lean`](M1_FlatThreshold.md) verwendet, um die Existenz globaler Minimierer für $Q \ge Q_c$ (T01) zu beweisen.
