# M1_BoundedTightMin — Globaler Minimierer aus straffer `BoundedField d M`-Folge (T09)

- **Lean-Datei:** [`beweisversuche/T09_Vorarbeiten/M1BoundedTightMin.lean`](../../../../abdeckung/dossiers/beweisversuche/T09_Vorarbeiten/M1BoundedTightMin.lean)
- **Zugehöriges Ziel:** **T09** (`FinitePlateauTarget`, **OPEN / in Arbeit**)
- **Prüfstand:** Exit 0 unter Lean 4 v4.35.0-rc4 mit `-DwarningAsError=true`, 0 `sorry`, Axiome laut `#print axioms`: `[propext, Classical.choice, Quot.sound]`. *(Lokal geprüft; noch nicht in `forschung/module.json` / zentralem Nanoda-Replay registriert.)*

## Mathematischer Inhalt

Dieses Modul verknüpft fünf verifizierte Bausteine zum Satz `bounded_tight_quartic_global_min`:

1. `M1SchwacheKompaktheit.hilbert_tuple_bounded_seq_weak_subseq` (11-Komponenten-Tupel in $L^2(\mathbb{R}^3)$: `re.f`, `im.f`, `re.grad 0..2`, `im.grad 0..2`, `y.grad 0..2`),
2. `M1H1Compactness.h1_tight_weak_implies_strong_L2` (starke $L^2$-Konvergenz von `re.f` und `im.f`),
3. `M1CubicFieldCompactness.weakGradient_of_weak_L2_limit` (`WeakGradient`-Erhalt der Materie),
4. [`M1BoundedExtraction.exists_local_ae_subseq_of_Linf_bound`](M1_BoundedExtraction.md) (f.ü.-Konvergenz von `y_n`),
5. `M1BoundedMinimizer.bounded_quartic_global_min_of_limits` (Grenzzulässigkeit & `GlobalMinimum`).

**Ergebnis:** Jede straffe Minimierungsfolge in `QuarticDomain p` mit gleichmäßiger Feldschranke `BoundedField d M` und positiver Mindestmasse `m₀ > 0` besitzt einen globalen Minimierer von `quarticFunctional p Q`.

## Grenzen

Dieser Baustein löst T09 noch nicht: Die uniforme untere Feldschranke (`d > 0`), die Straffheit/Nichtverschwinden für subkritische Minimierungsfolgen sowie die uniforme Defizitschranke bleiben offen.
