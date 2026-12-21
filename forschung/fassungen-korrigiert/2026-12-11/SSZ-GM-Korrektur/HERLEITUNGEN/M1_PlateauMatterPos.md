# M1_PlateauMatterPos — Strikte Positivität des Materieenergie-Terms `T + V` (T09)

- **Lean-Datei:** [`beweisversuche/T09_Vorarbeiten/M1PlateauMatterPos.lean`](../../../../abdeckung/dossiers/beweisversuche/T09_Vorarbeiten/M1PlateauMatterPos.lean)
- **Zugehöriges Ziel:** **T09** (`FinitePlateauTarget`, **OPEN / in Arbeit**)
- **Prüfstand:** Exit 0 unter Lean 4 v4.35.0-rc4 mit `-DwarningAsError=true`, 0 `sorry`, Axiome laut `#print axioms`: `[propext, Classical.choice, Quot.sound]`. *(Lokal geprüft; noch nicht in `forschung/module.json` / zentralem Nanoda-Replay registriert.)*

## Mathematischer Inhalt

Dieses Modul schließt den in `beweise-neu-handover.md` benannten nächsten kleinen formalen Schritt für T09:

- `weightedV_pos`: Für jedes `u : QuarticDomain p` gilt `0 < weightedV p u.1.1 u.1.2`. Aus `weightedV = 0` folgt wegen `exp(-2y) > 0` und `potential p ρ ≥ mstar² * ρ` (`mstar² = m² - lam > 0`) fast überall `ρ = 0`, im Widerspruch zu `0 < normSq f`.
- `matter_term_pos`: Wegen `0 ≤ matterT u.1.1` folgt `0 < matterT u.1.1 + weightedV p u.1.1 u.1.2`.
- `deficit_of_matter_weighted_bound`: Wendet `M1PlateauDeficit.deficit_of_weighted_bound` direkt auf `T + V` und `J4 p u` an, ohne zusätzliche Positivitätshypothesen.

## Grenzen

Dieser Baustein löst T09 (`FinitePlateauTarget`) ausdrücklich **nicht**; die uniforme obere Defizitschranke über allen `QuarticDomain` und der globale Minimierer für jedes subkritische `Q` bleiben weiterhin **OPEN**.
