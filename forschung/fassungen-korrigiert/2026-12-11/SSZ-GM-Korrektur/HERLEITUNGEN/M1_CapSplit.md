# M1_CapSplit — Maskierung, Abschneidekosten und Translationsinvarianz (T03/T05)

- **Lean-Datei:** [`../korrektur/M1CapSplit.lean`](../korrektur/M1CapSplit.lean)
- **Zugehörige Ziele:** T03 (`CappedGravityExistenceTarget`) und T05 (`CapCompactnessTarget`)
- **Prüfstand:** Exit 0 unter Lean 4 v4.35.0-rc4 mit `-DwarningAsError=true`, 0 `sorry`, 0 eigene `axiom`-Deklarationen. *(Noch nicht im älteren Voll-Replay vom 15.12.2026 in `forschung/module.json` registriert.)*

## Mathematischer Inhalt

Dieses Modul definiert die geometrischen Schnitt- und Translationsoperationen auf `CapDomain p cap`:

- `young_one_two`: Elementare Young-Ungleichung.
- `volume_euBall_le`, `volume_annulus_le_real`: Explizite Volumenschranken für 3D-Kugeln und Kreisringe.
- `field_cutoff_cost_le`: Abschätzung der Gradienten-Abschneidekosten eines $L^6$-Feldes auf einem Ring der Breite $R$ über Hölder/Young.
- `maskedCap`: Multipliziert Materie und Feld eines `CapDomain`-Elements mit einer glatten Maske `m : Mask` (erhält $-\mathrm{cap} \le y \le 0$).
- `shiftRealCap`, `shiftMatterCap`, `shiftSegCap`, `shiftCap`: Translation im $\mathbb{R}^3$.
- `capFunctional_shift`: Exakte Translationsinvarianz des gedeckelten Funktionals.
