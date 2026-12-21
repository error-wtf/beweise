# M1_CapNoSplit — Ausschluss der Dichotomie und Tightness (T03/T05)

- **Lean-Datei:** [`../korrektur/M1CapNoSplit.lean`](../korrektur/M1CapNoSplit.lean)
- **Zugehörige Ziele:** T03 (`CappedGravityExistenceTarget`) und T05 (`CapCompactnessTarget`)
- **Prüfstand:** Exit 0 unter Lean 4 v4.35.0-rc4 mit `-DwarningAsError=true`, 0 `sorry`, 0 eigene `axiom`-Deklarationen. *(Noch nicht im älteren Voll-Replay vom 15.12.2026 in `forschung/module.json` registriert.)*

## Mathematischer Inhalt

Unter Nutzung der strikten Subadditivität des gedeckelten Infimums schließt dieses Modul die Abspaltung einer positiven Ladungsmasse im Unendlichen aus:

- `cap_no_mask_split`: Schließt für eine Minimierungsfolge aus, dass sich eine nichttriviale Masse hinter einer Ringmaske mit verschwindenden Abschneidekosten abtrennt.
- `cap_minimizing_tight_bounds`: Liefert die vollständige Tightness der translatierten Minimierungsfolge (für Materie und Feld gemeinsam).
