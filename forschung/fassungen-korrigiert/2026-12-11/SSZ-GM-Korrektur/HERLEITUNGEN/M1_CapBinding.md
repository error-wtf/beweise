# M1_CapBinding — Strikte Bindung für das gedeckelte Funktional (T03/T05)

- **Lean-Datei:** [`../korrektur/M1CapBinding.lean`](../korrektur/M1CapBinding.lean)
- **Zugehörige Ziele:** T03 (`CappedGravityExistenceTarget`) und T05 (`CapCompactnessTarget`)
- **Prüfstand:** Exit 0 unter Lean 4 v4.35.0-rc4 mit `-DwarningAsError=true`, 0 `sorry`, 0 eigene `axiom`-Deklarationen. *(Noch nicht im älteren Voll-Replay vom 15.12.2026 in `forschung/module.json` registriert.)*

## Mathematischer Inhalt

Dieses Modul beweist die Nichtleerheit der gedeckelten Domäne sowie die strikte Bindung unterhalb der Schwellenenergie $mQ$ für alle positiven Ladungen $Q > 0$ und Deckel $\mathrm{cap} > 0$:

- `cap_nonempty`: `Nonempty (CapDomain p cap)`.
- `cap_strict_binding`: Es existiert ein Infimumszeuge $e$ für `capFunctional p cap Q` mit
  $$m^* e^{-\mathrm{cap}} Q \le e < m Q.$$

Die strikte Ungleichung $e < mQ$ entsteht durch Einschalten einer kleinen negativen Feldmulde im Inneren (bei gleichzeitiger Wahrung von $-\mathrm{cap} \le y \le 0$).
