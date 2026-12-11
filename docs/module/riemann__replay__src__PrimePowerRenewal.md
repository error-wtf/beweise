# PrimePowerRenewal.lean

- Quelle: [eigen/riemann/replay/src/PrimePowerRenewal.lean](../../eigen/riemann/replay/src/PrimePowerRenewal.lean)
- Herkunft im Arbeitsbestand: `beweise/RH_RESEARCH/LEAN/PrimePowerRenewal.lean`; Zuordnung: RH: frischer Reproduktionssatz.
- SHA-256: `2dc103e86e1f00386010b9f11371dab30316dcac921217c3b19821c707bf03a2`; Arbeitsstand (mtime, UTC): `2026-12-02T17:04:03+00:00`.
- Git-Metadaten für die exakten Bytes: kein identischer Git-Blob mit Datierung in der geprüften Pfadhistorie belegt.
- Autoren und Lizenz: [Rollen und Grenzen](../../AUTHORS.md), [Lizenz nach Bereich](../LIZENZEN.md); keine Einzelurheberschaft aus Dateidatum abgeleitet.
- Importzeilen: `Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt`, `Mathlib.Tactic.Linarith`
- Namespace-Zeilen: `RHResearch.PrimePowerRenewal`

## Prüfstatus dieser Fassung

Die Zuordnung gilt für bytegleichen Quelltext im unten genannten Laufkontext, nicht automatisch für einen abweichenden Importgraphen.

| Lauf | Status | Geprüfte Quellstelle | Beleg |
|---|---|---|---|
| Strichter Replay 10.12. | `STRICT_FULL`; 4 Theorem-Einträge | [`PrimePowerRenewal`](../../eigen/riemann/replay/src/PrimePowerRenewal.lean) | [Quittung](../../forschung/belege/quittung.json) · [Rohlog](../../forschung/belege/replay-20261211/logs/RH-Eigen__PrimePowerRenewal.compile.log) · [Theorem-Typen](../../forschung/belege/replay-20261211/typen/RH-Eigen__PrimePowerRenewal.json) |
| RH-Replay 03.12. | `RH_BUILD_WITH_QUERIES`; 2 Axiomabfragen | [`PrimePowerRenewal`](../../eigen/riemann/replay/src/PrimePowerRenewal.lean) | [Quittung](../../evidence/replay-rh/receipt.json) · [Rohlog](../../evidence/replay-rh/PrimePowerRenewal.log) |
| RH-Replay 02.12. | `RH_BUILD_WITH_QUERIES`; 2 Axiomabfragen | [`PrimePowerRenewal`](../../eigen/riemann/replay/src/PrimePowerRenewal.lean) | [Quittung](../../evidence/rh-20261202/receipt.json) · [Rohlog](../../evidence/rh-20261202/PrimePowerRenewal.log) |

Benannte transitive Axiome im vollständigen RH-Replay (kein Ersatz für die Signaturprüfung):

- `RHResearch.PrimePowerRenewal.doubling_pole_distance`: `Classical.choice`, `Quot.sound`, `propext`.
- `RHResearch.PrimePowerRenewal.log_moebius_eq_neg_mangoldt_mul`: `Classical.choice`, `Quot.sound`, `propext`.

## Fachliche Einordnung

Die log-gewichtete Möbius-Rekursion wird über eine von-Mangoldt-Faltung ausgedrückt. Primzahlpotenzen und ihre verschobenen Modi sind von der echten signierten Primzahlhauptwirkung zu trennen.

## Einzelaussagen

### `log_moebius_eq_neg_mangoldt_mul` · theorem

[Original, Zeile 13](../../eigen/riemann/replay/src/PrimePowerRenewal.lean#L13). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem log_moebius_eq_neg_mangoldt_mul :
    logMoebius = -(ArithmeticFunction.vonMangoldt * (μ : ArithmeticFunction ℝ))
```

Im Beweisskript sichtbar: `ext` (reduziert Gleichheit auf komponentenweise Gleichheit); `rw` (schreibt mit angegebenen Gleichheiten um); `simpa` (vereinfacht Ziel und Zeugen bzw. Annahmen vor dem Abgleich); `calc` (verkettet Gleichheiten oder Ungleichungen); `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen).

### `doubling_pole_distance` · theorem

[Original, Zeile 28](../../eigen/riemann/replay/src/PrimePowerRenewal.lean#L28). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem doubling_pole_distance (a b : ℝ) (ha : a ≤ 1) :
    (-1 - a)^2 + b^2 ≤ (3 - a)^2 + b^2
```

Im Beweisskript sichtbar: `nlinarith` (verknüpft auch nichtlineare algebraische Fakten).

## Methodengrenze

Quelltextindex, kein Lean-Parser: Bindungen aus dem Modulkontext, Makros, generierte und mehrzeilig ungewöhnlich formatierte Deklarationen können vom Index abweichen. Die Originaldatei bleibt maßgeblich; die Taktikliste ist kein formaler Abhängigkeitsbeweis.
