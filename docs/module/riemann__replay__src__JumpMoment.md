# JumpMoment.lean

- Quelle: [eigen/riemann/replay/src/JumpMoment.lean](../../eigen/riemann/replay/src/JumpMoment.lean)
- Herkunft im Arbeitsbestand: `beweise/track_D_work/runs/C/JumpMoment.lean`; Zuordnung: RH: frischer Reproduktionssatz.
- SHA-256: `14f3bef30b5f96c306262e49e3e1bad3ca9c17cc82ba339dede7f58c34ba57a5`; Arbeitsstand (mtime, UTC): `2026-11-25T18:04:31+00:00`.
- Git-Metadaten für die exakten Bytes: kein identischer Git-Blob mit Datierung in der geprüften Pfadhistorie belegt.
- Autoren und Lizenz: [Rollen und Grenzen](../../AUTHORS.md), [Lizenz nach Bereich](../LIZENZEN.md); keine Einzelurheberschaft aus Dateidatum abgeleitet.
- Importzeilen: `JumpTransport`
- Namespace-Zeilen: `JumpMoment`

## Prüfstatus dieser Fassung

Die Zuordnung gilt für bytegleichen Quelltext im unten genannten Laufkontext, nicht automatisch für einen abweichenden Importgraphen.

| Lauf | Status | Geprüfte Quellstelle | Beleg |
|---|---|---|---|
| Strichter Replay 10.12. | `STRICT_FULL`; 1 Theorem-Einträge | [`JumpMoment`](../../eigen/riemann/replay/src/JumpMoment.lean) | [Quittung](../../forschung/belege/quittung.json) · [Rohlog](../../forschung/belege/replay-20261211/logs/RH-Eigen__JumpMoment.compile.log) · [Theorem-Typen](../../forschung/belege/replay-20261211/typen/RH-Eigen__JumpMoment.json) |
| RH-Replay 03.12. | `RH_BUILD_WITH_QUERIES`; 1 Axiomabfragen | [`JumpMoment`](../../eigen/riemann/replay/src/JumpMoment.lean) | [Quittung](../../evidence/replay-rh/receipt.json) · [Rohlog](../../evidence/replay-rh/JumpMoment.log) |
| RH-Replay 02.12. | `RH_BUILD_WITH_QUERIES`; 1 Axiomabfragen | [`JumpMoment`](../../eigen/riemann/replay/src/JumpMoment.lean) | [Quittung](../../evidence/rh-20261202/receipt.json) · [Rohlog](../../evidence/rh-20261202/JumpMoment.log) |

Benannte transitive Axiome im vollständigen RH-Replay (kein Ersatz für die Signaturprüfung):

- `JumpMoment.derivative`: `Classical.choice`, `Quot.sound`, `propext`.

## Fachliche Einordnung

Identifiziert die Ableitung des Jump mit einem geeignet gewichteten Moment. Aussagen über die Ableitung dürfen nicht ohne den Gewichtsfaktor auf den Jump-Wert selbst übertragen werden.

## Einzelaussagen

### `derivative` · theorem

[Original, Zeile 5](../../eigen/riemann/replay/src/JumpMoment.lean#L5). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem derivative (s : ℂ) : MellinConvergent (fun t : ℝ => Real.log t • thetaSeries t) s ∧
    HasDerivAt J (mellin (fun t : ℝ => Real.log t • thetaSeries t) s) s
```

Im Beweisskript sichtbar: `rw` (schreibt mit angegebenen Gleichheiten um); `exact` (übergibt einen expliziten Beweisterm).

## Methodengrenze

Quelltextindex, kein Lean-Parser: Bindungen aus dem Modulkontext, Makros, generierte und mehrzeilig ungewöhnlich formatierte Deklarationen können vom Index abweichen. Die Originaldatei bleibt maßgeblich; die Taktikliste ist kein formaler Abhängigkeitsbeweis.
