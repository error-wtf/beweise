# RHXiSeam.lean

- Quelle: [eigen/riemann/replay/src/RHXiSeam.lean](../../eigen/riemann/replay/src/RHXiSeam.lean)
- Herkunft im Arbeitsbestand: `beweise/track_D_work/runs/C/RHXiSeam.lean`; Zuordnung: RH: frischer Reproduktionssatz.
- SHA-256: `db2f43b616a0171ad7507bb2f41eb1d0fec34cb1839ff712d70b43174c948863`; Arbeitsstand (mtime, UTC): `2026-11-25T17:19:19+00:00`.
- Git-Metadaten für die exakten Bytes: kein identischer Git-Blob mit Datierung in der geprüften Pfadhistorie belegt.
- Autoren und Lizenz: [Rollen und Grenzen](../../AUTHORS.md), [Lizenz nach Bereich](../LIZENZEN.md); keine Einzelurheberschaft aus Dateidatum abgeleitet.
- Importzeilen: `RiemannXiKernel`, `RHHalfLineGluing`, `RHContradictionCore`
- Namespace-Zeilen: `RHXiSeam`

## Prüfstatus dieser Fassung

Die Zuordnung gilt für bytegleichen Quelltext im unten genannten Laufkontext, nicht automatisch für einen abweichenden Importgraphen.

| Lauf | Status | Geprüfte Quellstelle | Beleg |
|---|---|---|---|
| Strichter Replay 10.12. | `STRICT_FULL`; 3 Theorem-Einträge | [`RHXiSeam`](../../eigen/riemann/replay/src/RHXiSeam.lean) | [Quittung](../../forschung/belege/quittung.json) · [Rohlog](../../forschung/belege/replay-20261210/logs/RH-Eigen__RHXiSeam.compile.log) · [Theorem-Typen](../../forschung/belege/replay-20261210/typen/RH-Eigen__RHXiSeam.json) |
| RH-Replay 03.12. | `RH_BUILD_WITH_QUERIES`; 2 Axiomabfragen | [`RHXiSeam`](../../eigen/riemann/replay/src/RHXiSeam.lean) | [Quittung](../../evidence/replay-rh/receipt.json) · [Rohlog](../../evidence/replay-rh/RHXiSeam.log) |
| RH-Replay 02.12. | `RH_BUILD_WITH_QUERIES`; 2 Axiomabfragen | [`RHXiSeam`](../../eigen/riemann/replay/src/RHXiSeam.lean) | [Quittung](../../evidence/rh-20261202/receipt.json) · [Rohlog](../../evidence/rh-20261202/RHXiSeam.log) |

Benannte transitive Axiome im vollständigen RH-Replay (kein Ersatz für die Signaturprüfung):

- `RHXiSeam.origin_jump`: `Classical.choice`, `Quot.sound`, `propext`.
- `RHXiSeam.xi_matching_implies_production_equality`: `Classical.choice`, `Quot.sound`, `propext`.

## Fachliche Einordnung

Verbindet den Ursprungssprung der Volterra-Zustände mit der vorgegebenen Xi-Normalisierung. Die Voraussetzungen zur Übereinstimmung der Produzenten stehen in den Signaturen; sie sind nicht durch die Namenswahl erzwungen.

## Einzelaussagen

### `origin_jump` · theorem

[Original, Zeile 12](../../eigen/riemann/replay/src/RHXiSeam.lean#L12). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem origin_jump (α : ℂ) :
    volterraUminus kernel α 0 - volterraUplus kernel α 0 = xiFourier α
```

Im Beweisskript sichtbar: `simpa` (vereinfacht Ziel und Zeugen bzw. Annahmen vor dem Abgleich).

### `xi_matching_implies_production_equality` · theorem

[Original, Zeile 19](../../eigen/riemann/replay/src/RHXiSeam.lean#L19). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem xi_matching_implies_production_equality {α : ℂ} (hz : xiFourier α = 0)
    (p : ℝ → ℝ) (q P : ℝ) {L R EL ER : ℝ → ℝ} {l r : ℝ}
    (hL0 : L 0 = trace q P 0 (volterraUminus kernel α 0) (-momentum p (volterraUminus kernel α) 0))
    (hR0 : R 0 = trace q P 0 (volterraUplus kernel α 0) (momentum p (volterraUplus kernel α) 0))
    (hl : ∀ t ≥ 0, EL t = L t - L 0) (hr : ∀ t ≥ 0, ER t = R t - R 0)
    (hL : Tendsto L atTop (𝓝 0)) (hR : Tendsto R atTop (𝓝 0))
    (hEl : Tendsto EL atTop (𝓝 l)) (hEr : Tendsto ER atTop (𝓝 r))
    (hpos : 0 < r) : l = r ∧ 0 < l+r
```

Im Beweisskript sichtbar: `exact` (übergibt einen expliziten Beweisterm).

## Methodengrenze

Quelltextindex, kein Lean-Parser: Bindungen aus dem Modulkontext, Makros, generierte und mehrzeilig ungewöhnlich formatierte Deklarationen können vom Index abweichen. Die Originaldatei bleibt maßgeblich; die Taktikliste ist kein formaler Abhängigkeitsbeweis.
