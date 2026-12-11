# FourierLaguerreCutoff.lean

- Quelle: [eigen/riemann/replay/src/FourierLaguerreCutoff.lean](../../eigen/riemann/replay/src/FourierLaguerreCutoff.lean)
- Herkunft im Arbeitsbestand: `beweise/RH_RESEARCH/LEAN/FourierLaguerreCutoff.lean`; Zuordnung: RH: frischer Reproduktionssatz.
- SHA-256: `5fe516f8d3447fdbc4562bc5f7bba690d5d7ffe397c7c596494ce9c94fe9a641`; Arbeitsstand (mtime, UTC): `2026-12-02T11:33:23+00:00`.
- Git-Metadaten für die exakten Bytes: kein identischer Git-Blob mit Datierung in der geprüften Pfadhistorie belegt.
- Autoren und Lizenz: [Rollen und Grenzen](../../AUTHORS.md), [Lizenz nach Bereich](../LIZENZEN.md); keine Einzelurheberschaft aus Dateidatum abgeleitet.
- Importzeilen: `FourierLaguerreEnergy`
- Namespace-Zeilen: `RHResearch.FourierLaguerreEnergy`

## Prüfstatus dieser Fassung

Die Zuordnung gilt für bytegleichen Quelltext im unten genannten Laufkontext, nicht automatisch für einen abweichenden Importgraphen.

| Lauf | Status | Geprüfte Quellstelle | Beleg |
|---|---|---|---|
| Strichter Replay 10.12. | `STRICT_FULL`; 3 Theorem-Einträge | [`FourierLaguerreCutoff`](../../eigen/riemann/replay/src/FourierLaguerreCutoff.lean) | [Quittung](../../forschung/belege/quittung.json) · [Rohlog](../../forschung/belege/replay-20261211/logs/RH-Eigen__FourierLaguerreCutoff.compile.log) · [Theorem-Typen](../../forschung/belege/replay-20261211/typen/RH-Eigen__FourierLaguerreCutoff.json) |
| RH-Replay 03.12. | `RH_BUILD_WITH_QUERIES`; 2 Axiomabfragen | [`FourierLaguerreCutoff`](../../eigen/riemann/replay/src/FourierLaguerreCutoff.lean) | [Quittung](../../evidence/replay-rh/receipt.json) · [Rohlog](../../evidence/replay-rh/FourierLaguerreCutoff.log) |
| RH-Replay 02.12. | `RH_BUILD_WITH_QUERIES`; 2 Axiomabfragen | [`FourierLaguerreCutoff`](../../eigen/riemann/replay/src/FourierLaguerreCutoff.lean) | [Quittung](../../evidence/rh-20261202/receipt.json) · [Rohlog](../../evidence/rh-20261202/FourierLaguerreCutoff.log) |

Benannte transitive Axiome im vollständigen RH-Replay (kein Ersatz für die Signaturprüfung):

- `RHResearch.FourierLaguerreEnergy.coeffCutoff12`: `Classical.choice`, `Quot.sound`, `propext`.
- `RHResearch.FourierLaguerreEnergy.cutoffAtZero`: `Classical.choice`, `Quot.sound`, `propext`.

## Fachliche Einordnung

Der Sonderfall eines Cutoffs bei null wird separat in den Koeffizienten abgebildet. Der Nachweis vergleicht exakte Definitionen und ist keine approximative Fensterabschätzung.

## Einzelaussagen

### `cutoffAtZero` · theorem

[Original, Zeile 9](../../eigen/riemann/replay/src/FourierLaguerreCutoff.lean#L9). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem cutoffAtZero (f : ℝ → ℂ) (hf : Integrable f) (h2 : MemLp f 2)
    {T tail : ℝ} (hT : 0 ≤ T)
    (htail : (∫ t in (Icc 0 T)ᶜ, ‖f t‖) ≤ tail) :
    ‖radian f 0‖ ≤ Real.sqrt T *
      Real.sqrt ((∫ τ, ‖radian f τ‖ ^ 2) / (2 * Real.pi)) + tail
```

Im Beweisskript sichtbar: `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen); `simpa` (vereinfacht Ziel und Zeugen bzw. Annahmen vor dem Abgleich); `positivity` (bestimmt Positivität oder Nichtnegativität aus passenden Teilinformationen); `rw` (schreibt mit angegebenen Gleichheiten um); `calc` (verkettet Gleichheiten oder Ungleichungen); `apply` (reduziert das Ziel auf die Prämissen eines Beweisterms).

### `coeffCutoff12` · theorem

[Original, Zeile 41](../../eigen/riemann/replay/src/FourierLaguerreCutoff.lean#L41). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem coeffCutoff12 (k : ℕ) (h1 : Integrable (signal k)) (h2 : MemLp (signal k) 2)
    {tail : ℝ} (htail : (∫ t in (Icc 0 (12 * (k : ℝ)))ᶜ, ‖signal k t‖) ≤ tail) :
    ‖coeff k 0‖ ≤ Real.sqrt (12 * (k : ℝ)) *
      Real.sqrt ((∫ τ, ‖coeff k τ‖ ^ 2) / (2 * Real.pi)) + tail
```

Im Beweisskript sichtbar: `positivity` (bestimmt Positivität oder Nichtnegativität aus passenden Teilinformationen).

## Methodengrenze

Quelltextindex, kein Lean-Parser: Bindungen aus dem Modulkontext, Makros, generierte und mehrzeilig ungewöhnlich formatierte Deklarationen können vom Index abweichen. Die Originaldatei bleibt maßgeblich; die Taktikliste ist kein formaler Abhängigkeitsbeweis.
