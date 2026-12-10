# MellinFull.lean

- Quelle: [eigen/riemann/replay/src/MellinFull.lean](../../eigen/riemann/replay/src/MellinFull.lean)
- Herkunft im Arbeitsbestand: `beweise/RH_RESEARCH/LEAN/MellinFull.lean`; Zuordnung: RH: frischer Reproduktionssatz.
- SHA-256: `b0eecdc3b8ae56657c28f7505d8aa991109427c22680ef6c6b560be2f00decb1`; Arbeitsstand (mtime, UTC): `2026-12-02T11:03:05+00:00`.
- Git-Metadaten für die exakten Bytes: kein identischer Git-Blob mit Datierung in der geprüften Pfadhistorie belegt.
- Autoren und Lizenz: [Rollen und Grenzen](../../AUTHORS.md), [Lizenz nach Bereich](../LIZENZEN.md); keine Einzelurheberschaft aus Dateidatum abgeleitet.
- Importzeilen: `MellinPrime`, `Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral`
- Namespace-Zeilen: `RHResearch`

## Prüfstatus dieser Fassung

Die Zuordnung gilt für bytegleichen Quelltext im unten genannten Laufkontext, nicht automatisch für einen abweichenden Importgraphen.

| Lauf | Status | Geprüfte Quellstelle | Beleg |
|---|---|---|---|
| Strichter Replay 10.12. | `STRICT_FULL`; 13 Theorem-Einträge | [`MellinFull`](../../eigen/riemann/replay/src/MellinFull.lean) | [Quittung](../../forschung/belege/quittung.json) · [Rohlog](../../forschung/belege/replay-20261210/logs/RH-Eigen__MellinFull.compile.log) · [Theorem-Typen](../../forschung/belege/replay-20261210/typen/RH-Eigen__MellinFull.json) |
| RH-Replay 03.12. | `RH_BUILD_WITH_QUERIES`; 3 Axiomabfragen | [`MellinFull`](../../eigen/riemann/replay/src/MellinFull.lean) | [Quittung](../../evidence/replay-rh/receipt.json) · [Rohlog](../../evidence/replay-rh/MellinFull.log) |
| RH-Replay 02.12. | `RH_BUILD_WITH_QUERIES`; 3 Axiomabfragen | [`MellinFull`](../../eigen/riemann/replay/src/MellinFull.lean) | [Quittung](../../evidence/rh-20261202/receipt.json) · [Rohlog](../../evidence/rh-20261202/MellinFull.log) |

Benannte transitive Axiome im vollständigen RH-Replay (kein Ersatz für die Signaturprüfung):

- `RHResearch.correctedMellin`: `Classical.choice`, `Quot.sound`, `propext`.
- `RHResearch.mellinLinear`: `Classical.choice`, `Quot.sound`, `propext`.
- `RHResearch.mellinLogLinear`: `Classical.choice`, `Quot.sound`, `propext`.

## Fachliche Einordnung

Fügt die lineare und logarithmisch-lineare Korrektur zur Rampenidentität zusammen. Das uneingeschränkte Übertragen des Resultats über die Euler-Domäne und der Residuen-/Poltransfer sind nicht Inhalt dieser Integralsätze.

## Einzelaussagen

### `laplaceLinear` · theorem

[Original, Zeile 9](../../eigen/riemann/replay/src/MellinFull.lean#L9). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
private theorem laplaceLinear {a : ℂ} (ha : a.re < 0) :
    IntegrableOn (fun t : ℝ => (t : ℂ) * Complex.exp (a * t)) (Ioi 0) ∧
      (∫ t : ℝ in Ioi 0, (t : ℂ) * Complex.exp (a * t)) = 1 / a^2
```

Im Beweisskript sichtbar: `intro` (führt Voraussetzungen oder gebundene Variablen ein); `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen); `simpa` (vereinfacht Ziel und Zeugen bzw. Annahmen vor dem Abgleich); `norm_num` (wertet exakte Zahlenarithmetik und Vergleiche aus); `apply` (reduziert das Ziel auf die Prämissen eines Beweisterms); `fun_prop` (beweist Eigenschaften zusammengesetzter Funktionen mittels registrierter Regeln); `filter_upwards` (kombiniert eventuale Aussagen im selben Filter); `rw` (schreibt mit angegebenen Gleichheiten um); `exact` (übergibt einen expliziten Beweisterm); `convert` (stellt Beweisterm und Ziel gegenüber und erzeugt verbleibende Gleichheitsziele); `field_simp` (beseitigt Nenner unter den erforderlichen Nichtnullbedingungen); `ring` (normalisiert Polynomidentitäten).

### `expWeight` · theorem

[Original, Zeile 45](../../eigen/riemann/replay/src/MellinFull.lean#L45). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
private theorem expWeight (s : ℂ) (t : ℝ) :
    (Real.exp t : ℂ) * (Real.exp t : ℂ)^(-s) = Complex.exp ((1 - s) * t)
```

Im Beweisskript sichtbar: `rw` (schreibt mit angegebenen Gleichheiten um); `ring` (normalisiert Polynomidentitäten).

### `mellinLinear` · theorem

[Original, Zeile 52](../../eigen/riemann/replay/src/MellinFull.lean#L52). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem mellinLinear {s : ℂ} (hs : 1 < s.re) :
    IntegrableOn (fun x : ℝ => (x : ℂ)^(-s)) (Ioi 1) ∧
      (∫ x : ℝ in Ioi 1, (x : ℂ)^(-s)) = 1 / (s - 1)
```

Im Beweisskript sichtbar: `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen); `linarith` (verknüpft lineare Gleichungen/Ungleichungen); `norm_num` (wertet exakte Zahlenarithmetik und Vergleiche aus); `rw` (schreibt mit angegebenen Gleichheiten um); `ring` (normalisiert Polynomidentitäten).

### `mellinLogLinear` · theorem

[Original, Zeile 63](../../eigen/riemann/replay/src/MellinFull.lean#L63). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem mellinLogLinear {s : ℂ} (hs : 1 < s.re) :
    IntegrableOn (fun x : ℝ => (Real.log x : ℂ) * (x : ℂ)^(-s)) (Ioi 1) ∧
      (∫ x : ℝ in Ioi 1, (Real.log x : ℂ) * (x : ℂ)^(-s)) = 1 / (s - 1)^2
```

Im Beweisskript sichtbar: `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen); `linarith` (verknüpft lineare Gleichungen/Ungleichungen); `rw` (schreibt mit angegebenen Gleichheiten um); `simpa` (vereinfacht Ziel und Zeugen bzw. Annahmen vor dem Abgleich); `ring` (normalisiert Polynomidentitäten).

### `correctedMellin` · theorem

[Original, Zeile 84](../../eigen/riemann/replay/src/MellinFull.lean#L84). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem correctedMellin {s : ℂ} (hs : 1 < s.re) :
    let f
```

Im Beweisskript sichtbar: `rw` (schreibt mit angegebenen Gleichheiten um); `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen); `exact` (übergibt einen expliziten Beweisterm); `fun_prop` (beweist Eigenschaften zusammengesetzter Funktionen mittels registrierter Regeln); `norm_num` (wertet exakte Zahlenarithmetik und Vergleiche aus); `calc` (verkettet Gleichheiten oder Ungleichungen); `ring` (normalisiert Polynomidentitäten).

## Methodengrenze

Quelltextindex, kein Lean-Parser: Bindungen aus dem Modulkontext, Makros, generierte und mehrzeilig ungewöhnlich formatierte Deklarationen können vom Index abweichen. Die Originaldatei bleibt maßgeblich; die Taktikliste ist kein formaler Abhängigkeitsbeweis.
