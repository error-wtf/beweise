# Envelope.lean

- Quelle: [eigen/riemann/replay/src/Envelope.lean](../../eigen/riemann/replay/src/Envelope.lean)
- Herkunft im Arbeitsbestand: `beweise/Master-V1.L18crv8C/Envelope.lean`; Zuordnung: RH: frischer Reproduktionssatz.
- SHA-256: `5a3bf4d97196d94af98e6a16952edb5a3ba32a52837e04ee555ca6e547844248`; Arbeitsstand (mtime, UTC): `2026-11-25T16:07:38+00:00`.
- Git-Metadaten für die exakten Bytes: kein identischer Git-Blob mit Datierung in der geprüften Pfadhistorie belegt.
- Autoren und Lizenz: [Rollen und Grenzen](../../AUTHORS.md), [Lizenz nach Bereich](../LIZENZEN.md); keine Einzelurheberschaft aus Dateidatum abgeleitet.
- Importzeilen: `JumpTransport`
- Namespace-Zeilen: `JumpEnvelope`

## Prüfstatus dieser Fassung

Die Zuordnung gilt für bytegleichen Quelltext im unten genannten Laufkontext, nicht automatisch für einen abweichenden Importgraphen.

| Lauf | Status | Geprüfte Quellstelle | Beleg |
|---|---|---|---|
| Strichter Replay 10.12. | `STRICT_FULL`; 7 Theorem-Einträge | [`Envelope`](../../eigen/riemann/replay/src/Envelope.lean) | [Quittung](../../forschung/belege/quittung.json) · [Rohlog](../../forschung/belege/replay-20261211/logs/RH-Eigen__Envelope.compile.log) · [Theorem-Typen](../../forschung/belege/replay-20261211/typen/RH-Eigen__Envelope.json) |
| RH-Replay 03.12. | `RH_BUILD_WITH_QUERIES`; 3 Axiomabfragen | [`Envelope`](../../eigen/riemann/replay/src/Envelope.lean) | [Quittung](../../evidence/replay-rh/receipt.json) · [Rohlog](../../evidence/replay-rh/Envelope.log) |
| RH-Replay 02.12. | `RH_BUILD_WITH_QUERIES`; 3 Axiomabfragen | [`Envelope`](../../eigen/riemann/replay/src/Envelope.lean) | [Quittung](../../evidence/rh-20261202/receipt.json) · [Rohlog](../../evidence/rh-20261202/Envelope.log) |

Benannte transitive Axiome im vollständigen RH-Replay (kein Ersatz für die Signaturprüfung):

- `JumpEnvelope.bound`: `Classical.choice`, `Quot.sound`, `propext`.
- `JumpEnvelope.modeReal`: `Classical.choice`, `Quot.sound`, `propext`.
- `JumpEnvelope.thetaReal`: `Classical.choice`, `Quot.sound`, `propext`.

## Fachliche Einordnung

Aus dem reellen Theta-Ausdruck wird der Fourier-Phasenanteil isoliert; dessen Betrag liefert eine Hülle. Positivität oder eine obere Hülle des Kerns ist keine untere Schranke des komplexen Transforms.

## Einzelaussagen

### `modeReal` · theorem

[Original, Zeile 6](../../eigen/riemann/replay/src/Envelope.lean#L6). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem modeReal (c t : ℝ) : thetaMode c t = (mode c t : ℂ)
```

Im Beweisskript sichtbar: `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen); `ring` (normalisiert Polynomidentitäten).

### `thetaReal` · theorem

[Original, Zeile 11](../../eigen/riemann/replay/src/Envelope.lean#L11). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem thetaReal (t : ℝ) : thetaSeries t = ((thetaSeries t).re : ℂ)
```

Im Beweisskript sichtbar: `exact` (übergibt einen expliziten Beweisterm); `rw` (schreibt mit angegebenen Gleichheiten um).

### `bound` · theorem

[Original, Zeile 18](../../eigen/riemann/replay/src/Envelope.lean#L18). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem bound (s : ℂ) : ‖J s‖ ≤ (J (s.re : ℂ)).re
```

Im Beweisskript sichtbar: `calc` (verkettet Gleichheiten oder Ungleichungen); `apply` (reduziert das Ziel auf die Prämissen eines Beweisterms); `intro` (führt Voraussetzungen oder gebundene Variablen ein); `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen); `rw` (schreibt mit angegebenen Gleichheiten um); `simpa` (vereinfacht Ziel und Zeugen bzw. Annahmen vor dem Abgleich).

## Methodengrenze

Quelltextindex, kein Lean-Parser: Bindungen aus dem Modulkontext, Makros, generierte und mehrzeilig ungewöhnlich formatierte Deklarationen können vom Index abweichen. Die Originaldatei bleibt maßgeblich; die Taktikliste ist kein formaler Abhängigkeitsbeweis.
