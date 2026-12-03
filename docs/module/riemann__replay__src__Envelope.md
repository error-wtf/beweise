# Envelope.lean

- Quelle: [eigen/riemann/replay/src/Envelope.lean](../../eigen/riemann/replay/src/Envelope.lean)
- Herkunft im Arbeitsbestand: `beweise/Master-V1.L18crv8C/Envelope.lean`; Zuordnung: RH: frischer Reproduktionssatz.
- SHA-256: `5a3bf4d97196d94af98e6a16952edb5a3ba32a52837e04ee555ca6e547844248`; Arbeitsstand (mtime, UTC): `2026-11-25T16:07:38+00:00`.
- Git-Metadaten für die exakten Bytes: kein identischer Git-Blob mit Datierung in der geprüften Pfadhistorie belegt.
- Autoren und Lizenz: [Rollen und Grenzen](../../AUTHORS.md), [Lizenz nach Bereich](../LIZENZEN.md); keine Einzelurheberschaft aus Dateidatum abgeleitet.
- Importzeilen: `JumpTransport`
- Namespace-Zeilen: `JumpEnvelope`
- Kompilierungs- und Axiomstatus: [Replay](../REPRODUZIEREN.md); nur die exakte Quittung ist Evidenz.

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
