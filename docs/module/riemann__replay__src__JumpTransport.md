# JumpTransport.lean

- Quelle: [eigen/riemann/replay/src/JumpTransport.lean](../../eigen/riemann/replay/src/JumpTransport.lean)
- Herkunft im Arbeitsbestand: `beweise/track_D_work/runs/C/JumpTransport.lean`; Zuordnung: RH: frischer Reproduktionssatz.
- SHA-256: `f2ebe23e907ca4cf5aae9fd50fef5d8c67f797b0e06e787e2d417796b66df999`; Arbeitsstand (mtime, UTC): `2026-11-25T17:19:19+00:00`.
- Git-Metadaten für die exakten Bytes: kein identischer Git-Blob mit Datierung in der geprüften Pfadhistorie belegt.
- Autoren und Lizenz: [Rollen und Grenzen](../../AUTHORS.md), [Lizenz nach Bereich](../LIZENZEN.md); keine Einzelurheberschaft aus Dateidatum abgeleitet.
- Importzeilen: `RHXiSeam`
- Namespace-Zeilen: `JumpTransfer`
- Kompilierungs- und Axiomstatus: [Replay](../REPRODUZIEREN.md); nur die exakte Quittung ist Evidenz.

## Fachliche Einordnung

Normiert die links und rechts erzeugten Daten in ein gemeinsames J, belegt Ganzheit und Reflexionsrelation. Für eine Nullstellenausschließung fehlt ein unabhängiger Schluss aus der erzeugenden Struktur.

## Einzelaussagen

### `J_eq` · theorem

[Original, Zeile 8](../../eigen/riemann/replay/src/JumpTransport.lean#L8). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem J_eq (s : ℂ) : J s = mellinExtension s
```

Im Beweisskript sichtbar: `rw` (schreibt mit angegebenen Gleichheiten um); `field_simp` (beseitigt Nenner unter den erforderlichen Nichtnullbedingungen); `ring` (normalisiert Polynomidentitäten).

### `J_entire` · theorem

[Original, Zeile 15](../../eigen/riemann/replay/src/JumpTransport.lean#L15). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem J_entire : Differentiable ℂ J
```

Im Beweisskript sichtbar: `simpa` (vereinfacht Ziel und Zeugen bzw. Annahmen vor dem Abgleich).

### `D_reflect` · theorem

[Original, Zeile 18](../../eigen/riemann/replay/src/JumpTransport.lean#L18). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem D_reflect (z : ℂ) : D (-z) = D z
```

Im Beweisskript sichtbar: `rw` (schreibt mit angegebenen Gleichheiten um); `ring` (normalisiert Polynomidentitäten).

### `from_one_side` · theorem

[Original, Zeile 24](../../eigen/riemann/replay/src/JumpTransport.lean#L24). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem from_one_side (h : ∀ z : ℂ, 0 < z.im → z.im < 1/2 → D z ≠ 0)
    {z : ℂ} (lo : -(1/2 : ℝ) < z.im) (hi : z.im < 1/2) (hz : D z = 0) : z.im = 0
```

Im Beweisskript sichtbar: `intro` (führt Voraussetzungen oder gebundene Variablen ein); `exact` (übergibt einen expliziten Beweisterm); `rw` (schreibt mit angegebenen Gleichheiten um); `linarith` (verknüpft lineare Gleichungen/Ungleichungen).

## Methodengrenze

Quelltextindex, kein Lean-Parser: Bindungen aus dem Modulkontext, Makros, generierte und mehrzeilig ungewöhnlich formatierte Deklarationen können vom Index abweichen. Die Originaldatei bleibt maßgeblich; die Taktikliste ist kein formaler Abhängigkeitsbeweis.
