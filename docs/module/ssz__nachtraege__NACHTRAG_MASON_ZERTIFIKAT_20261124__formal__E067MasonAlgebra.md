# E067MasonAlgebra.lean

- Quelle: [eigen/ssz/nachtraege/NACHTRAG_MASON_ZERTIFIKAT_20261124/formal/E067MasonAlgebra.lean](../../eigen/ssz/nachtraege/NACHTRAG_MASON_ZERTIFIKAT_20261124/formal/E067MasonAlgebra.lean)
- Herkunft im Arbeitsbestand: `physics/SSZ_THEORIEENTWICKLUNG_20261115/NACHTRAG_MASON_ZERTIFIKAT_20261124/formal/E067MasonAlgebra.lean`; Zuordnung: SSZ-Theorieentwicklung: datierter Nachtrag.
- SHA-256: `96fe7a29b3b049d941c88cc2a042ef743253a10111ec6e04c398152e820eb3d2`; Arbeitsstand (mtime, UTC): `2026-11-24T09:46:27+00:00`.
- Git-Metadaten für die exakten Bytes: kein identischer Git-Blob mit Datierung in der geprüften Pfadhistorie belegt.
- Autoren und Lizenz: [Rollen und Grenzen](../../AUTHORS.md), [Lizenz nach Bereich](../LIZENZEN.md); keine Einzelurheberschaft aus Dateidatum abgeleitet.
- Importzeilen: `Mathlib.Basic.Real.Basic`, `Mathlib.LinearAlgebra.Matrix.SchurComplement`, `Mathlib.Tactic`
- Namespace-Zeilen: `E067MasonAlgebra`

## Prüfstatus dieser Fassung

Die Zuordnung gilt für bytegleichen Quelltext im unten genannten Laufkontext, nicht automatisch für einen abweichenden Importgraphen.

| Lauf | Status | Geprüfte Quellstelle | Beleg |
|---|---|---|---|
| Strichter Replay 10.12. | `STRICT_FULL`; 14 Theorem-Einträge | [`E067MasonAlgebra`](../../eigen/ssz/nachtraege/NACHTRAG_MASON_ZERTIFIKAT_20261124/formal/E067MasonAlgebra.lean) | [Quittung](../../forschung/belege/quittung.json) · [Rohlog](../../forschung/belege/replay-20261211/logs/SSZ-NachtragMason__E067MasonAlgebra.compile.log) · [Theorem-Typen](../../forschung/belege/replay-20261211/typen/SSZ-NachtragMason__E067MasonAlgebra.json) |
| Strichter Replay 10.12. | `IDENTISCH_STRENG` | [`formal.E067MasonAlgebra`](../../eigen/ssz/nachtraege/NACHTRAG_MASON_E067_20261124/formal/E067MasonAlgebra.lean) | [Quittung](../../forschung/belege/quittung.json) |

## Fachliche Einordnung

Für einen Zweierblock ist der Nenner Δ = 4bw − v². Unter den notwendigen Nichtnullannahmen stimmen direkte stationäre Gleichungen und Rückkopplungslösung überein; Δ = 0 muss ohne naive Division behandelt werden.

## Einzelaussagen

### `direct_solve_iff` · theorem

[Original, Zeile 28](../../eigen/ssz/nachtraege/NACHTRAG_MASON_ZERTIFIKAT_20261124/formal/E067MasonAlgebra.lean#L28). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem direct_solve_iff (b v w r₁ r₂ x₁ x₂ : ℝ) (hΔ : delta b v w ≠ 0) :
    equations b v w r₁ r₂ x₁ x₂ ↔
    x₁ = (2 * w * r₁ - v * r₂) / delta b v w ∧
    x₂ = (2 * b * r₂ - v * r₁) / delta b v w
```

Im Beweisskript sichtbar: `constructor` (zerlegt das Ziel über seine Konstruktoren); `rfl` (nutzt definitorische Gleichheit); `field_simp` (beseitigt Nenner unter den erforderlichen Nichtnullbedingungen); `ring` (normalisiert Polynomidentitäten).

### `feedback_solve_iff` · theorem

[Original, Zeile 47](../../eigen/ssz/nachtraege/NACHTRAG_MASON_ZERTIFIKAT_20261124/formal/E067MasonAlgebra.lean#L47). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem feedback_solve_iff (b v w r₁ r₂ x₁ x₂ : ℝ)
    (hb : b ≠ 0) (hw : w ≠ 0) (hΔ : delta b v w ≠ 0) :
    equations b v w r₁ r₂ x₁ x₂ ↔ x₁ = mason₁ b v w r₁ r₂ ∧ x₂ = mason₂ b v w r₁ r₂
```

Im Beweisskript sichtbar: `field_simp` (beseitigt Nenner unter den erforderlichen Nichtnullbedingungen); `rw` (schreibt mit angegebenen Gleichheiten um); `ring` (normalisiert Polynomidentitäten).

### `action_stationarity_iff` · theorem

[Original, Zeile 71](../../eigen/ssz/nachtraege/NACHTRAG_MASON_ZERTIFIKAT_20261124/formal/E067MasonAlgebra.lean#L71). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem action_stationarity_iff (b v w r₁ r₂ x₁ x₂ : ℝ) :
    ((∀ t, quadratic b v w r₁ r₂ (x₁ + t) x₂ - quadratic b v w r₁ r₂ x₁ x₂ = b * t ^ 2) ∧
     (∀ t, quadratic b v w r₁ r₂ x₁ (x₂ + t) - quadratic b v w r₁ r₂ x₁ x₂ = w * t ^ 2)) ↔
    equations b v w r₁ r₂ x₁ x₂
```

Im Beweisskript sichtbar: `constructor` (zerlegt das Ziel über seine Konstruktoren); `exact` (übergibt einen expliziten Beweisterm); `intro` (führt Voraussetzungen oder gebundene Variablen ein).

### `characteristic_transfer` · theorem

[Original, Zeile 86](../../eigen/ssz/nachtraege/NACHTRAG_MASON_ZERTIFIKAT_20261124/formal/E067MasonAlgebra.lean#L86). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem characteristic_transfer
    (D : Matrix (Fin 2) (Fin 2) ℝ) [Invertible D]
    (B : Matrix (Fin 2) (Fin 3) ℝ) (C : Matrix (Fin 3) (Fin 2) ℝ)
    (A K : Matrix (Fin 3) (Fin 3) ℝ) (ν fh : ℝ)
    (hD : D.det ≠ 0) (hK : K.det ≠ 0)
    (hs : A - C * ⅟D * B = ν ^ 2 • K - fh • K) :
    (Matrix.fromBlocks D B C A).det = 0 ↔ ν ^ 2 = fh
```

Im Beweisskript sichtbar: `rw` (schreibt mit angegebenen Gleichheiten um); `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen).

## Methodengrenze

Quelltextindex, kein Lean-Parser: Bindungen aus dem Modulkontext, Makros, generierte und mehrzeilig ungewöhnlich formatierte Deklarationen können vom Index abweichen. Die Originaldatei bleibt maßgeblich; die Taktikliste ist kein formaler Abhängigkeitsbeweis.
