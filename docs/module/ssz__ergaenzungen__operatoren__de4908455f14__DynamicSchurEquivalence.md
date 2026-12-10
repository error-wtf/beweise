# DynamicSchurEquivalence.lean

- Quelle: [eigen/ssz/ergaenzungen/operatoren/de4908455f14/DynamicSchurEquivalence.lean](../../eigen/ssz/ergaenzungen/operatoren/de4908455f14/DynamicSchurEquivalence.lean)
- Herkunft im Arbeitsbestand: `physics/mathverify-round3.9ts40r61/ssz-dynamic/DynamicSchurEquivalence.lean`; Zuordnung: SSZ-Ergänzung: operatoren.
- SHA-256: `de4908455f14261c0c07d9bf694216215377bbc71cce458d1eff56e2e5a00070`; Arbeitsstand (mtime, UTC): `2026-11-24T11:26:28.681225+00:00`.
- Git-Metadaten für die exakten Bytes: kein identischer Git-Blob mit Datierung in der geprüften Pfadhistorie belegt.
- Autoren und Lizenz: [Rollen und Grenzen](../../AUTHORS.md), [Lizenz nach Bereich](../LIZENZEN.md); keine Einzelurheberschaft aus Dateidatum abgeleitet.
- Importzeilen: `Mathlib`
- Namespace-Zeilen: `DynamicSchurEquivalence`

## Prüfstatus dieser Fassung

Die Zuordnung gilt für bytegleichen Quelltext im unten genannten Laufkontext, nicht automatisch für einen abweichenden Importgraphen.

| Lauf | Status | Geprüfte Quellstelle | Beleg |
|---|---|---|---|
| Strichter Replay 10.12. | `STRICT_FULL`; 20 Theorem-Einträge | [`DynamicSchurEquivalence`](../../eigen/ssz/ergaenzungen/operatoren/de4908455f14/DynamicSchurEquivalence.lean) | [Quittung](../../forschung/belege/quittung.json) · [Rohlog](../../forschung/belege/replay-20261210/logs/SSZ-Operatoren__DynamicSchurEquivalence.compile.log) · [Theorem-Typen](../../forschung/belege/replay-20261210/typen/SSZ-Operatoren__DynamicSchurEquivalence.json) |

## Fachliche Einordnung

Regulärer frequenzabhängiger Pivot erlaubt Schur-Reduktion und Rekonstruktion. Die singulären Gegenfälle zeigen, warum statisches Einsetzen oder ein singulärer Pivot nicht dieselbe Spektralaussage liefert.

## Einzelaussagen

### `matrix_pencil_schur` · theorem

[Original, Zeile 15](../../eigen/ssz/ergaenzungen/operatoren/de4908455f14/DynamicSchurEquivalence.lean#L15). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem matrix_pencil_schur (A : Matrix m m 𝕜) (B : Matrix m n 𝕜) (C : Matrix n m 𝕜)
    (D : Matrix n n 𝕜) (h : D.det ≠ 0) :
    (fromBlocks A B C D).det = D.det * (reduced A B C D).det
```

Im Beweisskript sichtbar: `simpa` (vereinfacht Ziel und Zeugen bzw. Annahmen vor dem Abgleich).

### `spectral_equivalence_at_regular_pivot` · theorem

[Original, Zeile 21](../../eigen/ssz/ergaenzungen/operatoren/de4908455f14/DynamicSchurEquivalence.lean#L21). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem spectral_equivalence_at_regular_pivot (A : Matrix m m 𝕜) (B : Matrix m n 𝕜)
    (C : Matrix n m 𝕜) (D : Matrix n n 𝕜) (h : D.det ≠ 0) :
    (fromBlocks A B C D).det = 0 ↔ (reduced A B C D).det = 0
```

Im Beweisskript sichtbar: `rw` (schreibt mit angegebenen Gleichheiten um); `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen).

### `reconstruct_iff` · theorem

[Original, Zeile 28](../../eigen/ssz/ergaenzungen/operatoren/de4908455f14/DynamicSchurEquivalence.lean#L28). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem reconstruct_iff (A : Matrix m m 𝕜) (B : Matrix m n 𝕜) (C : Matrix n m 𝕜)
    (D : Matrix n n 𝕜) (hD : D.det ≠ 0) (x : m → 𝕜) (y : n → 𝕜) :
    (A *ᵥ x + B *ᵥ y = 0 ∧ C *ᵥ x + D *ᵥ y = 0) ↔
    (reduced A B C D *ᵥ x = 0 ∧ y = -(D⁻¹ *ᵥ (C *ᵥ x)))
```

Im Beweisskript sichtbar: `constructor` (zerlegt das Ziel über seine Konstruktoren); `intro` (führt Voraussetzungen oder gebundene Variablen ein); `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen); `calc` (verkettet Gleichheiten oder Ungleichungen); `rw` (schreibt mit angegebenen Gleichheiten um); `simpa` (vereinfacht Ziel und Zeugen bzw. Annahmen vor dem Abgleich).

### `pencil_det` · theorem

[Original, Zeile 63](../../eigen/ssz/ergaenzungen/operatoren/de4908455f14/DynamicSchurEquivalence.lean#L63). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem pencil_det (t : ℝ) : (pencil t).det = (t-1)*(t-3)
```

Im Beweisskript sichtbar: `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen); `ring` (normalisiert Polynomidentitäten).

### `static_schur_not_spectral_equiv` · theorem

[Original, Zeile 67](../../eigen/ssz/ergaenzungen/operatoren/de4908455f14/DynamicSchurEquivalence.lean#L67). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem static_schur_not_spectral_equiv : separateRoot = 3/2 ∧ (pencil separateRoot).det ≠ 0
```

Im Beweisskript sichtbar: `norm_num` (wertet exakte Zahlenarithmetik und Vergleiche aus); `rw` (schreibt mit angegebenen Gleichheiten um).

### `scalar_rational_at_regular_pivot` · theorem

[Original, Zeile 73](../../eigen/ssz/ergaenzungen/operatoren/de4908455f14/DynamicSchurEquivalence.lean#L73). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem scalar_rational_at_regular_pivot (t : ℝ) (h : t ≠ 2) :
    scalarSchur (pencil t) = t - 2 - 1/(t-2) ∧
    (t-2)*scalarSchur (pencil t) = (pencil t).det
```

Im Beweisskript sichtbar: `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen); `rw` (schreibt mit angegebenen Gleichheiten um); `field_simp` (beseitigt Nenner unter den erforderlichen Nichtnullbedingungen); `ring` (normalisiert Polynomidentitäten).

### `singular_not_root` · theorem

[Original, Zeile 83](../../eigen/ssz/ergaenzungen/operatoren/de4908455f14/DynamicSchurEquivalence.lean#L83). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem singular_not_root : pivot 2 = 0 ∧ (pencil 2).det ≠ 0
```

Im Beweisskript sichtbar: `rw` (schreibt mit angegebenen Gleichheiten um); `norm_num` (wertet exakte Zahlenarithmetik und Vergleiche aus).

### `singular_hidden_mode` · theorem

[Original, Zeile 87](../../eigen/ssz/ergaenzungen/operatoren/de4908455f14/DynamicSchurEquivalence.lean#L87). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem singular_hidden_mode : (hiddenPencil 2).det = 0 ∧
    hiddenPencil 2 *ᵥ (![0,1] : Fin 2 → ℝ) = 0
```

Im Beweisskript sichtbar: `constructor` (zerlegt das Ziel über seine Konstruktoren); `norm_num` (wertet exakte Zahlenarithmetik und Vergleiche aus); `ext` (reduziert Gleichheit auf komponentenweise Gleichheit).

## Methodengrenze

Quelltextindex, kein Lean-Parser: Bindungen aus dem Modulkontext, Makros, generierte und mehrzeilig ungewöhnlich formatierte Deklarationen können vom Index abweichen. Die Originaldatei bleibt maßgeblich; die Taktikliste ist kein formaler Abhängigkeitsbeweis.
