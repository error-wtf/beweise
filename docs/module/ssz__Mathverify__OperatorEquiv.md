# OperatorEquiv.lean

- Quelle: [eigen/ssz/Mathverify/OperatorEquiv.lean](../../eigen/ssz/Mathverify/OperatorEquiv.lean)
- Herkunft im Arbeitsbestand: `math-verify/Mathverify/OperatorEquiv.lean`; Zuordnung: math-verify: Arbeitsbestand.
- SHA-256: `5b2a57184cb3c7c0783725dd59236fc2f2650b2ece1fca4f56ab97034da2d2ba`; Arbeitsstand (mtime, UTC): `2026-10-11T11:15:41+00:00`.
- Git-Metadaten für die exakten Bytes: `262f80c86533cac23c57bf61c1d22f0078edc76d`; `error-wtf` am `2026-10-11T13:16:15+02:00`.
- Autoren und Lizenz: [Rollen und Grenzen](../../AUTHORS.md), [Lizenz nach Bereich](../LIZENZEN.md); keine Einzelurheberschaft aus Dateidatum abgeleitet.
- Importzeilen: `Mathverify.Sylvester3x3`, `Mathverify.ConstraintElim`
- Namespace-Zeilen: `OperatorEquiv`

## Prüfstatus dieser Fassung

Die Zuordnung gilt für bytegleichen Quelltext im unten genannten Laufkontext, nicht automatisch für einen abweichenden Importgraphen.

| Lauf | Status | Geprüfte Quellstelle | Beleg |
|---|---|---|---|
| Strichter Replay 10.12. | `STRICT_FULL`; 21 Theorem-Einträge | [`Mathverify.OperatorEquiv`](../../projekte/mathverify/Mathverify/OperatorEquiv.lean) | [Quittung](../../forschung/belege/quittung.json) · [Rohlog](../../forschung/belege/replay-20261211/logs/Mathverify__Mathverify_OperatorEquiv.compile.log) · [Theorem-Typen](../../forschung/belege/replay-20261211/typen/Mathverify__Mathverify_OperatorEquiv.json) |
| Mathverify-Replay 03.12. | `BUILT_AND_AUDITED`; 21 Theorem-Einträge | [`Mathverify.OperatorEquiv`](../../projekte/mathverify/Mathverify/OperatorEquiv.lean) | [Quittung](../../evidence/mathverify-20261203/receipt.json) · [Rohlog](../../evidence/mathverify-20261203/logs/Mathverify.OperatorEquiv.build.log) · [Theorem-Typen](../../evidence/mathverify-20261203/declarations/Mathverify.OperatorEquiv.json) |

## Fachliche Einordnung

Blockzerlegung, quadratische Ergänzung und Schur-Kriterium beschreiben dieselbe endliche quadratische Form. Nichtnull- und Positivitätsbedingungen sind bei der Umformung zwischen Original und Reduktion zu erhalten.

## Einzelaussagen

### `q2_schur_decomp` · theorem

[Original, Zeile 56](../../eigen/ssz/Mathverify/OperatorEquiv.lean#L56). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem q2_schur_decomp (a b c x y : ℝ) (hc : c ≠ 0) :
    q2 a b c x y = schur a b c * x ^ 2 + c * (y + b * x / c) ^ 2
```

Im Beweisskript sichtbar: `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen); `field_simp` (beseitigt Nenner unter den erforderlichen Nichtnullbedingungen); `ring` (normalisiert Polynomidentitäten).

### `psd_iff_schur_nonneg` · theorem

[Original, Zeile 70](../../eigen/ssz/Mathverify/OperatorEquiv.lean#L70). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem psd_iff_schur_nonneg (a b c : ℝ) (hc : 0 < c) :
    (∀ x y, 0 ≤ q2 a b c x y) ↔ 0 ≤ schur a b c
```

Im Beweisskript sichtbar: `constructor` (zerlegt das Ziel über seine Konstruktoren); `intro` (führt Voraussetzungen oder gebundene Variablen ein); `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen); `field_simp` (beseitigt Nenner unter den erforderlichen Nichtnullbedingungen); `ring` (normalisiert Polynomidentitäten); `rw` (schreibt mit angegebenen Gleichheiten um); `exact` (übergibt einen expliziten Beweisterm); `positivity` (bestimmt Positivität oder Nichtnegativität aus passenden Teilinformationen); `linarith` (verknüpft lineare Gleichungen/Ungleichungen).

### `q2_min` · theorem

[Original, Zeile 93](../../eigen/ssz/Mathverify/OperatorEquiv.lean#L93). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem q2_min (a b c x y : ℝ) (hc : 0 < c) :
    schur a b c * x ^ 2 ≤ q2 a b c x y
```

Im Beweisskript sichtbar: `rw` (schreibt mit angegebenen Gleichheiten um); `exact` (übergibt einen expliziten Beweisterm); `positivity` (bestimmt Positivität oder Nichtnegativität aus passenden Teilinformationen).

### `q2_min_eq_iff` · theorem

[Original, Zeile 100](../../eigen/ssz/Mathverify/OperatorEquiv.lean#L100). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem q2_min_eq_iff (a b c x y : ℝ) (hc : c ≠ 0) :
    q2 a b c x y = schur a b c * x ^ 2 ↔ y + b * x / c = 0
```

Im Beweisskript sichtbar: `rw` (schreibt mit angegebenen Gleichheiten um); `ring` (normalisiert Polynomidentitäten); `constructor` (zerlegt das Ziel über seine Konstruktoren); `intro` (führt Voraussetzungen oder gebundene Variablen ein); `exact` (übergibt einen expliziten Beweisterm); `rcases` (zerlegt eine Fall-, Existenz- oder Produktstruktur); `norm_num` (wertet exakte Zahlenarithmetik und Vergleiche aus); `linarith` (verknüpft lineare Gleichungen/Ungleichungen).

### `ker_iff_2x2` · theorem

[Original, Zeile 124](../../eigen/ssz/Mathverify/OperatorEquiv.lean#L124). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem ker_iff_2x2 (a b c x y : ℝ) (hc : 0 < c) (hS : 0 ≤ a - b * b / c) :
    q2 a b c x y = 0 ↔ (schur a b c * x = 0 ∧ y + b * x / c = 0)
```

Im Beweisskript sichtbar: `constructor` (zerlegt das Ziel über seine Konstruktoren); `intro` (führt Voraussetzungen oder gebundene Variablen ein); `positivity` (bestimmt Positivität oder Nichtnegativität aus passenden Teilinformationen); `linarith` (verknüpft lineare Gleichungen/Ungleichungen); `rcases` (zerlegt eine Fall-, Existenz- oder Produktstruktur); `exact` (übergibt einen expliziten Beweisterm); `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen); `rw` (schreibt mit angegebenen Gleichheiten um); `norm_num` (wertet exakte Zahlenarithmetik und Vergleiche aus).

### `q3_block_split` · theorem

[Original, Zeile 159](../../eigen/ssz/Mathverify/OperatorEquiv.lean#L159). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem q3_block_split (a b c f x y z : ℝ) :
    q3 a b c 0 0 f x y z = q2 a b c x y + f * z ^ 2
```

Im Beweisskript sichtbar: `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen); `ring` (normalisiert Polynomidentitäten).

### `q3_schur_decomp` · theorem

[Original, Zeile 165](../../eigen/ssz/Mathverify/OperatorEquiv.lean#L165). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem q3_schur_decomp (a b c f x y z : ℝ) (hc : c ≠ 0) :
    q3 a b c 0 0 f x y z
      = schur a b c * x ^ 2 + c * (y + b * x / c) ^ 2 + f * z ^ 2
```

Im Beweisskript sichtbar: `rw` (schreibt mit angegebenen Gleichheiten um).

### `psd_iff_reduced` · theorem

[Original, Zeile 173](../../eigen/ssz/Mathverify/OperatorEquiv.lean#L173). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem psd_iff_reduced (a b c f : ℝ) (hc : 0 < c) :
    (∀ x y z, 0 ≤ q3 a b c 0 0 f x y z)
      ↔ (0 ≤ a - b * b / c ∧ 0 ≤ f)
```

Im Beweisskript sichtbar: `constructor` (zerlegt das Ziel über seine Konstruktoren); `intro` (führt Voraussetzungen oder gebundene Variablen ein); `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen); `field_simp` (beseitigt Nenner unter den erforderlichen Nichtnullbedingungen); `ring` (normalisiert Polynomidentitäten); `rw` (schreibt mit angegebenen Gleichheiten um); `norm_num` (wertet exakte Zahlenarithmetik und Vergleiche aus); `exact` (übergibt einen expliziten Beweisterm); `linarith` (verknüpft lineare Gleichungen/Ungleichungen); `positivity` (bestimmt Positivität oder Nichtnegativität aus passenden Teilinformationen).

### `ker_iff_block` · theorem

[Original, Zeile 201](../../eigen/ssz/Mathverify/OperatorEquiv.lean#L201). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem ker_iff_block (a b c f x y z : ℝ) (hc : 0 < c) (hf : 0 < f)
    (hS : 0 ≤ a - b * b / c) :
    q3 a b c 0 0 f x y z = 0
      ↔ (schur a b c * x = 0 ∧ y + b * x / c = 0 ∧ z = 0)
```

Im Beweisskript sichtbar: `constructor` (zerlegt das Ziel über seine Konstruktoren); `intro` (führt Voraussetzungen oder gebundene Variablen ein); `positivity` (bestimmt Positivität oder Nichtnegativität aus passenden Teilinformationen); `linarith` (verknüpft lineare Gleichungen/Ungleichungen); `rcases` (zerlegt eine Fall-, Existenz- oder Produktstruktur); `exact` (übergibt einen expliziten Beweisterm); `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen); `rw` (schreibt mit angegebenen Gleichheiten um); `norm_num` (wertet exakte Zahlenarithmetik und Vergleiche aus).

### `schur_shift_differs_from_projection` · theorem

[Original, Zeile 249](../../eigen/ssz/Mathverify/OperatorEquiv.lean#L249). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem schur_shift_differs_from_projection (a b c x : ℝ) (hc : 0 < c)
    (hbx : b * x ≠ 0) :
    q2 a b c x (-b * x / c) ≠ q2 a b c x 0
```

Im Beweisskript sichtbar: `intro` (führt Voraussetzungen oder gebundene Variablen ein); `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen); `field_simp` (beseitigt Nenner unter den erforderlichen Nichtnullbedingungen); `ring` (normalisiert Polynomidentitäten); `rw` (schreibt mit angegebenen Gleichheiten um); `linarith` (verknüpft lineare Gleichungen/Ungleichungen); `exact` (übergibt einen expliziten Beweisterm).

### `projection_still_fails` · theorem

[Original, Zeile 271](../../eigen/ssz/Mathverify/OperatorEquiv.lean#L271). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem projection_still_fails (a b c d e f : ℝ) (hc : 0 < c) :
    ¬ (∀ x y z, q3 a b c d e f x y z = q3 a b c d e f x 0 z)
```

Kein beschriebener Taktiktreffer. Der exakte Term bzw. das weitere Skript steht an der Originalstelle.

## Methodengrenze

Quelltextindex, kein Lean-Parser: Bindungen aus dem Modulkontext, Makros, generierte und mehrzeilig ungewöhnlich formatierte Deklarationen können vom Index abweichen. Die Originaldatei bleibt maßgeblich; die Taktikliste ist kein formaler Abhängigkeitsbeweis.
