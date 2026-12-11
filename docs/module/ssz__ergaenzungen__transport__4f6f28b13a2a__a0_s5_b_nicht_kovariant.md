# a0_s5_b_nicht_kovariant.lean

- Quelle: [eigen/ssz/ergaenzungen/transport/4f6f28b13a2a/a0_s5_b_nicht_kovariant.lean](../../eigen/ssz/ergaenzungen/transport/4f6f28b13a2a/a0_s5_b_nicht_kovariant.lean)
- Herkunft im Arbeitsbestand: `physics/SSZ_TRANSPORTKETTE_20261024/lean/a0_s5_b_nicht_kovariant.lean`; Zuordnung: SSZ-Ergänzung: transport.
- SHA-256: `4f6f28b13a2aa84fac2817b74d5ba76174e298afa3435361d5ba37a4adc8b8c8`; Arbeitsstand (mtime, UTC): `2026-10-25T04:11:49.927415+00:00`.
- Git-Metadaten für die exakten Bytes: kein identischer Git-Blob mit Datierung in der geprüften Pfadhistorie belegt.
- Autoren und Lizenz: [Rollen und Grenzen](../../AUTHORS.md), [Lizenz nach Bereich](../LIZENZEN.md); keine Einzelurheberschaft aus Dateidatum abgeleitet.
- Importzeilen: `Mathlib.Analysis.Complex.Exponential`, `Mathlib.Order.Monotone.Basic`
- Namespace-Zeilen: keine expliziten Treffer.

## Prüfstatus dieser Fassung

Die Zuordnung gilt für bytegleichen Quelltext im unten genannten Laufkontext, nicht automatisch für einen abweichenden Importgraphen.

| Lauf | Status | Geprüfte Quellstelle | Beleg |
|---|---|---|---|
| Strichter Replay 10.12. | `VORLAGE_GEPRUEFT` | [`a0_s5_b_nicht_kovariant`](../../eigen/ssz/ergaenzungen/transport/4f6f28b13a2a/a0_s5_b_nicht_kovariant.lean) | [Quittung](../../forschung/belege/quittung.json) |

## Fachliche Einordnung

Die Originalsignaturen und Beweisskripte dieser SSZ-Fassung stehen unten; siehe die [SSZ-Leseführung nach Forschungsstrang](../SSZ.md). Ein Vergleich mit einem byteverschiedenen Stand darf gemeinsame Satznamen nicht als Gleichheitsbeleg benutzen.

## Einzelaussagen

### `one_div_sub_pos` · theorem

[Original, Zeile 10](../../eigen/ssz/ergaenzungen/transport/4f6f28b13a2a/a0_s5_b_nicht_kovariant.lean#L10). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem one_div_sub_pos (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (hab : a < b) :
    0 < 1 / a - 1 / b
```

Im Beweisskript sichtbar: `field_simp` (beseitigt Nenner unter den erforderlichen Nichtnullbedingungen); `linarith` (verknüpft lineare Gleichungen/Ungleichungen); `rw` (schreibt mit angegebenen Gleichheiten um); `exact` (übergibt einen expliziten Beweisterm).

### `qF_mono_on_pos` · theorem

[Original, Zeile 19](../../eigen/ssz/ergaenzungen/transport/4f6f28b13a2a/a0_s5_b_nicht_kovariant.lean#L19). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem qF_mono_on_pos {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    Real.exp (-(1/a)) < Real.exp (-(1/b))
```

Im Beweisskript sichtbar: `linarith` (verknüpft lineare Gleichungen/Ungleichungen); `exact` (übergibt einen expliziten Beweisterm).

### `hF_anti_on_pos` · theorem

[Original, Zeile 26](../../eigen/ssz/ergaenzungen/transport/4f6f28b13a2a/a0_s5_b_nicht_kovariant.lean#L26). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem hF_anti_on_pos {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    2 - Real.exp (-(1/b)) < 2 - Real.exp (-(1/a))
```

Im Beweisskript sichtbar: `linarith` (verknüpft lineare Gleichungen/Ungleichungen).

### `ratio_gt_one` · theorem

[Original, Zeile 31](../../eigen/ssz/ergaenzungen/transport/4f6f28b13a2a/a0_s5_b_nicht_kovariant.lean#L31). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem ratio_gt_one (x x2 : ℝ) (hx : 0 < x) (hxx2 : x < x2)
    (hq1 : Real.exp (-(1/x)) < 1) (hq2 : Real.exp (-(1/x2)) < 1) :
    (2 - Real.exp (-(1/x))) / (2 - Real.exp (-(1/x2))) > 1
```

Im Beweisskript sichtbar: `linarith` (verknüpft lineare Gleichungen/Ungleichungen); `exact` (übergibt einen expliziten Beweisterm).

### `anti_mono_contradiction` · theorem

[Original, Zeile 68](../../eigen/ssz/ergaenzungen/transport/4f6f28b13a2a/a0_s5_b_nicht_kovariant.lean#L68). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem anti_mono_contradiction (x0 x2 : ℝ) (hx0 : 0 < x0) (hxx2 : x0 < x2)
    (heq : (2 - Real.exp (-(1/x0))) = (2 - Real.exp (-(1/x2)))) : False
```

Im Beweisskript sichtbar: `linarith` (verknüpft lineare Gleichungen/Ungleichungen); `rw` (schreibt mit angegebenen Gleichheiten um); `ring` (normalisiert Polynomidentitäten); `exact` (übergibt einen expliziten Beweisterm).

### `pow_pos_of_one_lt` · theorem

[Original, Zeile 102](../../eigen/ssz/ergaenzungen/transport/4f6f28b13a2a/a0_s5_b_nicht_kovariant.lean#L102). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem pow_pos_of_one_lt {L : ℝ} (hL : 1 < L) (n : ℕ) : 0 < L ^ n
```

Kein beschriebener Taktiktreffer. Der exakte Term bzw. das weitere Skript steht an der Originalstelle.

### `iteration_lemma` · theorem

[Original, Zeile 105](../../eigen/ssz/ergaenzungen/transport/4f6f28b13a2a/a0_s5_b_nicht_kovariant.lean#L105). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem iteration_lemma (h : ℝ → ℝ) (c L x : ℝ)
    (hstep : ∀ t : ℝ, 0 < t → h t = c * h (L * t))
    (hc : 0 < c) (hL : 0 < L) (hx : 0 < x) :
    ∀ n : ℕ, h x = c ^ n * h (L ^ n * x)
```

Im Beweisskript sichtbar: `intro` (führt Voraussetzungen oder gebundene Variablen ein); `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen); `rw` (schreibt mit angegebenen Gleichheiten um); `ring` (normalisiert Polynomidentitäten).

### `const_c_gt_one_false` · theorem

[Original, Zeile 125](../../eigen/ssz/ergaenzungen/transport/4f6f28b13a2a/a0_s5_b_nicht_kovariant.lean#L125). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem const_c_gt_one_false (h : ℝ → ℝ) (c L x : ℝ)
    (hc : 1 < c) (hL : 1 < L) (hx : 0 < x)
    (hstep : ∀ t : ℝ, 0 < t → h t = c * h (L * t))
    (hlower : ∀ t : ℝ, 0 < t → 1 ≤ h t)
    (hbound : h x < 2) : False
```

Im Beweisskript sichtbar: `rw` (schreibt mit angegebenen Gleichheiten um); `positivity` (bestimmt Positivität oder Nichtnegativität aus passenden Teilinformationen); `linarith` (verknüpft lineare Gleichungen/Ungleichungen).

## Methodengrenze

Quelltextindex, kein Lean-Parser: Bindungen aus dem Modulkontext, Makros, generierte und mehrzeilig ungewöhnlich formatierte Deklarationen können vom Index abweichen. Die Originaldatei bleibt maßgeblich; die Taktikliste ist kein formaler Abhängigkeitsbeweis.
