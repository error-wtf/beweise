# ProfileOrigin.lean

- Quelle: [eigen/ssz/ergaenzungen/profile-qnm/20c69d84bb9d/ProfileOrigin.lean](../../eigen/ssz/ergaenzungen/profile-qnm/20c69d84bb9d/ProfileOrigin.lean)
- Herkunft im Arbeitsbestand: `beweise/adjudikation-v4/abnahme/ProfileOrigin.lean`; Zuordnung: SSZ-Ergänzung: profile-qnm.
- SHA-256: `20c69d84bb9dccbac025abb17f52ea6bcf84ea0a67879a1b96c90e5180dc8e26`; Arbeitsstand (mtime, UTC): `2026-11-25T03:31:27.129530+00:00`.
- Git-Metadaten für die exakten Bytes: kein identischer Git-Blob mit Datierung in der geprüften Pfadhistorie belegt.
- Autoren und Lizenz: [Rollen und Grenzen](../../AUTHORS.md), [Lizenz nach Bereich](../LIZENZEN.md); keine Einzelurheberschaft aus Dateidatum abgeleitet.
- Importzeilen: `Mathlib`
- Namespace-Zeilen: `RHAuditProfileOrigin`

## Prüfstatus dieser Fassung

Die Zuordnung gilt für bytegleichen Quelltext im unten genannten Laufkontext, nicht automatisch für einen abweichenden Importgraphen.

| Lauf | Status | Geprüfte Quellstelle | Beleg |
|---|---|---|---|
| Strichter Replay 10.12. | `STRICT_FULL`; 6 Theorem-Einträge | [`ProfileOrigin`](../../eigen/ssz/ergaenzungen/profile-qnm/20c69d84bb9d/ProfileOrigin.lean) | [Quittung](../../forschung/belege/quittung.json) · [Rohlog](../../forschung/belege/replay-20261210/logs/SSZ-ProfilQNM__ProfileOrigin.compile.log) · [Theorem-Typen](../../forschung/belege/replay-20261210/typen/SSZ-ProfilQNM__ProfileOrigin.json) |

## Fachliche Einordnung

Die Originalsignaturen und Beweisskripte dieser SSZ-Fassung stehen unten; siehe die [SSZ-Leseführung nach Forschungsstrang](../SSZ.md). Ein Vergleich mit einem byteverschiedenen Stand darf gemeinsame Satznamen nicht als Gleichheitsbeleg benutzen.

## Einzelaussagen

### `even_deriv_at_zero` · theorem

[Original, Zeile 24](../../eigen/ssz/ergaenzungen/profile-qnm/20c69d84bb9d/ProfileOrigin.lean#L24). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem even_deriv_at_zero {g : ℝ → ℝ} (heven : ∀ x, g (-x) = g x)
    (hd : DifferentiableAt ℝ g 0) : deriv g 0 = 0
```

Im Beweisskript sichtbar: `rw` (schreibt mit angegebenen Gleichheiten um); `exact` (übergibt einen expliziten Beweisterm); `simpa` (vereinfacht Ziel und Zeugen bzw. Annahmen vor dem Abgleich); `linarith` (verknüpft lineare Gleichungen/Ungleichungen).

### `even_second_deriv` · theorem

[Original, Zeile 38](../../eigen/ssz/ergaenzungen/profile-qnm/20c69d84bb9d/ProfileOrigin.lean#L38). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem even_second_deriv {f : ℝ → ℝ} (heven : ∀ x, f (-x) = f x)
    (h1 : Differentiable ℝ f) (h2 : Differentiable ℝ (deriv f)) (x : ℝ) :
    deriv (deriv f) (-x) = deriv (deriv f) x
```

Im Beweisskript sichtbar: `intro` (führt Voraussetzungen oder gebundene Variablen ein); `simpa` (vereinfacht Ziel und Zeugen bzw. Annahmen vor dem Abgleich); `rw` (schreibt mit angegebenen Gleichheiten um); `linarith` (verknüpft lineare Gleichungen/Ungleichungen); `exact` (übergibt einen expliziten Beweisterm).

### `profile_origin_odd_moments` · theorem

[Original, Zeile 63](../../eigen/ssz/ergaenzungen/profile-qnm/20c69d84bb9d/ProfileOrigin.lean#L63). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem profile_origin_odd_moments {Φ : ℝ → ℝ} (heven : ∀ x, Φ (-x) = Φ x)
    (h1 : Differentiable ℝ Φ) (h2 : Differentiable ℝ (deriv Φ))
    (h3 : Differentiable ℝ (deriv (deriv Φ))) :
    deriv Φ 0 = 0 ∧ deriv (deriv (deriv Φ)) 0 = 0
```

Kein beschriebener Taktiktreffer. Der exakte Term bzw. das weitere Skript steht an der Originalstelle.

### `bigT_origin_zero` · theorem

[Original, Zeile 79](../../eigen/ssz/ergaenzungen/profile-qnm/20c69d84bb9d/ProfileOrigin.lean#L79). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem bigT_origin_zero {Φ : ℝ → ℝ} (heven : ∀ x, Φ (-x) = Φ x)
    (h1 : Differentiable ℝ Φ) (h2 : Differentiable ℝ (deriv Φ))
    (h3 : Differentiable ℝ (deriv (deriv Φ)))
    (hP : 0 < deriv (deriv Φ) 0) :
    deriv Φ 0 = 0 ∧ deriv (deriv (deriv Φ)) 0 = 0 ∧ bigT Φ 0 = 0 ∧ deriv (deriv Φ) 0 ≠ 0
```

Im Beweisskript sichtbar: `rw` (schreibt mit angegebenen Gleichheiten um); `ring` (normalisiert Polynomidentitäten); `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen).

## Methodengrenze

Quelltextindex, kein Lean-Parser: Bindungen aus dem Modulkontext, Makros, generierte und mehrzeilig ungewöhnlich formatierte Deklarationen können vom Index abweichen. Die Originaldatei bleibt maßgeblich; die Taktikliste ist kein formaler Abhängigkeitsbeweis.
