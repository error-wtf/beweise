# SSZP0ExactIsotropic.lean

- Quelle: [eigen/ssz/ergaenzungen/profile-qnm/7987c3aa08c5/SSZP0ExactIsotropic.lean](../../eigen/ssz/ergaenzungen/profile-qnm/7987c3aa08c5/SSZP0ExactIsotropic.lean)
- Herkunft im Arbeitsbestand: `physics/mathverify-round4.cefid_wl/ssz/SSZP0ExactIsotropic.lean`; Zuordnung: SSZ-Ergänzung: profile-qnm.
- SHA-256: `7987c3aa08c55ef8dccbb8df5a41e104b32b21750ca26f1dad20413886820763`; Arbeitsstand (mtime, UTC): `2026-11-24T11:42:43.650845+00:00`.
- Git-Metadaten für die exakten Bytes: kein identischer Git-Blob mit Datierung in der geprüften Pfadhistorie belegt.
- Autoren und Lizenz: [Rollen und Grenzen](../../AUTHORS.md), [Lizenz nach Bereich](../LIZENZEN.md); keine Einzelurheberschaft aus Dateidatum abgeleitet.
- Importzeilen: `Mathlib`
- Namespace-Zeilen: `SSZP0ExactIsotropic`

## Prüfstatus dieser Fassung

Die Zuordnung gilt für bytegleichen Quelltext im unten genannten Laufkontext, nicht automatisch für einen abweichenden Importgraphen.

| Lauf | Status | Geprüfte Quellstelle | Beleg |
|---|---|---|---|
| Strichter Replay 10.12. | `STRICT_FULL`; 12 Theorem-Einträge | [`SSZP0ExactIsotropic`](../../eigen/ssz/ergaenzungen/profile-qnm/7987c3aa08c5/SSZP0ExactIsotropic.lean) | [Quittung](../../forschung/belege/quittung.json) · [Rohlog](../../forschung/belege/replay-20261210/logs/SSZ-ProfilQNM__SSZP0ExactIsotropic.compile.log) · [Theorem-Typen](../../forschung/belege/replay-20261210/typen/SSZ-ProfilQNM__SSZP0ExactIsotropic.json) |

## Fachliche Einordnung

Die Originalsignaturen und Beweisskripte dieser SSZ-Fassung stehen unten; siehe die [SSZ-Leseführung nach Forschungsstrang](../SSZ.md). Ein Vergleich mit einem byteverschiedenen Stand darf gemeinsame Satznamen nicht als Gleichheitsbeleg benutzen.

## Einzelaussagen

### `isotropic_radius_derivative` · theorem

[Original, Zeile 10](../../eigen/ssz/ergaenzungen/profile-qnm/7987c3aa08c5/SSZP0ExactIsotropic.lean#L10). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem isotropic_radius_derivative (l r : ℝ) (hr : 0 < r) :
    HasDerivAt (radius l) (Real.exp (-l/r)*(1+l/r)) r
```

Im Beweisskript sichtbar: `convert` (stellt Beweisterm und Ziel gegenüber und erzeugt verbleibende Gleichheitsziele); `rfl` (nutzt definitorische Gleichheit); `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen); `field_simp` (beseitigt Nenner unter den erforderlichen Nichtnullbedingungen).

### `isotropic_radius_strictMono` · theorem

[Original, Zeile 19](../../eigen/ssz/ergaenzungen/profile-qnm/7987c3aa08c5/SSZP0ExactIsotropic.lean#L19). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem isotropic_radius_strictMono (l : ℝ) (hl : 0 ≤ l) : StrictMonoOn (radius l) (Ioi 0)
```

Im Beweisskript sichtbar: `intro` (führt Voraussetzungen oder gebundene Variablen ein); `exact` (übergibt einen expliziten Beweisterm); `rw` (schreibt mit angegebenen Gleichheiten um); `linarith` (verknüpft lineare Gleichungen/Ungleichungen).

### `isotropic_metric_pullback` · theorem

[Original, Zeile 30](../../eigen/ssz/ergaenzungen/profile-qnm/7987c3aa08c5/SSZP0ExactIsotropic.lean#L30). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem isotropic_metric_pullback (l r : ℝ) (hr : 0 < r) :
    Real.exp (2*l/r) * (deriv (radius l) r)^2 = (1+l/r)^2 ∧
    Real.exp (2*l/r) * (radius l r)^2 = r^2
```

Im Beweisskript sichtbar: `rw` (schreibt mit angegebenen Gleichheiten um); `ring` (normalisiert Polynomidentitäten); `constructor` (zerlegt das Ziel über seine Konstruktoren); `calc` (verkettet Gleichheiten oder Ungleichungen).

### `asymptotic_normalization` · theorem

[Original, Zeile 44](../../eigen/ssz/ergaenzungen/profile-qnm/7987c3aa08c5/SSZP0ExactIsotropic.lean#L44). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem asymptotic_normalization (l : ℝ) :
    Tendsto (fun r : ℝ => radius l r / r) atTop (𝓝 1)
```

Im Beweisskript sichtbar: `simpa` (vereinfacht Ziel und Zeugen bzw. Annahmen vor dem Abgleich); `apply` (reduziert das Ziel auf die Prämissen eines Beweisterms); `filter_upwards` (kombiniert eventuale Aussagen im selben Filter); `field_simp` (beseitigt Nenner unter den erforderlichen Nichtnullbedingungen).

## Methodengrenze

Quelltextindex, kein Lean-Parser: Bindungen aus dem Modulkontext, Makros, generierte und mehrzeilig ungewöhnlich formatierte Deklarationen können vom Index abweichen. Die Originaldatei bleibt maßgeblich; die Taktikliste ist kein formaler Abhängigkeitsbeweis.
