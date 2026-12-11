# E067RH_Volterra.lean

- Quelle: [eigen/riemann/math-verify/Mathverify/E067RH_Volterra.lean](../../eigen/riemann/math-verify/Mathverify/E067RH_Volterra.lean)
- Herkunft im Arbeitsbestand: `math-verify/Mathverify/E067RH_Volterra.lean`; Zuordnung: math-verify: Arbeitsbestand.
- SHA-256: `4770890177e3f5fbada96dc6a0330b1dc59b26e1f57b386043069056cde6ef81`; Arbeitsstand (mtime, UTC): `2026-11-23T12:45:27+00:00`.
- Git-Metadaten für die exakten Bytes: kein identischer Git-Blob mit Datierung in der geprüften Pfadhistorie belegt.
- Autoren und Lizenz: [Rollen und Grenzen](../../AUTHORS.md), [Lizenz nach Bereich](../LIZENZEN.md); keine Einzelurheberschaft aus Dateidatum abgeleitet.
- Importzeilen: `Mathlib`
- Namespace-Zeilen: `VolterraBlock`

## Prüfstatus dieser Fassung

Die Zuordnung gilt für bytegleichen Quelltext im unten genannten Laufkontext, nicht automatisch für einen abweichenden Importgraphen.

| Lauf | Status | Geprüfte Quellstelle | Beleg |
|---|---|---|---|
| Strichter Replay 10.12. | `VORLAGE_GEPRUEFT` | [`Mathverify.E067RH_Volterra`](../../eigen/riemann/math-verify/Mathverify/E067RH_Volterra.lean) | [Quittung](../../forschung/belege/quittung.json) |
| Strichter Replay 10.12. | `VORLAGE_GEPRUEFT` | [`Mathverify.E067RH_Volterra`](../../projekte/mathverify/Mathverify/E067RH_Volterra.lean) | [Quittung](../../forschung/belege/quittung.json) |
| Mathverify-Replay 03.12. | `ELABORATION_FAILED` | [`Mathverify.E067RH_Volterra`](../../projekte/mathverify/Mathverify/E067RH_Volterra.lean) | [Quittung](../../evidence/mathverify-20261203/receipt.json) · [Rohlog](../../evidence/mathverify-20261203/logs/Mathverify.E067RH_Volterra.build.log) |

## Fachliche Einordnung

Trotz Präfix im Dateinamen ein RH-Block: Leitet die entgegengesetzt orientierten Halbgeradenableitungen aus gegebenen Ableitungswerten her; die Differenz ist algebraisch. Keine Übernahme eines SSZ-Resultats in RH.

## Einzelaussagen

### `volterra_ode_minus` · theorem

[Original, Zeile 40](../../eigen/riemann/math-verify/Mathverify/E067RH_Volterra.lean#L40). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem volterra_ode_minus (θ Iminus : ℝ → ℂ) (α : ℝ) (x : ℝ)
    (hPhase : HasDerivAt (fun y => cexp (-(α * y) * I))
      (cexp (-(α * x) * I) * (-(α * I))) x)
    (hI : HasDerivAt Iminus (θ x * cexp (α * x * I)) x) :
    HasDerivAt (uMinus θ Iminus α)
      (θ x - (α * I) * uMinus θ Iminus α x) x
```

Im Beweisskript sichtbar: `rw` (schreibt mit angegebenen Gleichheiten um); `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen); `exact` (übergibt einen expliziten Beweisterm).

### `volterra_ode_plus` · theorem

[Original, Zeile 62](../../eigen/riemann/math-verify/Mathverify/E067RH_Volterra.lean#L62). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem volterra_ode_plus (θ Iplus : ℝ → ℂ) (α : ℝ) (x : ℝ)
    (hPhase : HasDerivAt (fun y => cexp (-(α * y) * I))
      (cexp (-(α * x) * I) * (-(α * I))) x)
    (hI : HasDerivAt Iplus (-(θ x * cexp (α * x * I))) x) :
    HasDerivAt (uPlus θ Iplus α)
      (θ x - (α * I) * uPlus θ Iplus α x) x
```

Im Beweisskript sichtbar: `rw` (schreibt mit angegebenen Gleichheiten um); `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen); `exact` (übergibt einen expliziten Beweisterm).

### `subtraction_identity` · theorem

[Original, Zeile 86](../../eigen/riemann/math-verify/Mathverify/E067RH_Volterra.lean#L86). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem subtraction_identity (θ Iminus Iplus : ℝ → ℂ) (α : ℝ) (x : ℝ)
    (Ξ : ℂ) (hΞ : Iminus x + Iplus x = Ξ) :
    uMinus θ Iminus α x - uPlus θ Iplus α x = cexp (-(α * x) * I) * Ξ
```

Im Beweisskript sichtbar: `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen).

## Methodengrenze

Quelltextindex, kein Lean-Parser: Bindungen aus dem Modulkontext, Makros, generierte und mehrzeilig ungewöhnlich formatierte Deklarationen können vom Index abweichen. Die Originaldatei bleibt maßgeblich; die Taktikliste ist kein formaler Abhängigkeitsbeweis.
