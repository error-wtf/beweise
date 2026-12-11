# VolterraCore.lean

- Quelle: [eigen/riemann/lean-bridge/VolterraCore.lean](../../eigen/riemann/lean-bridge/VolterraCore.lean)
- Herkunft im Arbeitsbestand: `physics/clones/Riemann-Zeta-Zero-Finding-Suite/docs/LEAN_BRIDGE/VolterraCore.lean`; Zuordnung: RH: Brücke zum Forschungsrepo.
- SHA-256: `0d46fc464dace585a0fb9cecf738acc0f24a91edeb537e025772d90ce5980fa8`; Arbeitsstand (mtime, UTC): `2026-11-23T13:59:01+00:00`.
- Git-Metadaten für die exakten Bytes: `7855e2da9832ad62e7fc97b19a76ba3bc0cd8faa`; `root` am `2026-11-23T15:00:39+01:00`.
- Autoren und Lizenz: [Rollen und Grenzen](../../AUTHORS.md), [Lizenz nach Bereich](../LIZENZEN.md); keine Einzelurheberschaft aus Dateidatum abgeleitet.
- Importzeilen: `Mathlib`
- Namespace-Zeilen: keine expliziten Treffer.
- [Quellblob am identischen Git-Commit](https://github.com/error-wtf/Riemann-Zeta-Zero-Finding-Suite/blob/7855e2da9832ad62e7fc97b19a76ba3bc0cd8faa/docs/LEAN_BRIDGE/VolterraCore.lean)

## Prüfstatus dieser Fassung

Die Zuordnung gilt für bytegleichen Quelltext im unten genannten Laufkontext, nicht automatisch für einen abweichenden Importgraphen.

| Lauf | Status | Geprüfte Quellstelle | Beleg |
|---|---|---|---|
| Strichter Replay 10.12. | `STRICT_FULL`; 4 Theorem-Einträge | [`Mathverify.VolterraCore`](../../projekte/mathverify/Mathverify/VolterraCore.lean) | [Quittung](../../forschung/belege/quittung.json) · [Rohlog](../../forschung/belege/replay-20261211/logs/Mathverify__Mathverify_VolterraCore.compile.log) · [Theorem-Typen](../../forschung/belege/replay-20261211/typen/Mathverify__Mathverify_VolterraCore.json) |
| Strichter Replay 10.12. | `STRICT_FULL`; 4 Theorem-Einträge | [`VolterraCore`](../../eigen/riemann/replay/src/VolterraCore.lean) | [Quittung](../../forschung/belege/quittung.json) · [Rohlog](../../forschung/belege/replay-20261211/logs/RH-Eigen__VolterraCore.compile.log) · [Theorem-Typen](../../forschung/belege/replay-20261211/typen/RH-Eigen__VolterraCore.json) |
| RH-Replay 03.12. | `RH_BUILD_WITH_QUERIES`; 2 Axiomabfragen | [`VolterraCore`](../../eigen/riemann/replay/src/VolterraCore.lean) | [Quittung](../../evidence/replay-rh/receipt.json) · [Rohlog](../../evidence/replay-rh/VolterraCore.log) |
| RH-Replay 02.12. | `RH_BUILD_WITH_QUERIES`; 2 Axiomabfragen | [`VolterraCore`](../../eigen/riemann/replay/src/VolterraCore.lean) | [Quittung](../../evidence/rh-20261202/receipt.json) · [Rohlog](../../evidence/rh-20261202/VolterraCore.log) |
| Mathverify-Replay 03.12. | `BUILT_AND_AUDITED`; 4 Theorem-Einträge | [`Mathverify.VolterraCore`](../../projekte/mathverify/Mathverify/VolterraCore.lean) | [Quittung](../../evidence/mathverify-20261203/receipt.json) · [Rohlog](../../evidence/mathverify-20261203/logs/Mathverify.VolterraCore.build.log) · [Theorem-Typen](../../evidence/mathverify-20261203/declarations/Mathverify.VolterraCore.json) |

Benannte transitive Axiome im vollständigen RH-Replay (kein Ersatz für die Signaturprüfung):

- `volterra_difference_identity`: `Classical.choice`, `Quot.sound`, `propext`.
- `volterra_states_equal_at_zero`: `Classical.choice`, `Quot.sound`, `propext`.

## Fachliche Einordnung

Schreibt die Differenz der Halbgeraden-Zustände als Integral über die ganze Linie. Daraus folgt die Spurengleichheit am Ursprung bei der passenden Integralnullstelle; Eindeutigkeit oder Ausschluss einer solchen Nullstelle ist ein anderer Satz.

## Einzelaussagen

### `volterra_difference_identity` · theorem

[Original, Zeile 36](../../eigen/riemann/lean-bridge/VolterraCore.lean#L36). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem volterra_difference_identity {θ : ℝ → ℂ} {α : ℂ}
    (hI : Integrable (fun (y : ℝ) => Complex.exp (Complex.I * α * y) * θ y) volume) (x : ℝ) :
    volterraUminus θ α x - volterraUplus θ α x
      = Complex.exp (-Complex.I * α * x)
        * ∫ y : ℝ, Complex.exp (Complex.I * α * y) * θ y
```

Im Beweisskript sichtbar: `rw` (schreibt mit angegebenen Gleichheiten um); `ring` (normalisiert Polynomidentitäten).

### `volterra_states_equal_at_zero` · theorem

[Original, Zeile 51](../../eigen/riemann/lean-bridge/VolterraCore.lean#L51). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem volterra_states_equal_at_zero {θ : ℝ → ℂ} {α : ℂ}
    (hI : Integrable (fun (y : ℝ) => Complex.exp (Complex.I * α * y) * θ y) volume)
    (hzero : ∫ y : ℝ, Complex.exp (Complex.I * α * y) * θ y = 0) (x : ℝ) :
    volterraUminus θ α x = volterraUplus θ α x
```

Im Beweisskript sichtbar: `rw` (schreibt mit angegebenen Gleichheiten um); `exact` (übergibt einen expliziten Beweisterm).

## Methodengrenze

Quelltextindex, kein Lean-Parser: Bindungen aus dem Modulkontext, Makros, generierte und mehrzeilig ungewöhnlich formatierte Deklarationen können vom Index abweichen. Die Originaldatei bleibt maßgeblich; die Taktikliste ist kein formaler Abhängigkeitsbeweis.
