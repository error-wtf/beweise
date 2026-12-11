# Proof.lean

- Quelle: [eigen/methodik/math-verify/Mathverify/Proof.lean](../../eigen/methodik/math-verify/Mathverify/Proof.lean)
- Herkunft im Arbeitsbestand: `math-verify/Mathverify/Proof.lean`; Zuordnung: math-verify: Arbeitsbestand.
- SHA-256: `798df8cbfbf4853e30e7a17a59bd5e2d578110509c966f09053a1e899797a27c`; Arbeitsstand (mtime, UTC): `2026-10-11T04:02:50+00:00`.
- Git-Metadaten für die exakten Bytes: `3a4547750e1ff35553f09b3eac7a877ac92680fc`; `error-wtf` am `2026-10-11T12:18:25+02:00`.
- Autoren und Lizenz: [Rollen und Grenzen](../../AUTHORS.md), [Lizenz nach Bereich](../LIZENZEN.md); keine Einzelurheberschaft aus Dateidatum abgeleitet.
- Importzeilen: `Mathlib`, `Mathverify.SagnacFormal`
- Namespace-Zeilen: keine expliziten Treffer.

## Prüfstatus dieser Fassung

Die Zuordnung gilt für bytegleichen Quelltext im unten genannten Laufkontext, nicht automatisch für einen abweichenden Importgraphen.

| Lauf | Status | Geprüfte Quellstelle | Beleg |
|---|---|---|---|
| Strichter Replay 10.12. | `STRICT_FULL`; 4 Theorem-Einträge | [`Mathverify.Proof`](../../projekte/mathverify/Mathverify/Proof.lean) | [Quittung](../../forschung/belege/quittung.json) · [Rohlog](../../forschung/belege/replay-20261211/logs/Mathverify__Mathverify_Proof.compile.log) · [Theorem-Typen](../../forschung/belege/replay-20261211/typen/Mathverify__Mathverify_Proof.json) |
| Mathverify-Replay 03.12. | `BUILT_AND_AUDITED`; 4 Theorem-Einträge | [`Mathverify.Proof`](../../projekte/mathverify/Mathverify/Proof.lean) | [Quittung](../../evidence/mathverify-20261203/receipt.json) · [Rohlog](../../evidence/mathverify-20261203/logs/Mathverify.Proof.build.log) · [Theorem-Typen](../../evidence/mathverify-20261203/declarations/Mathverify.Proof.json) |

## Fachliche Einordnung

Enthält kleine Algebra-/Arithmetik-Sanity-Checks sowie eine Kreisinstanz der Sagnac-Gleichung. Die Kreisinstanz benutzt die importierte Definition; sie leitet die physikalischen Grundannahmen nicht aus einem Experiment her.

## Einzelaussagen

### `quadriert` · theorem

[Original, Zeile 12](../../eigen/methodik/math-verify/Mathverify/Proof.lean#L12). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem quadriert (a b : ℝ) : (a + b) * (a + b) = a*a + 2*a*b + b*b
```

Im Beweisskript sichtbar: `ring` (normalisiert Polynomidentitäten).

### `folge_identitaet` · theorem

[Original, Zeile 14](../../eigen/methodik/math-verify/Mathverify/Proof.lean#L14). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem folge_identitaet (n : ℕ) : (n + 1)^2 = n^2 + 2*n + 1
```

Im Beweisskript sichtbar: `ring` (normalisiert Polynomidentitäten).

### `wp_klein` · theorem

[Original, Zeile 16](../../eigen/methodik/math-verify/Mathverify/Proof.lean#L16). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem wp_klein : (2:ℝ)^10 = 1024
```

Im Beweisskript sichtbar: `norm_num` (wertet exakte Zahlenarithmetik und Vergleiche aus).

### `sagnac_area_circle` · theorem

[Original, Zeile 27](../../eigen/methodik/math-verify/Mathverify/Proof.lean#L27). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem sagnac_area_circle (c R Ω : ℝ) (_hc : 0 < c) (hR : 0 < R) (hΩ : 0 < Ω)
    (hΩR : Ω * R < c) :
    deltaT (2 * π * R) c (Ω * R)
      = 4 * (π * R^2) * Ω / (c^2 - (Ω * R)^2)
```

Im Beweisskript sichtbar: `nlinarith` (verknüpft auch nichtlineare algebraische Fakten); `linarith` (verknüpft lineare Gleichungen/Ungleichungen); `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen); `exact` (übergibt einen expliziten Beweisterm); `rw` (schreibt mit angegebenen Gleichheiten um); `ring` (normalisiert Polynomidentitäten).

## Methodengrenze

Quelltextindex, kein Lean-Parser: Bindungen aus dem Modulkontext, Makros, generierte und mehrzeilig ungewöhnlich formatierte Deklarationen können vom Index abweichen. Die Originaldatei bleibt maßgeblich; die Taktikliste ist kein formaler Abhängigkeitsbeweis.
