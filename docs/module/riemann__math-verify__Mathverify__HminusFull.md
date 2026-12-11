# HminusFull.lean

- Quelle: [eigen/riemann/math-verify/Mathverify/HminusFull.lean](../../eigen/riemann/math-verify/Mathverify/HminusFull.lean)
- Herkunft im Arbeitsbestand: `math-verify/Mathverify/HminusFull.lean`; Zuordnung: math-verify: Arbeitsbestand.
- SHA-256: `94a176217a8ab4e889d00960bc136623b4fa6abb192fda22e95cd2cca218ca5d`; Arbeitsstand (mtime, UTC): `2026-11-23T22:21:01+00:00`.
- Git-Metadaten für die exakten Bytes: kein identischer Git-Blob mit Datierung in der geprüften Pfadhistorie belegt.
- Autoren und Lizenz: [Rollen und Grenzen](../../AUTHORS.md), [Lizenz nach Bereich](../LIZENZEN.md); keine Einzelurheberschaft aus Dateidatum abgeleitet.
- Importzeilen: `Mathlib`
- Namespace-Zeilen: keine expliziten Treffer.

## Prüfstatus dieser Fassung

Die Zuordnung gilt für bytegleichen Quelltext im unten genannten Laufkontext, nicht automatisch für einen abweichenden Importgraphen.

| Lauf | Status | Geprüfte Quellstelle | Beleg |
|---|---|---|---|
| Strichter Replay 10.12. | `STRICT_FULL`; 10 Theorem-Einträge | [`Mathverify.HminusFull`](../../projekte/mathverify/Mathverify/HminusFull.lean) | [Quittung](../../forschung/belege/quittung.json) · [Rohlog](../../forschung/belege/replay-20261211/logs/Mathverify__Mathverify_HminusFull.compile.log) · [Theorem-Typen](../../forschung/belege/replay-20261211/typen/Mathverify__Mathverify_HminusFull.json) |
| Mathverify-Replay 03.12. | `BUILT_AND_AUDITED`; 10 Theorem-Einträge | [`Mathverify.HminusFull`](../../projekte/mathverify/Mathverify/HminusFull.lean) | [Quittung](../../evidence/mathverify-20261203/receipt.json) · [Rohlog](../../evidence/mathverify-20261203/logs/Mathverify.HminusFull.build.log) · [Theorem-Typen](../../evidence/mathverify-20261203/declarations/Mathverify.HminusFull.json) |

## Fachliche Einordnung

Schreibt die volle Matrixzeile mit echtem Adjungierten aus. Die Konjugation liefert den expliziten β-Term; ein formal reeller α wäre eine stärkere Spezialannahme.

## Einzelaussagen

### `Hminus_full` · theorem

[Original, Zeile 6](../../eigen/riemann/math-verify/Mathverify/HminusFull.lean#L6). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem Hminus_full (p p₂ r q β η kk kk' : ℝ) (hp₂ : p₂ ≠ 0) :
    Matrix.of ![![-((2 * (p - β) * q : ℝ) : ℂ), (0 : ℂ)], ![0,
        ((2 * (p - β) * q : ℝ) : ℂ) * ((1 + kk : ℝ) : ℂ) / (p₂ : ℂ)
          - (q : ℂ) * (r : ℂ) * ((1 + kk : ℝ) : ℂ) / (p₂ : ℂ) ^ 2
          + (q : ℂ) * (kk' : ℝ) / (p₂ : ℂ)]]
      + (Matrix.of ![![-(p : ℂ), Complex.I], ![-Complex.I * (p₂ : ℂ),
          Complex.I * ((η : ℂ) + Complex.I * (β : ℂ))]]).conjTranspose
        * Matrix.of ![![-(q : ℂ), 0], ![0, (q : ℂ) * ((1 + kk : ℝ) : ℂ) / (p₂ : ℂ)]]
      + Matrix.of ![![-(q : ℂ), 0], ![0, (q : ℂ) * ((1 + kk : ℝ) : ℂ) / (p₂ : ℂ)]]
        * Matrix.of ![![-(p : ℂ), Complex.I], ![-Complex.I * (p₂ : ℂ),
          Complex.I * ((η : ℂ) + Complex.I * (β : ℂ))]]
    = Matrix.of ![![((2 * β * q : ℝ) : ℂ), (q : ℂ) * Complex.I * (kk : ℝ)],
        ![(-(q : ℂ) * Complex.I * (kk : ℝ)),
          (q : ℂ) * (((((1 + kk : ℝ) : ℂ) * (((2 * (p : ℂ) * (p₂ : ℂ) - (r : ℂ)) : ℂ)
            / (p₂ : ℂ) - (4 * β : ℂ)) + (kk' : ℝ) : ℂ)) / (p₂ : ℂ))]]
```

Im Beweisskript sichtbar: `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen); `ext` (reduziert Gleichheit auf komponentenweise Gleichheit); `ring` (normalisiert Polynomidentitäten); `field_simp` (beseitigt Nenner unter den erforderlichen Nichtnullbedingungen); `ring_nf` (normalisiert Polynomterme); `rw` (schreibt mit angegebenen Gleichheiten um).

### `conj_I_alpha_subtracts_two_beta` · theorem

[Original, Zeile 41](../../eigen/riemann/math-verify/Mathverify/HminusFull.lean#L41). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem conj_I_alpha_subtracts_two_beta (η β : ℝ) :
    conj (Complex.I * ((η : ℂ) + Complex.I * (β : ℂ))) =
      -(Complex.I * ((η : ℂ) + Complex.I * (β : ℂ))) - 2 * (β : ℂ)
```

Im Beweisskript sichtbar: `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen); `ring` (normalisiert Polynomidentitäten).

## Methodengrenze

Quelltextindex, kein Lean-Parser: Bindungen aus dem Modulkontext, Makros, generierte und mehrzeilig ungewöhnlich formatierte Deklarationen können vom Index abweichen. Die Originaldatei bleibt maßgeblich; die Taktikliste ist kein formaler Abhängigkeitsbeweis.
