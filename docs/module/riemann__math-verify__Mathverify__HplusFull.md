# HplusFull.lean

- Quelle: [eigen/riemann/math-verify/Mathverify/HplusFull.lean](../../eigen/riemann/math-verify/Mathverify/HplusFull.lean)
- Herkunft im Arbeitsbestand: `math-verify/Mathverify/HplusFull.lean`; Zuordnung: math-verify: Arbeitsbestand.
- SHA-256: `8d3872d6eef1d8dc0914a82c197ed8f2169638ac800c134d38b8f73f95852b81`; Arbeitsstand (mtime, UTC): `2026-11-23T21:54:03+00:00`.
- Git-Metadaten für die exakten Bytes: kein identischer Git-Blob mit Datierung in der geprüften Pfadhistorie belegt.
- Autoren und Lizenz: [Rollen und Grenzen](../../AUTHORS.md), [Lizenz nach Bereich](../LIZENZEN.md); keine Einzelurheberschaft aus Dateidatum abgeleitet.
- Importzeilen: `Mathlib`
- Namespace-Zeilen: keine expliziten Treffer.

## Prüfstatus dieser Fassung

Die Zuordnung gilt für bytegleichen Quelltext im unten genannten Laufkontext, nicht automatisch für einen abweichenden Importgraphen.

| Lauf | Status | Geprüfte Quellstelle | Beleg |
|---|---|---|---|
| Strichter Replay 10.12. | `STRICT_FULL`; 11 Theorem-Einträge | [`Mathverify.HplusFull`](../../projekte/mathverify/Mathverify/HplusFull.lean) | [Quittung](../../forschung/belege/quittung.json) · [Rohlog](../../forschung/belege/replay-20261210/logs/Mathverify__Mathverify_HplusFull.compile.log) · [Theorem-Typen](../../forschung/belege/replay-20261210/typen/Mathverify__Mathverify_HplusFull.json) |
| Mathverify-Replay 03.12. | `BUILT_AND_AUDITED`; 11 Theorem-Einträge | [`Mathverify.HplusFull`](../../projekte/mathverify/Mathverify/HplusFull.lean) | [Quittung](../../evidence/mathverify-20261203/receipt.json) · [Rohlog](../../evidence/mathverify-20261203/logs/Mathverify.HplusFull.build.log) · [Theorem-Typen](../../evidence/mathverify-20261203/declarations/Mathverify.HplusFull.json) |

## Fachliche Einordnung

Zeigt, wie Konjugation von −iα den Beitrag 2β erzeugt, und bindet ihn an die volle H⁺-Matrixidentität. Nicht auf eine reelle α-Identifikation verkürzen.

## Einzelaussagen

### `conj_neg_I_alpha_adds_two_beta` · theorem

[Original, Zeile 23](../../eigen/riemann/math-verify/Mathverify/HplusFull.lean#L23). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem conj_neg_I_alpha_adds_two_beta (η β : ℝ) :
    conj (-(Complex.I * ((η : ℂ) + Complex.I * (β : ℂ)))) =
      Complex.I * ((η : ℂ) + Complex.I * (β : ℂ)) + 2 * (β : ℂ)
```

Im Beweisskript sichtbar: `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen); `ring` (normalisiert Polynomidentitäten).

### `conj_neg_I_alpha` · theorem

[Original, Zeile 34](../../eigen/riemann/math-verify/Mathverify/HplusFull.lean#L34). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem conj_neg_I_alpha (η β : ℝ) :
    conj (-(Complex.I * ((η : ℂ) + Complex.I * (β : ℂ)))) =
      (β : ℂ) + Complex.I * (η : ℂ)
```

Im Beweisskript sichtbar: `rw` (schreibt mit angegebenen Gleichheiten um); `ring_nf` (normalisiert Polynomterme); `ring` (normalisiert Polynomidentitäten).

### `Hplus_full` · theorem

[Original, Zeile 45](../../eigen/riemann/math-verify/Mathverify/HplusFull.lean#L45). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem Hplus_full (p p₂ r q β η : ℝ) (hp₂ : p₂ ≠ 0) :
    Matrix.of ![![-((2 * (p - β) * q : ℝ) : ℂ), (0 : ℂ)], ![0,
        ((2 * (p - β) * q : ℝ) : ℂ) / (p₂ : ℂ) - (q : ℂ) * (r : ℂ) / (p₂ : ℂ) ^ 2]]
      + (Matrix.of ![![-(p : ℂ), Complex.I], ![-Complex.I * (p₂ : ℂ),
          -Complex.I * ((η : ℂ) + Complex.I * (β : ℂ))]]).conjTranspose
        * Matrix.of ![![-(q : ℂ), 0], ![0, (q : ℂ) / (p₂ : ℂ)]]
      + Matrix.of ![![-(q : ℂ), 0], ![0, (q : ℂ) / (p₂ : ℂ)]]
        * Matrix.of ![![-(p : ℂ), Complex.I], ![-Complex.I * (p₂ : ℂ),
          -Complex.I * ((η : ℂ) + Complex.I * (β : ℂ))]]
    = Matrix.of ![![((2 * β * q : ℝ) : ℂ), 0], ![0,
        (q : ℂ) * (((2 * (p : ℂ) * (p₂ : ℂ) - (r : ℂ)) : ℂ) / (p₂ : ℂ) ^ 2)]]
```

Im Beweisskript sichtbar: `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen); `ext` (reduziert Gleichheit auf komponentenweise Gleichheit); `ring` (normalisiert Polynomidentitäten); `field_simp` (beseitigt Nenner unter den erforderlichen Nichtnullbedingungen); `ring_nf` (normalisiert Polynomterme); `rw` (schreibt mit angegebenen Gleichheiten um).

## Methodengrenze

Quelltextindex, kein Lean-Parser: Bindungen aus dem Modulkontext, Makros, generierte und mehrzeilig ungewöhnlich formatierte Deklarationen können vom Index abweichen. Die Originaldatei bleibt maßgeblich; die Taktikliste ist kein formaler Abhängigkeitsbeweis.
