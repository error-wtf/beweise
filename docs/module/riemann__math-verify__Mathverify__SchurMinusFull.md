# SchurMinusFull.lean

- Quelle: [eigen/riemann/math-verify/Mathverify/SchurMinusFull.lean](../../eigen/riemann/math-verify/Mathverify/SchurMinusFull.lean)
- Herkunft im Arbeitsbestand: `math-verify/Mathverify/SchurMinusFull.lean`; Zuordnung: math-verify: Arbeitsbestand.
- SHA-256: `692074b482f0e4ba5044f7bc5ea9508bd71062aeb9b5f40d27ca730620208733`; Arbeitsstand (mtime, UTC): `2026-11-23T22:40:20+00:00`.
- Git-Metadaten für die exakten Bytes: kein identischer Git-Blob mit Datierung in der geprüften Pfadhistorie belegt.
- Autoren und Lizenz: [Rollen und Grenzen](../../AUTHORS.md), [Lizenz nach Bereich](../LIZENZEN.md); keine Einzelurheberschaft aus Dateidatum abgeleitet.
- Importzeilen: `Mathlib`
- Namespace-Zeilen: keine expliziten Treffer.

## Prüfstatus dieser Fassung

Die Zuordnung gilt für bytegleichen Quelltext im unten genannten Laufkontext, nicht automatisch für einen abweichenden Importgraphen.

| Lauf | Status | Geprüfte Quellstelle | Beleg |
|---|---|---|---|
| Strichter Replay 10.12. | `STRICT_FULL`; 10 Theorem-Einträge | [`Mathverify.SchurMinusFull`](../../projekte/mathverify/Mathverify/SchurMinusFull.lean) | [Quittung](../../forschung/belege/quittung.json) · [Rohlog](../../forschung/belege/replay-20261210/logs/Mathverify__Mathverify_SchurMinusFull.compile.log) · [Theorem-Typen](../../forschung/belege/replay-20261210/typen/Mathverify__Mathverify_SchurMinusFull.json) |
| Mathverify-Replay 03.12. | `BUILT_AND_AUDITED`; 10 Theorem-Einträge | [`Mathverify.SchurMinusFull`](../../projekte/mathverify/Mathverify/SchurMinusFull.lean) | [Quittung](../../evidence/mathverify-20261203/receipt.json) · [Rohlog](../../evidence/mathverify-20261203/logs/Mathverify.SchurMinusFull.build.log) · [Theorem-Typen](../../evidence/mathverify-20261203/declarations/Mathverify.SchurMinusFull.json) |

## Fachliche Einordnung

Beweist divisonsfrei den Schur-Zähler und trennt die Differenz T−2β gegenüber T−4β explizit ab. Ersetzt keinen Positivitätsnachweis für den konkreten Zähler im gesamten Gebiet.

## Einzelaussagen

### `schur_cross_mul` · theorem

[Original, Zeile 11](../../eigen/riemann/math-verify/Mathverify/SchurMinusFull.lean#L11). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem schur_cross_mul (q : ℝ) (kk : ℝ) :
    ((q : ℂ) * Complex.I * (kk : ℂ)) * (-(q : ℂ) * Complex.I * (kk : ℂ)) =
      (q : ℂ) * (q : ℂ) * (kk : ℂ) * (kk : ℂ)
```

Im Beweisskript sichtbar: `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen); `ring_nf` (normalisiert Polynomterme); `ring` (normalisiert Polynomidentitäten).

### `schur_hminus_g_form` · theorem

[Original, Zeile 20](../../eigen/riemann/math-verify/Mathverify/SchurMinusFull.lean#L20). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem schur_hminus_g_form (p p₂ r β kk kk' : ℝ) (hβ : 0 < β) (hp₂ : p₂ ≠ 0) :
    (2 * β) * (((1 + kk) * ((2 * p * p₂ - r) / p₂ - 4 * β) + kk') / p₂)
      - kk * kk
    = (2 * β) * (((1 + kk) * ((2 * p * p₂ - r) / p₂ - 4 * β) + kk'
        - p₂ * kk * kk / (2 * β)) / p₂)
```

Im Beweisskript sichtbar: `field_simp` (beseitigt Nenner unter den erforderlichen Nichtnullbedingungen).

### `schur_phantom_gap` · theorem

[Original, Zeile 30](../../eigen/riemann/math-verify/Mathverify/SchurMinusFull.lean#L30). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem schur_phantom_gap (x β kk : ℝ) :
    (1 + kk) * (x - 2 * β) - (1 + kk) * (x - 4 * β) = 2 * β * (1 + kk)
```

Im Beweisskript sichtbar: `ring` (normalisiert Polynomidentitäten).

## Methodengrenze

Quelltextindex, kein Lean-Parser: Bindungen aus dem Modulkontext, Makros, generierte und mehrzeilig ungewöhnlich formatierte Deklarationen können vom Index abweichen. Die Originaldatei bleibt maßgeblich; die Taktikliste ist kein formaler Abhängigkeitsbeweis.
