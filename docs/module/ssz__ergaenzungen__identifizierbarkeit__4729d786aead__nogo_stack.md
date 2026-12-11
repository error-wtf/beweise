# nogo_stack.lean

- Quelle: [eigen/ssz/ergaenzungen/identifizierbarkeit/4729d786aead/nogo_stack.lean](../../eigen/ssz/ergaenzungen/identifizierbarkeit/4729d786aead/nogo_stack.lean)
- Herkunft im Arbeitsbestand: `physics/SSZ_DN_LEAN_CLOSURE_V1/nogo_stack.lean`; Zuordnung: SSZ-Ergänzung: identifizierbarkeit.
- SHA-256: `4729d786aead08dee6d2bc0bab0fe36649c73e6ce3feeeeffdee86cfa978174f`; Arbeitsstand (mtime, UTC): `2026-10-13T01:12:43.944485+00:00`.
- Git-Metadaten für die exakten Bytes: kein identischer Git-Blob mit Datierung in der geprüften Pfadhistorie belegt.
- Autoren und Lizenz: [Rollen und Grenzen](../../AUTHORS.md), [Lizenz nach Bereich](../LIZENZEN.md); keine Einzelurheberschaft aus Dateidatum abgeleitet.
- Importzeilen: `dn_closure`, `rank2_main`
- Namespace-Zeilen: keine expliziten Treffer.

## Prüfstatus dieser Fassung

Die Zuordnung gilt für bytegleichen Quelltext im unten genannten Laufkontext, nicht automatisch für einen abweichenden Importgraphen.

| Lauf | Status | Geprüfte Quellstelle | Beleg |
|---|---|---|---|
| Strichter Replay 10.12. | `VORLAGE_GEPRUEFT` | [`nogo_stack`](../../eigen/ssz/ergaenzungen/identifizierbarkeit/4729d786aead/nogo_stack.lean) | [Quittung](../../forschung/belege/quittung.json) |

## Fachliche Einordnung

D-only-Kanäle faktorisieren durch dieselbe Größe. Zwei Zeilen sind proportional; beliebig viele Kanäle können identische u-Werte nicht unterscheiden.

## Einzelaussagen

### `fderiv_uChannel` · theorem

[Original, Zeile 31](../../eigen/ssz/ergaenzungen/identifizierbarkeit/4729d786aead/nogo_stack.lean#L31). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem fderiv_uChannel (rs φ : ℝ) :
    HasFDerivAt (fun p : ℝ × ℝ => p.2 * p.1) (prodCovector rs φ) (rs, φ)
```

Kein beschriebener Taktiktreffer. Der exakte Term bzw. das weitere Skript steht an der Originalstelle.

### `fderiv_gofu` · theorem

[Original, Zeile 36](../../eigen/ssz/ergaenzungen/identifizierbarkeit/4729d786aead/nogo_stack.lean#L36). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem fderiv_gofu (g : ℝ → ℝ) (dg : ℝ) (rs φ : ℝ)
    (hg : HasDerivAt g dg (φ * rs)) :
    HasFDerivAt (fun p : ℝ × ℝ => g (p.2 * p.1))
      (dg • prodCovector rs φ) (rs, φ)
```

Im Beweisskript sichtbar: `ext` (reduziert Gleichheit auf komponentenweise Gleichheit); `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen); `ring` (normalisiert Polynomidentitäten); `exact` (übergibt einen expliziten Beweisterm).

### `donly_undistinguishable` · theorem

[Original, Zeile 55](../../eigen/ssz/ergaenzungen/identifizierbarkeit/4729d786aead/nogo_stack.lean#L55). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem donly_undistinguishable (fs : ℕ → (ℝ → ℝ)) (rs rs' φ : ℝ)
    (hrs : rs ≠ 0) (hrs' : rs' ≠ 0)
    (hu : φ * rs = φ * rs') :
    ∀ n : ℕ,
      (List.range n).map (fun i => fs i (φ * rs))
        = (List.range n).map (fun i => fs i (φ * rs'))
```

Im Beweisskript sichtbar: `intro` (führt Voraussetzungen oder gebundene Variablen ein); `rw` (schreibt mit angegebenen Gleichheiten um).

### `donly_row_shape` · theorem

[Original, Zeile 69](../../eigen/ssz/ergaenzungen/identifizierbarkeit/4729d786aead/nogo_stack.lean#L69). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem donly_row_shape (g : ℝ → ℝ) (dgu : ℝ) (rs φ : ℝ)
    (hg : HasDerivAt g dgu (φ * rs)) :
    HasFDerivAt (fun p : ℝ × ℝ => g (p.2 * p.1)) (dgu • prodCovector rs φ) (rs, φ)
```

Im Beweisskript sichtbar: `ext` (reduziert Gleichheit auf komponentenweise Gleichheit); `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen); `ring` (normalisiert Polynomidentitäten); `exact` (übergibt einen expliziten Beweisterm).

### `nogo_twoChannel_proportional` · theorem

[Original, Zeile 86](../../eigen/ssz/ergaenzungen/identifizierbarkeit/4729d786aead/nogo_stack.lean#L86). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem nogo_twoChannel_proportional (g1 g2 : ℝ → ℝ) (rs φ : ℝ)
    (hg1 : HasDerivAt g1 d1 (φ * rs)) (hg2 : HasDerivAt g2 d2 (φ * rs))
    (hd1 : d1 ≠ 0) (hd2 : d2 ≠ 0) :
    ∃ lam : ℝ, ∀ v : ℝ × ℝ,
      (d2 • prodCovector rs φ) v = lam • ((d1 • prodCovector rs φ) v)
```

Im Beweisskript sichtbar: `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen); `field_simp` (beseitigt Nenner unter den erforderlichen Nichtnullbedingungen).

## Methodengrenze

Quelltextindex, kein Lean-Parser: Bindungen aus dem Modulkontext, Makros, generierte und mehrzeilig ungewöhnlich formatierte Deklarationen können vom Index abweichen. Die Originaldatei bleibt maßgeblich; die Taktikliste ist kein formaler Abhängigkeitsbeweis.
