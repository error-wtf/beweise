# SSZCanonicalRegularity.lean

- Quelle: [eigen/ssz/ergaenzungen/portal-v2/SSZCanonicalRegularity.lean](../../eigen/ssz/ergaenzungen/portal-v2/SSZCanonicalRegularity.lean)
- Herkunft im Arbeitsbestand: `physics/sszformal-portal-v2._bmle5v9/ssz-replay/SSZCanonicalRegularity.lean`; Zuordnung: SSZ-Ergänzung: portal-v2.
- SHA-256: `57c81533b69afb813a5e50db1f55fb1798d601c530949793fb9d866fb771de4d`; Arbeitsstand (mtime, UTC): `2026-11-24T12:36:33.137518+00:00`.
- Git-Metadaten für die exakten Bytes: kein identischer Git-Blob mit Datierung in der geprüften Pfadhistorie belegt.
- Autoren und Lizenz: [Rollen und Grenzen](../../AUTHORS.md), [Lizenz nach Bereich](../LIZENZEN.md); keine Einzelurheberschaft aus Dateidatum abgeleitet.
- Importzeilen: `RegularityGlue`, `CanonicalJets`
- Namespace-Zeilen: `SSZCanonicalRegularity`

## Prüfstatus dieser Fassung

Die Zuordnung gilt für bytegleichen Quelltext im unten genannten Laufkontext, nicht automatisch für einen abweichenden Importgraphen.

| Lauf | Status | Geprüfte Quellstelle | Beleg |
|---|---|---|---|
| Strichter Replay 10.12. | `STRICT_FULL`; 9 Theorem-Einträge | [`SSZCanonicalRegularity`](../../eigen/ssz/ergaenzungen/portal-v2/SSZCanonicalRegularity.lean) | [Quittung](../../forschung/belege/quittung.json) · [Rohlog](../../forschung/belege/replay-20261211/logs/SSZ-Portal__SSZCanonicalRegularity.compile.log) · [Theorem-Typen](../../forschung/belege/replay-20261211/typen/SSZ-Portal__SSZCanonicalRegularity.json) |
| SSZ-Portal-V2-Replay | `SSZ_BUILD_WITH_QUERIES`; 3 Axiomabfragen | [`SSZCanonicalRegularity`](../../eigen/ssz/ergaenzungen/portal-v2/SSZCanonicalRegularity.lean) | [Quittung](../../evidence/ssz-portal-v2/receipt.json) · [Rohlog](../../evidence/ssz-portal-v2/logs/SSZCanonicalRegularity.log) |

Benannte transitive Axiome im SSZ-Portal-V2-Replay (kein Ersatz für die Signaturprüfung):

- `SSZCanonicalRegularity.canonical_derivatives`: `propext`, `Classical.choice`, `Quot.sound`.
- `SSZCanonicalRegularity.canonical_xi_C2`: `propext`, `Classical.choice`, `Quot.sound`.
- `SSZCanonicalRegularity.stitch_eq_canonical`: `propext`, `Classical.choice`, `Quot.sound`.

## Fachliche Einordnung

Bindet die verklebte Funktion an die konkrete kanonische Definition und wendet den Klebeschritt zweimal an. Der C²-Satz gilt auf x>0 einschließlich beider Nähte; Zentrum und C³ sind nicht Gegenstand.

## Einzelaussagen

### `h01` · theorem

[Original, Zeile 10](../../eigen/ssz/ergaenzungen/portal-v2/SSZCanonicalRegularity.lean#L10). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
private theorem h01 : x0 < x1
```

Im Beweisskript sichtbar: `norm_num` (wertet exakte Zahlenarithmetik und Vergleiche aus).

### `stitch_eq_canonical` · theorem

[Original, Zeile 13](../../eigen/ssz/ergaenzungen/portal-v2/SSZCanonicalRegularity.lean#L13). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem stitch_eq_canonical : stitch strong bridge weak = xi
```

Im Beweisskript sichtbar: `by_cases` (führt eine Fallunterscheidung durch); `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen); `subst` (eliminiert eine Variable über eine Gleichheit).

### `stitch_d` · theorem

[Original, Zeile 25](../../eigen/ssz/ergaenzungen/portal-v2/SSZCanonicalRegularity.lean#L25). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
private theorem stitch_d {f g h fp gp hp : ℝ → ℝ}
    (hfg : f x0 = g x0) (hgh : g x1 = h x1)
    (hfp : fp x0 = gp x0) (hgp : gp x1 = hp x1)
    (df : ∀ x > 0, HasDerivAt f (fp x) x)
    (dg : ∀ x > 0, HasDerivAt g (gp x) x)
    (dh : ∀ x > 0, HasDerivAt h (hp x) x) (x : ℝ) (hx : 0 < x) :
    HasDerivAt (stitch f g h) (stitch fp gp hp x) x
```

Im Beweisskript sichtbar: `simpa` (vereinfacht Ziel und Zeugen bzw. Annahmen vor dem Abgleich); `exact` (übergibt einen expliziten Beweisterm); `subst` (eliminiert eine Variable über eine Gleichheit).

### `paste_c` · theorem

[Original, Zeile 38](../../eigen/ssz/ergaenzungen/portal-v2/SSZCanonicalRegularity.lean#L38). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
private theorem paste_c {a : ℝ} {f g : ℝ → ℝ} {s : Set ℝ}
    (he : f a = g a) (hf : ContinuousOn f s) (hg : ContinuousOn g s) :
    ContinuousOn (paste a f g) s
```

Im Beweisskript sichtbar: `apply` (reduziert das Ziel auf die Prämissen eines Beweisterms); `intro` (führt Voraussetzungen oder gebundene Variablen ein); `rw` (schreibt mit angegebenen Gleichheiten um); `simpa` (vereinfacht Ziel und Zeugen bzw. Annahmen vor dem Abgleich); `exact` (übergibt einen expliziten Beweisterm).

### `canonical_derivatives` · theorem

[Original, Zeile 49](../../eigen/ssz/ergaenzungen/portal-v2/SSZCanonicalRegularity.lean#L49). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem canonical_derivatives (x : ℝ) (hx : 0 < x) :
    HasDerivAt xi (stitch sp bp wp x) x ∧
    HasDerivAt (stitch sp bp wp) (stitch ss bs ws x) x
```

Im Beweisskript sichtbar: `rcases` (zerlegt eine Fall-, Existenz- oder Produktstruktur); `constructor` (zerlegt das Ziel über seine Konstruktoren); `rw` (schreibt mit angegebenen Gleichheiten um); `exact` (übergibt einen expliziten Beweisterm).

### `canonical_xi_C2` · theorem

[Original, Zeile 60](../../eigen/ssz/ergaenzungen/portal-v2/SSZCanonicalRegularity.lean#L60). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem canonical_xi_C2 : ContDiffOn ℝ 2 xi (Ioi 0)
```

Im Beweisskript sichtbar: `apply` (reduziert das Ziel auf die Prämissen eines Beweisterms); `rcases` (zerlegt eine Fall-, Existenz- oder Produktstruktur); `intro` (führt Voraussetzungen oder gebundene Variablen ein); `fun_prop` (beweist Eigenschaften zusammengesetzter Funktionen mittels registrierter Regeln); `positivity` (bestimmt Positivität oder Nichtnegativität aus passenden Teilinformationen); `norm_num` (wertet exakte Zahlenarithmetik und Vergleiche aus); `simpa` (vereinfacht Ziel und Zeugen bzw. Annahmen vor dem Abgleich); `exact` (übergibt einen expliziten Beweisterm).

## Methodengrenze

Quelltextindex, kein Lean-Parser: Bindungen aus dem Modulkontext, Makros, generierte und mehrzeilig ungewöhnlich formatierte Deklarationen können vom Index abweichen. Die Originaldatei bleibt maßgeblich; die Taktikliste ist kein formaler Abhängigkeitsbeweis.
