# RegularityGlue.lean

- Quelle: [eigen/ssz/ergaenzungen/portal-v2/RegularityGlue.lean](../../eigen/ssz/ergaenzungen/portal-v2/RegularityGlue.lean)
- Herkunft im Arbeitsbestand: `physics/sszformal-portal-v2._bmle5v9/ssz-replay/RegularityGlue.lean`; Zuordnung: SSZ-Ergänzung: portal-v2.
- SHA-256: `0ea6fc1a5d16656cae1d5ee2aaef92adf11c5b89dd95af4533a2e6a1cdec22b1`; Arbeitsstand (mtime, UTC): `2026-11-24T12:34:37.326823+00:00`.
- Git-Metadaten für die exakten Bytes: kein identischer Git-Blob mit Datierung in der geprüften Pfadhistorie belegt.
- Autoren und Lizenz: [Rollen und Grenzen](../../AUTHORS.md), [Lizenz nach Bereich](../LIZENZEN.md); keine Einzelurheberschaft aus Dateidatum abgeleitet.
- Importzeilen: `Mathlib`
- Namespace-Zeilen: `RegularityGlue`

## Prüfstatus dieser Fassung

Die Zuordnung gilt für bytegleichen Quelltext im unten genannten Laufkontext, nicht automatisch für einen abweichenden Importgraphen.

| Lauf | Status | Geprüfte Quellstelle | Beleg |
|---|---|---|---|
| Strichter Replay 10.12. | `STRICT_FULL`; 7 Theorem-Einträge | [`RegularityGlue`](../../eigen/ssz/ergaenzungen/portal-v2/RegularityGlue.lean) | [Quittung](../../forschung/belege/quittung.json) · [Rohlog](../../forschung/belege/replay-20261210/logs/SSZ-Portal__RegularityGlue.compile.log) · [Theorem-Typen](../../forschung/belege/replay-20261210/typen/SSZ-Portal__RegularityGlue.json) |
| SSZ-Portal-V2-Replay | `SSZ_BUILD_WITH_QUERIES`; 2 Axiomabfragen | [`RegularityGlue`](../../eigen/ssz/ergaenzungen/portal-v2/RegularityGlue.lean) | [Quittung](../../evidence/ssz-portal-v2/receipt.json) · [Rohlog](../../evidence/ssz-portal-v2/logs/RegularityGlue.log) |

Benannte transitive Axiome im SSZ-Portal-V2-Replay (kein Ersatz für die Signaturprüfung):

- `RegularityGlue.c2_from_derivatives`: `propext`, `Classical.choice`, `Quot.sound`.
- `RegularityGlue.paste_deriv`: `propext`, `Classical.choice`, `Quot.sound`.

## Fachliche Einordnung

Verklebt die Ableitungen links und rechts am Grenzpunkt und liefert die C²-Folgerung aus einer stetigen zweiten Ableitung auf offener Domäne. Allgemeiner Klebeschritt, noch ohne SSZ-Physikannahmen.

## Einzelaussagen

### `paste_deriv` · theorem

[Original, Zeile 8](../../eigen/ssz/ergaenzungen/portal-v2/RegularityGlue.lean#L8). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem paste_deriv {a x : ℝ} {f g : ℝ → ℝ} {fp gp : ℝ}
    (hv : f a = g a) (hf : x ≤ a → HasDerivAt f fp x)
    (hg : a ≤ x → HasDerivAt g gp x) (hp : x = a → fp = gp) :
    HasDerivAt (paste a f g) (if x < a then fp else gp) x
```

Im Beweisskript sichtbar: `rcases` (zerlegt eine Fall-, Existenz- oder Produktstruktur); `rfl` (nutzt definitorische Gleichheit); `filter_upwards` (kombiniert eventuale Aussagen im selben Filter); `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen); `simpa` (vereinfacht Ziel und Zeugen bzw. Annahmen vor dem Abgleich); `rw` (schreibt mit angegebenen Gleichheiten um); `ext` (reduziert Gleichheit auf komponentenweise Gleichheit); `exact` (übergibt einen expliziten Beweisterm).

### `c2_from_derivatives` · theorem

[Original, Zeile 39](../../eigen/ssz/ergaenzungen/portal-v2/RegularityGlue.lean#L39). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem c2_from_derivatives {s : Set ℝ} (ho : IsOpen s) {f p q : ℝ → ℝ}
    (hf : ∀ x ∈ s, HasDerivAt f (p x) x) (hp : ∀ x ∈ s, HasDerivAt p (q x) x)
    (hq : ContinuousOn q s) : ContDiffOn ℝ 2 f s
```

Im Beweisskript sichtbar: `rw` (schreibt mit angegebenen Gleichheiten um); `rfl` (nutzt definitorische Gleichheit); `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen); `exact` (übergibt einen expliziten Beweisterm); `norm_num` (wertet exakte Zahlenarithmetik und Vergleiche aus).

## Methodengrenze

Quelltextindex, kein Lean-Parser: Bindungen aus dem Modulkontext, Makros, generierte und mehrzeilig ungewöhnlich formatierte Deklarationen können vom Index abweichen. Die Originaldatei bleibt maßgeblich; die Taktikliste ist kein formaler Abhängigkeitsbeweis.
