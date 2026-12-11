# SegmentationControls.lean

- Quelle: [eigen/ssz/ergaenzungen/traversal-segmente/d78129b673a9/SegmentationControls.lean](../../eigen/ssz/ergaenzungen/traversal-segmente/d78129b673a9/SegmentationControls.lean)
- Herkunft im Arbeitsbestand: `physics/master-research.rn14LQaH/m8/segments/SegmentationControls.lean`; Zuordnung: SSZ-Ergänzung: traversal-segmente.
- SHA-256: `d78129b673a9bc10193cbda628cd49b90128795fe29e1e06435a859db4dfcec8`; Arbeitsstand (mtime, UTC): `2026-11-24T16:24:33.316188+00:00`.
- Git-Metadaten für die exakten Bytes: kein identischer Git-Blob mit Datierung in der geprüften Pfadhistorie belegt.
- Autoren und Lizenz: [Rollen und Grenzen](../../AUTHORS.md), [Lizenz nach Bereich](../LIZENZEN.md); keine Einzelurheberschaft aus Dateidatum abgeleitet.
- Importzeilen: `SSZSegmentationMeasure`, `Mathlib.Analysis.Convex.SpecificFunctions.Basic`
- Namespace-Zeilen: `SegmentationControls`

## Prüfstatus dieser Fassung

Die Zuordnung gilt für bytegleichen Quelltext im unten genannten Laufkontext, nicht automatisch für einen abweichenden Importgraphen.

| Lauf | Status | Geprüfte Quellstelle | Beleg |
|---|---|---|---|
| Strichter Replay 10.12. | `STRICT_FULL`; 4 Theorem-Einträge | [`SegmentationControls`](../../eigen/ssz/ergaenzungen/traversal-segmente/d78129b673a9/SegmentationControls.lean) | [Quittung](../../forschung/belege/quittung.json) · [Rohlog](../../forschung/belege/replay-20261211/logs/SSZ-Traversalsegmente__SegmentationControls.compile.log) · [Theorem-Typen](../../forschung/belege/replay-20261211/typen/SSZ-Traversalsegmente__SegmentationControls.json) |

## Fachliche Einordnung

Die Originalsignaturen und Beweisskripte dieser SSZ-Fassung stehen unten; siehe die [SSZ-Leseführung nach Forschungsstrang](../SSZ.md). Ein Vergleich mit einem byteverschiedenen Stand darf gemeinsame Satznamen nicht als Gleichheitsbeleg benutzen.

## Einzelaussagen

### `geo_lt_lin` · theorem

[Original, Zeile 10](../../eigen/ssz/ergaenzungen/traversal-segmente/d78129b673a9/SegmentationControls.lean#L10). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem geo_lt_lin {a b t : ℝ} (ha : 0 < a) (hab : a < b) (ht : 0 < t) (ht' : t < 1) :
    geo a b t < lin a b t
```

Im Beweisskript sichtbar: `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen); `ring` (normalisiert Polynomidentitäten); `rwa` (schreibt um und benutzt eine passende Annahme).

### `first_moment_strict` · theorem

[Original, Zeile 21](../../eigen/ssz/ergaenzungen/traversal-segmente/d78129b673a9/SegmentationControls.lean#L21). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem first_moment_strict {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    (∫ t in (0:ℝ)..1, geo a b t) < ∫ t in (0:ℝ)..1, lin a b t
```

Im Beweisskript sichtbar: `fun_prop` (beweist Eigenschaften zusammengesetzter Funktionen mittels registrierter Regeln); `intro` (führt Voraussetzungen oder gebundene Variablen ein); `rcases` (zerlegt eine Fall-, Existenz- oder Produktstruktur); `exact` (übergibt einen expliziten Beweisterm); `subst` (eliminiert eine Variable über eine Gleichheit); `ring` (normalisiert Polynomidentitäten); `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen); `norm_num` (wertet exakte Zahlenarithmetik und Vergleiche aus).

### `fixed_integrand_partition` · theorem

[Original, Zeile 38](../../eigen/ssz/ergaenzungen/traversal-segmente/d78129b673a9/SegmentationControls.lean#L38). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem fixed_integrand_partition {F : ℝ → ℝ} (hF : Continuous F) (grid : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ Finset.range n, ∫ r in grid i..grid (i+1), F r) = ∫ r in grid 0..grid n, F r
```

Kein beschriebener Taktiktreffer. Der exakte Term bzw. das weitere Skript steht an der Originalstelle.

### `<anonym:43>` · example

[Original, Zeile 43](../../eigen/ssz/ergaenzungen/traversal-segmente/d78129b673a9/SegmentationControls.lean#L43). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
example : (7:ℝ) * midpoint (fun _ => 1) 1 = 7 ∧
    geo 3 12 (node 1 0) < lin 3 12 (node 1 0)
```

Im Beweisskript sichtbar: `decide` (wertet eine entscheidbare Proposition aus); `apply` (reduziert das Ziel auf die Prämissen eines Beweisterms); `norm_num` (wertet exakte Zahlenarithmetik und Vergleiche aus).

## Methodengrenze

Quelltextindex, kein Lean-Parser: Bindungen aus dem Modulkontext, Makros, generierte und mehrzeilig ungewöhnlich formatierte Deklarationen können vom Index abweichen. Die Originaldatei bleibt maßgeblich; die Taktikliste ist kein formaler Abhängigkeitsbeweis.
