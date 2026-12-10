# SszFinal2.lean

- Quelle: [eigen/ssz/nachtraege/NACHTRAG_SAGNAC_E067_20261124/historie/weitere_lean_originale/SszFinal2.lean](../../eigen/ssz/nachtraege/NACHTRAG_SAGNAC_E067_20261124/historie/weitere_lean_originale/SszFinal2.lean)
- Herkunft im Arbeitsbestand: `physics/SSZ_THEORIEENTWICKLUNG_20261115/NACHTRAG_SAGNAC_E067_20261124/historie/weitere_lean_originale/SszFinal2.lean`; Zuordnung: SSZ-Theorieentwicklung: datierter Nachtrag.
- SHA-256: `26336c4d93909015119e1e6e1dab2848460983ff5c1bd6a08fc4c0a6bc0e7dd5`; Arbeitsstand (mtime, UTC): `2026-11-24T05:51:11+00:00`.
- Git-Metadaten für die exakten Bytes: kein identischer Git-Blob mit Datierung in der geprüften Pfadhistorie belegt.
- Autoren und Lizenz: [Rollen und Grenzen](../../AUTHORS.md), [Lizenz nach Bereich](../LIZENZEN.md); keine Einzelurheberschaft aus Dateidatum abgeleitet.
- Importzeilen: `Mathlib`
- Namespace-Zeilen: `SszFinal2`

## Prüfstatus dieser Fassung

Die Zuordnung gilt für bytegleichen Quelltext im unten genannten Laufkontext, nicht automatisch für einen abweichenden Importgraphen.

| Lauf | Status | Geprüfte Quellstelle | Beleg |
|---|---|---|---|
| Strichter Replay 10.12. | `STRICT_FULL`; 6 Theorem-Einträge | [`Mathverify.SszFinal2`](../../projekte/mathverify/Mathverify/SszFinal2.lean) | [Quittung](../../forschung/belege/quittung.json) · [Rohlog](../../forschung/belege/replay-20261210/logs/Mathverify__Mathverify_SszFinal2.compile.log) · [Theorem-Typen](../../forschung/belege/replay-20261210/typen/Mathverify__Mathverify_SszFinal2.json) |
| Mathverify-Replay 03.12. | `BUILT_AND_AUDITED`; 6 Theorem-Einträge | [`Mathverify.SszFinal2`](../../projekte/mathverify/Mathverify/SszFinal2.lean) | [Quittung](../../evidence/mathverify-20261203/receipt.json) · [Rohlog](../../evidence/mathverify-20261203/logs/Mathverify.SszFinal2.build.log) · [Theorem-Typen](../../evidence/mathverify-20261203/declarations/Mathverify.SszFinal2.json) |

## Fachliche Einordnung

Dokumentiert Coin-Norm, Gegenfälle bei skalaren Updates und unterscheidbare zulässige Profile. Ein Gegenbeispiel zur Eindeutigkeit ist kein Beweis, welches Profil die Natur auswählt.

## Einzelaussagen

### `coin_norm_preserving` · theorem

[Original, Zeile 23](../../eigen/ssz/nachtraege/NACHTRAG_SAGNAC_E067_20261124/historie/weitere_lean_originale/SszFinal2.lean#L23). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem coin_norm_preserving (c s p q : ℂ)
    (h1 : c * star c + s * star s = 1)
    (h2 : c * star s + s * star c = 0) :
    (c * p + s * q) * (star c * star p + star s * star q)
      + (s * p + c * q) * (star s * star p + star c * star q)
      = p * star p + q * star q
```

Im Beweisskript sichtbar: `ring` (normalisiert Polynomidentitäten); `rw` (schreibt mit angegebenen Gleichheiten um).

### `generic_norm_double` · theorem

[Original, Zeile 42](../../eigen/ssz/nachtraege/NACHTRAG_SAGNAC_E067_20261124/historie/weitere_lean_originale/SszFinal2.lean#L42). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem generic_norm_double (t : ℝ) (h2 : t * t = 2) (ht : t ≠ 0) :
    (1/t + 1/t) * (1/t + 1/t) = 2
```

Im Beweisskript sichtbar: `field_simp` (beseitigt Nenner unter den erforderlichen Nichtnullbedingungen); `norm_num` (wertet exakte Zahlenarithmetik und Vergleiche aus); `rw` (schreibt mit angegebenen Gleichheiten um); `ring` (normalisiert Polynomidentitäten).

### `sqrt2_cell_doubles_normsq` · theorem

[Original, Zeile 50](../../eigen/ssz/nachtraege/NACHTRAG_SAGNAC_E067_20261124/historie/weitere_lean_originale/SszFinal2.lean#L50). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem sqrt2_cell_doubles_normsq :
    (1/Real.sqrt 2 + 1/Real.sqrt 2) * (1/Real.sqrt 2 + 1/Real.sqrt 2) = 2
```

Im Beweisskript sichtbar: `rw` (schreibt mit angegebenen Gleichheiten um); `exact` (übergibt einen expliziten Beweisterm); `norm_num` (wertet exakte Zahlenarithmetik und Vergleiche aus).

### `scalar_two_neighbor_doubles_normsq` · theorem

[Original, Zeile 56](../../eigen/ssz/nachtraege/NACHTRAG_SAGNAC_E067_20261124/historie/weitere_lean_originale/SszFinal2.lean#L56). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem scalar_two_neighbor_doubles_normsq (u a : ℝ) (hu : u = 1/Real.sqrt 2) (ha : a = 1/Real.sqrt 2) :
    (u + a) * (u + a) + (u + a) * (u + a) = 2 * ((1:ℝ) + 1)
```

Im Beweisskript sichtbar: `rw` (schreibt mit angegebenen Gleichheiten um); `norm_num` (wertet exakte Zahlenarithmetik und Vergleiche aus).

### `F1_ne_F2_at_one` · theorem

[Original, Zeile 65](../../eigen/ssz/nachtraege/NACHTRAG_SAGNAC_E067_20261124/historie/weitere_lean_originale/SszFinal2.lean#L65). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem F1_ne_F2_at_one : (1:ℝ) + 1/10 ≠ 1/(1 + 1/10)
```

Im Beweisskript sichtbar: `norm_num` (wertet exakte Zahlenarithmetik und Vergleiche aus).

### `two_admissible_distinct_F` · theorem

[Original, Zeile 68](../../eigen/ssz/nachtraege/NACHTRAG_SAGNAC_E067_20261124/historie/weitere_lean_originale/SszFinal2.lean#L68). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem two_admissible_distinct_F :
    ∃ F₁ F₂ : ℝ → ℝ, (∀ ζ : ℝ, 0 ≤ ζ → F₁ ζ > 0 ∧ F₂ ζ > 0)
      ∧ F₁ 0 = 1 ∧ F₂ 0 = 1 ∧ F₁ 1 ≠ F₂ 1
```

Im Beweisskript sichtbar: `intro` (führt Voraussetzungen oder gebundene Variablen ein); `norm_num` (wertet exakte Zahlenarithmetik und Vergleiche aus); `constructor` (zerlegt das Ziel über seine Konstruktoren); `linarith` (verknüpft lineare Gleichungen/Ungleichungen); `exact` (übergibt einen expliziten Beweisterm).

## Methodengrenze

Quelltextindex, kein Lean-Parser: Bindungen aus dem Modulkontext, Makros, generierte und mehrzeilig ungewöhnlich formatierte Deklarationen können vom Index abweichen. Die Originaldatei bleibt maßgeblich; die Taktikliste ist kein formaler Abhängigkeitsbeweis.
