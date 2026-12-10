# RhReduction.lean

- Quelle: [eigen/riemann/lean-bridge/RhReduction.lean](../../eigen/riemann/lean-bridge/RhReduction.lean)
- Herkunft im Arbeitsbestand: `physics/clones/Riemann-Zeta-Zero-Finding-Suite/docs/LEAN_BRIDGE/RhReduction.lean`; Zuordnung: RH: Brücke zum Forschungsrepo.
- SHA-256: `4e177fc123605486cc3c951d671ecaa0325d362d08410d7f392c0196a7af952d`; Arbeitsstand (mtime, UTC): `2026-11-23T13:59:01+00:00`.
- Git-Metadaten für die exakten Bytes: `7855e2da9832ad62e7fc97b19a76ba3bc0cd8faa`; `root` am `2026-11-23T15:00:39+01:00`.
- Autoren und Lizenz: [Rollen und Grenzen](../../AUTHORS.md), [Lizenz nach Bereich](../LIZENZEN.md); keine Einzelurheberschaft aus Dateidatum abgeleitet.
- Importzeilen: `Mathlib`
- Namespace-Zeilen: keine expliziten Treffer.
- [Quellblob am identischen Git-Commit](https://github.com/error-wtf/Riemann-Zeta-Zero-Finding-Suite/blob/7855e2da9832ad62e7fc97b19a76ba3bc0cd8faa/docs/LEAN_BRIDGE/RhReduction.lean)

## Prüfstatus dieser Fassung

Die Zuordnung gilt für bytegleichen Quelltext im unten genannten Laufkontext, nicht automatisch für einen abweichenden Importgraphen.

| Lauf | Status | Geprüfte Quellstelle | Beleg |
|---|---|---|---|
| Strichter Replay 10.12. | `STRICT_FULL`; 6 Theorem-Einträge | [`Mathverify.RhReduction`](../../projekte/mathverify/Mathverify/RhReduction.lean) | [Quittung](../../forschung/belege/quittung.json) · [Rohlog](../../forschung/belege/replay-20261210/logs/Mathverify__Mathverify_RhReduction.compile.log) · [Theorem-Typen](../../forschung/belege/replay-20261210/typen/Mathverify__Mathverify_RhReduction.json) |
| Mathverify-Replay 03.12. | `BUILT_AND_AUDITED`; 6 Theorem-Einträge | [`Mathverify.RhReduction`](../../projekte/mathverify/Mathverify/RhReduction.lean) | [Quittung](../../evidence/mathverify-20261203/receipt.json) · [Rohlog](../../evidence/mathverify-20261203/logs/Mathverify.RhReduction.build.log) · [Theorem-Typen](../../evidence/mathverify-20261203/declarations/Mathverify.RhReduction.json) |

## Fachliche Einordnung

Verwendet die Zeta-Funktionalgleichung, um das Problem auf rechtsseitige Nullstellen zu reduzieren. Die Prämisse dieser Reduktion ist die offen zu liefernde Nichtverschwindung.

## Einzelaussagen

### `prefactor_one_sub_ne_zero` · theorem

[Original, Zeile 24](../../eigen/riemann/lean-bridge/RhReduction.lean#L24). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem prefactor_one_sub_ne_zero {s : ℂ} (hlt : s.re < 1 / 2) (hs0 : s ≠ 0)
    (hneg : ∀ n : ℕ, s ≠ -(n : ℂ)) :
    (2 : ℂ) * (2 * (Real.pi : ℂ)) ^ (-(1 - s)) * Complex.Gamma (1 - s)
      * Complex.cos ((Real.pi : ℂ) * (1 - s) / 2) ≠ 0
```

Im Beweisskript sichtbar: `exact_mod_cast` (transportiert einen Beweis über passende Zahltyp-Coercions); `rw` (schreibt mit angegebenen Gleichheiten um); `linarith` (verknüpft lineare Gleichungen/Ungleichungen); `rcases` (zerlegt eine Fall-, Existenz- oder Produktstruktur); `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen); `omega` (entscheidet ausgewählte lineare Ganzzahlarithmetik); `exact` (übergibt einen expliziten Beweisterm); `ring` (normalisiert Polynomidentitäten).

### `rh_from_right_nonvanishing` · theorem

[Original, Zeile 59](../../eigen/riemann/lean-bridge/RhReduction.lean#L59). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem rh_from_right_nonvanishing
    (h : ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → riemannZeta s ≠ 0)
    (s : ℂ) (hs : riemannZeta s = 0) (hs1 : s ≠ 1) : CritOrTrivial s
```

Im Beweisskript sichtbar: `rcases` (zerlegt eine Fall-, Existenz- oder Produktstruktur); `exact` (übergibt einen expliziten Beweisterm); `rfl` (nutzt definitorische Gleichheit); `rw` (schreibt mit angegebenen Gleichheiten um); `norm_num` (wertet exakte Zahlenarithmetik und Vergleiche aus); `intro` (führt Voraussetzungen oder gebundene Variablen ein); `linarith` (verknüpft lineare Gleichungen/Ungleichungen); `ring` (normalisiert Polynomidentitäten).

## Methodengrenze

Quelltextindex, kein Lean-Parser: Bindungen aus dem Modulkontext, Makros, generierte und mehrzeilig ungewöhnlich formatierte Deklarationen können vom Index abweichen. Die Originaldatei bleibt maßgeblich; die Taktikliste ist kein formaler Abhängigkeitsbeweis.
