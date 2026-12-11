# ConstraintElim.lean

- Quelle: [eigen/ssz/Mathverify/ConstraintElim.lean](../../eigen/ssz/Mathverify/ConstraintElim.lean)
- Herkunft im Arbeitsbestand: `math-verify/Mathverify/ConstraintElim.lean`; Zuordnung: math-verify: Arbeitsbestand.
- SHA-256: `0735abbe7b5b2ed16adc34935bb1619f384f8aca6580087d07501c56316da969`; Arbeitsstand (mtime, UTC): `2026-10-11T10:21:42+00:00`.
- Git-Metadaten für die exakten Bytes: `a534984d5760e8634169f5b1731db06a977d206d`; `error-wtf` am `2026-10-11T12:23:05+02:00`.
- Autoren und Lizenz: [Rollen und Grenzen](../../AUTHORS.md), [Lizenz nach Bereich](../LIZENZEN.md); keine Einzelurheberschaft aus Dateidatum abgeleitet.
- Importzeilen: `Mathverify.Sylvester3x3`
- Namespace-Zeilen: `ConstraintElim`

## Prüfstatus dieser Fassung

Die Zuordnung gilt für bytegleichen Quelltext im unten genannten Laufkontext, nicht automatisch für einen abweichenden Importgraphen.

| Lauf | Status | Geprüfte Quellstelle | Beleg |
|---|---|---|---|
| Strichter Replay 10.12. | `STRICT_FULL`; 3 Theorem-Einträge | [`Mathverify.ConstraintElim`](../../projekte/mathverify/Mathverify/ConstraintElim.lean) | [Quittung](../../forschung/belege/quittung.json) · [Rohlog](../../forschung/belege/replay-20261211/logs/Mathverify__Mathverify_ConstraintElim.compile.log) · [Theorem-Typen](../../forschung/belege/replay-20261211/typen/Mathverify__Mathverify_ConstraintElim.json) |
| Mathverify-Replay 03.12. | `BUILT_AND_AUDITED`; 3 Theorem-Einträge | [`Mathverify.ConstraintElim`](../../projekte/mathverify/Mathverify/ConstraintElim.lean) | [Quittung](../../evidence/mathverify-20261203/receipt.json) · [Rohlog](../../evidence/mathverify-20261203/logs/Mathverify.ConstraintElim.build.log) · [Theorem-Typen](../../evidence/mathverify-20261203/declarations/Mathverify.ConstraintElim.json) |

## Fachliche Einordnung

Charakterisiert, wann die Projektion unter den angegebenen Kopplungen tatsächlich unverändert ist. Das Schur-Modell benutzt konkrete Vorzeichenbedingungen und darf nicht als allgemeines Eliminierungsprinzip ohne Voraussetzungen gelesen werden.

## Einzelaussagen

### `projection_invariant_iff` · theorem

[Original, Zeile 37](../../eigen/ssz/Mathverify/ConstraintElim.lean#L37). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem projection_invariant_iff (a b c d e f : ℝ) :
    (∀ x y z, q3 a b c d e f x y z = q3 a b c d e f x 0 z) ↔ b = 0 ∧ c = 0 ∧ e = 0
```

Im Beweisskript sichtbar: `constructor` (zerlegt das Ziel über seine Konstruktoren); `intro` (führt Voraussetzungen oder gebundene Variablen ein); `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen); `linarith` (verknüpft lineare Gleichungen/Ungleichungen); `exact` (übergibt einen expliziten Beweisterm).

### `nonzero_dphi_diag_blocks_projection` · theorem

[Original, Zeile 62](../../eigen/ssz/Mathverify/ConstraintElim.lean#L62). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem nonzero_dphi_diag_blocks_projection (a b c d e f : ℝ) (hc : c ≠ 0) :
    ¬ (∀ x y z, q3 a b c d e f x y z = q3 a b c d e f x 0 z)
```

Im Beweisskript sichtbar: `intro` (führt Voraussetzungen oder gebundene Variablen ein); `exact` (übergibt einen expliziten Beweisterm).

### `dphi_direction_positive` · theorem

[Original, Zeile 70](../../eigen/ssz/Mathverify/ConstraintElim.lean#L70). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem dphi_direction_positive (a b c d e f : ℝ) (hc : 0 < c) :
    0 < q3 a b c d e f 0 1 0
```

Im Beweisskript sichtbar: `simpa` (vereinfacht Ziel und Zeugen bzw. Annahmen vor dem Abgleich).

## Methodengrenze

Quelltextindex, kein Lean-Parser: Bindungen aus dem Modulkontext, Makros, generierte und mehrzeilig ungewöhnlich formatierte Deklarationen können vom Index abweichen. Die Originaldatei bleibt maßgeblich; die Taktikliste ist kein formaler Abhängigkeitsbeweis.
