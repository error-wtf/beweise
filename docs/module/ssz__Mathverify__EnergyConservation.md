# EnergyConservation.lean

- Quelle: [eigen/ssz/Mathverify/EnergyConservation.lean](../../eigen/ssz/Mathverify/EnergyConservation.lean)
- Herkunft im Arbeitsbestand: `math-verify/Mathverify/EnergyConservation.lean`; Zuordnung: math-verify: Arbeitsbestand.
- SHA-256: `d3698f91c1e6f5b182fdd010a416631a71d43ce6d6159e8f6ce33aacb19ebaba`; Arbeitsstand (mtime, UTC): `2026-10-25T04:10:38+00:00`.
- Git-Metadaten für die exakten Bytes: kein identischer Git-Blob mit Datierung in der geprüften Pfadhistorie belegt.
- Autoren und Lizenz: [Rollen und Grenzen](../../AUTHORS.md), [Lizenz nach Bereich](../LIZENZEN.md); keine Einzelurheberschaft aus Dateidatum abgeleitet.
- Importzeilen: `Mathlib.Analysis.Calculus.Deriv.Pow`, `Mathlib.Analysis.Calculus.Deriv.Mul`, `Mathlib.Analysis.Calculus.Deriv.Add`, `Mathlib.Analysis.Calculus.Deriv.Comp`
- Namespace-Zeilen: keine expliziten Treffer.

## Prüfstatus dieser Fassung

Die Zuordnung gilt für bytegleichen Quelltext im unten genannten Laufkontext, nicht automatisch für einen abweichenden Importgraphen.

| Lauf | Status | Geprüfte Quellstelle | Beleg |
|---|---|---|---|
| Strichter Replay 10.12. | `STRICT_FULL`; 8 Theorem-Einträge | [`Mathverify.EnergyConservation`](../../projekte/mathverify/Mathverify/EnergyConservation.lean) | [Quittung](../../forschung/belege/quittung.json) · [Rohlog](../../forschung/belege/replay-20261210/logs/Mathverify__Mathverify_EnergyConservation.compile.log) · [Theorem-Typen](../../forschung/belege/replay-20261210/typen/Mathverify__Mathverify_EnergyConservation.json) |
| Mathverify-Replay 03.12. | `BUILT_AND_AUDITED`; 8 Theorem-Einträge | [`Mathverify.EnergyConservation`](../../projekte/mathverify/Mathverify/EnergyConservation.lean) | [Quittung](../../evidence/mathverify-20261203/receipt.json) · [Rohlog](../../evidence/mathverify-20261203/logs/Mathverify.EnergyConservation.build.log) · [Theorem-Typen](../../evidence/mathverify-20261203/declarations/Mathverify.EnergyConservation.json) |

## Fachliche Einordnung

Rechnet die Ableitung einer eindimensionalen Energie aus den angegebenen Ableitungs- und Evolutionsregeln aus. Konstantheit ist modellabhängig und beruht auf diesen Differentialhypothesen, nicht auf einem empirischen Energiegesetz.

## Einzelaussagen

### `energy_conservation_1d` · theorem

[Original, Zeile 30](../../eigen/ssz/Mathverify/EnergyConservation.lean#L30). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem energy_conservation_1d
    (m : ℝ) (hm : 0 < m) (V q : ℝ → ℝ)
    (hq : Differentiable ℝ q) (hdq : Differentiable ℝ (deriv q))
    (hV : Differentiable ℝ V)
    (hEOM : ∀ t, m * deriv (deriv q) t + deriv V (q t) = 0)
    (t0 : ℝ) :
    deriv (fun t => (1/2) * m * (deriv q t)^2 + V (q t)) t0 = 0
```

Im Beweisskript sichtbar: `rfl` (nutzt definitorische Gleichheit); `rw` (schreibt mit angegebenen Gleichheiten um); `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen); `norm_num` (wertet exakte Zahlenarithmetik und Vergleiche aus); `rwa` (schreibt um und benutzt eine passende Annahme); `ring` (normalisiert Polynomidentitäten); `field_simp` (beseitigt Nenner unter den erforderlichen Nichtnullbedingungen); `exact` (übergibt einen expliziten Beweisterm).

## Methodengrenze

Quelltextindex, kein Lean-Parser: Bindungen aus dem Modulkontext, Makros, generierte und mehrzeilig ungewöhnlich formatierte Deklarationen können vom Index abweichen. Die Originaldatei bleibt maßgeblich; die Taktikliste ist kein formaler Abhängigkeitsbeweis.
