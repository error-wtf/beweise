# EnergyReduction.lean

- Quelle: [eigen/riemann/lean-bridge/EnergyReduction.lean](../../eigen/riemann/lean-bridge/EnergyReduction.lean)
- Herkunft im Arbeitsbestand: `physics/clones/Riemann-Zeta-Zero-Finding-Suite/docs/LEAN_BRIDGE/EnergyReduction.lean`; Zuordnung: RH: Brücke zum Forschungsrepo.
- SHA-256: `eda102a09c30872785cfb20bf5484b6c8aee7e8f573d0276a31a4f62057a9333`; Arbeitsstand (mtime, UTC): `2026-11-23T14:08:13+00:00`.
- Git-Metadaten für die exakten Bytes: `a31553be0bc0e47f65ae9f55c46b2d210b4624cb`; `root` am `2026-11-23T15:08:13+01:00`.
- Autoren und Lizenz: [Rollen und Grenzen](../../AUTHORS.md), [Lizenz nach Bereich](../LIZENZEN.md); keine Einzelurheberschaft aus Dateidatum abgeleitet.
- Importzeilen: `Mathlib`
- Namespace-Zeilen: keine expliziten Treffer.
- [Quellblob am identischen Git-Commit](https://github.com/error-wtf/Riemann-Zeta-Zero-Finding-Suite/blob/a31553be0bc0e47f65ae9f55c46b2d210b4624cb/docs/LEAN_BRIDGE/EnergyReduction.lean)

## Prüfstatus dieser Fassung

Die Zuordnung gilt für bytegleichen Quelltext im unten genannten Laufkontext, nicht automatisch für einen abweichenden Importgraphen.

| Lauf | Status | Geprüfte Quellstelle | Beleg |
|---|---|---|---|
| Strichter Replay 10.12. | `STRICT_FULL`; 2 Theorem-Einträge | [`Mathverify.EnergyReduction`](../../projekte/mathverify/Mathverify/EnergyReduction.lean) | [Quittung](../../forschung/belege/quittung.json) · [Rohlog](../../forschung/belege/replay-20261211/logs/Mathverify__Mathverify_EnergyReduction.compile.log) · [Theorem-Typen](../../forschung/belege/replay-20261211/typen/Mathverify__Mathverify_EnergyReduction.json) |
| Mathverify-Replay 03.12. | `BUILT_AND_AUDITED`; 2 Theorem-Einträge | [`Mathverify.EnergyReduction`](../../projekte/mathverify/Mathverify/EnergyReduction.lean) | [Quittung](../../evidence/mathverify-20261203/receipt.json) · [Rohlog](../../evidence/mathverify-20261203/logs/Mathverify.EnergyReduction.build.log) · [Theorem-Typen](../../evidence/mathverify-20261203/declarations/Mathverify.EnergyReduction.json) |

## Fachliche Einordnung

Separiert die Beiträge durch Gewichte und algebraische Zerlegung der Energie. Der formale Satz kontrolliert die definierte Identität, nicht empirische oder asymptotische Gültigkeit außerhalb der Voraussetzungen.

## Einzelaussagen

### `energy_reduction` · theorem

[Original, Zeile 22](../../eigen/riemann/lean-bridge/EnergyReduction.lean#L22). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem energy_reduction {A P dAP H E h' φ' : ℝ}
    (hprod : A * P = H)
    (hdAP : dAP = E * h' + 2 * φ' * H) :
    dAP - 2 * A * P * φ' = E * h'
```

Im Beweisskript sichtbar: `calc` (verkettet Gleichheiten oder Ungleichungen); `rw` (schreibt mit angegebenen Gleichheiten um); `ring` (normalisiert Polynomidentitäten).

### `weighted_split` · theorem

[Original, Zeile 34](../../eigen/riemann/lean-bridge/EnergyReduction.lean#L34). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem weighted_split {SΦ w' w : ℝ} (hS : 0 ≤ SΦ)
    (hcoef : SΦ * w' ^ 2 + 2 * w ^ 2 = 0) : SΦ * w' ^ 2 = 0 ∧ 2 * w ^ 2 = 0
```

Im Beweisskript sichtbar: `positivity` (bestimmt Positivität oder Nichtnegativität aus passenden Teilinformationen); `linarith` (verknüpft lineare Gleichungen/Ungleichungen).

## Methodengrenze

Quelltextindex, kein Lean-Parser: Bindungen aus dem Modulkontext, Makros, generierte und mehrzeilig ungewöhnlich formatierte Deklarationen können vom Index abweichen. Die Originaldatei bleibt maßgeblich; die Taktikliste ist kein formaler Abhängigkeitsbeweis.
