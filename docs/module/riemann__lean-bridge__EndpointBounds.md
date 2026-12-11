# EndpointBounds.lean

- Quelle: [eigen/riemann/lean-bridge/EndpointBounds.lean](../../eigen/riemann/lean-bridge/EndpointBounds.lean)
- Herkunft im Arbeitsbestand: `physics/clones/Riemann-Zeta-Zero-Finding-Suite/docs/LEAN_BRIDGE/EndpointBounds.lean`; Zuordnung: RH: Brücke zum Forschungsrepo.
- SHA-256: `132b188d2643eacb21e025ed2cb0b453256f4257fc6483398126cf0e4c33a430`; Arbeitsstand (mtime, UTC): `2026-11-23T17:04:39+00:00`.
- Git-Metadaten für die exakten Bytes: `c8c7c5e9fb830fac3ffa0906fd836ed66e61609d`; `root` am `2026-11-23T18:04:39+01:00`.
- Autoren und Lizenz: [Rollen und Grenzen](../../AUTHORS.md), [Lizenz nach Bereich](../LIZENZEN.md); keine Einzelurheberschaft aus Dateidatum abgeleitet.
- Importzeilen: `Mathlib`
- Namespace-Zeilen: keine expliziten Treffer.
- [Quellblob am identischen Git-Commit](https://github.com/error-wtf/Riemann-Zeta-Zero-Finding-Suite/blob/c8c7c5e9fb830fac3ffa0906fd836ed66e61609d/docs/LEAN_BRIDGE/EndpointBounds.lean)

## Prüfstatus dieser Fassung

Die Zuordnung gilt für bytegleichen Quelltext im unten genannten Laufkontext, nicht automatisch für einen abweichenden Importgraphen.

| Lauf | Status | Geprüfte Quellstelle | Beleg |
|---|---|---|---|
| Strichter Replay 10.12. | `STRICT_FULL`; 2 Theorem-Einträge | [`Mathverify.EndpointBounds`](../../projekte/mathverify/Mathverify/EndpointBounds.lean) | [Quittung](../../forschung/belege/quittung.json) · [Rohlog](../../forschung/belege/replay-20261211/logs/Mathverify__Mathverify_EndpointBounds.compile.log) · [Theorem-Typen](../../forschung/belege/replay-20261211/typen/Mathverify__Mathverify_EndpointBounds.json) |
| Mathverify-Replay 03.12. | `BUILT_AND_AUDITED`; 2 Theorem-Einträge | [`Mathverify.EndpointBounds`](../../projekte/mathverify/Mathverify/EndpointBounds.lean) | [Quittung](../../evidence/mathverify-20261203/receipt.json) · [Rohlog](../../evidence/mathverify-20261203/logs/Mathverify.EndpointBounds.build.log) · [Theorem-Typen](../../evidence/mathverify-20261203/declarations/Mathverify.EndpointBounds.json) |

## Fachliche Einordnung

Die Dominanz des Exponentialfaktors folgt nach Logarithmieren aus der angegebenen Radiusgrenze; Positivität der Größe C schützt den Logarithmus. Kein Beleg, dass jede konkrete Produktionszelle alle Annahmen erfüllt.

## Einzelaussagen

### `endpoint_C_positive` · theorem

[Original, Zeile 18](../../eigen/riemann/lean-bridge/EndpointBounds.lean#L18). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem endpoint_C_positive (m β α p₀ : ℝ) (hm : m > β) (hβ : β > 0) (hp₀ : p₀ > 0) :
    0 < 1 / (m - β) ^ 2 + 1 / p₀ * (1 + m / (m - β) + |α| / (m - β)) ^ 2
```

Im Beweisskript sichtbar: `linarith` (verknüpft lineare Gleichungen/Ungleichungen).

### `exp_bound_small` · theorem

[Original, Zeile 34](../../eigen/riemann/lean-bridge/EndpointBounds.lean#L34). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem exp_bound_small {M C R β ε : ℝ} (hC : 0 < C) (hβ : 0 < β) (hε : 0 < ε)
    (hR : Real.log (C / ε) / (2 * β) ≤ R)
    (hbound : |M| ≤ C * Real.exp (-(2 * β * R))) : |M| ≤ ε
```

Im Beweisskript sichtbar: `rw` (schreibt mit angegebenen Gleichheiten um); `linarith` (verknüpft lineare Gleichungen/Ungleichungen); `exact` (übergibt einen expliziten Beweisterm); `field_simp` (beseitigt Nenner unter den erforderlichen Nichtnullbedingungen); `calc` (verkettet Gleichheiten oder Ungleichungen).

## Methodengrenze

Quelltextindex, kein Lean-Parser: Bindungen aus dem Modulkontext, Makros, generierte und mehrzeilig ungewöhnlich formatierte Deklarationen können vom Index abweichen. Die Originaldatei bleibt maßgeblich; die Taktikliste ist kein formaler Abhängigkeitsbeweis.
