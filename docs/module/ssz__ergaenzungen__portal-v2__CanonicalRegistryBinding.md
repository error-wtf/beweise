# CanonicalRegistryBinding.lean

- Quelle: [eigen/ssz/ergaenzungen/portal-v2/CanonicalRegistryBinding.lean](../../eigen/ssz/ergaenzungen/portal-v2/CanonicalRegistryBinding.lean)
- Herkunft im Arbeitsbestand: `physics/sszformal-portal-v2._bmle5v9/ssz-replay/CanonicalRegistryBinding.lean`; Zuordnung: SSZ-Ergänzung: portal-v2.
- SHA-256: `061d928f1ca6ea06e7308f2ffcef254f8c1265c631b786bbc1238807ddf158e6`; Arbeitsstand (mtime, UTC): `2026-11-24T12:37:27.170378+00:00`.
- Git-Metadaten für die exakten Bytes: kein identischer Git-Blob mit Datierung in der geprüften Pfadhistorie belegt.
- Autoren und Lizenz: [Rollen und Grenzen](../../AUTHORS.md), [Lizenz nach Bereich](../LIZENZEN.md); keine Einzelurheberschaft aus Dateidatum abgeleitet.
- Importzeilen: `SSZCanonicalRegularity`, `ResearchClaimRegistry`
- Namespace-Zeilen: `CanonicalRegistryBinding`

## Prüfstatus dieser Fassung

Die Zuordnung gilt für bytegleichen Quelltext im unten genannten Laufkontext, nicht automatisch für einen abweichenden Importgraphen.

| Lauf | Status | Geprüfte Quellstelle | Beleg |
|---|---|---|---|
| Strichter Replay 10.12. | `STRICT_FULL`; 4 Theorem-Einträge | [`CanonicalRegistryBinding`](../../eigen/ssz/ergaenzungen/portal-v2/CanonicalRegistryBinding.lean) | [Quittung](../../forschung/belege/quittung.json) · [Rohlog](../../forschung/belege/replay-20261210/logs/SSZ-Portal__CanonicalRegistryBinding.compile.log) · [Theorem-Typen](../../forschung/belege/replay-20261210/typen/SSZ-Portal__CanonicalRegistryBinding.json) |
| SSZ-Portal-V2-Replay | `SSZ_BUILD_WITH_QUERIES`; 3 Axiomabfragen | [`CanonicalRegistryBinding`](../../eigen/ssz/ergaenzungen/portal-v2/CanonicalRegistryBinding.lean) | [Quittung](../../evidence/ssz-portal-v2/receipt.json) · [Rohlog](../../evidence/ssz-portal-v2/logs/CanonicalRegistryBinding.log) |

Benannte transitive Axiome im SSZ-Portal-V2-Replay (kein Ersatz für die Signaturprüfung):

- `CanonicalRegistryBinding.canonical_exterior_eq_rational`: `propext`, `Classical.choice`, `Quot.sound`.
- `CanonicalRegistryBinding.canonical_exterior_positive`: `propext`, `Classical.choice`, `Quot.sound`.
- `CanonicalRegistryBinding.explicit_exterior_transport`: `propext`, `Classical.choice`, `Quot.sound`.

## Fachliche Einordnung

Überträgt Gleichheit und Positivität nur auf den Außenast x>x1. Der explizite Gegenfall verhindert, den Außenast ungeprüft zur ganzen positiven Radialdomäne zu erklären.

## Einzelaussagen

### `canonical_exterior_eq_rational` · theorem

[Original, Zeile 15](../../eigen/ssz/ergaenzungen/portal-v2/CanonicalRegistryBinding.lean#L15). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem canonical_exterior_eq_rational {x : ℝ} (hx : x1 < x) : xi x = rationalGlobal x
```

Im Beweisskript sichtbar: `linarith` (verknüpft lineare Gleichungen/Ungleichungen); `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen).

### `explicit_exterior_transport` · theorem

[Original, Zeile 19](../../eigen/ssz/ergaenzungen/portal-v2/CanonicalRegistryBinding.lean#L19). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem explicit_exterior_transport : ScopeTransport rationalPositive canonicalExteriorPositive
```

Im Beweisskript sichtbar: `constructor` (zerlegt das Ziel über seine Konstruktoren); `intro` (führt Voraussetzungen oder gebundene Variablen ein); `norm_num` (wertet exakte Zahlenarithmetik und Vergleiche aus); `exact` (übergibt einen expliziten Beweisterm); `rw` (schreibt mit angegebenen Gleichheiten um).

### `canonical_exterior_positive` · theorem

[Original, Zeile 29](../../eigen/ssz/ergaenzungen/portal-v2/CanonicalRegistryBinding.lean#L29). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem canonical_exterior_positive : Verified canonicalExteriorPositive
```

Im Beweisskript sichtbar: `apply` (reduziert das Ziel auf die Prämissen eines Beweisterms); `intro` (führt Voraussetzungen oder gebundene Variablen ein); `exact` (übergibt einen expliziten Beweisterm); `norm_num` (wertet exakte Zahlenarithmetik und Vergleiche aus).

## Methodengrenze

Quelltextindex, kein Lean-Parser: Bindungen aus dem Modulkontext, Makros, generierte und mehrzeilig ungewöhnlich formatierte Deklarationen können vom Index abweichen. Die Originaldatei bleibt maßgeblich; die Taktikliste ist kein formaler Abhängigkeitsbeweis.
