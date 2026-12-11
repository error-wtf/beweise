# HermiteBridgeExact.lean

- Quelle: [eigen/ssz/ergaenzungen/portal-v2/HermiteBridgeExact.lean](../../eigen/ssz/ergaenzungen/portal-v2/HermiteBridgeExact.lean)
- Herkunft im Arbeitsbestand: `physics/sszformal-portal-v2._bmle5v9/ssz-replay/HermiteBridgeExact.lean`; Zuordnung: SSZ-Ergänzung: portal-v2.
- SHA-256: `e1fa6f625e62191eae90ae9e54238d685c748678f34f767674fbeb577104708c`; Arbeitsstand (mtime, UTC): `2026-11-24T12:23:30.389921+00:00`.
- Git-Metadaten für die exakten Bytes: kein identischer Git-Blob mit Datierung in der geprüften Pfadhistorie belegt.
- Autoren und Lizenz: [Rollen und Grenzen](../../AUTHORS.md), [Lizenz nach Bereich](../LIZENZEN.md); keine Einzelurheberschaft aus Dateidatum abgeleitet.
- Importzeilen: `Mathlib`
- Namespace-Zeilen: `HermiteBridgeExact`

## Prüfstatus dieser Fassung

Die Zuordnung gilt für bytegleichen Quelltext im unten genannten Laufkontext, nicht automatisch für einen abweichenden Importgraphen.

| Lauf | Status | Geprüfte Quellstelle | Beleg |
|---|---|---|---|
| Strichter Replay 10.12. | `STRICT_FULL`; 22 Theorem-Einträge | [`HermiteBridgeExact`](../../eigen/ssz/ergaenzungen/portal-v2/HermiteBridgeExact.lean) | [Quittung](../../forschung/belege/quittung.json) · [Rohlog](../../forschung/belege/replay-20261211/logs/SSZ-Portal__HermiteBridgeExact.compile.log) · [Theorem-Typen](../../forschung/belege/replay-20261211/typen/SSZ-Portal__HermiteBridgeExact.json) |
| SSZ-Portal-V2-Replay | `SSZ_BUILD_WITH_QUERIES`; 4 Axiomabfragen | [`HermiteBridgeExact`](../../eigen/ssz/ergaenzungen/portal-v2/HermiteBridgeExact.lean) | [Quittung](../../evidence/ssz-portal-v2/receipt.json) · [Rohlog](../../evidence/ssz-portal-v2/logs/HermiteBridgeExact.log) |

Benannte transitive Axiome im SSZ-Portal-V2-Replay (kein Ersatz für die Signaturprüfung):

- `HermiteBridgeExact.algebraic_endpoint_jets`: `propext`, `Classical.choice`, `Quot.sound`.
- `HermiteBridgeExact.endpoint_jets`: `propext`, `Classical.choice`, `Quot.sound`.
- `HermiteBridgeExact.quintic_unique`: `propext`, `Classical.choice`, `Quot.sound`.
- `HermiteBridgeExact.weighted_blend_different`: `propext`, `Classical.choice`, `Quot.sound`.

## Fachliche Einordnung

Quintische Hermitepolynome nehmen vorgeschriebene Werte, Steigungen und zweite Ableitungen an beiden Enden an. Die mitlaufende gewichtete Überblendung ist im Allgemeinen nicht dieses interpolierende Polynom.

## Einzelaussagen

### `dValue` · theorem

[Original, Zeile 26](../../eigen/ssz/ergaenzungen/portal-v2/HermiteBridgeExact.lean#L26). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
private theorem dValue (h : ℝ) (l r : Jet) (t : ℝ) :
    HasDerivAt (value h l r) (slope h l r t) t
```

Im Beweisskript sichtbar: `rcases` (zerlegt eine Fall-, Existenz- oder Produktstruktur); `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen); `convert` (stellt Beweisterm und Ziel gegenüber und erzeugt verbleibende Gleichheitsziele); `norm_num` (wertet exakte Zahlenarithmetik und Vergleiche aus); `ring` (normalisiert Polynomidentitäten).

### `endpoint_jets` · theorem

[Original, Zeile 40](../../eigen/ssz/ergaenzungen/portal-v2/HermiteBridgeExact.lean#L40). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem endpoint_jets (h : ℝ) (l r : Jet) :
    deriv (value h l r) 0 = h*l.slope ∧ deriv (value h l r) 1 = h*r.slope
```

Im Beweisskript sichtbar: `rw` (schreibt mit angegebenen Gleichheiten um); `constructor` (zerlegt das Ziel über seine Konstruktoren); `ring` (normalisiert Polynomidentitäten).

### `algebraic_endpoint_jets` · theorem

[Original, Zeile 46](../../eigen/ssz/ergaenzungen/portal-v2/HermiteBridgeExact.lean#L46). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem algebraic_endpoint_jets (h : ℝ) (l r : Jet) :
    value h l r 0 = l.value ∧ slope h l r 0 = h*l.slope ∧
    curvature h l r 0 = h^2*l.curvature ∧ value h l r 1 = r.value ∧
    slope h l r 1 = h*r.slope ∧ curvature h l r 1 = h^2*r.curvature
```

Im Beweisskript sichtbar: `constructor` (zerlegt das Ziel über seine Konstruktoren); `ring` (normalisiert Polynomidentitäten); `exact` (übergibt einen expliziten Beweisterm).

### `quintic_unique` · theorem

[Original, Zeile 56](../../eigen/ssz/ergaenzungen/portal-v2/HermiteBridgeExact.lean#L56). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem quintic_unique {a b c d e f : ℝ} (h0 : a = 0) (h1 : b = 0) (h2 : 2*c = 0)
    (h3 : a+b+c+d+e+f = 0) (h4 : b+2*c+3*d+4*e+5*f = 0)
    (h5 : 2*c+6*d+12*e+20*f = 0) :
    a=0 ∧ b=0 ∧ c=0 ∧ d=0 ∧ e=0 ∧ f=0
```

Im Beweisskript sichtbar: `linarith` (verknüpft lineare Gleichungen/Ungleichungen).

### `weighted_blend_different` · theorem

[Original, Zeile 64](../../eigen/ssz/ergaenzungen/portal-v2/HermiteBridgeExact.lean#L64). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem weighted_blend_different :
    (1-w (1/2))*0 + w (1/2)*(1/2) ≠
      value 1 ⟨0,0,0⟩ ⟨1,1,0⟩ (1/2)
```

Im Beweisskript sichtbar: `norm_num` (wertet exakte Zahlenarithmetik und Vergleiche aus).

## Methodengrenze

Quelltextindex, kein Lean-Parser: Bindungen aus dem Modulkontext, Makros, generierte und mehrzeilig ungewöhnlich formatierte Deklarationen können vom Index abweichen. Die Originaldatei bleibt maßgeblich; die Taktikliste ist kein formaler Abhängigkeitsbeweis.
