# CanonicalJets.lean

- Quelle: [eigen/ssz/ergaenzungen/portal-v2/CanonicalJets.lean](../../eigen/ssz/ergaenzungen/portal-v2/CanonicalJets.lean)
- Herkunft im Arbeitsbestand: `physics/sszformal-portal-v2._bmle5v9/ssz-replay/CanonicalJets.lean`; Zuordnung: SSZ-Ergänzung: portal-v2.
- SHA-256: `0dfba5a172a511bfbdff346252c207681ad60f036a6782951100418c6ea80fc4`; Arbeitsstand (mtime, UTC): `2026-11-24T12:35:42.411345+00:00`.
- Git-Metadaten für die exakten Bytes: kein identischer Git-Blob mit Datierung in der geprüften Pfadhistorie belegt.
- Autoren und Lizenz: [Rollen und Grenzen](../../AUTHORS.md), [Lizenz nach Bereich](../LIZENZEN.md); keine Einzelurheberschaft aus Dateidatum abgeleitet.
- Importzeilen: `SSZCanonicalModel`
- Namespace-Zeilen: `CanonicalJets`

## Prüfstatus dieser Fassung

Die Zuordnung gilt für bytegleichen Quelltext im unten genannten Laufkontext, nicht automatisch für einen abweichenden Importgraphen.

| Lauf | Status | Geprüfte Quellstelle | Beleg |
|---|---|---|---|
| Strichter Replay 10.12. | `STRICT_FULL`; 30 Theorem-Einträge | [`CanonicalJets`](../../eigen/ssz/ergaenzungen/portal-v2/CanonicalJets.lean) | [Quittung](../../forschung/belege/quittung.json) · [Rohlog](../../forschung/belege/replay-20261210/logs/SSZ-Portal__CanonicalJets.compile.log) · [Theorem-Typen](../../forschung/belege/replay-20261210/typen/SSZ-Portal__CanonicalJets.json) |
| SSZ-Portal-V2-Replay | `SSZ_BUILD_WITH_QUERIES`; 4 Axiomabfragen | [`CanonicalJets`](../../eigen/ssz/ergaenzungen/portal-v2/CanonicalJets.lean) | [Quittung](../../evidence/ssz-portal-v2/receipt.json) · [Rohlog](../../evidence/ssz-portal-v2/logs/CanonicalJets.log) |

Benannte transitive Axiome im SSZ-Portal-V2-Replay (kein Ersatz für die Signaturprüfung):

- `CanonicalJets.bridge_dd`: `propext`, `Classical.choice`, `Quot.sound`.
- `CanonicalJets.seams`: `propext`, `Classical.choice`, `Quot.sound`.
- `CanonicalJets.strong_dd`: `propext`, `Classical.choice`, `Quot.sound`.
- `CanonicalJets.weak_dd`: `propext`, `Classical.choice`, `Quot.sound`.

## Fachliche Einordnung

Erste und zweite Ableitung der drei kanonischen Zweige in x, einschließlich der Faktoren 1/h und 1/h² für den Brückenzweig. Die Nahtidentitäten vergleichen echte Ableitungswerte, nicht nur gespeicherte Jet-Etiketten.

## Einzelaussagen

### `strong_d` · theorem

[Original, Zeile 13](../../eigen/ssz/ergaenzungen/portal-v2/CanonicalJets.lean#L13). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem strong_d (x : ℝ) (hx : x ≠ 0) : HasDerivAt strong (sp x) x
```

Im Beweisskript sichtbar: `convert` (stellt Beweisterm und Ziel gegenüber und erzeugt verbleibende Gleichheitsziele); `rfl` (nutzt definitorische Gleichheit); `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen); `ring` (normalisiert Polynomidentitäten).

### `strong_dd` · theorem

[Original, Zeile 21](../../eigen/ssz/ergaenzungen/portal-v2/CanonicalJets.lean#L21). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem strong_dd (x : ℝ) (hx : x ≠ 0) : HasDerivAt sp (ss x) x
```

Im Beweisskript sichtbar: `convert` (stellt Beweisterm und Ziel gegenüber und erzeugt verbleibende Gleichheitsziele); `rfl` (nutzt definitorische Gleichheit); `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen); `field_simp` (beseitigt Nenner unter den erforderlichen Nichtnullbedingungen); `ring` (normalisiert Polynomidentitäten).

### `weak_d` · theorem

[Original, Zeile 30](../../eigen/ssz/ergaenzungen/portal-v2/CanonicalJets.lean#L30). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem weak_d (x : ℝ) (hx : x ≠ 0) : HasDerivAt weak (wp x) x
```

Im Beweisskript sichtbar: `norm_num` (wertet exakte Zahlenarithmetik und Vergleiche aus); `convert` (stellt Beweisterm und Ziel gegenüber und erzeugt verbleibende Gleichheitsziele); `rfl` (nutzt definitorische Gleichheit); `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen); `field_simp` (beseitigt Nenner unter den erforderlichen Nichtnullbedingungen).

### `weak_dd` · theorem

[Original, Zeile 37](../../eigen/ssz/ergaenzungen/portal-v2/CanonicalJets.lean#L37). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem weak_dd (x : ℝ) (hx : x ≠ 0) : HasDerivAt wp (ws x) x
```

Im Beweisskript sichtbar: `norm_num` (wertet exakte Zahlenarithmetik und Vergleiche aus); `convert` (stellt Beweisterm und Ziel gegenüber und erzeugt verbleibende Gleichheitsziele); `rfl` (nutzt definitorische Gleichheit); `field_simp` (beseitigt Nenner unter den erforderlichen Nichtnullbedingungen).

### `hermite_d` · theorem

[Original, Zeile 45](../../eigen/ssz/ergaenzungen/portal-v2/CanonicalJets.lean#L45). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem hermite_d (h : ℝ) (l r : Jet) (t : ℝ) : HasDerivAt (value h l r) (slope h l r t) t
```

Im Beweisskript sichtbar: `rcases` (zerlegt eine Fall-, Existenz- oder Produktstruktur); `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen); `convert` (stellt Beweisterm und Ziel gegenüber und erzeugt verbleibende Gleichheitsziele); `norm_num` (wertet exakte Zahlenarithmetik und Vergleiche aus); `ring` (normalisiert Polynomidentitäten).

### `hermite_dd` · theorem

[Original, Zeile 58](../../eigen/ssz/ergaenzungen/portal-v2/CanonicalJets.lean#L58). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem hermite_dd (h : ℝ) (l r : Jet) (t : ℝ) : HasDerivAt (slope h l r) (curvature h l r t) t
```

Im Beweisskript sichtbar: `rcases` (zerlegt eine Fall-, Existenz- oder Produktstruktur); `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen); `convert` (stellt Beweisterm und Ziel gegenüber und erzeugt verbleibende Gleichheitsziele); `norm_num` (wertet exakte Zahlenarithmetik und Vergleiche aus); `ring` (normalisiert Polynomidentitäten).

### `bridge_d` · theorem

[Original, Zeile 70](../../eigen/ssz/ergaenzungen/portal-v2/CanonicalJets.lean#L70). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem bridge_d (x : ℝ) : HasDerivAt bridge (bp x) x
```

Im Beweisskript sichtbar: `convert` (stellt Beweisterm und Ziel gegenüber und erzeugt verbleibende Gleichheitsziele); `ring` (normalisiert Polynomidentitäten).

### `bridge_dd` · theorem

[Original, Zeile 78](../../eigen/ssz/ergaenzungen/portal-v2/CanonicalJets.lean#L78). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem bridge_dd (x : ℝ) : HasDerivAt bp (bs x) x
```

Im Beweisskript sichtbar: `convert` (stellt Beweisterm und Ziel gegenüber und erzeugt verbleibende Gleichheitsziele); `rfl` (nutzt definitorische Gleichheit); `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen); `ring` (normalisiert Polynomidentitäten).

### `seams` · theorem

[Original, Zeile 86](../../eigen/ssz/ergaenzungen/portal-v2/CanonicalJets.lean#L86). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem seams : strong x0 = bridge x0 ∧ sp x0 = bp x0 ∧ ss x0 = bs x0 ∧
    bridge x1 = weak x1 ∧ bp x1 = wp x1 ∧ bs x1 = ws x1
```

Im Beweisskript sichtbar: `rcases` (zerlegt eine Fall-, Existenz- oder Produktstruktur); `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen); `norm_num` (wertet exakte Zahlenarithmetik und Vergleiche aus); `simpa` (vereinfacht Ziel und Zeugen bzw. Annahmen vor dem Abgleich); `rw` (schreibt mit angegebenen Gleichheiten um); `exact` (übergibt einen expliziten Beweisterm).

## Methodengrenze

Quelltextindex, kein Lean-Parser: Bindungen aus dem Modulkontext, Makros, generierte und mehrzeilig ungewöhnlich formatierte Deklarationen können vom Index abweichen. Die Originaldatei bleibt maßgeblich; die Taktikliste ist kein formaler Abhängigkeitsbeweis.
