# SSZNonlinearDecoupling.lean

- Quelle: [eigen/ssz/ergaenzungen/operatoren/6c1521b49d59/SSZNonlinearDecoupling.lean](../../eigen/ssz/ergaenzungen/operatoren/6c1521b49d59/SSZNonlinearDecoupling.lean)
- Herkunft im Arbeitsbestand: `physics/mathverify-round3.9ts40r61/ssz-nonlinear/SSZNonlinearDecoupling.lean`; Zuordnung: SSZ-Ergänzung: operatoren.
- SHA-256: `6c1521b49d591258ce7704dda46ae4a8d96c37262303035d6d72af425eb8bd2e`; Arbeitsstand (mtime, UTC): `2026-11-24T11:26:43.047927+00:00`.
- Git-Metadaten für die exakten Bytes: kein identischer Git-Blob mit Datierung in der geprüften Pfadhistorie belegt.
- Autoren und Lizenz: [Rollen und Grenzen](../../AUTHORS.md), [Lizenz nach Bereich](../LIZENZEN.md); keine Einzelurheberschaft aus Dateidatum abgeleitet.
- Importzeilen: `Mathlib`
- Namespace-Zeilen: `SSZNonlinearDecoupling`

## Prüfstatus dieser Fassung

Die Zuordnung gilt für bytegleichen Quelltext im unten genannten Laufkontext, nicht automatisch für einen abweichenden Importgraphen.

| Lauf | Status | Geprüfte Quellstelle | Beleg |
|---|---|---|---|
| Strichter Replay 10.12. | `VORLAGE_GEPRUEFT` | [`SSZNonlinearDecoupling`](../../eigen/ssz/ergaenzungen/operatoren/6c1521b49d59/SSZNonlinearDecoupling.lean) | [Quittung](../../forschung/belege/quittung.json) |

## Fachliche Einordnung

Zeigt, dass ein bei x=0 verschwindender erster Ableitungsterm keine volle nichtlineare Entkopplung erzwingt; zweite Ableitung und exakte Gleichheit auf einer Umgebung sind getrennt.

## Einzelaussagen

### `hasDerivAt_coupling` · theorem

[Original, Zeile 8](../../eigen/ssz/ergaenzungen/operatoren/6c1521b49d59/SSZNonlinearDecoupling.lean#L8). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem hasDerivAt_coupling (b x : ℝ) : HasDerivAt (coupling b) (2*b*x*coupling b x) x
```

Im Beweisskript sichtbar: `convert` (stellt Beweisterm und Ziel gegenüber und erzeugt verbleibende Gleichheitsziele); `ring_nf` (normalisiert Polynomterme).

### `first_zero` · theorem

[Original, Zeile 13](../../eigen/ssz/ergaenzungen/operatoren/6c1521b49d59/SSZNonlinearDecoupling.lean#L13). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem first_zero (b : ℝ) : deriv (coupling b) 0 = 0
```

Im Beweisskript sichtbar: `rw` (schreibt mit angegebenen Gleichheiten um); `ring` (normalisiert Polynomidentitäten).

### `second_at_zero` · theorem

[Original, Zeile 17](../../eigen/ssz/ergaenzungen/operatoren/6c1521b49d59/SSZNonlinearDecoupling.lean#L17). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem second_at_zero (b : ℝ) : deriv (deriv (coupling b)) 0 = 2*b
```

Im Beweisskript sichtbar: `rw` (schreibt mit angegebenen Gleichheiten um); `simpa` (vereinfacht Ziel und Zeugen bzw. Annahmen vor dem Abgleich).

### `extrema_by_sign` · theorem

[Original, Zeile 26](../../eigen/ssz/ergaenzungen/operatoren/6c1521b49d59/SSZNonlinearDecoupling.lean#L26). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem extrema_by_sign (b x : ℝ) (hx : x ≠ 0) :
    (0 < b → coupling b 0 < coupling b x) ∧
    (b < 0 → coupling b x < coupling b 0)
```

Im Beweisskript sichtbar: `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen); `decide` (wertet eine entscheidbare Proposition aus); `exact` (übergibt einen expliziten Beweisterm).

### `zero_neighborhood_iff` · theorem

[Original, Zeile 35](../../eigen/ssz/ergaenzungen/operatoren/6c1521b49d59/SSZNonlinearDecoupling.lean#L35). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem zero_neighborhood_iff (b ε : ℝ) (hε : 0 < ε) :
    (∀ x : ℝ, |x| < ε → coupling b x = coupling b 0) ↔ b = 0
```

Im Beweisskript sichtbar: `constructor` (zerlegt das Ziel über seine Konstruktoren); `intro` (führt Voraussetzungen oder gebundene Variablen ein); `linarith` (verknüpft lineare Gleichungen/Ungleichungen); `rw` (schreibt mit angegebenen Gleichheiten um); `simpa` (vereinfacht Ziel und Zeugen bzw. Annahmen vor dem Abgleich); `exact` (übergibt einen expliziten Beweisterm); `rfl` (nutzt definitorische Gleichheit); `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen).

### `first_order_not_exact` · theorem

[Original, Zeile 47](../../eigen/ssz/ergaenzungen/operatoren/6c1521b49d59/SSZNonlinearDecoupling.lean#L47). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem first_order_not_exact : deriv (coupling 1) 0 = 0 ∧ coupling 1 1 ≠ coupling 1 0
```

Kein beschriebener Taktiktreffer. Der exakte Term bzw. das weitere Skript steht an der Originalstelle.

## Methodengrenze

Quelltextindex, kein Lean-Parser: Bindungen aus dem Modulkontext, Makros, generierte und mehrzeilig ungewöhnlich formatierte Deklarationen können vom Index abweichen. Die Originaldatei bleibt maßgeblich; die Taktikliste ist kein formaler Abhängigkeitsbeweis.
