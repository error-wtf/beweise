# SSZProfileComparison.lean

- Quelle: [eigen/ssz/ergaenzungen/profile-qnm/7ec425a01508/SSZProfileComparison.lean](../../eigen/ssz/ergaenzungen/profile-qnm/7ec425a01508/SSZProfileComparison.lean)
- Herkunft im Arbeitsbestand: `physics/formal-specialized.5YDmMjWW/ssz/SSZProfileComparison.lean`; Zuordnung: SSZ-Ergänzung: profile-qnm.
- SHA-256: `7ec425a01508750d91eedfd20aea9e6143f0f80fa3f00a8f8228be0d5d497604`; Arbeitsstand (mtime, UTC): `2026-11-24T13:10:58.195425+00:00`.
- Git-Metadaten für die exakten Bytes: kein identischer Git-Blob mit Datierung in der geprüften Pfadhistorie belegt.
- Autoren und Lizenz: [Rollen und Grenzen](../../AUTHORS.md), [Lizenz nach Bereich](../LIZENZEN.md); keine Einzelurheberschaft aus Dateidatum abgeleitet.
- Importzeilen: `Mathlib`
- Namespace-Zeilen: `SSZProfileComparison`

## Prüfstatus dieser Fassung

Die Zuordnung gilt für bytegleichen Quelltext im unten genannten Laufkontext, nicht automatisch für einen abweichenden Importgraphen.

| Lauf | Status | Geprüfte Quellstelle | Beleg |
|---|---|---|---|
| Strichter Replay 10.12. | `STRICT_FULL`; 7 Theorem-Einträge | [`SSZProfileComparison`](../../eigen/ssz/ergaenzungen/profile-qnm/7ec425a01508/SSZProfileComparison.lean) | [Quittung](../../forschung/belege/quittung.json) · [Rohlog](../../forschung/belege/replay-20261211/logs/SSZ-ProfilQNM__SSZProfileComparison.compile.log) · [Theorem-Typen](../../forschung/belege/replay-20261211/typen/SSZ-ProfilQNM__SSZProfileComparison.json) |

## Fachliche Einordnung

Vergleicht direktes und inverses Profil samt Ableitungszeichen; Übereinstimmung an einem Referenzpunkt impliziert keine Gleichheit als Funktion.

## Einzelaussagen

### `direct_deriv` · theorem

[Original, Zeile 8](../../eigen/ssz/ergaenzungen/profile-qnm/7ec425a01508/SSZProfileComparison.lean#L8). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem direct_deriv (a r : ℝ) :
    HasDerivAt (directProfile a) (a * Real.exp (-(a * r))) r
```

Im Beweisskript sichtbar: `simpa` (vereinfacht Ziel und Zeugen bzw. Annahmen vor dem Abgleich); `convert` (stellt Beweisterm und Ziel gegenüber und erzeugt verbleibende Gleichheitsziele); `ring` (normalisiert Polynomidentitäten).

### `inverse_decreasing` · theorem

[Original, Zeile 17](../../eigen/ssz/ergaenzungen/profile-qnm/7ec425a01508/SSZProfileComparison.lean#L17). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem inverse_decreasing (a : ℝ) (ha : 0 < a) :
    StrictAntiOn (inverseProfile a) (Set.Ioi 0)
```

Im Beweisskript sichtbar: `intro` (führt Voraussetzungen oder gebundene Variablen ein); `exact` (übergibt einen expliziten Beweisterm).

### `direct_increasing` · theorem

[Original, Zeile 26](../../eigen/ssz/ergaenzungen/profile-qnm/7ec425a01508/SSZProfileComparison.lean#L26). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem direct_increasing (a : ℝ) (ha : 0 < a) : StrictMono (directProfile a)
```

Im Beweisskript sichtbar: `intro` (führt Voraussetzungen oder gebundene Variablen ein); `exact` (übergibt einen expliziten Beweisterm).

### `same_iff_unit` · theorem

[Original, Zeile 30](../../eigen/ssz/ergaenzungen/profile-qnm/7ec425a01508/SSZProfileComparison.lean#L30). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem same_iff_unit (a x : ℝ) (ha : 0 < a) (hx : 0 < x) :
    inverseProfile a x = directProfile a x ↔ x = 1
```

Im Beweisskript sichtbar: `constructor` (zerlegt das Ziel über seine Konstruktoren); `intro` (führt Voraussetzungen oder gebundene Variablen ein); `linarith` (verknüpft lineare Gleichungen/Ungleichungen); `rcases` (zerlegt eine Fall-, Existenz- oder Produktstruktur); `rfl` (nutzt definitorische Gleichheit); `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen).

### `wrong_gradient_positive` · theorem

[Original, Zeile 46](../../eigen/ssz/ergaenzungen/profile-qnm/7ec425a01508/SSZProfileComparison.lean#L46). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem wrong_gradient_positive (phi rs r : ℝ) (hp : 0 < phi) (hs : 0 < rs) :
    0 < (phi / rs) * Real.exp (-(phi*rs/r))
```

Kein beschriebener Taktiktreffer. Der exakte Term bzw. das weitere Skript steht an der Originalstelle.

## Methodengrenze

Quelltextindex, kein Lean-Parser: Bindungen aus dem Modulkontext, Makros, generierte und mehrzeilig ungewöhnlich formatierte Deklarationen können vom Index abweichen. Die Originaldatei bleibt maßgeblich; die Taktikliste ist kein formaler Abhängigkeitsbeweis.
