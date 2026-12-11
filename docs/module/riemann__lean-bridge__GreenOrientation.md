# GreenOrientation.lean

- Quelle: [eigen/riemann/lean-bridge/GreenOrientation.lean](../../eigen/riemann/lean-bridge/GreenOrientation.lean)
- Herkunft im Arbeitsbestand: `physics/clones/Riemann-Zeta-Zero-Finding-Suite/docs/LEAN_BRIDGE/GreenOrientation.lean`; Zuordnung: RH: Brücke zum Forschungsrepo.
- SHA-256: `cf8bc73fe8b69837b0aa009607c8d393e8df643420bcc200533b61c18fec5b4a`; Arbeitsstand (mtime, UTC): `2026-11-23T20:40:44+00:00`.
- Git-Metadaten für die exakten Bytes: kein identischer Git-Blob mit Datierung in der geprüften Pfadhistorie belegt.
- Autoren und Lizenz: [Rollen und Grenzen](../../AUTHORS.md), [Lizenz nach Bereich](../LIZENZEN.md); keine Einzelurheberschaft aus Dateidatum abgeleitet.
- Importzeilen: `Mathlib`
- Namespace-Zeilen: `GreenOrientation`

## Prüfstatus dieser Fassung

Die Zuordnung gilt für bytegleichen Quelltext im unten genannten Laufkontext, nicht automatisch für einen abweichenden Importgraphen.

| Lauf | Status | Geprüfte Quellstelle | Beleg |
|---|---|---|---|
| Strichter Replay 10.12. | `STRICT_FULL`; 6 Theorem-Einträge | [`GreenOrientation`](../../eigen/riemann/replay/src/GreenOrientation.lean) | [Quittung](../../forschung/belege/quittung.json) · [Rohlog](../../forschung/belege/replay-20261211/logs/RH-Eigen__GreenOrientation.compile.log) · [Theorem-Typen](../../forschung/belege/replay-20261211/typen/RH-Eigen__GreenOrientation.json) |
| RH-Replay 03.12. | `RH_BUILD_WITH_QUERIES`; 6 Axiomabfragen | [`GreenOrientation`](../../eigen/riemann/replay/src/GreenOrientation.lean) | [Quittung](../../evidence/replay-rh/receipt.json) · [Rohlog](../../evidence/replay-rh/GreenOrientation.log) |
| RH-Replay 02.12. | `RH_BUILD_WITH_QUERIES`; 6 Axiomabfragen | [`GreenOrientation`](../../eigen/riemann/replay/src/GreenOrientation.lean) | [Quittung](../../evidence/rh-20261202/receipt.json) · [Rohlog](../../evidence/rh-20261202/GreenOrientation.log) |

Benannte transitive Axiome im vollständigen RH-Replay (kein Ersatz für die Signaturprüfung):

- `GreenOrientation.matched_outward_limits`: `Classical.choice`, `Quot.sound`, `propext`.
- `GreenOrientation.outward_limit`: `Classical.choice`, `Quot.sound`, `propext`.
- `GreenOrientation.physical_left_integral`: `Classical.choice`, `Quot.sound`, `propext`.
- `GreenOrientation.positive_sum_counterexample`: `Classical.choice`, `Quot.sound`, `propext`.
- `GreenOrientation.reflected_derivative`: `Classical.choice`, `Quot.sound`, `propext`.
- `GreenOrientation.reflected_finite`: `Classical.choice`, `Quot.sound`, `propext`.

## Fachliche Einordnung

Reflexion ändert das Ableitungsvorzeichen. Der Auswärtsfluss verwendet am linken Ende die entgegengesetzte Orientierung; gleichgerichtete positive auswärtige Grenzwerte implizieren keinen Widerspruch. Das Gegenbeispiel trifft das reine Vorzeichenargument, nicht jede denkbare Green-Methode.

## Einzelaussagen

### `reflected_derivative` · theorem

[Original, Zeile 11](../../eigen/riemann/lean-bridge/GreenOrientation.lean#L11). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem reflected_derivative {M ρ : ℝ → ℝ} {x : ℝ}
    (h : HasDerivAt M (ρ (-x)) (-x)) :
    HasDerivAt (fun y => M (-y)) (-ρ (-x)) x
```

Im Beweisskript sichtbar: `simpa` (vereinfacht Ziel und Zeugen bzw. Annahmen vor dem Abgleich).

### `reflected_finite` · theorem

[Original, Zeile 16](../../eigen/riemann/lean-bridge/GreenOrientation.lean#L16). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem reflected_finite {M ρ : ℝ → ℝ} {R : ℝ}
    (h : ∀ t ∈ uIcc (0 : ℝ) R, HasDerivAt M (ρ t) t)
    (hi : IntervalIntegrable ρ volume 0 R) :
    (∫ t in (0 : ℝ)..R, ρ t) = M R - M 0
```

Kein beschriebener Taktiktreffer. Der exakte Term bzw. das weitere Skript steht an der Originalstelle.

### `physical_left_integral` · theorem

[Original, Zeile 22](../../eigen/riemann/lean-bridge/GreenOrientation.lean#L22). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem physical_left_integral (ρ : ℝ → ℝ) (R : ℝ) :
    (∫ x in (-R)..(0 : ℝ), -ρ (-x)) = -(∫ t in (0 : ℝ)..R, ρ t)
```

Im Beweisskript sichtbar: `rw` (schreibt mit angegebenen Gleichheiten um); `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen).

### `outward_limit` · theorem

[Original, Zeile 27](../../eigen/riemann/lean-bridge/GreenOrientation.lean#L27). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem outward_limit {M E : ℝ → ℝ}
    (h : ∀ R ≥ 0, E R = M R - M 0) (hM : Tendsto M atTop (𝓝 0)) :
    Tendsto E atTop (𝓝 (-M 0))
```

Im Beweisskript sichtbar: `filter_upwards` (kombiniert eventuale Aussagen im selben Filter); `exact` (übergibt einen expliziten Beweisterm); `simpa` (vereinfacht Ziel und Zeugen bzw. Annahmen vor dem Abgleich).

### `matched_outward_limits` · theorem

[Original, Zeile 37](../../eigen/riemann/lean-bridge/GreenOrientation.lean#L37). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem matched_outward_limits {ML MR EL ER : ℝ → ℝ} {left right : ℝ}
    (hL : ∀ R ≥ 0, EL R = ML R - ML 0) (hR : ∀ R ≥ 0, ER R = MR R - MR 0)
    (hML : Tendsto ML atTop (𝓝 0)) (hMR : Tendsto MR atTop (𝓝 0))
    (hEL : Tendsto EL atTop (𝓝 left)) (hER : Tendsto ER atTop (𝓝 right))
    (matchOrigin : ML 0 = MR 0) : left = right
```

Im Beweisskript sichtbar: `rw` (schreibt mit angegebenen Gleichheiten um).

### `positive_sum_counterexample` · theorem

[Original, Zeile 48](../../eigen/riemann/lean-bridge/GreenOrientation.lean#L48). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem positive_sum_counterexample :
    ∃ (M ρ : ℝ → ℝ),
      (∀ t : ℝ, HasDerivAt M (ρ t) t ∧ 0 < ρ t) ∧
      Tendsto M atTop (𝓝 0) ∧ M 0 = -1 ∧
      Tendsto (fun R => ∫ t in (0 : ℝ)..R, ρ t) atTop (𝓝 1) ∧
      (1 : ℝ) + 1 ≠ 0
```

Im Beweisskript sichtbar: `simpa` (vereinfacht Ziel und Zeugen bzw. Annahmen vor dem Abgleich); `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen); `norm_num` (wertet exakte Zahlenarithmetik und Vergleiche aus).

## Methodengrenze

Quelltextindex, kein Lean-Parser: Bindungen aus dem Modulkontext, Makros, generierte und mehrzeilig ungewöhnlich formatierte Deklarationen können vom Index abweichen. Die Originaldatei bleibt maßgeblich; die Taktikliste ist kein formaler Abhängigkeitsbeweis.
