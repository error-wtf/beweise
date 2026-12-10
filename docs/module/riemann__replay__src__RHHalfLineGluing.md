# RHHalfLineGluing.lean

- Quelle: [eigen/riemann/replay/src/RHHalfLineGluing.lean](../../eigen/riemann/replay/src/RHHalfLineGluing.lean)
- Herkunft im Arbeitsbestand: `beweise/track_D_work/runs/C/RHHalfLineGluing.lean`; Zuordnung: RH: frischer Reproduktionssatz.
- SHA-256: `eac5a1bafbd9c2e47249dbdb8e115563c2b78fa8ad04aed7274cebafd6774c8e`; Arbeitsstand (mtime, UTC): `2026-11-25T17:19:19+00:00`.
- Git-Metadaten für die exakten Bytes: kein identischer Git-Blob mit Datierung in der geprüften Pfadhistorie belegt.
- Autoren und Lizenz: [Rollen und Grenzen](../../AUTHORS.md), [Lizenz nach Bereich](../LIZENZEN.md); keine Einzelurheberschaft aus Dateidatum abgeleitet.
- Importzeilen: `VolterraCore`, `GreenOrientation`
- Namespace-Zeilen: `RHHalfLineGluing`

## Prüfstatus dieser Fassung

Die Zuordnung gilt für bytegleichen Quelltext im unten genannten Laufkontext, nicht automatisch für einen abweichenden Importgraphen.

| Lauf | Status | Geprüfte Quellstelle | Beleg |
|---|---|---|---|
| Strichter Replay 10.12. | `STRICT_FULL`; 6 Theorem-Einträge | [`RHHalfLineGluing`](../../eigen/riemann/replay/src/RHHalfLineGluing.lean) | [Quittung](../../forschung/belege/quittung.json) · [Rohlog](../../forschung/belege/replay-20261210/logs/RH-Eigen__RHHalfLineGluing.compile.log) · [Theorem-Typen](../../forschung/belege/replay-20261210/typen/RH-Eigen__RHHalfLineGluing.json) |
| RH-Replay 03.12. | `RH_BUILD_ONLY` | [`RHHalfLineGluing`](../../eigen/riemann/replay/src/RHHalfLineGluing.lean) | [Quittung](../../evidence/replay-rh/receipt.json) · [Rohlog](../../evidence/replay-rh/RHHalfLineGluing.log) |
| RH-Replay 02.12. | `RH_BUILD_ONLY` | [`RHHalfLineGluing`](../../eigen/riemann/replay/src/RHHalfLineGluing.lean) | [Quittung](../../evidence/rh-20261202/receipt.json) · [Rohlog](../../evidence/rh-20261202/RHHalfLineGluing.log) |

## Fachliche Einordnung

Vergleicht Amplitude, Impuls und Spur am Ursprung nach Reflexion. Der Vorzeichenwechsel der Ableitung ist gerade die Stelle, an der Übergangs- und Auswärtskonventionen auseinandergehen.

## Einzelaussagen

### `reflected_amplitude_derivative` · theorem

[Original, Zeile 15](../../eigen/riemann/replay/src/RHHalfLineGluing.lean#L15). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem reflected_amplitude_derivative {u : ℝ → ℂ} {du : ℂ} {t : ℝ}
    (h : HasDerivAt u du (-t)) : HasDerivAt (fun x => u (-x)) (-du) t
```

Im Beweisskript sichtbar: `simpa` (vereinfacht Ziel und Zeugen bzw. Annahmen vor dem Abgleich).

### `reflected_momentum` · theorem

[Original, Zeile 19](../../eigen/riemann/replay/src/RHHalfLineGluing.lean#L19). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem reflected_momentum {p : ℝ → ℝ} {u : ℝ → ℂ} {du : ℂ} {t : ℝ}
    (hp : p (-t) = -p t) (h : HasDerivAt u du (-t)) :
    momentum p (fun x => u (-x)) t = -momentum p u (-t)
```

Im Beweisskript sichtbar: `rw` (schreibt mit angegebenen Gleichheiten um); `ring` (normalisiert Polynomidentitäten).

### `matched_origin_trace` · theorem

[Original, Zeile 27](../../eigen/riemann/replay/src/RHHalfLineGluing.lean#L27). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem matched_origin_trace {θ : ℝ → ℂ} {α : ℂ} (p : ℝ → ℝ) (q P : ℝ)
    (hI : Integrable (fun (y : ℝ) => Complex.exp (I*α*y) * θ y) volume)
    (hzero : ∫ y : ℝ, Complex.exp (I*α*y) * θ y = 0) :
    trace q P 0 (volterraUminus θ α 0) (-momentum p (volterraUminus θ α) 0) =
      trace q P 0 (volterraUplus θ α 0) (momentum p (volterraUplus θ α) 0)
```

Im Beweisskript sichtbar: `rw` (schreibt mit angegebenen Gleichheiten um); `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen).

### `same_sign_outward_not_cancellation` · theorem

[Original, Zeile 38](../../eigen/riemann/replay/src/RHHalfLineGluing.lean#L38). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem same_sign_outward_not_cancellation {ML MR EL ER : ℝ → ℝ} {left right : ℝ}
    (hL : ∀ R ≥ 0, EL R = ML R - ML 0) (hR : ∀ R ≥ 0, ER R = MR R - MR 0)
    (hML : Tendsto ML atTop (𝓝 0)) (hMR : Tendsto MR atTop (𝓝 0))
    (hEL : Tendsto EL atTop (𝓝 left)) (hER : Tendsto ER atTop (𝓝 right))
    (matchOrigin : ML 0 = MR 0) (hpos : 0 < right) :
    left = right ∧ 0 < left+right
```

Im Beweisskript sichtbar: `exact` (übergibt einen expliziten Beweisterm); `linarith` (verknüpft lineare Gleichungen/Ungleichungen).

## Methodengrenze

Quelltextindex, kein Lean-Parser: Bindungen aus dem Modulkontext, Makros, generierte und mehrzeilig ungewöhnlich formatierte Deklarationen können vom Index abweichen. Die Originaldatei bleibt maßgeblich; die Taktikliste ist kein formaler Abhängigkeitsbeweis.
