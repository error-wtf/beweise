# FLRWLapseEquivalence.lean

- Quelle: [eigen/ssz-verwandt/kosmologie/f9429adea477/FLRWLapseEquivalence.lean](../../eigen/ssz-verwandt/kosmologie/f9429adea477/FLRWLapseEquivalence.lean)
- Herkunft im Arbeitsbestand: `physics/master-research.rn14LQaH/m3/cosmo/FLRWLapseEquivalence.lean`; Zuordnung: SSZ-Bezug: kosmologie.
- SHA-256: `f9429adea4779db650c8e4fce39d8e179d012ce89a0b958c9451c053ae562871`; Arbeitsstand (mtime, UTC): `2026-11-24T14:57:46.479918+00:00`.
- Git-Metadaten für die exakten Bytes: kein identischer Git-Blob mit Datierung in der geprüften Pfadhistorie belegt.
- Autoren und Lizenz: [Rollen und Grenzen](../../AUTHORS.md), [Lizenz nach Bereich](../LIZENZEN.md); keine Einzelurheberschaft aus Dateidatum abgeleitet.
- Importzeilen: `Mathlib`
- Namespace-Zeilen: `FLRWLapse`

## Prüfstatus dieser Fassung

Die Zuordnung gilt für bytegleichen Quelltext im unten genannten Laufkontext, nicht automatisch für einen abweichenden Importgraphen.

| Lauf | Status | Geprüfte Quellstelle | Beleg |
|---|---|---|---|
| Strichter Replay 10.12. | `STRICT_FULL`; 27 Theorem-Einträge | [`FLRWLapseEquivalence`](../../eigen/ssz-verwandt/kosmologie/f9429adea477/FLRWLapseEquivalence.lean) | [Quittung](../../forschung/belege/quittung.json) · [Rohlog](../../forschung/belege/replay-20261210/logs/SSZ-Verwandt__FLRWLapseEquivalence.compile.log) · [Theorem-Typen](../../forschung/belege/replay-20261210/typen/SSZ-Verwandt__FLRWLapseEquivalence.json) |
| SSZ-verwandter Quellreplay | `SSZ_BUILD_WITH_QUERIES`; 6 Axiomabfragen | [`FLRWLapseEquivalence`](../../eigen/ssz-verwandt/kosmologie/f9429adea477/FLRWLapseEquivalence.lean) | [Quittung](../../evidence/ssz-verwandt/receipt.json) · [Rohlog](../../evidence/ssz-verwandt/FLRWLapseEquivalence.log) |

Benannte transitive Axiome im Replay der SSZ-verwandten Quellen (kein Ersatz für die Signaturprüfung):

- `FLRWLapse.acoustic_angle`: `propext`, `Classical.choice`, `Quot.sound`.
- `FLRWLapse.flrw_quadratic_pullback`: `propext`, `Classical.choice`, `Quot.sound`.
- `FLRWLapse.normalization`: `propext`, `Classical.choice`, `Quot.sound`.
- `FLRWLapse.proper_hubble`: `propext`, `Classical.choice`, `Quot.sound`.
- `FLRWLapse.strictMono_time`: `propext`, `Classical.choice`, `Quot.sound`.
- `FLRWLapse.wrong_angle_factor`: `propext`, `Classical.choice`, `Quot.sound`.

## Fachliche Einordnung

Kettenregel für Eigenzeit und Koordinatenzeit mit positiver Lapse; der zusätzliche Winkelterm reagiert auf gemischte physische und komovierende Längen. Diese Identitäten entscheiden keine kosmologische Dynamik.

## Einzelaussagen

### `strictMono_time` · theorem

[Original, Zeile 9](../../eigen/ssz-verwandt/kosmologie/f9429adea477/FLRWLapseEquivalence.lean#L9). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem strictMono_time (τ N : ℝ → ℝ)
    (hτ : ∀ t, HasDerivAt τ (N t) t) (hN : ∀ t, 0 < N t) : StrictMono τ
```

Im Beweisskript sichtbar: `apply` (reduziert das Ziel auf die Prämissen eines Beweisterms); `intro` (führt Voraussetzungen oder gebundene Variablen ein); `rw` (schreibt mit angegebenen Gleichheiten um); `exact` (übergibt einen expliziten Beweisterm).

### `proper_hubble` · theorem

[Original, Zeile 17](../../eigen/ssz-verwandt/kosmologie/f9429adea477/FLRWLapseEquivalence.lean#L17). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem proper_hubble (a τ : ℝ → ℝ) (t N v : ℝ) (hN : 0 < N)
    (ha : 0 < a (τ t)) (hτ : HasDerivAt τ N t) (hv : HasDerivAt a v (τ t)) :
    deriv (a ∘ τ) t / (N * a (τ t)) = v / a (τ t)
```

Im Beweisskript sichtbar: `rw` (schreibt mit angegebenen Gleichheiten um); `field_simp` (beseitigt Nenner unter den erforderlichen Nichtnullbedingungen).

### `flrw_quadratic_pullback` · theorem

[Original, Zeile 24](../../eigen/ssz-verwandt/kosmologie/f9429adea477/FLRWLapseEquivalence.lean#L24). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem flrw_quadratic_pullback (a τ : ℝ → ℝ) (t N : ℝ)
    (hτ : HasDerivAt τ N t) (dt spatialSq : ℝ) :
    -(deriv τ t * dt)^2 + (a (τ t))^2 * spatialSq =
      -N^2 * dt^2 + (a (τ t))^2 * spatialSq
```

Im Beweisskript sichtbar: `rw` (schreibt mit angegebenen Gleichheiten um); `ring` (normalisiert Polynomidentitäten).

### `normalization` · theorem

[Original, Zeile 32](../../eigen/ssz-verwandt/kosmologie/f9429adea477/FLRWLapseEquivalence.lean#L32). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem normalization (om rad ol : ℝ) :
    Real.sqrt (rad * (1 + 0)^4 + om * (1 + 0)^3 + ol) = 1 ↔ rad + om + ol = 1
```

Im Beweisskript sichtbar: `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen); `constructor` (zerlegt das Ziel über seine Konstruktoren); `intro` (führt Voraussetzungen oder gebundene Variablen ein); `rw` (schreibt mit angegebenen Gleichheiten um); `norm_num` (wertet exakte Zahlenarithmetik und Vergleiche aus); `simpa` (vereinfacht Ziel und Zeugen bzw. Annahmen vor dem Abgleich).

### `acoustic_angle` · theorem

[Original, Zeile 49](../../eigen/ssz-verwandt/kosmologie/f9429adea477/FLRWLapseEquivalence.lean#L49). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem acoustic_angle (a rs chi : ℝ) (ha : 0 < a) (hc : 0 < chi) :
    (a * rs) / (a * chi) = rs / chi
```

Im Beweisskript sichtbar: `field_simp` (beseitigt Nenner unter den erforderlichen Nichtnullbedingungen).

### `wrong_angle_factor` · theorem

[Original, Zeile 54](../../eigen/ssz-verwandt/kosmologie/f9429adea477/FLRWLapseEquivalence.lean#L54). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem wrong_angle_factor (z rs chi : ℝ) (hz : 0 ≤ z) (hc : 0 < chi) :
    rs / (chi / (1 + z)) = (1 + z) * (rs / chi)
```

Im Beweisskript sichtbar: `linarith` (verknüpft lineare Gleichungen/Ungleichungen); `field_simp` (beseitigt Nenner unter den erforderlichen Nichtnullbedingungen).

## Methodengrenze

Quelltextindex, kein Lean-Parser: Bindungen aus dem Modulkontext, Makros, generierte und mehrzeilig ungewöhnlich formatierte Deklarationen können vom Index abweichen. Die Originaldatei bleibt maßgeblich; die Taktikliste ist kein formaler Abhängigkeitsbeweis.
