# ReferenceQuantumWalk.lean

- Quelle: [eigen/ssz/ergaenzungen/traversal-segmente/df9043f7f249/ReferenceQuantumWalk.lean](../../eigen/ssz/ergaenzungen/traversal-segmente/df9043f7f249/ReferenceQuantumWalk.lean)
- Herkunft im Arbeitsbestand: `physics/mathverify-physics-scope.t81uujdg/diagnostics/ReferenceQuantumWalk.lean`; Zuordnung: SSZ-Ergänzung: traversal-segmente.
- SHA-256: `df9043f7f249dc6ef42caffa436cb990be73a8be86a0821c3ae3d0ee60149284`; Arbeitsstand (mtime, UTC): `2026-11-24T11:07:49.679372+00:00`.
- Git-Metadaten für die exakten Bytes: kein identischer Git-Blob mit Datierung in der geprüften Pfadhistorie belegt.
- Autoren und Lizenz: [Rollen und Grenzen](../../AUTHORS.md), [Lizenz nach Bereich](../LIZENZEN.md); keine Einzelurheberschaft aus Dateidatum abgeleitet.
- Importzeilen: `Mathlib`
- Namespace-Zeilen: `ReferenceQuantumWalk`

## Prüfstatus dieser Fassung

Die Zuordnung gilt für bytegleichen Quelltext im unten genannten Laufkontext, nicht automatisch für einen abweichenden Importgraphen.

| Lauf | Status | Geprüfte Quellstelle | Beleg |
|---|---|---|---|
| Strichter Replay 10.12. | `STRICT_FULL`; 14 Theorem-Einträge | [`ReferenceQuantumWalk`](../../eigen/ssz/ergaenzungen/traversal-segmente/df9043f7f249/ReferenceQuantumWalk.lean) | [Quittung](../../forschung/belege/quittung.json) · [Rohlog](../../forschung/belege/replay-20261211/logs/SSZ-Uhr__ReferenceQuantumWalk.compile.log) · [Theorem-Typen](../../forschung/belege/replay-20261211/typen/SSZ-Uhr__ReferenceQuantumWalk.json) |

## Fachliche Einordnung

Die Originalsignaturen und Beweisskripte dieser SSZ-Fassung stehen unten; siehe die [SSZ-Leseführung nach Forschungsstrang](../SSZ.md). Ein Vergleich mit einem byteverschiedenen Stand darf gemeinsame Satznamen nicht als Gleichheitsbeleg benutzen.

## Einzelaussagen

### `coin_two_sided` · theorem

[Original, Zeile 13](../../eigen/ssz/ergaenzungen/traversal-segmente/df9043f7f249/ReferenceQuantumWalk.lean#L13). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem coin_two_sided (θ : ℝ) : (coin θ)ᴴ * coin θ = 1 ∧ coin θ * (coin θ)ᴴ = 1
```

Im Beweisskript sichtbar: `constructor` (zerlegt das Ziel über seine Konstruktoren); `ext` (reduziert Gleichheit auf komponentenweise Gleichheit); `apply` (reduziert das Ziel auf die Prämissen eines Beweisterms); `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen); `nlinarith` (verknüpft auch nichtlineare algebraische Fakten).

### `density_coin` · theorem

[Original, Zeile 34](../../eigen/ssz/ergaenzungen/traversal-segmente/df9043f7f249/ReferenceQuantumWalk.lean#L34). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem density_coin (θ : ℝ) (v : Fin 2 → ℂ) : density ((coin θ).mulVec v) = density v
```

Im Beweisskript sichtbar: `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen).

### `probability_update` · theorem

[Original, Zeile 41](../../eigen/ssz/ergaenzungen/traversal-segmente/df9043f7f249/ReferenceQuantumWalk.lean#L41). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem probability_update {X : Type*} [Fintype X] (l r : X ≃ X) (θ : X → ℝ) (ψ : State X) :
    probability (update l r θ ψ) = probability ψ
```

Im Beweisskript sichtbar: `calc` (verkettet Gleichheiten oder Ungleichungen); `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen); `rw` (schreibt mit angegebenen Gleichheiten um); `rfl` (nutzt definitorische Gleichheit).

### `update_reversible` · theorem

[Original, Zeile 54](../../eigen/ssz/ergaenzungen/traversal-segmente/df9043f7f249/ReferenceQuantumWalk.lean#L54). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem update_reversible {X : Type*} (l r : X ≃ X) (θ : X → ℝ) :
    Function.LeftInverse (undo l r θ) (update l r θ) ∧
    Function.RightInverse (undo l r θ) (update l r θ)
```

Im Beweisskript sichtbar: `constructor` (zerlegt das Ziel über seine Konstruktoren); `intro` (führt Voraussetzungen oder gebundene Variablen ein); `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen).

### `ntimes_probability` · theorem

[Original, Zeile 71](../../eigen/ssz/ergaenzungen/traversal-segmente/df9043f7f249/ReferenceQuantumWalk.lean#L71). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem ntimes_probability {X : Type*} [Fintype X] (l r : X ≃ X)
    (θ : ℕ → X → ℝ) (ψ : State X) (n : ℕ) :
    probability (Nat.rec ψ (fun j v => update l r (θ j) v) n) = probability ψ
```

Im Beweisskript sichtbar: `rfl` (nutzt definitorische Gleichheit); `exact` (übergibt einen expliziten Beweisterm).

### `locality_on_integers` · theorem

[Original, Zeile 79](../../eigen/ssz/ergaenzungen/traversal-segmente/df9043f7f249/ReferenceQuantumWalk.lean#L79). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem locality_on_integers (θ : ℤ → ℝ) (ψ : State ℤ) (x : ℤ)
    (hl : ψ (x-1) = 0) (hr : ψ (x+1) = 0) :
    update (fun z => z-1) (fun z => z+1) θ ψ x = 0
```

Im Beweisskript sichtbar: `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen).

## Methodengrenze

Quelltextindex, kein Lean-Parser: Bindungen aus dem Modulkontext, Makros, generierte und mehrzeilig ungewöhnlich formatierte Deklarationen können vom Index abweichen. Die Originaldatei bleibt maßgeblich; die Taktikliste ist kein formaler Abhängigkeitsbeweis.
