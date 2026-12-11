# ContinuousSpectralCertificate.lean

- Quelle: [eigen/ssz/ergaenzungen/operatoren/979416dd77cf/ContinuousSpectralCertificate.lean](../../eigen/ssz/ergaenzungen/operatoren/979416dd77cf/ContinuousSpectralCertificate.lean)
- Herkunft im Arbeitsbestand: `beweise/adjudikation-v4/abnahme/ContinuousSpectralCertificate.lean`; Zuordnung: SSZ-Ergänzung: operatoren.
- SHA-256: `979416dd77cf1c4282e9e8f204bee74dacb8a1802e7731d2b92d0a5dc4d71d67`; Arbeitsstand (mtime, UTC): `2026-11-25T03:34:21.522294+00:00`.
- Git-Metadaten für die exakten Bytes: kein identischer Git-Blob mit Datierung in der geprüften Pfadhistorie belegt.
- Autoren und Lizenz: [Rollen und Grenzen](../../AUTHORS.md), [Lizenz nach Bereich](../LIZENZEN.md); keine Einzelurheberschaft aus Dateidatum abgeleitet.
- Importzeilen: `Mathlib`
- Namespace-Zeilen: `ContinuousSpectralCertificate`

## Prüfstatus dieser Fassung

Die Zuordnung gilt für bytegleichen Quelltext im unten genannten Laufkontext, nicht automatisch für einen abweichenden Importgraphen.

| Lauf | Status | Geprüfte Quellstelle | Beleg |
|---|---|---|---|
| Strichter Replay 10.12. | `STRICT_FULL`; 47 Theorem-Einträge | [`ContinuousSpectralCertificate`](../../eigen/ssz/ergaenzungen/operatoren/979416dd77cf/ContinuousSpectralCertificate.lean) | [Quittung](../../forschung/belege/quittung.json) · [Rohlog](../../forschung/belege/replay-20261211/logs/SSZ-Operatoren__ContinuousSpectralCertificate.compile.log) · [Theorem-Typen](../../forschung/belege/replay-20261211/typen/SSZ-Operatoren__ContinuousSpectralCertificate.json) |

## Fachliche Einordnung

Die Originalsignaturen und Beweisskripte dieser SSZ-Fassung stehen unten; siehe die [SSZ-Leseführung nach Forschungsstrang](../SSZ.md). Ein Vergleich mit einem byteverschiedenen Stand darf gemeinsame Satznamen nicht als Gleichheitsbeleg benutzen.

## Einzelaussagen

### `bddBelow_coe` · lemma

[Original, Zeile 40](../../eigen/ssz/ergaenzungen/operatoren/979416dd77cf/ContinuousSpectralCertificate.lean#L40). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
lemma bddBelow_coe (Q : Finset ℝ) : BddBelow (↑Q : Set ℝ)
```

Im Beweisskript sichtbar: `rcases` (zerlegt eine Fall-, Existenz- oder Produktstruktur); `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen); `exact` (übergibt einen expliziten Beweisterm).

### `quadForm_smul` · lemma

[Original, Zeile 67](../../eigen/ssz/ergaenzungen/operatoren/979416dd77cf/ContinuousSpectralCertificate.lean#L67). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
lemma quadForm_smul (A : E →L[ℝ] E) (t : ℝ) (u : E) :
    ⟪t • u, A (t • u)⟫_ℝ = t * t * ⟪u, A u⟫_ℝ
```

Im Beweisskript sichtbar: `rw` (schreibt mit angegebenen Gleichheiten um); `ring` (normalisiert Polynomidentitäten).

### `norm_ne_zero_of_ne_zero` · lemma

[Original, Zeile 73](../../eigen/ssz/ergaenzungen/operatoren/979416dd77cf/ContinuousSpectralCertificate.lean#L73). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
lemma norm_ne_zero_of_ne_zero {u : E} (hu : u ≠ 0) : ‖u‖ ≠ 0
```

Im Beweisskript sichtbar: `intro` (führt Voraussetzungen oder gebundene Variablen ein); `rw` (schreibt mit angegebenen Gleichheiten um); `exact` (übergibt einen expliziten Beweisterm).

### `norm_smul_inv_self` · lemma

[Original, Zeile 79](../../eigen/ssz/ergaenzungen/operatoren/979416dd77cf/ContinuousSpectralCertificate.lean#L79). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
lemma norm_smul_inv_self {u : E} (hu : u ≠ 0) : ‖(‖u‖⁻¹ : ℝ) • u‖ = 1
```

Im Beweisskript sichtbar: `rw` (schreibt mit angegebenen Gleichheiten um).

### `rayleighMin_bddBelow` · lemma

[Original, Zeile 86](../../eigen/ssz/ergaenzungen/operatoren/979416dd77cf/ContinuousSpectralCertificate.lean#L86). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
lemma rayleighMin_bddBelow (A : E →L[ℝ] E) :
    BddBelow ((fun u => ⟪u, A u⟫_ℝ) '' {u : E | ‖u‖ = 1})
```

Im Beweisskript sichtbar: `rfl` (nutzt definitorische Gleichheit); `rw` (schreibt mit angegebenen Gleichheiten um); `rcases` (zerlegt eine Fall-, Existenz- oder Produktstruktur); `linarith` (verknüpft lineare Gleichungen/Ungleichungen).

### `rayleighMin_le` · lemma

[Original, Zeile 100](../../eigen/ssz/ergaenzungen/operatoren/979416dd77cf/ContinuousSpectralCertificate.lean#L100). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
lemma rayleighMin_le (A : E →L[ℝ] E) {u : E} (hu : ‖u‖ = 1) :
    rayleighMin A ≤ ⟪u, A u⟫_ℝ
```

Im Beweisskript sichtbar: `exact` (übergibt einen expliziten Beweisterm).

### `rayleighMin_le_quotient` · lemma

[Original, Zeile 105](../../eigen/ssz/ergaenzungen/operatoren/979416dd77cf/ContinuousSpectralCertificate.lean#L105). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
lemma rayleighMin_le_quotient (A : E →L[ℝ] E) {u : E} (hu : u ≠ 0) :
    rayleighMin A ≤ ⟪u, A u⟫_ℝ / ‖u‖ ^ 2
```

Im Beweisskript sichtbar: `field_simp` (beseitigt Nenner unter den erforderlichen Nichtnullbedingungen); `rw` (schreibt mit angegebenen Gleichheiten um).

### `le_rayleighMin_of_forall` · lemma

[Original, Zeile 115](../../eigen/ssz/ergaenzungen/operatoren/979416dd77cf/ContinuousSpectralCertificate.lean#L115). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
lemma le_rayleighMin_of_forall (A : E →L[ℝ] E) {c : ℝ}
    (hglob : ∀ u : E, c * ‖u‖ ^ 2 ≤ ⟪u, A u⟫_ℝ) (hne : ∃ w : E, ‖w‖ = 1) :
    c ≤ rayleighMin A
```

Im Beweisskript sichtbar: `rfl` (nutzt definitorische Gleichheit); `rw` (schreibt mit angegebenen Gleichheiten um); `simpa` (vereinfacht Ziel und Zeugen bzw. Annahmen vor dem Abgleich).

### `rayleighMin_ge_iff` · theorem

[Original, Zeile 129](../../eigen/ssz/ergaenzungen/operatoren/979416dd77cf/ContinuousSpectralCertificate.lean#L129). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem rayleighMin_ge_iff (A : E →L[ℝ] E) (c : ℝ) (hne : ∃ w : E, ‖w‖ = 1) :
    c ≤ rayleighMin A ↔ ∀ u : E, c * ‖u‖ ^ 2 ≤ ⟪u, A u⟫_ℝ
```

Im Beweisskript sichtbar: `constructor` (zerlegt das Ziel über seine Konstruktoren); `intro` (führt Voraussetzungen oder gebundene Variablen ein); `rcases` (zerlegt eine Fall-, Existenz- oder Produktstruktur); `subst` (eliminiert eine Variable über eine Gleichheit); `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen); `rwa` (schreibt um und benutzt eine passende Annahme); `exact` (übergibt einen expliziten Beweisterm).

### `rayleighMin_le_of_eigenvalue` · theorem

[Original, Zeile 147](../../eigen/ssz/ergaenzungen/operatoren/979416dd77cf/ContinuousSpectralCertificate.lean#L147). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem rayleighMin_le_of_eigenvalue (A : E →L[ℝ] E) (μ : ℝ)
    (h : ∃ v : E, v ≠ 0 ∧ A v = μ • v) : rayleighMin A ≤ μ
```

Im Beweisskript sichtbar: `rw` (schreibt mit angegebenen Gleichheiten um); `field_simp` (beseitigt Nenner unter den erforderlichen Nichtnullbedingungen).

### `rayleighMin_eq_of_rayleighAssumption` · theorem

[Original, Zeile 172](../../eigen/ssz/ergaenzungen/operatoren/979416dd77cf/ContinuousSpectralCertificate.lean#L172). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem rayleighMin_eq_of_rayleighAssumption (A : E →L[ℝ] E) {μ : ℝ}
    (h : RayleighAssumption A μ) (hne : ∃ w : E, ‖w‖ = 1) :
    rayleighMin A = μ
```

Kein beschriebener Taktiktreffer. Der exakte Term bzw. das weitere Skript steht an der Originalstelle.

### `gridCert_le` · lemma

[Original, Zeile 181](../../eigen/ssz/ergaenzungen/operatoren/979416dd77cf/ContinuousSpectralCertificate.lean#L181). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
lemma gridCert_le (A : E →L[ℝ] E) {G : Finset E} {u : E} (hu : u ∈ G) :
    gridCert A G ≤ ⟪u, A u⟫_ℝ
```

Im Beweisskript sichtbar: `rfl` (nutzt definitorische Gleichheit); `exact` (übergibt einen expliziten Beweisterm).

### `rayleighMin_le_gridCert` · theorem

[Original, Zeile 190](../../eigen/ssz/ergaenzungen/operatoren/979416dd77cf/ContinuousSpectralCertificate.lean#L190). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem rayleighMin_le_gridCert (A : E →L[ℝ] E) {G : Finset E} (hG : G.Nonempty)
    (hunit : ∀ u ∈ G, ‖u‖ = 1) : rayleighMin A ≤ gridCert A G
```

Im Beweisskript sichtbar: `rw` (schreibt mit angegebenen Gleichheiten um); `exact` (übergibt einen expliziten Beweisterm).

### `lipGate` · theorem

[Original, Zeile 208](../../eigen/ssz/ergaenzungen/operatoren/979416dd77cf/ContinuousSpectralCertificate.lean#L208). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem lipGate (A : E →L[ℝ] E) {G : Finset E} {L h : ℝ} (hL : 0 ≤ L)
    (hunit : ∀ u ∈ G, ‖u‖ = 1)
    (hcover : ∀ w : E, ‖w‖ = 1 → ∃ g ∈ G, dist w g ≤ h)
    (hLip : ∀ w₁ w₂ : E, ‖w₁‖ = 1 → ‖w₂‖ = 1 →
        |⟪w₁, A w₁⟫_ℝ - ⟪w₂, A w₂⟫_ℝ| ≤ L * dist w₁ w₂)
    (hatt : ∃ v : E, ‖v‖ = 1 ∧ rayleighMin A = ⟪v, A v⟫_ℝ) :
    rayleighMin A ≥ gridCert A G - L * h
```

Im Beweisskript sichtbar: `calc` (verkettet Gleichheiten oder Ungleichungen); `linarith` (verknüpft lineare Gleichungen/Ungleichungen).

### `A2_apply` · lemma

[Original, Zeile 236](../../eigen/ssz/ergaenzungen/operatoren/979416dd77cf/ContinuousSpectralCertificate.lean#L236). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
lemma A2_apply (u : EuclideanSpace ℝ (Fin 2)) :
    A2 u = (u 1) • EuclideanSpace.single 1 (1:ℝ)
```

Im Beweisskript sichtbar: `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen).

### `quadForm_A2` · lemma

[Original, Zeile 241](../../eigen/ssz/ergaenzungen/operatoren/979416dd77cf/ContinuousSpectralCertificate.lean#L241). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
lemma quadForm_A2 (u : EuclideanSpace ℝ (Fin 2)) : ⟪u, A2 u⟫_ℝ = (u 1) ^ 2
```

Im Beweisskript sichtbar: `rw` (schreibt mit angegebenen Gleichheiten um).

### `single11_apply` · lemma

[Original, Zeile 245](../../eigen/ssz/ergaenzungen/operatoren/979416dd77cf/ContinuousSpectralCertificate.lean#L245). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
lemma single11_apply : (EuclideanSpace.single 1 (1:ℝ) : EuclideanSpace ℝ (Fin 2)) 1 = 1
```

Im Beweisskript sichtbar: `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen).

### `norm_single_one` · lemma

[Original, Zeile 249](../../eigen/ssz/ergaenzungen/operatoren/979416dd77cf/ContinuousSpectralCertificate.lean#L249). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
lemma norm_single_one (i : Fin 2) :
    ‖(EuclideanSpace.single i (1:ℝ) : EuclideanSpace ℝ (Fin 2))‖ = 1
```

Im Beweisskript sichtbar: `rw` (schreibt mit angegebenen Gleichheiten um); `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen); `exact` (übergibt einen expliziten Beweisterm); `rcases` (zerlegt eine Fall-, Existenz- oder Produktstruktur); `linarith` (verknüpft lineare Gleichungen/Ungleichungen).

### `single_one_ne_zero` · lemma

[Original, Zeile 263](../../eigen/ssz/ergaenzungen/operatoren/979416dd77cf/ContinuousSpectralCertificate.lean#L263). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
lemma single_one_ne_zero (i : Fin 2) :
    EuclideanSpace.single i (1:ℝ) ≠ (0 : EuclideanSpace ℝ (Fin 2))
```

Im Beweisskript sichtbar: `intro` (führt Voraussetzungen oder gebundene Variablen ein); `rw` (schreibt mit angegebenen Gleichheiten um); `norm_num` (wertet exakte Zahlenarithmetik und Vergleiche aus).

### `A2_apply_e0` · lemma

[Original, Zeile 271](../../eigen/ssz/ergaenzungen/operatoren/979416dd77cf/ContinuousSpectralCertificate.lean#L271). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
lemma A2_apply_e0 :
    A2 (EuclideanSpace.single 0 (1:ℝ)) = (0:ℝ) • EuclideanSpace.single 0 (1:ℝ)
```

Im Beweisskript sichtbar: `rw` (schreibt mit angegebenen Gleichheiten um); `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen).

### `A2_rayleighAssumption` · lemma

[Original, Zeile 278](../../eigen/ssz/ergaenzungen/operatoren/979416dd77cf/ContinuousSpectralCertificate.lean#L278). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
lemma A2_rayleighAssumption : RayleighAssumption A2 0
```

Im Beweisskript sichtbar: `rw` (schreibt mit angegebenen Gleichheiten um); `simpa` (vereinfacht Ziel und Zeugen bzw. Annahmen vor dem Abgleich).

### `rayleighMin_A2_eq_zero` · lemma

[Original, Zeile 286](../../eigen/ssz/ergaenzungen/operatoren/979416dd77cf/ContinuousSpectralCertificate.lean#L286). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
lemma rayleighMin_A2_eq_zero : rayleighMin A2 = 0
```

Kein beschriebener Taktiktreffer. Der exakte Term bzw. das weitere Skript steht an der Originalstelle.

### `gridCert_A2_pos` · theorem

[Original, Zeile 292](../../eigen/ssz/ergaenzungen/operatoren/979416dd77cf/ContinuousSpectralCertificate.lean#L292). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem gridCert_A2_pos {G : Finset (EuclideanSpace ℝ (Fin 2))} (hG : G.Nonempty)
    (hmiss : ∀ u ∈ G, u 1 ≠ 0) : 0 < gridCert A2 G
```

Im Beweisskript sichtbar: `rw` (schreibt mit angegebenen Gleichheiten um); `exact` (übergibt einen expliziten Beweisterm); `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen).

### `negativeProbe` · theorem

[Original, Zeile 319](../../eigen/ssz/ergaenzungen/operatoren/979416dd77cf/ContinuousSpectralCertificate.lean#L319). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem negativeProbe {G : Finset (EuclideanSpace ℝ (Fin 2))} (hG : G.Nonempty)
    (hmiss : ∀ u ∈ G, u 1 ≠ 0) :
    0 < gridCert A2 G ∧ ¬ (rayleighMin A2 ≥ gridCert A2 G)
```

Im Beweisskript sichtbar: `intro` (führt Voraussetzungen oder gebundene Variablen ein); `rw` (schreibt mit angegebenen Gleichheiten um); `exact` (übergibt einen expliziten Beweisterm).

### `negativeProbeExplicit` · theorem

[Original, Zeile 331](../../eigen/ssz/ergaenzungen/operatoren/979416dd77cf/ContinuousSpectralCertificate.lean#L331). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem negativeProbeExplicit :
    0 < gridCert A2 {EuclideanSpace.single 1 (1:ℝ)} ∧
    rayleighMin A2 = 0 ∧
    ¬ (rayleighMin A2 ≥ gridCert A2 {EuclideanSpace.single 1 (1:ℝ)})
```

Im Beweisskript sichtbar: `rw` (schreibt mit angegebenen Gleichheiten um); `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen); `norm_num` (wertet exakte Zahlenarithmetik und Vergleiche aus); `intro` (führt Voraussetzungen oder gebundene Variablen ein).

### `weylInsufficient` · theorem

[Original, Zeile 350](../../eigen/ssz/ergaenzungen/operatoren/979416dd77cf/ContinuousSpectralCertificate.lean#L350). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem weylInsufficient :
    ∃ v : EuclideanSpace ℝ (Fin 2), v ≠ 0 ∧ A2 v = (1:ℝ) • v ∧ rayleighMin A2 < 1
```

Im Beweisskript sichtbar: `rw` (schreibt mit angegebenen Gleichheiten um); `norm_num` (wertet exakte Zahlenarithmetik und Vergleiche aus).

## Methodengrenze

Quelltextindex, kein Lean-Parser: Bindungen aus dem Modulkontext, Makros, generierte und mehrzeilig ungewöhnlich formatierte Deklarationen können vom Index abweichen. Die Originaldatei bleibt maßgeblich; die Taktikliste ist kein formaler Abhängigkeitsbeweis.
