import Mathlib

/-!
# Analytische Schranken zur Segmentierung von π (V25): Spiralquotient, N-Eck, Abbruchbedingung, Paper-Modelle

**Bewiesen am 19.12.2026.** Alle 31 Aussagen des am 18.12.2026 eingefrorenen Skeletts sind ohne `sorry` bewiesen. Eine davon,
`paper_cutoff_insoluble`, nur mit der zusätzlich nötigen Voraussetzung `0 < s₀`: Die eingefrorene Fassung ohne diese Voraussetzung
ist falsch (für negatives `s₀` kippt die Ungleichung; Widerlegung in `SpiralScalingBoundsErratum`).

Beweise: ZCode (Orchestrierung und eigene Beweise). Ein nicht kompilierender Entwurf des Beweisagenten D2 war Ausgangspunkt;
seine Schlüsse bei `tanh_upper`, beim strengen Fall von `Π`, bei `spiralPi_err_le` und bei der oberen Schranke von
`spiralPi_err_bounds` waren fehlerhaft und sind ersetzt (Änderungsprotokoll Nr. 27). Maßgeblich sind die Typen im
Satzregister des Repos, nicht dieser Text.

Analytische Untersuchung zu „Segmented Spacetime – π and φ as Structural Constants" (18.12.2026).
Drei Modelle von `π_eff`, getrennt nach ihrer Herkunft:

* **Modell S (Spiralquotient).** `Π(k) = 2·U(π)/D` mit der Bogenlänge `U(π)` einer Halbdrehung der
  logarithmischen Spirale `r = e^{kθ}` und dem euklidischen Abstand `D = e^{kπ} + 1` ihrer Endpunkte.
  (Das Paper setzt `D = e^{kπ} − 1`, die Radiendifferenz; dadurch entsteht der behauptete Pol bei `k = 0`.)
  Es gilt `2 < Π(k) < π` für alle `k > 0`, `Π` ist streng fallend, `lim_{k→0} Π = π`, `lim_{k→∞} Π = 2`,
  und der Fehler ist auf `(0, k_φ]` beidseitig durch Vielfache von `k²` geschrankt.
* **Modell P (N-Eck).** `π_eff(N) = N·sin(π/N)` — Umfang/Durchmesser des einbeschriebenen regulären
  `N`-Ecks, die geometrisch konsistente Lesart von `C(N)/(2R(N))`; zweiter Ordnung in `1/N`.
* **Modelle des Papers (E: S. 5, C: S. 7).** `4φe^{−λN}` und `N s₀/(2R₀e^{λN})` konvergieren nicht
  gegen `π` (Grenzwert `0`), das Inkrementkriterium wird in ihrem Schweif trivial erfüllt.

Die Abbruchbedingung `s₀·φ^{−n} ≥ ℓ ⟺ n ≤ log_φ(s₀/ℓ)` hängt an der freien Ausgangslänge `s₀`; die
Paper-Fassung `φⁿs₀ ≤ ℓ` ist für `0 < s₀` und `ℓ < s₀` unerfüllbar. Keine Aussage dieses Moduls stützt eine
universelle Grenze „42". `2φ ≠ π` (relative Abweichung 3,0 %).

Nicht behauptet: dass eines der Modelle die Physik beschreibt. Aussagen: HERMES / ZCode, 18.12.2026 (eingefroren);
Beweise: 19.12.2026. -/

open Filter Real
open scoped Topology
-- Notation `φ` = `Real.goldenRatio` (Mathlib-Scope `goldenRatio`; `open Real` allein aktiviert sie nicht).
open scoped goldenRatio

set_option autoImplicit false

namespace CarmenCore.V25.Bounds

/-! ### Definitionen -/

/-- Normierter Spiralquotient `Π(k) = 2·U(π)/D = (2√(1+k²)/k)·tanh(kπ/2)`. -/
noncomputable def spiralPi (k : ℝ) : ℝ := 2 * Real.sqrt (1 + k ^ 2) / k * Real.tanh (Real.pi * k / 2)

/-- Goldene Vierteldrehung: der Radius wächst pro Vierteldrehung um den Faktor `φ` (`e^{k_φ·π/2} = φ`). -/
noncomputable def kGolden : ℝ := 2 * Real.log φ / Real.pi

/-- Modell P: Umfang/Durchmesser des einbeschriebenen regulären `N`-Ecks. -/
noncomputable def piEffPolygon (N : ℕ) : ℝ := (N : ℝ) * Real.sin (Real.pi / N)

/-- Modell E (Paper S. 5 mit `λ = ln φ`): `π_eff(N) = 4φ·e^{−λN} = 4φ^{1−N}`. -/
noncomputable def piEffExp (N : ℕ) : ℝ := 4 * φ * Real.exp (-(Real.log φ) * (N : ℝ))

/-- Modell C (Paper S. 7): `π_eff(N) = N·s₀/(2R₀·e^{λN})` mit konstantem `s₀`. -/
noncomputable def piEffS7 (s0 R0 lam : ℝ) (N : ℕ) : ℝ :=
  (N : ℝ) * s0 / (2 * R0 * Real.exp (lam * (N : ℝ)))

theorem log_goldenRatio_pos : 0 < Real.log φ := Real.log_pos Real.one_lt_goldenRatio

/-! ### Private Hilfslemmata -/

private lemma hasDerivAt_tanh (x : ℝ) : HasDerivAt Real.tanh (1 - Real.tanh x ^ 2) x := by
  have h : HasDerivAt (fun y : ℝ => Real.sinh y / Real.cosh y) (1 - Real.tanh x ^ 2) x := by
    have h0 := (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) (Real.cosh_pos x).ne'
    have heq : (Real.cosh x * Real.cosh x - Real.sinh x * Real.sinh x) / Real.cosh x ^ 2 =
        1 - Real.tanh x ^ 2 := by
      rw [Real.tanh_eq_sinh_div_cosh]
      have hch : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
      have hsq : Real.cosh x ^ 2 - Real.sinh x ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq x
      field_simp
    rw [heq] at h0
    exact h0
  exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => Real.tanh_eq_sinh_div_cosh y)

private lemma tendsto_tanh_div_id_zero_right :
    Tendsto (fun t : ℝ => Real.tanh t / t) (𝓝[>] 0) (𝓝 1) := by
  have hhd : HasDerivAt Real.tanh 1 0 := by
    simpa [Real.tanh_zero] using hasDerivAt_tanh 0
  have hstep := HasDerivAt.tendsto_slope_zero_right hhd
  have heq : (fun t : ℝ => Real.tanh t / t) =
      fun t => t⁻¹ • (Real.tanh (0 + t) - Real.tanh 0) := by
    funext t
    simp only [Real.tanh_zero, sub_zero, zero_add, smul_eq_mul]
    ring
  rw [heq]
  exact hstep

private lemma tendsto_sin_div_id_zero_right :
    Tendsto (fun t : ℝ => Real.sin t / t) (𝓝[>] 0) (𝓝 1) := by
  have hhd : HasDerivAt Real.sin 1 0 := by
    simpa [Real.cos_zero] using Real.hasDerivAt_sin 0
  have hstep := HasDerivAt.tendsto_slope_zero_right hhd
  have heq : (fun t : ℝ => Real.sin t / t) =
      fun t => t⁻¹ • (Real.sin (0 + t) - Real.sin 0) := by
    funext t
    simp only [Real.sin_zero, sub_zero, zero_add, smul_eq_mul]
    ring
  rw [heq]
  exact hstep

private lemma ge_of_hasDerivAt_nonneg_Ici {g g' : ℝ → ℝ} {c : ℝ}
    (hd : ∀ t ∈ Set.Ici c, HasDerivAt g (g' t) t)
    (hg' : ∀ t ∈ Set.Ici c, 0 ≤ g' t) {x : ℝ} (hx : c ≤ x) :
    g c ≤ g x := by
  have hmono : MonotoneOn g (Set.Ici c) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := g') (convex_Ici c) ?_ ?_ ?_
    · exact fun t ht => (hd t ht).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      exact (hd t (Set.mem_Ici.mpr ht.le)).hasDerivWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      exact hg' t (Set.mem_Ici.mpr ht.le)
  exact hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx

private lemma ge_of_hasDerivAt_nonneg_Icc {g g' : ℝ → ℝ} {a b : ℝ}
    (hd : ∀ t ∈ Set.Icc a b, HasDerivAt g (g' t) t)
    (hg' : ∀ t ∈ Set.Icc a b, 0 ≤ g' t) {x : ℝ} (hx : x ∈ Set.Icc a b) :
    g a ≤ g x := by
  have hmono : MonotoneOn g (Set.Icc a b) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := g') (convex_Icc a b) ?_ ?_ ?_
    · exact fun t ht => (hd t ht).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      exact (hd t ⟨ht.1.le, ht.2.le⟩).hasDerivWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      exact hg' t ⟨ht.1.le, ht.2.le⟩
  exact hmono (Set.left_mem_Icc.mpr (le_trans hx.1 hx.2)) hx hx.1

private lemma tanh_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ Real.tanh x := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_nonneg (Real.sinh_nonneg_iff.mpr hx) (Real.cosh_pos x).le

private lemma tanh_le_id {x : ℝ} (hx : 0 ≤ x) : Real.tanh x ≤ x := by
  have hd : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt (fun s => s - Real.tanh s) (1 - (1 - Real.tanh t ^ 2)) t :=
    fun t _ => (hasDerivAt_id t).sub (hasDerivAt_tanh t)
  have h := ge_of_hasDerivAt_nonneg_Ici hd (fun t _ => by linarith [sq_nonneg (Real.tanh t)]) hx
  simp only [sub_self, Real.tanh_zero] at h
  linarith

private lemma tanh_lower_aux {x : ℝ} (hx : 0 ≤ x) : x - x ^ 3 / 3 ≤ Real.tanh x := by
  have hd : ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivAt (fun s => Real.tanh s - s + s ^ 3 / 3) (t ^ 2 - Real.tanh t ^ 2) t := by
    intro t _
    have h1 : HasDerivAt (fun s => Real.tanh s - s + s ^ 3 / 3)
        ((1 - Real.tanh t ^ 2) - 1 + ((3 : ℕ) * t ^ (3 - 1)) / 3) t :=
      ((hasDerivAt_tanh t).sub (hasDerivAt_id t)).add ((hasDerivAt_pow 3 t).div_const 3)
    have h2 : (1 - Real.tanh t ^ 2) - 1 + ((3 : ℕ) * t ^ (3 - 1)) / 3 =
        t ^ 2 - Real.tanh t ^ 2 := by
      norm_num
      ring
    rw [h2] at h1
    exact h1
  have h := ge_of_hasDerivAt_nonneg_Ici hd (fun t ht => by
      have h1 : Real.tanh t ≤ t := tanh_le_id ht
      have h2 : Real.tanh t ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ (tanh_nonneg ht) h1 2
      linarith) hx
  simp only [Real.tanh_zero] at h
  linarith

/-- Obere Schranke auf `[0, √3]`: `g' = 2t⁴/3 − t² + tanh²t ≥ 2t⁴/3 − t² + (t − t³/3)² = t⁶/9 ≥ 0`,
denn `0 ≤ t − t³/3 ≤ tanh t` auf diesem Intervall. -/
private lemma tanh_upper_aux {x : ℝ} (hx0 : 0 ≤ x) (hx3 : x ≤ Real.sqrt 3) :
    Real.tanh x ≤ x - x ^ 3 / 3 + 2 * x ^ 5 / 15 := by
  have hd : ∀ t : ℝ, HasDerivAt (fun s => s - s ^ 3 / 3 + 2 * s ^ 5 / 15 - Real.tanh s)
      (2 / 3 * t ^ 4 - t ^ 2 + Real.tanh t ^ 2) t := by
    intro t
    have h1 : HasDerivAt (fun s => s - s ^ 3 / 3 + 2 * s ^ 5 / 15 - Real.tanh s)
        (1 - ((3 : ℕ) * t ^ (3 - 1)) / 3 + 2 * ((5 : ℕ) * t ^ (5 - 1)) / 15 -
          (1 - Real.tanh t ^ 2)) t :=
      (((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 3)).add
        (((hasDerivAt_pow 5 t).const_mul 2).div_const 15)).sub (hasDerivAt_tanh t)
    have h2 : 1 - ((3 : ℕ) * t ^ (3 - 1)) / 3 + 2 * ((5 : ℕ) * t ^ (5 - 1)) / 15 -
        (1 - Real.tanh t ^ 2) = 2 / 3 * t ^ 4 - t ^ 2 + Real.tanh t ^ 2 := by
      norm_num
      ring
    rw [h2] at h1
    exact h1
  have h := ge_of_hasDerivAt_nonneg_Icc (a := 0) (b := Real.sqrt 3) (fun t _ => hd t)
    (fun t ht => by
      have htl : t - t ^ 3 / 3 ≤ Real.tanh t := tanh_lower_aux ht.1
      have ht2 : t ^ 2 ≤ 3 := by
        have h1 : t ^ 2 ≤ (Real.sqrt 3) ^ 2 := (sq_le_sq₀ ht.1 (Real.sqrt_nonneg 3)).mpr ht.2
        rwa [Real.sq_sqrt (by norm_num)] at h1
      have h3 : t ^ 3 ≤ 3 * t := by
        calc t ^ 3 = t ^ 2 * t := by ring
          _ ≤ 3 * t := mul_le_mul_of_nonneg_right ht2 ht.1
      have hnn : 0 ≤ t - t ^ 3 / 3 := by nlinarith
      have hsq : (t - t ^ 3 / 3) ^ 2 ≤ Real.tanh t ^ 2 := pow_le_pow_left₀ hnn htl 2
      have hid : 2 / 3 * t ^ 4 - t ^ 2 + (t - t ^ 3 / 3) ^ 2 = t ^ 6 / 9 := by ring
      have hpos6 : 0 ≤ t ^ 6 := by positivity
      linarith) ⟨hx0, hx3⟩
  simpa [Real.tanh_zero] using h

/-- `1/2 ≤ √3`. -/
private lemma half_le_sqrt_three : 1 / 2 ≤ Real.sqrt 3 := by
  have h : (1 / 2 : ℝ) ^ 2 ≤ 3 := by norm_num
  exact (@Real.le_sqrt (1 / 2) 3 (by norm_num) (by norm_num)).mpr h

/-- Untere Schranke fünfter Ordnung auf `[0, 1/2]`: `tanh t ≥ t − t³/3 + t⁵/10`.
Beweis über `g' = t² − tanh²t − t⁴/2 ≥ t² − U(t)² − t⁴/2 = t⁴·(1/6 − 17t²/45 + 4t⁴/45 − 4t⁶/225) ≥ 0`
mit der oberen Schranke `U(t) = t − t³/3 + 2t⁵/15` aus `tanh_upper_aux`. -/
private lemma tanh_lower5 {x : ℝ} (hx0 : 0 ≤ x) (hx2 : x ≤ 1 / 2) :
    x - x ^ 3 / 3 + x ^ 5 / 10 ≤ Real.tanh x := by
  have hd : ∀ t : ℝ, HasDerivAt (fun s => Real.tanh s - (s - s ^ 3 / 3 + s ^ 5 / 10))
      (t ^ 2 - Real.tanh t ^ 2 - 1 / 2 * t ^ 4) t := by
    intro t
    have h1 : HasDerivAt (fun s => Real.tanh s - (s - s ^ 3 / 3 + s ^ 5 / 10))
        ((1 - Real.tanh t ^ 2) - (1 - ((3 : ℕ) * t ^ (3 - 1)) / 3 + ((5 : ℕ) * t ^ (5 - 1)) / 10)) t :=
      (hasDerivAt_tanh t).sub
        (((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 3)).add
          ((hasDerivAt_pow 5 t).div_const 10))
    have h2 : (1 - Real.tanh t ^ 2) - (1 - ((3 : ℕ) * t ^ (3 - 1)) / 3 + ((5 : ℕ) * t ^ (5 - 1)) / 10) =
        t ^ 2 - Real.tanh t ^ 2 - 1 / 2 * t ^ 4 := by
      norm_num
      ring
    rw [h2] at h1
    exact h1
  have h := ge_of_hasDerivAt_nonneg_Icc (a := 0) (b := 1 / 2) (fun t _ => hd t) (fun t ht => by
      have hU : Real.tanh t ≤ t - t ^ 3 / 3 + 2 * t ^ 5 / 15 :=
        tanh_upper_aux ht.1 (le_trans ht.2 half_le_sqrt_three)
      have hsq : Real.tanh t ^ 2 ≤ (t - t ^ 3 / 3 + 2 * t ^ 5 / 15) ^ 2 :=
        pow_le_pow_left₀ (tanh_nonneg ht.1) hU 2
      have hid : t ^ 2 - (t - t ^ 3 / 3 + 2 * t ^ 5 / 15) ^ 2 - 1 / 2 * t ^ 4 =
          t ^ 4 * (1 / 6 - 17 / 45 * t ^ 2 + 4 / 45 * t ^ 4 - 4 / 225 * t ^ 6) := by ring
      have hm : 0 ≤ t * (1 / 2 - t) := mul_nonneg ht.1 (sub_nonneg.mpr ht.2)
      have hu : t ^ 2 ≤ 1 / 4 := by nlinarith
      have hm2 : 0 ≤ t ^ 2 * (1 / 16 - t ^ 4) :=
        mul_nonneg (sq_nonneg t) (show 0 ≤ 1 / 16 - t ^ 4 by
          nlinarith [sq_nonneg (t ^ 2 - 1 / 4)])
      have hbr : 0 ≤ 1 / 6 - 17 / 45 * t ^ 2 + 4 / 45 * t ^ 4 - 4 / 225 * t ^ 6 := by
        nlinarith [sq_nonneg (t ^ 2)]
      nlinarith [mul_nonneg (sq_nonneg (t ^ 2)) hbr]) ⟨hx0, hx2⟩
  simpa [Real.tanh_zero] using h

private lemma sinh_ge_id {x : ℝ} (hx : 0 ≤ x) : x ≤ Real.sinh x := by
  have hd : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt (fun s => Real.sinh s - s) (Real.cosh t - 1) t :=
    fun t _ => (Real.hasDerivAt_sinh t).sub (hasDerivAt_id t)
  have h := ge_of_hasDerivAt_nonneg_Ici hd (fun t _ => by linarith [Real.one_le_cosh t]) hx
  simp only [Real.sinh_zero] at h
  linarith

private lemma cosh_ge_one_add_sq_half {x : ℝ} (hx : 0 ≤ x) : 1 + x ^ 2 / 2 ≤ Real.cosh x := by
  have hd : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt (fun s => Real.cosh s - 1 - s ^ 2 / 2) (Real.sinh t - t) t := by
    intro t _
    have h1 : HasDerivAt (fun s => Real.cosh s - 1 - s ^ 2 / 2)
        (Real.sinh t - ((2 : ℕ) * t ^ (2 - 1)) / 2) t :=
      ((Real.hasDerivAt_cosh t).sub_const 1).sub ((hasDerivAt_pow 2 t).div_const 2)
    have h2 : Real.sinh t - ((2 : ℕ) * t ^ (2 - 1)) / 2 = Real.sinh t - t := by
      norm_num
    rw [h2] at h1
    exact h1
  have h := ge_of_hasDerivAt_nonneg_Ici hd (fun t ht => by linarith [sinh_ge_id (Set.mem_Ici.mp ht)]) hx
  simp only [Real.cosh_zero] at h
  linarith

private lemma sinh_ge_cubic {x : ℝ} (hx : 0 ≤ x) : x + x ^ 3 / 6 ≤ Real.sinh x := by
  have hd : ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivAt (fun s => Real.sinh s - s - s ^ 3 / 6) (Real.cosh t - 1 - t ^ 2 / 2) t := by
    intro t _
    have h1 : HasDerivAt (fun s => Real.sinh s - s - s ^ 3 / 6)
        (Real.cosh t - 1 - ((3 : ℕ) * t ^ (3 - 1)) / 6) t :=
      ((Real.hasDerivAt_sinh t).sub (hasDerivAt_id t)).sub ((hasDerivAt_pow 3 t).div_const 6)
    have h2 : Real.cosh t - 1 - ((3 : ℕ) * t ^ (3 - 1)) / 6 = Real.cosh t - 1 - t ^ 2 / 2 := by
      norm_num
      ring
    rwa [h2] at h1
  have h := ge_of_hasDerivAt_nonneg_Ici hd (fun t ht => by
      linarith [cosh_ge_one_add_sq_half (Set.mem_Ici.mp ht)]) hx
  simp only [Real.sinh_zero] at h
  linarith

private lemma sin_le_id {x : ℝ} (hx : 0 ≤ x) : Real.sin x ≤ x := by
  rcases hx.eq_or_lt with rfl | hlt
  · simp
  · exact (Real.sin_lt hlt).le

private lemma cos_ge_one_sub_sq_half {x : ℝ} (hx : 0 ≤ x) : 1 - x ^ 2 / 2 ≤ Real.cos x := by
  have hd : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt (fun s => Real.cos s - 1 + s ^ 2 / 2) (t - Real.sin t) t := by
    intro t _
    have h1 : HasDerivAt (fun s => Real.cos s - 1 + s ^ 2 / 2)
        (-Real.sin t + ((2 : ℕ) * t ^ (2 - 1)) / 2) t :=
      ((Real.hasDerivAt_cos t).sub_const 1).add ((hasDerivAt_pow 2 t).div_const 2)
    have h2 : -Real.sin t + ((2 : ℕ) * t ^ (2 - 1)) / 2 = t - Real.sin t := by
      norm_num
      ring
    rwa [h2] at h1
  have h := ge_of_hasDerivAt_nonneg_Ici hd (fun t ht => by
      linarith [sin_le_id (Set.mem_Ici.mp ht)]) hx
  simp only [Real.cos_zero] at h
  linarith

private lemma sin_ge_cubic {x : ℝ} (hx : 0 ≤ x) : x - x ^ 3 / 6 ≤ Real.sin x := by
  have hd : ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivAt (fun s => Real.sin s - s + s ^ 3 / 6) (Real.cos t - 1 + t ^ 2 / 2) t := by
    intro t _
    have h1 : HasDerivAt (fun s => Real.sin s - s + s ^ 3 / 6)
        (Real.cos t - 1 + ((3 : ℕ) * t ^ (3 - 1)) / 6) t :=
      ((Real.hasDerivAt_sin t).sub (hasDerivAt_id t)).add ((hasDerivAt_pow 3 t).div_const 6)
    have h2 : Real.cos t - 1 + ((3 : ℕ) * t ^ (3 - 1)) / 6 = Real.cos t - 1 + t ^ 2 / 2 := by
      norm_num
      ring
    rwa [h2] at h1
  have h := ge_of_hasDerivAt_nonneg_Ici hd (fun t ht => by
      linarith [cos_ge_one_sub_sq_half (Set.mem_Ici.mp ht)]) hx
  simp only [Real.sin_zero] at h
  linarith

private lemma spiralPi_pos {k : ℝ} (hk : 0 < k) : 0 < spiralPi k := by
  unfold spiralPi
  have h1 : 0 < 2 * Real.sqrt (1 + k ^ 2) / k := by positivity
  have h2 : 0 < Real.tanh (Real.pi * k / 2) := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.mpr (by positivity)) (Real.cosh_pos _)
  exact mul_pos h1 h2

private lemma tanh_ge_div_sqrt {x : ℝ} (hx : 0 ≤ x) : x / Real.sqrt (1 + x ^ 2) ≤ Real.tanh x := by
  have hsh : x ≤ Real.sinh x := sinh_ge_id hx
  have hch : 0 < Real.cosh x := Real.cosh_pos x
  have hchsq : Real.cosh x ^ 2 = 1 + Real.sinh x ^ 2 := Real.cosh_sq' x
  have hsq : x ^ 2 / (1 + x ^ 2) ≤ Real.tanh x ^ 2 := by
    rw [Real.tanh_eq_sinh_div_cosh, div_pow]
    rw [div_le_div_iff₀ (by positivity) (sq_pos_of_pos hch)]
    rw [hchsq]
    have h1 : x ^ 2 ≤ Real.sinh x ^ 2 := pow_le_pow_left₀ hx hsh 2
    calc x ^ 2 * (1 + Real.sinh x ^ 2) = x ^ 2 + Real.sinh x ^ 2 * x ^ 2 := by ring
      _ ≤ Real.sinh x ^ 2 + Real.sinh x ^ 2 * x ^ 2 := by linarith
      _ = Real.sinh x ^ 2 * (1 + x ^ 2) := by ring
  have hrhs : 0 ≤ Real.tanh x := tanh_nonneg hx
  have hlhs : 0 ≤ x / Real.sqrt (1 + x ^ 2) := div_nonneg hx (Real.sqrt_nonneg _)
  have hsqrt := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_div (sq_nonneg x), Real.sqrt_sq hx, Real.sqrt_sq hrhs] at hsqrt
  exact hsqrt

private lemma sqrt_one_add_sq_le {k : ℝ} : Real.sqrt (1 + k ^ 2) ≤ 1 + k ^ 2 / 2 := by
  rw [Real.sqrt_le_left (by positivity)]
  nlinarith [sq_nonneg (k ^ 2)]

private lemma log_phi_lt_one : Real.log φ < 1 := by
  have hlt : φ < Real.exp 1 := lt_trans Real.goldenRatio_lt_two Real.exp_one_gt_two
  have h := Real.log_lt_log Real.goldenRatio_pos hlt
  rwa [Real.log_exp] at h

/-- Untere Schranke für die Wurzel (gilt für `k² ≤ 1`): aus `(1 + u/2 − u²/8)² = 1 + u + u³(u − 8)/64 ≤ 1 + u`. -/
private lemma sqrt_one_add_sq_ge {k : ℝ} (hk : k ^ 2 ≤ 1) :
    1 + k ^ 2 / 2 - k ^ 4 / 8 ≤ Real.sqrt (1 + k ^ 2) := by
  have hprod : k ^ 6 * (8 - k ^ 2) ≥ 0 :=
    mul_nonneg (by positivity) (by nlinarith [sq_nonneg k])
  have hid : (1 + k ^ 2 / 2 - k ^ 4 / 8) ^ 2 = 1 + k ^ 2 + k ^ 6 * (k ^ 2 - 8) / 64 := by ring
  exact (@Real.le_sqrt _ _ (show 0 ≤ 1 + k ^ 2 / 2 - k ^ 4 / 8 by nlinarith [sq_nonneg (k ^ 2)])
    (by nlinarith [sq_nonneg (k ^ 2)])).mpr (by nlinarith [hprod])

private lemma sqrt_five_lt_nine_quarters : Real.sqrt 5 < 9 / 4 := by
  have h : (5 : ℝ) < (9 / 4) ^ 2 := by norm_num
  exact (Real.sqrt_lt (by norm_num) (by norm_num)).mpr h

/-- `ln φ < 1/2`, also `φ² < e`: `φ² = (3 + √5)/2 < 21/8 < (21/20)²⁰ ≤ e`. -/
private lemma log_phi_lt_half : Real.log φ < 1 / 2 := by
  have hs : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hφ2 : φ ^ 2 = (3 + Real.sqrt 5) / 2 := by
    dsimp only [Real.goldenRatio]
    nlinarith [hs]
  have h1 : (1 + (1 : ℝ) / 20) ^ 20 = Real.exp (((20 : ℕ) : ℝ) * Real.log (1 + 1 / 20)) := by
    rw [Real.exp_nat_mul, Real.exp_log (show (0 : ℝ) < 1 + 1 / 20 by norm_num)]
  have h2 : Real.log (1 + (1 : ℝ) / 20) ≤ 1 / 20 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + 1 / 20 by norm_num)
    linarith
  have h3 : (1 + (1 : ℝ) / 20) ^ 20 ≤ Real.exp 1 := by
    rw [h1]
    exact Real.exp_le_exp.mpr (by nlinarith [h2])
  have h4 : φ ^ 2 < (1 + (1 : ℝ) / 20) ^ 20 := by
    have hn : (21 / 8 : ℝ) < (1 + (1 : ℝ) / 20) ^ 20 := by norm_num
    rw [hφ2]
    linarith [sqrt_five_lt_nine_quarters]
  have hlog := Real.log_lt_log (pow_pos Real.goldenRatio_pos 2) (lt_of_lt_of_le h4 h3)
  rw [Real.log_pow, Real.log_exp] at hlog
  norm_num at hlog
  linarith

/-- `k_φ = 2·ln φ/π < 1/2`, denn `ln φ < 1/2 < 3/4 ≤ π/4`. -/
private lemma kGolden_le_half : kGolden ≤ 1 / 2 := by
  have h1 : Real.log φ ≤ Real.pi / 4 := by
    have h2 : (3 : ℝ) / 4 ≤ Real.pi / 4 := div_le_div_of_nonneg_right Real.pi_gt_three.le (by norm_num)
    linarith [log_phi_lt_half]
  unfold kGolden
  rw [div_le_iff₀ Real.pi_pos]
  nlinarith [h1]

private lemma sqrt_five_gt : (2.15 : ℝ) < Real.sqrt 5 := by
  have hsq : (2.15 : ℝ) ^ 2 < (Real.sqrt 5) ^ 2 := by
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  nlinarith [Real.sqrt_nonneg 5]

private lemma sqrt_five_lt : Real.sqrt 5 < (5 / 2 : ℝ) := by
  have hsq : (Real.sqrt 5) ^ 2 < (5 / 2 : ℝ) ^ 2 := by
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  nlinarith [Real.sqrt_nonneg 5]

private lemma pi_lt_two_phi : Real.pi < 2 * φ := by
  have hpi : Real.pi < 3.15 := Real.pi_lt_d2
  have hphi : 2 * φ = 1 + Real.sqrt 5 := by
    dsimp only [Real.goldenRatio]
    ring
  linarith [sqrt_five_gt]

private lemma cutoff_iff_real (s0 ℓ r : ℝ) (hs0 : 0 < s0) (hℓ : 0 < ℓ) :
    ℓ ≤ s0 * φ ^ (-r) ↔ r ≤ Real.log (s0 / ℓ) / Real.log φ := by
  have hlog : 0 < Real.log φ := Real.log_pos Real.one_lt_goldenRatio
  have hrpos : 0 < φ ^ (-r) := Real.rpow_pos_of_pos Real.goldenRatio_pos (-r)
  have hpos : 0 < s0 * φ ^ (-r) := mul_pos hs0 hrpos
  rw [← Real.log_le_log_iff hℓ hpos, Real.log_mul hs0.ne' hrpos.ne',
    Real.log_rpow Real.goldenRatio_pos, Real.log_div hs0.ne' hℓ.ne', le_div_iff₀ hlog]
  constructor <;> intro h <;> linarith

private lemma cutoff_lt_real (s0 ℓ r : ℝ) (hs0 : 0 < s0) (hℓ : 0 < ℓ) :
    s0 * φ ^ (-r) < ℓ ↔ Real.log (s0 / ℓ) / Real.log φ < r := by
  have hlog : 0 < Real.log φ := Real.log_pos Real.one_lt_goldenRatio
  have hrpos : 0 < φ ^ (-r) := Real.rpow_pos_of_pos Real.goldenRatio_pos (-r)
  have hpos : 0 < s0 * φ ^ (-r) := mul_pos hs0 hrpos
  rw [← Real.log_lt_log_iff hpos hℓ, Real.log_mul hs0.ne' hrpos.ne',
    Real.log_rpow Real.goldenRatio_pos, Real.log_div hs0.ne' hℓ.ne', div_lt_iff₀ hlog]
  constructor <;> intro h <;> linarith

private lemma spiralPi_strictAnti_aux : StrictAntiOn spiralPi (Set.Ioi 0) := by
  have hd : ∀ k ∈ Set.Ioi (0 : ℝ),
      HasDerivAt spiralPi (spiralPi k *
        (-1 / (k * (1 + k ^ 2)) + Real.pi / Real.sinh (Real.pi * k))) k := by
    intro k hk
    have hkpos : 0 < k := Set.mem_Ioi.mp hk
    have h1 : HasDerivAt (fun x : ℝ => 1 + x ^ 2) (2 * k) k := by
      have h := (hasDerivAt_const k (1 : ℝ)).add (hasDerivAt_pow 2 k)
      have heq : 0 + ((2 : ℕ) * k ^ (2 - 1)) = 2 * k := by norm_num
      rw [heq] at h
      exact h
    have h2 : HasDerivAt (fun x : ℝ => Real.sqrt (1 + x ^ 2))
        ((2 * k) / (2 * Real.sqrt (1 + k ^ 2))) k := h1.sqrt (by positivity)
    have h3 : HasDerivAt (fun x : ℝ => 2 * Real.sqrt (1 + x ^ 2))
        (2 * ((2 * k) / (2 * Real.sqrt (1 + k ^ 2)))) k := h2.const_mul 2
    have h4 : HasDerivAt (fun x : ℝ => 2 * Real.sqrt (1 + x ^ 2) / x)
        (((2 * ((2 * k) / (2 * Real.sqrt (1 + k ^ 2)))) * k -
          2 * Real.sqrt (1 + k ^ 2) * 1) / k ^ 2) k :=
      h3.div (hasDerivAt_id k) hkpos.ne'
    have hlin : HasDerivAt (fun x : ℝ => Real.pi * x / 2) (Real.pi * 1 / 2) k :=
      ((hasDerivAt_id k).const_mul Real.pi).div_const 2
    have ht := (hasDerivAt_tanh (Real.pi * k / 2)).comp k hlin
    have hf := h4.mul ht
    have hlog := hf.log (spiralPi_pos hkpos).ne'
    simp only [Function.comp_apply] at hlog
    have hrat : (((2 * ((2 * k) / (2 * Real.sqrt (1 + k ^ 2)))) * k -
          2 * Real.sqrt (1 + k ^ 2) * 1) / k ^ 2 * Real.tanh (Real.pi * k / 2) +
        2 * Real.sqrt (1 + k ^ 2) / k * ((1 - Real.tanh (Real.pi * k / 2) ^ 2) * (Real.pi * 1 / 2))) /
        spiralPi k = -1 / (k * (1 + k ^ 2)) + Real.pi / Real.sinh (Real.pi * k) := by
      dsimp only [spiralPi]
      rw [Real.tanh_eq_sinh_div_cosh]
      have hsh2 : Real.sinh (Real.pi * k) =
          2 * Real.sinh (Real.pi * k / 2) * Real.cosh (Real.pi * k / 2) := by
        conv_lhs => rw [show Real.pi * k = 2 * (Real.pi * k / 2) by ring]
        rw [Real.sinh_two_mul]
      have ht1 : 1 - (Real.sinh (Real.pi * k / 2) / Real.cosh (Real.pi * k / 2)) ^ 2 =
          1 / Real.cosh (Real.pi * k / 2) ^ 2 := by
        have hch := (Real.cosh_pos (Real.pi * k / 2)).ne'
        rw [div_pow, one_sub_div (pow_ne_zero 2 hch), Real.cosh_sq_sub_sinh_sq]
      rw [hsh2, ht1]
      have hch1 : Real.cosh (Real.pi * k / 2) ≠ 0 := (Real.cosh_pos _).ne'
      have hsh1 : Real.sinh (Real.pi * k / 2) ≠ 0 := (Real.sinh_pos_iff.mpr (by positivity)).ne'
      have hsq_ne : Real.sqrt (1 + k ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      field_simp
      rw [Real.sq_sqrt (by positivity)]
      ring
    have hlog' : HasDerivAt (fun x : ℝ => Real.log (spiralPi x))
        ((((2 * ((2 * k) / (2 * Real.sqrt (1 + k ^ 2)))) * k -
          2 * Real.sqrt (1 + k ^ 2) * 1) / k ^ 2 * Real.tanh (Real.pi * k / 2) +
        2 * Real.sqrt (1 + k ^ 2) / k * ((1 - Real.tanh (Real.pi * k / 2) ^ 2) * (Real.pi * 1 / 2))) /
        spiralPi k) k := hlog
    rw [hrat] at hlog'
    have hrec := hlog'.exp
    rw [Real.exp_log (spiralPi_pos hkpos)] at hrec
    have heq : spiralPi =ᶠ[𝓝 k] (fun x : ℝ => Real.exp (Real.log (spiralPi x))) := by
      filter_upwards [Ioi_mem_nhds hkpos] with x hx
      exact (Real.exp_log (spiralPi_pos hx)).symm
    exact hrec.congr_of_eventuallyEq heq
  refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Ioi 0)
    (f' := fun k => spiralPi k * (-1 / (k * (1 + k ^ 2)) + Real.pi / Real.sinh (Real.pi * k))) ?_ ?_ ?_
  · intro k hk
    exact (hd k hk).continuousAt.continuousWithinAt
  · intro k hk
    rw [interior_Ioi] at hk
    exact (hd k hk).hasDerivWithinAt
  · intro k hk
    rw [interior_Ioi] at hk
    have hkpos : 0 < k := Set.mem_Ioi.mp hk
    have hneg : -1 / (k * (1 + k ^ 2)) + Real.pi / Real.sinh (Real.pi * k) < 0 := by
      have hsh_pos : 0 < Real.sinh (Real.pi * k) := Real.sinh_pos_iff.mpr (by positivity)
      have hden_pos : 0 < k * (1 + k ^ 2) := by positivity
      have hsh_lb : Real.pi * k + (Real.pi * k) ^ 3 / 6 ≤ Real.sinh (Real.pi * k) :=
        sinh_ge_cubic (by positivity)
      have hpi3 : 3 < Real.pi := Real.pi_gt_three
      -- pi*k*(1+k²) = pi*k + pi*k³ < pi*k + (pi*k)³/6 <= sinh(pi*k), denn pi² > 6.
      have hπ2 : 6 < Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
      have hk3 : 0 < k ^ 3 := by positivity
      have h1 : Real.pi * (k ^ 3 * 6) < Real.pi * (k ^ 3 * Real.pi ^ 2) :=
        mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hπ2 hk3) Real.pi_pos
      have hlt : Real.pi * k * (1 + k ^ 2) < Real.sinh (Real.pi * k) := by
        nlinarith [h1]
      have hdiv : Real.pi / Real.sinh (Real.pi * k) < 1 / (k * (1 + k ^ 2)) := by
        rw [div_lt_div_iff₀ hsh_pos hden_pos]
        linarith
      have hneg1 : -1 / (k * (1 + k ^ 2)) = -(1 / (k * (1 + k ^ 2))) := neg_div _ _
      linarith
    exact mul_neg_of_pos_of_neg (spiralPi_pos hkpos) hneg

private lemma spiralPi_tendsto_pi_aux : Tendsto spiralPi (𝓝[>] 0) (𝓝 Real.pi) := by
  have hπ : (0 : ℝ) < Real.pi := Real.pi_pos
  have hfun : spiralPi
      = fun k : ℝ => 2 * Real.sqrt (1 + k ^ 2)
          * ((Real.pi / 2) * (Real.tanh (Real.pi * k / 2) / (Real.pi * k / 2))) := by
    funext k
    simp only [spiralPi]
    by_cases hk : k = 0
    · subst hk
      simp
    · have hpi0 : (Real.pi : ℝ) ≠ 0 := Real.pi_ne_zero
      field_simp
  have h1 : Tendsto (fun k : ℝ => 1 + k ^ 2) (𝓝[>] 0) (𝓝 (1 : ℝ)) := by
    have hc : Continuous fun k : ℝ => 1 + k ^ 2 := continuous_const.add (continuous_pow 2)
    simpa using (hc.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  have hsq : Tendsto (fun k : ℝ => 2 * Real.sqrt (1 + k ^ 2)) (𝓝[>] 0) (𝓝 2) := by
    have hcomp : Tendsto (fun k : ℝ => Real.sqrt (1 + k ^ 2)) (𝓝[>] 0) (𝓝 (Real.sqrt (1 : ℝ))) :=
      Filter.Tendsto.sqrt h1
    rw [Real.sqrt_one] at hcomp
    simpa using Tendsto.const_mul (2 : ℝ) hcomp
  have hcomp2 : Tendsto (fun k : ℝ => (Real.pi / 2) * (Real.tanh (Real.pi * k / 2) / (Real.pi * k / 2)))
      (𝓝[>] 0) (𝓝 (Real.pi / 2)) := by
    have hsub : Tendsto (fun k : ℝ => Real.pi * k / 2) (𝓝[>] 0) (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      constructor
      · have hc : Continuous fun k : ℝ => Real.pi * k / 2 := by fun_prop
        simpa using (hc.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
      · exact eventually_mem_nhdsWithin.mono fun k hk =>
          Set.mem_Ioi.mpr (div_pos (mul_pos hπ (Set.mem_Ioi.mp hk)) two_pos)
    have hg := Tendsto.const_mul (Real.pi / 2) tendsto_tanh_div_id_zero_right
    rw [mul_one] at hg
    exact hg.comp hsub
  rw [show (Real.pi : ℝ) = 2 * (Real.pi / 2) from by ring, hfun]
  exact hsq.mul hcomp2

/-! ### Elementare `tanh`-Schranken -/

/-- `tanh x ≥ x − x³/3` für `x ≥ 0` (gilt für alle `x ≥ 0`). -/
theorem tanh_lower (x : ℝ) (hx : 0 ≤ x) : x - x ^ 3 / 3 ≤ Real.tanh x :=
  tanh_lower_aux hx

/-- `tanh x ≤ x − x³/3 + 2x⁵/15` auf `[0, √3]`. -/
theorem tanh_upper (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ Real.sqrt 3) :
    Real.tanh x ≤ x - x ^ 3 / 3 + 2 * x ^ 5 / 15 :=
  tanh_upper_aux hx0 hx1

/-! ### Modell S: Spiralquotient -/

theorem spiralPi_two_lt (k : ℝ) (hk : 0 < k) : 2 < spiralPi k := by
  have hπ : 3 < Real.pi := Real.pi_gt_three
  have hπ2 : 4 < Real.pi ^ 2 := by nlinarith
  have ht : (Real.pi * k / 2) / Real.sqrt (1 + (Real.pi * k / 2) ^ 2) ≤
      Real.tanh (Real.pi * k / 2) := tanh_ge_div_sqrt (by positivity)
  have hden : 0 < Real.sqrt (1 + (Real.pi * k / 2) ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hpi_gt : 2 * Real.sqrt (1 + (Real.pi * k / 2) ^ 2) < Real.pi * Real.sqrt (1 + k ^ 2) := by
    have hsq : (2 * Real.sqrt (1 + (Real.pi * k / 2) ^ 2)) ^ 2 <
        (Real.pi * Real.sqrt (1 + k ^ 2)) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      nlinarith
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq
  have hstep : 2 < 2 * Real.sqrt (1 + k ^ 2) / k *
      ((Real.pi * k / 2) / Real.sqrt (1 + (Real.pi * k / 2) ^ 2)) := by
    calc 2 = 2 * Real.sqrt (1 + (Real.pi * k / 2) ^ 2) / Real.sqrt (1 + (Real.pi * k / 2) ^ 2) := by
          field_simp
      _ < Real.pi * Real.sqrt (1 + k ^ 2) / Real.sqrt (1 + (Real.pi * k / 2) ^ 2) :=
          div_lt_div_of_pos_right hpi_gt hden
      _ = 2 * Real.sqrt (1 + k ^ 2) / k *
          ((Real.pi * k / 2) / Real.sqrt (1 + (Real.pi * k / 2) ^ 2)) := by
          field_simp
  calc 2 < 2 * Real.sqrt (1 + k ^ 2) / k *
        ((Real.pi * k / 2) / Real.sqrt (1 + (Real.pi * k / 2) ^ 2)) := hstep
    _ ≤ 2 * Real.sqrt (1 + k ^ 2) / k * Real.tanh (Real.pi * k / 2) :=
        mul_le_mul_of_nonneg_left ht (by positivity)
    _ = spiralPi k := rfl

theorem spiralPi_lt_pi (k : ℝ) (hk : 0 < k) : spiralPi k < Real.pi := by
  have hle : ∀ t : ℝ, 0 < t → spiralPi t ≤ Real.pi := by
    intro t ht
    have hu0 : Tendsto (fun n : ℕ => t / ((n : ℝ) + 2)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [div_eq_mul_inv] using h1.const_mul t
    have hu : Tendsto (fun n : ℕ => t / ((n : ℝ) + 2)) atTop (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨hu0, Eventually.of_forall fun n => div_pos ht (by positivity)⟩
    have hlim : Tendsto (fun n : ℕ => spiralPi (t / ((n : ℝ) + 2))) atTop (𝓝 Real.pi) :=
      spiralPi_tendsto_pi_aux.comp hu
    refine ge_of_tendsto hlim (Eventually.of_forall fun n => ?_)
    have hlt : t / ((n : ℝ) + 2) < t := by
      rw [div_lt_iff₀ (by positivity)]
      have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      nlinarith
    exact (spiralPi_strictAnti_aux (Set.mem_Ioi.mpr (div_pos ht (by positivity)))
      (Set.mem_Ioi.mpr ht) hlt).le
  have hk2 : 0 < k / 2 := half_pos hk
  exact lt_of_lt_of_le
    (spiralPi_strictAnti_aux (Set.mem_Ioi.mpr hk2) (Set.mem_Ioi.mpr hk) (half_lt_self hk))
    (hle (k / 2) hk2)

/-- `2 < Π(k) < π < 2φ`: kein Spiralparameter liefert das Paper-`π = 2φ`. -/
theorem spiralPi_ne_two_phi (k : ℝ) (hk : 0 < k) : spiralPi k ≠ 2 * φ :=
  ne_of_lt (lt_trans (spiralPi_lt_pi k hk) pi_lt_two_phi)

theorem two_phi_ne_pi : 2 * φ ≠ Real.pi := ne_of_gt pi_lt_two_phi

theorem four_phi_ne_two_pi : 4 * φ ≠ 2 * Real.pi := by
  intro h
  exact two_phi_ne_pi (by linarith)

/-- Globale Fehlerschranke: `0 < π − Π(k) ≤ (π³/12)·k²` für alle `k > 0`. -/
theorem spiralPi_err_le (k : ℝ) (hk : 0 < k) :
    Real.pi - spiralPi k ≤ Real.pi ^ 3 * k ^ 2 / 12 := by
  by_cases hcase : Real.pi * k / 2 ≤ Real.sqrt 3
  · have hsq3 : (Real.pi * k / 2) ^ 2 ≤ 3 :=
      (Real.le_sqrt (by positivity) (by norm_num)).mp hcase
    have hfac : 0 ≤ 1 - Real.pi ^ 2 * k ^ 2 / 12 := by nlinarith
    have ht : Real.pi * k / 2 - (Real.pi * k / 2) ^ 3 / 3 ≤ Real.tanh (Real.pi * k / 2) :=
      tanh_lower (Real.pi * k / 2) (by positivity)
    have hsqrt : 1 ≤ Real.sqrt (1 + k ^ 2) :=
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt (1 + k ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
    have hlow : Real.pi - Real.pi ^ 3 * k ^ 2 / 12 ≤ spiralPi k := by
      have h1 : Real.pi * (1 - Real.pi ^ 2 * k ^ 2 / 12) ≤
          2 * Real.sqrt (1 + k ^ 2) / k * Real.tanh (Real.pi * k / 2) := by
        have hmul := mul_le_mul_of_nonneg_left ht (show 0 ≤ 2 * Real.sqrt (1 + k ^ 2) / k by positivity)
        have hsimp : 2 * Real.sqrt (1 + k ^ 2) / k * (Real.pi * k / 2 - (Real.pi * k / 2) ^ 3 / 3) =
            Real.pi * Real.sqrt (1 + k ^ 2) * (1 - Real.pi ^ 2 * k ^ 2 / 12) := by
          field_simp
          ring
        have hsqrt_mul : Real.pi * (1 - Real.pi ^ 2 * k ^ 2 / 12) ≤
            Real.pi * Real.sqrt (1 + k ^ 2) * (1 - Real.pi ^ 2 * k ^ 2 / 12) := by
          have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsqrt Real.pi_pos.le) hfac
          linarith [mul_comm Real.pi (Real.sqrt (1 + k ^ 2))]
        linarith
      have h2 : Real.pi * (1 - Real.pi ^ 2 * k ^ 2 / 12) = Real.pi - Real.pi ^ 3 * k ^ 2 / 12 := by
        ring
      unfold spiralPi
      linarith
    linarith
  · push Not at hcase
    have hsq3 : 3 ≤ (Real.pi * k / 2) ^ 2 := by
      have h := pow_le_pow_left₀ (Real.sqrt_nonneg 3) hcase.le 2
      rwa [Real.sq_sqrt (by norm_num)] at h
    have hgt : Real.pi ≤ Real.pi ^ 3 * k ^ 2 / 12 := by
      -- Aus `3 ≤ (πk/2)²` folgt `1 ≤ π²k²/12` (nicht strikt: am Rand `πk/2 = √3` steht Gleichheit).
      have h1 : 1 ≤ Real.pi ^ 2 * k ^ 2 / 12 := by nlinarith [hsq3]
      calc Real.pi = Real.pi * 1 := (mul_one _).symm
        _ ≤ Real.pi * (Real.pi ^ 2 * k ^ 2 / 12) := mul_le_mul_of_nonneg_left h1 Real.pi_pos.le
        _ = Real.pi ^ 3 * k ^ 2 / 12 := by ring
    linarith [spiralPi_pos hk]

/-- Polynomungleichung hinter der oberen Schranke von `spiralPi_err_bounds` (für `0 ≤ k`, `k² ≤ 1/4`):
`(1 + k²/2 − k⁴/8)(1 − π²k²/12 + π⁴k⁴/160) ≥ 1 − (π²/12 − 1/2)k²`.
Die Differenz ist `k⁴·(π⁴/160 − π²/24 − 1/8) + k⁶·(π⁴/320 + π²/96) − π⁴k⁸/1280`; mit `3.14 < π < 3.15` ist
`π⁴/160 − π²/24 − 1/8 ≥ 1/20` und `π⁴k⁸/1280 ≤ (5/64)k⁸ ≤ k⁴/20`. -/
private lemma upper_bound_poly (k : ℝ) (hk2 : k ^ 2 ≤ 1 / 4) (hπlo : (3.14 : ℝ) ^ 2 ≤ Real.pi ^ 2)
    (hπhi : Real.pi ^ 2 ≤ (3.15 : ℝ) ^ 2) :
    1 - (Real.pi ^ 2 / 12 - 1 / 2) * k ^ 2 ≤
      (1 + k ^ 2 / 2 - k ^ 4 / 8) * (1 - Real.pi ^ 2 * k ^ 2 / 12 + Real.pi ^ 4 * k ^ 4 / 160) := by
  have hk4 : k ^ 4 ≤ 1 / 16 := by
    nlinarith [mul_nonneg (sq_nonneg (k ^ 2)) (show 0 ≤ 1 / 4 - k ^ 2 by linarith)]
  have hP : Real.pi ^ 4 ≤ 100 := by nlinarith [mul_le_mul hπhi hπhi (sq_nonneg _) (sq_nonneg _)]
  have hc4 : 1 / 20 ≤ Real.pi ^ 4 / 160 - Real.pi ^ 2 / 24 - 1 / 8 := by
    nlinarith [mul_le_mul hπlo hπlo (sq_nonneg _) (sq_nonneg _)]
  have hbr : 0 ≤ 1 / 20 - 5 / 64 * k ^ 4 := by nlinarith [hk4]
  have s1 : k ^ 4 * (1 / 20) ≤ k ^ 4 * (Real.pi ^ 4 / 160 - Real.pi ^ 2 / 24 - 1 / 8) :=
    mul_le_mul_of_nonneg_left hc4 (by positivity)
  have s2 : 0 ≤ k ^ 6 * (Real.pi ^ 4 / 320 + Real.pi ^ 2 / 96) := by positivity
  have s3 : Real.pi ^ 4 * k ^ 8 / 1280 ≤ 5 / 64 * k ^ 8 := by
    have h : Real.pi ^ 4 * k ^ 8 ≤ 100 * k ^ 8 := mul_le_mul_of_nonneg_right hP (by positivity)
    nlinarith
  have s4 : 0 ≤ k ^ 4 * (1 / 20 - 5 / 64 * k ^ 4) := mul_nonneg (by positivity) hbr
  have hid2 : (1 + k ^ 2 / 2 - k ^ 4 / 8) * (1 - Real.pi ^ 2 * k ^ 2 / 12 + Real.pi ^ 4 * k ^ 4 / 160) -
      (1 - (Real.pi ^ 2 / 12 - 1 / 2) * k ^ 2) =
      k ^ 4 * (Real.pi ^ 4 / 160 - Real.pi ^ 2 / 24 - 1 / 8) +
      k ^ 6 * (Real.pi ^ 4 / 320 + Real.pi ^ 2 / 96) - Real.pi ^ 4 * k ^ 8 / 1280 := by
    ring
  have hCA : Real.pi ^ 4 * k ^ 8 / 1280 ≤
      k ^ 4 * (Real.pi ^ 4 / 160 - Real.pi ^ 2 / 24 - 1 / 8) := by
    nlinarith [s1, s3, s4]
  have hnn : 0 ≤ (1 + k ^ 2 / 2 - k ^ 4 / 8) * (1 - Real.pi ^ 2 * k ^ 2 / 12 + Real.pi ^ 4 * k ^ 4 / 160) -
      (1 - (Real.pi ^ 2 / 12 - 1 / 2) * k ^ 2) := by
    rw [hid2]
    linarith [hCA, s2]
  linarith


/-- Beidseitige Schranke auf `(0, k_φ]`: der Fehler liegt zwischen
`(π³/12 − π/2)k² − (π⁵/120 − π³/24)k⁴ − (π⁵/240)k⁶` und `(π³/12 − π/2)k²`
(zweiter Ordnung in `k`). -/
theorem spiralPi_err_bounds (k : ℝ) (hk0 : 0 < k) (hk1 : k ≤ kGolden) :
    (Real.pi ^ 3 / 12 - Real.pi / 2) * k ^ 2 - (Real.pi ^ 5 / 120 - Real.pi ^ 3 / 24) * k ^ 4 -
        Real.pi ^ 5 / 240 * k ^ 6 ≤ Real.pi - spiralPi k ∧
      Real.pi - spiralPi k ≤ (Real.pi ^ 3 / 12 - Real.pi / 2) * k ^ 2 := by
  constructor
  · have hx_le1 : Real.pi * k / 2 ≤ 1 := by
      have hk_eq : Real.pi * k / 2 ≤ Real.pi * kGolden / 2 := by nlinarith [Real.pi_pos, hk1]
      have hkg : Real.pi * kGolden / 2 = Real.log φ := by
        dsimp only [kGolden]
        field_simp
      linarith [log_phi_lt_one]
    have hx_sqrt3 : Real.pi * k / 2 ≤ Real.sqrt 3 := by
      have h1 : (1 : ℝ) ≤ Real.sqrt 3 :=
        calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
          _ ≤ Real.sqrt 3 := Real.sqrt_le_sqrt (by norm_num)
      linarith
    have ht := tanh_upper (Real.pi * k / 2) (by positivity) hx_sqrt3
    have hsq := sqrt_one_add_sq_le (k := k)
    have hup : spiralPi k ≤ Real.pi - ((Real.pi ^ 3 / 12 - Real.pi / 2) * k ^ 2 -
        (Real.pi ^ 5 / 120 - Real.pi ^ 3 / 24) * k ^ 4 - Real.pi ^ 5 / 240 * k ^ 6) := by
      have h1 : spiralPi k ≤ 2 * (1 + k ^ 2 / 2) / k *
          (Real.pi * k / 2 - (Real.pi * k / 2) ^ 3 / 3 + 2 * (Real.pi * k / 2) ^ 5 / 15) := by
        unfold spiralPi
        have ha : 2 * Real.sqrt (1 + k ^ 2) / k ≤ 2 * (1 + k ^ 2 / 2) / k :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (by norm_num)) hk0.le
        have hx0 : 0 ≤ Real.pi * k / 2 := by positivity
        have h3 : (Real.pi * k / 2) ^ 3 ≤ Real.pi * k / 2 := by
          have hsq_le : (Real.pi * k / 2) ^ 2 ≤ Real.pi * k / 2 := by nlinarith
          have hcu : (Real.pi * k / 2) ^ 3 ≤ (Real.pi * k / 2) ^ 2 := by nlinarith
          linarith
        have hb : 0 ≤ Real.pi * k / 2 - (Real.pi * k / 2) ^ 3 / 3 + 2 * (Real.pi * k / 2) ^ 5 / 15 := by
          have h5 : 0 ≤ 2 * (Real.pi * k / 2) ^ 5 / 15 := by positivity
          linarith
        exact mul_le_mul ha ht (tanh_nonneg hx0) (by positivity)
      have h2 : 2 * (1 + k ^ 2 / 2) / k *
          (Real.pi * k / 2 - (Real.pi * k / 2) ^ 3 / 3 + 2 * (Real.pi * k / 2) ^ 5 / 15) =
          Real.pi - ((Real.pi ^ 3 / 12 - Real.pi / 2) * k ^ 2 -
            (Real.pi ^ 5 / 120 - Real.pi ^ 3 / 24) * k ^ 4 - Real.pi ^ 5 / 240 * k ^ 6) := by
        field_simp
        ring
      linarith
    linarith
  · -- Obere Schranke. Sie ist kleiner als `π³k²/12`; dafür braucht es schärfere untere Schranken für
    -- `√(1+k²)` und `tanh`: `√(1+k²) ≥ 1 + k²/2 − k⁴/8` und `tanh p ≥ p − p³/3 + p⁵/10` (auf `p ≤ 1/2`),
    -- sodass `Π(k) ≥ π·(1 + k²/2 − k⁴/8)(1 − π²k²/12 + π⁴k⁴/160) ≥ π·(1 − (π²/12 − 1/2)k²)`.
    have hk_half : k ≤ 1 / 2 := le_trans hk1 kGolden_le_half
    have hkne : k ≠ 0 := hk0.ne'
    have hm : 0 ≤ k * (1 / 2 - k) := mul_nonneg hk0.le (sub_nonneg.mpr hk_half)
    have hk2 : k ^ 2 ≤ 1 / 4 := by linarith
    have hk4 : k ^ 4 ≤ 1 / 16 := by
      nlinarith [mul_nonneg (sq_nonneg (k ^ 2)) (show 0 ≤ 1 / 4 - k ^ 2 by linarith)]
    have hsL : 1 + k ^ 2 / 2 - k ^ 4 / 8 ≤ Real.sqrt (1 + k ^ 2) :=
      sqrt_one_add_sq_ge (by linarith)
    have hp_le : Real.pi * k / 2 ≤ 1 / 2 := by
      have hkg : Real.pi * kGolden / 2 = Real.log φ := by
        dsimp only [kGolden]
        field_simp
      have h2 : Real.pi * k / 2 ≤ Real.pi * kGolden / 2 := by nlinarith [Real.pi_pos, hk1]
      linarith [log_phi_lt_half]
    have hL : Real.pi * k / 2 - (Real.pi * k / 2) ^ 3 / 3 + (Real.pi * k / 2) ^ 5 / 10 ≤
        Real.tanh (Real.pi * k / 2) := tanh_lower5 (by positivity) hp_le
    have hp0 : 0 ≤ Real.pi * k / 2 := by positivity
    have hp2 : (Real.pi * k / 2) ^ 2 ≤ 1 / 4 := by nlinarith [sq_nonneg (Real.pi * k / 2)]
    have hp3 : (Real.pi * k / 2) ^ 3 ≤ Real.pi * k / 2 * (1 / 4) := by
      calc (Real.pi * k / 2) ^ 3 = Real.pi * k / 2 * (Real.pi * k / 2) ^ 2 := by ring
        _ ≤ Real.pi * k / 2 * (1 / 4) := mul_le_mul_of_nonneg_left hp2 hp0
    have hp5 : 0 ≤ (Real.pi * k / 2) ^ 5 := by positivity
    have hLpos : 0 ≤ Real.pi * k / 2 - (Real.pi * k / 2) ^ 3 / 3 + (Real.pi * k / 2) ^ 5 / 10 := by
      nlinarith
    have hsLpos : 0 ≤ 1 + k ^ 2 / 2 - k ^ 4 / 8 := by nlinarith
    have hprod : (1 + k ^ 2 / 2 - k ^ 4 / 8) *
        (Real.pi * k / 2 - (Real.pi * k / 2) ^ 3 / 3 + (Real.pi * k / 2) ^ 5 / 10) ≤
        Real.sqrt (1 + k ^ 2) * Real.tanh (Real.pi * k / 2) :=
      mul_le_mul hsL hL hLpos (Real.sqrt_nonneg _)
    have hid : 2 / k * ((1 + k ^ 2 / 2 - k ^ 4 / 8) *
        (Real.pi * k / 2 - (Real.pi * k / 2) ^ 3 / 3 + (Real.pi * k / 2) ^ 5 / 10)) =
        Real.pi * ((1 + k ^ 2 / 2 - k ^ 4 / 8) *
          (1 - Real.pi ^ 2 * k ^ 2 / 12 + Real.pi ^ 4 * k ^ 4 / 160)) := by
      field_simp
      ring
    have hπlo : (3.14 : ℝ) ^ 2 ≤ Real.pi ^ 2 :=
      (sq_le_sq₀ (by norm_num) (by linarith [Real.pi_pos])).mpr Real.pi_gt_d2.le
    have hπhi : Real.pi ^ 2 ≤ (3.15 : ℝ) ^ 2 :=
      (sq_le_sq₀ (by linarith [Real.pi_pos]) (by norm_num)).mpr Real.pi_lt_d2.le
    have hpoly := upper_bound_poly k hk2 hπlo hπhi
    have hfin : Real.pi - (Real.pi ^ 3 / 12 - Real.pi / 2) * k ^ 2 ≤ spiralPi k := by
      calc Real.pi - (Real.pi ^ 3 / 12 - Real.pi / 2) * k ^ 2
          = Real.pi * (1 - (Real.pi ^ 2 / 12 - 1 / 2) * k ^ 2) := by ring
        _ ≤ Real.pi * ((1 + k ^ 2 / 2 - k ^ 4 / 8) *
            (1 - Real.pi ^ 2 * k ^ 2 / 12 + Real.pi ^ 4 * k ^ 4 / 160)) :=
            mul_le_mul_of_nonneg_left hpoly Real.pi_pos.le
        _ = 2 / k * ((1 + k ^ 2 / 2 - k ^ 4 / 8) *
            (Real.pi * k / 2 - (Real.pi * k / 2) ^ 3 / 3 + (Real.pi * k / 2) ^ 5 / 10)) := hid.symm
        _ ≤ 2 / k * (Real.sqrt (1 + k ^ 2) * Real.tanh (Real.pi * k / 2)) :=
            mul_le_mul_of_nonneg_left hprod (by positivity)
        _ = spiralPi k := by
            unfold spiralPi
            ring
    linarith

/-- `Π` ist auf `(0, ∞)` streng fallend. -/
theorem spiralPi_strictAnti : StrictAntiOn spiralPi (Set.Ioi 0) :=
  spiralPi_strictAnti_aux

theorem spiralPi_tendsto_pi : Tendsto spiralPi (𝓝[>] 0) (𝓝 Real.pi) :=
  spiralPi_tendsto_pi_aux

theorem spiralPi_tendsto_two : Tendsto spiralPi atTop (𝓝 2) := by
  have h1 : Tendsto (fun k : ℝ => k⁻¹ ^ 2 + 1) atTop (𝓝 1) := by
    have hinv : Tendsto (fun k : ℝ => k⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
    have hsq : Tendsto (fun k : ℝ => k⁻¹ ^ 2) atTop (𝓝 0) := by
      simpa using hinv.pow 2
    simpa using hsq.add tendsto_const_nhds
  have hsq : Tendsto (fun k : ℝ => 2 * Real.sqrt (k⁻¹ ^ 2 + 1)) atTop (𝓝 2) := by
    have hc := Filter.Tendsto.sqrt h1
    rw [Real.sqrt_one] at hc
    simpa using hc.const_mul 2
  have hlin : Tendsto (fun k : ℝ => Real.pi * k / 2) atTop atTop := by
    have hmul : Tendsto (fun k : ℝ => Real.pi * k) atTop atTop :=
      (tendsto_const_mul_atTop_of_pos Real.pi_pos).mpr tendsto_id
    simpa [div_eq_mul_inv] using hmul.atTop_mul_const (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹)
  have hexp0 : Tendsto (fun k : ℝ => Real.exp (-(2 * (Real.pi * k / 2)))) atTop (𝓝 0) := by
    refine Real.tendsto_exp_atBot.comp ?_
    have hneg : Tendsto (fun k : ℝ => (-2 : ℝ) * (Real.pi * k / 2)) atTop atBot :=
      (tendsto_const_mul_atBot_of_neg (by norm_num)).mpr hlin
    simpa [neg_mul] using hneg
  have htanh : Tendsto (fun k : ℝ => Real.tanh (Real.pi * k / 2)) atTop (𝓝 1) := by
    have hrew : (fun k : ℝ => Real.tanh (Real.pi * k / 2)) =
        fun k : ℝ => (1 - Real.exp (-(2 * (Real.pi * k / 2)))) /
          (1 + Real.exp (-(2 * (Real.pi * k / 2)))) := by
      funext k
      have hexp2 : Real.exp (-(2 * (Real.pi * k / 2))) =
          Real.exp (-(Real.pi * k / 2)) * Real.exp (-(Real.pi * k / 2)) := by
        rw [← Real.exp_add]
        congr 1
        ring
      have hmul : Real.exp (Real.pi * k / 2) * Real.exp (-(Real.pi * k / 2)) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      rw [Real.tanh_eq, hexp2, div_eq_div_iff (by positivity) (by positivity)]
      linear_combination (2 * Real.exp (-(Real.pi * k / 2))) * hmul
    rw [hrew]
    have h1sub : Tendsto (fun k : ℝ => 1 - Real.exp (-(2 * (Real.pi * k / 2)))) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hexp0
    have h1add : Tendsto (fun k : ℝ => 1 + Real.exp (-(2 * (Real.pi * k / 2)))) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hexp0
    have hdiv : Tendsto
        (fun k : ℝ => (1 - Real.exp (-(2 * (Real.pi * k / 2)))) /
          (1 + Real.exp (-(2 * (Real.pi * k / 2))))) atTop (𝓝 (1 / 1)) :=
      h1sub.div h1add (by norm_num)
    simpa using hdiv
  have hprod : Tendsto (fun k : ℝ => 2 * Real.sqrt (k⁻¹ ^ 2 + 1) * Real.tanh (Real.pi * k / 2))
      atTop (𝓝 2) := by
    simpa using hsq.mul htanh
  refine hprod.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with k hk
  unfold spiralPi
  have hsq_eq : 1 + k ^ 2 = k ^ 2 * (k⁻¹ ^ 2 + 1) := by field_simp
  rw [hsq_eq, Real.sqrt_mul (sq_nonneg k), Real.sqrt_sq hk.le]
  field_simp

/-- Verfeinerung `k_n = k_φ·φ^{−n}` (Selbstähnlichkeit: der restliche Spiralparameter skaliert mit der
Segmentlänge): der Fehler schrumpft je Stufe um höchstens den Faktor `φ⁻²`. -/
theorem spiralPi_err_refined (n : ℕ) :
    Real.pi - spiralPi (kGolden * φ ^ (-(n : ℝ))) ≤
      (Real.pi ^ 3 / 12 - Real.pi / 2) * kGolden ^ 2 * (φ ^ (-(2 * (n : ℝ)))) := by
  have hkg : 0 < kGolden := by
    dsimp only [kGolden]
    exact div_pos (mul_pos two_pos (Real.log_pos Real.one_lt_goldenRatio)) Real.pi_pos
  have hkn : 0 < kGolden * φ ^ (-(n : ℝ)) :=
    mul_pos hkg (Real.rpow_pos_of_pos Real.goldenRatio_pos _)
  have hle1 : φ ^ (-(n : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos Real.one_lt_goldenRatio.le (neg_nonpos.mpr (Nat.cast_nonneg n))
  have hk_le : kGolden * φ ^ (-(n : ℝ)) ≤ kGolden := by nlinarith
  have hb := (spiralPi_err_bounds (kGolden * φ ^ (-(n : ℝ))) hkn hk_le).2
  have hpow : φ ^ (-(2 * (n : ℝ))) = (φ ^ (-(n : ℝ))) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul Real.goldenRatio_pos.le]
    ring_nf
  rw [hpow]
  have heq : (Real.pi ^ 3 / 12 - Real.pi / 2) * (kGolden * φ ^ (-(n : ℝ))) ^ 2 =
      (Real.pi ^ 3 / 12 - Real.pi / 2) * kGolden ^ 2 * (φ ^ (-(n : ℝ))) ^ 2 := by ring
  linarith

theorem spiralPi_refined_tendsto_pi :
    Tendsto (fun n : ℕ => spiralPi (kGolden * φ ^ (-(n : ℝ)))) atTop (𝓝 Real.pi) := by
  have hinv_lt : φ⁻¹ < 1 := (inv_lt_one₀ Real.goldenRatio_pos).mpr Real.one_lt_goldenRatio
  have hpow0 : Tendsto (fun n : ℕ => (φ⁻¹) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr Real.goldenRatio_pos.le) hinv_lt
  have hk0 : Tendsto (fun n : ℕ => kGolden * φ ^ (-(n : ℝ))) atTop (𝓝 0) := by
    have heq : (fun n : ℕ => kGolden * φ ^ (-(n : ℝ))) = fun n : ℕ => kGolden * (φ⁻¹) ^ n := by
      funext n
      rw [Real.rpow_neg_eq_inv_rpow, Real.rpow_natCast]
    rw [heq]
    simpa using hpow0.const_mul kGolden
  have hk : Tendsto (fun n : ℕ => kGolden * φ ^ (-(n : ℝ))) atTop (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨hk0, Eventually.of_forall fun n => ?_⟩
    have hkg : 0 < kGolden :=
      div_pos (mul_pos two_pos (Real.log_pos Real.one_lt_goldenRatio)) Real.pi_pos
    exact mul_pos hkg (Real.rpow_pos_of_pos Real.goldenRatio_pos _)
  exact spiralPi_tendsto_pi.comp hk

/-! ### Modell P: N-Eck -/

theorem piEffPolygon_lt_pi (N : ℕ) (hN : 2 ≤ N) : piEffPolygon N < Real.pi := by
  unfold piEffPolygon
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hx : 0 < Real.pi / (N : ℝ) := div_pos Real.pi_pos hNpos
  have hlt : Real.sin (Real.pi / (N : ℝ)) < Real.pi / (N : ℝ) := Real.sin_lt hx
  have hmul := mul_lt_mul_of_pos_left hlt hNpos
  have hcancel : (N : ℝ) * (Real.pi / (N : ℝ)) = Real.pi := mul_div_cancel₀ Real.pi hNpos.ne'
  linarith

/-- `0 < π − π_eff(N) ≤ π³/(6N²)`: zweiter Ordnung in `1/N`. -/
theorem piEffPolygon_err_le (N : ℕ) (hN : 2 ≤ N) :
    Real.pi - piEffPolygon N ≤ Real.pi ^ 3 / (6 * (N : ℝ) ^ 2) := by
  unfold piEffPolygon
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hx0 : 0 ≤ Real.pi / (N : ℝ) := (div_pos Real.pi_pos hNpos).le
  have hsin := sin_ge_cubic hx0
  have hmul := mul_le_mul_of_nonneg_left hsin hNpos.le
  have hsimp : (N : ℝ) * (Real.pi / (N : ℝ) - (Real.pi / (N : ℝ)) ^ 3 / 6) =
      Real.pi - Real.pi ^ 3 / (6 * (N : ℝ) ^ 2) := by
    field_simp
  linarith

/-- Ausreichende Segmentenzahl für einen Fehler höchstens `E`: `N ≥ √(π³/(6E))`. -/
theorem piEffPolygon_err_le_of_le (N : ℕ) (hN : 2 ≤ N) {E : ℝ} (hE : 0 < E)
    (hN' : Real.sqrt (Real.pi ^ 3 / (6 * E)) ≤ (N : ℝ)) : Real.pi - piEffPolygon N ≤ E := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsq : Real.pi ^ 3 / (6 * E) ≤ (N : ℝ) ^ 2 :=
    (Real.sqrt_le_left hNpos.le).mp hN'
  have h1 : Real.pi - piEffPolygon N ≤ Real.pi ^ 3 / (6 * (N : ℝ) ^ 2) :=
    piEffPolygon_err_le N hN
  have h2 : Real.pi ^ 3 / (6 * (N : ℝ) ^ 2) ≤ E := by
    rw [div_le_iff₀ (by positivity)]
    have h3 := (div_le_iff₀ (by positivity : 0 < 6 * E)).mp hsq
    linarith
  linarith

/-- Umschriebenes `N`-Eck: obere Schranke. -/
theorem pi_le_piEffCircumscribed (N : ℕ) (hN : 3 ≤ N) : Real.pi ≤ (N : ℝ) * Real.tan (Real.pi / N) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hx_pos : 0 < Real.pi / (N : ℝ) := div_pos Real.pi_pos hNpos
  have hx_le : Real.pi / (N : ℝ) ≤ Real.pi / 3 := by
    rw [div_le_div_iff₀ hNpos (by norm_num)]
    nlinarith [Real.pi_pos]
  have hlt_pi2 : Real.pi / 3 < Real.pi / 2 := by linarith [Real.pi_pos]
  have hx_mem : Real.pi / (N : ℝ) ∈ Set.Icc (0 : ℝ) (Real.pi / 2) :=
    ⟨hx_pos.le, (lt_of_le_of_lt hx_le hlt_pi2).le⟩
  have hd : ∀ t ∈ Set.Icc (0 : ℝ) (Real.pi / 2),
      HasDerivAt (fun s => Real.sin s - s * Real.cos s) (t * Real.sin t) t := by
    intro t _
    have h1 : HasDerivAt (fun s => Real.sin s - s * Real.cos s)
        (Real.cos t - (1 * Real.cos t + t * (-Real.sin t))) t :=
      (Real.hasDerivAt_sin t).sub ((hasDerivAt_id t).mul (Real.hasDerivAt_cos t))
    have h2 : Real.cos t - (1 * Real.cos t + t * (-Real.sin t)) = t * Real.sin t := by ring
    rw [h2] at h1
    exact h1
  have hge : 0 ≤ Real.sin (Real.pi / (N : ℝ)) - (Real.pi / (N : ℝ)) * Real.cos (Real.pi / (N : ℝ)) := by
    have h := ge_of_hasDerivAt_nonneg_Icc hd (fun t ht => mul_nonneg ht.1
      (Real.sin_nonneg_of_mem_Icc ⟨ht.1, le_trans ht.2 (by linarith [Real.pi_pos])⟩)) hx_mem
    simpa [Real.sin_zero] using h
  have hcos : 0 < Real.cos (Real.pi / (N : ℝ)) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], lt_of_le_of_lt hx_le hlt_pi2⟩
  have htan : Real.pi / (N : ℝ) ≤ Real.tan (Real.pi / (N : ℝ)) := by
    rw [Real.tan_eq_sin_div_cos, le_div_iff₀ hcos]
    linarith
  have hmul := mul_le_mul_of_nonneg_left htan hNpos.le
  rw [mul_div_cancel₀ Real.pi hNpos.ne'] at hmul
  exact hmul

theorem piEffPolygon_tendsto_pi : Tendsto piEffPolygon atTop (𝓝 Real.pi) := by
  have hN_r : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hdiv0 : Tendsto (fun N : ℕ => Real.pi / (N : ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hN_r).const_mul Real.pi
  have hdiv : Tendsto (fun N : ℕ => Real.pi / (N : ℝ)) atTop (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨hdiv0, eventually_atTop.mpr ⟨1, fun N hN =>
      div_pos Real.pi_pos (Nat.cast_pos.mpr (by omega))⟩⟩
  have hsin : Tendsto (fun N : ℕ => Real.sin (Real.pi / (N : ℝ)) / (Real.pi / (N : ℝ))) atTop (𝓝 1) :=
    tendsto_sin_div_id_zero_right.comp hdiv
  have hmul : Tendsto (fun N : ℕ => Real.pi * (Real.sin (Real.pi / (N : ℝ)) / (Real.pi / (N : ℝ))))
      atTop (𝓝 Real.pi) := by
    simpa using hsin.const_mul Real.pi
  refine hmul.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
  have hNpos : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega)).ne'
  unfold piEffPolygon
  field_simp

/-! ### Abbruchbedingung -/

/-- Korrigierte Abbruchbedingung: `s₀·φ⁻ⁿ ≥ ℓ` genau für `n ≤ log_φ(s₀/ℓ)` (für `ℓ ≤ s₀`). -/
theorem cutoff_iff (s0 ℓ : ℝ) (hs0 : 0 < s0) (hℓ : 0 < ℓ) (n : ℕ) :
    ℓ ≤ s0 * φ ^ (-(n : ℝ)) ↔ (n : ℝ) ≤ Real.log (s0 / ℓ) / Real.log φ :=
  cutoff_iff_real s0 ℓ (n : ℝ) hs0 hℓ

/-- Die tiefste Stufe, auf der das Segment noch `ℓ` nicht unterschreitet, ist `⌊log_φ(s₀/ℓ)⌋`. -/
theorem cutoff_max (s0 ℓ : ℝ) (hs0 : 0 < s0) (hℓ : 0 < ℓ) :
    ℓ ≤ s0 * φ ^ (-((⌊Real.log (s0 / ℓ) / Real.log φ⌋ : ℝ))) ∧
      s0 * φ ^ (-(((⌊Real.log (s0 / ℓ) / Real.log φ⌋ : ℝ) + 1))) < ℓ :=
  ⟨(cutoff_iff_real s0 ℓ _ hs0 hℓ).mpr (Int.floor_le _),
   (cutoff_lt_real s0 ℓ _ hs0 hℓ).mpr (Int.lt_floor_add_one _)⟩

/-- Die Paper-Fassung `φⁿ·s₀ ≤ ℓ` (S. 8) ist für `0 < s₀` und `ℓ < s₀` durch kein `n` erfüllbar
(die Voraussetzung `0 < s₀` ist nötig; die eingefrorene Fassung ohne sie ist widerlegt). -/
theorem paper_cutoff_insoluble (s0 ℓ : ℝ) (hs0 : 0 < s0) (hs : ℓ < s0) (n : ℕ) :
    ¬ s0 * φ ^ (n : ℝ) ≤ ℓ := by
  intro h
  have h1 : (1 : ℝ) ≤ φ ^ (n : ℝ) := Real.one_le_rpow Real.one_lt_goldenRatio.le (Nat.cast_nonneg n)
  have h2 : s0 ≤ s0 * φ ^ (n : ℝ) := le_mul_of_one_le_right hs0.le h1
  linarith

/-- Keine universelle Tiefe: zu jeder natürlichen Zahl `m` gibt es eine Ausgangslänge mit Abbruchtiefe
größer als `m`; die Tiefe hängt an der freien Größe `s₀`. -/
theorem no_universal_depth (ℓ : ℝ) (hℓ : 0 < ℓ) (m : ℕ) :
    ∃ s0 : ℝ, 0 < s0 ∧ (m : ℝ) < Real.log (s0 / ℓ) / Real.log φ := by
  refine ⟨ℓ * φ ^ ((m : ℝ) + 1), mul_pos hℓ (Real.rpow_pos_of_pos Real.goldenRatio_pos _), ?_⟩
  have hdiv : ℓ * φ ^ ((m : ℝ) + 1) / ℓ = φ ^ ((m : ℝ) + 1) :=
    mul_div_cancel_left₀ _ hℓ.ne'
  rw [hdiv, Real.log_rpow Real.goldenRatio_pos, mul_div_cancel_right₀ _ (Real.log_pos Real.one_lt_goldenRatio).ne']
  linarith

/-! ### Modelle des Papers -/

theorem piEffExp_eq (N : ℕ) : piEffExp N = 4 * φ ^ (1 - (N : ℝ)) := by
  unfold piEffExp
  have h1 : Real.exp (-(Real.log φ) * (N : ℝ)) = φ ^ (-(N : ℝ)) := by
    rw [Real.rpow_def_of_pos Real.goldenRatio_pos]
    congr 1
    ring
  rw [h1, show (4 : ℝ) * φ * φ ^ (-(N : ℝ)) = 4 * (φ ^ (1 : ℝ) * φ ^ (-(N : ℝ))) by
    rw [Real.rpow_one]; ring]
  rw [← Real.rpow_add Real.goldenRatio_pos, sub_eq_add_neg]

/-- Kein ganzzahliges `N` liefert `π`: der Schnitt liegt bei `N = 1 + log_φ(4/π) ≈ 1,50`. -/
theorem piEffExp_ne_pi (N : ℕ) : piEffExp N ≠ Real.pi := by
  rw [piEffExp_eq]
  rcases N with _ | m
  · simp only [Nat.cast_zero, sub_zero, Real.rpow_one]
    linarith [pi_lt_two_phi, Real.goldenRatio_pos]
  · rcases m with _ | k
    · simp only [zero_add, Nat.cast_one, sub_self, Real.rpow_zero, mul_one]
      linarith [Real.pi_lt_four]
    · have hexp : (1 : ℝ) - ((k + 1 + 1 : ℕ) : ℝ) ≤ -1 := by
        push_cast
        linarith
      have hpow : φ ^ (1 - ((k + 1 + 1 : ℕ) : ℝ)) ≤ φ ^ (-1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le Real.one_lt_goldenRatio.le hexp
      rw [Real.rpow_neg_one, Real.inv_goldenRatio] at hpow
      have hphi_inv : -Real.goldenConj = (Real.sqrt 5 - 1) / 2 := by
        dsimp only [Real.goldenConj]
        ring
      have hlt : 4 * (φ ^ (1 - ((k + 1 + 1 : ℕ) : ℝ))) < Real.pi := by
        have h1 : 4 * (φ ^ (1 - ((k + 1 + 1 : ℕ) : ℝ))) ≤ 4 * ((Real.sqrt 5 - 1) / 2) := by linarith
        linarith [sqrt_five_lt, Real.pi_gt_three]
      exact ne_of_lt hlt

theorem piEffExp_tendsto_zero : Tendsto piEffExp atTop (𝓝 0) := by
  unfold piEffExp
  have hlog : 0 < Real.log φ := Real.log_pos Real.one_lt_goldenRatio
  have hlin : Tendsto (fun N : ℕ => -(Real.log φ) * (N : ℝ)) atTop atBot :=
    (tendsto_const_mul_atBot_of_neg (neg_lt_zero.mpr hlog)).mpr tendsto_natCast_atTop_atTop
  have hexp : Tendsto (fun N : ℕ => Real.exp (-(Real.log φ) * (N : ℝ))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp hlin
  simpa using hexp.const_mul (4 * φ)

theorem piEffExp_not_tendsto_pi : ¬ Tendsto piEffExp atTop (𝓝 Real.pi) := by
  intro h
  have heq : (0 : ℝ) = Real.pi := tendsto_nhds_unique piEffExp_tendsto_zero h
  exact Real.pi_ne_zero heq.symm

/-- Modell C strebt für jedes `λ > 0` gegen Null, nicht gegen `π`. -/
theorem piEffS7_tendsto_zero (s0 R0 lam : ℝ) (hs0 : s0 ≠ 0) (hR0 : R0 ≠ 0) (hlam : 0 < lam) :
    Tendsto (piEffS7 s0 R0 lam) atTop (𝓝 0) := by
  have hlin : Tendsto (fun N : ℕ => (N : ℝ) ^ (1 : ℝ) * Real.exp (-lam * (N : ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 lam hlam).comp tendsto_natCast_atTop_atTop
  have hlin' : Tendsto (fun N : ℕ => (N : ℝ) * Real.exp (-lam * (N : ℝ))) atTop (𝓝 0) := by
    simpa [Real.rpow_one] using hlin
  have hrew : piEffS7 s0 R0 lam =
      fun N : ℕ => (s0 / (2 * R0)) * ((N : ℝ) * Real.exp (-lam * (N : ℝ))) := by
    funext N
    unfold piEffS7
    have hn : -lam * (N : ℝ) = -(lam * (N : ℝ)) := by ring
    rw [hn, Real.exp_neg]
    have hexp : Real.exp (lam * (N : ℝ)) ≠ 0 := (Real.exp_pos _).ne'
    field_simp
  rw [hrew]
  simpa using hlin'.const_mul (s0 / (2 * R0))

theorem piEffS7_not_tendsto_pi (s0 R0 lam : ℝ) (hs0 : s0 ≠ 0) (hR0 : R0 ≠ 0) (hlam : 0 < lam) :
    ¬ Tendsto (piEffS7 s0 R0 lam) atTop (𝓝 Real.pi) := by
  intro h
  have heq : (0 : ℝ) = Real.pi := tendsto_nhds_unique (piEffS7_tendsto_zero s0 R0 lam hs0 hR0 hlam) h
  exact Real.pi_ne_zero heq.symm

/-- Das Inkrementkriterium `|π_eff(N+1) − π_eff(N)| < ε` ist in Modell C für jedes `ε > 0` ab einem
Index erfüllt, obwohl `π_eff → 0`: es misst die Konvergenz gegen Null, nicht gegen `π`. -/
theorem piEffS7_increment_eventually (s0 R0 lam ε : ℝ) (hs0 : s0 ≠ 0) (hR0 : R0 ≠ 0) (hlam : 0 < lam)
    (hε : 0 < ε) : ∀ᶠ N in atTop, |piEffS7 s0 R0 lam (N + 1) - piEffS7 s0 R0 lam N| < ε := by
  have h0 := piEffS7_tendsto_zero s0 R0 lam hs0 hR0 hlam
  have h1 : Tendsto (fun N : ℕ => piEffS7 s0 R0 lam (N + 1)) atTop (𝓝 0) :=
    h0.comp (tendsto_add_atTop_nat 1)
  have hdiff : Tendsto (fun N : ℕ => |piEffS7 s0 R0 lam (N + 1) - piEffS7 s0 R0 lam N|) atTop (𝓝 0) := by
    simpa using (h1.sub h0).abs
  exact hdiff.eventually (Iio_mem_nhds hε)

end CarmenCore.V25.Bounds
