import Mathlib
import SegmentationReconstruction
import SpiralScalingBounds

/-!
# Geometrische Rekonstruktion des π-φ-Papers (V25), Teil 2: Ableitungen, Bogenintegral, Skaleninvarianz, Grenzwerte, Fehlerentwicklungen

Dieses Modul beweist die 22 Zielsätze aus `OFFEN_SegmentationReconstruction` (Commit `0f96326`).
Ihre Typen sind unverändert. Beweise von ZCode, 19.12.2026.

Inhalt (logarithmische Spirale `r = R·e^{kθ}`; Bogen-Sehnen-Verhältnis `arcChord R k = Π(k) = 2√(1+k²)/k·tanh(πk/2)`
für `R, k ≠ 0`):

* Ableitung, für `R > 0` Geschwindigkeit `R√(1+k²)e^{kθ}`, Bogenlänge als Integral der Geschwindigkeit, zweite Ableitung,
  Krümmung `κ = 1/(r√(1+k²))`.
* Sehnenlänge als Abstand der Endpunkte, Skaleninvarianz (in `R` und unter `k ↦ −k`), Grenzwerte `Π → π` (`k → 0`)
  und `Π → 2` (`k → ∞`).
* Fehlerentwicklungen für `k → 0⁺`: `(π − Π(k))/k² → π³/12 − π/2` und
  `(π − Π(k) − (π³/12 − π/2)k²)/k⁴ → −(π⁵/120 − π³/24 − π/8)` (Taylorsatz mit Restglied für `tanh` bis zur fünften
  Ordnung, `Real.taylor_tendsto`; Entwicklung von `√(1+k²)`).
* Substitution des Papers `k = λN`: für `N → ∞` gegen 2, nicht gegen π. Inverse Segmentierung `k_N = k₀e^{−λN}`:
  für `N → ∞` gegen π, Fehlerquote `(π − Π(k_N))/e^{−2λN} → (π³/12 − π/2)k₀²`; Spezialfall `λ = ln φ`.

Einordnung: Das sind Aussagen über die Funktion `Π` und Folgen von Parameterwerten. Die inverse Segmentierung ist eine
Arbeitshypothese der Rekonstruktion. Keine Aussage dieses Moduls besagt, dass die Segmentierung die Physik beschreibt,
und keine stützt eine universelle Grenze „42". Aussagen: HERMES / ZCode, 19.12.2026; Beweise: 19.12.2026. -/

open Filter Real MeasureTheory
open scoped Topology
-- Notation `φ` = `Real.goldenRatio` (Mathlib-Scope `goldenRatio`; `open Real` allein aktiviert sie nicht).
open scoped goldenRatio
set_option autoImplicit false

namespace CarmenCore.V25.Reconstruction

open CarmenCore.V25.Bounds

section Hilfslemmata

private lemma arcChord_zero (R : ℝ) : arcChord R 0 = Real.pi := by simp [arcChord]

private lemma arcChord_eq_formula {R k : ℝ} (hk : k ≠ 0) (hR : R ≠ 0) : arcChord R k = spiralPi k :=
  arcChord_eq R k hk hR

private lemma arcChord_null {R k : ℝ} (hR : R = 0) (hk : k ≠ 0) : arcChord R k = 0 := by
  subst hR
  simp [arcChord, arcHalf, chordHalf, hk]

private lemma hasDerivAt_id' (t : ℝ) : HasDerivAt (fun y : ℝ => y) 1 t := hasDerivAt_id t

/-- Multiplikationsregel mit explizit gestellter Funktion (keine punktweise Schreibweise `c * d`). -/
private lemma HasDerivAt.mul' {c d : ℝ → ℝ} {c' d' : ℝ} {x : ℝ} (hc : HasDerivAt c c' x) (hd : HasDerivAt d d' x) :
    HasDerivAt (fun y => c y * d y) (c' * d x + c x * d') x := hc.mul hd

private lemma HasDerivAt.sub' {f g : ℝ → ℝ} {f' g' : ℝ} {x : ℝ} (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun y => f y - g y) (f' - g') x := hf.sub hg

private lemma HasDerivAt.add' {f g : ℝ → ℝ} {f' g' : ℝ} {x : ℝ} (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun y => f y + g y) (f' + g') x := hf.add hg

private lemma hasDerivAt_mul_const (k t : ℝ) : HasDerivAt (fun y : ℝ => k * y) k t := by
  have h : HasDerivAt (fun y : ℝ => k * y) (k * 1) t := HasDerivAt.const_mul k (hasDerivAt_id' t)
  convert h using 1
  ring

private lemma hasDerivAt_cos' (t : ℝ) : HasDerivAt (fun y : ℝ => Real.cos y) (-Real.sin t) t :=
  Real.hasDerivAt_cos t

private lemma hasDerivAt_sin' (t : ℝ) : HasDerivAt (fun y : ℝ => Real.sin y) (Real.cos t) t :=
  Real.hasDerivAt_sin t

private lemma hasDerivAt_pow' (n : ℕ) (t : ℝ) : HasDerivAt (fun y : ℝ => y ^ n) ((n : ℝ) * t ^ (n - 1)) t := by
  have h : HasDerivAt (fun y : ℝ => y ^ n) ((n : ℝ) * t ^ (n - 1) * 1) t := (hasDerivAt_id' t).pow n
  convert h using 1
  ring

private lemma hasDerivAt_exp_scale (k t : ℝ) :
    HasDerivAt (fun y : ℝ => Real.exp (k * y)) (Real.exp (k * t) * k) t :=
  (Real.hasDerivAt_exp (k * t)).comp t (hasDerivAt_mul_const k t)

end Hilfslemmata

/-- Ableitung der Spirale nach dem Winkel. -/
theorem spiral_hasDerivAt (R k θ : ℝ) :
    HasDerivAt (spiral R k)
      (R * Real.exp (k * θ) * (k * Real.cos θ - Real.sin θ),
        R * Real.exp (k * θ) * (k * Real.sin θ + Real.cos θ)) θ := by
  unfold spiral
  refine HasDerivAt.prodMk ?_ ?_
  · have h0 := HasDerivAt.const_mul R (HasDerivAt.mul' (hasDerivAt_exp_scale k θ) (hasDerivAt_cos' θ))
    convert h0 using 1
    · funext y
      ring
    · ring
  · have h0 := HasDerivAt.const_mul R (HasDerivAt.mul' (hasDerivAt_exp_scale k θ) (hasDerivAt_sin' θ))
    convert h0 using 1
    · funext y
      ring
    · ring

/-- Betrag der Ableitung: `R·√(1+k²)·e^{kθ}`. -/
theorem spiral_speed (R k θ : ℝ) (hR : 0 < R) :
    Real.sqrt ((R * Real.exp (k * θ) * (k * Real.cos θ - Real.sin θ)) ^ 2 +
        (R * Real.exp (k * θ) * (k * Real.sin θ + Real.cos θ)) ^ 2) =
      R * Real.sqrt (1 + k ^ 2) * Real.exp (k * θ) := by
  have hnn : 0 ≤ R * Real.sqrt (1 + k ^ 2) * Real.exp (k * θ) := by positivity
  refine (Real.sqrt_eq_iff_mul_self_eq (by positivity) hnn).mpr ?_
  linear_combination (R * Real.exp (k * θ)) ^ 2 * (k ^ 2 + 1) * Real.sin_sq_add_cos_sq θ
    - (R * Real.exp (k * θ)) ^ 2 * Real.sq_sqrt (show 0 ≤ 1 + k ^ 2 by positivity)

/-- Für `R > 0` ist die rechte Seite das Integral der Geschwindigkeit über die Halbdrehung. -/
theorem arcHalf_eq_integral (R k : ℝ) (hk : k ≠ 0) :
    arcHalf R k = ∫ θ in Set.Ioc 0 Real.pi, R * Real.sqrt (1 + k ^ 2) * Real.exp (k * θ) := by
  have hF : ∀ t : ℝ, HasDerivAt (fun t => R * Real.sqrt (1 + k ^ 2) * Real.exp (k * t) / k)
      (R * Real.sqrt (1 + k ^ 2) * Real.exp (k * t)) t := by
    intro t
    have h : HasDerivAt (fun y : ℝ => R * Real.sqrt (1 + k ^ 2) * Real.exp (k * y) / k)
        (R * Real.sqrt (1 + k ^ 2) * (Real.exp (k * t) * k) / k) t :=
      ((hasDerivAt_exp_scale k t).const_mul (R * Real.sqrt (1 + k ^ 2))).div_const k
    convert h using 1
    field_simp [hk]
  have hint : IntervalIntegrable (fun t => R * Real.sqrt (1 + k ^ 2) * Real.exp (k * t)) volume 0 Real.pi :=
    (by fun_prop : Continuous (fun t => R * Real.sqrt (1 + k ^ 2) * Real.exp (k * t))).intervalIntegrable 0 Real.pi
  rw [arcHalf, ← intervalIntegral.integral_of_le Real.pi_pos.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => R * Real.sqrt (1 + k ^ 2) * Real.exp (k * t) / k)
      (f' := fun t => R * Real.sqrt (1 + k ^ 2) * Real.exp (k * t)) (fun t _ => hF t) hint, mul_zero, Real.exp_zero]
  ring

/-- Zweite Ableitung der Spirale (Ableitung der Geschwindigkeit). -/
theorem spiral_deriv_deriv (R k θ : ℝ) :
    HasDerivAt
      (fun t => (R * Real.exp (k * t) * (k * Real.cos t - Real.sin t),
        R * Real.exp (k * t) * (k * Real.sin t + Real.cos t)))
      (R * Real.exp (k * θ) * ((k ^ 2 - 1) * Real.cos θ - 2 * k * Real.sin θ),
        R * Real.exp (k * θ) * ((k ^ 2 - 1) * Real.sin θ + 2 * k * Real.cos θ)) θ := by
  refine HasDerivAt.prodMk ?_ ?_
  · have h0 := HasDerivAt.const_mul R (HasDerivAt.mul' (hasDerivAt_exp_scale k θ)
      (HasDerivAt.sub' (HasDerivAt.const_mul k (hasDerivAt_cos' θ)) (hasDerivAt_sin' θ)))
    convert h0 using 1
    · funext y
      ring
    · ring
  · have h0 := HasDerivAt.const_mul R (HasDerivAt.mul' (hasDerivAt_exp_scale k θ)
      (HasDerivAt.add' (HasDerivAt.const_mul k (hasDerivAt_sin' θ)) (hasDerivAt_cos' θ)))
    convert h0 using 1
    · funext y
      ring
    · ring

/-- Lokale Krümmung der logarithmischen Spirale: `κ = 1/(r·√(1+k²))`. -/
theorem spiral_curvature (R k θ : ℝ) (hR : 0 < R) :
    let r := R * Real.exp (k * θ);
    let c := Real.cos θ;
    let s := Real.sin θ;
    let v1 := r * (k * c - s);
    let v2 := r * (k * s + c);
    let a1 := r * ((k ^ 2 - 1) * c - 2 * k * s);
    let a2 := r * ((k ^ 2 - 1) * s + 2 * k * c);
    |v1 * a2 - v2 * a1| / (Real.sqrt (v1 ^ 2 + v2 ^ 2)) ^ 3 = 1 / (r * Real.sqrt (1 + k ^ 2)) := by
  intro r c s v1 v2 a1 a2
  have hr : r = R * Real.exp (k * θ) := rfl
  have hc : c = Real.cos θ := rfl
  have hs : s = Real.sin θ := rfl
  have hv1 : v1 = r * (k * c - s) := rfl
  have hv2 : v2 = r * (k * s + c) := rfl
  have ha1 : a1 = r * ((k ^ 2 - 1) * c - 2 * k * s) := rfl
  have ha2 : a2 = r * ((k ^ 2 - 1) * s + 2 * k * c) := rfl
  clear_value r c s v1 v2 a1 a2
  subst hv1
  subst hv2
  subst ha1
  subst ha2
  have hr0 : 0 < r := by rw [hr]; positivity
  have hsin : s ^ 2 + c ^ 2 = 1 := by rw [hs, hc]; exact Real.sin_sq_add_cos_sq θ
  have hsum : (r * (k * c - s)) ^ 2 + (r * (k * s + c)) ^ 2 = r ^ 2 * (1 + k ^ 2) := by
    linear_combination r ^ 2 * (1 + k ^ 2) * hsin
  have hcross : r * (k * c - s) * (r * ((k ^ 2 - 1) * s + 2 * k * c)) -
      r * (k * s + c) * (r * ((k ^ 2 - 1) * c - 2 * k * s)) = r ^ 2 * (1 + k ^ 2) := by
    linear_combination r ^ 2 * (1 + k ^ 2) * hsin
  have hnn : 0 ≤ r * (k * c - s) * (r * ((k ^ 2 - 1) * s + 2 * k * c)) -
      r * (k * s + c) * (r * ((k ^ 2 - 1) * c - 2 * k * s)) := by rw [hcross]; positivity
  have hs1 : Real.sqrt ((r * (k * c - s)) ^ 2 + (r * (k * s + c)) ^ 2) = r * Real.sqrt (1 + k ^ 2) := by
    refine (Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)).mpr ?_
    rw [hsum]
    linear_combination -(r ^ 2) * Real.sq_sqrt (show 0 ≤ 1 + k ^ 2 by positivity)
  rw [hs1, abs_of_nonneg hnn, hcross, div_eq_div_iff (by positivity) (by positivity)]
  have hs2 : Real.sqrt (1 + k ^ 2) ^ 2 = 1 + k ^ 2 := Real.sq_sqrt (by positivity)
  linear_combination -(r ^ 3 * Real.sqrt (1 + k ^ 2)) * hs2

theorem chordHalf_eq_dist (R k : ℝ) (hR : 0 ≤ R) :
    chordHalf R k = dist (spiral R k 0) (spiral R k Real.pi) := by
  have h0 : spiral R k 0 = (R, 0) := by simp [spiral]
  have h1 : spiral R k Real.pi = (-(R * Real.exp (k * Real.pi)), 0) := by simp [spiral]
  rw [h0, h1, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  dsimp only
  have hab : |R - -(R * Real.exp (k * Real.pi))| = R + R * Real.exp (k * Real.pi) := by
    rw [sub_neg_eq_add]
    exact abs_of_nonneg (by positivity)
  rw [sub_self, abs_zero, max_eq_left (abs_nonneg _), hab]
  unfold chordHalf
  ring

/-- **Größe:** Skalierung des Radius ändert das Bogen-Sehnen-Verhältnis nicht. -/
theorem arcChord_scale (R c k : ℝ) (hc : c ≠ 0) : arcChord (c * R) k = arcChord R k := by
  rcases eq_or_ne k 0 with rfl | hk
  · rw [arcChord_zero, arcChord_zero]
  rcases eq_or_ne R 0 with rfl | hR
  · rw [show c * (0 : ℝ) = 0 by ring]
  · rw [arcChord_eq_formula hk (mul_ne_zero hc hR), arcChord_eq_formula hk hR]

/-- **Form:** Umkehrung der Wachstumsrichtung (`k ↦ −k`) lässt das Verhältnis unverändert. -/
theorem arcChord_even (R k : ℝ) (hk : k ≠ 0) : arcChord R (-k) = arcChord R k := by
  rcases eq_or_ne R 0 with rfl | hR
  · rw [arcChord_null rfl (neg_ne_zero.mpr hk), arcChord_null rfl hk]
  · rw [arcChord_eq_formula (neg_ne_zero.mpr hk) hR, arcChord_eq_formula hk hR]
    have ht : Real.tanh (Real.pi * (-k) / 2) = -Real.tanh (Real.pi * k / 2) := by
      rw [show Real.pi * (-k) / 2 = -(Real.pi * k / 2) by ring, Real.tanh_neg]
    unfold spiralPi
    rw [ht]
    ring

/-- Kreisgrenzfall. -/
theorem arcChord_limit_pi : Tendsto (arcChord 1) (𝓝[>] 0) (𝓝 Real.pi) := by
  refine Tendsto.congr' ?_ spiralPi_tendsto_pi
  filter_upwards [self_mem_nhdsWithin] with k hk
  exact (arcChord_eq_formula (ne_of_gt hk) one_ne_zero).symm

theorem arcChord_limit_two : Tendsto (arcChord 1) atTop (𝓝 2) := by
  refine Tendsto.congr' ?_ spiralPi_tendsto_two
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with k hk
  exact (arcChord_eq_formula (ne_of_gt hk) one_ne_zero).symm

section Taylor

private lemma contDiff_tanh : ContDiff ℝ ⊤ Real.tanh := by
  have h : ContDiff ℝ ⊤ (fun x : ℝ => Real.sinh x / Real.cosh x) :=
    Real.contDiff_sinh.div Real.contDiff_cosh (fun x => (Real.cosh_pos x).ne')
  have hfun : (fun x : ℝ => Real.tanh x) = (fun x : ℝ => Real.sinh x / Real.cosh x) := by
    funext x
    exact Real.tanh_eq_sinh_div_cosh x
  have h' := h
  rw [← hfun] at h'
  exact h'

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

/-- Iterationsregel: ist die `n`-te Ableitung von `tanh` gleich `Ti ∘ tanh`, so ist die nächste `Ti' · (1 − tanh²)`. -/
private lemma iterDeriv_tanh_succ (n : ℕ) (Ti Ti' : ℝ → ℝ)
    (h : iteratedDeriv n Real.tanh = fun x => Ti (Real.tanh x))
    (hTi : ∀ t, HasDerivAt Ti (Ti' t) t) :
    iteratedDeriv (n + 1) Real.tanh = fun x => Ti' (Real.tanh x) * (1 - Real.tanh x ^ 2) := by
  rw [iteratedDeriv_succ, h]
  funext x
  exact HasDerivAt.deriv ((hTi (Real.tanh x)).comp x (hasDerivAt_tanh x))

private lemma hasDerivAt_T1 (t : ℝ) : HasDerivAt (fun t => 1 - t ^ 2) (-2 * t) t := by
  have h : HasDerivAt (fun t => 1 - t ^ 2) (-((2 : ℝ) * t ^ (2 - 1))) t :=
    HasDerivAt.const_sub 1 (hasDerivAt_pow' 2 t)
  convert h using 1
  ring

private lemma hasDerivAt_T2 (t : ℝ) : HasDerivAt (fun t => 2 * t ^ 3 - 2 * t) (6 * t ^ 2 - 2) t := by
  have h : HasDerivAt (fun t => 2 * t ^ 3 - 2 * t) (2 * ((3 : ℝ) * t ^ (3 - 1)) - 2 * 1) t :=
    HasDerivAt.sub' (HasDerivAt.const_mul 2 (hasDerivAt_pow' 3 t)) (HasDerivAt.const_mul 2 (hasDerivAt_id' t))
  convert h using 1
  ring

private lemma hasDerivAt_T3 (t : ℝ) : HasDerivAt (fun t => -6 * t ^ 4 + 8 * t ^ 2 - 2) (-24 * t ^ 3 + 16 * t) t := by
  have h : HasDerivAt (fun t => -6 * t ^ 4 + 8 * t ^ 2 - 2)
      (-6 * ((4 : ℝ) * t ^ (4 - 1)) + 8 * ((2 : ℝ) * t ^ (2 - 1)) - 0) t :=
    HasDerivAt.sub'
      (HasDerivAt.add' (HasDerivAt.const_mul (-6) (hasDerivAt_pow' 4 t))
        (HasDerivAt.const_mul 8 (hasDerivAt_pow' 2 t))) (hasDerivAt_const t 2)
  convert h using 1
  ring

private lemma hasDerivAt_T4 (t : ℝ) :
    HasDerivAt (fun t => 24 * t ^ 5 - 40 * t ^ 3 + 16 * t) (120 * t ^ 4 - 120 * t ^ 2 + 16) t := by
  have h : HasDerivAt (fun t => 24 * t ^ 5 - 40 * t ^ 3 + 16 * t)
      (24 * ((5 : ℝ) * t ^ (5 - 1)) - 40 * ((3 : ℝ) * t ^ (3 - 1)) + 16 * 1) t :=
    HasDerivAt.add'
      (HasDerivAt.sub' (HasDerivAt.const_mul 24 (hasDerivAt_pow' 5 t))
        (HasDerivAt.const_mul 40 (hasDerivAt_pow' 3 t))) (HasDerivAt.const_mul 16 (hasDerivAt_id' t))
  convert h using 1
  ring

private lemma tanh_d1 : iteratedDeriv 1 Real.tanh = fun x => 1 - Real.tanh x ^ 2 := by
  rw [iteratedDeriv_one]
  funext x
  exact (hasDerivAt_tanh x).deriv

private lemma tanh_d2 : iteratedDeriv 2 Real.tanh = fun x => 2 * Real.tanh x ^ 3 - 2 * Real.tanh x := by
  conv_lhs => rw [show (2 : ℕ) = 1 + 1 from rfl]
  rw [iterDeriv_tanh_succ 1 _ _ tanh_d1 hasDerivAt_T1]
  funext x
  ring

private lemma tanh_d3 : iteratedDeriv 3 Real.tanh = fun x => -6 * Real.tanh x ^ 4 + 8 * Real.tanh x ^ 2 - 2 := by
  conv_lhs => rw [show (3 : ℕ) = 2 + 1 by norm_num]
  rw [iterDeriv_tanh_succ 2 _ _ tanh_d2 hasDerivAt_T2]
  funext x
  ring

private lemma tanh_d4 : iteratedDeriv 4 Real.tanh = fun x => 24 * Real.tanh x ^ 5 - 40 * Real.tanh x ^ 3 + 16 * Real.tanh x := by
  conv_lhs => rw [show (4 : ℕ) = 3 + 1 by norm_num]
  rw [iterDeriv_tanh_succ 3 _ _ tanh_d3 hasDerivAt_T3]
  funext x
  ring

private lemma tanh_d5 : iteratedDeriv 5 Real.tanh =
    fun x => -120 * Real.tanh x ^ 6 + 240 * Real.tanh x ^ 4 - 136 * Real.tanh x ^ 2 + 16 := by
  conv_lhs => rw [show (5 : ℕ) = 4 + 1 by norm_num]
  rw [iterDeriv_tanh_succ 4 _ _ tanh_d4 hasDerivAt_T4]
  funext x
  ring

/-- Taylorpolynom fünfter Ordnung von `tanh` um `0`: `x − x³/3 + 2x⁵/15`. -/
private lemma taylor_tanh_5 (x : ℝ) :
    taylorWithinEval Real.tanh 5 Set.univ 0 x = x - x ^ 3 / 3 + 2 * x ^ 5 / 15 := by
  simp [taylorWithinEval_succ, iteratedDerivWithin_univ, (hasDerivAt_tanh (0 : ℝ)).deriv, Real.tanh_zero,
    tanh_d2, tanh_d3, tanh_d4, tanh_d5]
  ring

/-- Taylorscher Satz (Restgliedform): `(tanh x − P₅(x))/x⁵ → 0`. -/
private lemma tendsto_taylor_tanh :
    Tendsto (fun x => (Real.tanh x - (x - x ^ 3 / 3 + 2 * x ^ 5 / 15)) / x ^ 5) (𝓝 0) (𝓝 0) := by
  have h := Real.taylor_tendsto convex_univ (Set.mem_univ (0 : ℝ))
    ((contDiff_tanh.of_le le_top).contDiffOn (n := (5 : ℕ)))
  rw [nhdsWithin_univ] at h
  refine h.congr' ?_
  filter_upwards [] with x
  rw [taylor_tanh_5 x, sub_zero]

private lemma tendsto_tanh_scaled :
    Tendsto (fun k => (Real.tanh (Real.pi * k / 2) -
      (Real.pi * k / 2 - (Real.pi * k / 2) ^ 3 / 3 + 2 * (Real.pi * k / 2) ^ 5 / 15)) / k ^ 5) (𝓝[>] 0) (𝓝 0) := by
  have hscale : Tendsto (fun k : ℝ => Real.pi * k / 2) (𝓝[>] 0) (𝓝 0) := by
    have h : Continuous (fun k : ℝ => Real.pi * k / 2) := by fun_prop
    simpa using (h.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have hX : Tendsto (fun k => (Real.pi / 2) ^ 5 *
      ((Real.tanh (Real.pi * k / 2) - (Real.pi * k / 2 - (Real.pi * k / 2) ^ 3 / 3 + 2 * (Real.pi * k / 2) ^ 5 / 15)) /
        (Real.pi * k / 2) ^ 5)) (𝓝[>] 0) (𝓝 0) := by
    simpa [Function.comp_apply, mul_zero] using
      (tendsto_taylor_tanh.comp hscale).const_mul ((Real.pi / 2) ^ 5)
  refine Tendsto.congr' ?_ hX
  filter_upwards [self_mem_nhdsWithin] with k hk
  field_simp [Real.pi_ne_zero, ne_of_gt (Set.mem_Ioi.mp hk)]

private lemma sqrt_expansion :
    Tendsto (fun k => (Real.sqrt (1 + k ^ 2) - (1 + k ^ 2 / 2 - k ^ 4 / 8)) / k ^ 4) (𝓝 0) (𝓝 0) := by
  have hEq : ∀ k : ℝ, |k| < 1 → (Real.sqrt (1 + k ^ 2) - (1 + k ^ 2 / 2 - k ^ 4 / 8)) / k ^ 4
      = (k ^ 2 / 8 - k ^ 4 / 64) / (Real.sqrt (1 + k ^ 2) + (1 + k ^ 2 / 2 - k ^ 4 / 8)) := by
    intro k hk1
    obtain ⟨hn1, hp1⟩ := abs_lt.mp hk1
    have hk2 : k ^ 2 < 1 := by nlinarith
    have hk4 : k ^ 4 < 1 := by nlinarith [sq_nonneg (k ^ 2)]
    have hp : 0 < 1 + k ^ 2 / 2 - k ^ 4 / 8 := by nlinarith
    have h1 : Real.sqrt (1 + k ^ 2) ^ 2 = 1 + k ^ 2 := Real.sq_sqrt (by positivity)
    have h3 : Real.sqrt (1 + k ^ 2) + (1 + k ^ 2 / 2 - k ^ 4 / 8) ≠ 0 := by positivity
    rcases eq_or_ne k 0 with rfl | hk
    · simp
    · rw [div_eq_div_iff (pow_ne_zero 4 hk) h3]
      nlinarith [h1]
  have hI : ∀ᶠ k in 𝓝 (0 : ℝ), |k| < 1 := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (ε := 1) (by norm_num)] with k hk
    simpa [Real.dist_eq] using Metric.mem_ball.mp hk
  have hn : Tendsto (fun k : ℝ => k ^ 2 / 8 - k ^ 4 / 64) (𝓝 0) (𝓝 0) := by
    have h : Continuous (fun k : ℝ => k ^ 2 / 8 - k ^ 4 / 64) := by fun_prop
    convert (h.continuousAt (x := (0 : ℝ))).tendsto using 1
    norm_num
  have hd : Tendsto (fun k : ℝ => Real.sqrt (1 + k ^ 2) + (1 + k ^ 2 / 2 - k ^ 4 / 8)) (𝓝 0) (𝓝 2) := by
    have h : Continuous (fun k : ℝ => Real.sqrt (1 + k ^ 2) + (1 + k ^ 2 / 2 - k ^ 4 / 8)) := by fun_prop
    convert (h.continuousAt (x := (0 : ℝ))).tendsto using 1
    norm_num
  have hX : Tendsto (fun k : ℝ => (k ^ 2 / 8 - k ^ 4 / 64) /
      (Real.sqrt (1 + k ^ 2) + (1 + k ^ 2 / 2 - k ^ 4 / 8))) (𝓝 0) (𝓝 0) := by
    convert hn.div hd two_ne_zero using 1
    norm_num
  exact hX.congr' (hI.mono fun k hk => (hEq k hk).symm)

/-- Grenzwert umrechnen: `𝓝 a` und `𝓝 b` sind bei `a = b` dasselbe Filter. -/
private lemma tendsto_nhds_eq {α : Type*} [TopologicalSpace α] {f : α → ℝ} {l : Filter α} {a b : ℝ}
    (h : Tendsto f l (𝓝 a))
    (hab : a = b) : Tendsto f l (𝓝 b) :=
  h.mono_right (le_of_eq (by rw [hab]))

private lemma tendsto_zero_mul_continuous {x : ℝ} {l : Filter ℝ} (hle : l ≤ 𝓝 x) {f g : ℝ → ℝ}
    (hf : Tendsto f l (𝓝 0)) (hg : Continuous g) : Tendsto (fun k => f k * g k) l (𝓝 0) := by
  simpa [zero_mul] using hf.mul ((hg.continuousAt (x := x)).tendsto.mono_left hle)

/-- Abstrakte Restgliedidentität: aus `P = B₀·k` folgt für `k ≠ 0`
`2·S·T/k − 2·S₀·B₀ = k⁴·2·((S−S₀)/k⁴·B₀ + S₀·(T−P)/k⁵ + k⁴·((S−S₀)/k⁴)·((T−P)/k⁵))`. -/
private lemma asym_id_abstract {S S0 B0 T P k : ℝ} (hk : k ≠ 0) (hP : P = B0 * k) :
    2 * S * T / k - 2 * S0 * B0 =
      k ^ 4 * (2 * ((S - S0) / k ^ 4 * B0 + S0 * (T - P) / k ^ 5 +
        k ^ 4 * ((S - S0) / k ^ 4 * ((T - P) / k ^ 5)))) := by
  subst hP
  field_simp [hk]
  ring

/-- Restgliedidentität (für `k ≠ 0`): `Π(k) = π − c₂k² + c₄k⁴ + k⁴·2·(r₁·B₀ + S₀·ρ + k⁴·(r₁·ρ) + q(k))` mit
`r₁ = (√(1+k²) − S₀)/k⁴`, `ρ = (tanh(πk/2) − P₅(πk/2))/k⁵` und `q = k²(π⁵/480 + π³/192) − k⁴π⁵/1920`.
Das Polynomprodukt `2·S₀·B₀` ist nicht `π − c₂k² + c₄k⁴`, sondern dieses plus `k⁴·2·q`
(Glieder sechster und achter Ordnung); sie liegen deshalb im Restglied. -/
private lemma spiralPi_asym_id (k : ℝ) (hk : k ≠ 0) :
    spiralPi k - (Real.pi - (Real.pi ^ 3 / 12 - Real.pi / 2) * k ^ 2 +
        (Real.pi ^ 5 / 120 - Real.pi ^ 3 / 24 - Real.pi / 8) * k ^ 4) =
      k ^ 4 * (2 * ((((Real.sqrt (1 + k ^ 2) - (1 + k ^ 2 / 2 - k ^ 4 / 8)) / k ^ 4) *
            (Real.pi / 2 - Real.pi ^ 3 * k ^ 2 / 24 + Real.pi ^ 5 * k ^ 4 / 240)) +
          (1 + k ^ 2 / 2 - k ^ 4 / 8) *
            ((Real.tanh (Real.pi * k / 2) -
      (Real.pi * k / 2 - (Real.pi * k / 2) ^ 3 / 3 + 2 * (Real.pi * k / 2) ^ 5 / 15)) / k ^ 5) +
          k ^ 4 * (((Real.sqrt (1 + k ^ 2) - (1 + k ^ 2 / 2 - k ^ 4 / 8)) / k ^ 4) *
            ((Real.tanh (Real.pi * k / 2) -
      (Real.pi * k / 2 - (Real.pi * k / 2) ^ 3 / 3 + 2 * (Real.pi * k / 2) ^ 5 / 15)) / k ^ 5)) + (k ^ 2 * (Real.pi ^ 5 / 480 + Real.pi ^ 3 / 192) - k ^ 4 * (Real.pi ^ 5 / 1920)))) := by
  have hP : (Real.pi * k / 2 - (Real.pi * k / 2) ^ 3 / 3 + 2 * (Real.pi * k / 2) ^ 5 / 15)
      = (Real.pi / 2 - Real.pi ^ 3 * k ^ 2 / 24 + Real.pi ^ 5 * k ^ 4 / 240) * k := by
    field_simp [hk]
    ring
  have hS0 : 2 * (1 + k ^ 2 / 2 - k ^ 4 / 8) * (Real.pi / 2 - Real.pi ^ 3 * k ^ 2 / 24 + Real.pi ^ 5 * k ^ 4 / 240)
      = Real.pi - (Real.pi ^ 3 / 12 - Real.pi / 2) * k ^ 2 + (Real.pi ^ 5 / 120 - Real.pi ^ 3 / 24 - Real.pi / 8) * k ^ 4 + k ^ 4 * (2 * (k ^ 2 * (Real.pi ^ 5 / 480 + Real.pi ^ 3 / 192) - k ^ 4 * (Real.pi ^ 5 / 1920))) := by ring
  have hA := asym_id_abstract (S := Real.sqrt (1 + k ^ 2)) (S0 := 1 + k ^ 2 / 2 - k ^ 4 / 8)
    (B0 := Real.pi / 2 - Real.pi ^ 3 * k ^ 2 / 24 + Real.pi ^ 5 * k ^ 4 / 240)
    (T := Real.tanh (Real.pi * k / 2))
    (P := Real.pi * k / 2 - (Real.pi * k / 2) ^ 3 / 3 + 2 * (Real.pi * k / 2) ^ 5 / 15) hk hP
  rw [hS0] at hA
  unfold spiralPi
  linear_combination hA

private lemma spiralPi_quad_err :
    Tendsto (fun k => (spiralPi k - (Real.pi - (Real.pi ^ 3 / 12 - Real.pi / 2) * k ^ 2 +
        (Real.pi ^ 5 / 120 - Real.pi ^ 3 / 24 - Real.pi / 8) * k ^ 4)) / k ^ 4) (𝓝[>] 0) (𝓝 0) := by
  have hr1 : Tendsto (fun k => ((Real.sqrt (1 + k ^ 2) - (1 + k ^ 2 / 2 - k ^ 4 / 8)) / k ^ 4)) (𝓝[>] 0) (𝓝 0) :=
    sqrt_expansion.mono_left nhdsWithin_le_nhds
  have hrho : Tendsto (fun k => ((Real.tanh (Real.pi * k / 2) -
      (Real.pi * k / 2 - (Real.pi * k / 2) ^ 3 / 3 + 2 * (Real.pi * k / 2) ^ 5 / 15)) / k ^ 5)) (𝓝[>] 0) (𝓝 0) :=
    tendsto_tanh_scaled
  have hB : Continuous (fun k : ℝ => Real.pi / 2 - Real.pi ^ 3 * k ^ 2 / 24 + Real.pi ^ 5 * k ^ 4 / 240) := by
    fun_prop
  have hS : Continuous (fun k : ℝ => 1 + k ^ 2 / 2 - k ^ 4 / 8) := by fun_prop
  have hP : Continuous (fun k : ℝ => k ^ 4) := by fun_prop
  have hQ : Tendsto (fun k => 2 * ((k ^ 2 * (Real.pi ^ 5 / 480 + Real.pi ^ 3 / 192) - k ^ 4 * (Real.pi ^ 5 / 1920))))
      (𝓝[>] 0) (𝓝 0) := by
    have h : Continuous (fun k : ℝ =>
        2 * ((k ^ 2 * (Real.pi ^ 5 / 480 + Real.pi ^ 3 / 192) - k ^ 4 * (Real.pi ^ 5 / 1920)))) := by fun_prop
    exact tendsto_nhds_eq (((h.continuousAt (x := (0 : ℝ))).tendsto).mono_left nhdsWithin_le_nhds) (by ring)
  have h1 := tendsto_zero_mul_continuous nhdsWithin_le_nhds hr1 hB
  have h2 := ((hS.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds).mul hrho
  have h3 := ((hP.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds).mul (hr1.mul hrho)
  refine Tendsto.congr' ?_
    (tendsto_nhds_eq (((tendsto_const_nhds (x := (2 : ℝ))).mul ((h1.add h2).add h3)).add hQ) (by ring))
  filter_upwards [self_mem_nhdsWithin] with k hk
  rw [spiralPi_asym_id k (ne_of_gt (Set.mem_Ioi.mp hk)), mul_div_cancel_left₀ _ (pow_ne_zero 4 (ne_of_gt (Set.mem_Ioi.mp hk)))]
  ring

private lemma spiralPi_second_order :
    Tendsto (fun k => (Real.pi - spiralPi k) / k ^ 2) (𝓝[>] 0) (𝓝 (Real.pi ^ 3 / 12 - Real.pi / 2)) := by
  have hc2 : Continuous (fun k : ℝ => k ^ 2) := by fun_prop
  have hP2 : Tendsto (fun k : ℝ => k ^ 2) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhds_eq (((hc2.continuousAt (x := (0 : ℝ))).tendsto).mono_left nhdsWithin_le_nhds) (by ring)
  have h' : Tendsto (fun k => (Real.pi ^ 3 / 12 - Real.pi / 2) -
      (Real.pi ^ 5 / 120 - Real.pi ^ 3 / 24 - Real.pi / 8) * k ^ 2 - k ^ 2 *
        ((spiralPi k - (Real.pi - (Real.pi ^ 3 / 12 - Real.pi / 2) * k ^ 2 +
          (Real.pi ^ 5 / 120 - Real.pi ^ 3 / 24 - Real.pi / 8) * k ^ 4)) / k ^ 4))
      (𝓝[>] 0) (𝓝 (Real.pi ^ 3 / 12 - Real.pi / 2)) := by
    have h1 := ((tendsto_const_nhds (x := Real.pi ^ 3 / 12 - Real.pi / 2)).sub
      ((tendsto_const_nhds (x := Real.pi ^ 5 / 120 - Real.pi ^ 3 / 24 - Real.pi / 8)).mul hP2)).sub
      (hP2.mul spiralPi_quad_err)
    exact tendsto_nhds_eq h1 (by ring)
  refine Tendsto.congr' ?_ h'
  filter_upwards [self_mem_nhdsWithin] with k hk
  have hk0 : k ≠ 0 := ne_of_gt (Set.mem_Ioi.mp hk)
  have h4 : k ^ 2 * (k ^ 2 * ((spiralPi k - (Real.pi - (Real.pi ^ 3 / 12 - Real.pi / 2) * k ^ 2 +
        (Real.pi ^ 5 / 120 - Real.pi ^ 3 / 24 - Real.pi / 8) * k ^ 4)) / k ^ 4)) =
      spiralPi k - (Real.pi - (Real.pi ^ 3 / 12 - Real.pi / 2) * k ^ 2 +
        (Real.pi ^ 5 / 120 - Real.pi ^ 3 / 24 - Real.pi / 8) * k ^ 4) := by
    rw [← mul_assoc, show k ^ 2 * k ^ 2 = k ^ 4 from by ring]
    exact mul_div_cancel₀ _ (pow_ne_zero 4 hk0)
  rw [eq_comm, div_eq_iff (pow_ne_zero 2 hk0)]
  linear_combination h4

end Taylor

/-- Quadratische Fehlerentwicklung, führender Term: `(π − Π(k))/k² → π³/12 − π/2 ≈ 1,0130601`. -/
theorem arcChord_second_order :
    Tendsto (fun k => (Real.pi - arcChord 1 k) / k ^ 2) (𝓝[>] 0) (𝓝 (Real.pi ^ 3 / 12 - Real.pi / 2)) := by
  refine Tendsto.congr' ?_ spiralPi_second_order
  filter_upwards [self_mem_nhdsWithin] with k hk
  rw [arcChord_eq_formula (ne_of_gt (Set.mem_Ioi.mp hk)) one_ne_zero]

/-- Nächster Term: `π − Π(k) = (π³/12 − π/2)k² − (π⁵/120 − π³/24 − π/8)k⁴ + o(k⁴)`,
`π⁵/120 − π³/24 − π/8 ≈ 0,8655368`. -/
theorem arcChord_quadratic :
    Tendsto (fun k => (Real.pi - arcChord 1 k - (Real.pi ^ 3 / 12 - Real.pi / 2) * k ^ 2) / k ^ 4)
      (𝓝[>] 0) (𝓝 (-(Real.pi ^ 5 / 120 - Real.pi ^ 3 / 24 - Real.pi / 8))) := by
  refine Tendsto.congr' ?_ (tendsto_nhds_eq ((tendsto_const_nhds
      (x := -(Real.pi ^ 5 / 120 - Real.pi ^ 3 / 24 - Real.pi / 8))).sub spiralPi_quad_err) (by ring))
  filter_upwards [self_mem_nhdsWithin] with k hk
  have hk0 : k ≠ 0 := ne_of_gt (Set.mem_Ioi.mp hk)
  rw [arcChord_eq_formula hk0 one_ne_zero, eq_comm, div_eq_iff (pow_ne_zero 4 hk0)]
  have h4 : k ^ 4 * ((spiralPi k - (Real.pi - (Real.pi ^ 3 / 12 - Real.pi / 2) * k ^ 2 +
        (Real.pi ^ 5 / 120 - Real.pi ^ 3 / 24 - Real.pi / 8) * k ^ 4)) / k ^ 4) =
      spiralPi k - (Real.pi - (Real.pi ^ 3 / 12 - Real.pi / 2) * k ^ 2 +
        (Real.pi ^ 5 / 120 - Real.pi ^ 3 / 24 - Real.pi / 8) * k ^ 4) :=
    mul_div_cancel₀ _ (pow_ne_zero 4 hk0)
  linear_combination h4

/-- Im Zweiskalensystem `r_N(θ) = R_N·e^{k_N θ}` hängt die logarithmische Radienänderung nur an der Form `k_N`. -/
theorem logSpiral_deriv (R k θ : ℝ) (hR : 0 < R) :
    deriv (fun t => Real.log (R * Real.exp (k * t))) θ = k := by
  have hfun : (fun t => Real.log (R * Real.exp (k * t))) = fun t => Real.log R + k * t := by
    funext t
    rw [Real.log_mul (ne_of_gt hR) (Real.exp_ne_zero _), Real.log_exp]
  rw [hfun]
  have h : HasDerivAt (fun t => Real.log R + k * t) (0 + k) θ :=
    (hasDerivAt_const θ (Real.log R)).add (hasDerivAt_mul_const k θ)
  rw [h.deriv]
  ring

/-- Größenentwicklung allein (`R ↦ R₀e^{−α}`) lässt das Bogen-Sehnen-Verhältnis unverändert. -/
theorem twoScale_arcChord (R0 k0 α : ℝ) (hR0 : 0 < R0) (hk0 : k0 ≠ 0) :
    arcChord (R0 * Real.exp (-α)) k0 = arcChord R0 k0 := by
  rw [arcChord_eq_formula hk0 (mul_ne_zero (ne_of_gt hR0) (Real.exp_ne_zero _)),
    arcChord_eq_formula hk0 (ne_of_gt hR0)]

/-- Die Substitution des Papiers (S. 5, `k = λN`, `λ > 0`) treibt das korrigierte Verhältnis streng monoton
*von π weg*: bei `N = 0` steht π, für `N → ∞` steht 2. -/
theorem paperSub_value_zero (lam : ℝ) : arcChord 1 (lam * ((0 : ℕ) : ℝ)) = Real.pi := by
  rw [Nat.cast_zero, mul_zero]
  exact arcChord_zero 1

private lemma arcChord_one_anti_Ici : StrictAntiOn (arcChord 1) (Set.Ici 0) := by
  intro a ha b hb hab
  rcases eq_or_ne a 0 with rfl | ha0
  · have hb0 : 0 < b := hab
    rw [arcChord_zero, arcChord_eq_formula (ne_of_gt hb0) one_ne_zero]
    exact spiralPi_lt_pi b hb0
  · have ha0' : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    have hb0 : 0 < b := lt_of_lt_of_le ha0' (le_of_lt hab)
    rw [arcChord_eq_formula (ne_of_gt ha0') one_ne_zero, arcChord_eq_formula (ne_of_gt hb0) one_ne_zero]
    exact spiralPi_strictAnti ha0' hb0 hab

theorem paperSub_strictAnti (lam : ℝ) (hl : 0 < lam) :
    StrictAnti (fun N : ℕ => arcChord 1 (lam * (N : ℝ))) := by
  intro N M hNM
  refine arcChord_one_anti_Ici (a := lam * (N : ℝ)) (b := lam * (M : ℝ)) ?_ ?_
    (mul_lt_mul_of_pos_left (by exact_mod_cast hNM) hl)
  · exact (by positivity : 0 ≤ lam * (N : ℝ))
  · exact (by positivity : 0 ≤ lam * (M : ℝ))

theorem paperSub_tendsto_two (lam : ℝ) (hl : 0 < lam) :
    Tendsto (fun N : ℕ => arcChord 1 (lam * (N : ℝ))) atTop (𝓝 2) := by
  refine Tendsto.congr' ?_ (spiralPi_tendsto_two.comp
    ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hl))
  have hgt : ∀ᶠ N : ℕ in atTop, 1 ≤ N := Filter.eventually_ge_atTop 1
  filter_upwards [hgt] with N hN
  exact (arcChord_eq_formula (mul_ne_zero (ne_of_gt hl) (by positivity : (N : ℝ) ≠ 0)) one_ne_zero).symm

private lemma tendsto_scale_zero (k0 lam : ℝ) (hl : 0 < lam) :
    Tendsto (fun N : ℕ => k0 * Real.exp (-lam * (N : ℝ))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun N : ℕ => lam * (N : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hl
  have h2 : Tendsto (fun N : ℕ => Real.exp (-(lam * (N : ℝ)))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp h1
  have h3 : Tendsto (fun N : ℕ => Real.exp (-lam * (N : ℝ))) atTop (𝓝 0) :=
    h2.congr' (Filter.Eventually.of_forall fun N => by ring)
  simpa [mul_zero] using h3.const_mul k0

private lemma invSeg_tendsto_pi_pos (k0 lam : ℝ) (hk0 : 0 < k0) (hl : 0 < lam) :
    Tendsto (fun N : ℕ => arcChord 1 (k0 * Real.exp (-lam * (N : ℝ)))) atTop (𝓝 Real.pi) := by
  refine Tendsto.congr' ?_ (spiralPi_tendsto_pi.comp (tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_scale_zero k0 lam hl, Filter.Eventually.of_forall fun N => mul_pos hk0 (Real.exp_pos _)⟩))
  filter_upwards [] with N
  exact (arcChord_eq_formula (by positivity) one_ne_zero).symm

/-- Inverse Euler-Segmentierung (Arbeitshypothese): `k_N = k₀·e^{−λN}` konvergiert gegen π. -/
theorem invSeg_tendsto_pi (k0 lam : ℝ) (hk0 : k0 ≠ 0) (hl : 0 < lam) :
    Tendsto (fun N : ℕ => arcChord 1 (k0 * Real.exp (-lam * (N : ℝ)))) atTop (𝓝 Real.pi) := by
  rcases lt_or_gt_of_ne hk0 with hk0 | hk0
  · refine Tendsto.congr' ?_ (invSeg_tendsto_pi_pos (-k0) lam (neg_pos.mpr hk0) hl)
    filter_upwards [] with N
    rw [neg_mul]
    exact arcChord_even 1 (k0 * Real.exp (-lam * (N : ℝ))) (by positivity)
  · exact invSeg_tendsto_pi_pos k0 lam hk0 hl

/-- φ-Skalierung als Spezialfall `λ = ln φ`: `k₀·φ^{−N} = k₀·e^{−N ln φ}`. -/
theorem phiSeg_eq (k0 : ℝ) (N : ℕ) : k0 * φ ^ (-(N : ℝ)) = k0 * Real.exp (-(Real.log φ) * (N : ℝ)) := by
  rw [Real.rpow_def_of_pos Real.goldenRatio_pos]
  congr 1
  congr 1
  ring

theorem phiSeg_tendsto_pi (k0 : ℝ) (hk0 : k0 ≠ 0) :
    Tendsto (fun N : ℕ => arcChord 1 (k0 * φ ^ (-(N : ℝ)))) atTop (𝓝 Real.pi) := by
  refine Tendsto.congr' (Filter.Eventually.of_forall fun N => by rw [← phiSeg_eq])
    (invSeg_tendsto_pi k0 (Real.log φ) hk0 log_goldenRatio_pos)

private lemma invSeg_err_pos (k0 lam : ℝ) (hk0 : 0 < k0) (hl : 0 < lam) :
    Tendsto (fun N : ℕ => (Real.pi - arcChord 1 (k0 * Real.exp (-lam * (N : ℝ)))) / Real.exp (-2 * lam * (N : ℝ)))
      atTop (𝓝 ((Real.pi ^ 3 / 12 - Real.pi / 2) * k0 ^ 2)) := by
  have hscale : Tendsto (fun N : ℕ => k0 * Real.exp (-lam * (N : ℝ))) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_scale_zero k0 lam hl,
      Filter.Eventually.of_forall fun N => mul_pos hk0 (Real.exp_pos _)⟩
  have h0 : Tendsto (fun N : ℕ => (Real.pi - spiralPi (k0 * Real.exp (-lam * (N : ℝ)))) /
      (k0 * Real.exp (-lam * (N : ℝ))) ^ 2) atTop (𝓝 (Real.pi ^ 3 / 12 - Real.pi / 2)) :=
    spiralPi_second_order.comp hscale
  have h1 : Tendsto (fun N : ℕ => k0 ^ 2 * ((Real.pi - spiralPi (k0 * Real.exp (-lam * (N : ℝ)))) /
      (k0 * Real.exp (-lam * (N : ℝ))) ^ 2)) atTop (𝓝 (k0 ^ 2 * (Real.pi ^ 3 / 12 - Real.pi / 2))) :=
    h0.const_mul (k0 ^ 2)
  have hX : Tendsto (fun N : ℕ => k0 ^ 2 * ((Real.pi - spiralPi (k0 * Real.exp (-lam * (N : ℝ)))) /
      (k0 * Real.exp (-lam * (N : ℝ))) ^ 2)) atTop (𝓝 ((Real.pi ^ 3 / 12 - Real.pi / 2) * k0 ^ 2)) :=
    tendsto_nhds_eq h1 (mul_comm _ _)
  refine Tendsto.congr' ?_ hX
  filter_upwards [] with N
  have hx : k0 * Real.exp (-lam * (N : ℝ)) ≠ 0 := by positivity
  have hE : Real.exp (-2 * lam * (N : ℝ)) = Real.exp (-lam * (N : ℝ)) ^ 2 := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  have hsq : (k0 * Real.exp (-lam * (N : ℝ))) ^ 2 = k0 ^ 2 * Real.exp (-2 * lam * (N : ℝ)) := by
    rw [hE]
    ring
  rw [arcChord_eq_formula hx one_ne_zero, hsq]
  unfold spiralPi
  field_simp [hx]

/-- Fehlerquote unter der inversen Segmentierung: `(π − Π(k_N))/e^{−2λN} → (π³/12 − π/2)·k₀²`. -/
theorem invSeg_error_asymptotic (k0 lam : ℝ) (hk0 : k0 ≠ 0) (hl : 0 < lam) :
    Tendsto (fun N : ℕ => (Real.pi - arcChord 1 (k0 * Real.exp (-lam * (N : ℝ)))) /
        Real.exp (-2 * lam * (N : ℝ))) atTop (𝓝 ((Real.pi ^ 3 / 12 - Real.pi / 2) * k0 ^ 2)) := by
  rcases lt_or_gt_of_ne hk0 with hk0 | hk0
  · have hpos := invSeg_err_pos (-k0) lam (neg_pos.mpr hk0) hl
    rw [neg_sq] at hpos
    refine Tendsto.congr' ?_ hpos
    filter_upwards [] with N
    rw [neg_mul, arcChord_even 1 (k0 * Real.exp (-lam * (N : ℝ))) (by positivity)]
  · exact invSeg_err_pos k0 lam hk0 hl

/-- Arbeitshypothese gegen Papier-Substitution: für `0 < k₀ ≤ λ` und jedes `N ≥ 1` liegt der Wert der
Papier-Substitution unter dem der inversen Segmentierung (denn `k₀e^{−λN} < k₀ ≤ λ ≤ λN` und `Π` fällt). -/
theorem invSeg_above_paperSub (k0 lam : ℝ) (hk0 : 0 < k0) (hk0' : k0 ≤ lam)
    (hl : 0 < lam) (N : ℕ) (hN : 1 ≤ N) :
    arcChord 1 (lam * (N : ℝ)) < arcChord 1 (k0 * Real.exp (-lam * (N : ℝ))) := by
  have hlamN : 0 < lam * (N : ℝ) := by positivity
  have hy : 0 < k0 * Real.exp (-lam * (N : ℝ)) := mul_pos hk0 (Real.exp_pos _)
  have h1 : Real.exp (-lam * (N : ℝ)) < 1 := by
    refine (Real.exp_lt_one_iff).mpr ?_
    have : 0 < lam * (N : ℝ) := by positivity
    linarith [this]
  have h2 : k0 ≤ lam * (N : ℝ) := hk0'.trans (le_mul_of_one_le_right hl.le (by exact_mod_cast hN))
  rw [arcChord_eq_formula (ne_of_gt hlamN) one_ne_zero, arcChord_eq_formula (ne_of_gt hy) one_ne_zero]
  refine spiralPi_strictAnti hy hlamN (lt_of_lt_of_le (mul_lt_mul_of_pos_left h1 hk0) ?_)
  rw [mul_one]
  exact h2

end CarmenCore.V25.Reconstruction
