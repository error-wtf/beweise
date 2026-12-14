import Helizitaet

noncomputable section
namespace SSZ.D064
open Real Original Filter Topology

/-- D064 pp. 2–4. Here w is the signed rotation parameter.
    The scalar law is checked independently of its proposed vector derivation. -/
def branch (c w k : ℝ) := freq w (c*k)
def phase (c w k : ℝ) := branch c w k / k
def rad (c w k : ℝ) := √(w^2 + 4*(c*k)^2)
def vg (c w k : ℝ) := 2*c^2*k / rad c w k
def dispersion (c w k : ℝ) := 2*c^2*w^2 / (rad c w k)^3

theorem product (w x : ℝ) : freq w x * freq (-w) x = x^2 := by
  have hh := Real.sq_sqrt (show 0 ≤ w^2 + 4*x^2 by positivity)
  unfold freq
  rw [neg_sq]
  linarith

theorem phase_pair {c k : ℝ} (hc : 0 < c) (hk : 0 < k) (w : ℝ) :
    0 < phase c w k ∧ 0 < phase c (-w) k ∧
    phase c w k * phase c (-w) k = c^2 ∧
    phase c w k - phase c (-w) k = w/k := by
  refine ⟨div_pos (freq_solution w (mul_pos hc hk)).1 hk,
          div_pos (freq_solution (-w) (mul_pos hc hk)).1 hk, ?_, ?_⟩
  · rw [phase, phase, branch, branch, div_mul_div_comm, product]
    field_simp
  · rw [phase, phase, branch, branch, ← sub_div, helicity_gap]

theorem phase_order {c k w : ℝ} (hc : 0 < c) (hk : 0 < k) (hw : 0 < w) :
    phase c (-w) k < c ∧ c < phase c w k := by
  obtain ⟨h₁,h₂,hp,hd⟩ := phase_pair hc hk w
  have hs : phase c (-w) k < phase c w k := by linarith [div_pos hw hk]
  constructor
  · nlinarith only [hc,h₂,hp,mul_lt_mul_of_pos_right hs h₂]
  · nlinarith only [hc,h₁,hp,mul_lt_mul_of_pos_left hs h₁]

theorem common_speed {c k : ℝ} (hc : 0 < c) (hk : 0 < k) (w : ℝ) :
    HasDerivAt (branch c w) (vg c w k) k ∧ HasDerivAt (branch c (-w)) (vg c w k) k ∧
    deriv (branch c w) k = deriv (branch c (-w)) k ∧
    0 < vg c w k ∧ vg c w k ≤ c := by
  have hp := group_speed hc hk w
  have hm := group_speed hc hk (-w)
  rw [neg_sq] at hm
  exact ⟨hp.1, hm.1, hp.1.deriv.trans hm.1.deriv.symm, hp.2⟩

theorem speed_loss {c k : ℝ} (hc : 0 < c) (hk : 0 < k) (w : ℝ) :
    c - vg c w k = c*w^2 / (rad c w k * (rad c w k + 2*c*k)) ∧
    0 ≤ c - vg c w k ∧ c - vg c w k ≤ w^2 / (8*c*k^2) := by
  have hr : 0 < rad c w k := by unfold rad; positivity
  have he : rad c w k ^ 2 = w^2 + 4*(c*k)^2 :=
    Real.sq_sqrt (by positivity)
  have ht : 2*c*k ≤ rad c w k := by nlinarith [sq_nonneg w]
  have hi : c - vg c w k = c*w^2 / (rad c w k * (rad c w k + 2*c*k)) := by
    unfold vg
    field_simp
    nlinarith only [he]
  refine ⟨hi, sub_nonneg.mpr (common_speed hc hk w).2.2.2.2, ?_⟩
  rw [hi, div_le_div_iff₀ (by positivity) (by positivity)]
  have h := mul_le_mul ht (add_le_add_left ht (2*c*k)) (by positivity) hr.le
  nlinarith only [mul_le_mul_of_nonneg_right h (sq_nonneg w)]

theorem speed_strict {c k w : ℝ} (hc : 0 < c) (hk : 0 < k) (hw : w ≠ 0) :
    vg c w k < c := by
  apply sub_pos.mp
  rw [(speed_loss hc hk w).1]
  unfold rad
  positivity

theorem dispersion_formula {c k : ℝ} (hc : 0 < c) (hk : 0 < k) (w : ℝ) :
    HasDerivAt (vg c w) (dispersion c w k) k := by
  have hs : 0 < w^2+4*(c*k)^2 := by positivity
  have hr : 0 < rad c w k := by unfold rad; positivity
  have he : rad c w k ^ 2 = w^2 + 4*(c*k)^2 := Real.sq_sqrt hs.le
  have dh : HasDerivAt (rad c w) (4*c^2*k/rad c w k) k := by
    unfold rad
    convert (((((hasDerivAt_id' k).const_mul c).pow 2).const_mul 4).const_add (w^2)).sqrt hs.ne' using 1
    simp only [Pi.pow_apply]
    ring
  have h := ((hasDerivAt_id' k).const_mul (2*c^2)).div dh hr.ne'
  unfold vg dispersion
  convert h using 1
  field_simp
  nlinarith only [he]

theorem common_dispersion {c k : ℝ} (hc : 0 < c) (hk : 0 < k) (w : ℝ) :
    HasDerivAt (deriv (branch c w)) (dispersion c w k) k ∧
    HasDerivAt (deriv (branch c (-w))) (dispersion c w k) k ∧
    0 ≤ dispersion c w k ∧ (dispersion c w k = 0 ↔ w = 0) := by
  have hg := dispersion_formula hc hk w
  have hr : 0 < rad c w k := by unfold rad; positivity
  refine ⟨hg.congr_of_eventuallyEq ?_, hg.congr_of_eventuallyEq ?_, ?_, ?_⟩
  · filter_upwards [lt_mem_nhds hk] with s hs
    exact (common_speed hc hs w).1.deriv
  · filter_upwards [lt_mem_nhds hk] with s hs
    exact (common_speed hc hs w).2.1.deriv
  · unfold dispersion; positivity
  · simp [dispersion,div_eq_zero_iff,hc.ne',hr.ne']


theorem no_rotation {c k : ℝ} (hc : 0 < c) (hk : 0 < k) :
    branch c 0 k = c*k ∧ phase c 0 k = c ∧ vg c 0 k = c ∧ dispersion c 0 k = 0 := by
  have he : rad c 0 k = 2*c*k := by
    unfold rad
    rw [show (0:ℝ)^2 + 4*(c*k)^2 = (2*c*k)^2 by ring, sqrt_sq (by positivity)]
  have hb : branch c 0 k = c*k := by
    change (rad c 0 k + 0)/2 = _
    rw [he]; ring
  refine ⟨hb, ?_, ?_, ?_⟩
  · rw [phase, hb, mul_div_cancel_right₀ _ hk.ne']
  · rw [vg, he]; field_simp
  · simp [dispersion]

theorem zero_limit {c k : ℝ} (hc : 0 < c) (hk : 0 < k) :
    Tendsto (fun w => branch c w k) (𝓝 0) (𝓝 (c*k)) ∧
    Tendsto (fun w => phase c w k) (𝓝 0) (𝓝 c) ∧
    Tendsto (fun w => vg c w k) (𝓝 0) (𝓝 c) ∧
    Tendsto (fun w => dispersion c w k) (𝓝 0) (𝓝 0) := by
  obtain ⟨hf,hp,hg,hd⟩ := no_rotation hc hk
  have hr : 0 < rad c 0 k := by unfold rad; positivity
  have hs : Continuous (fun w => rad c w k) := by unfold rad; fun_prop
  refine ⟨?_,?_,?_,?_⟩
  · rw [← hf]
    exact (show Continuous (fun w => branch c w k) by unfold branch freq; fun_prop).tendsto 0
  · nth_rw 2 [← hp]
    exact (show Continuous (fun w => phase c w k) by unfold phase branch freq; fun_prop).tendsto 0
  · nth_rw 2 [← hg]
    exact (tendsto_const_nhds (x := 2*c^2*k)).div (hs.tendsto 0) hr.ne'
  · nth_rw 2 [← hd]
    have hn : Continuous (fun w : ℝ => 2*c^2*w^2) := by fun_prop
    exact (hn.tendsto 0).div ((hs.tendsto 0).pow 3) (pow_ne_zero _ hr.ne')

theorem normalize_wave_number {c k : ℝ} (hc : 0 < c) (hk : 0 < k) (w : ℝ) :
    phase c w k = branch c (w/k) 1 ∧ vg c w k = vg c (w/k) 1 ∧
    dispersion c w k = dispersion c (w/k) 1 / k := by
  have hr : 0 < rad c w k := by unfold rad; positivity
  have hh : rad c (w/k) 1 = rad c w k / k := by
    unfold rad
    rw [show (w/k)^2 + 4*(c*1)^2 = (w^2 + 4*(c*k)^2) / k^2 by field_simp,
        Real.sqrt_div (by positivity), Real.sqrt_sq hk.le]
  constructor
  · change ((rad c w k+w)/2)/k = (rad c (w/k) 1 + w/k)/2
    rw [hh]; ring
  · rw [vg, vg, dispersion, dispersion, hh]
    constructor <;> field_simp

theorem large_wave_number {c : ℝ} (hc : 0 < c) (w : ℝ) :
    Tendsto (phase c w) atTop (𝓝 c) ∧ Tendsto (vg c w) atTop (𝓝 c) ∧
    Tendsto (dispersion c w) atTop (𝓝 0) := by
  have ht : Tendsto (fun k : ℝ => w/k) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.const_mul w)
  obtain ⟨hf,_,hg,hd⟩ := zero_limit hc (by norm_num : (0:ℝ) < 1)
  rw [mul_one] at hf
  refine ⟨(hf.comp ht).congr' ?_,(hg.comp ht).congr' ?_,?_⟩
  · filter_upwards [eventually_gt_atTop 0] with k hk
    exact (normalize_wave_number hc hk w).1.symm
  · filter_upwards [eventually_gt_atTop 0] with k hk
    exact (normalize_wave_number hc hk w).2.1.symm
  · have hh := (hd.comp ht).mul (tendsto_inv_atTop_zero (𝕜 := ℝ))
    rw [zero_mul] at hh
    apply hh.congr'
    filter_upwards [eventually_gt_atTop 0] with k hk
    rw [(normalize_wave_number hc hk w).2.2, div_eq_mul_inv]
    rfl

theorem frequency_offset {c : ℝ} (hc : 0 < c) (w : ℝ) :
    Tendsto (fun k => branch c w k - c*k) atTop (𝓝 (w/2)) := by
  have ht : Tendsto (fun k : ℝ => w^2/(8*(c*k))) atTop (𝓝 0) := by
    have h := (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul (w^2/(8*c))
    rw [mul_zero] at h
    apply h.congr
    intro k
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  have hb := ht.const_add (w/2)
  rw [add_zero] at hb
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with k hk
    unfold branch
    linarith [(weak_rotation_bound w (mul_pos hc hk)).1]
  · filter_upwards [eventually_gt_atTop 0] with k hk
    unfold branch
    linarith [(weak_rotation_bound w (mul_pos hc hk)).2]


/-- Radial law, D064 p. 3. Statements using the ratio have positive radii. -/
def omega (w₀ r₀ p r : ℝ) := w₀ * (r₀/r)^p

theorem radial_scaling {r₀ p : ℝ} (h₀ : 0 < r₀) (hp : 0 < p) (w₀ : ℝ) :
    omega w₀ r₀ p r₀ = w₀ ∧ Tendsto (omega w₀ r₀ p) atTop (𝓝 0) ∧
    (w₀ ≠ 0 → Tendsto (fun r => |omega w₀ r₀ p r|) (𝓝[>] 0) atTop) := by
  refine ⟨by simp [omega,h₀.ne'],?_,?_⟩
  · have h := (tendsto_rpow_neg_atTop hp).const_mul (w₀*r₀^p)
    rw [mul_zero] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop 0] with r hr
    rw [omega, div_rpow h₀.le hr.le, rpow_neg hr.le, div_eq_mul_inv, mul_assoc]
  · intro hn
    have h := (tendsto_rpow_atTop hp).comp (tendsto_inv_nhdsGT_zero.const_mul_atTop h₀)
    apply (h.const_mul_atTop (abs_pos.mpr hn)).congr'
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    rw [omega, abs_mul, abs_of_pos (rpow_pos_of_pos (div_pos h₀ hr) p), div_eq_mul_inv]
    rfl

theorem radial_order {r₀ p w₀ : ℝ} (h₀ : 0 < r₀) (hp : 0 < p) (hw : 0 < w₀) :
    StrictAntiOn (omega w₀ r₀ p) (Set.Ioi 0) := by
  intro r hr s _ hrs
  exact mul_lt_mul_of_pos_left
    (rpow_lt_rpow (div_nonneg h₀.le (le_of_lt (lt_trans hr hrs)))
      (div_lt_div_of_pos_left h₀ hr hrs) hp) hw

/-- Exact error in the expansion through order two. -/
theorem weak_remainder {x : ℝ} (hx : 0 < x) (w : ℝ) :
    let a := freq w x - (x + w/2)
    w^2/(8*x) - a = a^2/(2*x) ∧ 0 ≤ w^2/(8*x) - a ∧
      w^2/(8*x) - a ≤ w^4/(128*x^3) := by
  intro a
  obtain ⟨hl,hu⟩ := weak_rotation_bound w hx
  have he : w^2/(8*x) - a = a^2/(2*x) := by
    field_simp
    unfold a
    nlinarith only [(freq_solution w hx).2]
  refine ⟨he, sub_nonneg.mpr hu, ?_⟩
  rw [he]
  have hm := pow_le_pow_left₀ hl hu 2
  calc
    _ ≤ (w^2/(8*x))^2/(2*x) := div_le_div_of_nonneg_right hm (by positivity)
    _ = _ := by field_simp; ring

end SSZ.D064
#print axioms SSZ.D064.product
#print axioms SSZ.D064.phase_pair
#print axioms SSZ.D064.phase_order
#print axioms SSZ.D064.common_speed
#print axioms SSZ.D064.speed_loss
#print axioms SSZ.D064.speed_strict
#print axioms SSZ.D064.dispersion_formula
#print axioms SSZ.D064.common_dispersion
#print axioms SSZ.D064.no_rotation
#print axioms SSZ.D064.zero_limit
#print axioms SSZ.D064.normalize_wave_number
#print axioms SSZ.D064.large_wave_number
#print axioms SSZ.D064.frequency_offset
#print axioms SSZ.D064.radial_scaling
#print axioms SSZ.D064.radial_order
#print axioms SSZ.D064.weak_remainder
