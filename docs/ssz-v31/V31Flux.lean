import V31Scale
open Filter Topology Set SSZPaper.Korrektur.Analytic
namespace SSZ.V31
noncomputable section

theorem virial_balance {A B : ℝ} (h : ∀ a : ℝ, 0 < a → A+B ≤ a*A+B/a) : A = B := by
  have hm : IsLocalMin (fun a : ℝ => a*A+B/a) 1 := by
    filter_upwards [lt_mem_nhds (show (0:ℝ)<1 by norm_num)] with a ha
    simpa using h a ha
  have he := hm.hasDerivAt_eq_zero (((hasDerivAt_id' (1:ℝ)).mul_const A).add
    ((hasDerivAt_const (1:ℝ) B).div (hasDerivAt_id' (1:ℝ)) one_ne_zero))
  norm_num at he
  linarith

theorem virial_field (p : Parameters) (y : SegmentProfile)
    (h : ∀ a : ℝ, ∀ ha : 0 < a, W2 p y + W4 p y ≤
      W2 p (segD ha y) + W4 p (segD ha y)) :
    W2 p y = W4 p y := by
  apply virial_balance
  intro a ha
  simpa [(dilation ha p y).1,(dilation ha p y).2,div_eq_inv_mul] using h a ha

def flux (l r z v : ℝ) := r^2*(v/z^2+8*l^2*v^3)

theorem flux_identity {Z F : ℝ → ℝ} {l r v : ℝ} (hz : 0 < Z r)
    (hd : HasDerivAt Z v r) (hf : F r = flux l r (Z r) v)
    (hel : HasDerivAt F (-(r^2)*v^2/(Z r)^3) r) :
    HasDerivAt (fun x => Z x * F x) (8*l^2*r^2*v^4) r := by
  convert hd.mul hel using 1
  rw [hf]
  unfold flux
  field_simp
  ring

theorem increasing_limit {f : ℝ → ℝ} {L : ℝ} (hl : Tendsto f atTop (𝓝 L))
    (h : ∀ x ≥ (1:ℝ), ∃ d ≥ (0:ℝ), HasDerivAt f d x) {r : ℝ} (hr : 1 ≤ r) :
    f r ≤ L := by
  have hm : MonotoneOn f (Ici 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 1)
    · intro x hx
      obtain ⟨_,_,hd⟩ := h x hx
      exact hd.continuousAt.continuousWithinAt
    · intro x hx
      obtain ⟨_,_,hd⟩ := h x (interior_subset hx)
      exact hd.differentiableAt.differentiableWithinAt
    · intro x hx
      obtain ⟨_,hn,hd⟩ := h x (interior_subset hx)
      rwa [hd.deriv]
  exact ge_of_tendsto hl ((eventually_ge_atTop r).mono fun _ hs => hm hr (hr.trans hs) hs)

theorem tail_bound {f : ℝ → ℝ} {L C : ℝ} (hl : Tendsto f atTop (𝓝 L))
    (hc : 0 ≤ C) (h : ∀ x ≥ (1:ℝ), ∃ d ≤ C/x^6, HasDerivAt f d x)
    {r : ℝ} (hr : 1 ≤ r) : L - f r ≤ C/r^5 := by
  have ht : Tendsto (fun x : ℝ => C/x^5) atTop (𝓝 0) :=
    (tendsto_pow_atTop (by decide : 5 ≠ 0)).const_div_atTop C
  have hu := hl.neg.sub ht
  have hh : -f r - C/r^5 ≤ -L - 0 := by
    apply increasing_limit hu _ hr
    intro x hx
    have hp : 0 < x := by linarith
    obtain ⟨d,hd,he⟩ := h x hx
    refine ⟨_,?_,he.neg.sub ((hasDerivAt_const x C).div (hasDerivAt_pow 5 x) (by positivity))⟩
    norm_num
    field_simp at hd ⊢
    nlinarith
  linarith

structure Exterior (l P : ℝ) (Z F v : ℝ → ℝ) : Prop where
  pos : ∀ r ≥ 1, 0 < Z r
  cap : ∀ r ≥ 1, Z r ≤ 1
  mono : ∀ r ≥ 1, 0 ≤ v r
  dz : ∀ r ≥ 1, HasDerivAt Z (v r) r
  eqn : ∀ r ≥ 1, F r = flux l r (Z r) (v r)
  el : ∀ r ≥ 1, HasDerivAt F (-(r^2)*(v r)^2/(Z r)^3) r
  norm : Tendsto Z atTop (𝓝 1)
  limit : Tendsto F atTop (𝓝 P)

variable {l P : ℝ} {Z F v : ℝ → ℝ}
theorem Exterior.product_limit (h : Exterior l P Z F v) :
    Tendsto (fun x => Z x*F x) atTop (𝓝 P) := by simpa using h.norm.mul h.limit

theorem Exterior.basic (h : Exterior l P Z F v) {r : ℝ} (hr : 1 ≤ r) :
    r^2*v r ≤ r^2*(v r/Z r) ∧ r^2*(v r/Z r) ≤ Z r*F r ∧ Z r*F r ≤ P := by
  have hp := h.pos r hr
  have hv := h.mono r hr
  refine ⟨mul_le_mul_of_nonneg_left ((le_div_iff₀ hp).mpr
    (mul_le_of_le_one_right hv (h.cap r hr))) (sq_nonneg _),?_,?_⟩
  · rw [h.eqn r hr]
    unfold flux
    field_simp
    nlinarith only [show 0 ≤ 8*l^2*(v r)^3*(Z r)^2 by positivity]
  · apply increasing_limit h.product_limit _ hr
    intro x hx
    exact ⟨_,by positivity,flux_identity (h.pos x hx) (h.dz x hx) (h.eqn x hx) (h.el x hx)⟩

theorem Exterior.gradient (h : Exterior l P Z F v) {r : ℝ} (hr : 1 ≤ r) :
    v r ≤ P/r^2 := by
  have hp : 0 < r := by linarith
  obtain ⟨a,b,c⟩ := h.basic hr
  rw [le_div_iff₀ (by positivity),mul_comm]
  exact a.trans (b.trans c)

theorem Exterior.remainder (h : Exterior l P Z F v) {r : ℝ} (hr : 1 ≤ r) :
    P-Z r*F r ≤ (8*l^2*P^4)/r^5 := by
  apply tail_bound h.product_limit (by positivity) _ hr
  intro x hx
  have hp : 0 < x := by linarith
  refine ⟨_,?_,flux_identity (h.pos x hx) (h.dz x hx) (h.eqn x hx) (h.el x hx)⟩
  have he := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (h.mono x hx) (h.gradient hx) 4)
    (show 0 ≤ 8*l^2*x^2 by positivity)
  field_simp at he ⊢
  linarith

theorem Exterior.far_field (h : Exterior l P Z F v) {r : ℝ} (hr : 1 ≤ r) :
    0 ≤ Real.log (Z r)+P/r ∧
    Real.log (Z r)+P/r ≤ (8*l^2*P^4 + 8*l^2*P^3)/r^5 := by
  have hn : 0 ≤ P := by
    obtain ⟨a,b,c⟩ := h.basic hr
    exact (mul_nonneg (sq_nonneg _) (h.mono r hr)).trans (a.trans (b.trans c))
  have ht := (h.norm.log one_ne_zero).add ((show Tendsto (fun x : ℝ => x) atTop atTop from tendsto_id).const_div_atTop P)
  have hl : Tendsto (fun x => -(Real.log (Z x)+P/x)) atTop (𝓝 0) := by
    simpa using ht.neg
  have hd (x : ℝ) (hx : 1 ≤ x) :
      HasDerivAt (fun y => -(Real.log (Z y)+P/y)) (P/x^2-v x/Z x) x := by
    have hp : 0 < x := by linarith
    convert (((h.dz x hx).log (h.pos x hx).ne').add
      ((hasDerivAt_const x P).div (hasDerivAt_id' x) hp.ne')).neg using 1
    ring
  constructor
  · have hh : -(Real.log (Z r)+P/r) ≤ 0 := by
      apply increasing_limit hl _ hr
      intro x hx
      have hp : 0 < x := by linarith
      obtain ⟨_,b,c⟩ := h.basic hx
      exact ⟨_,sub_nonneg.mpr ((le_div_iff₀ (by positivity)).mpr (by rw [mul_comm];exact b.trans c)),hd x hx⟩
    linarith
  · rw [← neg_neg (Real.log (Z r)+P/r),← zero_sub (-(Real.log (Z r)+P/r))]
    apply tail_bound hl (by positivity) _ hr
    intro x hx
    refine ⟨_,?_,hd x hx⟩
    have hp : 0 < x := by linarith
    have hv := h.mono x hx
    have ha := h.remainder hx
    have hb : Z x * F x - x^2*(v x/Z x) ≤ 8*l^2*P^3/x^4 := by
      have hz := h.pos x hx
      have he := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv (h.gradient hx) 3)
        (show 0 ≤ 8*l^2*x^2 by positivity)
      have hi : Z x*F x - x^2*(v x/Z x) = 8*l^2*x^2*(v x)^3*Z x := by
        rw [h.eqn x hx]
        unfold flux
        field_simp
        ring
      rw [hi]
      apply (mul_le_of_le_one_right (by positivity) (h.cap x hx)).trans
      field_simp at he ⊢
      linarith
    have ha' := ha.trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (show x^4 ≤ x^5 by exact pow_le_pow_right₀ hx (by decide)))
    have hh := add_le_add ha' hb
    rw [← add_div] at hh
    have hz := h.pos x hx
    field_simp at hh ⊢
    linarith
end
end SSZ.V31
