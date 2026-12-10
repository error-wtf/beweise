import CarmenCore.RelativePhase

set_option autoImplicit false
open scoped BigOperators
namespace CarmenCore
noncomputable section

/- V14: algebraic, closed-form derivative and finite-series part. The continuous integral,
   convergence and physical identification are documented separately. -/
def chartRatio (b : ℝ) : ℝ := (1+b)/(1-b)
def chartInverse (r : ℝ) : ℝ := (r-1)/(r+1)
def chartEven (b : ℝ) : ℝ := 1/(1-b^2)
def chartOdd (b : ℝ) : ℝ := b/(1-b^2)
def chartPlus (p m : ℝ) : ℝ := (p+m)/2
def chartMinus (p m : ℝ) : ℝ := (p-m)/2

theorem chart_ratio_positive (b : ℝ) (h : |b|<1) : 0<chartRatio b := by
  unfold chartRatio
  exact div_pos (by linarith [(abs_lt.mp h).1]) (by linarith [(abs_lt.mp h).2])

theorem chart_inverse_sublight (r : ℝ) (hr : 0<r) : |chartInverse r|<1 := by
  have hp : 0<r+1 := by linarith
  unfold chartInverse
  apply abs_lt.mpr
  constructor
  · apply (lt_div_iff₀ hp).2
    linarith
  · apply (div_lt_iff₀ hp).2
    linarith

theorem chart_inverse_ratio (b : ℝ) (h : |b|<1) : chartInverse (chartRatio b)=b := by
  have hm : 1-b≠0 := by linarith [(abs_lt.mp h).2]
  have he : chartRatio b+1=2/(1-b) := by
    unfold chartRatio
    field_simp [hm]
    ring
  have hn : chartRatio b+1≠0 := by rw [he]; exact div_ne_zero (by norm_num) hm
  apply (div_eq_iff hn).2
  unfold chartRatio
  field_simp [hm]
  ring

theorem chart_ratio_inverse (r : ℝ) (hr : 0<r) : chartRatio (chartInverse r)=r := by
  have hp : r+1≠0 := by linarith
  have h : 1-chartInverse r≠0 := by
    have hb := (abs_lt.mp (chart_inverse_sublight r hr)).2
    linarith
  apply (div_eq_iff h).2
  unfold chartInverse
  field_simp [hp]
  ring

theorem chart_ratio_reverse (b : ℝ) (h : |b|<1) : chartRatio (-b)*chartRatio b=1 := by
  have hm : 1-b≠0 := by linarith [(abs_lt.mp h).2]
  have hp : 1+b≠0 := by linarith [(abs_lt.mp h).1]
  unfold chartRatio
  rw [show 1+(-b)=1-b by ring, show 1-(-b)=1+b by ring]
  field_simp [hm,hp]

theorem chart_even_reverse (b : ℝ) : chartEven (-b)=chartEven b := by
  simp [chartEven]

theorem chart_odd_reverse (b : ℝ) : chartOdd (-b)= -chartOdd b := by
  simp [chartOdd]
  ring

theorem chart_reconstruct_beta (b : ℝ) (h : |b|<1) : chartOdd b/chartEven b=b := by
  have hn : 1-b^2≠0 := ne_of_gt (sublight_radicand b h)
  unfold chartOdd chartEven
  field_simp [hn]

theorem chart_norm_hyperbola (b : ℝ) (h : |b|<1) :
    chartEven b^2-chartOdd b^2=chartEven b := by
  have hn : 1-b^2≠0 := ne_of_gt (sublight_radicand b h)
  unfold chartEven chartOdd
  field_simp [hn]

theorem chart_directed_plus (b : ℝ) (h : |b|<1) :
    chartEven b+chartOdd b=1/(1-b) := by
  have hn : 1-b^2≠0 := ne_of_gt (sublight_radicand b h)
  have hm : 1-b≠0 := by linarith [(abs_lt.mp h).2]
  unfold chartEven chartOdd
  field_simp [hn,hm]
  ring

theorem chart_directed_minus (b : ℝ) (h : |b|<1) :
    chartEven b-chartOdd b=1/(1+b) := by
  have hn : 1-b^2≠0 := ne_of_gt (sublight_radicand b h)
  have hp : 1+b≠0 := by linarith [(abs_lt.mp h).1]
  unfold chartEven chartOdd
  field_simp [hn,hp]
  ring

theorem chart_pair_product (p m : ℝ) : chartPlus p m^2-chartMinus p m^2=p*m := by
  unfold chartPlus chartMinus
  ring

theorem chart_pair_inverse (p m : ℝ) :
    chartPlus p m+chartMinus p m=p ∧ chartPlus p m-chartMinus p m=m := by
  constructor <;> unfold chartPlus chartMinus <;> ring

theorem chart_ratio_composition (a b : ℝ) (ha : |a|<1) (hb : |b|<1)
    (hd : 1+a*b≠0) (hc : 1-(a+b)/(1+a*b)≠0) :
    chartRatio ((a+b)/(1+a*b))=chartRatio a*chartRatio b := by
  have _hc := hc
  have h1 : 1-a≠0 := by linarith [(abs_lt.mp ha).2]
  have h2 : 1-b≠0 := by linarith [(abs_lt.mp hb).2]
  have e0 : 1 + (a+b)/(1+a*b) = (1+a)*(1+b)/(1+a*b) := by
    rw [eq_div_iff hd, add_mul, div_mul_cancel₀ _ hd]
    ring
  have e1 : 1 - (a+b)/(1+a*b) = (1-a)*(1-b)/(1+a*b) := by
    rw [eq_div_iff hd, sub_mul, div_mul_cancel₀ _ hd]
    ring
  unfold chartRatio
  rw [e0, e1, div_div_eq_mul_div, div_mul_cancel₀ _ hd, div_mul_div_comm]

/- Signed beta and common scale of two positive measured times. -/
theorem chart_measured_inverse (p m : ℝ) (hp : 0<p) (hm : 0 < m) :
    chartInverse (p/m)=(p-m)/(p+m) := by
  have hsum : p+m≠0 := by linarith
  have hm0 : m≠0 := ne_of_gt hm
  have hratio : p/m+1≠0 := by positivity
  unfold chartInverse
  field_simp [hm0,hsum,hratio]

theorem chart_reconstruct_common_scale (p m : ℝ) (hp : 0<p) (hm : 0 < m) :
    (2*p*m/(p+m))/(1-(p-m)/(p+m))=p ∧
    (2*p*m/(p+m))/(1+(p-m)/(p+m))=m := by
  have hsum : p+m≠0 := by linarith
  have hminus : 1-(p-m)/(p+m)=2*m/(p+m) := by
    field_simp [hsum]
    ring
  have hplus : 1+(p-m)/(p+m)=2*p/(p+m) := by
    field_simp [hsum]
    ring
  rw [hminus,hplus]
  constructor <;> field_simp [hsum,ne_of_gt hp,ne_of_gt hm]

/- Finite truncations; index n counts terms starting with k=0. -/
def chartSeries (b : ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n, b^(2*k)/(2*(k:ℝ)+1)
def chartGeom (b : ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n, b^(2*k)

theorem chart_series_zero (n : ℕ) (hn : 0<n) : chartSeries 0 n=1 := by
  cases n with
  | zero => omega
  | succ n =>
    unfold chartSeries
    rw [Finset.sum_range_succ']
    have hz : (∑ k ∈ Finset.range n, (0:ℝ)^(2*(k+1))/(2*((k+1:ℕ):ℝ)+1))=0 := by
      apply Finset.sum_eq_zero
      intro k hk
      rw [zero_pow (by omega : 2*(k+1)≠0),zero_div]
    rw [hz]
    norm_num

theorem chart_series_reverse (b : ℝ) (n : ℕ) : chartSeries (-b) n=chartSeries b n := by
  unfold chartSeries
  apply Finset.sum_congr rfl
  intro k hk
  rw [pow_mul,pow_mul,neg_sq]

theorem chart_geom_finite_remainder (b : ℝ) (n : ℕ) :
    (1-b^2)*chartGeom b n=1-(b^2)^n := by
  unfold chartGeom
  have he : (∑ k ∈ Finset.range n,b^(2*k))=(∑ k ∈ Finset.range n,(b^2)^k) := by
    apply Finset.sum_congr rfl
    intro k hk
    rw [pow_mul]
  rw [he]
  exact geometric_remainder (b^2) n

theorem chart_coeff_inverse (k : ℕ) (a : ℝ) :
    (2*(k:ℝ)+1)*(a/(2*(k:ℝ)+1))=a := by
  have h : 2*(k:ℝ)+1≠0 := by positivity
  field_simp [h]

theorem chart_coeff_roundtrip (k : ℕ) (a : ℝ) :
    ((2*(k:ℝ)+1)*a)/(2*(k:ℝ)+1)=a := by
  have h : 2*(k:ℝ)+1≠0 := by positivity
  field_simp [h]

/- Invariant contraction in a 1+1 slice, with boost normalization explicit.
   This is a relative invariant, not a reconstruction of two four-vectors. -/
def chartMinkowski (u v : ℝ × ℝ) : ℝ := u.1*v.1-u.2*v.2

theorem chart_pair_invariant (b D : ℝ) (hD : D≠0) (h : D^2=1-b^2)
    (u v : ℝ × ℝ) :
    chartMinkowski (relativeTransfer b D u) (relativeTransfer b D v)=chartMinkowski u v := by
  unfold chartMinkowski relativeTransfer
  field_simp [hD]
  linear_combination -(u.1*v.1-u.2*v.2)*h

/- Scalar magnitude cannot encode a sign. -/
theorem chart_even_noninjective : ¬ Function.Injective chartEven := by
  intro h
  have he : chartEven (-(1/2:ℝ))=chartEven (1/2:ℝ) := chart_even_reverse _
  have hc := h he
  norm_num at hc


/- Closed-form representative; equal to the angular integral on |b|<1
   by the analytic proof in the paper. Integral equivalence remains a
   separate formalization obligation. -/
def chartEta (b : ℝ) : ℝ := (Real.log (1+b)-Real.log (1-b))/2
def chartIsotropic (b : ℝ) : ℝ := if b=0 then 1 else chartEta b/b

theorem chart_eta_zero : chartEta 0=0 := by
  norm_num [chartEta]

theorem chart_eta_reverse (b : ℝ) : chartEta (-b)= -chartEta b := by
  unfold chartEta
  rw [show 1+(-b)=1-b by ring, show 1-(-b)=1+b by ring]
  ring

theorem chart_isotropic_zero : chartIsotropic 0=1 := by
  simp [chartIsotropic]

theorem chart_beta_isotropic (b : ℝ) : b*chartIsotropic b=chartEta b := by
  by_cases hb : b=0
  · simp [hb,chartIsotropic,chart_eta_zero]
  · rw [chartIsotropic,ite_eq_right hb]
    field_simp [hb]

theorem chart_isotropic_reverse (b : ℝ) : chartIsotropic (-b)=chartIsotropic b := by
  by_cases hb : b=0
  · simp [hb]
  · simp only [chartIsotropic,ite_eq_right (neg_ne_zero.mpr hb),ite_eq_right hb,chart_eta_reverse]
    field_simp [hb]

theorem chart_eta_exp_ratio (b : ℝ) (h : |b|<1) :
    Real.exp (2*chartEta b)=chartRatio b := by
  have hp : 0<1+b := by linarith [(abs_lt.mp h).1]
  have hm : 0<1-b := by linarith [(abs_lt.mp h).2]
  rw [show 2*chartEta b=Real.log (1+b)-Real.log (1-b) by unfold chartEta; ring]
  simp only [chartRatio,Real.exp_sub,Real.exp_log hp,Real.exp_log hm]

theorem chart_eta_derivative (b : ℝ) (h : |b|<1) :
    HasDerivAt chartEta (chartEven b) b := by
  have hp : 1+b≠0 := by linarith [(abs_lt.mp h).1]
  have hm : 1-b≠0 := by linarith [(abs_lt.mp h).2]
  have hn : 1-b^2≠0 := ne_of_gt (sublight_radicand b h)
  have hplus : HasDerivAt (fun x : ℝ => 1+x) 1 b := by
    have h1 : HasDerivAt (fun x : ℝ => 1+x) (0+(1:ℝ)) b :=
      (hasDerivAt_const b (1:ℝ)).add (hasDerivAt_id b)
    rw [zero_add] at h1
    exact h1
  have hminus : HasDerivAt (fun x : ℝ => 1-x) (-1) b := by
    have h1 : HasDerivAt (fun x : ℝ => 1-x) (0-(1:ℝ)) b :=
      (hasDerivAt_const b (1:ℝ)).sub (hasDerivAt_id b)
    rw [zero_sub] at h1
    exact h1
  have hlp : HasDerivAt (fun x : ℝ => Real.log (1+x)) ((1+b)⁻¹) b := by
    have h1 : HasDerivAt (fun x : ℝ => Real.log (1+x)) ((1+b)⁻¹*1) b :=
      (Real.hasDerivAt_log hp).comp b hplus
    rw [mul_one] at h1
    exact h1
  have hlm : HasDerivAt (fun x : ℝ => Real.log (1-x)) ((1-b)⁻¹*(-1)) b :=
    (Real.hasDerivAt_log hm).comp b hminus
  have hsub : HasDerivAt (fun x : ℝ => Real.log (1+x)-Real.log (1-x))
      ((1+b)⁻¹-(1-b)⁻¹*(-1)) b := hlp.sub hlm
  have hdiv : HasDerivAt (fun x : ℝ => (Real.log (1+x)-Real.log (1-x))/2)
      (((1+b)⁻¹-(1-b)⁻¹*(-1))/2) b := hsub.div_const 2
  have hdv : (1:ℝ)/(1-b^2) = ((1+b)⁻¹-(1-b)⁻¹*(-1))/2 := by
    field_simp [hp,hm,hn]
    ring
  rw [show chartEta = fun x : ℝ => (Real.log (1+x)-Real.log (1-x))/2 from rfl]
  rw [show chartEven b = (1:ℝ)/(1-b^2) from rfl]
  rw [hdv]
  exact hdiv

theorem chart_beta_isotropic_derivative (b : ℝ) (h : |b|<1) :
    HasDerivAt (fun x : ℝ => x*chartIsotropic x) (chartEven b) b := by
  rw [show (fun x : ℝ => x*chartIsotropic x)=chartEta from funext chart_beta_isotropic]
  exact chart_eta_derivative b h

theorem chart_isotropic_noninjective : ¬ Function.Injective chartIsotropic := by
  intro h
  have he : chartIsotropic (-(1/2:ℝ))=chartIsotropic (1/2:ℝ) := chart_isotropic_reverse _
  have hc := h he
  norm_num at hc

end
end CarmenCore
