import korrektur.M1Ringwahl
open Filter Set MeasureTheory SSZPaper.Korrektur.Analytic
open scoped Topology
noncomputable section
namespace SSZ.M1


theorem select_annuli (a : ℕ → Space) (g : ℕ → Space → ℝ)
    {B : ℝ} (hi : ∀ n, Integrable (g n)) (hg : ∀ n x, 0 ≤ g n x)
    (hb : ∀ n, (∫ x, g n x) ≤ B) (R : ℕ → ℝ) (hp : ∀ n, 0 < R n)
    (ht : Tendsto R atTop atTop) :
    ∃ r : ℕ → ℝ, Tendsto r atTop atTop ∧
      (∀ n, R n ≤ r n ∧ 2*r n ≤ 2^(n+1)*R n) ∧
      Tendsto (fun n => ∫ x in annulus (a n) (r n), g n x) atTop (𝓝 0) := by
  have H (n : ℕ) := cheap_annulus (a n) (hi n) (hg n) (R n) (hb n) (n+1)
    (ε := (B+1)/((n:ℝ)+1)) (by
      push_cast
      rw [mul_div_cancel₀ _ (by positivity : (n:ℝ)+1 ≠ 0)]
      linarith)
  choose i h1 h2 using H
  let r (n : ℕ) := 2^(i n)*R n
  have lo (n : ℕ) : R n ≤ r n :=
    le_mul_of_one_le_left (hp n).le (one_le_pow₀ (by norm_num))
  refine ⟨r,tendsto_atTop_mono lo ht,fun n => ⟨lo n,?_⟩,?_⟩
  · unfold r
    rw [← mul_assoc,← pow_succ']
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (h1 n)) (hp n).le
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_const_nhds.div_atTop (show Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop from tendsto_atTop_mono (fun n => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop)) ?_ h2
    intro n
    exact integral_nonneg (hg n)
end SSZ.M1
#print axioms SSZ.M1.select_annuli
