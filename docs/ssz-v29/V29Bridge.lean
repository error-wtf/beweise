import V29Power
open SSZPaper.Korrektur.Analytic SSZPaper.Korrektur.Plateau SSZ.M1 SSZ.V28
namespace SSZ.V29
noncomputable section

theorem radial_residual {G L d : ℝ} (hg : 0 < G) (hd : 0 < d) {Z : ℝ → ℝ}
    (hz : ∀ r > 0, 0 < Z r) (hm : MonotoneOn Z (Set.Ioi 0))
    (h : ∀ r > 0, 2*G*d ≤ 4/9*r + 16/27*L^2*(Z r)^4/r)
    (r : ℝ) (hr : 0 < r) :
    max (d^2/(Z r)^8 - (64*L^2/(243*G^2))/(Z r)^4) 0 ≤ (64*L^4/(729*G^2))/r^2 := by
  refine max_le ?_ (by positivity)
  rcases le_total r (9/4*G*d) with hs|hs
  · linarith [sharp_inner hg hr (hz r hr) hs (h r hr)]
  · have hp : 0 < 9/4*G*d := by positivity
    have hh := improved_inner_comparison hp le_rfl (h _ hp)
    exact (sub_nonpos.mpr (outer_comparison hg (hz _ hp) (hm hp hr hs) hh)).trans (by positivity)

variable (p : Parameters)
def A := 64*p.ell^4/(729*p.G^2)
def B := 64*p.ell^2/(243*p.G^2)
def C := max (B p / mstar p ^ 2) (4*A p)
def distance (u : QuarticDomain p) := asymptoticPlateau p - (W2 p u.1.2 + W4 p u.1.2)

/-- The missing integral comparison and Hardy step, kept explicit. -/
def IntegralControl : Prop := ∀ u : QuarticDomain p, 0 < distance p u →
  ∃ M K : ℝ, mstar p ^ 2 * M ≤ weightedV p u.1.1 u.1.2 ∧ K ≤ 4 * matterT u.1.1 ∧
    J4 p u * distance p u ^ 2 ≤ B p * M + A p * K

theorem improved_mixed_hardy_bound (hi : IntegralControl p) (u : QuarticDomain p)
    (hd : 0 < distance p u) :
    J4 p u * distance p u ^ 2 ≤ C p * (matterT u.1.1 + weightedV p u.1.1 u.1.2) := by
  obtain ⟨M,K,hm,hk,h⟩ := hi u hd
  have ha : 0 ≤ A p := by unfold A; positivity
  have hb : 0 ≤ B p := by unfold B; positivity
  have hp : 0 < mstar p := Real.sqrt_pos.2 (sub_pos.mpr p.lamLt)
  have he := mul_le_mul_of_nonneg_left hm (div_nonneg hb (sq_nonneg (mstar p)))
  rw [← mul_assoc, div_mul_cancel₀ _ (by positivity : mstar p ^ 2 ≠ 0)] at he
  unfold C
  rw [mul_add]
  exact h.trans (by
    linarith [mul_le_mul_of_nonneg_left hk ha,
      mul_le_mul_of_nonneg_right (le_max_left (B p / mstar p ^ 2) (4*A p))
        (weightedV_nonnegative p u.1.1 u.1.2),
      mul_le_mul_of_nonneg_right (le_max_right (B p / mstar p ^ 2) (4*A p))
        (matterT_nonnegative u.1.1)])

theorem deficit_bound (hi : IntegralControl p) (u : QuarticDomain p) : SSZ.V28.gap p u ≤ C p := by
  let d := distance p u
  let t := matterT u.1.1 + weightedV p u.1.1 u.1.2
  have ht : 0 ≤ t := add_nonneg (matterT_nonnegative _) (weightedV_nonnegative _ _ _)
  have hj := concrete_J_positive p u
  have hc : 0 ≤ C p := by unfold C A B; positivity
  unfold SSZ.V28.gap
  rw [show asymptoticPlateau p - H4 p u = d - t by unfold d distance t H4; ring]
  by_cases hd : 0 < d
  · have hh : J4 p u * d^2 ≤ C p*t := improved_mixed_hardy_bound p hi u hd
    have hp : 0 < t := by
      by_contra! h
      exact (not_lt.mpr (hh.trans (mul_nonpos_of_nonneg_of_nonpos hc h))) (by positivity)
    exact deficit_of_weighted_bound hj hp hh
  · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith : d-t ≤ 0)).trans hc

theorem bounded_of_control (hi : IntegralControl p) : BddAbove (Set.range (SSZ.V28.gap p)) := by
  exact ⟨C p,by rintro _ ⟨u,rfl⟩; exact deficit_bound p hi u⟩

theorem critical_upper (hi : IntegralControl p) : critical p ≤ Real.sqrt (C p) := by
  obtain ⟨u,_⟩ := positive_gap p
  apply Real.sqrt_le_sqrt
  exact csSup_le ⟨_,u,rfl⟩ (by rintro _ ⟨v,rfl⟩; exact deficit_bound p hi v)

theorem finite_plateau_of_control (hi : IntegralControl p)
    (hs : ∀ Q > 0, quarticInfimum p Q < asymptoticPlateau p →
      ∃ u, SSZPaper.GlobalMinimum (quarticFunctional p Q) u) :
    FinitePlateauTarget p :=
  (finitePlateauTarget_iff p).mpr ⟨⟨C p, deficit_bound p hi⟩,hs⟩
end
open Filter Topology
variable (p : Parameters)

theorem no_energy_dichotomy {q r : ℝ} (hq : 0 < q) (hr : 0 < r)
    (u v : ℕ → QuarticDomain p) :
    ¬ Tendsto (fun n => quarticFunctional p q (u n) + quarticFunctional p r (v n))
      atTop (𝓝 (quarticInfimum p (q+r))) := by
  intro h
  have a := quarticInfimum_witness p hq
  have b := quarticInfimum_witness p hr
  have c := quarticInfimum_witness p (add_pos hq hr)
  exact (not_le.mpr (quartic_strict_subadditivity p hq hr a b c))
    (ge_of_tendsto h (Eventually.of_forall fun n => add_le_add (a.1 (u n)) (b.1 (v n))))

theorem no_free_limit {Q : ℝ} (hQ : 0 < Q) (u : ℕ → QuarticDomain p)
    (hu : Tendsto (fun n => quarticFunctional p Q (u n)) atTop (𝓝 (quarticInfimum p Q))) :
    ¬ Tendsto (fun n => H4 p (u n) - p.m^2 * J4 p (u n)) atTop (𝓝 0) := by
  intro h
  have ht := hu.sub h
  rw [sub_zero] at ht
  apply (not_le.mpr (quarticInfimum_lt_mQ p hQ))
  apply ge_of_tendsto ht
  filter_upwards with n
  change p.m * Q ≤ quarticFunctional p Q (u n) - (H4 p (u n) - p.m^2 * J4 p (u n))
  rw [concrete_energy_identity]
  unfold energy
  have hj := concrete_J_positive p (u n)
  field_simp
  nlinarith [sq_nonneg (Q - 2*p.m*J4 p (u n))]
end SSZ.V29
