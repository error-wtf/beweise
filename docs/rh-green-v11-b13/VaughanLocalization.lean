import MoebiusProducerReduction

open RH.ProducerReduction Finset
noncomputable section
namespace GreenV11.B13

/-- The sign is outside this summand in the producer identity. -/
def entry (W : ℝ → ℂ) (X : ℝ) (p : ℕ × ℕ) : ℂ :=
  μ p.1 * μ p.2 / ((p.1 : ℂ) * (p.2 : ℂ)) *
    vaughanK W ((p.1 : ℝ) * (p.2 : ℝ) / X)

def box (A B : ℕ) := (Icc 1 A) ×ˢ (Icc 1 B)

theorem box_card (A B : ℕ) : (box A B).card = A*B := by
  simp [box, card_product, Nat.card_Icc]

theorem mu_bound (d : ℕ) : ‖μ d‖ ≤ 1 := by
  rw [μ, Complex.norm_intCast]
  exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))

theorem reduction (W : ℝ → ℂ) {R X : ℝ} (hR : 1 < R) (hX : R < X)
    (hs : ∀ t : ℝ, t ∉ Set.Icc 1 R → W t = 0) :
    T_W W X = -∑ p ∈ box (Hcut R X) (Hcut R X), entry W X p := by
  rw [producer_reduction W hR hX hs, box, sum_product]
  rfl

theorem entry_bound {W : ℝ → ℂ} {X : ℝ} (hx : 0 < X)
    (hk : ∀ h : ℝ, 0 < h → ‖vaughanK W h‖ ≤ h^3)
    {A B : ℕ} {p : ℕ × ℕ} (hp : p ∈ box A B) :
    ‖entry W X p‖ ≤ ((A:ℝ)*B)^2/X^3 := by
  obtain ⟨⟨ha, ha'⟩, ⟨hb, hb'⟩⟩ := by
    simpa only [box, mem_product, mem_Icc] using hp
  have ha0 : 0 < (p.1:ℝ) := by exact_mod_cast (show 0 < p.1 from ha)
  have hb0 : 0 < (p.2:ℝ) := by exact_mod_cast (show 0 < p.2 from hb)
  have hm : ‖μ p.1‖ * ‖μ p.2‖ ≤ 1 :=
    (mul_le_mul (mu_bound _) (mu_bound _) (norm_nonneg _) zero_le_one).trans (by norm_num)
  have he : (p.1:ℝ)*p.2 ≤ (A:ℝ)*B := by exact_mod_cast Nat.mul_le_mul ha' hb'
  simp only [entry, norm_mul, norm_div, Complex.norm_natCast]
  calc
    _ ≤ 1/((p.1:ℝ)*p.2)*(((p.1:ℝ)*p.2/X)^3) :=
      mul_le_mul (div_le_div_of_nonneg_right hm (by positivity)) (hk _ (by positivity))
        (norm_nonneg _) (by positivity)
    _ = ((p.1:ℝ)*p.2)^2/X^3 := by field_simp
    _ ≤ _ := by gcongr

theorem sparse_bound {W : ℝ → ℂ} {X : ℝ} (hx : 0 < X)
    (hk : ∀ h : ℝ, 0 < h → ‖vaughanK W h‖ ≤ h^3)
    {A B : ℕ} {S : Finset (ℕ × ℕ)} (hs : S ⊆ box A B) :
    ‖∑ p ∈ S, entry W X p‖ ≤ (S.card:ℝ)*(((A:ℝ)*B)^2/X^3) := by
  rw [← nsmul_eq_mul]
  exact (norm_sum_le _ _).trans (sum_le_card_nsmul _ _ _ fun _ hp => entry_bound hx hk (hs hp))

theorem rectangle_bound {W : ℝ → ℂ} {X : ℝ} (hx : 0 < X)
    (hk : ∀ h : ℝ, 0 < h → ‖vaughanK W h‖ ≤ h^3)
    {A B : ℕ} {S : Finset (ℕ × ℕ)} (hs : S ⊆ box A B) :
    ‖∑ p ∈ S, entry W X p‖ ≤ ((A:ℝ)*B/X)^3 := by
  have hc := card_le_card hs
  rw [box_card] at hc
  refine (sparse_bound hx hk hs).trans ?_
  calc
    _ ≤ ((A:ℝ)*B)*(((A:ℝ)*B)^2/X^3) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
    _ = _ := by ring

theorem box_mono {A B C D : ℕ} (h : A ≤ C) (k : B ≤ D) : box A B ⊆ box C D := by
  intro p hp
  simp only [box, mem_product, mem_Icc] at hp ⊢
  omega

/-- Only indices larger than D in both coordinates, excluding S. -/
def core (H D : ℕ) (S : Finset (ℕ × ℕ)) :=
  ((box H H \ box D H) \ box H D) \ S

theorem discard {W : ℝ → ℂ} {X : ℝ} (hx : 0 < X)
    (hk : ∀ h : ℝ, 0 < h → ‖vaughanK W h‖ ≤ h^3) (D H : ℕ)
    (S : Finset (ℕ × ℕ)) :
    ‖(∑ p ∈ box H H, entry W X p) - ∑ p ∈ core H D S, entry W X p‖ ≤
    2*((D:ℝ)*H/X)^3 + (S.card:ℝ)*(((H:ℝ)*H)^2/X^3) := by
  let A := box H H
  let B := A \ box D H
  let C := B \ box H D
  let F := fun s : Finset (ℕ × ℕ) => ∑ p ∈ s, entry W X p
  have diff (U V : Finset (ℕ × ℕ)) : F U - F (U \ V) = F (U ∩ V) := by
    have e := sum_sdiff (f := entry W X) (inter_subset_left (s₁ := U) (s₂ := V))
    rw [show U \ (U ∩ V) = U \ V by ext; simp] at e
    unfold F
    exact sub_eq_of_eq_add' e.symm
  have left : ‖F A - F B‖ ≤ ((D:ℝ)*H/X)^3 := by
    rw [show B = A \ box D H from rfl, diff]
    exact rectangle_bound hx hk inter_subset_right
  have right : ‖F B - F C‖ ≤ ((D:ℝ)*H/X)^3 := by
    rw [show C = B \ box H D from rfl, diff, mul_comm (D:ℝ)]
    exact rectangle_bound hx hk inter_subset_right
  have sparse : ‖F C - F (C \ S)‖ ≤ (S.card:ℝ)*(((H:ℝ)*H)^2/X^3) := by
    rw [diff]
    have hs : C ∩ S ⊆ box H H := fun _ h => (mem_sdiff.mp (mem_sdiff.mp (mem_inter.mp h).1).1).1
    exact (sparse_bound hx hk hs).trans (mul_le_mul_of_nonneg_right
      (by exact_mod_cast card_le_card (inter_subset_right (s₁ := C) (s₂ := S))) (by positivity))
  change ‖F A - F (C \ S)‖ ≤ _
  refine (norm_sub_le_norm_sub_add_norm_sub (F A) (F C) _).trans ?_
  have h := (norm_sub_le_norm_sub_add_norm_sub (F A) (F B) (F C)).trans (add_le_add left right)
  rw [two_mul]
  exact add_le_add h sparse

theorem localization (W : ℝ → ℂ) {R X : ℝ} (hR : 1 < R) (hX : R < X)
    (hs : ∀ t : ℝ, t ∉ Set.Icc 1 R → W t = 0)
    (hk : ∀ h : ℝ, 0 < h → ‖vaughanK W h‖ ≤ h^3) (D : ℕ)
    (S : Finset (ℕ × ℕ)) :
    let H := Hcut R X
    ‖T_W W X + ∑ p ∈ core H D S, entry W X p‖ ≤
      2*((D:ℝ)*H/X)^3 + (S.card:ℝ)*(((H:ℝ)*H)^2/X^3) := by
  dsimp only
  rw [reduction W hR hX hs, neg_add_eq_sub, norm_sub_rev]
  exact discard (by linarith : 0 < X) hk D _ S

/-- Periodic Bernoulli weight on a single cell, before division by 3!. -/
def bern (u : ℝ) := u*(u-1/2)*(u-1)

theorem bern_bound {u : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1) : |bern u| ≤ 1/8 := by
  have ha : |u-1/2| ≤ 1/2 := abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hb : |u*(u-1)| ≤ 1/4 := by
    rw [abs_mul, abs_of_nonneg hu.1, abs_of_nonpos (by linarith [hu.2] : u-1 ≤ 0)]
    nlinarith [sq_nonneg (u-1/2)]
  rw [bern, mul_right_comm, abs_mul]
  exact (mul_le_mul hb ha (abs_nonneg _) (by norm_num)).trans (by norm_num)

theorem variation_budget {v a b c : ℝ} (hv : 1 ≤ v)
    (ha : |a| ≤ 3) (hb : |b| ≤ 4) (hc : |c| ≤ 1/2) :
    |(-6*a + 11*b - 6*c)/v^4| ≤ 65 := by
  rw [abs_div, abs_pow, abs_of_pos (by linarith : 0 < v)]
  apply div_le_of_le_mul₀ (by positivity) (by norm_num)
  rw [abs_le] at *
  constructor <;> linarith [one_le_pow₀ hv (n := 4)]

theorem quadrature_budget {h : ℝ} (hh : 0 < h) {z : ℂ}
    (hz : ‖z‖ ≤ h^3/6*(1/8)*(16+65*(5/4-1))) : ‖z‖ ≤ h^3 := by
  linarith [pow_pos hh 3]

theorem scale_budget {X H D R k n : ℝ} (hx : 0 < X) (hh : 0 ≤ H)
    (hr : 0 < R) (hk : 0 ≤ k)
    (hH : H ≤ Real.sqrt R * Real.sqrt X) (hD : D^3 ≤ X) (hn : n ≤ k*H) :
    2*(D*H/X)^3+n*((H*H)^2/X^3) ≤
      (2*(Real.sqrt R)^3+k*(Real.sqrt R)^5)/Real.sqrt X := by
  have h3 := pow_le_pow_left₀ hh hH 3
  have h5 := pow_le_pow_left₀ hh hH 5
  have h1 := mul_le_mul hD h3 (by positivity) hx.le
  have h2 := mul_le_mul_of_nonneg_right hn (pow_nonneg hh 4)
  have h4 := mul_le_mul_of_nonneg_left h5 hk
  have h6 : 2*D^3*H^3+n*H^4 ≤ 2*X*(Real.sqrt R * Real.sqrt X)^3 +
      k*(Real.sqrt R * Real.sqrt X)^5 := by linarith
  calc
    _ = (2*D^3*H^3+n*H^4)/X^3 := by ring
    _ ≤ _ := (div_le_div_of_nonneg_right h6 (by positivity : 0 ≤ X^3)).trans (by
      apply le_of_eq
      field_simp
      ring_nf
      simp [show Real.sqrt X ^ 4 = X^2 by rw [show 4 = 2*2 by decide, pow_mul, Real.sq_sqrt hx.le],
        show Real.sqrt X ^ 6 = X^3 by rw [show 6 = 2*3 by decide, pow_mul, Real.sq_sqrt hx.le]]
      ring)

theorem localized_bound (W : ℝ → ℂ) {R X : ℝ} (hR : 1 < R) (hX : R < X)
    (hs : ∀ t : ℝ, t ∉ Set.Icc 1 R → W t = 0)
    (hk : ∀ h : ℝ, 0 < h → ‖vaughanK W h‖ ≤ h^3)
    {D : ℕ} (hD : (D:ℝ)^3 ≤ X) {k : ℝ} (hk0 : 0 ≤ k)
    {S : Finset (ℕ × ℕ)} (hn : (S.card:ℝ) ≤ k*Hcut R X) :
    ‖T_W W X + ∑ p ∈ core (Hcut R X) D S, entry W X p‖ ≤
      (2*(Real.sqrt R)^3+k*(Real.sqrt R)^5)/Real.sqrt X := by
  have hr : 0 < R := by linarith
  have hx : 0 < X := by linarith
  have hH : (Hcut R X : ℝ) ≤ Real.sqrt R * Real.sqrt X := by
    rw [← Real.sqrt_mul hr.le]
    exact Nat.floor_le (Real.sqrt_nonneg _)
  exact (localization W hR hX hs hk D S).trans
    (scale_budget hx (Nat.cast_nonneg _) hr hk0 hH hD hn)

theorem one_sided {T B : ℂ} {E : ℝ} (h : ‖T+B‖ ≤ E) :
    -B.re-E ≤ T.re ∧ T.re ≤ -B.re+E := by
  have a := abs_le.mp ((Complex.abs_re_le_norm (T+B)).trans h)
  rw [Complex.add_re] at a
  constructor <;> linarith [a.1,a.2]

/-- One orientation of the rays. Non-reduced parameters merely duplicate points. -/
def rays (H Q : ℕ) :=
  (Icc 1 Q).biUnion fun v =>
    ((Icc 1 v) ×ˢ (Icc 1 (H/v))).image (fun a => (a.1*a.2,v*a.2))

theorem rays_card (H Q : ℕ) : (rays H Q).card ≤ Q*H := by
  apply (Finset.card_biUnion_le).trans
  calc
    _ ≤ ∑ _v ∈ Icc 1 Q, H := by
      apply sum_le_sum
      intro v _
      apply card_image_le.trans
      simp only [card_product, Nat.card_Icc, Nat.add_sub_cancel]
      exact Nat.mul_div_le H v
    _ = _ := by simp [Nat.card_Icc]

def bothRays (H Q : ℕ) := rays H Q ∪ (rays H Q).image Prod.swap

theorem both_card (H Q : ℕ) : (bothRays H Q).card ≤ 2*Q*H := by
  have hc := rays_card H Q
  apply (card_union_le _ _).trans
  have hs : ((rays H Q).image Prod.swap).card ≤ Q*H := card_image_le.trans hc
  rw [mul_assoc, two_mul]
  exact Nat.add_le_add hc hs

theorem ray_mem {H Q u v g : ℕ} (hu : 1 ≤ u) (hv : u ≤ v) (hq : v ≤ Q)
    (hg : 1 ≤ g) (hh : v*g ≤ H) : (u*g,v*g) ∈ bothRays H Q := by
  apply mem_union_left
  apply mem_biUnion.mpr
  refine ⟨v, mem_Icc.mpr ⟨by omega, hq⟩, mem_image.mpr ⟨(u,g), ?_, rfl⟩⟩
  exact mem_product.mpr ⟨mem_Icc.mpr ⟨hu,hv⟩, mem_Icc.mpr ⟨hg,
    (Nat.le_div_iff_mul_le (by omega)).mpr (by rwa [mul_comm])⟩⟩

theorem slope_localization (W : ℝ → ℂ) {R X : ℝ} (hR : 1 < R) (hX : R < X)
    (hs : ∀ t : ℝ, t ∉ Set.Icc 1 R → W t = 0)
    (hk : ∀ h : ℝ, 0 < h → ‖vaughanK W h‖ ≤ h^3)
    {D : ℕ} (hD : (D:ℝ)^3 ≤ X) (Q : ℕ) :
    let H := Hcut R X
    ‖T_W W X + ∑ p ∈ core H D (bothRays H Q), entry W X p‖ ≤
      (2*(Real.sqrt R)^3+2*(Q:ℝ)*(Real.sqrt R)^5)/Real.sqrt X := by
  dsimp only
  exact localized_bound W hR hX hs hk hD (by positivity : 0 ≤ 2*(Q:ℝ))
    (by exact_mod_cast both_card (Hcut R X) Q)

end GreenV11.B13
