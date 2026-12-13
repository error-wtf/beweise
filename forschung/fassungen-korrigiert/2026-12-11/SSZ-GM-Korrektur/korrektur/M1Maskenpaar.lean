import korrektur.M1Zulaessigkeit
open Filter Set MeasureTheory SSZPaper.Korrektur.Analytic
open scoped Topology ENNReal
noncomputable section
namespace SSZ.M1

def maskJ {p : Parameters} (m : Mask) (s : QuarticDomain p) :=
  weightedNorm (maskedMatter m s.1.1) (maskedField m s.1.2)

def Ready {p : Parameters} (s : QuarticDomain p) (m : Mask) :=
  SafeField s.1.2 ∧ Integrable (fun x => (fieldGradientSq s.1.2 x)^2) ∧ 0 < maskJ m s

def localize {p : Parameters} (s : QuarticDomain p) (m : Mask) (h : Ready s m) : QuarticDomain p :=
  ⟨(maskedMatter m s.1.1,maskedField m s.1.2),
    safe_admissible p _ _ (mask_safe m _ h.1) (mask_fourth m _ h.1 h.2.1) h.2.2⟩

def FlatMask (m : Mask) (x : Space) (c : ℝ) :=
  m.a x = c ∧ ∀ i, partialD m.a i x = 0

def MaskPair (m k : Mask) (S : Set Space) (r : ℝ) :=
  ∀ᵐ x ∂volume,
    (x ∈ S → (∀ i, |partialD m.a i x| ≤ r) ∧ (∀ i, |partialD k.a i x| ≤ r)) ∧
    (x ∉ S → (FlatMask m x 1 ∧ FlatMask k x 0) ∨ (FlatMask k x 1 ∧ FlatMask m x 0))

theorem localize_one {p : Parameters} (s : QuarticDomain p) (m : Mask)
    (h : Ready s m) {x : Space} (hm : FlatMask m x 1) : SameSite s (localize s m h) x := by
  simp [SameSite,localize,hm.1,matterGradientSq,fieldGradientSq,
    maskedField,maskedMatter,maskedReal,hm.2,density]

theorem localize_zero {p : Parameters} (s : QuarticDomain p) (m : Mask)
    (h : Ready s m) {x : Space} (hm : FlatMask m x 0) : EmptySite (localize s m h) x := by
  simp [EmptySite,localize,hm.1,matterGradientSq,fieldGradientSq,
    maskedField,maskedMatter,maskedReal,hm.2,density]

theorem localize_product {p : Parameters} (s : QuarticDomain p) (m : Mask)
    (h : Ready s m) {x : Space} {r : ℝ} (hm : ∀ i, |partialD m.a i x| ≤ r) :
    CutAt p s (localize s m h) x r :=
  ⟨m.a x,fun i => partialD m.a i x,(m.bounds x).1,(m.bounds x).2,hm,mask_density _ _ _,
    rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩

theorem localize_pair {p : Parameters} (s : QuarticDomain p) (m k : Mask)
    (h : Ready s m) (g : Ready s k) {S : Set Space} {r : ℝ} (hm : MaskPair m k S r) :
    ShellCut p s (localize s m h) (localize s k g) S r := by
  filter_upwards [hm] with x hx
  refine ⟨fun hS => ⟨localize_product _ _ _ (hx.1 hS).1,localize_product _ _ _ (hx.1 hS).2⟩,?_⟩
  intro hS
  rcases hx.2 hS with ⟨a,b⟩|⟨a,b⟩
  · exact Or.inl ⟨localize_one _ _ _ a,localize_zero _ _ _ b⟩
  · exact Or.inr ⟨localize_one _ _ _ a,localize_zero _ _ _ b⟩

theorem no_mask_split (p : Parameters) :
    ∃ Q₀ > 0, ∀ Q : ℝ, 0 < Q → Q < Q₀ → ∀ e : ℝ, ∀ s : ℕ → QuarticDomain p,
    MinimizingSequence (quarticFunctional p Q) e s →
    ∀ (m k : ℕ → Mask) (a b : ℝ), 0 < a → 0 < b →
    Tendsto (fun n => maskJ (m n) (s n)) atTop (𝓝 a) →
    Tendsto (fun n => maskJ (k n) (s n)) atTop (𝓝 b) →
    ∀ (S : ℕ → Set Space) (r : ℕ → ℝ) (B : ℝ), 0 < B →
    Tendsto (fun n => ∫ x in S n, shellData (s n) x) atTop (𝓝 0) →
    (∀ᶠ n in atTop, MeasurableSet (S n) ∧ volume (S n) ≠ ⊤ ∧ 0 ≤ r n ∧ r n ≤ 1 ∧
      volume.real (S n)*(r n)^3 ≤ B ∧ MaskPair (m n) (k n) (S n) (r n)) → False := by
  classical
  obtain ⟨q,hq,H⟩ := no_thin_shell_split p
  obtain ⟨q1,hq1,K⟩ := small_charge_fourth p
  refine ⟨min q q1,lt_min hq hq1,?_⟩
  intro Q hQ hQq e s hs m k a b ha hb hm hk S r B hB hd hc
  obtain ⟨N,hN⟩ := K Q hQ (lt_min_iff.mp hQq).2 e s hs
  have he : ∀ᶠ n in atTop, Ready (s n) (m n) ∧ Ready (s n) (k n) := by
    filter_upwards [eventually_ge_atTop N,hm.eventually (lt_mem_nhds ha),
      hk.eventually (lt_mem_nhds hb)] with n hn h1 h2
    have hy : SafeField (s n).1.2 :=
      (hN n hn).1.mono fun _ hx => ⟨hx.1,hx.2.trans (by norm_num)⟩
    exact ⟨⟨hy,(hN n hn).2.1,h1⟩,⟨hy,(hN n hn).2.1,h2⟩⟩
  let L (w : ℕ → Mask) (n : ℕ) := if h : Ready (s n) (w n) then localize (s n) (w n) h else s n
  apply H Q hQ (lt_min_iff.mp hQq).1 e s (L m) (L k) hs a b ha hb _ _ S r B hB hd
  · filter_upwards [he,hc] with n hn h
    obtain ⟨h1,h2,h3,h4,h5,h6⟩ := h
    refine ⟨h1,h2,h3,h4,h5,?_⟩
    simp only [L,dite_eq_left hn.1,dite_eq_left hn.2]
    exact localize_pair _ _ _ _ _ h6
  · apply hm.congr'
    filter_upwards [he] with n hn
    simp only [L,dite_eq_left hn.1]; rfl
  · apply hk.congr'
    filter_upwards [he] with n hn
    simp only [L,dite_eq_left hn.2]; rfl

end SSZ.M1
#print axioms SSZ.M1.localize_one
#print axioms SSZ.M1.localize_zero
#print axioms SSZ.M1.localize_product
#print axioms SSZ.M1.localize_pair
#print axioms SSZ.M1.no_mask_split
