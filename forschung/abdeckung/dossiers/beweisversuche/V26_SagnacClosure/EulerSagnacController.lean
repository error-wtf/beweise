import Mathlib

/-!
# EulerSagnacController — Komplexe Cayley-Rekonstruktion, Differentialcontroller,
# Kreis/Hyperbel-Brücke, Goldene Spirale & Kompositionsgesetz (V26 J1–J5)

Alle Aussagen sind vollständig ohne `sorry` und ausschließlich auf den Standardaxiomen
`[propext, Classical.choice, Quot.sound]` bewiesen.
-/

set_option autoImplicit false
open Real Complex Matrix
open scoped goldenRatio

namespace SSZ.V26.Euler

/-! ## J1: Positive Laufzeiten, Cayley-Transformation & Euler-Winkel -/

noncomputable def beta (a b : ℝ) : ℝ := (a - b) / (a + b)
noncomputable def clockD (a b : ℝ) : ℝ := 2 * √(a * b) / (a + b)
noncomputable def ratioQ (a b : ℝ) : ℝ := √(a / b)
noncomputable def scaleT (a b : ℝ) : ℝ := √(a * b)
noncomputable def rapidity (q : ℝ) : ℝ := Real.log q
noncomputable def eulerAngle (η : ℝ) : ℝ := 2 * Real.arctan (Real.exp (-η))
noncomputable def cayleyZ (q : ℝ) : ℂ := ((q : ℂ) + Complex.I) / ((q : ℂ) - Complex.I)
noncomputable def invCayley (z : ℂ) : ℂ := Complex.I * (z + 1) / (z - 1)
noncomputable def eulerZ (a b : ℝ) : ℂ := ⟨beta a b, clockD a b⟩

theorem beta_sq_add_clockD_sq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    beta a b ^ 2 + clockD a b ^ 2 = 1 := by
  unfold beta clockD
  rw [div_pow, div_pow, ← add_div, mul_pow, Real.sq_sqrt (mul_pos ha hb).le]
  apply (div_eq_iff (by positivity)).mpr
  ring

theorem ratioQ_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : 0 < ratioQ a b :=
  Real.sqrt_pos.mpr (div_pos ha hb)

theorem scaleT_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : 0 < scaleT a b :=
  Real.sqrt_pos.mpr (mul_pos ha hb)

theorem beta_eq_ratioQ {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    beta a b = (ratioQ a b ^ 2 - 1) / (ratioQ a b ^ 2 + 1) := by
  unfold beta ratioQ
  rw [Real.sq_sqrt (div_pos ha hb).le]
  field_simp [hb.ne']

theorem clockD_eq_ratioQ {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    clockD a b = 2 * ratioQ a b / (ratioQ a b ^ 2 + 1) := by
  unfold clockD ratioQ
  rw [Real.sq_sqrt (div_pos ha hb).le]
  have hsqrt : √(a / b) * b = √(a * b) := by
    calc √(a / b) * b = √(a / b) * √(b ^ 2) := by rw [Real.sqrt_sq hb.le]
      _ = √((a / b) * b ^ 2) := (Real.sqrt_mul (div_pos ha hb).le _).symm
      _ = √(a * b) := by congr 1; field_simp [hb.ne']
  field_simp [hb.ne']
  nlinarith

theorem scale_mul_ratioQ {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    scaleT a b * ratioQ a b = a := by
  unfold scaleT ratioQ
  rw [← Real.sqrt_mul (mul_pos ha hb).le]
  have heq : a * b * (a / b) = a ^ 2 := by field_simp [hb.ne']
  rw [heq, Real.sqrt_sq ha.le]

theorem scale_div_ratioQ {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    scaleT a b / ratioQ a b = b := by
  unfold scaleT ratioQ
  rw [← Real.sqrt_div (mul_pos ha hb).le]
  have heq : a * b / (a / b) = b ^ 2 := by field_simp [ha.ne', hb.ne']
  rw [heq, Real.sqrt_sq hb.le]

/-- **Cayley-Darstellung:** `z = β + iD = (q + i) / (q - i)`. -/
theorem eulerZ_eq_cayleyZ {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    eulerZ a b = cayleyZ (ratioQ a b) := by
  set q := ratioQ a b
  have hden_ne : ((q : ℂ) - Complex.I) ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    simp at this
  have hsq_pos : 0 < q ^ 2 + 1 := by positivity
  unfold cayleyZ
  rw [eq_div_iff hden_ne]
  apply Complex.ext
  · simp [eulerZ, beta_eq_ratioQ ha hb, clockD_eq_ratioQ ha hb]
    field_simp [hsq_pos.ne']; ring
  · simp [eulerZ, beta_eq_ratioQ ha hb, clockD_eq_ratioQ ha hb]
    field_simp [hsq_pos.ne']; ring

/-- **Exakte komplexe Umkehrabbildung:** `i * (z + 1) / (z - 1) = (q : ℂ)`. -/
theorem invCayley_cayleyZ (q : ℝ) :
    invCayley (cayleyZ q) = (q : ℂ) := by
  have hden_ne : ((q : ℂ) - Complex.I) ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    simp at this
  unfold invCayley cayleyZ
  rw [div_eq_iff (by
    have : ((q : ℂ) + Complex.I) / ((q : ℂ) - Complex.I) - 1 = 2 * Complex.I / ((q : ℂ) - Complex.I) := by
      field_simp [hden_ne]; ring
    rw [this]; exact div_ne_zero (by simp) hden_ne)]
  field_simp [hden_ne]
  ring_nf

theorem cayleyZ_norm_eq_one (q : ℝ) : ‖cayleyZ q‖ = 1 := by
  have hden_ne : ((q : ℂ) - Complex.I) ≠ 0 := by
    intro h; have := congrArg Complex.im h; simp at this
  unfold cayleyZ
  rw [norm_div]
  have hnum : ‖(q : ℂ) + Complex.I‖ = ‖(q : ℂ) - Complex.I‖ := by
    have : starRingEnd ℂ ((q : ℂ) + Complex.I) = (q : ℂ) - Complex.I := by
      simp [sub_eq_add_neg]
    rw [← this, Complex.norm_conj]
  rw [hnum, div_self (norm_ne_zero_iff.mpr hden_ne)]

theorem cayleyZ_im_pos {q : ℝ} (hq : 0 < q) : 0 < (cayleyZ q).im := by
  have hval : (cayleyZ q).im = 2 * q / (q ^ 2 + 1) := by
    unfold cayleyZ
    rw [Complex.div_im]
    simp [Complex.normSq_apply]
    ring
  rw [hval]
  positivity

theorem eulerAngle_mem_Ioo (η : ℝ) : eulerAngle η ∈ Set.Ioo (0 : ℝ) Real.pi := by
  unfold eulerAngle
  have hpos : 0 < Real.exp (-η) := Real.exp_pos _
  constructor
  · have := Real.arctan_pos.mpr hpos; linarith
  · have := Real.arctan_lt_pi_div_two (Real.exp (-η)); linarith

theorem cos_eulerAngle (η : ℝ) : Real.cos (eulerAngle η) = Real.tanh η := by
  unfold eulerAngle
  rw [Real.cos_two_mul, Real.cos_arctan]
  have h1 : 0 < 1 + Real.exp (-η) ^ 2 := by positivity
  rw [div_pow, one_pow, Real.sq_sqrt h1.le]
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  have he : Real.exp (-η) = (Real.exp η)⁻¹ := Real.exp_neg η
  rw [he]
  have hp : 0 < Real.exp η := Real.exp_pos η
  field_simp [hp.ne', h1.ne']
  ring

theorem sin_eulerAngle (η : ℝ) : Real.sin (eulerAngle η) = (Real.cosh η)⁻¹ := by
  unfold eulerAngle
  rw [Real.sin_two_mul, Real.cos_arctan, Real.sin_arctan]
  have h1 : 0 < 1 + Real.exp (-η) ^ 2 := by positivity
  rw [Real.cosh_eq]
  have he : Real.exp (-η) = (Real.exp η)⁻¹ := Real.exp_neg η
  have hp : 0 < Real.exp η := Real.exp_pos η
  have hprod : 2 * (Real.exp (-η) / √(1 + Real.exp (-η) ^ 2)) * (1 / √(1 + Real.exp (-η) ^ 2)) =
      2 * Real.exp (-η) / (1 + Real.exp (-η) ^ 2) := by
    calc 2 * (Real.exp (-η) / √(1 + Real.exp (-η) ^ 2)) * (1 / √(1 + Real.exp (-η) ^ 2))
        = (2 * Real.exp (-η)) / (√(1 + Real.exp (-η) ^ 2) * √(1 + Real.exp (-η) ^ 2)) := by ring
      _ = 2 * Real.exp (-η) / (1 + Real.exp (-η) ^ 2) := by rw [Real.mul_self_sqrt h1.le]
  rw [hprod, he]
  field_simp [hp.ne']

theorem exp_I_eulerAngle (η : ℝ) :
    Complex.exp (Complex.I * eulerAngle η) = cayleyZ (Real.exp η) := by
  have hleft : Complex.exp (Complex.I * eulerAngle η) =
      ⟨Real.tanh η, (Real.cosh η)⁻¹⟩ := by
    rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      cos_eulerAngle, sin_eulerAngle]
    apply Complex.ext <;> simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im] <;> ring
  have he : 0 < Real.exp η := Real.exp_pos η
  have ha : 0 < Real.exp (2 * η) := Real.exp_pos _
  have hq : ratioQ (Real.exp (2 * η)) 1 = Real.exp η := by
    unfold ratioQ; simp only [div_one]
    rw [show Real.exp (2 * η) = Real.exp η ^ 2 by rw [← Real.exp_nat_mul]; push_cast; rfl]
    exact Real.sqrt_sq he.le
  rw [hleft, ← hq, ← eulerZ_eq_cayleyZ ha one_pos]
  apply Complex.ext
  · simp [eulerZ, beta, Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
    rw [Real.exp_neg η, show Real.exp (2 * η) = Real.exp η ^ 2 by rw [← Real.exp_nat_mul]; push_cast; rfl]
    field_simp [he.ne']
  · simp [eulerZ, clockD, Real.cosh_eq]
    rw [Real.exp_neg η, show Real.exp (2 * η) = Real.exp η ^ 2 by rw [← Real.exp_nat_mul]; push_cast; rfl,
      Real.sqrt_sq he.le]
    field_simp [he.ne']

/-- Reziproke Symmetrie: `q ↦ q⁻¹`, `η ↦ -η`, `θ ↦ π - θ`. -/
theorem eulerAngle_neg (η : ℝ) : eulerAngle (-η) = Real.pi - eulerAngle η := by
  unfold eulerAngle
  rw [neg_neg, show (Real.exp η) = (Real.exp (-η))⁻¹ by rw [Real.exp_neg, inv_inv],
    Real.arctan_inv_of_pos (Real.exp_pos (-η))]
  ring

/-- `cot (θ_E(η) / 2) = exp η`. -/
theorem cot_half_eulerAngle (η : ℝ) :
    (Real.tan (eulerAngle η / 2))⁻¹ = Real.exp η := by
  unfold eulerAngle
  rw [show 2 * Real.arctan (Real.exp (-η)) / 2 = Real.arctan (Real.exp (-η)) by ring,
    Real.tan_arctan, Real.exp_neg, inv_inv]

/-- `η = log (cot (θ_E(η) / 2))`. -/
theorem log_cot_half_eulerAngle (η : ℝ) :
    Real.log ((Real.tan (eulerAngle η / 2))⁻¹) = η := by
  rw [cot_half_eulerAngle, Real.log_exp]

/-- Explizite Bijektion zwischen positiven Laufzeitpaaren `(a, b)` und `(T, q)`. -/
noncomputable def timesEquivScaleRatio :
    ({x : ℝ // 0 < x} × {x : ℝ // 0 < x}) ≃ ({x : ℝ // 0 < x} × {x : ℝ // 0 < x}) where
  toFun p := (⟨scaleT p.1.1 p.2.1, scaleT_pos p.1.2 p.2.2⟩,
              ⟨ratioQ p.1.1 p.2.1, ratioQ_pos p.1.2 p.2.2⟩)
  invFun p := (⟨p.1.1 * p.2.1, mul_pos p.1.2 p.2.2⟩,
               ⟨p.1.1 / p.2.1, div_pos p.1.2 p.2.2⟩)
  left_inv p := by
    ext
    · exact scale_mul_ratioQ p.1.2 p.2.2
    · exact scale_div_ratioQ p.1.2 p.2.2
  right_inv p := by
    ext
    · unfold scaleT; dsimp
      have : p.1.1 * p.2.1 * (p.1.1 / p.2.1) = p.1.1 ^ 2 := by field_simp [p.2.2.ne']
      rw [this, Real.sqrt_sq p.1.2.le]
    · unfold ratioQ; dsimp
      have : p.1.1 * p.2.1 / (p.1.1 / p.2.1) = p.2.1 ^ 2 := by field_simp [p.1.2.ne', p.2.2.ne']
      rw [this, Real.sqrt_sq p.2.2.le]

/-- Explizite Bijektion zwischen positiven Verhältnissen `q > 0` und Rapiditäten `η ∈ ℝ`. -/
noncomputable def ratioEquivRapidity : {x : ℝ // 0 < x} ≃ ℝ where
  toFun q := Real.log q.1
  invFun η := ⟨Real.exp η, Real.exp_pos η⟩
  left_inv q := by ext; exact Real.exp_log q.2
  right_inv η := Real.log_exp η

/-- Explizite Bijektion zwischen Rapiditäten `η ∈ ℝ` und Euler-Winkeln `θ ∈ (0, π)`. -/
noncomputable def rapidityEquivEulerAngle : ℝ ≃ Set.Ioo (0 : ℝ) Real.pi where
  toFun η := ⟨eulerAngle η, eulerAngle_mem_Ioo η⟩
  invFun θ := Real.log ((Real.tan (θ.1 / 2))⁻¹)
  left_inv η := log_cot_half_eulerAngle η
  right_inv θ := by
    apply Subtype.ext
    change eulerAngle (Real.log ((Real.tan (θ.1 / 2))⁻¹)) = θ.1
    unfold eulerAngle
    have ht_pos : 0 < Real.tan (θ.1 / 2) :=
      Real.tan_pos_of_pos_of_lt_pi_div_two (by linarith [θ.2.1]) (by linarith [θ.2.2])
    rw [Real.exp_neg, Real.exp_log (inv_pos.mpr ht_pos), inv_inv,
      Real.arctan_tan (by linarith [θ.2.1, Real.pi_pos]) (by linarith [θ.2.2])]
    ring

/-! ## J2: Differentialcontroller (`HasDerivAt`-Beweise) -/

theorem hasDerivAt_beta_rapidity (η : ℝ) :
    HasDerivAt Real.tanh ((Real.cosh η)⁻¹ ^ 2) η := by
  have hne : Real.cosh η ≠ 0 := (Real.cosh_pos η).ne'
  have h := (Real.hasDerivAt_sinh η).div (Real.hasDerivAt_cosh η) hne
  have heq : (Real.sinh / Real.cosh) = Real.tanh := by
    funext t; exact (Real.tanh_eq_sinh_div_cosh t).symm
  rw [heq] at h
  convert h using 1
  have hcid : Real.cosh η ^ 2 - Real.sinh η ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq η
  field_simp [hne]
  linarith

theorem hasDerivAt_clockD_rapidity (η : ℝ) :
    HasDerivAt (fun t => (Real.cosh t)⁻¹) (-Real.tanh η * (Real.cosh η)⁻¹) η := by
  have hc := Real.hasDerivAt_cosh η
  have hne : Real.cosh η ≠ 0 := (Real.cosh_pos η).ne'
  convert hc.inv hne using 1
  rw [Real.tanh_eq_sinh_div_cosh]
  field_simp [hne]

theorem hasDerivAt_eulerAngle_rapidity (η : ℝ) :
    HasDerivAt eulerAngle (-(Real.cosh η)⁻¹) η := by
  unfold eulerAngle
  have hneg : HasDerivAt (fun t => -t) (-1) η := (hasDerivAt_id η).neg
  have hexp : HasDerivAt (fun t => Real.exp (-t)) (Real.exp (-η) * (-1)) η :=
    (Real.hasDerivAt_exp (-η)).comp η hneg
  have hatan : HasDerivAt (fun t => Real.arctan (Real.exp (-t)))
      ((1 / (1 + Real.exp (-η) ^ 2)) * (Real.exp (-η) * (-1))) η := by
    simpa [Function.comp_def] using (Real.hasDerivAt_arctan (Real.exp (-η))).comp η hexp
  convert hatan.const_mul 2 using 1
  rw [Real.cosh_eq, Real.exp_neg η]
  have hp : 0 < Real.exp η := Real.exp_pos η
  field_simp [hp.ne']

theorem hasDerivAt_eulerAngle_beta {b : ℝ} (hb : |b| < 1) :
    HasDerivAt Real.arccos (-(1 / √(1 - b ^ 2))) b := by
  have h1 : b ≠ -1 := by linarith [(abs_lt.mp hb).1]
  have h2 : b ≠ 1 := by linarith [(abs_lt.mp hb).2]
  simpa [one_div] using Real.hasDerivAt_arccos h1 h2

theorem hasDerivAt_rapidity_beta {b : ℝ} (hb : |b| < 1) :
    HasDerivAt (fun x => (1 / 2) * Real.log ((1 + x) / (1 - x))) (1 / (1 - b ^ 2)) b := by
  have h1 : 0 < 1 + b := by linarith [(abs_lt.mp hb).1]
  have h2 : 0 < 1 - b := by linarith [(abs_lt.mp hb).2]
  have hd_num : HasDerivAt (fun x => 1 + x) 1 b := (hasDerivAt_id b).const_add 1
  have hd_den : HasDerivAt (fun x => 1 - x) (-1) b := (hasDerivAt_id b).const_sub 1
  have hd_div : HasDerivAt (fun x => (1 + x) / (1 - x))
      ((1 * (1 - b) - (1 + b) * -1) / (1 - b) ^ 2) b := hd_num.div hd_den h2.ne'
  have hd_log := hd_div.log (div_pos h1 h2).ne'
  convert hd_log.const_mul (1 / 2) using 1
  have hsq : 1 - b ^ 2 ≠ 0 := by nlinarith
  field_simp [h1.ne', h2.ne', hsq]
  ring

theorem hasDerivAt_clockD_beta {b : ℝ} (hb : |b| < 1) :
    HasDerivAt (fun x => √(1 - x ^ 2)) (-b / √(1 - b ^ 2)) b := by
  have hpos : 0 < 1 - b ^ 2 := by
    have := (abs_lt.mp hb).1; have := (abs_lt.mp hb).2; nlinarith
  have hd : HasDerivAt (fun x => 1 - x ^ 2) (-2 * b) b := by
    have := ((hasDerivAt_pow 2 b).const_sub 1)
    convert this using 1; ring
  convert hd.sqrt hpos.ne' using 1
  field_simp [(Real.sqrt_pos.mpr hpos).ne']

theorem hasDerivAt_circle_invariant (η : ℝ) :
    HasDerivAt (fun t => Real.tanh t ^ 2 + (Real.cosh t)⁻¹ ^ 2) 0 η := by
  have h1 := (hasDerivAt_beta_rapidity η).pow 2
  have h2 := (hasDerivAt_clockD_rapidity η).pow 2
  convert h1.add h2 using 1
  ring

theorem hasDerivAt_lightcone_invariant (η : ℝ) :
    HasDerivAt (fun t => Real.exp t * Real.exp (-t)) 0 η := by
  have h1 : HasDerivAt Real.exp (Real.exp η) η := Real.hasDerivAt_exp η
  have h2 : HasDerivAt (fun t => Real.exp (-t)) (Real.exp (-η) * (-1)) η :=
    (Real.hasDerivAt_exp (-η)).comp η (hasDerivAt_id η).neg
  convert h1.mul h2 using 1
  ring

/-! ## J3: Kreis- und Boost-Generatoren & komplexe analytische Fortsetzung -/

def genJ : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 1, 0]
def genK : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; -1, 0]

theorem genJ_sq : genJ * genJ = -(1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [genJ, Matrix.mul_apply, Fin.sum_univ_two]

theorem genK_sq : genK * genK = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [genK, Matrix.mul_apply, Fin.sum_univ_two]

/-- `genJ` und `genK` sind über `ℝ` **nicht** ähnlich (`J² = -I`, `K² = I`). -/
theorem genJ_not_similar_genK :
    ¬ ∃ S : Matrix (Fin 2) (Fin 2) ℝ, IsUnit S.det ∧ S * genJ * S⁻¹ = genK := by
  rintro ⟨S, hdet, hsim⟩
  have hmul : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S hdet
  have hinv : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S hdet
  have hsq : S * (genJ * genJ) * S⁻¹ = genK * genK := by
    calc S * (genJ * genJ) * S⁻¹
        = (S * genJ * S⁻¹) * (S * genJ * S⁻¹) := by
          simp only [Matrix.mul_assoc]
          have : S⁻¹ * (S * (genJ * S⁻¹)) = genJ * S⁻¹ := by
            rw [← Matrix.mul_assoc S⁻¹ S, hinv, Matrix.one_mul]
          rw [this]
      _ = genK * genK := by rw [hsim]
  rw [genJ_sq, genK_sq] at hsq
  simp only [Matrix.mul_neg, Matrix.mul_one, Matrix.neg_mul, hmul] at hsq
  have h00 := congrFun (congrFun hsq 0) 0
  norm_num at h00

theorem complex_cos_I_mul (η : ℝ) :
    Complex.cos (Complex.I * η) = (Real.cosh η : ℂ) := by
  rw [mul_comm, Complex.cos_mul_I, Complex.ofReal_cosh]

theorem complex_sin_I_mul (η : ℝ) :
    Complex.sin (Complex.I * η) = Complex.I * (Real.sinh η : ℂ) := by
  rw [mul_comm, Complex.sin_mul_I, Complex.ofReal_sinh, mul_comm]

/-! ## J4: Goldene Euler-Transposition & goldene Rapiditätsstufen -/

noncomputable def goldenSpiral (R₀ α : ℝ) : ℂ :=
  (R₀ : ℂ) * Complex.exp ((2 * (Real.log φ : ℂ) / Real.pi + Complex.I) * α)

theorem goldenSpiral_quarter (R₀ α : ℝ) :
    goldenSpiral R₀ (α + Real.pi / 2) = Complex.I * (φ : ℂ) * goldenSpiral R₀ α := by
  unfold goldenSpiral
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hsplit : (2 * (Real.log φ : ℂ) / Real.pi + Complex.I) * ((α + Real.pi / 2 : ℝ) : ℂ) =
      (2 * (Real.log φ : ℂ) / Real.pi + Complex.I) * (α : ℂ) +
        ((Real.log φ : ℂ) + Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) := by
    push_cast; field_simp [hpi]
  rw [hsplit, Complex.exp_add, Complex.exp_add]
  have he_log : Complex.exp (Real.log φ : ℂ) = (φ : ℂ) := by
    rw [← Complex.ofReal_exp, Real.exp_log Real.goldenRatio_pos]
  have he_i : Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = Complex.I := by
    rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp
  rw [he_log, he_i]
  ring

theorem goldenSpiral_norm {R₀ : ℝ} (hR : 0 < R₀) (α : ℝ) :
    ‖goldenSpiral R₀ α‖ = R₀ * Real.exp (2 * Real.log φ / Real.pi * α) := by
  unfold goldenSpiral
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.le, Complex.norm_exp]
  congr 2
  have hre : ((2 * (Real.log φ : ℂ) / Real.pi + Complex.I) * α).re =
      2 * Real.log φ / Real.pi * α := by
    have : (2 * (Real.log φ : ℂ) / Real.pi + Complex.I) * α =
        ((2 * Real.log φ / Real.pi * α : ℝ) : ℂ) + Complex.I * (α : ℂ) := by
      push_cast; ring
    rw [this]; simp
  exact hre

theorem unit_circle_proj_not_injective :
    ¬ Function.Injective (fun α : ℝ => Complex.exp (Complex.I * α)) := by
  intro hinj
  have h := hinj (by
    show Complex.exp (Complex.I * (0 : ℝ)) = Complex.exp (Complex.I * (2 * Real.pi : ℝ))
    rw [Complex.ofReal_zero, mul_zero, Complex.exp_zero,
      show Complex.I * ((2 * Real.pi : ℝ) : ℂ) = 2 * Real.pi * Complex.I by push_cast; ring,
      Complex.exp_two_pi_mul_I])
  linarith [Real.pi_pos]

theorem goldenSpiral_injective {R₀ : ℝ} (hR : 0 < R₀) :
    Function.Injective (goldenSpiral R₀) := by
  intro α β h
  have hnorm : ‖goldenSpiral R₀ α‖ = ‖goldenSpiral R₀ β‖ := congrArg (‖·‖) h
  rw [goldenSpiral_norm hR α, goldenSpiral_norm hR β] at hnorm
  have heq : Real.exp (2 * Real.log φ / Real.pi * α) = Real.exp (2 * Real.log φ / Real.pi * β) :=
    mul_left_cancel₀ hR.ne' hnorm
  have hmul := Real.exp_injective heq
  have hcoef : 2 * Real.log φ / Real.pi ≠ 0 := by
    have hlog : 0 < Real.log φ := Real.log_pos Real.one_lt_goldenRatio
    have hpi : 0 < Real.pi := Real.pi_pos
    positivity
  exact mul_left_cancel₀ hcoef hmul

/-- Goldene Rapiditätsstufen: `β₁ = 1 / √5`, `D₁ = 2 / √5`. -/
theorem golden_step_one :
    (φ ^ 2 - 1) / (φ ^ 2 + 1) = 1 / √5 ∧ 2 * φ / (φ ^ 2 + 1) = 2 / √5 := by
  have hsq5 : √5 * √5 = 5 := Real.mul_self_sqrt (by norm_num)
  have hpos5 : 0 < √5 := Real.sqrt_pos.mpr (by norm_num)
  have hphi : φ = (1 + √5) / 2 := rfl
  constructor
  · rw [hphi]; field_simp [hpos5.ne']; nlinarith
  · rw [hphi]; field_simp [hpos5.ne']; nlinarith

/-! ## J5: Transportiertes Euler-Kompositionsgesetz auf `(0, π)` -/

noncomputable def eulerComp (θ₁ θ₂ : ℝ) : ℝ :=
  2 * Real.arctan (Real.tan (θ₁ / 2) * Real.tan (θ₂ / 2))

theorem eulerComp_identity {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) Real.pi) :
    eulerComp θ (Real.pi / 2) = θ := by
  unfold eulerComp
  rw [show Real.pi / 2 / 2 = Real.pi / 4 by ring, Real.tan_pi_div_four, mul_one,
    Real.arctan_tan (by linarith [hθ.1, Real.pi_pos]) (by linarith [hθ.2])]
  ring

theorem eulerComp_inverse {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) Real.pi) :
    eulerComp θ (Real.pi - θ) = Real.pi / 2 := by
  unfold eulerComp
  have h1 : (Real.pi - θ) / 2 = Real.pi / 2 - θ / 2 := by ring
  have ht_pos : 0 < Real.tan (θ / 2) :=
    Real.tan_pos_of_pos_of_lt_pi_div_two (by linarith [hθ.1]) (by linarith [hθ.2])
  rw [h1, Real.tan_pi_div_two_sub, mul_inv_cancel₀ ht_pos.ne', Real.arctan_one]
  ring

theorem eulerComp_ne_add :
    eulerComp (Real.pi / 2) (Real.pi / 2) ≠ Real.pi / 2 + Real.pi / 2 := by
  rw [eulerComp_identity ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩]
  linarith [Real.pi_pos]

end SSZ.V26.Euler
