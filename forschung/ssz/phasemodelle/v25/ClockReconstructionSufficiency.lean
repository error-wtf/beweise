import ClockRateReconstruction

/-!
# Hinlänglichkeit des Uhrenkriteriums (bewiesen)

Die Aussage `clock_reconstruction` – dass jede dreimal stetig differenzierbare Funktion `F` auf
`Fin 3 → ℝ` mit überall verschwindender dritter Richtungsableitung die Uhrenrate genau einer
symmetrischen Metrik ist – wird hier bewiesen. Beweisidee (eindimensional, ohne mehrdimensionale
Taylor-Entwicklung): Entlang jeder Geraden ist `F` nach dem Geradenlemma ein Polynom zweiten Grades
`F (x + s•y) = F x + s•A x y + (s²/2)•Q x y`. Aus einem Vergleich zweier Parametrisierungen der
Geraden durch den Ursprung in Richtungen `x ± y` folgt, dass der Quadratanteil `Q x y` nicht vom
Punkt `x` abhängt (Stetigkeitsargument beim Grenzübergang `r → 0`), also eine Parallelogramm-
Identität `Q(x+y) + Q(x−y) = 2Qx + 2Qy` gilt; daraus wird `Q` als reelle quadratische Form und
`A x y − A 0 y` als symmetrische bilineare Form nachgewiesen. Die Matrix wird wie in
`staticMetric` per `Matrix.of` und `Fin.cases` aus den Koeffizienten zusammengesetzt.
HERMES / ZCode, 18.12.2026.
-/

open Matrix Real
open scoped Topology
set_option autoImplicit false

namespace CarmenCore.V25.ClockRoute

/-! ### Hilfsaussagen: Polynome zweiten Grades und das Geradenlemma -/

/-- Geradenlemma: ist `f` dreimal stetig differenzierbar mit überall verschwindender dritter
Ableitung, so ist `f` ein Polynom zweiten Grades mit den Koeffizienten `f 0`, `deriv f 0` und
`iteratedDeriv 2 f 0 / 2`. -/
private theorem line_poly (f : ℝ → ℝ) (hf : ContDiff ℝ 3 f)
    (h3 : ∀ t : ℝ, iteratedDeriv 3 f t = 0) (t : ℝ) :
    f t = f 0 + t * deriv f 0 + (t ^ 2 / 2) * iteratedDeriv 2 f 0 := by
  -- Stufe 1: `iteratedDeriv 2 f` ist konstant (Ableitung ist `iteratedDeriv 3 f = 0`).
  have hd2 : Differentiable ℝ (iteratedDeriv 2 f) := hf.differentiable_iteratedDeriv' 2
  have hz2 : ∀ s : ℝ, deriv (iteratedDeriv 2 f) s = 0 := by
    intro s
    rw [← iteratedDeriv_succ]
    exact h3 s
  obtain ⟨k, hk⟩ : ∃ k : ℝ, ∀ s : ℝ, iteratedDeriv 2 f s = k :=
    ⟨iteratedDeriv 2 f 0, fun s => is_const_of_deriv_eq_zero hd2 hz2 s 0⟩
  -- Stufe 2: `deriv f` ist affin.
  have hd1 : Differentiable ℝ (deriv f) := by
    have h := ContDiff.deriv' (n := 2) hf
    exact h.differentiable (by decide)
  have hdd : ∀ s : ℝ, deriv (deriv f) s = k := by
    intro s
    have e : iteratedDeriv 2 f = deriv (deriv f) := by
      rw [show (2 : ℕ) = 1 + 1 by decide, iteratedDeriv_succ, iteratedDeriv_one]
    rw [← e]
    exact hk s
  have haff : ∀ s : ℝ, deriv f s = deriv f 0 + s * k := by
    have hψd : Differentiable ℝ (fun s : ℝ => deriv f 0 + s * k) :=
      Differentiable.add (differentiable_const (deriv f 0))
        (Differentiable.mul differentiable_id (differentiable_const k))
    have h0 : ∀ s : ℝ, deriv (deriv f - fun w : ℝ => deriv f 0 + w * k) s = 0 := by
      intro s
      have ha : HasDerivAt (deriv f) (deriv (deriv f) s) s := DifferentiableAt.hasDerivAt (hd1 s)
      have hb : HasDerivAt (fun w : ℝ => deriv f 0 + w * k) k s := by
        refine ((hasDerivAt_const s (deriv f 0)).add ((hasDerivAt_id s).mul_const k)).congr_deriv ?_
        norm_num
      have hc := ha.sub hb
      rw [hc.deriv, hdd s]
      ring
    have hzero : deriv f 0 - (deriv f 0 + 0 * k) = 0 := by ring
    intro s
    have hx := is_const_of_deriv_eq_zero (hd1.sub hψd) h0 s 0
    simp only [Pi.sub_apply] at hx
    rw [hzero] at hx
    linarith
  -- Stufe 3: `f` selbst ist das Polynom.
  have hdiff : Differentiable ℝ f := hf.differentiable (by simp)
  have hχ : ∀ s : ℝ, HasDerivAt (fun s : ℝ => f 0 + s * deriv f 0 + s ^ 2 * (k / 2))
      (deriv f 0 + s * k) s := by
    intro s
    have h1 : HasDerivAt (fun x : ℝ => f 0 + x * deriv f 0 + x ^ 2 * (k / 2))
        (0 + deriv f 0 * 1 + (k / 2) * (↑2 * s ^ (2 - 1))) s := by
      refine (((hasDerivAt_const s (f 0)).add ((hasDerivAt_id s).const_mul (deriv f 0))).add
        ((hasDerivAt_pow 2 s).const_mul (k / 2))).congr_of_eventuallyEq
          (f₁ := fun x : ℝ => f 0 + x * deriv f 0 + x ^ 2 * (k / 2)) ?_
      filter_upwards with x
      simp only [Pi.add_apply, id_eq]
      ring
    exact h1.congr_deriv (by norm_num; ring)
  have hF0 : Differentiable ℝ (fun w : ℝ => f w - (f 0 + w * deriv f 0 + w ^ 2 * (k / 2))) :=
    hdiff.sub fun w => (hχ w).differentiableAt
  have hd0 : ∀ s : ℝ,
      deriv (fun w : ℝ => f w - (f 0 + w * deriv f 0 + w ^ 2 * (k / 2))) s = 0 := by
    intro s
    have h1 : HasDerivAt (fun w : ℝ => f w - (f 0 + w * deriv f 0 + w ^ 2 * (k / 2))) 0 s := by
      refine (DifferentiableAt.hasDerivAt (hdiff s)).sub (hχ s) |>.congr_deriv ?_
      rw [haff s]
      ring
    exact h1.deriv
  have hfin : ∀ s : ℝ,
      f s - (f 0 + s * deriv f 0 + s ^ 2 * (k / 2)) = f 0 - (f 0 + 0 * deriv f 0 + 0 ^ 2 * (k / 2)) :=
    fun s => is_const_of_deriv_eq_zero hF0 hd0 s 0
  have h2 := hfin t
  rw [show (f 0 - (f 0 + 0 * deriv f 0 + 0 ^ 2 * (k / 2)) = 0) from by ring] at h2
  have h3t : t ^ 2 * (k / 2) = (t ^ 2 / 2) * k := by ring
  rw [hk 0]
  rw [h3t] at h2
  exact sub_eq_zero.1 h2

/-! ### Definitionen der Punkte- und Richtungsgrößen -/

/-- Erste Richtungsableitung von `F` im Punkt `x` in Richtung `y` (Ableitung der Geraden bei 0). -/
private noncomputable def dA (F : (Fin 3 → ℝ) → ℝ) (x y : Fin 3 → ℝ) : ℝ :=
  deriv (fun s : ℝ => F (x + s • y)) 0

/-- Zweite Richtungsableitung von `F` im Punkt `x` in Richtung `y`. -/
private noncomputable def dQ (F : (Fin 3 → ℝ) → ℝ) (x y : Fin 3 → ℝ) : ℝ :=
  iteratedDeriv 2 (fun s : ℝ => F (x + s • y)) 0

/-- Quadratischer Anteil im Ursprung: `qF F v = dQ F 0 v`. -/
private noncomputable def qF (F : (Fin 3 → ℝ) → ℝ) (v : Fin 3 → ℝ) : ℝ := dQ F 0 v

/-- Bilinearanteil: `bil F x y = dA F x y - dA F 0 y`. -/
private noncomputable def bil (F : (Fin 3 → ℝ) → ℝ) (x y : Fin 3 → ℝ) : ℝ := dA F x y - dA F 0 y

/-- Die Kurve `s ↦ F (x + s • y)` ist `C³` (Komposition mit einer affinen Abbildung). -/
private theorem contDiff_curve (F : (Fin 3 → ℝ) → ℝ) (hF : ContDiff ℝ 3 F) (x y : Fin 3 → ℝ) :
    ContDiff ℝ 3 (fun s : ℝ => F (x + s • y)) := by
  have hc : ContDiff ℝ 3 (fun s : ℝ => x + s • (y : Fin 3 → ℝ)) := by
    have e : (fun s : ℝ => x + s • (y : Fin 3 → ℝ)) = fun s i => x i + s * y i := by
      funext s i
      simp
    rw [e]
    exact contDiff_pi' fun _ => contDiff_const.add (contDiff_id.mul contDiff_const)
  have hcomp := hF.comp hc
  simpa only [Function.comp_def] using hcomp

/-- Polynomdarstellung entlang jeder Geraden. -/
private theorem master (F : (Fin 3 → ℝ) → ℝ) (hF : ContDiff ℝ 3 F)
    (h3 : ∀ (v w : Fin 3 → ℝ) (t : ℝ), iteratedDeriv 3 (fun s : ℝ => F (v + s • w)) t = 0)
    (x y : Fin 3 → ℝ) (s : ℝ) :
    F (x + s • y) = F x + s * dA F x y + (s ^ 2 / 2) * dQ F x y := by
  have h4 := line_poly (fun s : ℝ => F (x + s • y)) (contDiff_curve F hF x y) (h3 x y) s
  rw [zero_smul, add_zero] at h4
  exact h4

/-- Verdoppelte Form der Polynomdarstellung (numerisch günstig für `linear_combination`). -/
private theorem master2 (F : (Fin 3 → ℝ) → ℝ) (hF : ContDiff ℝ 3 F)
    (h3 : ∀ (v w : Fin 3 → ℝ) (t : ℝ), iteratedDeriv 3 (fun s : ℝ => F (v + s • w)) t = 0)
    (x y : Fin 3 → ℝ) (s : ℝ) :
    2 * F (x + s • y) = 2 * F x + s * (2 * dA F x y) + s ^ 2 * dQ F x y := by
  have h := master F hF h3 x y s
  rw [h]
  ring

/-! ### Die Richtungsableitung ist der Fréchet-Ableitungsvektor -/

private theorem dA_eq_fderiv (F : (Fin 3 → ℝ) → ℝ) (hF : ContDiff ℝ 3 F) (x y : Fin 3 → ℝ) :
    dA F x y = fderiv ℝ F x y := by
  have hd : Differentiable ℝ F := hF.differentiable (by simp)
  have h1 : HasFDerivAt F (fderiv ℝ F (x + (0 : ℝ) • y)) (x + (0 : ℝ) • y) :=
    (hd (x + (0 : ℝ) • y)).hasFDerivAt
  have h2 : HasDerivAt (fun s : ℝ => x + s • (y : Fin 3 → ℝ)) y (0 : ℝ) := by
    have hb := (hasDerivAt_const (0 : ℝ) x).add ((hasDerivAt_id (0 : ℝ)).smul_const y)
    refine hb.congr_of_eventuallyEq (f₁ := fun s : ℝ => x + s • (y : Fin 3 → ℝ)) ?_ |>.congr_deriv ?_
    · filter_upwards with s
      simp
    · simp
  have h3 : HasDerivAt (F ∘ fun s : ℝ => x + s • (y : Fin 3 → ℝ))
      (fderiv ℝ F (x + (0 : ℝ) • y) y) 0 :=
    HasFDerivAt.comp_hasDerivAt 0 h1 h2
  have h4 := h3.deriv
  rw [show ((x : Fin 3 → ℝ) + (0 : ℝ) • y = x) from by rw [zero_smul, add_zero]] at h4
  rw [show ((F ∘ fun s : ℝ => x + s • (y : Fin 3 → ℝ)) = fun s : ℝ => F (x + s • y)) from rfl] at h4
  rw [dA]
  exact h4

private theorem dA_add (F : (Fin 3 → ℝ) → ℝ) (hF : ContDiff ℝ 3 F) (x y z : Fin 3 → ℝ) :
    dA F x (y + z) = dA F x y + dA F x z := by
  rw [dA_eq_fderiv F hF x (y + z), dA_eq_fderiv F hF x y, dA_eq_fderiv F hF x z, map_add]

private theorem dA_smul (F : (Fin 3 → ℝ) → ℝ) (hF : ContDiff ℝ 3 F) (x y : Fin 3 → ℝ) (t : ℝ) :
    dA F x (t • y) = t * dA F x y := by
  rw [dA_eq_fderiv F hF x (t • y), dA_eq_fderiv F hF x y, map_smul]
  rfl

private theorem dA_neg (F : (Fin 3 → ℝ) → ℝ) (hF : ContDiff ℝ 3 F) (x y : Fin 3 → ℝ) :
    dA F x (-y) = -(dA F x y) := by
  rw [dA_eq_fderiv F hF x (-y), dA_eq_fderiv F hF x y, map_neg]

private theorem dA_zero_dir (F : (Fin 3 → ℝ) → ℝ) (hF : ContDiff ℝ 3 F) (x : Fin 3 → ℝ) :
    dA F x 0 = 0 := by
  rw [dA_eq_fderiv F hF x]
  exact map_zero _

/-! ### Zweite Differenz und Geraden durch den Ursprung -/

/-- Zweite symmetrische Differenz: `dQ F z y = F (z+y) + F (z-y) - 2 F z`. -/
private theorem dQ_secondDiff (F : (Fin 3 → ℝ) → ℝ) (hF : ContDiff ℝ 3 F)
    (h3 : ∀ (v w : Fin 3 → ℝ) (t : ℝ), iteratedDeriv 3 (fun s : ℝ => F (v + s • w)) t = 0)
    (z y : Fin 3 → ℝ) :
    dQ F z y = F (z + y) + F (z - y) - 2 * F z := by
  have h1 := master F hF h3 z y 1
  have h2 := master F hF h3 z y (-1)
  rw [one_smul, one_mul, one_pow] at h1
  rw [neg_one_smul] at h2
  simp only [sub_eq_add_neg]
  linarith

/-- Gerade durch den Ursprung in Richtung `x + y` versus Basis `r • x`, Richtung `y`. -/
private theorem rel_T1 (F : (Fin 3 → ℝ) → ℝ) (hF : ContDiff ℝ 3 F)
    (h3 : ∀ (v w : Fin 3 → ℝ) (t : ℝ), iteratedDeriv 3 (fun s : ℝ => F (v + s • w)) t = 0)
    (r : ℝ) (x y : Fin 3 → ℝ) :
    2 * r * dA F 0 y + r ^ 2 * (qF F (x + y) - qF F x)
      = 2 * r * dA F (r • x) y + r ^ 2 * dQ F (r • x) y := by
  have hA := master2 F hF h3 0 (x + y) r
  rw [zero_add, smul_add, dA_add F hF 0 x y] at hA
  have hC := master2 F hF h3 0 x r
  rw [zero_add] at hC
  have hB := master2 F hF h3 (r • x) y r
  simp only [qF]
  linear_combination -hA + hB + hC

/-- Gerade durch den Ursprung in Richtung `x - y` versus Basis `r • x`, Richtung `y`. -/
private theorem rel_T2 (F : (Fin 3 → ℝ) → ℝ) (hF : ContDiff ℝ 3 F)
    (h3 : ∀ (v w : Fin 3 → ℝ) (t : ℝ), iteratedDeriv 3 (fun s : ℝ => F (v + s • w)) t = 0)
    (r : ℝ) (x y : Fin 3 → ℝ) :
    -2 * r * dA F 0 y + r ^ 2 * (qF F (x - y) - qF F x)
      = -2 * r * dA F (r • x) y + r ^ 2 * dQ F (r • x) y := by
  have hA := master2 F hF h3 0 (x - y) r
  rw [zero_add, smul_sub] at hA
  simp only [sub_eq_add_neg, dA_add F hF 0 x (-y), dA_neg F hF 0 y] at hA
  have hC := master2 F hF h3 0 x r
  rw [zero_add] at hC
  have hB := master2 F hF h3 (r • x) y (-r)
  rw [neg_smul] at hB
  have hBr : (-r : ℝ) ^ 2 = r ^ 2 := by ring
  rw [hBr] at hB
  simp only [qF, sub_eq_add_neg]
  linear_combination -hA + hB + hC

/-- Differenz der beiden Ursprungsidentitäten: affine Abhängigkeit von `A` auf der Ursprungsgeraden. -/
private theorem rel_lin (F : (Fin 3 → ℝ) → ℝ) (hF : ContDiff ℝ 3 F)
    (h3 : ∀ (v w : Fin 3 → ℝ) (t : ℝ), iteratedDeriv 3 (fun s : ℝ => F (v + s • w)) t = 0)
    (r : ℝ) (x y : Fin 3 → ℝ) :
    4 * r * dA F 0 y + r ^ 2 * (qF F (x + y) - qF F (x - y))
      = 4 * r * dA F (r • x) y := by
  have h1 := rel_T1 F hF h3 r x y
  have h2 := rel_T2 F hF h3 r x y
  simp only [qF] at h1 h2 ⊢
  linear_combination h1 - h2

/-- Für `r ≠ 0` ist `dQ F (r • x) y` als Funktion von `r` konstant (Summe der Identitäten). -/
private theorem rel_K (F : (Fin 3 → ℝ) → ℝ) (hF : ContDiff ℝ 3 F)
    (h3 : ∀ (v w : Fin 3 → ℝ) (t : ℝ), iteratedDeriv 3 (fun s : ℝ => F (v + s • w)) t = 0)
    (r : ℝ) (hr : r ≠ 0) (x y : Fin 3 → ℝ) :
    dQ F (r • x) y = (qF F (x + y) + qF F (x - y) - 2 * qF F x) / 2 := by
  have h1 := rel_T1 F hF h3 r x y
  have h2 := rel_T2 F hF h3 r x y
  simp only [qF] at h1 h2 ⊢
  have hsum : 2 * (r ^ 2 * dQ F (r • x) y)
      = r ^ 2 * (dQ F 0 (x + y) + dQ F 0 (x - y) - 2 * dQ F 0 x) := by
    linear_combination -(h1 + h2)
  have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr
  have heq : r ^ 2 * (2 * dQ F (r • x) y)
      = r ^ 2 * (dQ F 0 (x + y) + dQ F 0 (x - y) - 2 * dQ F 0 x) := by
    rw [mul_left_comm]
    exact hsum
  have hc := mul_left_cancel₀ hr2 heq
  linarith

/-! ### Stetigkeit und der Grenzübergang `r → 0` -/

private theorem cont_smul (x : Fin 3 → ℝ) : Continuous (fun r : ℝ => r • x) := by
  have e : (fun r : ℝ => r • x) = fun r i => r * x i := by
    funext r i
    simp
  rw [e]
  exact continuous_pi fun _ => continuous_id.mul continuous_const

private theorem cont_smul_add (x y : Fin 3 → ℝ) : Continuous (fun r : ℝ => r • x + y) := by
  have e : (fun r : ℝ => r • x + y) = fun r i => r * x i + y i := by
    funext r i
    simp
  rw [e]
  exact continuous_pi fun _ => (continuous_id.mul continuous_const).add continuous_const

private theorem cont_smul_sub (x y : Fin 3 → ℝ) : Continuous (fun r : ℝ => r • x - y) := by
  have e : (fun r : ℝ => r • x - y) = fun r i => r * x i - y i := by
    funext r i
    simp
  rw [e]
  exact continuous_pi fun _ => (continuous_id.mul continuous_const).sub continuous_const

/-- Elementar: eine stetige Funktion, die abseits von `0` konstant ist, hat diesen Wert auch bei `0`. -/
private theorem const_off_zero (h : ℝ → ℝ) (K : ℝ) (hc : Continuous h)
    (hne : ∀ r : ℝ, r ≠ 0 → h r = K) : h 0 = K := by
  by_contra hcon
  have hcat : ContinuousAt h 0 := hc.continuousAt
  have hne0 : h 0 - K ≠ 0 := fun hzz => hcon (by linarith)
  have hpos : 0 < |h 0 - K| := abs_pos.2 hne0
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.1 hcat |h 0 - K| hpos
  have hr0 : δ / 2 ≠ 0 := div_ne_zero (ne_of_gt hδ) (by norm_num : (2 : ℝ) ≠ 0)
  have hrb : dist (δ / 2) (0 : ℝ) < δ := by
    show |δ / 2 - 0| < δ
    rw [sub_zero, abs_of_pos (by positivity : (0 : ℝ) < δ / 2)]
    linarith
  have hb := hball (x := δ / 2) hrb
  have hb' : |h (δ / 2) - h 0| < |h 0 - K| := hb
  have hK : h (δ / 2) = K := hne (δ / 2) hr0
  rw [hK] at hb'
  have heq : |K - h 0| = |h 0 - K| := by
    have hns : K - h 0 = -(h 0 - K) := (neg_sub (h 0) K).symm
    rw [hns, abs_neg]
  rw [heq] at hb'
  exact lt_irrefl _ hb'

/-- `r ↦ dQ F (r • x) y` ist stetig (via zweite Differenz). -/
private theorem cont_dQ_dir (F : (Fin 3 → ℝ) → ℝ) (hF : ContDiff ℝ 3 F)
    (h3 : ∀ (v w : Fin 3 → ℝ) (t : ℝ), iteratedDeriv 3 (fun s : ℝ => F (v + s • w)) t = 0)
    (x y : Fin 3 → ℝ) :
    Continuous (fun r : ℝ => dQ F (r • x) y) := by
  have hcd : Continuous F := hF.continuous
  have e : (fun r : ℝ => dQ F (r • x) y)
      = fun r => F (r • x + y) + F (r • x - y) - 2 * F (r • x) := by
    funext r
    exact dQ_secondDiff F hF h3 (r • x) y
  rw [e]
  have h1 : Continuous (fun r : ℝ => F (r • x + y)) := hcd.comp (cont_smul_add x y)
  have h2 : Continuous (fun r : ℝ => F (r • x - y)) := hcd.comp (cont_smul_sub x y)
  have h3c : Continuous (fun r : ℝ => F (r • x)) := hcd.comp (cont_smul x)
  have hpair : Continuous (fun r : ℝ => F (r • x + y) + F (r • x - y)) := Continuous.add h1 h2
  exact hpair.sub (continuous_const.mul h3c)

/-! ### Parallelogramm-Identität und Fußpunkt-Unabhängigkeit -/

/-- `qF` erfüllt die Parallelogramm-Identität: der Grenzübergang `r → 0` in `rel_K`. -/
private theorem par_ident (F : (Fin 3 → ℝ) → ℝ) (hF : ContDiff ℝ 3 F)
    (h3 : ∀ (v w : Fin 3 → ℝ) (t : ℝ), iteratedDeriv 3 (fun s : ℝ => F (v + s • w)) t = 0)
    (x y : Fin 3 → ℝ) :
    qF F (x + y) + qF F (x - y) = 2 * qF F x + 2 * qF F y := by
  have hK : ∀ r : ℝ, r ≠ 0 →
      dQ F (r • x) y = (qF F (x + y) + qF F (x - y) - 2 * qF F x) / 2 :=
    fun r hr => rel_K F hF h3 r hr x y
  have h0 := const_off_zero (fun r : ℝ => dQ F (r • x) y)
    ((qF F (x + y) + qF F (x - y) - 2 * qF F x) / 2) (cont_dQ_dir F hF h3 x y) hK
  rw [zero_smul] at h0
  simp only [qF] at h0 ⊢
  linarith

/-- Fußpunkt-Unabhängigkeit: `dQ F z y = qF F y` für alle `z, y`. -/
private theorem bij_ident (F : (Fin 3 → ℝ) → ℝ) (hF : ContDiff ℝ 3 F)
    (h3 : ∀ (v w : Fin 3 → ℝ) (t : ℝ), iteratedDeriv 3 (fun s : ℝ => F (v + s • w)) t = 0)
    (z y : Fin 3 → ℝ) : dQ F z y = qF F y := by
  have h1 := rel_K F hF h3 1 one_ne_zero z y
  have h2 := par_ident F hF h3 z y
  rw [one_smul] at h1
  simp only [qF] at h1 h2 ⊢
  linarith

/-! ### Schrittidentität und Bilinearität -/

/-- Schrittidentität: Verschiebung des Fußpunkts um `s • z`. -/
private theorem step_ident (F : (Fin 3 → ℝ) → ℝ) (hF : ContDiff ℝ 3 F)
    (h3 : ∀ (v w : Fin 3 → ℝ) (t : ℝ), iteratedDeriv 3 (fun s : ℝ => F (v + s • w)) t = 0)
    (x z y : Fin 3 → ℝ) (s : ℝ) :
    2 * dA F (x + s • z) y
      = 2 * dA F x y + (qF F (s • z + y) - s ^ 2 * qF F z - qF F y) := by
  have hW1 := master2 F hF h3 (x + s • z) y 1
  rw [one_smul, add_assoc x (s • z) y] at hW1
  simp only [one_pow, one_mul] at hW1
  have hF0 := master2 F hF h3 x z s
  rw [hF0] at hW1
  have hW2 := master2 F hF h3 x (s • z + y) 1
  rw [one_smul] at hW2
  simp only [one_pow, one_mul] at hW2
  rw [dA_add F hF x (s • z) y, dA_smul F hF x z s] at hW2
  rw [bij_ident F hF h3 x z] at hW1
  rw [bij_ident F hF h3 (x + s • z) y] at hW1
  rw [bij_ident F hF h3 x (s • z + y)] at hW2
  linear_combination hW2 - hW1

/-- Polarisation: `bil F x y = (qF (x+y) - qF x - qF y)/2`. -/
private theorem bil_pol (F : (Fin 3 → ℝ) → ℝ) (hF : ContDiff ℝ 3 F)
    (h3 : ∀ (v w : Fin 3 → ℝ) (t : ℝ), iteratedDeriv 3 (fun s : ℝ => F (v + s • w)) t = 0)
    (x y : Fin 3 → ℝ) :
    bil F x y = (qF F (x + y) - qF F x - qF F y) / 2 := by
  have h := step_ident F hF h3 0 x y 1
  rw [one_smul, one_pow, one_mul, zero_add] at h
  simp only [bil] at h ⊢
  linear_combination h / 2

private theorem bil_symm (F : (Fin 3 → ℝ) → ℝ) (hF : ContDiff ℝ 3 F)
    (h3 : ∀ (v w : Fin 3 → ℝ) (t : ℝ), iteratedDeriv 3 (fun s : ℝ => F (v + s • w)) t = 0)
    (x y : Fin 3 → ℝ) : bil F x y = bil F y x := by
  rw [bil_pol F hF h3 x y, bil_pol F hF h3 y x, add_comm y x]
  ring

/-- Additivität im ersten Argument (aus der Schrittidentität). -/
private theorem bil_add_left (F : (Fin 3 → ℝ) → ℝ) (hF : ContDiff ℝ 3 F)
    (h3 : ∀ (v w : Fin 3 → ℝ) (t : ℝ), iteratedDeriv 3 (fun s : ℝ => F (v + s • w)) t = 0)
    (x1 x2 y : Fin 3 → ℝ) :
    bil F (x1 + x2) y = bil F x1 y + bil F x2 y := by
  have h := step_ident F hF h3 x1 x2 y 1
  rw [one_smul, one_pow, one_mul] at h
  rw [bil_pol F hF h3 x2 y]
  simp only [bil] at h ⊢
  linear_combination h / 2

/-- Additivität im zweiten Argument (aus der Linearität der Richtungsableitung). -/
private theorem bil_add_right (F : (Fin 3 → ℝ) → ℝ) (hF : ContDiff ℝ 3 F) (x y1 y2 : Fin 3 → ℝ) :
    bil F x (y1 + y2) = bil F x y1 + bil F x y2 := by
  simp only [bil, dA_add F hF x y1 y2, dA_add F hF 0 y1 y2]
  ring

/-- Homogenität im zweiten Argument. -/
private theorem bil_smul_right (F : (Fin 3 → ℝ) → ℝ) (hF : ContDiff ℝ 3 F) (x y : Fin 3 → ℝ)
    (t : ℝ) : bil F x (t • y) = t * bil F x y := by
  simp only [bil, dA_smul F hF x y t, dA_smul F hF 0 y t]
  ring

/-- Homogenität im ersten Argument (aus `rel_lin`). -/
private theorem bil_smul_left (F : (Fin 3 → ℝ) → ℝ) (hF : ContDiff ℝ 3 F)
    (h3 : ∀ (v w : Fin 3 → ℝ) (t : ℝ), iteratedDeriv 3 (fun s : ℝ => F (v + s • w)) t = 0)
    (x y : Fin 3 → ℝ) (t : ℝ) :
    bil F (t • x) y = t * bil F x y := by
  by_cases ht : t = 0
  · subst ht
    simp [bil]
  have hc1 : 4 * t * (dA F (t • x) y - dA F 0 y)
      = t ^ 2 * (qF F (x + y) - qF F (x - y)) := by
    linear_combination -(rel_lin F hF h3 t x y)
  have h2 := rel_lin F hF h3 1 x y
  rw [one_smul] at h2
  have hc2 : 4 * (dA F x y - dA F 0 y) = qF F (x + y) - qF F (x - y) := by
    linear_combination -h2
  have key : t ^ 2 * (qF F (x + y) - qF F (x - y))
      = (4 * t) * (t * (dA F x y - dA F 0 y)) := by
    rw [← hc2]
    ring
  have heq : (4 * t) * (dA F (t • x) y - dA F 0 y)
      = (4 * t) * (t * (dA F x y - dA F 0 y)) := by
    rw [hc1, key]
  have hfin := mul_left_cancel₀ (mul_ne_zero (by norm_num : (4 : ℝ) ≠ 0) ht) heq
  simp only [bil]
  exact hfin

/-- Der Quadratanteil ist der Bilinearanteil auf der Diagonalen: `qF F v = bil F v v`. -/
private theorem qF_eq_bil (F : (Fin 3 → ℝ) → ℝ) (hF : ContDiff ℝ 3 F)
    (h3 : ∀ (v w : Fin 3 → ℝ) (t : ℝ), iteratedDeriv 3 (fun s : ℝ => F (v + s • w)) t = 0)
    (v : Fin 3 → ℝ) : qF F v = bil F v v := by
  have h := bil_pol F hF h3 v v
  have h2 := par_ident F hF h3 v v
  have hz : qF F 0 = 0 := by
    have hzz := dQ_secondDiff F hF h3 0 (0 : Fin 3 → ℝ)
    simp only [qF] at hzz ⊢
    rw [hzz, zero_add, sub_zero]
    ring
  rw [sub_self, hz] at h2
  have h4 : qF F (v + v) = 4 * qF F v := by linarith
  rw [h, h4]
  ring

/-! ### Zerlegung nach Basisvektoren -/

/-- Anwendungs-Verteilung endlicher Summen über `Fin 3 → ℝ`. -/
private theorem sum_apply_pi (f : Fin 3 → (Fin 3 → ℝ)) (k : Fin 3) :
    (∑ i, f i) k = ∑ i, f i k := by
  classical
  induction (Finset.univ : Finset (Fin 3)) using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Pi.add_apply, ih]

/-- Standardzerlegung `v = ∑ i, v i • e_i`. -/
private theorem vec_decomp (v : Fin 3 → ℝ) :
    (∑ i, v i • (Pi.single i (1 : ℝ) : Fin 3 → ℝ)) = v := by
  funext k
  rw [sum_apply_pi]
  simp [Pi.smul_apply, smul_eq_mul, Pi.single_apply]

/-- Summenerhalt von `bil` im ersten Argument. -/
private theorem bil_sum_l (F : (Fin 3 → ℝ) → ℝ) (hF : ContDiff ℝ 3 F)
    (h3 : ∀ (v w : Fin 3 → ℝ) (t : ℝ), iteratedDeriv 3 (fun s : ℝ => F (v + s • w)) t = 0)
    (g : Fin 3 → (Fin 3 → ℝ)) (w : Fin 3 → ℝ) (s : Finset (Fin 3)) :
    bil F (∑ i ∈ s, g i) w = ∑ i ∈ s, bil F (g i) w := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [bil]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, bil_add_left F hF h3, ih, Finset.sum_insert ha]

/-- Summenerhalt von `bil` im zweiten Argument. -/
private theorem bil_sum_r (F : (Fin 3 → ℝ) → ℝ) (hF : ContDiff ℝ 3 F)
    (g : Fin 3 → (Fin 3 → ℝ)) (w : Fin 3 → ℝ) (s : Finset (Fin 3)) :
    bil F w (∑ i ∈ s, g i) = ∑ i ∈ s, bil F w (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [bil, dA_zero_dir F hF w, dA_zero_dir F hF 0]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, bil_add_right F hF, ih, Finset.sum_insert ha]

/-- Summenerhalt von `dA F 0 ·`. -/
private theorem dA_sum (F : (Fin 3 → ℝ) → ℝ) (hF : ContDiff ℝ 3 F) (g : Fin 3 → (Fin 3 → ℝ))
    (s : Finset (Fin 3)) :
    dA F 0 (∑ i ∈ s, g i) = ∑ i ∈ s, dA F 0 (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [dA_zero_dir F hF 0]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, dA_add F hF 0, ih, Finset.sum_insert ha]

/-- Bilinearität hebt die Basisvektorzerlegung zur Doppelsumme. -/
private theorem bil_smul_sum (F : (Fin 3 → ℝ) → ℝ) (hF : ContDiff ℝ 3 F)
    (h3 : ∀ (v w : Fin 3 → ℝ) (t : ℝ), iteratedDeriv 3 (fun s : ℝ => F (v + s • w)) t = 0)
    (v w : Fin 3 → ℝ) :
    bil F (∑ i, v i • (Pi.single i (1 : ℝ) : Fin 3 → ℝ))
        (∑ j, w j • (Pi.single j (1 : ℝ) : Fin 3 → ℝ))
      = ∑ i, ∑ j, v i * w j * bil F (Pi.single i (1 : ℝ)) (Pi.single j (1 : ℝ)) := by
  rw [bil_sum_l F hF h3]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [bil_smul_left F hF h3 (Pi.single i (1 : ℝ)), bil_sum_r F hF, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [bil_smul_right F hF (Pi.single i (1 : ℝ)) (Pi.single j (1 : ℝ))]
  ring

/-- Polarisierte Zerlegung eines beliebigen Arguments. -/
private theorem bil_decomp (F : (Fin 3 → ℝ) → ℝ) (hF : ContDiff ℝ 3 F)
    (h3 : ∀ (v w : Fin 3 → ℝ) (t : ℝ), iteratedDeriv 3 (fun s : ℝ => F (v + s • w)) t = 0)
    (v w : Fin 3 → ℝ) :
    bil F v w = ∑ i, ∑ j, v i * w j * bil F (Pi.single i (1 : ℝ)) (Pi.single j (1 : ℝ)) := by
  rw [← bil_smul_sum F hF h3 v w, vec_decomp v, vec_decomp w]

/-! ### Die rekonstruierte Metrik -/

/-- Linearanteil-Koeffizienten. -/
private noncomputable def bVec (F : (Fin 3 → ℝ) → ℝ) (i : Fin 3) : ℝ :=
  dA F 0 (Pi.single i (1 : ℝ))

/-- Quadratform-Koeffizienten (symmetrisch). -/
private noncomputable def qMat (F : (Fin 3 → ℝ) → ℝ) (i j : Fin 3) : ℝ :=
  bil F (Pi.single i (1 : ℝ)) (Pi.single j (1 : ℝ))

private theorem qMat_symm (F : (Fin 3 → ℝ) → ℝ) (hF : ContDiff ℝ 3 F)
    (h3 : ∀ (v w : Fin 3 → ℝ) (t : ℝ), iteratedDeriv 3 (fun s : ℝ => F (v + s • w)) t = 0)
    (i j : Fin 3) : qMat F i j = qMat F j i :=
  bil_symm F hF h3 _ _

/-- Die Metrik `g` mit `clockRateSq g c = F`: `g₀₀ = −F 0`, `g₀ᵢ = −(c/2) bᵢ`, `gᵢⱼ = −(c²/2) qᵢⱼ`. -/
private noncomputable def reconMetric (F : (Fin 3 → ℝ) → ℝ) (c : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun a b =>
    Fin.cases (motive := fun _ => ℝ)
      (Fin.cases (motive := fun _ => ℝ) (-(F 0)) (fun i => -(c / 2) * bVec F i) b)
      (fun i => Fin.cases (motive := fun _ => ℝ) (-(c / 2) * bVec F i)
        (fun j => -(c ^ 2 / 2) * qMat F i j) b) a

private theorem reconMetric_00 (F : (Fin 3 → ℝ) → ℝ) (c : ℝ) :
    reconMetric F c 0 0 = -(F 0) := by
  simp [reconMetric]

private theorem reconMetric_0s (F : (Fin 3 → ℝ) → ℝ) (c : ℝ) (i : Fin 3) :
    reconMetric F c 0 (sIdx i) = -(c / 2) * bVec F i := by
  simp [reconMetric, sIdx]

private theorem reconMetric_s0 (F : (Fin 3 → ℝ) → ℝ) (c : ℝ) (i : Fin 3) :
    reconMetric F c (sIdx i) 0 = -(c / 2) * bVec F i := by
  simp [reconMetric, sIdx]

private theorem reconMetric_ss (F : (Fin 3 → ℝ) → ℝ) (c : ℝ) (i j : Fin 3) :
    reconMetric F c (sIdx i) (sIdx j) = -(c ^ 2 / 2) * qMat F i j := by
  simp [reconMetric, sIdx]

private theorem reconMetric_symm (F : (Fin 3 → ℝ) → ℝ) (hF : ContDiff ℝ 3 F)
    (h3 : ∀ (v w : Fin 3 → ℝ) (t : ℝ), iteratedDeriv 3 (fun s : ℝ => F (v + s • w)) t = 0)
    (c : ℝ) : (reconMetric F c)ᵀ = reconMetric F c := by
  have hq := qMat_symm F hF h3
  ext a b
  rw [Matrix.transpose_apply]
  refine Fin.cases ?_ (fun i => ?_) a
  · refine Fin.cases ?_ (fun j => ?_) b
    · rfl
    · show reconMetric F c (sIdx j) 0 = reconMetric F c 0 (sIdx j)
      exact (reconMetric_s0 F c j).trans (reconMetric_0s F c j).symm
  · refine Fin.cases ?_ (fun j => ?_) b
    · show reconMetric F c 0 (sIdx i) = reconMetric F c (sIdx i) 0
      exact (reconMetric_0s F c i).symm.trans (reconMetric_s0 F c i)
    · show reconMetric F c (sIdx j) (sIdx i) = reconMetric F c (sIdx i) (sIdx j)
      rw [reconMetric_ss F c j i, reconMetric_ss F c i j, hq j i]

/-- Die Uhrenrate der rekonstruierten Metrik ist genau `F`. -/
private theorem clockRateSq_recon (F : (Fin 3 → ℝ) → ℝ) (hF : ContDiff ℝ 3 F)
    (h3 : ∀ (v w : Fin 3 → ℝ) (t : ℝ), iteratedDeriv 3 (fun s : ℝ => F (v + s • w)) t = 0)
    (c : ℝ) (hc : c ≠ 0) (v : Fin 3 → ℝ) :
    clockRateSq (reconMetric F c) c v = F v := by
  have e0 : (∑ i : Fin 3, reconMetric F c 0 (sIdx i) * v i)
      = -(c / 2) * (∑ i : Fin 3, bVec F i * v i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [reconMetric_0s]; ring
  have e1 : (∑ i : Fin 3, ∑ j : Fin 3, reconMetric F c (sIdx i) (sIdx j) * v i * v j)
      = -(c ^ 2 / 2) * (∑ i : Fin 3, ∑ j : Fin 3, qMat F i j * v i * v j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [reconMetric_ss F c i j]; ring
  have hFv : F v = F 0 + dA F 0 v + (1 / 2) * qF F v := by
    have h := master F hF h3 0 v 1
    rw [one_smul, zero_add, one_mul, one_pow] at h
    exact h
  have hS1 : dA F 0 v = (∑ i : Fin 3, bVec F i * v i) := by
    calc dA F 0 v = dA F 0 (∑ i, v i • (Pi.single i (1 : ℝ) : Fin 3 → ℝ)) := by
          rw [vec_decomp v]
      _ = ∑ i, dA F 0 (v i • (Pi.single i (1 : ℝ) : Fin 3 → ℝ)) := dA_sum F hF _ _
      _ = ∑ i, bVec F i * v i := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [dA_smul F hF 0 (Pi.single i (1 : ℝ)) (v i), bVec]
          ring
  have hS2 : qF F v = (∑ i : Fin 3, ∑ j : Fin 3, qMat F i j * v i * v j) := by
    calc qF F v = bil F v v := qF_eq_bil F hF h3 v
      _ = ∑ i, ∑ j, v i * v j * bil F (Pi.single i (1 : ℝ)) (Pi.single j (1 : ℝ)) :=
          bil_decomp F hF h3 v v
      _ = ∑ i, ∑ j, qMat F i j * v i * v j := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          simp only [qMat]
          ring
  have h1 : ((2 : ℝ) / c) * (-(c / 2)) = -1 := by field_simp
  have h2 : ((1 : ℝ) / c ^ 2) * (-(c ^ 2 / 2)) = -((1 : ℝ) / 2) := by field_simp
  calc clockRateSq (reconMetric F c) c v
      = F 0 - (2 / c) * ((-(c / 2)) * (∑ i : Fin 3, bVec F i * v i))
        - (1 / c ^ 2) * ((-(c ^ 2 / 2)) * (∑ i : Fin 3, ∑ j : Fin 3, qMat F i j * v i * v j)) := by
        simp only [clockRateSq, reconMetric_00, neg_neg]
        rw [e0, e1]
    _ = F 0 - (-1 * (∑ i : Fin 3, bVec F i * v i))
        - ((-((1 : ℝ) / 2)) * (∑ i : Fin 3, ∑ j : Fin 3, qMat F i j * v i * v j)) := by
        rw [← mul_assoc ((2 : ℝ) / c) (-(c / 2)) (∑ i : Fin 3, bVec F i * v i), h1,
          ← mul_assoc ((1 : ℝ) / c ^ 2) (-(c ^ 2 / 2))
            (∑ i : Fin 3, ∑ j : Fin 3, qMat F i j * v i * v j), h2]
    _ = F v := by rw [hFv, hS1, hS2]; ring

/-! ### Hinlänglichkeit -/

/-- Hinlänglichkeit: Eine dreimal stetig differenzierbare Uhrenfunktion mit überall verschwindenden dritten
Richtungsableitungen ist die Uhrenrate genau einer symmetrischen Metrik. -/
theorem clock_reconstruction (F : (Fin 3 → ℝ) → ℝ) (hF : ContDiff ℝ 3 F)
    (h3 : ∀ (v w : Fin 3 → ℝ) (t : ℝ), iteratedDeriv 3 (fun s : ℝ => F (v + s • w)) t = 0)
    (c : ℝ) (hc : c ≠ 0) :
    ∃ g : Matrix (Fin 4) (Fin 4) ℝ, gᵀ = g ∧ ∀ v : Fin 3 → ℝ, F v = clockRateSq g c v := by
  refine ⟨reconMetric F c, reconMetric_symm F hF h3 c, fun v => ?_⟩
  exact (clockRateSq_recon F hF h3 c hc v).symm

end CarmenCore.V25.ClockRoute
