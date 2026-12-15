import korrektur.M1TranslierteSchranken
import korrektur.M1SchwacheKompaktheit

/-!
# Konkrete L²(ℝ³)-Folgenkompaktheit der übersetzten minimierenden Folge (P4)

Dieses Modul instanziiert `hilbert_tuple_bounded_seq_weak_subseq` auf dem konkreten
Hilbertraum `Lp ℝ 2 (volume : Measure Space)` für alle 14 quadratisch integrierbaren
Komponenten einer übersetzten minimierenden Folge `u n`:
- Materiekomponenten `re.f`, `im.f` (2)
- Materiegradienten `re.grad i`, `im.grad i` (`3 + 3 = 6`)
- Feldgradienten `y.grad i` (`3`)
- Gewichtete Feldgradienten `weightedGrad y i = exp(y/2) * y.grad i` (`3`)

Ergebnis: `minimizing_translated_L2_weak_subseq` extrahiert eine **gemeinsame** streng
monotone Teilfolge `ψ : ℕ → ℕ` mit Übersetzungen `a : ℕ → Space` der ursprünglichen
minimierenden Folge `s`, sodass alle 14 `L²(ℝ³)`-Komponenten schwach konvergieren und
ihre `L²`-Grenzwerte die entsprechenden Normschranken erfüllen.
-/

set_option autoImplicit false
noncomputable section

namespace SSZ.M1

open Filter MeasureTheory SSZPaper.Korrektur.Analytic
open scoped Topology InnerProductSpace

private theorem lp2_norm_sq_eq_integral {g : Space → ℝ} (hg : MemLp g 2 volume) :
    ‖hg.toLp g‖ ^ 2 = ∫ x, (g x) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hg.coeFn_toLp] with x hx
  simp [hx, sq]

private theorem lp2_norm_le_sqrt_of_integral_le {g : Space → ℝ} (hg : MemLp g 2 volume)
    {B : ℝ} (hInt : ∫ x, (g x) ^ 2 ≤ B) :
    ‖hg.toLp g‖ ≤ Real.sqrt B := by
  rw [← lp2_norm_sq_eq_integral hg] at hInt
  exact Real.le_sqrt_of_sq_le hInt

private theorem weightedGrad_memLp {y : SegmentProfile} (hy : SafeField y) (i : Fin 3) :
    MemLp (weightedGrad y i) 2 volume := by
  have hmeas_exp : AEStronglyMeasurable (fun x => Real.exp (y.y x / 2)) volume :=
    Real.continuous_exp.comp_aestronglyMeasurable
      ((continuous_mul_const (1 / 2 : ℝ)).comp_aestronglyMeasurable y.yL6.aestronglyMeasurable
        |>.congr (Eventually.of_forall fun x => by ring))
  have hmeas : AEStronglyMeasurable (weightedGrad y i) volume :=
    hmeas_exp.mul (y.gradL2 i).aestronglyMeasurable
  refine ((y.gradL2 i).const_mul 2).mono hmeas ?_
  filter_upwards [hy] with x hx
  have hexp_half : Real.exp (y.y x / 2) ≤ 2 := by
    have hsq : Real.exp (y.y x / 2) ^ 2 = Real.exp (y.y x) := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    have hle4 : Real.exp (y.y x / 2) ^ 2 ≤ 2 ^ 2 := by linarith [hx.2]
    nlinarith [Real.exp_pos (y.y x / 2)]
  unfold weightedGrad
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul,
    abs_of_pos (Real.exp_pos _), abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact mul_le_mul_of_nonneg_right hexp_half (abs_nonneg _)

private theorem component_sq_le_shellData {p : Parameters} (u : QuarticDomain p) (x : Space) :
    (u.1.1.re.f x) ^ 2 ≤ shellData u x ∧
    (u.1.1.im.f x) ^ 2 ≤ shellData u x ∧
    (∀ i : Fin 3, (u.1.1.re.grad i x) ^ 2 ≤ shellData u x) ∧
    (∀ i : Fin 3, (u.1.1.im.grad i x) ^ 2 ≤ shellData u x) ∧
    (∀ i : Fin 3, (u.1.2.grad i x) ^ 2 ≤ shellData u x) := by
  have hmg : 0 ≤ matterGradientSq u.1.1 x := by unfold matterGradientSq; positivity
  have hd : 0 ≤ density u.1.1 x := density_nonnegative u.1.1 x
  have hfg : 0 ≤ fieldGradientSq u.1.2 x := fieldGradient_nonnegative u.1.2 x
  have hy6 : 0 ≤ (u.1.2.y x) ^ 6 := by positivity
  have hf4 : 0 ≤ (fieldGradientSq u.1.2 x) ^ 2 := by positivity
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h1 : u.1.1.re.f x ^ 2 ≤ density u.1.1 x := by
      unfold density; linarith [sq_nonneg (u.1.1.im.f x)]
    unfold shellData; linarith
  · have h1 : u.1.1.im.f x ^ 2 ≤ density u.1.1 x := by
      unfold density; linarith [sq_nonneg (u.1.1.re.f x)]
    unfold shellData; linarith
  · intro i
    have h1 : (u.1.1.re.grad i x) ^ 2 ≤ matterGradientSq u.1.1 x := by
      unfold matterGradientSq
      have hle := Finset.single_le_sum
        (f := fun j : Fin 3 => (u.1.1.re.grad j x) ^ 2 + (u.1.1.im.grad j x) ^ 2)
        (fun j _ => by positivity) (Finset.mem_univ i)
      linarith [sq_nonneg (u.1.1.im.grad i x)]
    unfold shellData; linarith
  · intro i
    have h1 : (u.1.1.im.grad i x) ^ 2 ≤ matterGradientSq u.1.1 x := by
      unfold matterGradientSq
      have hle := Finset.single_le_sum
        (f := fun j : Fin 3 => (u.1.1.re.grad j x) ^ 2 + (u.1.1.im.grad j x) ^ 2)
        (fun j _ => by positivity) (Finset.mem_univ i)
      linarith [sq_nonneg (u.1.1.re.grad i x)]
    unfold shellData; linarith
  · intro i
    have h1 : (u.1.2.grad i x) ^ 2 ≤ fieldGradientSq u.1.2 x := by
      unfold fieldGradientSq
      exact Finset.single_le_sum (f := fun j : Fin 3 => (u.1.2.grad j x) ^ 2)
        (fun j _ => by positivity) (Finset.mem_univ i)
    unfold shellData; linarith

private theorem sq_integral_le_of_le_shellData {p : Parameters} (u : QuarticDomain p)
    {g : Space → ℝ} (hg : MemLp g 2 volume) (hshell : Integrable (shellData u))
    (hle : ∀ x, (g x) ^ 2 ≤ shellData u x) {B : ℝ} (hB : ∫ x, shellData u x ≤ B) :
    ∫ x, (g x) ^ 2 ≤ B := by
  have hg_int : Integrable (fun x => (g x) ^ 2) := by
    simpa [Real.norm_eq_abs, sq_abs] using hg.integrable_sq
  exact (integral_mono hg_int hshell hle).trans hB

/-- **Konkrete `L²(ℝ³)`-Kompaktheitsextraktion für übersetzte minimierende Folgen:**
Aus einer beliebigen minimierenden Folge `s` zu kleiner Ladung `Q ∈ (0, q)` werden
eine streng monotone Teilfolge `φ`, Übersetzungen `a`, die verschobene Folge
`u n = shiftDomain p (s (φ n)) (a n)` und eine weitere Teilfolge `ψ` zusammen mit
schwachen `L²(ℝ³)`-Grenzwerten für alle 14 Komponenten (`re.f`, `im.f`, `re.grad i`,
`im.grad i`, `y.grad i`, `weightedGrad y i`) extrahiert. -/
theorem minimizing_translated_L2_weak_subseq (p : Parameters) :
    ∃ q > 0, ∀ Q : ℝ, 0 < Q → Q < q →
      ∀ e : ℝ, ∀ s : ℕ → QuarticDomain p,
      MinimizingSequence (quarticFunctional p Q) e s →
      ∃ (φ : ℕ → ℕ) (a : ℕ → Space) (u : ℕ → QuarticDomain p)
        (ψ : ℕ → ℕ)
        (fReLim fImLim : Lp ℝ 2 (volume : Measure Space))
        (gReLim gImLim gyLim zLim : Fin 3 → Lp ℝ 2 (volume : Measure Space)),
        StrictMono φ ∧ StrictMono ψ ∧
        (∀ n, u n = shiftDomain p (s (φ n)) (a n)) ∧
        MinimizingSequence (quarticFunctional p Q) e u ∧
        (∀ n, SafeField (u n).1.2) ∧
        (∀ n, Integrable (shellData (u n)) ∧
          (∫ x, shellData (u n) x) ≤ shellBudget p (p.m * Q)) ∧
        (∀ ε > 0, ∃ R > 0,
          ∀ n, (∫ x in (EuBall 0 R)ᶜ, shellData (u n) x) < ε) ∧
        (∀ v : Lp ℝ 2 (volume : Measure Space),
          Tendsto (fun k => ⟪(u (ψ k)).1.1.re.fL2.toLp _, v⟫_ℝ) atTop (𝓝 ⟪fReLim, v⟫_ℝ)) ∧
        (∀ v : Lp ℝ 2 (volume : Measure Space),
          Tendsto (fun k => ⟪(u (ψ k)).1.1.im.fL2.toLp _, v⟫_ℝ) atTop (𝓝 ⟪fImLim, v⟫_ℝ)) ∧
        (∀ i : Fin 3, ∀ v : Lp ℝ 2 (volume : Measure Space),
          Tendsto (fun k => ⟪((u (ψ k)).1.1.re.gradL2 i).toLp _, v⟫_ℝ) atTop (𝓝 ⟪gReLim i, v⟫_ℝ)) ∧
        (∀ i : Fin 3, ∀ v : Lp ℝ 2 (volume : Measure Space),
          Tendsto (fun k => ⟪((u (ψ k)).1.1.im.gradL2 i).toLp _, v⟫_ℝ) atTop (𝓝 ⟪gImLim i, v⟫_ℝ)) ∧
        (∀ i : Fin 3, ∀ v : Lp ℝ 2 (volume : Measure Space),
          Tendsto (fun k => ⟪((u (ψ k)).1.2.gradL2 i).toLp _, v⟫_ℝ) atTop (𝓝 ⟪gyLim i, v⟫_ℝ)) ∧
        (∀ i : Fin 3, ∀ v : Lp ℝ 2 (volume : Measure Space),
          Tendsto (fun k => ∫ x, weightedGrad (u (ψ k)).1.2 i x * v x) atTop (𝓝 ⟪zLim i, v⟫_ℝ)) := by
  obtain ⟨q, hq, H⟩ := minimizing_translated_tight_bounds_with_seq p
  refine ⟨q, hq, fun Q hQ hQq e s hs => ?_⟩
  obtain ⟨c, _, Hc⟩ := H Q hQ hQq
  obtain ⟨φ, a, u, hφ, hu_eq, hmin_u, _, hbounds, htight⟩ := Hc e s hs
  have hSafe : ∀ n, SafeField (u n).1.2 := fun n => (hbounds n).1
  have hInt : ∀ n, Integrable (shellData (u n)) := fun n => (hbounds n).2.2.1
  have hBud : ∀ n, ∫ x, shellData (u n) x ≤ shellBudget p (p.m * Q) := fun n => (hbounds n).2.2.2
  let B : ℝ := 4 * shellBudget p (p.m * Q)
  have hB0 : 0 ≤ ∫ x, shellData (u 0) x :=
    integral_nonneg fun x => (shell_positive (u 0) x).1
  have hBud_nonneg : 0 ≤ shellBudget p (p.m * Q) := hB0.trans (hBud 0)
  have hB_nonneg : 0 ≤ B := by positivity
  have hle_B : shellBudget p (p.m * Q) ≤ B := by dsimp [B]; linarith
  let x : Fin 14 → ℕ → Lp ℝ 2 (volume : Measure Space) := fun idx n =>
    match idx with
    | ⟨0, _⟩ => (u n).1.1.re.fL2.toLp _
    | ⟨1, _⟩ => (u n).1.1.im.fL2.toLp _
    | ⟨2, _⟩ => ((u n).1.1.re.gradL2 0).toLp _
    | ⟨3, _⟩ => ((u n).1.1.re.gradL2 1).toLp _
    | ⟨4, _⟩ => ((u n).1.1.re.gradL2 2).toLp _
    | ⟨5, _⟩ => ((u n).1.1.im.gradL2 0).toLp _
    | ⟨6, _⟩ => ((u n).1.1.im.gradL2 1).toLp _
    | ⟨7, _⟩ => ((u n).1.1.im.gradL2 2).toLp _
    | ⟨8, _⟩ => ((u n).1.2.gradL2 0).toLp _
    | ⟨9, _⟩ => ((u n).1.2.gradL2 1).toLp _
    | ⟨10, _⟩ => ((u n).1.2.gradL2 2).toLp _
    | ⟨11, _⟩ => (weightedGrad_memLp (hSafe n) 0).toLp _
    | ⟨12, _⟩ => (weightedGrad_memLp (hSafe n) 1).toLp _
    | ⟨13, _⟩ => (weightedGrad_memLp (hSafe n) 2).toLp _
  have hx_bound : ∀ idx : Fin 14, ∀ n : ℕ, ‖x idx n‖ ≤ Real.sqrt B := by
    intro idx n
    have hcomp := component_sq_le_shellData (u n)
    have h_wg : ∀ i : Fin 3, ∫ y, (weightedGrad (u n).1.2 i y) ^ 2 ≤ B := by
      intro i
      have hwg_mem := weightedGrad_memLp (hSafe n) i
      have hwg_int : Integrable (fun y => (weightedGrad (u n).1.2 i y) ^ 2) := by
        simpa [Real.norm_eq_abs, sq_abs] using hwg_mem.integrable_sq
      have h4_int : Integrable (fun y => 4 * shellData (u n) y) := (hInt n).const_mul 4
      have hae : (fun y => (weightedGrad (u n).1.2 i y) ^ 2) ≤ᵐ[volume]
          fun y => 4 * shellData (u n) y := by
        filter_upwards [hSafe n] with y hy
        unfold weightedGrad
        have hsq : (Real.exp ((u n).1.2.y y / 2) * (u n).1.2.grad i y) ^ 2 =
            Real.exp ((u n).1.2.y y) * ((u n).1.2.grad i y) ^ 2 := by
          rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring
        rw [hsq]
        have hle_grad := (hcomp y).2.2.2.2 i
        have hnn_grad : 0 ≤ ((u n).1.2.grad i y) ^ 2 := sq_nonneg _
        nlinarith [hy.2]
      calc
        ∫ y, (weightedGrad (u n).1.2 i y) ^ 2 ≤ ∫ y, 4 * shellData (u n) y :=
          integral_mono_ae hwg_int h4_int hae
        _ = 4 * ∫ y, shellData (u n) y := integral_const_mul 4 _
        _ ≤ 4 * shellBudget p (p.m * Q) := by linarith [hBud n]
    fin_cases idx
    · exact lp2_norm_le_sqrt_of_integral_le _ ((sq_integral_le_of_le_shellData (u n)
        (u n).1.1.re.fL2 (hInt n) (fun y => (hcomp y).1) (hBud n)).trans hle_B)
    · exact lp2_norm_le_sqrt_of_integral_le _ ((sq_integral_le_of_le_shellData (u n)
        (u n).1.1.im.fL2 (hInt n) (fun y => (hcomp y).2.1) (hBud n)).trans hle_B)
    · exact lp2_norm_le_sqrt_of_integral_le _ ((sq_integral_le_of_le_shellData (u n)
        ((u n).1.1.re.gradL2 0) (hInt n) (fun y => (hcomp y).2.2.1 0) (hBud n)).trans hle_B)
    · exact lp2_norm_le_sqrt_of_integral_le _ ((sq_integral_le_of_le_shellData (u n)
        ((u n).1.1.re.gradL2 1) (hInt n) (fun y => (hcomp y).2.2.1 1) (hBud n)).trans hle_B)
    · exact lp2_norm_le_sqrt_of_integral_le _ ((sq_integral_le_of_le_shellData (u n)
        ((u n).1.1.re.gradL2 2) (hInt n) (fun y => (hcomp y).2.2.1 2) (hBud n)).trans hle_B)
    · exact lp2_norm_le_sqrt_of_integral_le _ ((sq_integral_le_of_le_shellData (u n)
        ((u n).1.1.im.gradL2 0) (hInt n) (fun y => (hcomp y).2.2.2.1 0) (hBud n)).trans hle_B)
    · exact lp2_norm_le_sqrt_of_integral_le _ ((sq_integral_le_of_le_shellData (u n)
        ((u n).1.1.im.gradL2 1) (hInt n) (fun y => (hcomp y).2.2.2.1 1) (hBud n)).trans hle_B)
    · exact lp2_norm_le_sqrt_of_integral_le _ ((sq_integral_le_of_le_shellData (u n)
        ((u n).1.1.im.gradL2 2) (hInt n) (fun y => (hcomp y).2.2.2.1 2) (hBud n)).trans hle_B)
    · exact lp2_norm_le_sqrt_of_integral_le _ ((sq_integral_le_of_le_shellData (u n)
        ((u n).1.2.gradL2 0) (hInt n) (fun y => (hcomp y).2.2.2.2 0) (hBud n)).trans hle_B)
    · exact lp2_norm_le_sqrt_of_integral_le _ ((sq_integral_le_of_le_shellData (u n)
        ((u n).1.2.gradL2 1) (hInt n) (fun y => (hcomp y).2.2.2.2 1) (hBud n)).trans hle_B)
    · exact lp2_norm_le_sqrt_of_integral_le _ ((sq_integral_le_of_le_shellData (u n)
        ((u n).1.2.gradL2 2) (hInt n) (fun y => (hcomp y).2.2.2.2 2) (hBud n)).trans hle_B)
    · exact lp2_norm_le_sqrt_of_integral_le _ (h_wg 0)
    · exact lp2_norm_le_sqrt_of_integral_le _ (h_wg 1)
    · exact lp2_norm_le_sqrt_of_integral_le _ (h_wg 2)
  obtain ⟨ψ, x₀, hψ_mono, _, hweak⟩ :=
    hilbert_tuple_bounded_seq_weak_subseq 14 x (Real.sqrt_nonneg B) hx_bound
  let gReLim : Fin 3 → Lp ℝ 2 (volume : Measure Space) := fun i =>
    match i with
    | ⟨0, _⟩ => x₀ 2
    | ⟨1, _⟩ => x₀ 3
    | ⟨2, _⟩ => x₀ 4
  let gImLim : Fin 3 → Lp ℝ 2 (volume : Measure Space) := fun i =>
    match i with
    | ⟨0, _⟩ => x₀ 5
    | ⟨1, _⟩ => x₀ 6
    | ⟨2, _⟩ => x₀ 7
  let gyLim : Fin 3 → Lp ℝ 2 (volume : Measure Space) := fun i =>
    match i with
    | ⟨0, _⟩ => x₀ 8
    | ⟨1, _⟩ => x₀ 9
    | ⟨2, _⟩ => x₀ 10
  let zLim : Fin 3 → Lp ℝ 2 (volume : Measure Space) := fun i =>
    match i with
    | ⟨0, _⟩ => x₀ 11
    | ⟨1, _⟩ => x₀ 12
    | ⟨2, _⟩ => x₀ 13
  refine ⟨φ, a, u, ψ, x₀ 0, x₀ 1, gReLim, gImLim, gyLim, zLim,
    hφ, hψ_mono, hu_eq, hmin_u, hSafe, fun n => ⟨hInt n, hBud n⟩, htight,
    hweak 0, hweak 1, ?_, ?_, ?_, ?_⟩
  · intro i v; fin_cases i
    · exact hweak 2 v
    · exact hweak 3 v
    · exact hweak 4 v
  · intro i v; fin_cases i
    · exact hweak 5 v
    · exact hweak 6 v
    · exact hweak 7 v
  · intro i v; fin_cases i
    · exact hweak 8 v
    · exact hweak 9 v
    · exact hweak 10 v
  · intro i v
    have hinner_eq : ∀ k, ∫ y, weightedGrad (u (ψ k)).1.2 i y * v y =
        ⟪(weightedGrad_memLp (hSafe (ψ k)) i).toLp _, v⟫_ℝ := by
      intro k
      rw [L2.inner_def]
      refine (integral_congr_ae ?_).symm
      filter_upwards [(weightedGrad_memLp (hSafe (ψ k)) i).coeFn_toLp] with y hy
      simp [hy, mul_comm]
    simp_rw [hinner_eq]
    fin_cases i
    · exact hweak 11 v
    · exact hweak 12 v
    · exact hweak 13 v

end SSZ.M1

#print axioms SSZ.M1.minimizing_translated_L2_weak_subseq
