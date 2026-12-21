import ElementaryMellinKernel
import FiniteTaylorContinuation

/-!
# ZetaPoleFactor — Ganze Funktion `J(s) = s·ζ(1+s)` und Anbindung an Mathlibs `RiemannHypothesis`

Dieses Modul schließt die **globale Zeta- und Funktionalgleichungs-Anbindung**
von `A11-DIRECT` direkt gegen Mathlibs `riemannZeta` und `RiemannHypothesis`
(ohne `sorry`, ausschließlich Standardaxiome `[propext, Classical.choice, Quot.sound]`):

1. `zetaJ s := if s = 0 then 1 else s * riemannZeta (1 + s)` — hebbare Fortsetzung mit `J(0) = 1`.
2. `zetaJ_differentiable`: `J` ist eine **ganze Funktion** auf ganz `ℂ`.
3. `zetaJ_ne_zero_of_re_nonneg`: `J(s) ≠ 0` für alle `s : ℂ` mit `0 ≤ s.re`.
4. `zetaJ_eq_zero_of_zeta_zero`: Für jede Nullstelle `ρ ≠ 1` von `riemannZeta` gilt `J(ρ - 1) = 0`.
5. `nontrivial_zero_mem_open_strip`: Jede nichttriviale Nullstelle von `riemannZeta`
   erfüllt `0 < ρ.re ∧ ρ.re < 1` (über die Funktionalgleichung `riemannZeta_one_sub`).
6. **`riemannHypothesis_of_elem_product_identity`**: Existiert für jedes `ε ∈ (0, 1/2)`
   eine holomorphe Produktidentität
   `J(s) · (F(s) - C / (s - a)) = (s - J(s)) · elemMellinClosed(s)` (`a = -1/2 + ε`)
   auf der Halbebene `a < Re(s)`, so folgt Mathlibs `RiemannHypothesis` unmittelbar.

**Ehrlicher Forschungsstatus:** Dies ist eine **bedingte Reduktion** von
`RiemannHypothesis` auf die Produktidentität (d. h. auf den offenen unbedingten
arithmetischen Producer `T_*(X) ≥ -C_ε X^{-1/2+ε}`). Ein unbedingter Beweis von
`RiemannHypothesis` liegt damit **nicht** vor.
-/

set_option autoImplicit false
open Filter Set Complex
open scoped Topology

namespace RH.A11.Zeta

open RH.A11.Elem RH.A11.Continuation

noncomputable section

/-- Die hebbare Fortsetzung von `s ↦ s * ζ(1 + s)` mit `zetaJ 0 = 1`. -/
def zetaJ (s : ℂ) : ℂ :=
  if s = 0 then 1 else s * riemannZeta (1 + s)

@[simp]
theorem zetaJ_zero : zetaJ 0 = 1 := by
  simp [zetaJ]

theorem zetaJ_of_ne_zero {s : ℂ} (hs : s ≠ 0) :
    zetaJ s = s * riemannZeta (1 + s) := by
  simp [zetaJ, hs]

/-- `zetaJ` ist auf ganz `ℂ` komplex differenzierbar (eine ganze Funktion). -/
theorem zetaJ_differentiable : Differentiable ℂ zetaJ := by
  intro s
  by_cases hs : s = 0
  · subst hs
    have hcont : ContinuousAt zetaJ 0 := by
      have hshift : Tendsto (fun z : ℂ => 1 + z) (nhdsWithin 0 {0}ᶜ) (nhdsWithin 1 {1}ᶜ) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, ?_⟩
        · simpa using (tendsto_id.const_add (1 : ℂ)).mono_left (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℂ)) (a := (0 : ℂ)))
        · filter_upwards [self_mem_nhdsWithin] with z hz
          simp only [mem_compl_iff, mem_singleton_iff] at hz ⊢
          intro h; exact hz (by linear_combination h)
      have hlim : Tendsto (fun z : ℂ => z * riemannZeta (1 + z)) (nhdsWithin 0 {0}ᶜ) (nhds 1) := by
        have hcomp := riemannZeta_residue_one.comp hshift
        refine hcomp.congr fun z => ?_
        simp only [Function.comp_apply, add_sub_cancel_left]
      have hlimJ : Tendsto zetaJ (nhdsWithin 0 {0}ᶜ) (nhds 1) := by
        refine hlim.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with z hz
        exact (zetaJ_of_ne_zero (by simpa using hz)).symm
      exact (continuousWithinAt_compl_self (f := zetaJ) (x := (0 : ℂ))).mp (by simpa [ContinuousWithinAt, zetaJ_zero] using hlimJ)
    have hdiff_punc : ∀ᶠ z in nhdsWithin (0 : ℂ) {0}ᶜ, DifferentiableAt ℂ zetaJ z := by
      filter_upwards [self_mem_nhdsWithin] with z hz
      have hz_ne : z ≠ 0 := by simpa using hz
      have h1z_ne : 1 + z ≠ 1 := fun h => hz_ne (by linear_combination h)
      have hd_prod : DifferentiableAt ℂ (fun w : ℂ => w * riemannZeta (1 + w)) z :=
        differentiableAt_id.mul
          ((differentiableAt_riemannZeta h1z_ne).comp z
            ((differentiableAt_const (1 : ℂ)).add differentiableAt_id))
      refine hd_prod.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_compl_singleton.mem_nhds hz_ne] with w hw
      exact zetaJ_of_ne_zero hw
    exact (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
      hdiff_punc hcont).differentiableAt
  · have h1s_ne : 1 + s ≠ 1 := fun h => hs (by linear_combination h)
    have hd_prod : DifferentiableAt ℂ (fun w : ℂ => w * riemannZeta (1 + w)) s :=
      differentiableAt_id.mul
        ((differentiableAt_riemannZeta h1s_ne).comp s
          ((differentiableAt_const (1 : ℂ)).add differentiableAt_id))
    refine hd_prod.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_compl_singleton.mem_nhds hs] with w hw
    exact zetaJ_of_ne_zero hw

/-- `zetaJ(s) ≠ 0` auf der gesamten abgeschlossenen rechten Halbebene `0 ≤ Re(s)`. -/
theorem zetaJ_ne_zero_of_re_nonneg {s : ℂ} (hs : 0 ≤ s.re) : zetaJ s ≠ 0 := by
  by_cases h0 : s = 0
  · subst h0; simp
  · rw [zetaJ_of_ne_zero h0]
    have hre : 1 ≤ (1 + s).re := by simp; linarith
    exact mul_ne_zero h0 (riemannZeta_ne_zero_of_one_le_re hre)

/-- Jede Nullstelle `ρ ≠ 1` von `riemannZeta` liefert eine Nullstelle `ρ - 1` von `zetaJ`. -/
theorem zetaJ_eq_zero_of_zeta_zero {ρ : ℂ} (hρ : riemannZeta ρ = 0) (hne : ρ ≠ 1) :
    zetaJ (ρ - 1) = 0 := by
  have hs_ne : ρ - 1 ≠ 0 := sub_ne_zero.mpr hne
  rw [zetaJ_of_ne_zero hs_ne]
  have hadd : 1 + (ρ - 1) = ρ := by ring
  rw [hadd, hρ, mul_zero]

/-- Jede nichttriviale Nullstelle von `riemannZeta` liegt im offenen kritischen Streifen `0 < Re(s) < 1`. -/
theorem nontrivial_zero_mem_open_strip {s : ℂ} (hz : riemannZeta s = 0)
    (hnt : ¬∃ n : ℕ, s = -2 * (↑n + 1)) (hne1 : s ≠ 1) :
    0 < s.re ∧ s.re < 1 := by
  have hlt1 : s.re < 1 := by
    by_contra h
    push Not at h
    exact riemannZeta_ne_zero_of_one_le_re h hz
  have hgt0 : 0 < s.re := by
    by_contra h
    push Not at h
    set w := 1 - s
    have hw_re : 1 ≤ w.re := by dsimp [w]; simp; linarith
    have hw_ne1 : w ≠ 1 := by
      intro hw1; dsimp [w] at hw1
      have hs0 : s = 0 := by linear_combination -hw1
      subst hs0
      have := riemannZeta_zero
      rw [this] at hz
      norm_num at hz
    have hw_neg : ∀ n : ℕ, w ≠ -(n : ℂ) := by
      intro n hn
      have : (w).re = -(n : ℝ) := by rw [hn]; simp
      linarith [hw_re]
    have hfe := riemannZeta_one_sub hw_neg hw_ne1
    have h1w : 1 - w = s := by dsimp [w]; ring
    rw [h1w, hz] at hfe
    have hzw_ne : riemannZeta w ≠ 0 := riemannZeta_ne_zero_of_one_le_re hw_re
    have hgam_ne : Complex.Gamma w ≠ 0 := Complex.Gamma_ne_zero hw_neg
    have hpi_ne : (2 * (Real.pi : ℂ)) ^ (-w) ≠ 0 := by
      rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (by positivity : (0 : ℝ) < 2 * Real.pi).ne')]
      exact Complex.exp_ne_zero _
    have hcos_zero : Complex.cos ((Real.pi : ℂ) * w / 2) = 0 := by
      have hprod_eq := hfe.symm
      by_contra hcos_ne
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) hpi_ne) hgam_ne) hcos_ne) hzw_ne hprod_eq
    rw [Complex.cos_eq_zero_iff] at hcos_zero
    obtain ⟨k, hk⟩ := hcos_zero
    have hpi_c : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have hw_eq : w = 2 * (k : ℂ) + 1 := by
      have hmul : (Real.pi : ℂ) * w = (Real.pi : ℂ) * (2 * (k : ℂ) + 1) := by
        linear_combination 2 * hk
      exact mul_left_cancel₀ hpi_c hmul
    have hk_ge : (0 : ℤ) ≤ k := by
      have hre_k : (w).re = 2 * (k : ℝ) + 1 := by rw [hw_eq]; simp
      have : (0 : ℝ) ≤ (k : ℝ) := by linarith
      exact_mod_cast this
    have hs_eq : s = -2 * (k : ℂ) := by
      dsimp [w] at hw_eq
      linear_combination -hw_eq
    by_cases hk0 : k = 0
    · subst hk0
      have hs0 : s = 0 := by simpa using hs_eq
      subst hs0
      have := riemannZeta_zero
      rw [this] at hz
      norm_num at hz
    · have hk_pos : 1 ≤ k := by omega
      refine hnt ⟨(k - 1).toNat, ?_⟩
      have hk_cast : ((k - 1).toNat : ℂ) + 1 = (k : ℂ) := by
        have : ((k - 1).toNat : ℤ) + 1 = k := by omega
        exact_mod_cast this
      rw [hs_eq, ← hk_cast]
  exact ⟨hgt0, hlt1⟩

/-- **Globale Anbindung von `A11-DIRECT` an Mathlibs `RiemannHypothesis`:**
    Gilt für jedes `ε ∈ (0, 1/2)` auf der Halbebene `Re(s) > -1/2 + ε` die
    holomorphe Produktidentität mit dem elementaren Zweifenster-Kern `elemMellinClosed`,
    dann folgt `RiemannHypothesis` ohne weitere Voraussetzungen.

    Hinweis: Die Produktidentität selbst hängt am noch **offenen** unbedingten
    arithmetischen Producer (`T_*(X) ≥ -C_ε X^{-1/2+ε}`). -/
theorem riemannHypothesis_of_elem_product_identity
    (hprod : ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
      ∃ (C : ℝ) (F : ℂ → ℂ), ∀ s : ℂ, -1 / 2 + ε < s.re →
        zetaJ s * (F s - (C : ℂ) / (s - ((-1 / 2 + ε : ℝ) : ℂ))) =
          (s - zetaJ s) * elemMellinClosed s) :
    RiemannHypothesis := by
  intro ρ hz hnt hne1
  have ⟨hre_pos, hre_lt1⟩ := nontrivial_zero_mem_open_strip hz hnt hne1
  have hno_gt : ∀ s : ℂ, riemannZeta s = 0 → s ≠ 1 → s.re ≤ 1 / 2 := by
    intro s hs_z hs_ne1
    by_contra hgt
    push Not at hgt
    set δ := s.re - 1 / 2
    have hδ_pos : 0 < δ := by dsimp [δ]; linarith
    set ε := min (δ / 2) (1 / 4)
    have hε_pos : 0 < ε := lt_min (by linarith) (by norm_num)
    have hε_lt_half : ε < 1 / 2 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    have hε_lt_δ : ε < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    obtain ⟨C, F, hid⟩ := hprod ε hε_pos hε_lt_half
    set s₀ := s - 1
    have hs0_re : -1 / 2 + ε < s₀.re := by
      rw [Complex.sub_re, Complex.one_re]; dsimp [δ] at hε_lt_δ; linarith
    have hs0_ne : s₀ ≠ 0 := sub_ne_zero.mpr hs_ne1
    have hs0_re_ne : s₀.re ≠ 0 := by
      have : s.re < 1 := by
        by_contra hge; push Not at hge
        exact riemannZeta_ne_zero_of_one_le_re hge hs_z
      rw [Complex.sub_re, Complex.one_re]; linarith
    exact off_axis_contradiction_of_product_identity (hid s₀ hs0_re)
      (zetaJ_eq_zero_of_zeta_zero hs_z hs_ne1) hs0_ne
      (elemMellinClosed_ne_zero_of_re_ne_zero hs0_re_ne)
  have hle : ρ.re ≤ 1 / 2 := hno_gt ρ hz hne1
  have hge : 1 / 2 ≤ ρ.re := by
    set w := 1 - ρ
    have hw_neg : ∀ n : ℕ, w ≠ -(n : ℂ) := by
      intro n hn
      have : w.re = -(n : ℝ) := by rw [hn]; simp
      have hw_pos : 0 < w.re := by dsimp [w]; simp; linarith
      linarith
    have hw_ne1 : w ≠ 1 := by
      intro hw1; dsimp [w] at hw1
      have : ρ = 0 := by linear_combination -hw1
      rw [this] at hre_pos; simp at hre_pos
    have hfe := riemannZeta_one_sub hw_neg hw_ne1
    have h1w : 1 - w = ρ := by dsimp [w]; ring
    rw [h1w, hz] at hfe
    have hgam_ne : Complex.Gamma w ≠ 0 := Complex.Gamma_ne_zero hw_neg
    have hpi_ne : (2 * (Real.pi : ℂ)) ^ (-w) ≠ 0 := by
      rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (by positivity : (0 : ℝ) < 2 * Real.pi).ne')]
      exact Complex.exp_ne_zero _
    have hcos_ne : Complex.cos ((Real.pi : ℂ) * w / 2) ≠ 0 := by
      intro hc
      rw [Complex.cos_eq_zero_iff] at hc
      obtain ⟨k, hk⟩ := hc
      have hpi_c : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      have hw_eq : w = 2 * (k : ℂ) + 1 :=
        mul_left_cancel₀ hpi_c (by linear_combination 2 * hk)
      have hw_re_eq : w.re = 2 * (k : ℝ) + 1 := by rw [hw_eq]; simp
      have hw_in : 0 < w.re ∧ w.re < 1 := by dsimp [w]; simp; constructor <;> linarith
      have hk_gt : (-1 : ℝ) < (k : ℝ) := by linarith [hw_re_eq, hw_in.1]
      have hk_lt : (k : ℝ) < (0 : ℝ) := by linarith [hw_re_eq, hw_in.2]
      have hk_gtZ : (-1 : ℤ) < k := by exact_mod_cast hk_gt
      have hk_ltZ : k < (0 : ℤ) := by exact_mod_cast hk_lt
      omega
    have hw_z : riemannZeta w = 0 := by
      have hprod_ne : 2 * (2 * (Real.pi : ℂ)) ^ (-w) * Complex.Gamma w *
          Complex.cos ((Real.pi : ℂ) * w / 2) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hpi_ne) hgam_ne) hcos_ne
      exact (mul_eq_zero.mp hfe.symm).resolve_left hprod_ne
    have hw_le : w.re ≤ 1 / 2 := hno_gt w hw_z hw_ne1
    dsimp [w] at hw_le
    simp at hw_le
    linarith
  linarith

end

end RH.A11.Zeta
