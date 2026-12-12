import SSZPaperAll
import B01_profil_kollaps

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Filter
open scoped Topology BigOperators
open SSZPaper.Analytic

/-! B02 – Formale Widerlegung des Ziels T06 (Kategorie a, Konsequenz aus B01).

    B01 konstruiert fuer jedes Q eine zulaessige Konfiguration mit beliebig
    kleiner Energie; zusammen mit der Nichtnegativitaet liefert das einen
    InfimumWitness fuer e = 0. Da InfimumWitness eindeutig ist
    (`SSZPaper.infimum_witness_unique`), kann es keinen positiven Zeugen
    geben: `QuarticPositiveInfimumTarget p` ist formal falsch.

    Ferner: die Lapse-Teilformel `LowEnergyLapse p Q E0` ist fuer jedes
    E0 > 0 falsch (das Kollapspaar genuegt der Energiehypothese und verletzt
    die untere Lapse-Schranke auf der Einheitsbox positiven Masses); die
    Reduktion `quartic_positive_infimum_from_lapse` ist also auf eine
    unerfuellbare Prämisse gebaut. Die Ladungs-bindende Prämisse
    `∃ u, quarticFunctional p Q u < m*Q` der T07-Reduktion
    `quartic_existence_from_compactness` ist dagegen wahr (Korollar unten).

    Kein axiom, kein sorry, keine Zusatzvoraussetzungen. -/

/-- Das formale Infimum des quartischen Funktionals ist 0. -/
theorem quartic_infimum_zero (p : Parameters) (Q : ℝ) :
    SSZPaper.InfimumWitness (quarticFunctional p Q) 0 :=
  ⟨fun u => quartic_functional_nonnegative p Q u, fun eps heps => by
    obtain ⟨u, hu⟩ := quartic_functional_arbitrarily_small p Q eps heps
    exact ⟨u, by linarith⟩⟩

/-- Das Ziel T06 ist formal falsch. -/
theorem quartic_positive_infimum_target_false (p : Parameters) :
    ¬ QuarticPositiveInfimumTarget p := by
  intro h
  obtain ⟨e, he, hE⟩ := h 1 (by norm_num)
  have hz := quartic_infimum_zero p 1
  have heq := SSZPaper.infimum_witness_unique (quarticFunctional p 1) e 0 hE hz
  exact (ne_of_gt he) heq

/-- Die untere Lapse-Schranke ist im formalen Modell fuer kein E0 > 0
    erfuellbar. -/
theorem low_energy_lapse_false (p : Parameters) (Q E0 : ℝ) (hE0 : 0 < E0) :
    ¬ LowEnergyLapse p Q E0 := by
  have hm : (0:ℝ) < p.m ^ 2 := pow_pos p.mPos 2
  have hC : 0 < Q ^ 2 / 4 + p.m ^ 2 :=
    lt_of_lt_of_le hm (le_add_of_nonneg_left (div_nonneg (sq_nonneg Q) (by norm_num)))
  set t : ℝ := max (Real.log 4) (Real.log ((Q ^ 2 / 4 + p.m ^ 2) / E0)) + 1 with ht
  have hsplit : Real.exp (-t)
      = Real.exp (-(max (Real.log 4) (Real.log ((Q ^ 2 / 4 + p.m ^ 2) / E0))))
        * Real.exp (-1) := by
    rw [ht, neg_add, Real.exp_add]
  have hmaxl : Real.log 4 ≤ max (Real.log 4)
      (Real.log ((Q ^ 2 / 4 + p.m ^ 2) / E0)) := le_max_left _ _
  have hlt : Real.exp (-t) < (1/4:ℝ) := by
    have h1 := Real.exp_le_exp.mpr (neg_le_neg hmaxl)
    rw [Real.exp_neg (Real.log 4), Real.exp_log (show (0:ℝ) < 4 by norm_num)] at h1
    calc Real.exp (-t) = Real.exp (-(max (Real.log 4)
          (Real.log ((Q ^ 2 / 4 + p.m ^ 2) / E0)))) * Real.exp (-1) := hsplit
      _ ≤ (1/4:ℝ) * Real.exp (-1) :=
        mul_le_mul_of_nonneg_right (le_trans h1 (by norm_num)) (Real.exp_pos _).le
      _ < (1/4:ℝ) := by
          have h2 : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
          have h3 := mul_lt_mul_of_pos_left h2 (by norm_num : (0:ℝ) < 1/4)
          rwa [mul_one] at h3
  have hmaxr : Real.log ((Q ^ 2 / 4 + p.m ^ 2) / E0) ≤ max (Real.log 4)
      (Real.log ((Q ^ 2 / 4 + p.m ^ 2) / E0)) := le_max_right _ _
  have hsmall : (Q ^ 2 / 4 + p.m ^ 2) * Real.exp (-t) < E0 := by
    have h1 := Real.exp_le_exp.mpr (neg_le_neg hmaxr)
    rw [Real.exp_neg (Real.log ((Q ^ 2 / 4 + p.m ^ 2) / E0)),
      Real.exp_log (div_pos hC hE0)] at h1
    calc (Q ^ 2 / 4 + p.m ^ 2) * Real.exp (-t)
        = (Q ^ 2 / 4 + p.m ^ 2)
            * (Real.exp (-(max (Real.log 4) (Real.log ((Q ^ 2 / 4 + p.m ^ 2) / E0))))
              * Real.exp (-1)) := by rw [hsplit]
      _ ≤ (Q ^ 2 / 4 + p.m ^ 2)
            * (((Q ^ 2 / 4 + p.m ^ 2) / E0)⁻¹ * Real.exp (-1)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le) (le_of_lt hC)
      _ = E0 * Real.exp (-1) := by field_simp
      _ < E0 := by
          have h2 : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
          have h3 := mul_lt_mul_of_pos_left h2 hE0
          rwa [mul_one] at h3
  have hEb : quarticFunctional p Q (collapse p t) < E0 :=
    lt_of_le_of_lt (energy_collapse_le p Q t) hsmall
  intro hl
  have hl' := hl (collapse p t) (le_of_lt hEb)
  rw [MeasureTheory.ae_iff] at hl'
  have hsub : (univ.pi fun i : Fin 3 => Icc (-1:ℝ) 1) ⊆
      {x : Space | ¬((1/4:ℝ) ≤ Real.exp ((collapse p t).1.2.y x))} := by
    intro x hx
    rw [Set.mem_ofPred_eq]
    have hθ : Theta x = 1 := by
      have h1 : ∀ i : Fin 3, |x i| ≤ 1 := fun i => by
        have himem := Set.mem_pi.mp hx i (Set.mem_univ i)
        exact abs_le.mpr himem
      exact Theta_one x h1
    have hy : (collapse p t).1.2.y x = -t := by
      have hproj : (collapse p t).1.2 = well t := rfl
      have hy2 : (well t).y x = -t * Theta x := rfl
      rw [hproj, hy2, hθ]
      ring
    simp only [hy]
    exact not_le.mpr hlt
  have hvol := volume_box_pos (fun _ : Fin 3 => (-1:ℝ)) (fun _ : Fin 3 => (1:ℝ))
    (fun i => by norm_num)
  have hmono : volume (univ.pi fun i : Fin 3 => Icc (-1:ℝ) 1)
      ≤ volume {x : Space | ¬((1/4:ℝ) ≤ Real.exp ((collapse p t).1.2.y x))} :=
    measure_mono (μ := volume) hsub
  rw [hl'] at hmono
  exact absurd hmono (not_le.mpr hvol)

/-- Die Ladungs-bindende Prämisse der T07-Reduktion
    `quartic_existence_from_compactness` ist wahr. -/
theorem quartic_binding_trivial (p : Parameters) (Q : ℝ) (hQ : 0 < Q) :
    ∃ u : QuarticDomain p, quarticFunctional p Q u < p.m * Q :=
  quartic_functional_arbitrarily_small p Q (p.m * Q) (mul_pos p.mPos hQ)

#print axioms quartic_infimum_zero
#print axioms quartic_positive_infimum_target_false
#print axioms low_energy_lapse_false
#print axioms quartic_binding_trivial
