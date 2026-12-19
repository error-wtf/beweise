import MoebiusProducerReduction

/-!
# Erratum: `vaughanK_eq_sum_Icc` war in der eingefrorenen Fassung falsch

Die am 18.12.2026 eingefrorene Aussage (Skelett `MoebiusProducerReduction.lean` des Audits)

    vaughanK W y = ∑ m ∈ Finset.Icc 1 N, W ((m : ℝ) * y) / (m : ℂ)
    unter  0 < y,  R * X / y < N,  ∀ y, y ∉ Icc 1 R → W y = 0

ist falsch: Aus `R·X/y < N` folgt ohne untere Schranke an `X` nicht, dass die Reihe `K_W(y)` schon vor `N + 1`
endet. Gegenbeispiel: `W` der Indikator von `6/5`, `R = 2`, `X = 1/2`, `y = 1/10`, `N = 11`. Alle drei Hypothesen
gelten (`0 < 1/10`, `2·(1/2)/(1/10) = 10 < 11`, `6/5 ∈ [1, 2]`); links steht `1/12` (einziger nicht
verschwindender Term: `m = 12`, weil `m/10 = 6/5` genau dann, wenn `m = 12`), rechts steht `0` (für `m ≤ 11`
ist `m/10 ≤ 11/10 < 6/5`). Die korrigierte Aussage trägt genau die zusätzliche Hypothese `1 ≤ X`
und ist im Hauptmodul bewiesen (Änderungsprotokoll Nr. 19).

Dieses Modul hat keinen RH-Bezug; es widerlegt nur eine formal falsche Hilfsaussage der Exaktheits-Kette.

HERMES CROSS AGENT AUDIT, 19.12.2026, ZCode (Orchestrator). -/

open scoped BigOperators

namespace RH.ProducerReduction.Erratum

/-- Indikator des Punkts `6/5`. -/
private noncomputable def ind (t : ℝ) : ℂ := if t = 6 / 5 then 1 else 0

/-- Die eingefrorene Aussage ist falsch (Gegenbeispiel siehe Modulkopf). -/
theorem vaughanK_eq_sum_Icc_original_false :
    ¬ (∀ (W : ℝ → ℂ) {R X y : ℝ} {N : ℕ}, 0 < y → R * X / y < N →
        (∀ y : ℝ, y ∉ Set.Icc 1 R → W y = 0) →
        vaughanK W y = ∑ m ∈ Finset.Icc 1 N, W ((m : ℝ) * y) / (m : ℂ)) := by
  intro h
  -- `m/10 = 6/5` heißt `m = 12`
  have key : ∀ m : ℕ, (m : ℝ) * (1 / 10) = 6 / 5 → (m : ℝ) = 12 := by
    intro m hm
    rw [one_div] at hm
    have hm' : (m : ℝ) / 10 = 6 / 5 := by rw [div_eq_mul_inv]; exact hm
    have hgl := (div_eq_div_iff (by norm_num : (10 : ℝ) ≠ 0) (by norm_num : (5 : ℝ) ≠ 0)).mp hm'
    linarith
  -- der Indikator von `6/5` hat Träger in `[1, 2]`
  have hsupp : ∀ t : ℝ, t ∉ Set.Icc 1 2 → ind t = 0 := by
    intro t ht
    by_cases h6 : t = 6 / 5
    · subst h6; exact absurd (Set.mem_Icc.mpr ⟨by norm_num, by norm_num⟩) ht
    · unfold ind
      exact ite_eq_right h6
  have hres := h ind (R := 2) (X := 1 / 2) (y := 1 / 10) (N := 11) (by norm_num) (by norm_num) hsupp
  -- linke Seite: nur der Term `m = 12` überlebt
  have hlhs : vaughanK ind (1 / 10) = (1 : ℂ) / 12 := by
    simp only [vaughanK]
    rw [tsum_eq_single 12]
    · simp only [ite_eq_right (by norm_num : ¬ (12 : ℕ) = 0), Nat.cast_ofNat, ind]
      rw [ite_eq_left (by norm_num : ((12 : ℝ) * (1 / 10)) = 6 / 5)]
    · intro b hb
      by_cases h0 : b = 0
      · subst h0
        exact ite_eq_left rfl
      · have hne : (b : ℝ) * (1 / 10) ≠ 6 / 5 := fun hc => hb (by exact_mod_cast key b hc)
        have hz : ind ((b : ℝ) * (1 / 10)) = 0 := by
          unfold ind
          exact ite_eq_right hne
        simp only [ite_eq_right h0, hz, zero_div]
  -- rechte Seite: für `m ≤ 11` ist `m/10 < 6/5`
  have hrhs : (∑ m ∈ Finset.Icc 1 (11 : ℕ), ind ((m : ℝ) * (1 / 10)) / (m : ℂ)) = 0 := by
    refine Finset.sum_eq_zero fun (m : ℕ) hm => ?_
    have hm11 : m ≤ 11 := (Finset.mem_Icc.mp hm).2
    have hm12 : (m : ℝ) < 12 := by exact_mod_cast (show m < 12 from by omega)
    have hne : (m : ℝ) * (1 / 10) ≠ 6 / 5 := fun hc => by linarith [key m hc]
    have hz : ind ((m : ℝ) * (1 / 10)) = 0 := by
      unfold ind
      exact ite_eq_right hne
    simp only [hz, zero_div]
  rw [hlhs, hrhs] at hres
  exact (by simp : (1 : ℂ) / 12 ≠ 0) hres

end RH.ProducerReduction.Erratum
