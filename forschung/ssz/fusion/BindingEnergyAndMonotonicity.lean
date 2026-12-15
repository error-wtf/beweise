import korrektur.M1Subadditivitaet

/-!
# SSZ-Fusion: Bindungsenergie, Superadditivität und Skalierungsmonotonie (F01–F03)

Dieses Modul überträgt die bewiesenen quartischen Bindungs-, Skalierungs- und
Subadditivitätsresultate aus `korrektur.M1Subadditivitaet` direkt auf die
Bindungsenergie `B(Q) = m * Q - e(Q)` im Zweig `SSZ-Fusion`:

- `binding_positive`: strikte Positivität der Bindungsenergie für `Q > 0`.
- `binding_superadditive` (`F01`): `B(Q) + B(P) < B(Q + P)`.
- `binding_finite_superadditive` (`F02`): strikte Superadditivität für beliebige endliche
  Ladungssummen mit `N ≥ 2`.
- `binding_scaling_gt`: `t * B(Q) < B(t * Q)` für `t > 1`.
- `binding_per_charge_strict_mono` (`F03`): strikte Monotonie von `B(Q) / Q` in `Q > 0`
  (und damit formale Obstruktion gegen eine direkte Sättigung / Nukleonenzahl-Proportionalität
  im reinen ungesättigten M1-Modell ohne Zusatzterme).
-/

set_option autoImplicit false

namespace SSZ.Fusion

open SSZ.M1
open SSZPaper.Korrektur.Analytic

/-- Bindungsenergie `B(Q) = m * Q - e` eines Infimums `e` der Ladung `Q`. -/
noncomputable def bindingEnergy (p : Parameters) (Q e : ℝ) : ℝ :=
  p.m * Q - e

/-- Eindeutigkeit eines `InfimumWitness`. -/
theorem infimumWitness_unique {α : Type*} {f : α → ℝ} {e₁ e₂ : ℝ}
    (h₁ : SSZPaper.InfimumWitness f e₁) (h₂ : SSZPaper.InfimumWitness f e₂) :
    e₁ = e₂ := by
  apply le_antisymm
  · by_contra hlt
    have hlt' : e₂ < e₁ := lt_of_not_ge hlt
    obtain ⟨x, hx⟩ := h₂.2 (e₁ - e₂) (sub_pos.mpr hlt')
    have hx1 : e₁ ≤ f x := h₁.1 x
    linarith
  · by_contra hlt
    have hlt' : e₁ < e₂ := lt_of_not_ge hlt
    obtain ⟨x, hx⟩ := h₁.2 (e₂ - e₁) (sub_pos.mpr hlt')
    have hx2 : e₂ ≤ f x := h₂.1 x
    linarith

/-- Strikte Positivität der Bindungsenergie `B(Q) > 0` für `Q > 0`. -/
theorem binding_positive (p : Parameters) {Q e : ℝ} (hQ : 0 < Q)
    (hi : SSZPaper.InfimumWitness (quarticFunctional p Q) e) :
    0 < bindingEnergy p Q e := by
  obtain ⟨e₀, hi₀, _, hlt⟩ := quartic_strict_binding p hQ
  have heq : e = e₀ := infimumWitness_unique hi hi₀
  rw [bindingEnergy, heq]
  linarith

/-- **F01:** Strikte Superadditivität der Bindungsenergie:
`B(Q) + B(P) < B(Q + P)` für `Q, P > 0`. -/
theorem binding_superadditive (p : Parameters) {Q P e f v : ℝ}
    (_hQ : 0 < Q) (_hP : 0 < P)
    (hi : SSZPaper.InfimumWitness (quarticFunctional p Q) e)
    (hj : SSZPaper.InfimumWitness (quarticFunctional p P) f)
    (hv : SSZPaper.InfimumWitness (quarticFunctional p (Q + P)) v) :
    bindingEnergy p Q e + bindingEnergy p P f < bindingEnergy p (Q + P) v := by
  have hsub := quartic_strict_subadditivity p _hQ _hP hi hj hv
  dsimp [bindingEnergy]
  linarith

/-- **F02:** Strikte Superadditivität für jede endliche Familie von `N ≥ 2` positiven Ladungen. -/
theorem binding_finite_superadditive (p : Parameters) :
    ∀ n : ℕ, 2 ≤ n →
      ∀ (Q e : Fin n → ℝ) (v : ℝ),
        (∀ i, 0 < Q i) →
        (∀ i, SSZPaper.InfimumWitness (quarticFunctional p (Q i)) (e i)) →
        SSZPaper.InfimumWitness (quarticFunctional p (∑ i, Q i)) v →
        (∑ i, bindingEnergy p (Q i) (e i)) < bindingEnergy p (∑ i, Q i) v := by
  intro n hn
  induction n with
  | zero => omega
  | succ k ih =>
    intro Q e v hQ he hv
    by_cases hk : k = 1
    · subst hk
      have hsumQ : (∑ i : Fin 2, Q i) = Q 0 + Q 1 := Fin.sum_univ_two Q
      have hsumB : (∑ i : Fin 2, bindingEnergy p (Q i) (e i)) =
          bindingEnergy p (Q 0) (e 0) + bindingEnergy p (Q 1) (e 1) :=
        Fin.sum_univ_two (fun i => bindingEnergy p (Q i) (e i))
      rw [hsumQ] at hv ⊢
      rw [hsumB]
      exact binding_superadditive p (hQ 0) (hQ 1) (he 0) (he 1) hv
    · have hk2 : 2 ≤ k := by omega
      let Q' : Fin k → ℝ := fun i => Q i.castSucc
      let e' : Fin k → ℝ := fun i => e i.castSucc
      have hQ' : ∀ i, 0 < Q' i := fun i => hQ i.castSucc
      have he' : ∀ i, SSZPaper.InfimumWitness (quarticFunctional p (Q' i)) (e' i) :=
        fun i => he i.castSucc
      have hsumQ'_pos : 0 < ∑ i, Q' i := by
        have h0 : 0 < Q' ⟨0, by omega⟩ := hQ' ⟨0, by omega⟩
        exact lt_of_lt_of_le h0
          (Finset.single_le_sum (f := Q') (fun i _ => (hQ' i).le)
            (Finset.mem_univ (⟨0, by omega⟩ : Fin k)))
      obtain ⟨v', hv', _, _⟩ := quartic_strict_binding p hsumQ'_pos
      have ih_res := ih hk2 Q' e' v' hQ' he' hv'
      have hsplitQ : (∑ i : Fin (k + 1), Q i) = (∑ i, Q' i) + Q (Fin.last k) :=
        Fin.sum_univ_castSucc Q
      have hsplitB : (∑ i : Fin (k + 1), bindingEnergy p (Q i) (e i)) =
          (∑ i, bindingEnergy p (Q' i) (e' i)) +
          bindingEnergy p (Q (Fin.last k)) (e (Fin.last k)) :=
        Fin.sum_univ_castSucc (fun i => bindingEnergy p (Q i) (e i))
      rw [hsplitQ] at hv ⊢
      rw [hsplitB]
      have hsup := binding_superadditive p hsumQ'_pos (hQ (Fin.last k)) hv' (he (Fin.last k)) hv
      linarith

/-- Skalierungsungleichung der Bindungsenergie: `t * B(Q) < B(t * Q)` für `t > 1`. -/
theorem binding_scaling_gt (p : Parameters) {Q e t v : ℝ}
    (hQ : 0 < Q) (ht : 1 < t)
    (hi : SSZPaper.InfimumWitness (quarticFunctional p Q) e)
    (hv : SSZPaper.InfimumWitness (quarticFunctional p (t * Q)) v) :
    t * bindingEnergy p Q e < bindingEnergy p (t * Q) v := by
  have hsc := quartic_strict_scaling p hQ ht hi hv
  dsimp [bindingEnergy]
  nlinarith

/-- **F03:** Strikte Monotonie der Bindungsenergie pro Ladungseinheit `B(Q) / Q` für `0 < Q < P`.
Damit ist `B(Q) / Q` im reinen ungesättigten M1-Modell streng wachsend und nicht konstant. -/
theorem binding_per_charge_strict_mono (p : Parameters) {Q P e v : ℝ}
    (hQ : 0 < Q) (hQP : Q < P)
    (hi : SSZPaper.InfimumWitness (quarticFunctional p Q) e)
    (hv : SSZPaper.InfimumWitness (quarticFunctional p P) v) :
    bindingEnergy p Q e / Q < bindingEnergy p P v / P := by
  have hP : 0 < P := lt_trans hQ hQP
  have hdrop := quartic_ratio_drop p hQ hQP hi hv
  have hnum : bindingEnergy p Q e * P < bindingEnergy p P v * Q := by
    dsimp [bindingEnergy]
    nlinarith
  exact (div_lt_div_iff₀ hQ hP).mpr hnum

/-- Korollar zu F03: Zwei verschiedene positive Ladungen können nicht dieselbe
Bindungsenergie pro Ladungseinheit haben (Obstruktion gegen unkorrigierte
Nukleonenzahl-Proportionalität im reinen M1-Modell). -/
theorem binding_per_charge_ne (p : Parameters) {Q P e v : ℝ}
    (hQ : 0 < Q) (hP : 0 < P) (hne : Q ≠ P)
    (hi : SSZPaper.InfimumWitness (quarticFunctional p Q) e)
    (hv : SSZPaper.InfimumWitness (quarticFunctional p P) v) :
    bindingEnergy p Q e / Q ≠ bindingEnergy p P v / P := by
  rcases lt_trichotomy Q P with hlt | heq | hgt
  · exact ne_of_lt (binding_per_charge_strict_mono p hQ hlt hi hv)
  · exact absurd heq hne
  · exact ne_of_gt (binding_per_charge_strict_mono p hP hgt hv hi)

end SSZ.Fusion

#print axioms SSZ.Fusion.binding_positive
#print axioms SSZ.Fusion.binding_superadditive
#print axioms SSZ.Fusion.binding_finite_superadditive
#print axioms SSZ.Fusion.binding_scaling_gt
#print axioms SSZ.Fusion.binding_per_charge_strict_mono
#print axioms SSZ.Fusion.binding_per_charge_ne
