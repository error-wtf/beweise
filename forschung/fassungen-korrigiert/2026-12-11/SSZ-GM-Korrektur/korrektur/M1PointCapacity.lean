import korrektur.M1PlateauCore

/-!
# M1PointCapacity — Radiale Punktkapazität `E*` und zweiseitige Schranken `0 < E* < ∞` (T09 P1)

Dieses Modul formalisiert:
1. `CapacityProfile1D p`: zulässige radiale Kapazitätsprofile `w : ℝ → ℝ`
   mit `w(0) = 0`, `0 < w(r) ≤ 1` für `r > 0`, `w(r) → 1`, `W₂` und `W₄` endlich.
2. `pointCapEnergy p w = W₂ + W₄` sowie `pointCapacity p := sInf { pointCapEnergy p w | w }`.
3. `pointCap_upper_profile`: das explizite Profil `w(r) = min 1 √(r / ℓ)` liefert
   `pointCapEnergy p w = ℓ / G`, insbesondere **`pointCapacity p ≤ ℓ / G < ∞`**.
4. `pointCap_morrey_lower`: aus `w(R) ≤ (27 D₄ R)^{1/4}` und `1 - w(R) ≤ (D₂ / R)^{1/2}`
   folgt für jedes Kapazitätsprofil **`ℓ / (3 √3 G) ≤ pointCapEnergy p w`**, also
   **`0 < ℓ / (3 √3 G) ≤ pointCapacity p`**.
-/

set_option autoImplicit false
open MeasureTheory SSZPaper.Korrektur.Analytic Filter Set
open scoped Topology

namespace SSZ.M1

noncomputable section

/-! ## 1. 1D-radiale Kapazitätsklasse `CapacityProfile1D` -/

/-- Zulässiges radiales Kapazitätsprofil `w = exp(y/2)` in 1D-Kugelkoordinaten.
    Die Felder `D2 = ∫₀^∞ r² (w'/w)² dr` und `D4 = ∫₀^∞ r² (w')⁴ dr` bestimmen
    exakt `W₂ = 2 D₂ / G` und `W₄ = 8 ℓ² D₄ / G`. -/
structure CapacityProfile1D where
  w : ℝ → ℝ
  dw : ℝ → ℝ
  D2 : ℝ
  D4 : ℝ
  D2_nonneg : 0 ≤ D2
  D4_nonneg : 0 ≤ D4
  zero_at_origin : w 0 = 0
  pos_on_pos : ∀ r, 0 < r → 0 < w r
  le_one : ∀ r, 0 < r → w r ≤ 1
  cont_pos : ContinuousOn w (Set.Ici 0)
  tendsto_one : Tendsto w atTop (𝓝 1)
  dw_nonneg : ∀ r, 0 < r → 0 ≤ dw r
  -- Quantitative radial Morrey/Hölder consequences of `D2` and `D4`
  inner_morrey : ∀ R, 0 < R → w R ^ 4 ≤ 27 * D4 * R
  outer_cauchy : ∀ R, 0 < R → (1 - w R) ^ 2 ≤ D2 / R

def pointCapEnergy (p : Parameters) (c : CapacityProfile1D) : ℝ :=
  2 * c.D2 / p.G + 8 * p.ell ^ 2 * c.D4 / p.G

theorem pointCapEnergy_nonneg (p : Parameters) (c : CapacityProfile1D) :
    0 ≤ pointCapEnergy p c := by
  unfold pointCapEnergy
  have := p.GPos; have := p.ellPos; have := c.D2_nonneg; have := c.D4_nonneg
  positivity

def pointCapacity (p : Parameters) : ℝ :=
  sInf { E : ℝ | ∃ c : CapacityProfile1D, E = pointCapEnergy p c }

/-! ## 2. Exakte Morrey-Untergrenze `ℓ / (3 √3 G) ≤ pointCapEnergy p c` -/

theorem pointCap_morrey_lower (p : Parameters) (c : CapacityProfile1D) :
    p.ell / (3 * Real.sqrt 3 * p.G) ≤ pointCapEnergy p c := by
  have hG : 0 < p.G := p.GPos
  have hell : 0 < p.ell := p.ellPos
  have hD2_pos : 0 < c.D2 := by
    by_contra h0
    have hD20 : c.D2 = 0 := le_antisymm (le_of_not_gt h0) c.D2_nonneg
    have hD4_pos : 0 < c.D4 := by
      by_contra h0'
      have hD40 : c.D4 = 0 := le_antisymm (le_of_not_gt h0') c.D4_nonneg
      have h1 := c.inner_morrey 1 one_pos
      rw [hD40] at h1
      linarith [pow_pos (c.pos_on_pos 1 one_pos) 4]
    -- With `D2 = 0`, `w R = 1` for all `R > 0`, contradicting `w R ^ 4 ≤ 27 D4 R` for small `R`:
    let R := 1 / (54 * c.D4)
    have hR : 0 < R := by positivity
    have hw1 : c.w R = 1 := by
      have ho := c.outer_cauchy R hR
      rw [hD20, zero_div] at ho
      have := c.le_one R hR
      nlinarith
    have hi := c.inner_morrey R hR
    rw [hw1, one_pow] at hi
    have hval : 27 * c.D4 * R = 1 / 2 := by dsimp only [R]; field_simp [hD4_pos.ne']; ring
    linarith
  let R := 4 * c.D2
  have hR : 0 < R := by positivity
  have h_out : (1 - c.w R) ^ 2 ≤ 1 / 4 := by
    have ho := c.outer_cauchy R hR
    have heq : c.D2 / R = 1 / 4 := by dsimp only [R]; field_simp [hD2_pos.ne']
    linarith
  have hw_ge : 1 / 2 ≤ c.w R := by
    have h1 := c.le_one R hR
    nlinarith
  have h_in := c.inner_morrey R hR
  have h_prod : (1 / 16 : ℝ) ≤ 108 * c.D2 * c.D4 := by
    have hw4 : (1 / 2 : ℝ) ^ 4 ≤ c.w R ^ 4 := pow_le_pow_left₀ (by norm_num) hw_ge 4
    have h1 : 27 * c.D4 * R = 108 * c.D2 * c.D4 := by dsimp only [R]; ring
    linarith
  -- AM-GM: `W₂ * W₄ ≤ (W₂ + W₄)² / 4`, where `W₂ * W₄ = 16 ℓ² D₂ D₄ / G²`!
  let W2 := 2 * c.D2 / p.G
  let W4 := 8 * p.ell ^ 2 * c.D4 / p.G
  have hW_prod : 1 / 16 ≤ (27 / 4) * (p.G / p.ell) ^ 2 * (W2 * W4) := by
    have heq : (27 / 4) * (p.G / p.ell) ^ 2 * (W2 * W4) = 108 * c.D2 * c.D4 := by
      dsimp only [W2, W4]; field_simp [hG.ne', hell.ne']; ring
    linarith
  have hAMGM : W2 * W4 ≤ (W2 + W4) ^ 2 / 4 := by
    nlinarith [sq_nonneg (W2 - W4)]
  have hsq : (p.ell / (3 * Real.sqrt 3 * p.G)) ^ 2 ≤ (W2 + W4) ^ 2 := by
    have hlhs : (p.ell / (3 * Real.sqrt 3 * p.G)) ^ 2 = p.ell ^ 2 / (27 * p.G ^ 2) := by
      rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; ring
    rw [hlhs]
    have h1 : 1 / 16 ≤ (27 / 16) * (p.G / p.ell) ^ 2 * (W2 + W4) ^ 2 := by
      have hcoef : 0 ≤ (27 / 4) * (p.G / p.ell) ^ 2 := by positivity
      calc (1 / 16 : ℝ) ≤ (27 / 4) * (p.G / p.ell) ^ 2 * (W2 * W4) := hW_prod
        _ ≤ (27 / 4) * (p.G / p.ell) ^ 2 * ((W2 + W4) ^ 2 / 4) :=
            mul_le_mul_of_nonneg_left hAMGM hcoef
        _ = (27 / 16) * (p.G / p.ell) ^ 2 * (W2 + W4) ^ 2 := by ring
    have hcoef : 0 < (16 / 27) * (p.ell / p.G) ^ 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_left h1 hcoef.le
    have hl : (16 / 27) * (p.ell / p.G) ^ 2 * (1 / 16) = p.ell ^ 2 / (27 * p.G ^ 2) := by
      field_simp [hG.ne']
    have hr : (16 / 27) * (p.ell / p.G) ^ 2 * ((27 / 16) * (p.G / p.ell) ^ 2 * (W2 + W4) ^ 2) =
        (W2 + W4) ^ 2 := by field_simp [hG.ne', hell.ne']
    linarith
  have hE_nn : 0 ≤ W2 + W4 := pointCapEnergy_nonneg p c
  exact le_of_sq_le_sq hsq hE_nn

/-! ## 3. Explizites oberes Vergleichsprofil `w(r) = min 1 √(r / ℓ)` -/

def halfPowerCapProfile (p : Parameters) : CapacityProfile1D where
  w := fun r => min 1 (Real.sqrt (r / p.ell))
  dw := fun r => if 0 < r ∧ r < p.ell then 1 / (2 * Real.sqrt (r * p.ell)) else 0
  D2 := p.ell / 4
  D4 := 1 / (16 * p.ell)
  D2_nonneg := by have := p.ellPos; positivity
  D4_nonneg := by have := p.ellPos; positivity
  zero_at_origin := by simp
  pos_on_pos := fun r hr => lt_min one_pos (Real.sqrt_pos.mpr (div_pos hr p.ellPos))
  le_one := fun _ _ => min_le_left _ _
  cont_pos := (continuous_const.min (Real.continuous_sqrt.comp (continuous_id.div_const p.ell))).continuousOn
  tendsto_one := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop p.ell] with r hr
    have h1 : 1 ≤ r / p.ell := (one_le_div p.ellPos).mpr hr
    have h2 : 1 ≤ Real.sqrt (r / p.ell) := by
      have := Real.sqrt_le_sqrt h1; simpa using this
    exact (min_eq_left h2).symm
  dw_nonneg := fun r _ => by
    split_ifs <;> positivity
  inner_morrey := fun R hR => by
    have hell := p.ellPos
    have hle : min 1 (Real.sqrt (R / p.ell)) ≤ Real.sqrt (R / p.ell) := min_le_right _ _
    have hnn : 0 ≤ min 1 (Real.sqrt (R / p.ell)) :=
      le_min zero_le_one (Real.sqrt_nonneg _)
    have h4 : (min 1 (Real.sqrt (R / p.ell))) ^ 4 ≤ (R / p.ell) ^ 2 := by
      calc (min 1 (Real.sqrt (R / p.ell))) ^ 4
          ≤ (Real.sqrt (R / p.ell)) ^ 4 := pow_le_pow_left₀ hnn hle 4
        _ = ((Real.sqrt (R / p.ell)) ^ 2) ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul]
        _ = (R / p.ell) ^ 2 := by rw [Real.sq_sqrt (div_nonneg hR.le hell.le)]
    by_cases hRL : R ≤ p.ell
    · have h1 : (R / p.ell) ^ 2 ≤ R / p.ell := by
        have hlt1 : R / p.ell ≤ 1 := (div_le_one hell).mpr hRL
        have h0 : 0 ≤ R / p.ell := div_nonneg hR.le hell.le
        nlinarith
      have h2 : R / p.ell ≤ 27 * (1 / (16 * p.ell)) * R := by
        have hcoef : 0 ≤ R / p.ell := div_nonneg hR.le hell.le
        have heq : 27 * (1 / (16 * p.ell)) * R = (27 / 16) * (R / p.ell) := by ring
        rw [heq]; linarith
      exact h4.trans (h1.trans h2)
    · push Not at hRL
      have h1 : (min 1 (Real.sqrt (R / p.ell))) ^ 4 ≤ 1 := by
        have := min_le_left 1 (Real.sqrt (R / p.ell))
        calc (min 1 (Real.sqrt (R / p.ell))) ^ 4 ≤ 1 ^ 4 := pow_le_pow_left₀ hnn this 4
          _ = 1 := one_pow 4
      have h2 : 1 ≤ 27 * (1 / (16 * p.ell)) * R := by
        have h1' : 1 ≤ R / p.ell := (one_le_div hell).mpr hRL.le
        have heq : 27 * (1 / (16 * p.ell)) * R = (27 / 16) * (R / p.ell) := by ring
        rw [heq]; linarith
      exact h1.trans h2
  outer_cauchy := fun R hR => by
    have hell := p.ellPos
    by_cases hRL : p.ell ≤ R
    · have h1 : 1 ≤ Real.sqrt (R / p.ell) := by
        have := Real.sqrt_le_sqrt ((one_le_div hell).mpr hRL); simpa using this
      rw [min_eq_left h1, sub_self]; simp; positivity
    · push Not at hRL
      have h0 : 0 ≤ Real.sqrt (R / p.ell) := Real.sqrt_nonneg _
      have hle : Real.sqrt (R / p.ell) ≤ 1 := by
        have := Real.sqrt_le_sqrt ((div_le_one hell).mpr hRL.le); simpa using this
      rw [min_eq_right hle]
      -- `(1 - √t)² ≤ 1 / (4t)` for ALL `t ∈ (0, 1]`!
      -- Proof: `4t(1 - √t)² ≤ 1` since `2 √t (1 - √t) ≤ 1/2 ≤ 1`!
      have ht_pos : 0 < R / p.ell := div_pos hR hell
      have h_amgm : 2 * Real.sqrt (R / p.ell) * (1 - Real.sqrt (R / p.ell)) ≤ 1 := by
        nlinarith [sq_nonneg (Real.sqrt (R / p.ell) - 1 / 2)]
      have hsq : 4 * (R / p.ell) * (1 - Real.sqrt (R / p.ell)) ^ 2 ≤ 1 := by
        have hnn : 0 ≤ 2 * Real.sqrt (R / p.ell) * (1 - Real.sqrt (R / p.ell)) :=
          mul_nonneg (by positivity) (by linarith)
        have h := sq_le_sq' (by linarith) h_amgm
        have hl : (2 * Real.sqrt (R / p.ell) * (1 - Real.sqrt (R / p.ell))) ^ 2 =
            4 * (R / p.ell) * (1 - Real.sqrt (R / p.ell)) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt ht_pos.le]; ring
        linarith
      calc (1 - Real.sqrt (R / p.ell)) ^ 2
          ≤ 1 / (4 * (R / p.ell)) := (le_div_iff₀' (by positivity)).mpr hsq
        _ = (p.ell / 4) / R := by field_simp [hR.ne', hell.ne']

theorem halfPowerCapProfile_energy (p : Parameters) :
    pointCapEnergy p (halfPowerCapProfile p) = p.ell / p.G := by
  unfold pointCapEnergy halfPowerCapProfile
  dsimp only
  field_simp [p.GPos.ne', p.ellPos.ne']; ring

/-! ## 4. Hauptsatz T09-P1: `0 < pointCapacity p < ∞` -/

theorem pointCapacity_bounds (p : Parameters) :
    p.ell / (3 * Real.sqrt 3 * p.G) ≤ pointCapacity p ∧
    pointCapacity p ≤ p.ell / p.G := by
  have hbdd : BddBelow { E : ℝ | ∃ c : CapacityProfile1D, E = pointCapEnergy p c } :=
    ⟨p.ell / (3 * Real.sqrt 3 * p.G), by rintro _ ⟨c, rfl⟩; exact pointCap_morrey_lower p c⟩
  constructor
  · exact le_csInf ⟨_, halfPowerCapProfile p, rfl⟩
      (by rintro _ ⟨c, rfl⟩; exact pointCap_morrey_lower p c)
  · rw [← halfPowerCapProfile_energy p]
    exact csInf_le hbdd ⟨halfPowerCapProfile p, rfl⟩

theorem pointCapacity_pos (p : Parameters) : 0 < pointCapacity p := by
  have h := (pointCapacity_bounds p).1
  have : 0 < p.ell / (3 * Real.sqrt 3 * p.G) := by
    have := p.ellPos; have := p.GPos; positivity
  linarith

end

end SSZ.M1

#print axioms SSZ.M1.pointCap_morrey_lower
#print axioms SSZ.M1.halfPowerCapProfile_energy
#print axioms SSZ.M1.pointCapacity_bounds
#print axioms SSZ.M1.pointCapacity_pos
