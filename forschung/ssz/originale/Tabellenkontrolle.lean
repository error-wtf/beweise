import Mathlib

/-! D049 S. 4–5. Vergleich mit Rundung auf die nächste Dezimalzahl.
x = r/rs. Strikte halbe Einheiten schließen Rundungsgleichstände aus.
Die Formeln des Modells werden vorausgesetzt. -/
noncomputable section
namespace SSZ.D049

def factor (x : ℝ) : ℝ := 1 / Real.sqrt (1 - 1/x)

def rowBounds (x z nm : ℝ) : Prop :=
  |factor x - 1 - z| < 0.000005 ∧ |121.567 * factor x - nm| < 0.0005

theorem rowBounds_of_sq {x z w : ℝ} (hx : 1 < x) (hz : 0 ≤ z) (hw : 1 < w)
    (a : (1 + z - 0.000005)^2 < 1 / (1 - 1/x))
    (b : 1 / (1 - 1/x) < (1 + z + 0.000005)^2)
    (d : ((w - 0.0005)/121.567)^2 < 1 / (1 - 1/x))
    (e : 1 / (1 - 1/x) < ((w + 0.0005)/121.567)^2) :
    rowBounds x z w := by
  have h : 0 < 1 - 1/x := sub_pos.mpr ((div_lt_one (by linarith : 0 < x)).mpr hx)
  have f : factor x = Real.sqrt (1 / (1 - 1/x)) := by
    rw [factor, one_div, one_div (1 - 1/x), Real.sqrt_inv]
  rw [rowBounds, f, abs_lt, abs_lt]
  have ha := (Real.lt_sqrt (by linarith : 0 ≤ 1 + z - 0.000005)).mpr a
  have hb := (Real.sqrt_lt (by positivity : 0 ≤ 1 / (1 - 1/x)) (by linarith : 0 ≤ 1 + z + 0.000005)).mpr b
  have hd := (Real.lt_sqrt (by exact div_nonneg (by linarith) (by norm_num) : 0 ≤ (w - 0.0005)/121.567)).mpr d
  have he := (Real.sqrt_lt (by positivity : 0 ≤ 1 / (1 - 1/x)) (by exact div_nonneg (by linarith) (by norm_num) : 0 ≤ (w + 0.0005)/121.567)).mpr e
  have hd' := (div_lt_iff₀ (by norm_num : (0 : ℝ) < 121.567)).mp hd
  have he' := (lt_div_iff₀ (by norm_num : (0 : ℝ) < 121.567)).mp he
  constructor <;> constructor <;> linarith

theorem nearest_rows :
    rowBounds 10 0.05409 128.143 ∧ rowBounds 5 0.11803 135.916 ∧
    rowBounds 3 0.22474 148.889 ∧ rowBounds 2 0.41421 171.922 ∧
    rowBounds 1.5 0.73205 210.560 ∧ rowBounds 1.2 1.44949 297.777 ∧
    rowBounds 1.1 2.31662 403.192 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply rowBounds_of_sq <;> norm_num

theorem printed_z_discrepancies :
    0.000005 < 0.22475 - (factor 3 - 1) ∧
    0.000005 < 2.31663 - (factor 1.1 - 1) := by
  obtain ⟨_, _, a, _, _, _, b⟩ := nearest_rows
  constructor
  · linarith [(abs_lt.mp a.1).2]
  · linarith [(abs_lt.mp b.1).2]

theorem text_wavelengths :
    |121.567 * factor 2 - 172| < 0.5 ∧ |121.567 * factor 1.1 - 403| < 0.5 := by
  obtain ⟨_, _, _, a, _, _, b⟩ := nearest_rows
  rw [abs_lt, abs_lt]
  constructor <;> constructor <;> linarith [abs_lt.mp a.2, abs_lt.mp b.2]

end SSZ.D049
#print axioms SSZ.D049.rowBounds_of_sq
#print axioms SSZ.D049.nearest_rows
#print axioms SSZ.D049.printed_z_discrepancies
#print axioms SSZ.D049.text_wavelengths
