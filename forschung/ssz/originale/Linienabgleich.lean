import Mathlib
noncomputable section
namespace SSZ.D052

/-- Input wavelength a, targeted wavelength b (metres), input frequency f (Hz). -/
def segments (n a b : ℝ) := n*b/a
def shifted (n f a b : ℝ) := f*(n/segments n a b)

theorem cancellation {n a b : ℝ} (hn : 0 < n) (ha : 0 < a) (hb : 0 < b) (f : ℝ) :
    0 < segments n a b ∧ shifted n f a b = f*a/b := by
  unfold shifted segments
  exact ⟨by positivity,by field_simp⟩

theorem residual {n a b : ℝ} (hn : 0 < n) (ha : 0 < a) (hb : 0 < b) (f c : ℝ) :
    shifted n f a b - c/b = (f*a-c)/b := by
  rw [(cancellation hn ha hb f).2,sub_div]

theorem exact_iff {n a b r : ℝ} (hn : 0 < n) (ha : 0 < a) (hb : 0 < b)
    (hr : 0 < r) (f : ℝ) : shifted n f a b = r ↔ b = f*a/r := by
  rw [(cancellation hn ha hb f).2,div_eq_iff hb.ne',eq_div_iff hr.ne']
  constructor <;> intro h <;> linarith

def fUV : ℝ := 3290000000000000
def uv : ℝ := 91/1000000000
def radio : ℝ := 21/100

theorem printed_data :
    segments 4 uv radio = 120000000/13 ∧ shifted 4 fUV uv radio = 4277000000/3 ∧
    fUV*uv = 299390000 ∧ fUV*uv < 299792458 := by
  norm_num [shifted,segments,uv,radio,fUV]

theorem discrepancy {r : ℝ} (hl : 1420405750 ≤ r) (hu : r ≤ 1420405753) :
    shifted 4 fUV uv radio ≠ r ∧
    37/10000 < (shifted 4 fUV uv radio - r)/r ∧
    (shifted 4 fUV uv radio - r)/r < 38/10000 := by
  rw [printed_data.2.1]
  have hr : 0 < r := by linarith
  rw [lt_div_iff₀ hr,div_lt_iff₀ hr]
  exact ⟨by linarith, by linarith, by linarith⟩

theorem compatible_rounding {r : ℝ} (hl : 1420405750 ≤ r) (hu : r ≤ 1420405753) :
    ∃! b : ℝ, 205/1000 < b ∧ b < 215/1000 ∧ shifted 4 fUV uv b = r := by
  have hr : 0 < r := by linarith
  have ha : 0 < uv := by norm_num [uv]
  have lo : 205/1000 < fUV*uv/r := by rw [lt_div_iff₀ hr,printed_data.2.2.1]; linarith
  have hi : fUV*uv/r < 215/1000 := by rw [div_lt_iff₀ hr,printed_data.2.2.1]; linarith
  refine ⟨fUV*uv/r, ⟨lo,hi,(exact_iff (by norm_num) ha (by linarith) hr fUV).mpr rfl⟩, ?_⟩
  rintro b ⟨hb,_,he⟩
  exact (exact_iff (by norm_num) ha (by linarith) hr fUV).mp he

end SSZ.D052
#print axioms SSZ.D052.cancellation
#print axioms SSZ.D052.residual
#print axioms SSZ.D052.exact_iff
#print axioms SSZ.D052.printed_data
#print axioms SSZ.D052.discrepancy
#print axioms SSZ.D052.compatible_rounding
