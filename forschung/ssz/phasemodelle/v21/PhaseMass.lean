import Mathlib
/- V21 proof drafts; no kernel replay. -/
namespace SSZV21
 noncomputable def massSq (a b c d : ℝ) : ℝ := (8/3)*(a*b+a*c+a*d+b*c+b*d+c*d)
 theorem contrast_mass (a b c d : ℝ) : massSq a b c d = (a+b+c+d)^2 - ((4/3)*(a*a+b*b+c*c+d*d)-(1/3)*(a+b+c+d)^2) := by unfold massSq; ring
 theorem mass_max_identity (a b c d : ℝ) : (a+b+c+d)^2 - massSq a b c d = (4/3)*((a-(a+b+c+d)/4)^2+(b-(a+b+c+d)/4)^2+(c-(a+b+c+d)/4)^2+(d-(a+b+c+d)/4)^2) := by unfold massSq; ring
 theorem equal_mass (a : ℝ) : massSq a a a a = 16*a^2 := by unfold massSq; ring
 theorem pure_mass (a : ℝ) : massSq a 0 0 0 = 0 := by unfold massSq; ring
 theorem scale_mass (r a b c d : ℝ) : massSq (r*a) (r*b) (r*c) (r*d) = r^2*massSq a b c d := by unfold massSq; ring
 theorem mode_mass (m a b d : ℝ) : massSq (m+a+d) (m+b-d) (m-a+d) (m-b-d) = 16*m^2-(8/3)*(a^2+b^2)-(16/3)*d^2 := by unfold massSq; ring
 theorem mass_nonneg (a b c d : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) : 0 ≤ massSq a b c d := by
   unfold massSq
   positivity
end SSZV21
