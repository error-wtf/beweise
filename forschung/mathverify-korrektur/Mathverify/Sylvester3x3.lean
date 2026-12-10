/-
  Sylvester-Kriterium für symmetrische 3x3-Matrizen (Det-Kofaktoren / führende
  Hauptminoren), via zweifacher quadratischer Ergänzung.

  Kopplung an das numerische Zertifikat (Task t_d998369f, Priorität 3):
    Quelle: /home/error/physics/clones/SSZ_FULL_CLOSURE/data/generated/spectral/
            V4_PHYSICAL_RESONANCE_EXPORT_V2_3DOF.npz
            (sha256 ff2087354a78826a021a4ffe0c6d18f066a8d666fe7af8166cd29eebdc8b1b90,
             laut V4_PHYSICAL_RESONANCE_EXPORT_V2_3DOF.json)
    Unabhängige numerische Verifikation 2026-10-11 (numpy.linalg.eigvalsh, alle 4100
    Knoten, Symmetrisierung mit max-Abweichung 1.9e-08):
      D1 = K00 > 0            (min 2.105e-04)
      D2 = K00*K11 - K01^2 > 0 (min 7.875e-07, relativiert min 0.641)
      D3 = det K > 0          (min 3.311e-12)
      -> kleinster Eigenwert 4.204268e-06 > 0 auf allen Knoten;
      Blockstruktur: max |K02| = max |K12| = 0 exakt.
    D. h. fuer jede Knotenmatrix gilt die Voraussetzung von `sylvester_3x3`, also
    ist jede Knotenmatrix positiv definit -- die Lean-Aussage ist die Bruecke vom
    numerischen Minoren-Zertifikat zur positiven Definitheit.

  Kein sorried Beweis zaehlt als Beweis: diese Datei ist maschinell geprueft,
  kein `sorry`.
-/
import Mathlib
import Mathverify.SSZKineticPos

namespace Sylvester3x3

/-- Determinante der symmetrischen 3x3-Matrix
    ⎡ a b d ⎤
    ⎢ b c e ⎥
    ⎣ d e f ⎦ -/
def det3 (a b c d e f : ℝ) : ℝ :=
  a * (c * f - e * e) - b * (b * f - e * d) + d * (b * e - c * d)

/-- Quadratische Form derselben Matrix. -/
def q3 (a b c d e f x y z : ℝ) : ℝ :=
  a * x * x + 2 * b * x * y + c * y * y + 2 * d * x * z + 2 * e * y * z + f * z * z

/-- Zweifache quadratische Ergaenzung (Cholesky-Form):
    Q = a*u^2 + ((ac-b^2)/a)*v^2 + (D3/(ac-b^2))*z^2
    mit u = x + (b*y + d*z)/a, v = y + ((ae-bd)/(ac-b^2))*z. -/
theorem q3_decomp (a b c d e f x y z : ℝ) (ha : a ≠ 0) (hp : a * c - b * b ≠ 0) :
    q3 a b c d e f x y z
      = a * (x + (b * y + d * z) / a) ^ 2
        + ((a * c - b * b) / a)
          * (y + (a * e - b * d) / (a * c - b * b) * z) ^ 2
        + det3 a b c d e f / (a * c - b * b) * z ^ 2 := by
  simp only [q3, det3]
  have e1 : x + (b * y + d * z) / a = (a * x + b * y + d * z) / a := by
    field_simp; ring
  have e2 : y + (a * e - b * d) / (a * c - b * b) * z
      = ((a * c - b * b) * y + (a * e - b * d) * z) / (a * c - b * b) := by
    have hp2 : a * c - b ^ 2 ≠ 0 := by rw [pow_two]; exact hp
    field_simp [hp2]
  rw [e1, e2, div_pow, div_pow]
  have hp2 : a * c - b ^ 2 ≠ 0 := by rw [pow_two]; exact hp
  refine mul_right_cancel₀
    (b := a ^ 2 * (a * c - b * b) ^ 2)
    (mul_ne_zero (pow_ne_zero 2 ha) (pow_ne_zero 2 hp)) ?_
  field_simp [hp2]
  ring

/-- **Sylvester-Kriterium fuer symmetrische 3x3-Matrizen.** Sind die drei
    fuehrenden Hauptminoren positiv (D1 = a > 0, D2 = ac - b^2 > 0,
    D3 = det3 > 0), so ist die quadratische Form positiv auf jedem
    von Null verschiedenen Vektor. -/
theorem sylvester_3x3 (a b c d e f x y z : ℝ)
    (ha : 0 < a) (hd2 : 0 < a * c - b * b) (hd3 : 0 < det3 a b c d e f)
    (hne : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) :
    0 < q3 a b c d e f x y z := by
  have key := q3_decomp a b c d e f x y z (ne_of_gt ha) (ne_of_gt hd2)
  rw [key]
  have h1 : 0 ≤ a * (x + (b * y + d * z) / a) ^ 2 := by positivity
  have h2 : 0 ≤ ((a * c - b * b) / a)
      * (y + (a * e - b * d) / (a * c - b * b) * z) ^ 2 := by positivity
  by_cases hz : z = 0
  · -- Fall z = 0: dritter Summand verschwindet; die ersten beiden muessen
    -- einzigen Null sein, was x = y = 0 erzwingt -- Widerspruch zu `hne`.
    subst hz
    by_contra hcon
    push Not at hcon
    have e1 : a * (x + (b * y + d * 0) / a) ^ 2 = 0 := by linarith
    have e2 : ((a * c - b * b) / a)
        * (y + (a * e - b * d) / (a * c - b * b) * 0) ^ 2 = 0 := by linarith
    -- y = 0
    have s2 : (y + (a * e - b * d) / (a * c - b * b) * 0) ^ 2 = 0 := by
      by_contra hne2
      have hp2 : 0 < ((a * c - b * b) / a)
          * (y + (a * e - b * d) / (a * c - b * b) * 0) ^ 2 := by positivity
      linarith
    have y0 : y = 0 := by
      simpa using sq_eq_zero_iff.mp s2
    -- x = 0
    have s1 : (x + (b * y + d * 0) / a) ^ 2 = 0 := by
      by_contra hne1
      have hp1 : 0 < a * (x + (b * y + d * 0) / a) ^ 2 := by positivity
      linarith
    have u0 : x + (b * y + d * 0) / a = 0 := sq_eq_zero_iff.mp s1
    rw [y0] at u0
    have x0 : x = 0 := by simpa using u0
    rcases hne with h | h | h
    · exact absurd x0 h
    · exact absurd y0 h
    · exact absurd rfl h
  · -- Fall z ≠ 0: dritter Summand bereits strikt positiv.
    have h3 : 0 < det3 a b c d e f / (a * c - b * b) * z ^ 2 := by
      apply mul_pos _ (by positivity : 0 < z ^ 2)
      positivity
    linarith

/-- Blockspezialfall (K02 = K12 = 0, wie im npz-Zertifikat exakt erfuellt):
    die Determinante spaltet als D3 = (ac - b^2) * f. -/
theorem det3_block (a b c f : ℝ) : det3 a b c 0 0 f = (a * c - b * b) * f := by
  simp [det3]; ring

/-- Blockdiagonale positiv definit aus 2x2-Sylvester plus f > 0 -- direkte
    Form des numerischen Zertifikats der SSZ-Kinetik K_phys. -/
theorem sylvester_3x3_block (a b c f x y z : ℝ)
    (ha : 0 < a) (hd2 : 0 < a * c - b * b) (hf : 0 < f)
    (hne : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) :
    0 < q3 a b c 0 0 f x y z := by
  have hd3 : 0 < det3 a b c 0 0 f := by
    rw [det3_block]; nlinarith
  exact sylvester_3x3 a b c 0 0 f x y z ha hd2 hd3 hne

end Sylvester3x3
