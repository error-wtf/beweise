/-
  Operatoraequivalenz via Schur-Komplement-Eliminierung von dphi
  (Task t_d998369f).

  Physikalischer Hintergrund (Reaudit V4, Fortsetzung von ConstraintElim):
    Die reine dphi-Projektion (x, y, z) |-> (x, 0, z) ist KEINE
    Wirkungs-Aequivalenz, solange der dphi-Diagonaleintrag c = K11 nicht
    verschwindet (ConstraintElim.projection_invariant_iff: genau dann
    Aequivalenz, wenn b = c = e = 0; npz: min K11 = 5.63e-03 > 0).
    Die richtige Reduktion ist daher KEINE Projektion, sondern die
    Schur-Komplement-Eliminierung: der stationäre Wert der dphi-Koordinate
    ist y* = -b*x/c, und die auf die uebrigen Koordinaten reduzierte Form
    ist S*x^2 mit dem Schur-Komplement S = a - b^2/c.

  Formalisiert hier der exakte Aequivalenzsatz-Kern (2x2-Block K = [[a,b],[b,c]],
  wie er durch die npz-Blockstruktur K02 = K12 = 0 in jedem Knoten anfaellt):
    1. Vollständige Quadrat-Identität  Q(x,y) = S*x^2 + c*(y + b*x/c)^2
    2. PSD-Aequivalenz                 K ⪰ 0  <=>  S >= 0   (c > 0)
    3. Kern-Aequivalenz                ker K ≅ ker S  via  (x,y) |-> x,
       Rueckdirektion durch y = -b*x/c
    4. Minimum-Charakterisierung       min_y Q(x, y) = S*x^2, angenommen
       genau bei y = -b*x/c
  sowie die 3x3-Blockversion (V-Richtung entkoppelt, f = K22 > 0) und die
  ausdrueckliche Gegenueberstellung: der Schur-Shift y* = -b*x/c unterscheidet
  sich vom projektionierten Punkt y = 0, sobald b*x ≠ 0.

  Numerische Gegenprobe (npz, 2026-10-11, numpy, alle 4100 Knoten):
    K_phys ≡ K_full3, G_phys ≡ G_full3, S_phys ≡ S_full3, M_phys ≡ M_full3
    BITWISE (np.array_equal = True, max|diff| = 0.0 fuer alle vier Operatoren);
    Blockstruktur exakt: max |K02| = max |K12| = 0;
    Kopplung b = K01 ≠ 0 (max 9.0787e+02), c = K11 > 0 (min 5.6285e-03).
    Der als "physical" exportierte Zweig IST der volle 3-DOF-Zweig; eine
    post-hoc-Projektion waere eine unbegruendete zweite Reduktion, die
    Schur-Eliminierung dagegen ist durch die Saetze dieser Datei exakt
    gerechtfertigt.

  Kein sorried Beweis zaehlt als Beweis: kein `sorry` in dieser Datei.
-/
import Mathverify.Sylvester3x3
import Mathverify.ConstraintElim

namespace OperatorEquiv

open Sylvester3x3

/-! ### Der 2x2-Block: quadratische Form und Schur-Komplement -/

/-- Quadratische Form des 2x2-Blocks ⎡a b⎤ / ⎣b c⎦. -/
def q2 (a b c x y : ℝ) : ℝ := a * x * x + 2 * b * x * y + c * y * y

/-- Schur-Komplement des dphi-Diagonaleintrags c im 2x2-Block. -/
noncomputable def schur (a b c : ℝ) : ℝ := a - b * b / c

/-- **Vollständige Quadrat-Identität (Schur-Zerlegung).** Fuer c ≠ 0 ist
    Q(x, y) = S*x^2 + c*(y + b*x/c)^2 mit S = a - b^2/c. -/
theorem q2_schur_decomp (a b c x y : ℝ) (hc : c ≠ 0) :
    q2 a b c x y = schur a b c * x ^ 2 + c * (y + b * x / c) ^ 2 := by
  simp only [q2, schur]
  field_simp
  ring

/-! ### PSD-Aequivalenz -/

/-- **PSD-Aequivalenz:** Fuer c > 0 ist die volle Form nichtnegativ genau
    dann, wenn das Schur-Komplement nichtnegativ ist.
    Hinrichtung durch Einsetzen des stationaeren y* = -b/c, Rueckrichtung
    durch die Zerlegung.  (Das ist der Punkt, an dem die Schur-Eliminierung
    eine AEQUIVALENZ ist: beide Probleme haben denselben Positivitaets-
    Bereich -- im Gegensatz zur Projektion, die die Form veraendert.) -/
theorem psd_iff_schur_nonneg (a b c : ℝ) (hc : 0 < c) :
    (∀ x y, 0 ≤ q2 a b c x y) ↔ 0 ≤ schur a b c := by
  constructor
  · -- Einsetzen von y* = -b/c bei x = 1: Q = a - 2b^2/c + b^2/c = S
    intro h
    have hstat : q2 a b c 1 (-b / c) = schur a b c := by
      simp only [q2, schur]
      field_simp
      ring
    have := h 1 (-b / c)
    rw [hstat] at this
    exact this
  · intro hS x y
    have hd := q2_schur_decomp a b c x y (ne_of_gt hc)
    rw [hd]
    have t1 : 0 ≤ schur a b c * x ^ 2 := mul_nonneg hS (sq_nonneg x)
    have t2 : 0 ≤ c * (y + b * x / c) ^ 2 := by positivity
    linarith

/-! ### Minimum-Charakterisierung -/

/-- Der stationaere Wert: Q(x, y) - S*x^2 = c*(y + b*x/c)^2 ≥ 0, also
    minimiert Q(x, ·) bei festem x die Form mit Minimalwert S*x^2. -/
theorem q2_min (a b c x y : ℝ) (hc : 0 < c) :
    schur a b c * x ^ 2 ≤ q2 a b c x y := by
  rw [q2_schur_decomp a b c x y (ne_of_gt hc)]
  exact le_add_of_nonneg_right (by positivity)

/-- **Minimum-Charakterisierung:** Das Minimum S*x^2 wird GENAU bei
    y = -b*x/c angenommen (c ≠ 0).  Der Minimierer ist der Schur-Shift. -/
theorem q2_min_eq_iff (a b c x y : ℝ) (hc : c ≠ 0) :
    q2 a b c x y = schur a b c * x ^ 2 ↔ y + b * x / c = 0 := by
  have hd : q2 a b c x y - schur a b c * x ^ 2
      = c * (y + b * x / c) ^ 2 := by
    rw [q2_schur_decomp a b c x y hc]
    ring
  constructor
  · intro h0
    have hz : c * (y + b * x / c) ^ 2 = 0 := by
      rw [← hd]
      exact sub_eq_zero.mpr h0
    rcases mul_eq_zero.mp hz with h' | h'
    · exact absurd h' hc
    · exact sq_eq_zero_iff.mp h'
  · intro h0
    have h1 : c * (y + b * x / c) ^ 2 = 0 := by rw [h0]; norm_num
    linarith [hd, h1]

/-! ### Kern-Aequivalenz -/

/-- **Kern-Aequivalenz (2x2):** Fuer c > 0 und S ≥ 0 gilt
    Q(x, y) = 0  <=>  S*x = 0 ∧ y + b*x/c = 0.
    D. h. ker K = { (x, -b*x/c) : x ∈ ker S }: die Eliminierung bildet
    ker K bijektiv auf ker S ab -- Reduktion, nicht Verlust. -/
theorem ker_iff_2x2 (a b c x y : ℝ) (hc : 0 < c) (hS : 0 ≤ a - b * b / c) :
    q2 a b c x y = 0 ↔ (schur a b c * x = 0 ∧ y + b * x / c = 0) := by
  have hd : q2 a b c x y = schur a b c * x ^ 2 + c * (y + b * x / c) ^ 2 :=
    q2_schur_decomp a b c x y (ne_of_gt hc)
  constructor
  · intro h
    have t1 : 0 ≤ schur a b c * x ^ 2 := mul_nonneg hS (sq_nonneg x)
    have t2 : 0 ≤ c * (y + b * x / c) ^ 2 := by positivity
    have e1 : schur a b c * x ^ 2 = 0 := by
      linarith [hd, h, t2]
    have e2 : c * (y + b * x / c) ^ 2 = 0 := by
      linarith [hd, h, t1]
    rcases mul_eq_zero.mp e2 with h' | h'
    · exact absurd h' (ne_of_gt hc)
    · refine ⟨?_, sq_eq_zero_iff.mp h'⟩
      -- schur * x^2 = 0  =>  schur * x = 0
      rcases eq_or_lt_of_le hS with h0 | h0
      · have h0' : schur a b c = 0 := h0.symm
        simp [h0']
      · by_contra hx
        have hx2 : 0 < x ^ 2 := sq_pos_iff.mpr (fun hx0 => hx (by simp [hx0]))
        have hpos : 0 < schur a b c * x ^ 2 := mul_pos h0 hx2
        rw [e1] at hpos
        exact absurd hpos (lt_irrefl 0)
  · rintro ⟨h1, h2⟩
    have p1 : schur a b c * x ^ 2 = 0 := by
      rw [pow_two, ← mul_assoc, h1, zero_mul]
    rw [hd, h2, p1]
    norm_num

/-! ### 3x3-Blockversion (npz-Struktur: V-Richtung exakt entkoppelt) -/

/-- Die npz-Knotenmatrizen haben die exakte Blockstruktur K02 = K12 = 0:
    die V-Richtung (z) ist entkoppelt, und die dphi-Eliminierung wirkt nur
    auf den (psi, dphi)-Block. -/
theorem q3_block_split (a b c f x y z : ℝ) :
    q3 a b c 0 0 f x y z = q2 a b c x y + f * z ^ 2 := by
  simp only [q3, q2]
  ring

/-- Schur-Zerlegung der vollen 3x3-Blockform. -/
theorem q3_schur_decomp (a b c f x y z : ℝ) (hc : c ≠ 0) :
    q3 a b c 0 0 f x y z
      = schur a b c * x ^ 2 + c * (y + b * x / c) ^ 2 + f * z ^ 2 := by
  rw [q3_block_split, q2_schur_decomp a b c x y hc]

/-- **PSD-Aequivalenz (3x3-Block):** Fuer c > 0 ist die volle Form
    nichtnegativ genau dann, wenn Schur-Komplement und f nichtnegativ sind.
    Beide Probleme (unreduziert/reduziert) haben denselben Positivitaetsbereich. -/
theorem psd_iff_reduced (a b c f : ℝ) (hc : 0 < c) :
    (∀ x y z, 0 ≤ q3 a b c 0 0 f x y z)
      ↔ (0 ≤ a - b * b / c ∧ 0 ≤ f) := by
  constructor
  · intro h
    have hstat : q3 a b c 0 0 f 1 (-b / c) 0 = a - b * b / c := by
      simp only [q3]
      field_simp
      ring
    have h1 := h 1 (-b / c) 0
    have h2 := h 0 0 1
    rw [hstat] at h1
    simp only [q3] at h2
    norm_num at h2
    exact ⟨h1, by linarith⟩
  · rintro ⟨hS, hf⟩ x y z
    have hd := q3_schur_decomp a b c f x y z (ne_of_gt hc)
    rw [hd]
    have t1 : 0 ≤ schur a b c * x ^ 2 := mul_nonneg hS (sq_nonneg x)
    have t2 : 0 ≤ c * (y + b * x / c) ^ 2 := by positivity
    have t3 : 0 ≤ f * z ^ 2 := mul_nonneg hf (sq_nonneg z)
    linarith

/-- **Kern-Aequivalenz (3x3-Block):** Fuer c > 0, f > 0 und S ≥ 0 gilt
    Q = 0  <=>  S*x = 0 ∧ y = -b*x/c ∧ z = 0.  Der Kern des unreduzierten
    Problems ist genau das Urbild des Kerns des reduzierten Problems unter
    der Eliminierung -- strukturell dieselbe Aussage wie im 2x2-Fall,
    erweitert um die entkoppelte V-Richtung. -/
theorem ker_iff_block (a b c f x y z : ℝ) (hc : 0 < c) (hf : 0 < f)
    (hS : 0 ≤ a - b * b / c) :
    q3 a b c 0 0 f x y z = 0
      ↔ (schur a b c * x = 0 ∧ y + b * x / c = 0 ∧ z = 0) := by
  have hd : q3 a b c 0 0 f x y z
      = schur a b c * x ^ 2 + c * (y + b * x / c) ^ 2 + f * z ^ 2 :=
    q3_schur_decomp a b c f x y z (ne_of_gt hc)
  constructor
  · intro h
    have t1 : 0 ≤ schur a b c * x ^ 2 := mul_nonneg hS (sq_nonneg x)
    have t2 : 0 ≤ c * (y + b * x / c) ^ 2 := by positivity
    have t3 : 0 ≤ f * z ^ 2 := by positivity
    have e1 : schur a b c * x ^ 2 = 0 := by
      linarith [hd, h, t2, t3]
    have e2 : c * (y + b * x / c) ^ 2 = 0 := by
      linarith [hd, h, t1, t3]
    have e3 : f * z ^ 2 = 0 := by
      linarith [hd, h, t1, t2]
    -- z = 0
    rcases mul_eq_zero.mp e3 with hz | hz
    · exact absurd hz (ne_of_gt hf)
    · have z0 : z = 0 := sq_eq_zero_iff.mp hz
      -- y + b*x/c = 0
      rcases mul_eq_zero.mp e2 with hc' | hc'
      · exact absurd hc' (ne_of_gt hc)
      · have w0 : y + b * x / c = 0 := sq_eq_zero_iff.mp hc'
        refine ⟨?_, w0, z0⟩
        -- schur * x = 0 aus schur * x^2 = 0
        rcases eq_or_lt_of_le hS with h0 | h0
        · have h0' : schur a b c = 0 := h0.symm
          simp [h0']
        · by_contra hx
          have hx2 : 0 < x ^ 2 := sq_pos_iff.mpr (fun hx0 => hx (by simp [hx0]))
          have hpos : 0 < schur a b c * x ^ 2 := mul_pos h0 hx2
          rw [e1] at hpos
          exact absurd hpos (lt_irrefl 0)
  · rintro ⟨h1, h2, h3⟩
    have p1 : schur a b c * x ^ 2 = 0 := by
      rw [pow_two, ← mul_assoc, h1, zero_mul]
    rw [hd, h2, h3, p1]
    norm_num

/-! ### Ausdrueckliche Gegenueberstellung: Schur-Shift ≠ Projektion -/

/-- Die Schur-Eliminierung ist KEINE Projektion: der Minimierer
    y* = -b*x/c ist vom projektionierten Punkt y = 0 verschieden, sobald
    b*x ≠ 0.  (Numerisch: b = K01 mit max 9.08e+02 ≠ 0 -- die Projektion
    traefe nie den Minimierer.) -/
theorem schur_shift_differs_from_projection (a b c x : ℝ) (hc : 0 < c)
    (hbx : b * x ≠ 0) :
    q2 a b c x (-b * x / c) ≠ q2 a b c x 0 := by
  intro h
  have hstat : q2 a b c x (-b * x / c) = a * x ^ 2 - b ^ 2 * x ^ 2 / c := by
    simp only [q2]
    field_simp
    ring
  rw [hstat] at h
  simp only [q2] at h
  have hzero : b ^ 2 * x ^ 2 / c = 0 := by linarith
  have hsq : (b * x) ^ 2 = 0 := by
    have h1 : b ^ 2 * x ^ 2 = (b * x) ^ 2 := by ring
    have h2 : b ^ 2 * x ^ 2 / c * c = b ^ 2 * x ^ 2 := by field_simp
    rw [← h2, hzero, zero_mul] at h1
    exact h1.symm
  exact hbx (sq_eq_zero_iff.mp hsq)

/-- Und umgekehrt bleibt der negative Fall aus ConstraintElim bestehen: fuer
    c > 0 ist die reine Projektion keine Wirkungs-Aequivalenz.  Die beiden
    Saetze zusammen (dieses + `ConstraintElim.projection_invariant_iff`)
    liefern: Eliminierung von dphi nur via Schur, nie via Projektion. -/
theorem projection_still_fails (a b c d e f : ℝ) (hc : 0 < c) :
    ¬ (∀ x y z, q3 a b c d e f x y z = q3 a b c d e f x 0 z) :=
  ConstraintElim.nonzero_dphi_diag_blocks_projection a b c d e f (ne_of_gt hc)

end OperatorEquiv
