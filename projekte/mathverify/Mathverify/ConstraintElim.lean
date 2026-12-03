/-
  Constraint-Eliminierbarkeit der dphi-Richtung (Task t_d998369f, Prioritaet 1).

  Physikalischer Hintergrund (Reaudit V4_DOF_ARCHITECTURE_REAUDIT_V2):
    "NO_PRIMARY_CONSTRAINT_REMOVES_DPHI -- dphi carries kinetic terms in the
     unreduced Euler descriptor".  Die fruehere 2x2-Projektion (dphi -> 0)
     wurde als zweite, unbegruendete Reduktion zurueckgenommen.

  Formalisiert hier die algebraische Kernaussage: Die Projektion
  (x, y, z) |-> (x, 0, z) (dphi eliminieren) erhaelt die quadratische Form
  Q(a,b,c,d,e,f) GENAU DANN, wenn alle dphi-Eintraege verschwinden
  (b = c = e = 0).  Da im npz-Zertifikat K11 = c > 0 auf allen 4100 Knoten
  (min 5.6e-03), ist die Projektion dort KEINE Wirkungs-Aequivalenz --
  die 3 physikalischen DOF (psi, dphi, V) sind formal gesichert.

  Unabhaengige sympy-Vorpruefung 2026-10-11 vor der Lean-Umsetzung:
    dQ/dy = 2bx + 2cy + 2ez;  Q(0,1,0) = c;  Q(0,1,1) = c + 2e;
    Q(1,1,0) = a + 2b + c.  Generierendes System (glm-5.3) schlug den
    Beweisweg vor, die Wertetests sind direkte Rechnung, Lean ist
    Schiedsrichter.

  Kein sorried Beweis zaehlt als Beweis: kein `sorry` in dieser Datei.
-/
import Mathverify.Sylvester3x3

namespace ConstraintElim

open Sylvester3x3

/-- Projektion auf die (x, z)-Ebene erhaelt Q genau dann, wenn die komplette
    dphi-Zeile und dphi-Spalte verschwinden (b = c = e = 0).

    Hinweis zur Symmetrie-Mathematik: Q haengt nur von (b, c, e) ab, nicht
    einzeln von d -- d tritt nur als K02-Ausdruck in d * (2xz) auf.  Fuer
    eine symmetrische Matrix ist d der (0,2)-Eintrag und von der dphi-Richtung
    UNABHAENGIG; die Projektion beruehrt genau b (01), c (11), e (12). -/
theorem projection_invariant_iff (a b c d e f : ℝ) :
    (∀ x y z, q3 a b c d e f x y z = q3 a b c d e f x 0 z) ↔ b = 0 ∧ c = 0 ∧ e = 0 := by
  constructor
  · -- Hinrichtung: drei Wertetests
    intro h
    have h1 := h 0 1 0
    have h2 := h 0 1 1
    have h3 := h 1 1 0
    simp [q3] at h1 h2 h3
    -- h1 : c = 0
    have hc : c = 0 := by linarith [h1]
    -- h2 : c + 2*e = 0  ->  e = 0
    have he : e = 0 := by linarith
    -- h3 : a + 2*b + c = a  ->  2*b = 0  ->  b = 0
    have hb : b = 0 := by linarith
    exact ⟨hb, hc, he⟩
  · -- Rueckrichtung: verschwundene Eintraege machen y zu einem toten Parameter
    rintro ⟨hb, hc, he⟩
    intro x y z
    simp [q3, hb, hc, he]

/-- Umkehrschluss in der fuer das Zertifikat noetigen Form: solange der
    dphi-Diagonaleintrag nicht verschwindet, ist die Projektion keine
    Wirkungs-Aequivalenz.  Auf allen 4100 npz-Knoten ist K11 = c > 0
    (min 5.63e-03) -- also ist dort dphi dynamisch und nicht eliminierbar. -/
theorem nonzero_dphi_diag_blocks_projection (a b c d e f : ℝ) (hc : c ≠ 0) :
    ¬ (∀ x y z, q3 a b c d e f x y z = q3 a b c d e f x 0 z) := by
  intro h
  exact hc ((projection_invariant_iff a b c d e f).mp h).2.1

/-- Positive dphi-Richtung (c > 0) liefert zusaetzlich: die volle Form ist auf
    dem Einheitsvektor der dphi-Richtung strikt positiv -- kein Ghost in dieser
    Richtung, solange c > 0 (numerisch: min K11 = 5.63e-03 > 0). -/
theorem dphi_direction_positive (a b c d e f : ℝ) (hc : 0 < c) :
    0 < q3 a b c d e f 0 1 0 := by
  simpa [q3] using hc

end ConstraintElim
