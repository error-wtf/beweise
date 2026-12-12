import SSZPaperAll

/-! T03 Beweisversuch 8 (Kategorie a, neue Teilbeweise):
    Zeugen-Schranken fuer das Cap-Funktional OHNE Nichtleerheitsannahme
    und die weiche Konjunktionsstruktur des Ziels.

    Bewiesen:
      1. `cap_infimum_at_least`     : jeder Infimumszeugen erfuellt
           mstar p * exp(-cap) * Q <= e  (die Ziel-Konjunktion K2, ohne
           Nonempty - `capped_infimum_lower` braucht sie, dieser Satz nicht);
      2. `cap_infimum_pos`          : fuer Q > 0 ist jeder Zeuge positiv;
      3. `cap_witness_nonempty`     : K1 des Ziels ERZWINGT die Nichtleerheit
           der Cap-Domaene (das Ziel ist nicht vakuum-wahr);
      4. `cap_binding_of_witness_lt`: e < m*Q genau dann, wenn ein strikt
           bindendes Profil existiert (Umkehrung der Bruecke aus
           `Bruecken.cap_infimum_lt_mQ_of_binding`);
      5. `cap_energy_Q_diff`        : exakte Differenz in der Ladung;
      6. `cap_functional_convex_in_Q`: Konvexitaet in der Ladung.

    Kein axiom, kein sorry, keine Zusatzvoraussetzungen in den Aussagen. -/

set_option autoImplicit false

noncomputable section

namespace T03Zeugen

open MeasureTheory
open SSZPaper.Analytic

/-- Jeder Infimumszeugen des Cap-Funktional liegt ueber der unteren
    Koerzivitaetsschranke - ganz ohne Nichtleerheitsannahme. -/
theorem cap_infimum_at_least (p : Parameters) (cap Q e : ℝ)
    (hi : SSZPaper.InfimumWitness (capFunctional p cap Q) e) :
    mstar p * Real.exp (-cap) * Q ≤ e := by
  refine le_of_forall_pos_le_add (fun eps heps => ?_)
  obtain ⟨u, hu⟩ := hi.2 eps heps
  have hlow := capped_functional_lower p cap Q u
  have hT := matterT_nonnegative u.1.1
  have hW := W2_nonnegative p u.1.2
  linarith

/-- Fuer positive Ladung ist jeder Infimumszeugen positiv. -/
theorem cap_infimum_pos (p : Parameters) (cap Q e : ℝ) (hQ : 0 < Q)
    (hi : SSZPaper.InfimumWitness (capFunctional p cap Q) e) : 0 < e := by
  have h1 := cap_infimum_at_least p cap Q e hi
  have h2 : 0 < mstar p * Real.exp (-cap) * Q :=
    mul_pos (mul_pos (mstar_positive p) (Real.exp_pos _)) hQ
  linarith

/-- K1 des Ziels erzwingt die Nichtleerheit der Cap-Domaene: das Ziel ist
    nicht vakuum-wahr. -/
theorem cap_witness_nonempty (p : Parameters) (cap Q e : ℝ)
    (hi : SSZPaper.InfimumWitness (capFunctional p cap Q) e) :
    Nonempty (CapDomain p cap) := by
  obtain ⟨u, _⟩ := hi.2 1 one_pos
  exact ⟨u⟩

/-- Ein Zeuge unterhalb von m*Q liefert ein strikt bindendes Profil
    (Umkehrung von `T03Bruecken.cap_infimum_lt_mQ_of_binding`). -/
theorem cap_binding_of_witness_lt (p : Parameters) (cap Q e : ℝ)
    (hi : SSZPaper.InfimumWitness (capFunctional p cap Q) e)
    (hlt : e < p.m * Q) :
    ∃ u : CapDomain p cap, capFunctional p cap Q u < p.m * Q := by
  have heps : 0 < (p.m * Q - e) / 2 := by linarith
  obtain ⟨u, hu⟩ := hi.2 ((p.m * Q - e) / 2) heps
  exact ⟨u, by linarith⟩

/-- Exakte Differenz des Cap-Funktionals in der Ladung bei festem u. -/
theorem cap_energy_Q_diff (p : Parameters) (cap Q1 Q2 : ℝ) (u : CapDomain p cap) :
    capFunctional p cap Q2 u - capFunctional p cap Q1 u
      = (Q2 ^ 2 - Q1 ^ 2) / (4 * weightedNorm u.1.1 u.1.2) := by
  unfold capFunctional gravityEnergy
  ring

/-- Konvexitaet des Cap-Funktionals in der Ladung bei festem u. -/
theorem cap_functional_convex_in_Q (p : Parameters) (cap : ℝ) (u : CapDomain p cap)
    (Q1 Q2 t : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    capFunctional p cap (t * Q1 + (1 - t) * Q2) u
      ≤ t * capFunctional p cap Q1 u + (1 - t) * capFunctional p cap Q2 u := by
  have hJ : 0 < weightedNorm u.1.1 u.1.2 := u.2.1.2.1
  have h4 : 0 < 4 * weightedNorm u.1.1 u.1.2 := by linarith
  have hq : (t * Q1 + (1 - t) * Q2) ^ 2 ≤ t * Q1 ^ 2 + (1 - t) * Q2 ^ 2 := by
    have h1 : 0 ≤ t * (1 - t) := mul_nonneg ht (by linarith)
    have h2 : 0 ≤ (Q1 - Q2) ^ 2 := sq_nonneg _
    nlinarith [mul_nonneg h1 h2]
  have hb : 0 ≤ t * Q1 ^ 2 + (1 - t) * Q2 ^ 2 :=
    add_nonneg (mul_nonneg ht (sq_nonneg Q1)) (mul_nonneg (by linarith) (sq_nonneg Q2))
  have hstep : (t * Q1 + (1 - t) * Q2) ^ 2 / (4 * weightedNorm u.1.1 u.1.2)
      ≤ (t * Q1 ^ 2 + (1 - t) * Q2 ^ 2) / (4 * weightedNorm u.1.1 u.1.2) := by
    rw [div_le_div_iff₀ h4 h4]
    exact mul_le_mul_of_nonneg_right hq (le_of_lt h4)
  have hsplit : (t * Q1 ^ 2 + (1 - t) * Q2 ^ 2) / (4 * weightedNorm u.1.1 u.1.2)
      = t * (Q1 ^ 2 / (4 * weightedNorm u.1.1 u.1.2))
        + (1 - t) * (Q2 ^ 2 / (4 * weightedNorm u.1.1 u.1.2)) := by
    field_simp
  unfold capFunctional gravityEnergy
  linarith [hstep, hsplit]

end T03Zeugen

#print axioms T03Zeugen.cap_infimum_at_least
#print axioms T03Zeugen.cap_infimum_pos
#print axioms T03Zeugen.cap_witness_nonempty
#print axioms T03Zeugen.cap_binding_of_witness_lt
#print axioms T03Zeugen.cap_energy_Q_diff
#print axioms T03Zeugen.cap_functional_convex_in_Q
