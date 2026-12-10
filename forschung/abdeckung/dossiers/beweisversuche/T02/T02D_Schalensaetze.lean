import SSZAnalyticTargets
import SSZEnergyBridges
import T02C_GewichtetesV

/-! T02 Versuch D: Montage-Saetze, die die noch fehlende Nullenergiefolge
    auf vier skalare Grenzwertaussagen reduzieren:
      - Ladungsterm klein, sobald weightedNorm gross genug ist;
      - Sperre mit unten beschraenktem Lapse (die Folge MUSS tief fallen);
      - obere Schranke fuer die Gesamtenergie aus dem AM-GM-Block von T02C.
    Klassifikation: (a) neuer Teilbeweis; keine dieser Aussagen ist in den
    Typlisten. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory
open scoped BigOperators

namespace T02D
open SSZPaper.Analytic

/-- Der Ladungsterm ist klein, sobald die gewichtete Norm gross genug ist:
    aus Q^2/(4*eps) <= weightedNorm folgt Q^2/(4*weightedNorm) <= eps.
    Das ist das Wachstumsziel fuer weightedNorm in der Nullenergiefolge. -/
theorem charge_term_le_of_norm_ge (Q N eps : ℝ) (hN : 0 < N)
    (heps : 0 < eps) (h : Q^2/(4*eps) ≤ N) : Q^2/(4*N) ≤ eps := by
  have h1 : Q^2 ≤ eps*(4*N) := by
    have h0 : Q^2 ≤ N*(4*eps) :=
      (div_le_iff₀ (show 0 < 4*eps by linarith)).mp h
    nlinarith
  exact (div_le_iff₀ (show 0 < 4*N by linarith)).mpr h1

/-- Subtyp-Variante der Lapse-Sperre: ist der Lapse exp(y) f.ue. mindestens
    d > 0, so liegt das Funktional ueber mstar*d*Q. Eine Nullenergiefolge
    kann daher keinen uniform beschraenkten Lapse haben; sie muss
    exp(y) -> 0 auf grossen Mengen erreichen. -/
theorem gravity_functional_lower_of_lapse (p : Parameters) (d Q : ℝ)
    (hd : 0 < d)
    (u : GravityDomain p) (hl : ∀ᵐ x ∂volume, d ≤ Real.exp ((u.1.2).y x)) :
    mstar p*d*Q ≤ gravityFunctional p Q u := by
  have h1 := gravity_energy_lower_of_lapse p d Q u.1.1 u.1.2 u.2 hd hl
  have h2 : 0 ≤ matterT u.1.1 := matterT_nonnegative u.1.1
  have h3 : 0 ≤ W2 p u.1.2 := W2_nonnegative p u.1.2
  show mstar p*d*Q ≤ gravityEnergy p Q u.1.1 u.1.2
  linarith

/-- Montage-Satz: Fuer jedes t > 0 gilt
    gravityEnergy <= Q^2/(4*weightedNorm) + matterT
      + m^2*(t*weightedNorm + normSq/t) + W2.
    Zusammen mit T02C.weightedNorm_lower_of_lapse (Wachstum von
    weightedNorm) ist damit die Nullenergiefolge auf skalare Grenzwerte
    reduziert: weightedNorm -> unendlich mit t*weightedNorm -> 0,
    normSq/t -> 0, matterT -> 0, W2 -> 0. -/
theorem gravity_energy_le_amgm (p : Parameters) (Q : ℝ) (f : MatterProfile)
    (y : SegmentProfile) (t : ℝ) (ht : 0 < t) (h : GravityAdmissible p f y) :
    gravityEnergy p Q f y ≤ Q^2/(4*weightedNorm f y) + matterT f
      + p.m^2*(t*weightedNorm f y + normSq f/t) + W2 p y := by
  have hv := T02C.weightedV_upper_amgm p f y t ht h
  show Q^2/(4*weightedNorm f y) + matterT f + weightedV p f y + W2 p y ≤
    Q^2/(4*weightedNorm f y) + matterT f + p.m^2*(t*weightedNorm f y + normSq f/t)
      + W2 p y
  linarith

end T02D

#print axioms T02D.charge_term_le_of_norm_ge
#print axioms T02D.gravity_functional_lower_of_lapse
#print axioms T02D.gravity_energy_le_amgm
