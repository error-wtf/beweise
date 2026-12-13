import CarmenCore.SpiralRelativity

set_option autoImplicit false

namespace CarmenCore

open Real

/-! ## OriginalCorrections — korrigierte Identitäten aus den Originalarbeiten

    Carmen Casu / Lino Casu, SSZ-Originalarbeiten. Audit Charge 1 (13.12.2026) hatte in
    Flag F1 die Paper-Ableitung `2ϕ = 2·¼·2π = π` (D035 S.1) falsch charakterisiert
    ("setzt ϕ=π/4 voraus"). Tatsächlich setzt die Rechnung ϕ = π/2 voraus. Das ist eine
    **Vermischung von Wachstumsfaktor und Winkel**: ϕ = 1.618… ist der goldene Schnitt
    (Wachstumsfaktor), π/2 = 1.5708… ist der Vierteldrehungswinkel im Bogenmaß.

    Dieses Modul hält die korrekten geometrischen Identitäten und die Widerlegung der
    unzulässigen Gleichsetzungen, damit die tragfähigen Bestandteile der Theorie von der
    fehlerhaften Konstanten-Identifikation getrennt werden können. -/

/-- **Korrekte Identität**: Der Vierteldrehungswinkel θ_q = π/2 erfüllt 2θ_q = π.
    Das ist die geometrisch korrekte Aussage hinter der Paper-Formel "2ϕ = π"; sie betrifft
    den **Winkel**, nicht den goldenen Schnitt. -/
theorem quarter_turn_double (θq : ℝ) (h : θq = π/2) : 2*θq = π := by
  rw [h]; ring

/-- **Widerlegung**: Die Gleichsetzung des goldenen Schnitts mit dem Vierteldrehungswinkel,
    ϕ = π/2, ist falsch. ϕ = (1+√5)/2 ≈ 1.618, π/2 ≈ 1.571. -/
theorem golden_ne_half_pi : golden ≠ π/2 := by
  intro h
  have hp : Real.pi < 2*golden := pi_lt_two_golden
  have hg : golden = π/2 := h
  rw [hg] at hp
  linarith [Real.pi_pos]

/-- **Widerlegung**: 2ϕ = π ist falsch; es gilt strikt π < 2ϕ (bereits als
    `pi_lt_two_golden` formalisiert). Die Paper-Ableitung vermischt Wachstumsfaktor ϕ
    mit dem Winkel π/2. -/
theorem two_golden_ne_pi : 2*golden ≠ π := by
  intro h
  have hp : Real.pi < 2*golden := pi_lt_two_golden
  linarith

/-- **Korrekte Identität** (D048 S.7): π = 5·arccos(ϕ/2). Es gilt cos(π/5) = ϕ/2 exakt
    (Standard-Identität des regelmäßigen Fünfecks; in Mathlib als `cos_pi_div_five` bewiesen). -/
theorem cos_pi_fifth : Real.cos (π/5) = golden/2 := by
  -- Mathlib: cos(π/5) = (1+√5)/4  (Analysis/SpecialFunctions/Trigonometric/Basic.lean)
  -- CarmenCore: golden = (1+√5)/2, also golden/2 = (1+√5)/4
  rw [Real.cos_pi_div_five]
  unfold golden
  ring

/-- **Korrekte Identität** (D048 S.7): π = 5·arccos(ϕ/2). -/
theorem pi_eq_five_arccos_golden_half :
    π = 5 * Real.arccos (golden/2) := by
  have h : Real.cos (π/5) = golden/2 := cos_pi_fifth
  have h0 : 0 ≤ π/5 := by linarith [Real.pi_pos]
  have hpi : π/5 ≤ π := by linarith [Real.pi_pos]
  -- arccos(golden/2) = arccos(cos(π/5)) = π/5
  have hgoal : Real.arccos (golden/2) = π/5 := by
    rw [← h]
    exact Real.arccos_cos h0 hpi
  rw [hgoal]
  ring

end CarmenCore

#print axioms CarmenCore.quarter_turn_double
#print axioms CarmenCore.golden_ne_half_pi
#print axioms CarmenCore.two_golden_ne_pi
#print axioms CarmenCore.cos_pi_fifth
#print axioms CarmenCore.pi_eq_five_arccos_golden_half
