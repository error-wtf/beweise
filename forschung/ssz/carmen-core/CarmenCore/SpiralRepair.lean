import CarmenCore.SpiralRelativity

set_option autoImplicit false

namespace CarmenCore

open Real

/-! ## SpiralRepair — die beiden Reparaturkandidaten für die Spiralgeometrie (D048 S.17)

    Carmen Casu / Lino Casu, SSZ-Originalarbeiten. Audit Charge 1 (13.12.2026), ChatGPT-Befund P2:
    D048 S.17 enthält `r(θ) = e^{(ϕ/2π)θ}`. Daraus folgt `r(0)=1`, aber `r(π)=e^{ϕ/2}≈2.246`
    und `r(2π)=e^ϕ≈5.043`. Im Paper wurde bei der Auswertung von `r(π)` zusätzlich der Winkel
    `2π` eingesetzt. Die beabsichtigte Normierung `r(π)=1` ist mit der gedruckten Formel nicht
    erfüllbar.

    Zwei mathematisch konsistente Reparaturkandidaten, beide ausdrücklich als Reparatur
    gekennzeichnet (keine eigenmächtige Festlegung auf eine Variante als ursprüngliche Theorie):

    - **Modell A**: `r(θ) = e^{ϕ(θ−π)/(2π)}` — bewahrt den im Paper angegebenen
      Wachstumsfaktor `e^{ϕ/4}` pro Vierteldrehung.
    - **Modell B**: `r(θ) = ϕ^{2(θ−π)/π}` — Wachstumsfaktor genau `ϕ` pro Vierteldrehung.

    Beide haben die Normierung `r(π)=1`. -/

/-- **Modell A**: `r(θ) = e^{ϕ(θ−π)/(2π)}`. -/
noncomputable def spiralA (θ : ℝ) : ℝ :=
  Real.exp (golden*(θ-π)/(2*π))

/-- **Modell B**: `r(θ) = ϕ^{2(θ−π)/π}`. -/
noncomputable def spiralB (θ : ℝ) : ℝ :=
  golden^(2*(θ-π)/π)

/-! ### Modell A: Positivität, Monotonie, Ableitung, Normierung, Wachstumsfaktor -/

/-- **Modell A, Positivität**: `r_A(θ) > 0` für alle θ. -/
theorem spiralA_pos (θ : ℝ) : 0 < spiralA θ := Real.exp_pos _

/-- **Modell A, Normierung**: `r_A(π) = 1`. -/
theorem spiralA_norm (θ : ℝ) (h : θ = π) : spiralA θ = 1 := by
  rw [h]
  unfold spiralA
  have h0 : golden*(π-π)/(2*π) = 0 := by
    field_simp
    ring
  rw [h0]
  exact Real.exp_zero

/-- **Modell A, Wachstumsfaktor pro Vierteldrehung**: `r_A(θ+π/2)/r_A(θ) = e^{ϕ/4}`. -/
theorem spiralA_quarter_growth (θ : ℝ) :
    spiralA (θ+π/2) / spiralA θ = Real.exp (golden/4) := by
  unfold spiralA
  have hpi : (2:ℝ)*π ≠ 0 := by
    have : π ≠ 0 := ne_of_gt Real.pi_pos
    positivity
  have h1 : golden*((θ+π/2)-π)/(2*π) - golden*(θ-π)/(2*π) = golden/4 := by
    field_simp [hpi]
    ring
  rw [← Real.exp_sub, h1]

/-- **Modell A, Ableitung**: `deriv r_A x = (ϕ/(2π))·r_A(x)`. -/
theorem spiralA_deriv (x : ℝ) :
    deriv spiralA x = golden/(2*π) * spiralA x := by
  have h : HasDerivAt (fun y => golden*(y-π)/(2*π)) (golden/(2*π)) x := by
    simpa only [mul_one] using (((hasDerivAt_id' x).sub_const π).const_mul golden).div_const (2*π)
  exact h.exp.deriv.trans (mul_comm _ _)

/-- **Modell A, Monotonie**: `r_A` ist streng monoton wachsend in θ. -/
theorem spiralA_strictMono : StrictMono spiralA := by
  apply strictMono_of_deriv_pos
  intro x
  rw [spiralA_deriv]
  have hpos : 0 < golden/(2*π) := div_pos golden_pos (by positivity)
  have hexp : 0 < spiralA x := spiralA_pos x
  positivity

/-! ### Modell B: Positivität, Monotonie, Ableitung, Normierung, Wachstumsfaktor -/

/-- **Modell B, Positivität**: `r_B(θ) > 0` für alle θ. -/
theorem spiralB_pos (θ : ℝ) : 0 < spiralB θ := by
  unfold spiralB
  apply Real.rpow_pos_of_pos
  exact golden_pos

/-- **Modell B, Normierung**: `r_B(π) = 1`. -/
theorem spiralB_norm (θ : ℝ) (h : θ = π) : spiralB θ = 1 := by
  rw [h]
  unfold spiralB
  have h0 : 2*(π-π)/π = 0 := by
    field_simp
    ring
  rw [h0]
  exact Real.rpow_zero golden

/-- **Modell B, Wachstumsfaktor pro Vierteldrehung**: `r_B(θ+π/2)/r_B(θ) = ϕ`. -/
theorem spiralB_quarter_growth (θ : ℝ) :
    spiralB (θ+π/2) / spiralB θ = golden := by
  unfold spiralB
  have hpi : π ≠ 0 := ne_of_gt Real.pi_pos
  have h1 : 2*((θ+π/2)-π)/π - 2*(θ-π)/π = 1 := by
    field_simp [hpi]
    ring
  rw [← Real.rpow_sub golden_pos, h1, Real.rpow_one]

/-- **Modell B, Ableitung**: `deriv r_B x = r_B(x)·log(ϕ)·(2/π)`. -/
theorem spiralB_deriv (x : ℝ) :
    deriv spiralB x = spiralB x * Real.log golden * (2/π) := by
  have h : HasDerivAt (fun y => 2*(y-π)/π) (2/π) x := by
    simpa only [mul_one] using (((hasDerivAt_id' x).sub_const π).const_mul 2).div_const π
  have he : spiralB = fun y => exp (log golden * (2*(y-π)/π)) := by
    ext y
    exact Real.rpow_def_of_pos golden_pos _
  rw [he, (h.const_mul (Real.log golden)).exp.deriv]
  ring

/-- **Modell B, Monotonie**: `r_B` ist streng monoton wachsend in θ. -/
theorem spiralB_strictMono : StrictMono spiralB := by
  apply strictMono_of_deriv_pos
  intro x
  rw [spiralB_deriv]
  have hpos : 0 < spiralB x := spiralB_pos x
  have hlog : 0 < Real.log golden := Real.log_pos golden_gt_one
  have hpi : 0 < (2:ℝ)/π := div_pos (by norm_num) Real.pi_pos
  positivity

end CarmenCore

#print axioms CarmenCore.spiralA_pos
#print axioms CarmenCore.spiralA_norm
#print axioms CarmenCore.spiralA_quarter_growth
#print axioms CarmenCore.spiralA_deriv
#print axioms CarmenCore.spiralA_strictMono
#print axioms CarmenCore.spiralB_pos
#print axioms CarmenCore.spiralB_norm
#print axioms CarmenCore.spiralB_quarter_growth
#print axioms CarmenCore.spiralB_deriv
#print axioms CarmenCore.spiralB_strictMono
