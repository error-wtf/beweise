import Mathlib
import ClockRateReconstruction
import MetricBridgeForms

/-!
# Reihenentwicklungen und Lesarten der Zweifaktor-Uhr — exakte Identitäten mit ausdrücklichem Restglied

Zugehörig zu `WORK/metric_bridge/METRIK_BRUECKE_20261218.md` (18.12.2026), Abschnitte 3 bis 5 (C1, C3, C4, D1, D4).
Statt `O`-Notation stehen hier exakte Gleichungen mit ausdrücklichem Restglied; die Grenzwertaussagen sind separat
formuliert. Reine Algebra über `ℝ`, dazu die Rekonstruktionssätze der Uhrenroute (`ClockRateReconstruction`).
Mit `D = (1 + Ξ)⁻¹`, also `D⁻² = (1 + Ξ)²` und `D² = (1 + Ξ)⁻²`:

* **C1.** `D² − D⁻² + 4Ξ = Ξ²·(2 − Ξ²)/(1 + Ξ)²`; geteilt durch `Ξ²` strebt das gegen `2`.
* **C3, C4.** `D⁻²` und `D²` zu zweiter Ordnung in `u` für `Ξ = c₁u + c₂u² + r(u)` mit ausdrücklichem Restglied;
  ist `r = o(u²)`, so ist der Rest jeweils `o(u²)`.
* **D1.** Unter der PPN-Setzung (statische Metrik `g₀₀ = −D²`, `gᵢⱼ = D⁻²δᵢⱼ`) ist die Uhrrate
  `D²(v) = D² − D⁻²·|v|²/c²`.
* **D4.** Jede der beiden Lesarten legt eine symmetrische Metrik eindeutig fest (`clock_unique`): (i) `h = A²·1`,
  (ii) `h = D⁻²·1`. Beide zugleich erzwingen `D = 1`.

**Punktierte Grenzwerte.** Alle Restglied-Grenzwerte sind Grenzwerte `u → 0` ohne die Stelle `0` selbst,
geschrieben `𝓝[{x | x ≠ 0}] 0`. An der Stelle `u = 0` ist ein Ausdruck wie `R(u)/u²` in Lean der Junkwert
`0/0 = 0` und trägt nichts zur Aussage bei; die unpunktierte Fassung von C1 mit Grenzwert `2` wäre falsch
(dort ist der Funktionswert `0`).

Nicht behauptet: dass die SSZ eine dieser Uhrenfunktionen hervorbringt; nicht behauptet: dass `c₁`, `c₂` aus der
Dynamik hergeleitet sind. Beweisarchitektur: ZCode (Orchestrator), 18.12.2026.
-/

open Matrix Real
open Filter
open scoped Topology

set_option autoImplicit false

namespace CarmenCore.V25.MetricBridgeSeries

open CarmenCore.V25.ClockRoute

/-! ### Hilfsmittel -/

/-- Nach Multiplikation beider Seiten mit `u²` kürzt die Division durch `u²` (`u ≠ 0`). -/
private theorem sq_div_cancel (x : ℝ) (hx : x ≠ 0) (b : ℝ) : x ^ 2 * b / x ^ 2 = b := by
  rw [div_eq_mul_inv, mul_assoc, mul_comm b (x ^ 2)⁻¹, ← mul_assoc,
    mul_inv_cancel₀ (pow_ne_zero 2 hx), one_mul]

private theorem sub_sub_swap' (a b c : ℝ) : a - b - c = a - c - b := by ring

/-- Abbildung `u ↦ (u, q u)` als punktierter Grenzwert gegen `(0, 0)`. -/
private theorem punct_prod (q : ℝ → ℝ) (hq : Tendsto q (𝓝[{x | x ≠ 0}] 0) (𝓝 0)) :
    Tendsto (fun u => (u, q u)) (𝓝[{x | x ≠ 0}] 0) (𝓝 ((0, 0) : ℝ × ℝ)) := by
  rw [nhds_prod_eq]
  exact (tendsto_nhdsWithin_of_tendsto_nhds
    (tendsto_id : Tendsto (id : ℝ → ℝ) (𝓝 0) (𝓝 0))).prodMk hq

/-- Grenzwert-Übertragung: Ist `F` in `(0, 0)` stetig mit `F (0, 0) = 0` und strebt `q` punktiert gegen `0`, so
strebt `u ↦ F (u, q u)` punktiert gegen `0`. (Stetigkeit nur im Punkt: die auftretenden Nenner können außerhalb
von `(0, 0)` verschwinden.) -/
private theorem tendsto_punct_comp {F : ℝ × ℝ → ℝ} (hF : ContinuousAt F (0, 0)) (h0 : F (0, 0) = 0)
    (q : ℝ → ℝ) (hq : Tendsto q (𝓝[{x | x ≠ 0}] 0) (𝓝 0)) :
    Tendsto (fun u => F (u, q u)) (𝓝[{x | x ≠ 0}] 0) (𝓝 0) := by
  have h := hF.tendsto.comp (punct_prod q hq)
  rw [h0, Function.comp_def] at h
  exact h

/-! ### C1: Vorzeichenwechsel in erster Ordnung -/

/-- Exakt: `D² − D⁻² = −4Ξ + Ξ²·(2 − Ξ²)/(1 + Ξ)²` für `Ξ ≠ −1`. -/
theorem c1_exact (x : ℝ) (hx : x ≠ -1) :
    (1 + x)⁻¹ ^ 2 - (1 + x) ^ 2 + 4 * x = x ^ 2 * (2 - x ^ 2) / (1 + x) ^ 2 := by
  have h0 : (1 : ℝ) + x ≠ 0 := fun h => hx (by linarith)
  have hsq : (1 + x) ^ 2 ≠ 0 := pow_ne_zero 2 h0
  refine mul_right_cancel₀ hsq ?_
  rw [show (x ^ 2 * (2 - x ^ 2) / (1 + x) ^ 2) * (1 + x) ^ 2 = x ^ 2 * (2 - x ^ 2) from
      div_mul_cancel₀ _ hsq, add_mul, sub_mul,
    ← mul_pow (a := (1 + x)⁻¹) (b := (1 + x)) (n := 2), inv_mul_cancel₀ h0]
  ring

/-- Das Restglied geteilt durch `Ξ²` strebt für `Ξ → 0` (`Ξ ≠ 0`) gegen `2`. -/
theorem c1_remainder_tendsto :
    Tendsto (fun x : ℝ => ((1 + x)⁻¹ ^ 2 - (1 + x) ^ 2 + 4 * x) / x ^ 2) (𝓝[{x | x ≠ 0}] 0) (𝓝 2) := by
  have heq : (fun x : ℝ => ((1 + x)⁻¹ ^ 2 - (1 + x) ^ 2 + 4 * x) / x ^ 2)
      =ᶠ[𝓝[{x | x ≠ 0}] 0] fun x => (2 - x ^ 2) / (1 + x) ^ 2 := by
    filter_upwards [self_mem_nhdsWithin (s := {x : ℝ | x ≠ 0}),
      (tendsto_nhdsWithin_of_tendsto_nhds
        (tendsto_id : Tendsto (id : ℝ → ℝ) (𝓝 0) (𝓝 0))).eventually
        (Ioi_mem_nhds (by norm_num : (-1 : ℝ) < (0 : ℝ)))] with x hx hx1
    have hx0 : x ≠ 0 := hx
    have hx1' : x ≠ -1 := ne_of_gt (Set.mem_Ioi.mp hx1)
    rw [c1_exact x hx1', mul_div_assoc, sq_div_cancel x hx0]
  rw [tendsto_congr' heq]
  have hc : ContinuousAt (fun x : ℝ => (2 - x ^ 2) / (1 + x) ^ 2) 0 :=
    ContinuousAt.div₀ (by fun_prop) (by fun_prop) (by norm_num)
  simpa using tendsto_nhdsWithin_of_tendsto_nhds hc.tendsto

/-! ### C3 und C4: zweite Ordnung in `u`, Restglied ausdrücklich -/

/-- `D⁻² = (1 + Ξ)²` mit `Ξ = c₁u + c₂u² + r`. -/
theorem c3_exact (c1 c2 u r : ℝ) :
    (1 + (c1 * u + c2 * u ^ 2 + r)) ^ 2
      = 1 + 2 * c1 * u + (c1 ^ 2 + 2 * c2) * u ^ 2
        + (2 * c1 * c2 * u ^ 3 + c2 ^ 2 * u ^ 4 + 2 * r * (1 + c1 * u + c2 * u ^ 2) + r ^ 2) := by
  ring

/-- `D⁻²` für `Ξ = c₁u + c₂u²`: `1 + 2c₁u + (c₁² + 2c₂)u²` bis auf Glieder dritter und vierter Ordnung. -/
theorem c3_quadratic (c1 c2 u : ℝ) :
    (1 + c1 * u + c2 * u ^ 2) ^ 2
      = 1 + 2 * c1 * u + (c1 ^ 2 + 2 * c2) * u ^ 2 + (2 * c1 * c2 * u ^ 3 + c2 ^ 2 * u ^ 4) := by
  ring

/-- Rein algebraisch: `D² = 1 − 2Ξ + 3Ξ² − Ξ³(4 + 3Ξ)/(1 + Ξ)²` für `Ξ ≠ −1`. -/
theorem inv_sq_expansion (x : ℝ) (hx : x ≠ -1) :
    (1 + x)⁻¹ ^ 2 = 1 - 2 * x + 3 * x ^ 2 - x ^ 3 * (4 + 3 * x) / (1 + x) ^ 2 := by
  have h0 : (1 : ℝ) + x ≠ 0 := fun h => hx (by linarith)
  have hsq : (1 + x) ^ 2 ≠ 0 := pow_ne_zero 2 h0
  refine mul_right_cancel₀ hsq ?_
  rw [sub_mul, show (x ^ 3 * (4 + 3 * x) / (1 + x) ^ 2) * (1 + x) ^ 2 = x ^ 3 * (4 + 3 * x) from
      div_mul_cancel₀ _ hsq,
    ← mul_pow (a := (1 + x)⁻¹) (b := (1 + x)) (n := 2), inv_mul_cancel₀ h0]
  ring

/-- `D² = (1 + Ξ)⁻²` mit `Ξ = c₁u + c₂u² + r` und `1 + Ξ ≠ 0`: Entwicklung bis zur zweiten Ordnung in `u`
plus ausdrücklicher Restglied-Term. -/
theorem c4_exact (c1 c2 u r : ℝ) (h : 1 + (c1 * u + c2 * u ^ 2 + r) ≠ 0) :
    (1 + (c1 * u + c2 * u ^ 2 + r)) ⁻¹ ^ 2
      = 1 - 2 * c1 * u + (3 * c1 ^ 2 - 2 * c2) * u ^ 2
        + (-2 * r + 6 * c1 * c2 * u ^ 3 + 3 * c2 ^ 2 * u ^ 4 + 6 * c1 * u * r + 6 * c2 * u ^ 2 * r + 3 * r ^ 2)
        - (c1 * u + c2 * u ^ 2 + r) ^ 3 * (4 + 3 * (c1 * u + c2 * u ^ 2 + r))
            / (1 + (c1 * u + c2 * u ^ 2 + r)) ^ 2 := by
  have hsq : (1 + (c1 * u + c2 * u ^ 2 + r)) ^ 2 ≠ 0 := pow_ne_zero 2 h
  refine mul_right_cancel₀ hsq ?_
  rw [sub_mul, add_mul, show ((c1 * u + c2 * u ^ 2 + r) ^ 3 * (4 + 3 * (c1 * u + c2 * u ^ 2 + r))
      / (1 + (c1 * u + c2 * u ^ 2 + r)) ^ 2) * (1 + (c1 * u + c2 * u ^ 2 + r)) ^ 2
      = (c1 * u + c2 * u ^ 2 + r) ^ 3 * (4 + 3 * (c1 * u + c2 * u ^ 2 + r)) from div_mul_cancel₀ _ hsq,
    ← mul_pow (a := (1 + (c1 * u + c2 * u ^ 2 + r))⁻¹) (b := (1 + (c1 * u + c2 * u ^ 2 + r))) (n := 2),
    inv_mul_cancel₀ h]
  ring

/-- `D²` für `Ξ = c₁u + c₂u²` (Spezialfall `r = 0` von `c4_exact`): `1 − 2c₁u + (3c₁² − 2c₂)u² + 6c₁c₂u³ + 3c₂²u⁴`
bis auf den Kubusterm mit Nenner. -/
theorem c4_quadratic (c1 c2 u : ℝ) (h : 1 + c1 * u + c2 * u ^ 2 ≠ 0) :
    (1 + c1 * u + c2 * u ^ 2) ⁻¹ ^ 2
      = 1 - 2 * c1 * u + (3 * c1 ^ 2 - 2 * c2) * u ^ 2 + (6 * c1 * c2 * u ^ 3 + 3 * c2 ^ 2 * u ^ 4)
        - u ^ 3 * (c1 + c2 * u) ^ 3 * (4 + 3 * (c1 * u + c2 * u ^ 2)) / (1 + c1 * u + c2 * u ^ 2) ^ 2 := by
  have hu : u ^ 3 * (c1 + c2 * u) ^ 3 = (c1 * u + c2 * u ^ 2) ^ 3 := by
    rw [show u ^ 3 * (c1 + c2 * u) ^ 3 = (u * (c1 + c2 * u)) ^ 3 from (mul_pow u (c1 + c2 * u) 3).symm,
      show u * (c1 + c2 * u) = c1 * u + c2 * u ^ 2 by ring]
  rw [hu, show 1 + c1 * u + c2 * u ^ 2 = 1 + (c1 * u + c2 * u ^ 2) by ring,
    inv_sq_expansion _ (fun h' => h (by linarith))]
  ring

/-! ### Die Restglieder sind `o(u²)`, wenn `r = o(u²)` ist -/

/-- Hilfsform (privat): Restglied von `D⁻²` für `Ξ(u) = c₁u + c₂u² + q(u)·u²` mit `q → 0`;
hier treten keine Divisionen durch `u` außer der äußeren auf. -/
private theorem c3_remainder_q (c1 c2 : ℝ) (q : ℝ → ℝ) (hq : Tendsto q (𝓝[{x | x ≠ 0}] 0) (𝓝 0)) :
    Tendsto (fun u => ((1 + (c1 * u + c2 * u ^ 2 + q u * u ^ 2)) ^ 2
        - (1 + 2 * c1 * u + (c1 ^ 2 + 2 * c2) * u ^ 2)) / u ^ 2) (𝓝[{x | x ≠ 0}] 0) (𝓝 0) := by
  have heq : (fun u => ((1 + (c1 * u + c2 * u ^ 2 + q u * u ^ 2)) ^ 2
        - (1 + 2 * c1 * u + (c1 ^ 2 + 2 * c2) * u ^ 2)) / u ^ 2)
      =ᶠ[𝓝[{x | x ≠ 0}] 0] fun u => 2 * c1 * c2 * u + c2 ^ 2 * u ^ 2
        + 2 * q u * (1 + c1 * u + c2 * u ^ 2) + q u ^ 2 * u ^ 2 := by
    filter_upwards [self_mem_nhdsWithin (s := {x : ℝ | x ≠ 0})] with u hu
    rw [c3_exact, add_sub_cancel_left,
      show 2 * c1 * c2 * u ^ 3 + c2 ^ 2 * u ^ 4
          + 2 * (q u * u ^ 2) * (1 + c1 * u + c2 * u ^ 2) + (q u * u ^ 2) ^ 2
        = u ^ 2 * (2 * c1 * c2 * u + c2 ^ 2 * u ^ 2 + 2 * q u * (1 + c1 * u + c2 * u ^ 2) + q u ^ 2 * u ^ 2) by ring,
      sq_div_cancel u hu]
  rw [tendsto_congr' heq]
  have hF : ContinuousAt (fun p : ℝ × ℝ =>
      2 * c1 * c2 * p.1 + c2 ^ 2 * p.1 ^ 2 + 2 * p.2 * (1 + c1 * p.1 + c2 * p.1 ^ 2) + p.2 ^ 2 * p.1 ^ 2) (0, 0) := by
    fun_prop
  exact tendsto_punct_comp hF (by simp) q hq

/-- `D⁻²` zu zweiter Ordnung: Ist `r = o(u²)`, so ist der Rest zu `1 + 2c₁u + (c₁² + 2c₂)u²` ebenfalls `o(u²)`. -/
theorem c3_remainder (c1 c2 : ℝ) (r : ℝ → ℝ)
    (hr : Tendsto (fun u => r u / u ^ 2) (𝓝[{x | x ≠ 0}] 0) (𝓝 0)) :
    Tendsto (fun u => ((1 + (c1 * u + c2 * u ^ 2 + r u)) ^ 2
        - (1 + 2 * c1 * u + (c1 ^ 2 + 2 * c2) * u ^ 2)) / u ^ 2) (𝓝[{x | x ≠ 0}] 0) (𝓝 0) := by
  have heq : (fun u => ((1 + (c1 * u + c2 * u ^ 2 + r u)) ^ 2
        - (1 + 2 * c1 * u + (c1 ^ 2 + 2 * c2) * u ^ 2)) / u ^ 2)
      =ᶠ[𝓝[{x | x ≠ 0}] 0] fun u => ((1 + (c1 * u + c2 * u ^ 2 + (r u / u ^ 2) * u ^ 2)) ^ 2
        - (1 + 2 * c1 * u + (c1 ^ 2 + 2 * c2) * u ^ 2)) / u ^ 2 := by
    filter_upwards [self_mem_nhdsWithin (s := {x : ℝ | x ≠ 0})] with u hu
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 hu)]
  rw [tendsto_congr' heq]
  exact c3_remainder_q c1 c2 (fun u => r u / u ^ 2) hr

/-- Hilfsform (privat): Restglied von `D²` für `Ξ(u) = c₁u + c₂u² + q(u)·u²` mit `q → 0`. -/
private theorem c4_remainder_q (c1 c2 : ℝ) (q : ℝ → ℝ) (hq : Tendsto q (𝓝[{x | x ≠ 0}] 0) (𝓝 0)) :
    Tendsto (fun u => ((1 + (c1 * u + c2 * u ^ 2 + q u * u ^ 2)) ⁻¹ ^ 2
        - (1 - 2 * c1 * u + (3 * c1 ^ 2 - 2 * c2) * u ^ 2)) / u ^ 2) (𝓝[{x | x ≠ 0}] 0) (𝓝 0) := by
  have hX : Tendsto (fun u => c1 * u + c2 * u ^ 2 + q u * u ^ 2) (𝓝[{x | x ≠ 0}] 0) (𝓝 0) := by
    have hF : ContinuousAt (fun p : ℝ × ℝ => c1 * p.1 + c2 * p.1 ^ 2 + p.2 * p.1 ^ 2) (0, 0) := by fun_prop
    simpa using tendsto_punct_comp hF (by simp) q hq
  have hn : ∀ᶠ u in 𝓝[{x | x ≠ 0}] 0, 1 + (c1 * u + c2 * u ^ 2 + q u * u ^ 2) ≠ 0 := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).add hX |>.eventually
      (Ioi_mem_nhds (show (0 : ℝ) < (1 : ℝ) + 0 by norm_num))
    filter_upwards [h] with u hu
    exact ne_of_gt (Set.mem_Ioi.mp hu)
  have heq : (fun u => ((1 + (c1 * u + c2 * u ^ 2 + q u * u ^ 2)) ⁻¹ ^ 2
        - (1 - 2 * c1 * u + (3 * c1 ^ 2 - 2 * c2) * u ^ 2)) / u ^ 2)
      =ᶠ[𝓝[{x | x ≠ 0}] 0] fun u => -(u * (c1 + c2 * u + q u * u) ^ 3
          * (4 + 3 * (c1 * u + c2 * u ^ 2 + q u * u ^ 2))
          / (1 + (c1 * u + c2 * u ^ 2 + q u * u ^ 2)) ^ 2)
        + (6 * c1 * c2 * u + 3 * c2 ^ 2 * u ^ 2 + 6 * (c1 + c2 * u) * q u * u + 3 * q u ^ 2 * u ^ 2 - 2 * q u) := by
    filter_upwards [self_mem_nhdsWithin (s := {x : ℝ | x ≠ 0}), hn] with u hu hnu
    have hΞ : c1 * u + c2 * u ^ 2 + q u * u ^ 2 = u * (c1 + c2 * u + q u * u) := by ring
    have hF : (1 - 2 * (c1 * u + c2 * u ^ 2 + q u * u ^ 2) + 3 * (c1 * u + c2 * u ^ 2 + q u * u ^ 2) ^ 2)
        - (1 - 2 * c1 * u + (3 * c1 ^ 2 - 2 * c2) * u ^ 2)
        = u ^ 2 * (6 * c1 * c2 * u + 3 * c2 ^ 2 * u ^ 2 + 6 * (c1 + c2 * u) * q u * u
            + 3 * q u ^ 2 * u ^ 2 - 2 * q u) := by
      ring
    have hS : (1 + (c1 * u + c2 * u ^ 2 + q u * u ^ 2)) ^ 2 * u ^ 2 ≠ 0 :=
      mul_ne_zero (pow_ne_zero 2 hnu) (pow_ne_zero 2 hu)
    have e : (c1 * u + c2 * u ^ 2 + q u * u ^ 2) ^ 3 * (4 + 3 * (c1 * u + c2 * u ^ 2 + q u * u ^ 2))
        / ((1 + (c1 * u + c2 * u ^ 2 + q u * u ^ 2)) ^ 2 * u ^ 2)
        = u * (c1 + c2 * u + q u * u) ^ 3 * (4 + 3 * (c1 * u + c2 * u ^ 2 + q u * u ^ 2))
          / (1 + (c1 * u + c2 * u ^ 2 + q u * u ^ 2)) ^ 2 := by
      rw [div_eq_div_iff hS (pow_ne_zero 2 hnu), hΞ]
      ring
    rw [inv_sq_expansion _ (fun h' => hnu (by linarith)), sub_sub_swap', sub_div, hF, sq_div_cancel u hu,
      div_div, e]
    ring
  rw [tendsto_congr' heq]
  have hG : ContinuousAt (fun p : ℝ × ℝ =>
      -(p.1 * (c1 + c2 * p.1 + p.2 * p.1) ^ 3 * (4 + 3 * (c1 * p.1 + c2 * p.1 ^ 2 + p.2 * p.1 ^ 2))
        / (1 + (c1 * p.1 + c2 * p.1 ^ 2 + p.2 * p.1 ^ 2)) ^ 2)
      + (6 * c1 * c2 * p.1 + 3 * c2 ^ 2 * p.1 ^ 2 + 6 * (c1 + c2 * p.1) * p.2 * p.1
        + 3 * p.2 ^ 2 * p.1 ^ 2 - 2 * p.2)) (0, 0) :=
    ContinuousAt.add (ContinuousAt.neg (ContinuousAt.div₀ (by fun_prop) (by fun_prop) (by simp))) (by fun_prop)
  exact tendsto_punct_comp hG (by simp) q hq

/-- `D²` zu zweiter Ordnung: Ist `r = o(u²)`, so ist der Rest zu `1 − 2c₁u + (3c₁² − 2c₂)u²` ebenfalls `o(u²)`. -/
theorem c4_remainder (c1 c2 : ℝ) (r : ℝ → ℝ)
    (hr : Tendsto (fun u => r u / u ^ 2) (𝓝[{x | x ≠ 0}] 0) (𝓝 0)) :
    Tendsto (fun u => ((1 + (c1 * u + c2 * u ^ 2 + r u)) ⁻¹ ^ 2
        - (1 - 2 * c1 * u + (3 * c1 ^ 2 - 2 * c2) * u ^ 2)) / u ^ 2) (𝓝[{x | x ≠ 0}] 0) (𝓝 0) := by
  have heq : (fun u => ((1 + (c1 * u + c2 * u ^ 2 + r u)) ⁻¹ ^ 2
        - (1 - 2 * c1 * u + (3 * c1 ^ 2 - 2 * c2) * u ^ 2)) / u ^ 2)
      =ᶠ[𝓝[{x | x ≠ 0}] 0] fun u => ((1 + (c1 * u + c2 * u ^ 2 + (r u / u ^ 2) * u ^ 2)) ⁻¹ ^ 2
        - (1 - 2 * c1 * u + (3 * c1 ^ 2 - 2 * c2) * u ^ 2)) / u ^ 2 := by
    filter_upwards [self_mem_nhdsWithin (s := {x : ℝ | x ≠ 0})] with u hu
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 hu)]
  rw [tendsto_congr' heq]
  exact c4_remainder_q c1 c2 (fun u => r u / u ^ 2) hr

/-! ### D1: Uhrrate eines bewegten Uhres unter der PPN-Setzung -/

/-- Komponenten der statischen Metrik (private Kopie der Hilfssätze aus `ClockRateReconstruction`). -/
private theorem staticMetric_00' (A : ℝ) (h : Matrix (Fin 3) (Fin 3) ℝ) : staticMetric A h 0 0 = -(A ^ 2) := by
  simp [staticMetric]

private theorem staticMetric_ss' (A : ℝ) (h : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) :
    staticMetric A h (sIdx i) (sIdx j) = h i j := by
  simp [staticMetric, sIdx]

/-- PPN-Setzung: statische Metrik `g₀₀ = −D²`, `gᵢⱼ = D⁻²δᵢⱼ` (reziprok areal). -/
noncomputable def ppnMetric (D : ℝ) : Matrix (Fin 4) (Fin 4) ℝ := staticMetric D (D⁻¹ ^ 2 • 1)

/-- Die skalierende Identität `∑ᵢⱼ (a·1)ᵢⱼ vⁱvʲ = a·|v|²`. -/
private theorem quad_scaled_one (a : ℝ) (v : Fin 3 → ℝ) :
    ∑ i, ∑ j, (a • (1 : Matrix (Fin 3) (Fin 3) ℝ)) i j * v i * v j = a * ∑ i, v i ^ 2 := by
  simp [Matrix.smul_apply, Matrix.one_apply, Finset.mul_sum, pow_two, mul_assoc]

/-- Die skalierte Einheitsmatrix ist symmetrisch. -/
private theorem smul_one_transpose (a : ℝ) : (a • (1 : Matrix (Fin 3) (Fin 3) ℝ))ᵀ = a • 1 := by
  rw [Matrix.transpose_smul, Matrix.transpose_one]

/-- `D = (1 + Ξ)⁻¹ = 1` genau für `Ξ = 0`. -/
theorem d_one_iff_xi_zero (x : ℝ) : (1 + x)⁻¹ = 1 ↔ x = 0 := by
  rw [inv_eq_one]
  constructor <;> intro h <;> linarith

/-- D1: Die Uhrrate unter der PPN-Setzung. -/
theorem d1_clock_rate (D c : ℝ) (v : Fin 3 → ℝ) :
    clockRateSq (ppnMetric D) c v = D ^ 2 - (1 / c ^ 2) * D⁻¹ ^ 2 * ∑ i, v i ^ 2 := by
  unfold ppnMetric
  rw [clockRateSq_static, quad_scaled_one]
  ring

/-- Lesart (ii), die Setzung: Eine symmetrische Metrik mit der PPN-Uhrrate ist genau die statische Metrik mit
`g₀₀ = −D²`, `gᵢⱼ = D⁻²δᵢⱼ`. -/
theorem reading_ppn (D c : ℝ) (hc : c ≠ 0) (g : Matrix (Fin 4) (Fin 4) ℝ) (hg : gᵀ = g)
    (h : ∀ v : Fin 3 → ℝ, clockRateSq g c v = D ^ 2 - (1 / c ^ 2) * D⁻¹ ^ 2 * ∑ i, v i ^ 2) :
    g = ppnMetric D := by
  refine clock_unique g (ppnMetric D) c hc hg ?_ ?_
  · unfold ppnMetric
    rw [staticMetric_transpose, smul_one_transpose]
  · intro v
    unfold ppnMetric
    rw [h v, clockRateSq_static, quad_scaled_one]
    ring

/-- Lesart (i): Ruhrate mal Lorentz-Faktor mit festem `c`. Eine symmetrische Metrik mit dieser Uhrenfunktion ist
genau die statische Metrik mit `h = A²·1`. -/
theorem reading_lorentz (A c : ℝ) (hc : c ≠ 0) (g : Matrix (Fin 4) (Fin 4) ℝ) (hg : gᵀ = g)
    (h : ∀ v : Fin 3 → ℝ, clockRateSq g c v = A ^ 2 * (1 - (∑ i, v i ^ 2) / c ^ 2)) :
    g = staticMetric A (A ^ 2 • 1) := by
  refine clock_unique g (staticMetric A (A ^ 2 • 1)) c hc hg ?_ ?_
  · rw [staticMetric_transpose, smul_one_transpose]
  · intro v
    rw [h v, clockRateSq_static, quad_scaled_one]
    ring

/-- D4: Beide Lesarten für dieselbe Metrik (also `h = A²·1` und `h = D⁻²·1`) erzwingen `D = 1`. -/
theorem readings_exclude (A D : ℝ) (hD : 0 < D) (h : staticMetric A (A ^ 2 • 1) = ppnMetric D) : D = 1 := by
  have e (i j) : staticMetric A (A ^ 2 • 1) i j = ppnMetric D i j := by rw [h]
  have e1 : A ^ 2 = D⁻¹ ^ 2 := by
    have := e (sIdx 0) (sIdx 0)
    rw [ppnMetric, staticMetric_ss', staticMetric_ss', Matrix.smul_apply, Matrix.smul_apply,
      Matrix.one_apply] at this
    simpa using this
  have e0 : A ^ 2 = D ^ 2 := by
    have := e 0 0
    rw [ppnMetric, staticMetric_00', staticMetric_00'] at this
    linarith [this]
  rw [e0] at e1
  exact (CarmenCore.V25.MetricBridge.recip_eq_square_iff D hD).mp e1.symm

/-- Ausschluss: Für `D > 0` mit `D ≠ 1` hat keine symmetrische Metrik beide Uhrenfunktionen. -/
theorem no_common_metric (A D c : ℝ) (hc : c ≠ 0) (hD : 0 < D) (hD1 : D ≠ 1)
    (g : Matrix (Fin 4) (Fin 4) ℝ) (hg : gᵀ = g) :
    ¬ ((∀ v : Fin 3 → ℝ, clockRateSq g c v = A ^ 2 * (1 - (∑ i, v i ^ 2) / c ^ 2))
      ∧ (∀ v : Fin 3 → ℝ, clockRateSq g c v = D ^ 2 - (1 / c ^ 2) * D⁻¹ ^ 2 * ∑ i, v i ^ 2)) := by
  rintro ⟨h1, h2⟩
  exact hD1 (readings_exclude A D hD
    ((reading_lorentz A c hc g hg h1).symm.trans (reading_ppn D c hc g hg h2)))

end CarmenCore.V25.MetricBridgeSeries
