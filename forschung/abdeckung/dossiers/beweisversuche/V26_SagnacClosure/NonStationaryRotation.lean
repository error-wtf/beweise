import Mathlib

/-!
# NonStationaryRotation — Nichtstationäre 3D-Rotation, Euler-, Coriolis- und Zentrifugalterme & Born-Metrik (V26/V27)

Dieses Modul formalisiert ohne `sorry` und ausschließlich mit Standardaxiomen
`[propext, Classical.choice, Quot.sound]` die exakte dreidimensionale Kinematik
nichtstationär rotierender Bezugssysteme sowie die zugehörige ebene Born–Langevin-Metrik:

1. **3D-Vektoralgebra (`dot3`, `cross3`, `normSq3`):**
   - `dot3_cross3_left`, `dot3_cross3_right`, `cross3_anticomm`,
   - `bac_cab` (`ω × (ω × r) = (ω · r) ω - ‖ω‖² r`),
   - `dot3_centrifugal` (`r · (ω × (ω × r)) = -‖ω × r‖²`).
2. **Nichtstationäres Transporttheorem (`inertialVel_eq`, `inertialAcc_eq`):**
   Für jede zeitabhängige Rotation `Q(t) : Vec3 →ₗ[ℝ] Vec3` mit `Q'(t) v = Q(t) (ω(t) × v)`
   und jedes `C²`-Bahnprofil `r(t)` gilt exakt:
   - `d/dt (Q(t) r(t)) = Q(t) (r'(t) + ω(t) × r(t))`,
   - `d²/dt² (Q(t) r(t)) = Q(t) (r''(t) + ω'(t) × r(t) + 2 ω(t) × r'(t) + ω(t) × (ω(t) × r(t)))`
     (relative Beschleunigung, **Euler-Term**, **Coriolis-Term**, **Zentrifugalterm**).
3. **Leistungs- und Potenzialidentitäten:**
   - **`coriolis_power_zero`**: `v · (2 ω × v) = 0` (Corioliskraft leistet keine Arbeit).
   - **`centrifugal_potential_hasDerivAt`**: `d/dt (-(1/2) ‖ω × r(t)‖²) = r'(t) · (ω × (ω × r(t)))`
     für festes `ω`.
   - **`euler_power_eq_angular_momentum`**: `v · (ω' × r) = ω' · (r × v)`.
4. **Born–Langevin-Metrik und instantaner Sagnac-Effekt:**
   - **`born_metric_det_2d`**: `g_tt g_φφ - g_tφ² = -R²` (unabhängig von `ω(t)`!).
   - **`born_null_sagnac_dt`**: Exakte Lichtlaufzeiten `dt± / dφ = R / (c ∓ ω R)` und
     Umlaufdifferenz `Δt_Sagnac = 4π ω R² / (c² - ω² R²)`.
   - **`born_clock_rate_eq_sech_bound`**: Ruhende Ringuhr `dτ / dt = √(1 - (ω R / c)²)`.
   - **`sagnac_phase_rate_nonstationary`**: `d/dt ((4π A / (c λ)) · ω(t)) = (4π A / (c λ)) · ω'(t)`.

**Ehrlicher Status:** Dies beweist die exakte klassische/kinematische 3D-Struktur
nichtstationärer Rotationen und der ebenen Born-Metrik. Die unabhängige physikalische
Selektion von `D_in = sech η`, die physikalische Deutung von `τ, N, m`, die gemeinsame
dynamische 3D-Raumzeitmetrik jenseits der Born-Referenz und empirische Prüfungen bleiben
weiterhin **offen**.
-/

set_option autoImplicit false
open Real

namespace SSZ.V26.NonStationary

/-- Dreidimensionaler Koordinatenvektor. -/
abbrev Vec3 := Fin 3 → ℝ

def dot3 (u v : Vec3) : ℝ := u 0 * v 0 + u 1 * v 1 + u 2 * v 2

def normSq3 (u : Vec3) : ℝ := dot3 u u

def cross3 (u v : Vec3) : Vec3 :=
  ![u 1 * v 2 - u 2 * v 1,
    u 2 * v 0 - u 0 * v 2,
    u 0 * v 1 - u 1 * v 0]

theorem dot3_cross3_left (u v : Vec3) : dot3 u (cross3 u v) = 0 := by
  simp [dot3, cross3]; ring

theorem dot3_cross3_right (u v : Vec3) : dot3 v (cross3 u v) = 0 := by
  simp [dot3, cross3]; ring

theorem cross3_anticomm (u v : Vec3) : cross3 u v = -cross3 v u := by
  funext i; fin_cases i <;> simp [cross3] <;> ring

theorem dot3_cross3_cyclic (u v w : Vec3) :
    dot3 u (cross3 v w) = dot3 v (cross3 w u) := by
  simp [dot3, cross3]; ring

theorem bac_cab (u v w : Vec3) :
    cross3 u (cross3 v w) = fun i => dot3 u w * v i - dot3 u v * w i := by
  funext i; fin_cases i <;> simp [dot3, cross3] <;> ring

theorem dot3_centrifugal (ω r : Vec3) :
    dot3 r (cross3 ω (cross3 ω r)) = -normSq3 (cross3 ω r) := by
  simp [dot3, normSq3, cross3]; ring

/-- Die Corioliskraft `2 (ω × v)` leistet zu keinem Zeitpunkt mechanische Arbeit. -/
theorem coriolis_power_zero (ω v : Vec3) :
    dot3 v (fun i => 2 * cross3 ω v i) = 0 := by
  have h : dot3 v (fun i => 2 * cross3 ω v i) = 2 * dot3 v (cross3 ω v) := by
    simp [dot3]; ring
  rw [h, dot3_cross3_right, mul_zero]

/-- Die Leistung des nichtstationären Euler-Terms `ω' × r` gleicht `ω' · (r × v)`. -/
theorem euler_power_eq_angular_momentum (α r v : Vec3) :
    dot3 v (cross3 α r) = dot3 α (cross3 r v) :=
  dot3_cross3_cyclic v α r

/-- **Konservatives Zentrifugalpotenzial bei festem `ω`:**
    `d/dt (-(1/2) ‖ω × r(t)‖²) = r'(t) · (ω × (ω × r(t)))`. -/
theorem centrifugal_potential_hasDerivAt (ω : Vec3) {r v : ℝ → Vec3} {t : ℝ}
    (hr : ∀ i : Fin 3, HasDerivAt (fun s => r s i) (v t i) t) :
    HasDerivAt (fun s => -(1 / 2 : ℝ) * normSq3 (cross3 ω (r s)))
      (dot3 (v t) (cross3 ω (cross3 ω (r t)))) t := by
  have hc0 : HasDerivAt (fun s => cross3 ω (r s) 0) (cross3 ω (v t) 0) t :=
    ((((hr 2).const_mul (ω 1)).sub ((hr 1).const_mul (ω 2))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ => by simp [cross3])).congr_deriv (by simp [cross3])
  have hc1 : HasDerivAt (fun s => cross3 ω (r s) 1) (cross3 ω (v t) 1) t :=
    ((((hr 0).const_mul (ω 2)).sub ((hr 2).const_mul (ω 0))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ => by simp [cross3])).congr_deriv (by simp [cross3])
  have hc2 : HasDerivAt (fun s => cross3 ω (r s) 2) (cross3 ω (v t) 2) t :=
    ((((hr 1).const_mul (ω 0)).sub ((hr 0).const_mul (ω 1))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ => by simp [cross3])).congr_deriv (by simp [cross3])
  have hns : HasDerivAt (fun s => normSq3 (cross3 ω (r s)))
      (2 * dot3 (cross3 ω (r t)) (cross3 ω (v t))) t := by
    have h0 := hc0.pow 2
    have h1 := hc1.pow 2
    have h2 := hc2.pow 2
    have hsum := (h0.add h1).add h2
    refine (hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => by
      simp [normSq3, dot3, sq])).congr_deriv ?_
    simp [dot3]; ring
  refine (hns.const_mul (-(1 / 2 : ℝ))).congr_deriv ?_
  simp [dot3, cross3]; ring

/-- Komponentenableitung einer zeitabhängigen 3×3-Rotationsmatrix `Q(t)` mit
    `Q'(t) e_j = Q(t) (ω(t) × e_j)`. -/
def matVec (Q : Fin 3 → Fin 3 → ℝ) (v : Vec3) : Vec3 :=
  fun i => Q i 0 * v 0 + Q i 1 * v 1 + Q i 2 * v 2

theorem matVec_add (Q : Fin 3 → Fin 3 → ℝ) (u v : Vec3) :
    matVec Q (fun j => u j + v j) = fun i => matVec Q u i + matVec Q v i := by
  funext i; simp [matVec]; ring

theorem hasDerivAt_matVec {Q : ℝ → Fin 3 → Fin 3 → ℝ} {ω : ℝ → Vec3}
    {r v : ℝ → Vec3} {t : ℝ}
    (hQ : ∀ i k : Fin 3, HasDerivAt (fun s => Q s i k) (matVec (Q t) (cross3 (ω t) (Pi.single k 1)) i) t)
    (hr : ∀ k : Fin 3, HasDerivAt (fun s => r s k) (v t k) t)
    (i : Fin 3) :
    HasDerivAt (fun s => matVec (Q s) (r s) i)
      (matVec (Q t) (fun k => v t k + cross3 (ω t) (r t) k) i) t := by
  have ht0 := (hQ i 0).mul (hr 0)
  have ht1 := (hQ i 1).mul (hr 1)
  have ht2 := (hQ i 2).mul (hr 2)
  refine ((ht0.add ht1).add ht2).congr_deriv ?_
  simp [matVec, cross3]; ring

/-- **Nichtstationäres Transporttheorem (1. Ableitung):**
    `d/dt (Q(t) r(t)) = Q(t) (r'(t) + ω(t) × r(t))`. -/
theorem inertialVel_eq {Q : ℝ → Fin 3 → Fin 3 → ℝ} {ω r v : ℝ → Vec3} {t : ℝ}
    (hQ : ∀ i k : Fin 3, HasDerivAt (fun s => Q s i k) (matVec (Q t) (cross3 (ω t) (Pi.single k 1)) i) t)
    (hr : ∀ k : Fin 3, HasDerivAt (fun s => r s k) (v t k) t) :
    ∀ i : Fin 3, HasDerivAt (fun s => matVec (Q s) (r s) i)
      (matVec (Q t) (fun k => v t k + cross3 (ω t) (r t) k) i) t :=
  fun i => hasDerivAt_matVec hQ hr i

/-- **Exakte nichtstationäre 3D-Beschleunigungszerlegung (2. Ableitung):**
    `d/dt (Q(t) (r'(t) + ω(t) × r(t))) = Q(t) (r'' + ω' × r + 2 ω × r' + ω × (ω × r))`
    — trennt sauber Relativ-, **Euler-**, **Coriolis-** und **Zentrifugalbeschleunigung**. -/
theorem inertialAcc_eq {Q : ℝ → Fin 3 → Fin 3 → ℝ} {ω α r v a : ℝ → Vec3} {t : ℝ}
    (hQ : ∀ i k : Fin 3, HasDerivAt (fun s => Q s i k) (matVec (Q t) (cross3 (ω t) (Pi.single k 1)) i) t)
    (hω : ∀ k : Fin 3, HasDerivAt (fun s => ω s k) (α t k) t)
    (hr : ∀ k : Fin 3, HasDerivAt (fun s => r s k) (v t k) t)
    (hv : ∀ k : Fin 3, HasDerivAt (fun s => v s k) (a t k) t) :
    ∀ i : Fin 3, HasDerivAt (fun s => matVec (Q s) (fun k => v s k + cross3 (ω s) (r s) k) i)
      (matVec (Q t) (fun k =>
        a t k + cross3 (α t) (r t) k + 2 * cross3 (ω t) (v t) k +
          cross3 (ω t) (cross3 (ω t) (r t)) k) i) t := by
  let w : ℝ → Vec3 := fun s k => v s k + cross3 (ω s) (r s) k
  let dw : ℝ → Vec3 := fun s k => a s k + cross3 (α s) (r s) k + cross3 (ω s) (v s) k
  have hdw : ∀ k : Fin 3, HasDerivAt (fun s => w s k) (dw t k) t := by
    intro k
    fin_cases k
    · have hcr := ((hω 1).mul (hr 2)).sub ((hω 2).mul (hr 1))
      exact ((hv 0).add hcr).congr_deriv (by simp [dw, cross3]; ring)
    · have hcr := ((hω 2).mul (hr 0)).sub ((hω 0).mul (hr 2))
      exact ((hv 1).add hcr).congr_deriv (by simp [dw, cross3]; ring)
    · have hcr := ((hω 0).mul (hr 1)).sub ((hω 1).mul (hr 0))
      exact ((hv 2).add hcr).congr_deriv (by simp [dw, cross3]; ring)
  intro i
  have hstep := hasDerivAt_matVec hQ hdw i
  refine hstep.congr_deriv ?_
  simp only [matVec, dw, w, cross3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-! ## Ebene Born–Langevin-Metrik & instantaner Sagnac-Effekt -/

noncomputable def bornGtt (ω R c : ℝ) : ℝ := 1 - (ω * R / c) ^ 2
noncomputable def bornGtphi (ω R c : ℝ) : ℝ := -(ω * R ^ 2 / c)
def bornGphiphi (R : ℝ) : ℝ := -(R ^ 2)

/-- Die `(ct, φ)`-Determinante der Born–Langevin-Metrik ist exakt `-R²` (unabhängig von `ω`). -/
theorem born_metric_det_2d (ω R c : ℝ) :
    bornGtt ω R c * bornGphiphi R - bornGtphi ω R c ^ 2 = -(R ^ 2) := by
  unfold bornGtt bornGphiphi bornGtphi
  ring

/-- Nullbedingung `ds² = 0` auf dem Ring `r = R, z = 0` in Vorwärts- und Rückwärtsrichtung:
    `dt_+ = R / (c - ω R)` und `dt_- = R / (c + ω R)` liefern exakt die instantane
    Sagnac-Umlaufdifferenz `2π (dt_+ - dt_-) = 4π ω R² / (c² - ω² R²)`. -/
theorem born_null_sagnac_dt {ω R c : ℝ} (hc : 0 < c) (hβ : |ω * R| < c) :
    let dtP := R / (c - ω * R)
    let dtM := R / (c + ω * R)
    bornGtt ω R c * (c * dtP) ^ 2 + 2 * bornGtphi ω R c * (c * dtP) * 1 + bornGphiphi R * 1 ^ 2 = 0 ∧
    bornGtt ω R c * (c * dtM) ^ 2 + 2 * bornGtphi ω R c * (c * dtM) * (-1) + bornGphiphi R * (-1) ^ 2 = 0 ∧
    2 * Real.pi * (dtP - dtM) = 4 * Real.pi * ω * R ^ 2 / (c ^ 2 - ω ^ 2 * R ^ 2) := by
  have hm : 0 < c - ω * R := by linarith [(abs_lt.mp hβ).2]
  have hp : 0 < c + ω * R := by linarith [(abs_lt.mp hβ).1]
  refine ⟨?_, ?_, ?_⟩
  · unfold bornGtt bornGtphi bornGphiphi; field_simp [hc.ne', hm.ne']; ring
  · unfold bornGtt bornGtphi bornGphiphi; field_simp [hc.ne', hp.ne']; ring
  · have hden : c ^ 2 - ω ^ 2 * R ^ 2 = (c - ω * R) * (c + ω * R) := by ring
    change 2 * Real.pi * (R / (c - ω * R) - R / (c + ω * R)) =
      4 * Real.pi * ω * R ^ 2 / (c ^ 2 - ω ^ 2 * R ^ 2)
    rw [hden, div_sub_div _ _ hm.ne' hp.ne']
    ring

/-- Ruhende Ringuhr (`dφ = dr = dz = 0`): `dτ / dt = √(g_tt) = √(1 - β²)`. -/
theorem born_clock_rate_eq_D (ω R c : ℝ) :
    Real.sqrt (bornGtt ω R c) = Real.sqrt (1 - (ω * R / c) ^ 2) := rfl

/-- Nichtstationäre Sagnac-Phasenänderungsrate bei `ω'(t) = α(t)`. -/
theorem sagnac_phase_rate_nonstationary {A c lam : ℝ} {ω : ℝ → ℝ} {α t : ℝ}
    (hω : HasDerivAt ω α t) :
    HasDerivAt (fun s => (4 * Real.pi * A / (c * lam)) * ω s)
      ((4 * Real.pi * A / (c * lam)) * α) t :=
  hω.const_mul _

end SSZ.V26.NonStationary
