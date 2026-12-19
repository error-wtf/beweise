import Mathlib
import InertiaJacobian

/-!
# Dritte Route der Metrikrekonstruktion: die richtungsabhängige Uhrenrate

Für eine Metrik `g` (Index 0: Zeit, `x⁰ = ct`) hängt die quadrierte Uhrenrate eines Beobachters mit der
Koordinatengeschwindigkeit `v` ab durch

    D²(v) = −g₀₀ − (2/c)·Σᵢ g₀ᵢ vⁱ − (1/c²)·Σᵢⱼ gᵢⱼ vⁱ vʲ.

Dieses Modul beweist die algebraischen und differentialrechnenden Aussagen dieser dritten Route und hält sie
sauber getrennt von jeder physikalischen Hypothese:

* **Rekonstruktion.** `D²` legt `g₀₀`, `g₀ᵢ` und den symmetrischen Teil von `gᵢⱼ` fest (Zeitkomponente,
  Raum-Zeit-Kopplung, räumliche Metrik). Der *schiefe* Anteil von `gᵢⱼ` ist aus einer Uhrenrate nicht
  rekonstruierbar; für symmetrische Metriken ist die Rekonstruktion eindeutig (`clock_unique`).
* **Notwendigkeit.** Jede Uhrenrate aus einer Metrik ist ein Polynom zweiten Grades in `v`: die dritte
  Richtungsableitung verschwindet überall (`clockRateSq_iteratedDeriv_three`, `clockRateSq_quadratic`).
* **Konsistenz mit der Trägheitsroute.** In einer statischen Metrik `ds² = −A²c²dt² + hᵢⱼ dxⁱdxʲ` ist die
  Jacobimatrix des Impulses im Ruhezustand `(m/A)·h`; die Uhrenroute liefert denselben Tensor `h` aus den zweiten
  Ableitungen von `D²`. Die Übereinstimmung ist eine bedingte Identität: beide Routen setzen dieselbe Metrik
  voraus; keine von ihnen leitet die Metrik aus den Phasen her.

**Nicht bewiesen (offen, separat als OFFEN geführt):** die *Hinlänglichkeit* des Prüfkriteriums – dass nämlich
jede dreimal stetig differenzierbare Uhrenfunktion mit überall verschwindender dritter Richtungsableitung die
Uhrenrate einer symmetrischen Metrik ist (mehrdimensionale Taylor-Entwicklung; Aussage `clock_reconstruction` in
`WORK/skeletons/OFFEN_ClockReconstruction.lean`). Eine frühere Fassung dieses Textes behauptete, Notwendigkeit und
Hinlänglichkeit seien beide bewiesen; das war falsch.

Nicht behauptet: dass die SSZ eine Uhrenfunktion `D²` liefert, die das Kriterium erfüllt. HERMES / ZCode, 18.12.2026.
-/
open Matrix Real
open scoped Topology

set_option autoImplicit false

namespace CarmenCore.V25.ClockRoute

/-! ### Definitionen -/

/-- Raumzeit-Index eines räumlichen Index (`0` ist die Zeit). -/
noncomputable def sIdx (i : Fin 3) : Fin 4 := ⟨i + 1, Nat.succ_lt_succ i.isLt⟩

/-- Quadrierte Uhrenrate in der Metrik `g`: `D²(v) = −g₀₀ − (2/c)Σᵢ g₀ᵢvⁱ − (1/c²)Σᵢⱼ gᵢⱼvⁱvʲ`. -/
noncomputable def clockRateSq (g : Matrix (Fin 4) (Fin 4) ℝ) (c : ℝ) (v : Fin 3 → ℝ) : ℝ :=
  -(g 0 0) - (2 / c) * ∑ i, g 0 (sIdx i) * v i - (1 / c ^ 2) * ∑ i, ∑ j, g (sIdx i) (sIdx j) * v i * v j

/-- Symmetrisierte zweite Ableitung (Hesse-Matrix) einer Funktion über Polarisierung von Richtungsableitungen. -/
noncomputable def hessSym (F : (Fin 3 → ℝ) → ℝ) (i j : Fin 3) : ℝ :=
  (iteratedDeriv 2 (fun t : ℝ => F (t • (Pi.single i 1 + Pi.single j 1))) 0
    - iteratedDeriv 2 (fun t : ℝ => F (t • Pi.single i 1)) 0
    - iteratedDeriv 2 (fun t : ℝ => F (t • Pi.single j 1)) 0) / 2

/-- Statische Metrik `ds² = −A²c²dt² + hᵢⱼ dxⁱ dxʲ` (ohne Raum-Zeit-Terme). -/
noncomputable def staticMetric (A : ℝ) (h : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j =>
    Fin.cases (motive := fun _ => ℝ) (Fin.cases (motive := fun _ => ℝ) (-(A ^ 2)) (fun _ => 0) j)
      (fun i => Fin.cases (motive := fun _ => ℝ) 0 (fun j => h i j) j) i

/-- Impuls eines Teilchens der Masse `m` in der statischen Metrik: `p_i = m·(hv)_i / √(D²(v))`. -/
noncomputable def momentumStatic (m A : ℝ) (h : Matrix (Fin 3) (Fin 3) ℝ) (c : ℝ) (v : Fin 3 → ℝ) :
    Fin 3 → ℝ :=
  (m / Real.sqrt (clockRateSq (staticMetric A h) c v)) • (h *ᵥ v)

/-! ### Hilfssätze: Polynome zweiten Grades in einer Variablen -/

/-- Differential von `t ↦ a + b·t + q·t²`. -/
private theorem poly2_hasDerivAt (a b q t : ℝ) :
    HasDerivAt (fun x : ℝ => a + x * b + x ^ 2 * q) (b + 2 * q * t) t := by
  have h1 : HasDerivAt (fun x : ℝ => a + x * b + x ^ 2 * q)
      (0 + b * 1 + q * (↑2 * t ^ (2 - 1))) t := by
    refine ((hasDerivAt_const t a).add ((hasDerivAt_id t).const_mul b)).add ((hasDerivAt_pow 2 t).const_mul q)
      |>.congr_of_eventuallyEq (f₁ := fun x : ℝ => a + x * b + x ^ 2 * q) ?_
    filter_upwards with x
    simp only [Pi.add_apply, id_eq]
    ring
  exact h1.congr_deriv (by norm_num; ring)

/-- Erste Ableitung eines Polynoms zweiten Grades. -/
private theorem poly2_deriv (a b q t : ℝ) :
    deriv (fun x : ℝ => a + x * b + x ^ 2 * q) t = b + 2 * q * t := by
  exact (poly2_hasDerivAt a b q t).deriv

/-- Zweite Ableitung: die abgeleitete Funktion ist `t ↦ b + 2q·t`. -/
private theorem poly2_second (a b q t : ℝ) :
    HasDerivAt (deriv (fun x : ℝ => a + x * b + x ^ 2 * q)) (2 * q) t := by
  have h1 : HasDerivAt (fun x : ℝ => b + 2 * q * x) (2 * q) t := by
    have h0 := ((hasDerivAt_const t b).add ((hasDerivAt_id t).const_mul (2 * q))).congr_of_eventuallyEq
      (f₁ := fun x : ℝ => b + 2 * q * x) (Filter.Eventually.of_forall fun x => by simp only [Pi.add_apply, id_eq])
    exact h0.congr_deriv (by ring)
  exact h1.congr_of_eventuallyEq (f₁ := deriv (fun x : ℝ => a + x * b + x ^ 2 * q))
    (Filter.Eventually.of_forall fun x => poly2_deriv a b q x)

/-- Abgeleitete Funktion der linearen Funktion `t ↦ b + 2q·t` ist konstant `2q`. -/
private theorem lin_deriv (b q x : ℝ) : deriv (fun y : ℝ => b + 2 * q * y) x = 2 * q := by
  have h0 := ((hasDerivAt_const x b).add ((hasDerivAt_id x).const_mul (2 * q))).congr_of_eventuallyEq
    (f₁ := fun y : ℝ => b + 2 * q * y) (Filter.Eventually.of_forall fun y => by simp only [Pi.add_apply, id_eq])
  exact h0.congr_deriv (by ring) |>.deriv

/-- Zweite abgeleitete Funktion eines Polynoms zweiten Grades: `2q`. -/
private theorem poly2_iteratedDeriv_two (a b q t : ℝ) :
    iteratedDeriv 2 (fun x : ℝ => a + x * b + x ^ 2 * q) t = 2 * q := by
  rw [show (2 : ℕ) = 1 + 1 by decide, iteratedDeriv_succ', iteratedDeriv_one]
  exact (poly2_second a b q t).deriv

/-- Dritte abgeleitete Funktion eines Polynoms zweiten Grades: `0`. -/
private theorem poly2_iteratedDeriv_three (a b q t : ℝ) :
    iteratedDeriv 3 (fun x : ℝ => a + x * b + x ^ 2 * q) t = 0 := by
  rw [show (3 : ℕ) = 1 + 1 + 1 by decide, iteratedDeriv_succ', iteratedDeriv_succ', iteratedDeriv_one]
  have e1 : deriv (fun x : ℝ => a + x * b + x ^ 2 * q) = fun x => b + 2 * q * x := funext (poly2_deriv a b q)
  have e2 : deriv (fun x : ℝ => b + 2 * q * x) = fun _ => 2 * q := funext (lin_deriv b q)
  rw [e1, e2]
  exact deriv_const _ _

/-! ### Hilfssätze: Summen über Basisvektoren, Konstanten aus Summen -/

/-- `Σₖ fₖ·eᵢₖ = fᵢ`. -/
private theorem sum_single (f : Fin 3 → ℝ) (i : Fin 3) : ∑ k, f k * (Pi.single i 1 : Fin 3 → ℝ) k = f i := by
  rw [Finset.sum_congr rfl fun k _ => by rw [Pi.single_apply, mul_ite, mul_one, mul_zero], Finset.sum_ite_eq',
]
  simp

/-- Doppelte Summe mit zwei Basisvektoren: `Σₖₗ Aₖₗ eᵢₖ eⱼₗ = Aᵢⱼ`. -/
private theorem sum_single2 (A : Fin 3 → Fin 3 → ℝ) (i j : Fin 3) :
    (∑ k : Fin 3, ∑ l : Fin 3, A k l * (Pi.single i 1 : Fin 3 → ℝ) k * (Pi.single j 1 : Fin 3 → ℝ) l) = A i j := by
  rw [show (∑ k : Fin 3, ∑ l : Fin 3, A k l * (Pi.single i 1 : Fin 3 → ℝ) k * (Pi.single j 1 : Fin 3 → ℝ) l)
      = ∑ k : Fin 3, (A k j * (Pi.single i 1 : Fin 3 → ℝ) k) from
    Finset.sum_congr rfl fun k _ => sum_single (fun l => A k l * (Pi.single i 1 : Fin 3 → ℝ) k) j,
    sum_single (fun k => A k j) i]

/-- `Σᵢ fᵢ·(t·uᵢ) = t·Σᵢ fᵢ·uᵢ`. -/
private theorem sum_pull (t : ℝ) (f u : Fin 3 → ℝ) : (∑ i, f i * (t * u i)) = t * ∑ i, f i * u i := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- `Σᵢ fᵢ·t = t·Σᵢ fᵢ`. -/
private theorem sum_pull' (t : ℝ) (f : Fin 3 → ℝ) : (∑ i, f i * t) = t * ∑ i, f i := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => mul_comm (f i) t

/-- `Σᵢⱼ Xᵢⱼ·t = t·Σᵢⱼ Xᵢⱼ`. -/
private theorem sum2_pull (t : ℝ) (X : Fin 3 → Fin 3 → ℝ) : (∑ i, ∑ j, X i j * t) = t * ∑ i, ∑ j, X i j := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => sum_pull' t (X i)

/-- Uhrenfunktion entlang einer Geraden: Polynom zweiten Grades in `t`. -/
private theorem clock_line (g : Matrix (Fin 4) (Fin 4) ℝ) (c : ℝ) (v w : Fin 3 → ℝ) (t : ℝ) :
    clockRateSq g c (v + t • w) = clockRateSq g c v
      + t * (-(2 / c) * ∑ i, g 0 (sIdx i) * w i
          - (1 / c ^ 2) * ∑ i, ∑ j, g (sIdx i) (sIdx j) * (w i * v j + v i * w j))
      + t ^ 2 * (-(1 / c ^ 2) * ∑ i, ∑ j, g (sIdx i) (sIdx j) * w i * w j) := by
  simp only [clockRateSq, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_add, Finset.sum_add_distrib]
  rw [sum_pull t (fun i => g 0 (sIdx i)) w,
    show (∑ i : Fin 3, ∑ j : Fin 3, g (sIdx i) (sIdx j) * (t * w i) * v j)
        = ∑ i : Fin 3, ∑ j : Fin 3, (g (sIdx i) (sIdx j) * (w i * v j)) * t from
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring,
    sum2_pull t (fun i j => g (sIdx i) (sIdx j) * (w i * v j)),
    show (∑ i : Fin 3, ∑ j : Fin 3, g (sIdx i) (sIdx j) * v i * (t * w j))
        = ∑ i : Fin 3, ∑ j : Fin 3, (g (sIdx i) (sIdx j) * (v i * w j)) * t from
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring,
    sum2_pull t (fun i j => g (sIdx i) (sIdx j) * (v i * w j)),
    show (∑ i : Fin 3, ∑ j : Fin 3, g (sIdx i) (sIdx j) * (t * w i) * (t * w j))
        = ∑ i : Fin 3, ∑ j : Fin 3, (g (sIdx i) (sIdx j) * (w i * w j)) * t ^ 2 from
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring,
    sum2_pull (t ^ 2) (fun i j => g (sIdx i) (sIdx j) * (w i * w j))]
  ring

/-- Erste Ableitung im Ursprung entlang `w`: `−(2/c)·Σᵢ g₀ᵢ wⁱ`. -/
private theorem clock_deriv_line (g : Matrix (Fin 4) (Fin 4) ℝ) (c : ℝ) (w : Fin 3 → ℝ) :
    deriv (fun t : ℝ => clockRateSq g c (0 + t • w)) 0 = -(2 / c) * ∑ i, g 0 (sIdx i) * w i := by
  have e : (fun t : ℝ => clockRateSq g c (0 + t • w)) = fun t => clockRateSq g c (0 : Fin 3 → ℝ)
      + t * (-(2 / c) * ∑ i, g 0 (sIdx i) * w i
          - (1 / c ^ 2) * ∑ i, ∑ j, g (sIdx i) (sIdx j) * (w i * (0 : Fin 3 → ℝ) j + (0 : Fin 3 → ℝ) i * w j))
      + t ^ 2 * (-(1 / c ^ 2) * ∑ i, ∑ j, g (sIdx i) (sIdx j) * w i * w j) :=
    funext (clock_line g c 0 w)
  rw [e, poly2_deriv]
  simp

/-- Zweite Ableitung im Ursprung entlang `w`: `−(2/c²)·Σᵢⱼ gᵢⱼ wⁱwʲ`. -/
private theorem clock_second_line (g : Matrix (Fin 4) (Fin 4) ℝ) (c : ℝ) (w : Fin 3 → ℝ) :
    iteratedDeriv 2 (fun t : ℝ => clockRateSq g c (0 + t • w)) 0 = -(2 / c ^ 2) * ∑ i, ∑ j, g (sIdx i) (sIdx j) * w i * w j := by
  have e : (fun t : ℝ => clockRateSq g c (0 + t • w)) = fun t => clockRateSq g c (0 : Fin 3 → ℝ)
      + t * (-(2 / c) * ∑ i, g 0 (sIdx i) * w i
          - (1 / c ^ 2) * ∑ i, ∑ j, g (sIdx i) (sIdx j) * (w i * (0 : Fin 3 → ℝ) j + (0 : Fin 3 → ℝ) i * w j))
      + t ^ 2 * (-(1 / c ^ 2) * ∑ i, ∑ j, g (sIdx i) (sIdx j) * w i * w j) :=
    funext (clock_line g c 0 w)
  rw [e, poly2_iteratedDeriv_two]
  ring

/-- Die Doppelsumme längs `eᵢ + eⱼ`. -/
private theorem clock_quad_add (g : Matrix (Fin 4) (Fin 4) ℝ) (i j : Fin 3) :
    (∑ k : Fin 3, ∑ l : Fin 3, g (sIdx k) (sIdx l) * (Pi.single i (1 : ℝ) + Pi.single j (1 : ℝ) : Fin 3 → ℝ) k *
      (Pi.single i (1 : ℝ) + Pi.single j (1 : ℝ) : Fin 3 → ℝ) l) =
      g (sIdx i) (sIdx i) + g (sIdx i) (sIdx j) + g (sIdx j) (sIdx i) + g (sIdx j) (sIdx j) := by
  simp only [Pi.add_apply, add_mul, mul_add, Finset.sum_add_distrib]
  rw [sum_single2 (fun k l => g (sIdx k) (sIdx l)) i i, sum_single2 (fun k l => g (sIdx k) (sIdx l)) i j,
    sum_single2 (fun k l => g (sIdx k) (sIdx l)) j i, sum_single2 (fun k l => g (sIdx k) (sIdx l)) j j]
  ring

/-- Komponenten der statischen Metrik. -/
private theorem staticMetric_00 (A : ℝ) (h : Matrix (Fin 3) (Fin 3) ℝ) : staticMetric A h 0 0 = -(A ^ 2) := by
  simp [staticMetric]

private theorem staticMetric_0s (A : ℝ) (h : Matrix (Fin 3) (Fin 3) ℝ) (i : Fin 3) :
    staticMetric A h 0 (sIdx i) = 0 := by
  simp [staticMetric, sIdx]

private theorem staticMetric_s0 (A : ℝ) (h : Matrix (Fin 3) (Fin 3) ℝ) (i : Fin 3) :
    staticMetric A h (sIdx i) 0 = 0 := by
  simp [staticMetric, sIdx]

private theorem staticMetric_ss (A : ℝ) (h : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) :
    staticMetric A h (sIdx i) (sIdx j) = h i j := by
  simp [staticMetric, sIdx]

/-- Uhrenrate der statischen Metrik (keine Raum-Zeit-Terme), Punktform. -/
private theorem clockRateSq_static_pt (A c : ℝ) (h : Matrix (Fin 3) (Fin 3) ℝ) (v : Fin 3 → ℝ) :
    clockRateSq (staticMetric A h) c v = A ^ 2 - (1 / c ^ 2) * ∑ i, ∑ j, h i j * v i * v j := by
  simp only [clockRateSq, staticMetric_00, staticMetric_0s, staticMetric_ss, zero_mul, Finset.sum_const_zero,
    mul_zero, sub_zero, neg_neg]

/-! ### Notwendigkeit: Uhrenraten von Metriken sind quadratisch -/

theorem clockRateSq_iteratedDeriv_three (g : Matrix (Fin 4) (Fin 4) ℝ) (c : ℝ) (v w : Fin 3 → ℝ) (t : ℝ) :
    iteratedDeriv 3 (fun s : ℝ => clockRateSq g c (v + s • w)) t = 0 := by
  rw [funext fun s => clock_line g c v w s]
  exact poly2_iteratedDeriv_three _ _ _ _

/-! ### Rekonstruktion der Komponenten -/

/-- Zeitkomponente: `g₀₀ = −D²(0)`. -/
theorem g00_of_clock (g : Matrix (Fin 4) (Fin 4) ℝ) (c : ℝ) : g 0 0 = -(clockRateSq g c 0) := by
  have h1 : (∑ i : Fin 3, g 0 (sIdx i) * (0 : ℝ)) = 0 := by simp
  have h2 : (∑ i : Fin 3, ∑ j : Fin 3, g (sIdx i) (sIdx j) * (0 : ℝ) * (0 : ℝ)) = 0 := by simp
  simp only [clockRateSq, Pi.zero_apply]
  rw [h1, h2]
  ring

/-- Raum-Zeit-Kopplung: `g₀ᵢ = −(c/2)·∂D²/∂vⁱ` im Ursprung. -/
theorem g0i_of_clock (g : Matrix (Fin 4) (Fin 4) ℝ) (c : ℝ) (hc : c ≠ 0) (i : Fin 3) :
    g 0 (sIdx i) = -(c / 2) * deriv (fun t : ℝ => clockRateSq g c (t • Pi.single i 1)) 0 := by
  have e : (fun t : ℝ => clockRateSq g c (t • Pi.single i 1)) =
      fun t => clockRateSq g c (0 + t • Pi.single i 1) := funext fun t => by rw [zero_add]
  rw [e, clock_deriv_line, sum_single]
  field_simp [hc]

/-- Diagonale räumliche Komponente: `gᵢᵢ = −(c²/2)·∂²D²/∂vⁱ²` im Ursprung. -/
theorem gii_of_clock (g : Matrix (Fin 4) (Fin 4) ℝ) (c : ℝ) (hc : c ≠ 0) (i : Fin 3) :
    g (sIdx i) (sIdx i) = -(c ^ 2 / 2) * iteratedDeriv 2 (fun t : ℝ => clockRateSq g c (t • Pi.single i 1)) 0 := by
  have e : (fun t : ℝ => clockRateSq g c (t • Pi.single i 1)) =
      fun t => clockRateSq g c (0 + t • Pi.single i 1) := funext fun t => by rw [zero_add]
  rw [e, clock_second_line, sum_single2]
  field_simp [hc]

/-- Räumliche Metrik, allgemein: aus `D²` folgt der symmetrische Teil `½(gᵢⱼ + gⱼᵢ)`; der schiefe Anteil ist
aus einer Uhrenrate nicht rekonstruierbar. -/
theorem gij_sym_of_clock (g : Matrix (Fin 4) (Fin 4) ℝ) (c : ℝ) (hc : c ≠ 0) (i j : Fin 3) :
    (g (sIdx i) (sIdx j) + g (sIdx j) (sIdx i)) / 2 = -(c ^ 2 / 2) * hessSym (clockRateSq g c) i j := by
  have e0 : (fun t : ℝ => clockRateSq g c (t • (Pi.single i 1 + Pi.single j 1))) =
      fun t => clockRateSq g c (0 + t • (Pi.single i 1 + Pi.single j 1)) := funext fun t => by rw [zero_add]
  have e1 : (fun t : ℝ => clockRateSq g c (t • Pi.single i 1)) =
      fun t => clockRateSq g c (0 + t • Pi.single i 1) := funext fun t => by rw [zero_add]
  have e2 : (fun t : ℝ => clockRateSq g c (t • Pi.single j 1)) =
      fun t => clockRateSq g c (0 + t • Pi.single j 1) := funext fun t => by rw [zero_add]
  unfold hessSym
  rw [e0, e1, e2, clock_second_line, clock_second_line, clock_second_line, clock_quad_add, sum_single2, sum_single2]
  field_simp [hc]
  ring

/-- Für symmetrische Metriken: `gᵢⱼ = −(c²/2)·∂²D²/∂vⁱ∂vʲ`. -/
theorem gij_of_clock (g : Matrix (Fin 4) (Fin 4) ℝ) (c : ℝ) (hc : c ≠ 0) (hg : gᵀ = g) (i j : Fin 3) :
    g (sIdx i) (sIdx j) = -(c ^ 2 / 2) * hessSym (clockRateSq g c) i j := by
  have e : ∀ a b : Fin 4, g a b = g b a := by
    intro a b
    rw [← Matrix.transpose_apply g b a, hg]
  rw [← gij_sym_of_clock g c hc i j, e (sIdx j) (sIdx i)]
  ring

/-- Eindeutigkeit: zwei symmetrische Metriken mit gleicher Uhrenrate sind gleich. -/
theorem clock_unique (g g' : Matrix (Fin 4) (Fin 4) ℝ) (c : ℝ) (hc : c ≠ 0) (hg : gᵀ = g) (hg' : g'ᵀ = g')
    (h : ∀ v : Fin 3 → ℝ, clockRateSq g c v = clockRateSq g' c v) : g = g' := by
  have eF : clockRateSq g c = clockRateSq g' c := funext h
  have e00 : g 0 0 = g' 0 0 := by rw [g00_of_clock g c, g00_of_clock g' c, h 0]
  have e0i : ∀ i, g 0 (sIdx i) = g' 0 (sIdx i) := by
    intro i
    rw [g0i_of_clock g c hc i, g0i_of_clock g' c hc i, ← eF]
  have eij : ∀ i j, g (sIdx i) (sIdx j) = g' (sIdx i) (sIdx j) := by
    intro i j
    rw [gij_of_clock g c hc hg i j, gij_of_clock g' c hc hg' i j, ← eF]
  ext a b
  refine Fin.cases ?_ (fun i => ?_) a
  · refine Fin.cases ?_ (fun j => ?_) b
    · exact e00
    · exact e0i j
  · refine Fin.cases ?_ (fun j => ?_) b
    · show g (sIdx i) 0 = g' (sIdx i) 0
      have h1 : g (sIdx i) 0 = g 0 (sIdx i) := by rw [← Matrix.transpose_apply g 0 (sIdx i), hg]
      have h2 : g' (sIdx i) 0 = g' 0 (sIdx i) := by rw [← Matrix.transpose_apply g' 0 (sIdx i), hg']
      rw [h1, h2]
      exact e0i i
    · exact eij i j

/-- Ein rein schiefer räumlicher Anteil (`Sᵀ = −S`) ist für die Uhrenrate unsichtbar: `D²(v) = A²`. -/
theorem skew_invisible (A c : ℝ) (S : Matrix (Fin 3) (Fin 3) ℝ) (hS : Sᵀ = -S) (v : Fin 3 → ℝ) :
    clockRateSq (staticMetric A S) c v = A ^ 2 := by
  have hji : ∀ i j : Fin 3, S j i = -S i j := by
    intro i j
    have hh : Sᵀ i j = -S i j := by rw [hS]; simp
    rw [Matrix.transpose_apply] at hh
    exact hh
  have key : (∑ i : Fin 3, ∑ j : Fin 3, S i j * v i * v j) = ∑ i : Fin 3, ∑ j : Fin 3, -(S i j * v i * v j) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hji i j]; ring
  simp only [Finset.sum_neg_distrib] at key
  have hzero : (∑ i : Fin 3, ∑ j : Fin 3, S i j * v i * v j) = 0 := by linarith
  rw [clockRateSq_static_pt, hzero]
  ring

/-- Notwendigkeit in Komponentenform: Für eine Uhrenfunktion aus einer Metrik gilt `D²(v) = D²(0) + ∇D²·v + …`
als Polynom zweiten Grades. -/
theorem clockRateSq_quadratic (g : Matrix (Fin 4) (Fin 4) ℝ) (c : ℝ) (v : Fin 3 → ℝ) :
    clockRateSq g c v = clockRateSq g c 0 - (2 / c) * ∑ i, g 0 (sIdx i) * v i
      - (1 / c ^ 2) * ∑ i, ∑ j, g (sIdx i) (sIdx j) * v i * v j := by
  have h1 : (∑ i : Fin 3, g 0 (sIdx i) * (0 : ℝ)) = 0 := by simp
  have h2 : (∑ i : Fin 3, ∑ j : Fin 3, g (sIdx i) (sIdx j) * (0 : ℝ) * (0 : ℝ)) = 0 := by simp
  simp only [clockRateSq, Pi.zero_apply]
  rw [h1, h2]
  ring

/-! ### Konsistenz mit der Trägheitsroute (statische Metrik) -/

theorem staticMetric_transpose (A : ℝ) (h : Matrix (Fin 3) (Fin 3) ℝ) :
    (staticMetric A h)ᵀ = staticMetric A (hᵀ) := by
  ext a b
  refine Fin.cases ?_ (fun i => ?_) a
  · refine Fin.cases ?_ (fun j => ?_) b
    · show staticMetric A h 0 0 = staticMetric A hᵀ 0 0
      rw [staticMetric_00, staticMetric_00]
    · show staticMetric A h (sIdx j) 0 = staticMetric A hᵀ 0 (sIdx j)
      rw [staticMetric_s0, staticMetric_0s]
  · refine Fin.cases ?_ (fun j => ?_) b
    · show staticMetric A h 0 (sIdx i) = staticMetric A hᵀ (sIdx i) 0
      rw [staticMetric_0s, staticMetric_s0]
    · show staticMetric A h (sIdx j) (sIdx i) = staticMetric A hᵀ (sIdx i) (sIdx j)
      rw [staticMetric_ss, staticMetric_ss, Matrix.transpose_apply]

theorem clockRateSq_static (A c : ℝ) (h : Matrix (Fin 3) (Fin 3) ℝ) (v : Fin 3 → ℝ) :
    clockRateSq (staticMetric A h) c v = A ^ 2 - (1 / c ^ 2) * ∑ i, ∑ j, h i j * v i * v j := by
  exact clockRateSq_static_pt A c h v

/-- Trägheitsroute: Jacobimatrix des Impulses im Koordinatenruhezustand ist `(m/A)·h`. -/
theorem momentumStatic_fderiv (m A c : ℝ) (h : Matrix (Fin 3) (Fin 3) ℝ) (hc : c ≠ 0) (hA : 0 < A) :
    HasFDerivAt (momentumStatic m A h c) (LinearMap.toContinuousLinearMap ((m / A) • Matrix.mulVecLin h)) 0 := by
  have lapseAt_eq : ∀ (c' : ℝ) (x : Fin 3 → ℝ), CarmenCore.V25.lapseAt A h c' x =
      Real.sqrt (A ^ 2 - (1 / c' ^ 2) * ∑ i, ∑ j, h i j * x i * x j) := by
    intro c' x
    show Real.sqrt (A ^ 2 - (∑ i, ∑ j, h i j * x i * x j) / c' ^ 2) = _
    congr 1
    ring
  have key : ∀ c' : ℝ, 0 < c' → clockRateSq (staticMetric A h) c' = clockRateSq (staticMetric A h) c →
      HasFDerivAt (momentumStatic m A h c) (LinearMap.toContinuousLinearMap ((m / A) • Matrix.mulVecLin h)) 0 := by
    intro c' hc' heq
    have hfun : CarmenCore.V25.momentumStatic m A h c' =
        (fun v : Fin 3 → ℝ => (m / Real.sqrt (clockRateSq (staticMetric A h) c' v)) • (h *ᵥ v)) := by
      funext v
      show (m / CarmenCore.V25.lapseAt A h c' v) • (h *ᵥ v) = _
      rw [lapseAt_eq, clockRateSq_static_pt]
    have h0 := CarmenCore.V25.momentumStatic_hasFDerivAt_zero m A h c' hA hc'
    refine h0.congr_of_eventuallyEq (f₁ := momentumStatic m A h c) ?_ |>.congr_fderiv ?_
    · exact Filter.Eventually.of_forall fun v => by
        show momentumStatic m A h c v = CarmenCore.V25.momentumStatic m A h c' v
        rw [hfun, heq]
        rfl
    · rw [show Matrix.mulVecLin ((m / A) • h) = (m / A) • Matrix.mulVecLin h from by
        ext w i
        simp]
  rcases lt_or_gt_of_ne hc with hneg | hpos
  · exact key (-c) (neg_pos.mpr hneg) (by funext v; rw [clockRateSq_static_pt, clockRateSq_static_pt]; ring)
  · exact key c hpos rfl

/-- Uhrenroute: derselbe Tensor aus der Uhrenfunktion: `½(hᵢⱼ + hⱼᵢ) = −(c²/2)·∂ᵢ∂ⱼD²`. -/
theorem h_of_clock (A c : ℝ) (h : Matrix (Fin 3) (Fin 3) ℝ) (hc : c ≠ 0) (i j : Fin 3) :
    (h i j + h j i) / 2 = -(c ^ 2 / 2) * hessSym (clockRateSq (staticMetric A h) c) i j := by
  rw [← gij_sym_of_clock (staticMetric A h) c hc i j, staticMetric_ss, staticMetric_ss]

/-- Konsistenz der beiden Routen: `(A/m)·∂p/∂v|₀` (Trägheit) und `−(c²/2)·Hesse(D²)` (Uhr) liefern denselben
Tensor — eine bedingte Identität unter der vorausgesetzten statischen Metrik, keine Herleitung der Metrik. -/
theorem inertia_clock_agree (m A c : ℝ) (h : Matrix (Fin 3) (Fin 3) ℝ) (hc : c ≠ 0) (hA : 0 < A) (hm : m ≠ 0)
    (hsymm : hᵀ = h) (i j : Fin 3) :
    (A / m) * (fderiv ℝ (momentumStatic m A h c) 0 (Pi.single i 1)) j =
      -(c ^ 2 / 2) * hessSym (clockRateSq (staticMetric A h) c) i j := by
  have e : h i j = h j i := by
    rw [← Matrix.transpose_apply h i j, hsymm]
  have h1 : (LinearMap.toContinuousLinearMap ((m / A) • Matrix.mulVecLin h)) (Pi.single i 1) = (m / A) • (fun k => h k i) := by
    rw [LinearMap.coe_toContinuousLinearMap', LinearMap.smul_apply, Matrix.mulVecLin_apply]
    congr 1
    funext k
    simp [Matrix.mulVec, dotProduct, sum_single]
  rw [(momentumStatic_fderiv m A c h hc hA).fderiv, h1, Pi.smul_apply, smul_eq_mul, ← h_of_clock A c h hc i j, e]
  field_simp [ne_of_gt hA, hm]
  ring

end CarmenCore.V25.ClockRoute
