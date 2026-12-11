/-
  DISCRETE LAPLACIAN EXACT — MSD2-F1-Stencil, geprueftes Symbol, Konstantmodus,
  diskrete Quellenbindung.

  Mandat: WORKSTATE mathverify-physics-scope §11.2 (Quellenstencil identifizieren;
  aus dem Symbol allein nicht auf dessen Ursprung schliessen) und §§12-13
  (vorhandene Mechanismen/Quellen zuordnen; keine wechselseitige Identifizierung
  von Walk-Psi, Segmentfeld Xi und Observablen; Norm, Ladung, Energie getrennt;
  ein Referenzwalk stuetzt keinen SSZ-Physikclaim).

  Quellen (gelesen, unverändert):
  - SSZ_FULL_AUDIT_20261105/extensions/mass_source_dynamics_v2_20261108/
    test_msd_v2.py L38-78: 9-Punkt-Stencil (Mitte c0, Achsen cx/cy, Diagonalen cd),
    Taylor-Bedingungen S0, S1a, S1b, S2aa, S2bb, S2ab; L104: 1D-Quellendynamik
    mit zyklischem (1,-2,1)-Stencil (np.roll).
  - REPORT.md MSD2 (F1): Symmetriefamilie cy = cx, c0 = -4*cd - 4*cy, cd frei.
  - extensions/mass_source_dynamics_v1_20261108/REPORT.md: Poisson-Statik
    c^2*L*zeta + kappa*q = 0; RB-MSD-001: Neumann (zyklisch) mit Summe(q) != 0
    inkompatibel; Dirichlet-Rand (zeta = 0 aussen) als Referenzkonstruktion
    (mass_source.py L126-135: Randzeilen = Einheitszeilen).
  - extensions/traversal_field_equation_v1_20261108/REPORT.md (TFE-T4):
    Massen-Gap omega(0) = theta/eps != 0 des REINEN WALKS.

  SCOPE (bindend): Dieses Modul beweist nur diskrete Identitaeten ueber Funktionen
  Fin n -> Real und skalare Symbol-Aussagen ueber Real.cos. KEINE globale
  Kontinuumsdynamik, keine Metrik- und kein Physikstatus-Claim. Die MSD2-F1-
  Ursprungsbehauptung (Symmetrie-Herleitung) wird hier STENCILSEITIG als
  Familien-Satz formalisiert; aus dem Symbol allein wird NICHT auf den Ursprung
  geschlossen (§11.2).

  Befund zur Baseline (Mathverify/SszFinal.lean L69-84, Theorem 6a/6b, unveraendert
  gelassen): Die Aussagen "4 - 2*cos k = 0 -> cos k >= 2" und "cos k != 2" sind
  als skalare Cosinus-Ungleichungen wahr (hier baseline_scalars_hold wiederholt).
  Das LABEL "MSD2-F1-Kern, 1D Laplace-Symbol" wird durch die Quelle WIDERLEGT:
  (1) das 1D-Quellen-Stencil (1,-2,1) hat das Symbol 2*cos k - 2 bzw. 2 - 2*cos k,
      dessen reelle Nullmenge GENAU der Konstantmodus k = 2*pi*Z ist;
  (2) 4 - 2*cos k hat an k = 0 den Wert 2, gehoert also zu keinem Stencil mit
      Gewichtssumme 0 und hat keinen Konstantmodus;
  (3) 4 - 2*cos k ist der 2D-5-Punkt-Symbolterm 4 - 2*cos kx - 2*cos ky mit
      GESTRICHEM ky-Anteil; die korrekte 1D-Einschraenkung ky = 0 gibt 2 - 2*cos kx.

  Vorpruefung: discrete/precontrol_discrete.py (SymPy, 10 PASS / 0 FAIL,
  SHA256 in discrete/SHA256SUMS_precontrol).

  Kein sorry, kein neues Axiom. Toolchain leanprover/lean4:v4.35.0-rc4,
  gepinnte Mathlib 2da3ab0a20dc0c66f56a557e37df39f7d36cb953.
-/
import Mathlib

namespace DiscreteLaplacianExact

/- ==========================================================================
   A. Zyklische Gitter-Indizes: next / prev als explizite Konstruktionen
   (keine Fin-Addition, da OfNat (Fin n) 1 fuer variables n nicht existiert).
   Quelle der 1D-Zyklik: test_msd_v2.py L104 (np.roll-Konvention).
   ========================================================================== -/

variable {n : ℕ} (hn : 0 < n)

/-- Nachfolger-Index auf dem zyklischen Gitter Fin n. -/
def next (i : Fin n) : Fin n := ⟨(i.val + 1) % n, Nat.mod_lt _ hn⟩

/-- Vorgaenger-Index auf dem zyklischen Gitter Fin n. -/
def prev (i : Fin n) : Fin n := ⟨(i.val + n - 1) % n, Nat.mod_lt _ hn⟩

theorem next_val_lt (i : Fin n) (h : i.val + 1 < n) : (next hn i).val = i.val + 1 :=
  Nat.mod_eq_of_lt h

theorem next_val_wrap (i : Fin n) (h : i.val + 1 = n) : (next hn i).val = 0 := by
  show (i.val + 1) % n = 0
  rw [h, Nat.mod_self]

theorem prev_val_lt (i : Fin n) (h : 0 < i.val) : (prev hn i).val = i.val - 1 := by
  show (i.val + n - 1) % n = i.val - 1
  have hshift : i.val + n - 1 = (i.val - 1) + n := by omega
  have hmul : (i.val - 1) + n = (i.val - 1) + n * 1 := by ring
  rw [hshift, hmul, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by have := i.isLt; omega)]

theorem prev_val_wrap (i : Fin n) (h : i.val = 0) : (prev hn i).val = n - 1 := by
  show (i.val + n - 1) % n = n - 1
  rw [h, Nat.zero_add]
  exact Nat.mod_eq_of_lt (by omega)

theorem next_prev (i : Fin n) : next hn (prev hn i) = i := by
  have hi := i.isLt
  apply Fin.ext
  show ((prev hn i).val + 1) % n = i.val
  rcases Nat.eq_zero_or_pos i.val with hc | hc
  · rw [prev_val_wrap hn i hc]
    have hsucc : n - 1 + 1 = n := by omega
    rw [hsucc, Nat.mod_self, hc]
  · rw [prev_val_lt hn i hc]
    have hsucc : i.val - 1 + 1 = i.val := by omega
    rw [hsucc, Nat.mod_eq_of_lt hi]

theorem prev_next (i : Fin n) : prev hn (next hn i) = i := by
  have hi := i.isLt
  apply Fin.ext
  show ((next hn i).val + n - 1) % n = i.val
  rcases Nat.lt_or_ge (i.val + 1) n with hc | hc
  · rw [next_val_lt hn i hc]
    have hshift : i.val + 1 + n - 1 = i.val + n := by omega
    have hmul : i.val + n = i.val + n * 1 := by ring
    rw [hshift, hmul, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi]
  · have heq : i.val + 1 = n := by omega
    rw [next_val_wrap hn i heq, Nat.zero_add]
    have hival : i.val = n - 1 := by omega
    rw [hival]
    exact Nat.mod_eq_of_lt (by omega)

/-- Die Rotation next ist eine Bijektion des zyklischen Gitters. -/
def rotE : Fin n ≃ Fin n where
  toFun := next hn
  invFun := prev hn
  left_inv := prev_next hn
  right_inv := next_prev hn

theorem sum_next (u : Fin n → ℝ) : ∑ i, u (next hn i) = ∑ i, u i :=
  Fintype.sum_equiv (rotE hn) (fun i => u (next hn i)) u (fun _ => rfl)

theorem sum_prev (u : Fin n → ℝ) : ∑ i, u (prev hn i) = ∑ i, u i := by
  have h : ∀ x, u x = u (prev hn (next hn x)) := by
    intro x
    rw [prev_next hn x]
  exact (Fintype.sum_equiv (rotE hn) u (fun j => u (prev hn j)) h).symm

/- ==========================================================================
   B. Der MSD2-Quellen-Stencil (1,-2,1), zyklisch (test_msd_v2.py L104:
   qq + 0.15 * (roll(qq,1) - 2*qq + roll(qq,-1))) und seine erste Differenz.
   ========================================================================== -/

/-- Erste zyklische Differenz d(i) = u(next i) - u(i). -/
def cyclicDelta (u : Fin n → ℝ) (i : Fin n) : ℝ := u (next hn i) - u i

/-- Der zyklische zweite Differenzen-Operator (1,-2,1). -/
def secondDiff (u : Fin n → ℝ) (i : Fin n) : ℝ :=
  u (next hn i) - 2 * u i + u (prev hn i)

theorem secondDiff_eq_delta (u : Fin n → ℝ) (i : Fin n) :
    secondDiff hn u i = cyclicDelta hn u i - cyclicDelta hn u (prev hn i) := by
  simp only [secondDiff, cyclicDelta, next_prev]
  ring

/-- KONSTANTMODUS (positiv): der zyklische Stencil arteffet jede Konstante. -/
theorem secondDiff_const (c : ℝ) (i : Fin n) : secondDiff hn (fun _ => c) i = 0 := by
  simp only [secondDiff]
  ring

/-- TELESKOPSUMME: die Summe des Stencils ueber alle Gitterzellen verschwindet. -/
theorem sum_secondDiff (u : Fin n → ℝ) : ∑ i, secondDiff hn u i = 0 := by
  have h : ∀ i : Fin n, secondDiff hn u i
      = cyclicDelta hn u i - cyclicDelta hn u (prev hn i) :=
    fun i => secondDiff_eq_delta hn u i
  rw [Finset.sum_congr rfl (fun i _ => h i), Finset.sum_sub_distrib, sum_prev]
  ring

/- ==========================================================================
   C. Vollstaendiger Kern und diskrete Quellenbindung (RB-MSD-001).
   ========================================================================== -/

/-- Rotationserzeugung: d i = d (prev i) fuer alle i macht d konstant. -/
theorem delta_all_eq (d : Fin n → ℝ) (h : ∀ i, d i = d (prev hn i)) :
    ∀ i j : Fin n, d i = d j := by
  have key : ∀ (k : ℕ) (i : Fin n), i.val = k → d ⟨0, hn⟩ = d i := by
    intro k
    induction k with
    | zero =>
        intro i hi
        have hi0 : i = ⟨0, hn⟩ := Fin.ext (by omega)
        rw [hi0]
    | succ k ih =>
        intro i hi
        have hi1 : 0 < i.val := by omega
        have hlt : i.val - 1 < n := by omega
        have hprev : prev hn i = ⟨i.val - 1, hlt⟩ :=
          Fin.ext (by rw [prev_val_lt hn i hi1])
        have h1 := ih ⟨i.val - 1, hlt⟩
          (by have hveq : (⟨i.val - 1, hlt⟩ : Fin n).val = i.val - 1 := rfl
              omega)
        have h2 : d i = d ⟨i.val - 1, hlt⟩ := by rw [← hprev]; exact h i
        exact h1.trans h2.symm
  intro i j
  exact (key i.val i rfl).symm.trans (key j.val j rfl)

/-- Der Kern des zyklischen (1,-2,1)-Stencils besteht GENAU aus den Konstanten. -/
theorem secondDiff_zero_const (u : Fin n → ℝ) (h : ∀ i, secondDiff hn u i = 0) :
    ∀ i j : Fin n, u i = u j := by
  have hd : ∀ i, cyclicDelta hn u i = cyclicDelta hn u (prev hn i) := by
    intro i
    have hsd := secondDiff_eq_delta hn u i
    rw [h i] at hsd
    linarith
  have hall := delta_all_eq hn _ hd
  have hrecur : ∀ i, u i = u (prev hn i) + cyclicDelta hn u (prev hn i) := by
    intro i
    have hpn : cyclicDelta hn u (prev hn i) = u i - u (prev hn i) := by
      have h2 : cyclicDelta hn u (prev hn i)
          = u (next hn (prev hn i)) - u (prev hn i) := rfl
      rw [h2, next_prev]
    have hsd := secondDiff_eq_delta hn u i
    rw [h i] at hsd
    linarith
  have hu : ∀ (k : ℕ) (i : Fin n), i.val = k →
      u i = u ⟨0, hn⟩ + (k : ℝ) * cyclicDelta hn u ⟨0, hn⟩ := by
    intro k
    induction k with
    | zero =>
        intro i hi
        have hi0 : i = ⟨0, hn⟩ := Fin.ext (by omega)
        rw [hi0]
        norm_num
    | succ k ih =>
        intro i hi
        have hi1 : 0 < i.val := by omega
        have hlt : i.val - 1 < n := by omega
        have hprev : prev hn i = ⟨i.val - 1, hlt⟩ :=
          Fin.ext (by rw [prev_val_lt hn i hi1])
        have hstep := hrecur i
        rw [hprev] at hstep
        rw [hstep, ih ⟨i.val - 1, hlt⟩
          (by have hveq : (⟨i.val - 1, hlt⟩ : Fin n).val = i.val - 1 := rfl
              omega),
          hall ⟨i.val - 1, hlt⟩ ⟨0, hn⟩, Nat.cast_add, Nat.cast_one]
        ring
  have hm1 : prev hn ⟨0, hn⟩ = ⟨n - 1, by omega⟩ := by
    apply Fin.ext
    rw [prev_val_wrap hn ⟨0, hn⟩ rfl]
  have hcast : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
    have hsucc : Nat.succ (n - 1) = n := by omega
    have hc : (((n - 1 : ℕ).succ : ℕ) : ℝ) = ((n - 1 : ℕ) : ℝ) + 1 :=
      Nat.cast_succ (n - 1 : ℕ)
    rw [hsucc] at hc
    linarith
  have hlast : u ⟨0, hn⟩ = u ⟨0, hn⟩ + (n : ℝ) * cyclicDelta hn u ⟨0, hn⟩ := by
    have h1 := hrecur ⟨0, hn⟩
    rw [hm1] at h1
    have h2 := hu (n - 1) ⟨n - 1, by omega⟩ rfl
    have hA : u ⟨0, hn⟩
        = u ⟨0, hn⟩ + ((n - 1 : ℕ) : ℝ) * cyclicDelta hn u ⟨0, hn⟩
          + cyclicDelta hn u ⟨0, hn⟩ := by
      have step1 : u ⟨0, hn⟩
          = u ⟨n - 1, by omega⟩ + cyclicDelta hn u ⟨n - 1, by omega⟩ := h1
      have step2 : u ⟨n - 1, by omega⟩ + cyclicDelta hn u ⟨n - 1, by omega⟩
          = u ⟨0, hn⟩ + ((n - 1 : ℕ) : ℝ) * cyclicDelta hn u ⟨0, hn⟩
            + cyclicDelta hn u ⟨0, hn⟩ := by
        rw [h2, hall ⟨n - 1, by omega⟩ ⟨0, hn⟩]
      exact step1.trans step2
    have hB : u ⟨0, hn⟩ + ((n - 1 : ℕ) : ℝ) * cyclicDelta hn u ⟨0, hn⟩
        + cyclicDelta hn u ⟨0, hn⟩
        = u ⟨0, hn⟩ + (n : ℝ) * cyclicDelta hn u ⟨0, hn⟩ := by
      linear_combination cyclicDelta hn u ⟨0, hn⟩ * hcast
    exact hA.trans hB
  have hzero : (n : ℝ) * cyclicDelta hn u ⟨0, hn⟩ = 0 := by linarith
  have hd0 : cyclicDelta hn u ⟨0, hn⟩ = 0 := by
    rcases mul_eq_zero.mp hzero with h' | h'
    · exact absurd h' (Nat.cast_ne_zero.mpr (by omega))
    · exact h'
  intro i j
  have hfi := hu i.val i rfl
  have hfj := hu j.val j rfl
  rw [hd0] at hfi hfj
  linarith

/-- QUELLENBINDUNG (RB-MSD-001, Notwendigkeit): die zyklische diskrete
    Poisson-Gleichung c^2 * L u + kappa * q = 0 ist nur loesbar, wenn die
    Quelle ladungsneutral ist: Summe(q) = 0. -/
theorem cyclic_poisson_source_neutral {c κ : ℝ} {u q : Fin n → ℝ} (hκ : κ ≠ 0)
    (h : ∀ i, c * c * secondDiff hn u i + κ * q i = 0) :
    ∑ i, q i = 0 := by
  have h0 : ∑ i, (c * c * secondDiff hn u i + κ * q i) = 0 :=
    Finset.sum_eq_zero (fun i _ => h i)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sum_secondDiff] at h0
  have key : κ * (∑ i, q i) = 0 := by simpa using h0
  rcases mul_eq_zero.mp key with h' | h'
  · exact absurd h' hκ
  · exact h'

/- ==========================================================================
   D. Das gepruefte Symbol des zyklischen (1,-2,1)-Stencils und die
   Baseline-Negativprobe (SszFinal.lean L69-84).
   ========================================================================== -/

/-- Symbol 2 - 2*cos k ist nichtnegativ (positive Konvention -h^2*Delta). -/
theorem symbol_nonneg (k : ℝ) : 0 ≤ 2 - 2 * Real.cos k := by
  have h := Real.cos_le_one k
  linarith

/-- Die Nullmenge des Symbols ist GENAU der Konstantmodus k = 2*pi*Z. -/
theorem symbol_eq_zero_iff (k : ℝ) :
    (2 - 2 * Real.cos k = 0 ↔ ∃ m : ℤ, (m : ℝ) * (2 * Real.pi) = k) := by
  constructor
  · intro h
    have hc : Real.cos k = 1 := by linarith
    exact (Real.cos_eq_one_iff k).mp hc
  · intro hm
    obtain ⟨m, hm'⟩ := hm
    have hc : Real.cos k = 1 := (Real.cos_eq_one_iff k).mpr ⟨m, hm'⟩
    linarith

/-- NEGATIVPROBE zur Baseline: 4 - 2*cos k ist streng positiv, hat also KEINE
    reelle Nullstelle und KEINEN Konstantmodus. -/
theorem wrong_symbol_strictly_positive (k : ℝ) : 2 ≤ 4 - 2 * Real.cos k := by
  have h := Real.cos_le_one k
  linarith

theorem wrong_symbol_ne_zero (k : ℝ) : 4 - 2 * Real.cos k ≠ 0 := by
  have h := wrong_symbol_strictly_positive k
  linarith

/-- Kontrast am Konstantmodus k = 0: echtes Symbol 0, Baseline-Symbol 2.
    Der Wert 2 gehoert zu keinem Stencil mit Gewichtssumme 0. -/
theorem constant_mode_contrast_baseline :
    (2 - 2 * Real.cos 0 : ℝ) = 0 ∧ (4 - 2 * Real.cos 0 : ℝ) = 2 := by
  norm_num [Real.cos_zero]

/-- Skalare Kerne der Baseline-Theoreme 6a/6b (wahr, aber ohne Laplace-Gehalt). -/
theorem baseline_scalars_hold (k : ℝ) (h : 4 - 2 * Real.cos k = 0) :
    Real.cos k ≥ 2 ∧ Real.cos k ≠ 2 := by
  refine ⟨?_, ?_⟩
  · have h1 : Real.cos k = 2 := by linarith
    linarith
  · intro hc
    have h1 : Real.cos k ≤ 1 := Real.cos_le_one k
    linarith

/- ==========================================================================
   E. MSD2-F1-Familie: 9-Punkt-Stencil (Mitte c0, Achsen cx/cy, Diagonalen cd),
   Taylor-Bedingungen wie in test_msd_v2.py L53-65.
   ========================================================================== -/

/-- Paritaet: der Achsen-Erstordnungsterm S1a verschwindet identisch. -/
theorem msd2_s1a_zero (c0 cx cy cd : ℝ) :
    c0 * 0 + cx * 1 + cx * (-1) + cy * 0 + cy * 0
      + cd * 1 + cd * (-1) + cd * (-1) + cd * 1 = 0 := by ring

/-- Paritaet: der Achsen-Erstordnungsterm S1b verschwindet identisch. -/
theorem msd2_s1b_zero (c0 cx cy cd : ℝ) :
    c0 * 0 + cx * 0 + cx * 0 + cy * 1 + cy * (-1)
      + cd * 1 + cd * (-1) + cd * 1 + cd * (-1) = 0 := by ring

/-- Paritaet: der Kreuzterm S2ab = Summe w*di*dj verschwindet identisch
    (diagonale Produkte 1-1-1+1 = 0); cd bleibt daher NICHT durch ihn
    eingeschraenkt. -/
theorem msd2_s2ab_zero (cd : ℝ) :
    cd * ((1 : ℝ) * 1) + cd * ((-1 : ℝ) * 1)
      + cd * ((1 : ℝ) * (-1)) + cd * ((-1 : ℝ) * (-1)) = 0 := by ring

/-- MSD2-F1-Familie: unter dem Konstantterm-Satz S0 = 0 und der Isotropie
    S2aa = S2bb gilt cy = cx und c0 = -4*cd - 4*cy; cd bleibt freier
    Diagonalen-Parameter (REPORT MSD2, Gate F1). Der 5-Punkt-Stencil ist das
    Familienmitglied cd = 0. -/
theorem msd2_f1_family (c0 cx cy cd : ℝ)
    (hS0 : c0 + 2 * cx + 2 * cy + 4 * cd = 0)
    (hIso : 2 * cx + 4 * cd = 2 * cy + 4 * cd) :
    cy = cx ∧ c0 = -4 * cd - 4 * cy ∧ c0 + 2 * cx + 2 * cy + 4 * cd = 0 := by
  refine ⟨?_, ?_, hS0⟩ <;> linarith

/-- KONSTANTMODUS der GESAMTEN MSD2-F1-Familie: die Gewichtssumme verschwindet,
    also arteffet der Stencil jede Konstante - unabhaengig von cd. -/
theorem msd2_family_const_mode (c0 cx cy cd c : ℝ) (h : cy = cx)
    (h0 : c0 = -4 * cd - 4 * cy) :
    c0 * c + 2 * (cx * c) + 2 * (cy * c) + 4 * (cd * c) = 0 := by
  subst h0; subst h; ring

/-- Generischer Konstantmodus: der Stencil-Wert auf einer Konstanten ist
    c * (Gewichtssumme); der Verschiebungsindex ist irrelevant. -/
theorem stencil_const_mode_value {κ : Type*} [Fintype κ] (offs : κ → Fin n)
    (w : κ → ℝ) (c : ℝ) :
    (∑ j, w j * (fun _ => c) (offs j)) = c * ∑ j, w j := by
  simp [Finset.mul_sum, mul_comm]

set_option linter.unusedVariables false in
/-- Ein Stencil arteffet genau dann alle Konstanten, wenn seine Gewichtssumme
    verschwindet (Stencil-Bindung des Konstantmodus an den Stencil, nicht an
    das Symbol allein). -/
theorem stencil_annihilates_const_iff {κ : Type*} [Fintype κ] (hn0 : 0 < n)
    (offs : κ → Fin n) (w : κ → ℝ) :
    (∑ j, w j = 0) ↔
      (∀ c : ℝ, ∀ i : Fin n, (∑ j, w j * (fun _ => c) (offs j)) = 0) := by
  constructor
  · intro h c _i
    rw [stencil_const_mode_value offs w c, h, mul_zero]
  · intro h
    have h1 := h 1 ⟨0, hn0⟩
    rw [stencil_const_mode_value offs w 1] at h1
    simpa using h1

/- ==========================================================================
   F. Dirichlet-Abgrenzung (MSD1-Referenz, mass_source.py L126-135: Randzeilen
   = Einheitszeilen; RB-MSD-001/002).
   ========================================================================== -/

/-- Eine Zeile des Dirichlet-Systems: Randzeile = Identitaetszeile, Innenzeile =
    zweite Differenz mit Nachbarn IM GITTER (kein Wrap). -/
def dirichletRow (u : Fin n → ℝ) (i : Fin n) : ℝ := by
  by_cases h : i.val = 0 ∨ i.val + 1 = n
  · exact u i
  · push Not at h
    have hb := i.isLt
    exact u ⟨i.val + 1, by omega⟩ - 2 * u i + u ⟨i.val - 1, by omega⟩

theorem dirichlet_const_mode_row (c : ℝ) (i : Fin n)
    (h : i.val = 0 ∨ i.val + 1 = n) : dirichletRow (fun _ => c) i = c := by
  unfold dirichletRow
  rw [dite_eq_left h]

/-- Die Konventionen sind strikt zu trennen: im Zyklischen liegt JEDE Konstante
    im Kern (secondDiff_const), im Dirichlet-Fall NUR die Nullkonstante. -/
theorem dirichlet_kernel_no_constants (hn0 : 0 < n) (c : ℝ)
    (h : ∀ i : Fin n, dirichletRow (fun _ => c) i = 0) : c = 0 := by
  have h0 := h ⟨0, hn0⟩
  rw [dirichlet_const_mode_row c ⟨0, hn0⟩ (Or.inl rfl)] at h0
  exact h0

/- ==========================================================================
   G. Gap-Abgrenzung (TFE-T4, §§12-13): Walk und Laplace-Stencil sind
   VERSCHIEDENE Operatoren; keine wechselseitige Identifikation. Der reine
   Walk hat keinen statischen k=0-Modus (Gap theta/eps != 0); das
   Laplace-Stencil HAT den statischen Konstantmodus (Symbolwert 0).
   ========================================================================== -/

/-- TFE-T4 (Walk): Massen-Gap am k = 0. -/
theorem walk_gap_at_zero (theta eps : ℝ) (hθ : theta ≠ 0) (hε : eps ≠ 0) :
    theta / eps ≠ 0 :=
  div_ne_zero hθ hε

/-- MSD2/MSD1 (Laplace-Stencil): Symbolwert am Konstantmodus ist 0. -/
theorem laplace_symbol_at_zero : (2 - 2 * Real.cos 0 : ℝ) = 0 := by
  norm_num [Real.cos_zero]

/- ==========================================================================
   H. Zertifikate
   ========================================================================== -/

#print axioms next_val_lt
#print axioms next_val_wrap
#print axioms prev_val_lt
#print axioms prev_val_wrap
#print axioms next_prev
#print axioms prev_next
#print axioms sum_next
#print axioms sum_prev
#print axioms secondDiff_const
#print axioms sum_secondDiff
#print axioms secondDiff_zero_const
#print axioms cyclic_poisson_source_neutral
#print axioms symbol_nonneg
#print axioms symbol_eq_zero_iff
#print axioms wrong_symbol_ne_zero
#print axioms constant_mode_contrast_baseline
#print axioms baseline_scalars_hold
#print axioms msd2_s1a_zero
#print axioms msd2_s1b_zero
#print axioms msd2_s2ab_zero
#print axioms msd2_f1_family
#print axioms msd2_family_const_mode
#print axioms stencil_const_mode_value
#print axioms stencil_annihilates_const_iff
#print axioms dirichlet_const_mode_row
#print axioms dirichlet_kernel_no_constants
#print axioms walk_gap_at_zero
#print axioms laplace_symbol_at_zero

end DiscreteLaplacianExact
