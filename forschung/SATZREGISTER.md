# Satzregister

Generiert aus den Typendateien des Replays ([belege/quittung.json](belege/quittung.json)) durch `tools/build_research_register.py`; `--check` läuft im Release-Tor (`tools/check_release.py`). Keine handgeschriebene Zeile. Je Satz der vom Kernel elaborierte Typ und die Axiome, von denen er abhängt, gelesen mit `Lean.collectAxioms`. Zugelassen sind nur `propext`, `Classical.choice` und `Quot.sound`; `sorry` und deklarierte Axiome sind ausgeschlossen. Die Axiombasis sagt nichts über die Tragweite der Voraussetzungen und über die physikalische Bedeutung – dazu [PRUEFSTAND.md](PRUEFSTAND.md) und [REGISTER.md](REGISTER.md).

Stand des Laufs: 14 Gruppen, 1917 diagnostizierte Theoreme, davon 14 in der Basisabhängigkeit (nicht in der Quittung gezählt: 1903 in den gezählten Modulen). Automatisch erzeugte Hilfssätze (z. B. `._proof_1`, `._simp_1_1`, `.eq_1`) stehen mit im Verzeichnis.

## Mathverify – Mathverify: Riemann-Hilbert-Ableitung, Lyapunov-, Schur- und PPN-Bausteine (Projektschnappschuss mit Korrektur-Overlay)

| Satz | Modul | Elaborierter Typ | Axiome |
|---|---|---|---|
| `ConstraintElim.dphi_direction_positive` | `Mathverify.ConstraintElim` | `∀ (a b c d e f : ℝ), 0 < c → 0 < Sylvester3x3.q3 a b c d e f 0 1 0` | propext, Classical.choice, Quot.sound |
| `ConstraintElim.nonzero_dphi_diag_blocks_projection` | `Mathverify.ConstraintElim` | `∀ (a b c d e f : ℝ), c ≠ 0 → ¬∀ (x y z : ℝ), Sylvester3x3.q3 a b c d e f x y z = Sylvester3x3.q3 a b c d e f x 0 z` | propext, Classical.choice, Quot.sound |
| `ConstraintElim.projection_invariant_iff` | `Mathverify.ConstraintElim` | `∀ (a b c d e f : ℝ), (∀ (x y z : ℝ), Sylvester3x3.q3 a b c d e f x y z = Sylvester3x3.q3 a b c d e f x 0 z) ↔ b = 0 ∧ c = 0 ∧ e = 0` | propext, Classical.choice, Quot.sound |
| `ZFactor._proof_1` | `Mathverify.E067A2Kinetic` | `(2 + 1).AtLeastTwo` | propext |
| `ZFactor._proof_2` | `Mathverify.E067A2Kinetic` | `(1 + 1).AtLeastTwo` | propext |
| `Z_at_10024` | `Mathverify.E067A2Kinetic` | `ZFactor (10024 / 10000) = 1 / (10024 / 10000) + 3 / (2 * (10024 / 10000) ^ 2)` | propext, Classical.choice, Quot.sound |
| `Z_pos_at_domain` | `Mathverify.E067A2Kinetic` | `0 < ZFactor (10024 / 10000)` | propext, Classical.choice, Quot.sound |
| `Z_pos_of_pos` | `Mathverify.E067A2Kinetic` | `∀ (F : ℝ), 0 < F → 0 < ZFactor F` | propext, Classical.choice, Quot.sound |
| `TotDeriv.a1._proof_1` | `Mathverify.E067B2A3Derivative` | `(1 + 1).AtLeastTwo` | propext |
| `TotDeriv.a1.eq_1` | `Mathverify.E067B2A3Derivative` | `∀ (r q : ℝ), TotDeriv.a1 r q = -r ^ 2 * q / 2` | propext, Classical.choice, Quot.sound |
| `TotDeriv.a3.eq_1` | `Mathverify.E067B2A3Derivative` | `∀ (r p F q : ℝ), TotDeriv.a3 r p F q = -p * TotDeriv.a1 r q / 2 - r * TotDeriv.a4 F q` | propext, Classical.choice, Quot.sound |
| `TotDeriv.a3_eq_closed` | `Mathverify.E067B2A3Derivative` | `∀ (r p F q : ℝ), TotDeriv.a3 r p F q = TotDeriv.a3closed r p F q` | propext, Classical.choice, Quot.sound |
| `TotDeriv.a3closed._proof_1` | `Mathverify.E067B2A3Derivative` | `(3 + 1).AtLeastTwo` | propext |
| `TotDeriv.a3closed.eq_1` | `Mathverify.E067B2A3Derivative` | `∀ (r p F q : ℝ), TotDeriv.a3closed r p F q = q * (p * r ^ 2 / 4 - r * F / 2)` | propext, Classical.choice, Quot.sound |
| `TotDeriv.a4.eq_1` | `Mathverify.E067B2A3Derivative` | `∀ (F q : ℝ), TotDeriv.a4 F q = F * q / 2` | propext, Classical.choice, Quot.sound |
| `TotDeriv.const_mul` | `Mathverify.E067B2A3Derivative` | `∀ (T : TotDeriv) (c x : ℝ), T.D c = 0 → T.D (c * x) = c * T.D x` | propext, Classical.choice, Quot.sound |
| `TotDeriv.deriv_a3_eq_closed` | `Mathverify.E067B2A3Derivative` | `∀ (T : TotDeriv) (r p F q : ℝ), T.D (TotDeriv.a3 r p F q) = T.D (TotDeriv.a3closed r p F q)` | propext, Classical.choice, Quot.sound |
| `TotDeriv.deriv_a3_prule` | `Mathverify.E067B2A3Derivative` | `∀ (T : TotDeriv) (r p F q : ℝ), T.D (TotDeriv.a3 r p F q) = -(T.D p * TotDeriv.a1 r q + p * T.D (TotDeriv.a1 r q)) / 2 - (T.D r * TotDeriv.a4 F q + r * T.D (TotDeriv.a4 F q))` | propext, Classical.choice, Quot.sound |
| `TotDeriv.deriv_a3closed_explicit` | `Mathverify.E067B2A3Derivative` | `∀ (T : TotDeriv) (r p F q : ℝ), T.D (TotDeriv.a3closed r p F q) = T.D q * (p * r ^ 2 / 4 - r * F / 2) + q * (T.D p * r ^ 2 / 4 + p * r * T.D r / 2 - T.D F * r / 2 - F * T.D r / 2)` | propext, Classical.choice, Quot.sound |
| `TotDeriv.deriv_forms_consistent` | `Mathverify.E067B2A3Derivative` | `∀ (T : TotDeriv) (r p F q : ℝ), -(T.D p * TotDeriv.a1 r q + p * T.D (TotDeriv.a1 r q)) / 2 - (T.D r * TotDeriv.a4 F q + r * T.D (TotDeriv.a4 F q)) = T.D q * (p * r ^ 2 / 4 - r * F / 2) + q * (T.D p * r ^ 2 / 4 + p * r * T.D r / 2 - T.D F * r / 2 - F * T.D r / 2)` | propext, Classical.choice, Quot.sound |
| `TotDeriv.deriv_scale_q1` | `Mathverify.E067B2A3Derivative` | `∀ (T : TotDeriv) (r p q : ℝ), T.D (q * (p * r ^ 2 / 4)) = T.D q * (p * r ^ 2 / 4) + q * (T.D p * r ^ 2 / 4 + p * r * T.D r / 2)` | propext, Classical.choice, Quot.sound |
| `TotDeriv.deriv_scale_q1._simp_1_1` | `Mathverify.E067B2A3Derivative` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 2] [NeZero 2], (2 = 0) = False` | propext |
| `TotDeriv.deriv_scale_q1._simp_1_2` | `Mathverify.E067B2A3Derivative` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 3] [NeZero 3], (3 = 0) = False` | propext |
| `TotDeriv.deriv_scale_q1._simp_1_3` | `Mathverify.E067B2A3Derivative` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 4] [NeZero 4], (4 = 0) = False` | propext |
| `TotDeriv.deriv_scale_q1._simp_1_4` | `Mathverify.E067B2A3Derivative` | `∀ {M₀ : Type u_1} [inst : Mul M₀] [inst_1 : Zero M₀] [NoZeroDivisors M₀] {a b : M₀}, a ≠ 0 → b ≠ 0 → (a * b = 0) = False` | propext |
| `TotDeriv.deriv_scale_q1._simp_1_5` | `Mathverify.E067B2A3Derivative` | `∀ {M₀ : Type u_1} [inst : MonoidWithZero M₀] {a : M₀} [IsReduced M₀] (n : ℕ), a ≠ 0 → (a ^ n = 0) = False` | propext |
| `TotDeriv.deriv_scale_q1._simp_1_6` | `Mathverify.E067B2A3Derivative` | `∀ {G₀ : Type u_3} [inst : GroupWithZero G₀] {a : G₀} (n : ℤ), a ≠ 0 → (a ^ n = 0) = False` | propext, Classical.choice, Quot.sound |
| `TotDeriv.deriv_scale_q1._simp_1_7` | `Mathverify.E067B2A3Derivative` | `∀ {R : Type u_1} [inst : AddMonoidWithOne R] [CharZero R] (n : ℕ), (↑n + 1 = 0) = False` | propext |
| `TotDeriv.deriv_scale_q2` | `Mathverify.E067B2A3Derivative` | `∀ (T : TotDeriv) (r F q : ℝ), T.D (q * (r * F / 2)) = T.D q * (r * F / 2) + q * (T.D r * F / 2 + r * T.D F / 2)` | propext, Classical.choice, Quot.sound |
| `TotDeriv.deriv_scale_q2._simp_1_1` | `Mathverify.E067B2A3Derivative` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 2] [NeZero 2], (2 = 0) = False` | propext |
| `TotDeriv.deriv_scale_q2._simp_1_2` | `Mathverify.E067B2A3Derivative` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 3] [NeZero 3], (3 = 0) = False` | propext |
| `TotDeriv.deriv_scale_q2._simp_1_3` | `Mathverify.E067B2A3Derivative` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 4] [NeZero 4], (4 = 0) = False` | propext |
| `TotDeriv.deriv_scale_q2._simp_1_4` | `Mathverify.E067B2A3Derivative` | `∀ {M₀ : Type u_1} [inst : Mul M₀] [inst_1 : Zero M₀] [NoZeroDivisors M₀] {a b : M₀}, a ≠ 0 → b ≠ 0 → (a * b = 0) = False` | propext |
| `TotDeriv.deriv_scale_q2._simp_1_5` | `Mathverify.E067B2A3Derivative` | `∀ {M₀ : Type u_1} [inst : MonoidWithZero M₀] {a : M₀} [IsReduced M₀] (n : ℕ), a ≠ 0 → (a ^ n = 0) = False` | propext |
| `TotDeriv.deriv_scale_q2._simp_1_6` | `Mathverify.E067B2A3Derivative` | `∀ {G₀ : Type u_3} [inst : GroupWithZero G₀] {a : G₀} (n : ℤ), a ≠ 0 → (a ^ n = 0) = False` | propext, Classical.choice, Quot.sound |
| `TotDeriv.deriv_scale_q2._simp_1_7` | `Mathverify.E067B2A3Derivative` | `∀ {R : Type u_1} [inst : AddMonoidWithOne R] [CharZero R] (n : ℕ), (↑n + 1 = 0) = False` | propext |
| `TotDeriv.div_four` | `Mathverify.E067B2A3Derivative` | `∀ (T : TotDeriv) (x : ℝ), T.D (x / 4) = T.D x / 4` | propext, Classical.choice, Quot.sound |
| `TotDeriv.div_four._simp_1_1` | `Mathverify.E067B2A3Derivative` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 2] [NeZero 2], (2 = 0) = False` | propext |
| `TotDeriv.div_four._simp_1_2` | `Mathverify.E067B2A3Derivative` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 3] [NeZero 3], (3 = 0) = False` | propext |
| `TotDeriv.div_four._simp_1_3` | `Mathverify.E067B2A3Derivative` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 4] [NeZero 4], (4 = 0) = False` | propext |
| `TotDeriv.div_four._simp_1_4` | `Mathverify.E067B2A3Derivative` | `∀ {M₀ : Type u_1} [inst : Mul M₀] [inst_1 : Zero M₀] [NoZeroDivisors M₀] {a b : M₀}, a ≠ 0 → b ≠ 0 → (a * b = 0) = False` | propext |
| `TotDeriv.div_four._simp_1_5` | `Mathverify.E067B2A3Derivative` | `∀ {M₀ : Type u_1} [inst : MonoidWithZero M₀] {a : M₀} [IsReduced M₀] (n : ℕ), a ≠ 0 → (a ^ n = 0) = False` | propext |
| `TotDeriv.div_four._simp_1_6` | `Mathverify.E067B2A3Derivative` | `∀ {G₀ : Type u_3} [inst : GroupWithZero G₀] {a : G₀} (n : ℤ), a ≠ 0 → (a ^ n = 0) = False` | propext, Classical.choice, Quot.sound |
| `TotDeriv.div_four._simp_1_7` | `Mathverify.E067B2A3Derivative` | `∀ {R : Type u_1} [inst : AddMonoidWithOne R] [CharZero R] (n : ℕ), (↑n + 1 = 0) = False` | propext |
| `TotDeriv.div_two` | `Mathverify.E067B2A3Derivative` | `∀ (T : TotDeriv) (x : ℝ), T.D (x / 2) = T.D x / 2` | propext, Classical.choice, Quot.sound |
| `TotDeriv.div_two._simp_1_1` | `Mathverify.E067B2A3Derivative` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 2] [NeZero 2], (2 = 0) = False` | propext |
| `TotDeriv.div_two._simp_1_2` | `Mathverify.E067B2A3Derivative` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 3] [NeZero 3], (3 = 0) = False` | propext |
| `TotDeriv.div_two._simp_1_3` | `Mathverify.E067B2A3Derivative` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 4] [NeZero 4], (4 = 0) = False` | propext |
| `TotDeriv.div_two._simp_1_4` | `Mathverify.E067B2A3Derivative` | `∀ {M₀ : Type u_1} [inst : Mul M₀] [inst_1 : Zero M₀] [NoZeroDivisors M₀] {a b : M₀}, a ≠ 0 → b ≠ 0 → (a * b = 0) = False` | propext |
| `TotDeriv.div_two._simp_1_5` | `Mathverify.E067B2A3Derivative` | `∀ {M₀ : Type u_1} [inst : MonoidWithZero M₀] {a : M₀} [IsReduced M₀] (n : ℕ), a ≠ 0 → (a ^ n = 0) = False` | propext |
| `TotDeriv.div_two._simp_1_6` | `Mathverify.E067B2A3Derivative` | `∀ {G₀ : Type u_3} [inst : GroupWithZero G₀] {a : G₀} (n : ℤ), a ≠ 0 → (a ^ n = 0) = False` | propext, Classical.choice, Quot.sound |
| `TotDeriv.div_two._simp_1_7` | `Mathverify.E067B2A3Derivative` | `∀ {R : Type u_1} [inst : AddMonoidWithOne R] [CharZero R] (n : ℕ), (↑n + 1 = 0) = False` | propext |
| `TotDeriv.hadd` | `Mathverify.E067B2A3Derivative` | `∀ (self : TotDeriv) (x y : ℝ), self.D (x + y) = self.D x + self.D y` | propext, Classical.choice, Quot.sound |
| `TotDeriv.hmul` | `Mathverify.E067B2A3Derivative` | `∀ (self : TotDeriv) (x y : ℝ), self.D (x * y) = self.D x * y + x * self.D y` | propext, Classical.choice, Quot.sound |
| `TotDeriv.inv_const` | `Mathverify.E067B2A3Derivative` | `∀ (T : TotDeriv) (c : ℝ), T.D c = 0 → c ≠ 0 → T.D c⁻¹ = 0` | propext, Classical.choice, Quot.sound |
| `TotDeriv.mk.inj` | `Mathverify.E067B2A3Derivative` | `∀ {D : ℝ → ℝ} {hadd : ∀ (x y : ℝ), D (x + y) = D x + D y} {hmul : ∀ (x y : ℝ), D (x * y) = D x * y + x * D y} {D_1 : ℝ → ℝ} {hadd_1 : ∀ (x y : ℝ), D_1 (x + y) = D_1 x + D_1 y} {hmul_1 : ∀ (x y : ℝ), D_1 (x * y) = D_1 x * y + x * D_1 y}, { D := D, hadd := hadd, hmul := hmul } = { D := D_1, hadd := hadd_1, hmul := hmul_1 } → D = D_1` | propext, Classical.choice, Quot.sound |
| `TotDeriv.mk.injEq` | `Mathverify.E067B2A3Derivative` | `∀ (D : ℝ → ℝ) (hadd : ∀ (x y : ℝ), D (x + y) = D x + D y) (hmul : ∀ (x y : ℝ), D (x * y) = D x * y + x * D y) (D_1 : ℝ → ℝ) (hadd_1 : ∀ (x y : ℝ), D_1 (x + y) = D_1 x + D_1 y) (hmul_1 : ∀ (x y : ℝ), D_1 (x * y) = D_1 x * y + x * D_1 y), ({ D := D, hadd := hadd, hmul := hmul } = { D := D_1, hadd := hadd_1, hmul := hmul_1 }) = (D = D_1)` | propext, Classical.choice, Quot.sound |
| `TotDeriv.mk.sizeOf_spec` | `Mathverify.E067B2A3Derivative` | `∀ (D : ℝ → ℝ) (hadd : ∀ (x y : ℝ), D (x + y) = D x + D y) (hmul : ∀ (x y : ℝ), D (x * y) = D x * y + x * D y), sizeOf { D := D, hadd := hadd, hmul := hmul } = 1` | propext, Classical.choice, Quot.sound |
| `TotDeriv.nat_const` | `Mathverify.E067B2A3Derivative` | `∀ (T : TotDeriv) (n : ℕ), T.D ↑n = 0` | propext, Classical.choice, Quot.sound |
| `TotDeriv.neg_one` | `Mathverify.E067B2A3Derivative` | `∀ (T : TotDeriv), T.D (-1) = 0` | propext, Classical.choice, Quot.sound |
| `TotDeriv.one` | `Mathverify.E067B2A3Derivative` | `∀ (T : TotDeriv), T.D 1 = 0` | propext, Classical.choice, Quot.sound |
| `TotDeriv.sq` | `Mathverify.E067B2A3Derivative` | `∀ (T : TotDeriv) (x : ℝ), T.D (x ^ 2) = 2 * x * T.D x` | propext, Classical.choice, Quot.sound |
| `TotDeriv.zero'` | `Mathverify.E067B2A3Derivative` | `∀ (T : TotDeriv), T.D 0 = 0` | propext, Classical.choice, Quot.sound |
| `VolterraBlock.subtraction_identity` | `Mathverify.E067RH_Volterra` | `∀ (θ Iminus Iplus : ℝ → ℂ) (α x : ℝ) (Ξ : ℂ), Iminus x + Iplus x = Ξ → VolterraBlock.uMinus θ Iminus α x - VolterraBlock.uPlus θ Iplus α x = Complex.exp (-(↑α * ↑x) * Complex.I) * Ξ` | propext, Classical.choice, Quot.sound |
| `VolterraBlock.uMinus.eq_1` | `Mathverify.E067RH_Volterra` | `∀ (_θ Iminus : ℝ → ℂ) (α x : ℝ), VolterraBlock.uMinus _θ Iminus α x = Complex.exp (-(↑α * ↑x) * Complex.I) * Iminus x` | propext, Classical.choice, Quot.sound |
| `VolterraBlock.uPlus.eq_1` | `Mathverify.E067RH_Volterra` | `∀ (_θ Iplus : ℝ → ℂ) (α x : ℝ), VolterraBlock.uPlus _θ Iplus α x = -(Complex.exp (-(↑α * ↑x) * Complex.I) * Iplus x)` | propext, Classical.choice, Quot.sound |
| `VolterraBlock.volterra_ode_minus` | `Mathverify.E067RH_Volterra` | `∀ (θ Iminus : ℝ → ℂ) (α x : ℝ), HasDerivAt (fun y => Complex.exp (-(↑α * y) * Complex.I)) (Complex.exp (-(↑α * ↑x) * Complex.I) * -(↑α * Complex.I)) ↑x → HasDerivAt Iminus (θ x * Complex.exp (↑α * ↑x * Complex.I)) x → HasDerivAt (VolterraBlock.uMinus θ Iminus α) (θ x - ↑α * Complex.I * VolterraBlock.uMinus θ Iminus α x) x` | propext, Classical.choice, Quot.sound |
| `VolterraBlock.volterra_ode_plus` | `Mathverify.E067RH_Volterra` | `∀ (θ Iplus : ℝ → ℂ) (α x : ℝ), HasDerivAt (fun y => Complex.exp (-(↑α * y) * Complex.I)) (Complex.exp (-(↑α * ↑x) * Complex.I) * -(↑α * Complex.I)) ↑x → HasDerivAt Iplus (-(θ x * Complex.exp (↑α * ↑x * Complex.I))) x → HasDerivAt (VolterraBlock.uPlus θ Iplus α) (θ x - ↑α * Complex.I * VolterraBlock.uPlus θ Iplus α x) x` | propext, Classical.choice, Quot.sound |
| `E067LeanA.Z_positivity` | `Mathverify.E067_LEAN_A_Cone` | `∀ (φ : ℝ), 2 - φ > 0 → 0 < 1 / (2 - φ) + 3 / (2 * (2 - φ) ^ 2)` | propext, Classical.choice, Quot.sound |
| `E067LeanA.det_smul_three` | `Mathverify.E067_LEAN_A_Cone` | `∀ (K : Matrix (Fin 3) (Fin 3) ℝ) (c : ℝ), (c • K).det = c ^ 3 * K.det` | propext, Classical.choice, Quot.sound |
| `E067LeanA.no_other_roots` | `Mathverify.E067_LEAN_A_Cone` | `∀ (K G : Matrix (Fin 3) (Fin 3) ℝ) (fh ν : ℝ), K.det ≠ 0 → G = fh • K → ν ^ 2 ≠ fh → (ν ^ 2 • K - G).det ≠ 0` | propext, Classical.choice, Quot.sound |
| `E067LeanA.symbol_under_identity` | `Mathverify.E067_LEAN_A_Cone` | `∀ (K G : Matrix (Fin 3) (Fin 3) ℝ) (fh ν : ℝ), G = fh • K → (ν ^ 2 • K - G).det = (ν ^ 2 - fh) ^ 3 * K.det` | propext, Classical.choice, Quot.sound |
| `E067LeanB.P22._proof_1` | `Mathverify.E067_LEAN_B_Reduction` | `(3 + 1).AtLeastTwo` | propext |
| `E067LeanB.P22_vanishes` | `Mathverify.E067_LEAN_B_Reduction` | `∀ (a3 a4 f ell : ℝ), a3 ≠ 0 → f ≠ 0 → ell ≠ 0 → a4 ≠ 0 → E067LeanB.P22 a3 a4 f ell = 0` | propext, Classical.choice, Quot.sound |
| `E067LeanB.b1._proof_1` | `Mathverify.E067_LEAN_B_Reduction` | `(1 + 1).AtLeastTwo` | propext |
| `E067LeanB.luminal_instance` | `Mathverify.E067_LEAN_B_Reduction` | `∀ (K : Matrix (Fin 3) (Fin 3) ℝ) (fh : ℝ), K.det ≠ 0 → K⁻¹ * fh • K = fh • 1` | propext, Classical.choice, Quot.sound |
| `endpoint_C_positive` | `Mathverify.EndpointBounds` | `∀ (m β α p₀ : ℝ), m > β → β > 0 → p₀ > 0 → 0 < 1 / (m - β) ^ 2 + 1 / p₀ * (1 + m / (m - β) + \|α\| / (m - β)) ^ 2` | propext, Classical.choice, Quot.sound |
| `exp_bound_small` | `Mathverify.EndpointBounds` | `∀ {M C R β ε : ℝ}, 0 < C → 0 < β → 0 < ε → Real.log (C / ε) / (2 * β) ≤ R → \|M\| ≤ C * Real.exp (-(2 * β * R)) → \|M\| ≤ ε` | propext, Classical.choice, Quot.sound |
| `energy_conservation_1d` | `Mathverify.EnergyConservation` | `∀ (m : ℝ), 0 < m → ∀ (V q : ℝ → ℝ), Differentiable ℝ q → Differentiable ℝ (deriv q) → Differentiable ℝ V → (∀ (t : ℝ), m * deriv (deriv q) t + deriv V (q t) = 0) → ∀ (t0 : ℝ), deriv (fun t => 1 / 2 * m * deriv q t ^ 2 + V (q t)) t0 = 0` | propext, Classical.choice, Quot.sound |
| `energy_conservation_1d._simp_1_1` | `Mathverify.EnergyConservation` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 2] [NeZero 2], (2 = 0) = False` | propext |
| `energy_conservation_1d._simp_1_2` | `Mathverify.EnergyConservation` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 3] [NeZero 3], (3 = 0) = False` | propext |
| `energy_conservation_1d._simp_1_3` | `Mathverify.EnergyConservation` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 4] [NeZero 4], (4 = 0) = False` | propext |
| `energy_conservation_1d._simp_1_4` | `Mathverify.EnergyConservation` | `∀ {M₀ : Type u_1} [inst : Mul M₀] [inst_1 : Zero M₀] [NoZeroDivisors M₀] {a b : M₀}, a ≠ 0 → b ≠ 0 → (a * b = 0) = False` | propext |
| `energy_conservation_1d._simp_1_5` | `Mathverify.EnergyConservation` | `∀ {M₀ : Type u_1} [inst : MonoidWithZero M₀] {a : M₀} [IsReduced M₀] (n : ℕ), a ≠ 0 → (a ^ n = 0) = False` | propext |
| `energy_conservation_1d._simp_1_6` | `Mathverify.EnergyConservation` | `∀ {G₀ : Type u_3} [inst : GroupWithZero G₀] {a : G₀} (n : ℤ), a ≠ 0 → (a ^ n = 0) = False` | propext, Classical.choice, Quot.sound |
| `energy_conservation_1d._simp_1_7` | `Mathverify.EnergyConservation` | `∀ {R : Type u_1} [inst : AddMonoidWithOne R] [CharZero R] (n : ℕ), (↑n + 1 = 0) = False` | propext |
| `energy_reduction` | `Mathverify.EnergyReduction` | `∀ {A P dAP H E h' φ' : ℝ}, A * P = H → dAP = E * h' + 2 * φ' * H → dAP - 2 * A * P * φ' = E * h'` | propext, Classical.choice, Quot.sound |
| `weighted_split` | `Mathverify.EnergyReduction` | `∀ {SΦ w' w : ℝ}, 0 ≤ SΦ → SΦ * w' ^ 2 + 2 * w ^ 2 = 0 → SΦ * w' ^ 2 = 0 ∧ 2 * w ^ 2 = 0` | propext, Classical.choice, Quot.sound |
| `G_korr_identity` | `Mathverify.GbetaMonotone` | `∀ (T β P kk kk' : ℝ), (1 + kk) * (T - 2 * β) + kk' - P * kk ^ 2 / (2 * β) = (1 + kk) * (T - 4 * β) + kk' - P * kk ^ 2 / (2 * β) + 2 * β * (1 + kk)` | propext, Classical.choice, Quot.sound |
| `G_korr_positive` | `Mathverify.GbetaMonotone` | `∀ {T β P kk kk' : ℝ}, 0 < β → -1 < kk → 0 < (1 + kk) * (T - 4 * β) + kk' - P * kk ^ 2 / (2 * β) → 0 < (1 + kk) * (T - 2 * β) + kk' - P * kk ^ 2 / (2 * β)` | propext, Classical.choice, Quot.sound |
| `Hminus_full` | `Mathverify.HminusFull` | `∀ (p p₂ r q β η kk kk' : ℝ), p₂ ≠ 0 → !![-↑(2 * (p - β) * q), 0; 0, ↑(2 * (p - β) * q) * ↑(1 + kk) / ↑p₂ - ↑q * ↑r * ↑(1 + kk) / ↑p₂ ^ 2 + ↑q * ↑kk' / ↑p₂] + !![-↑p, Complex.I; -Complex.I * ↑p₂, Complex.I * (↑η + Complex.I * ↑β)].conjTranspose * !![-↑q, 0; 0, ↑q * ↑(1 + kk) / ↑p₂] + !![-↑q, 0; 0, ↑q * ↑(1 + kk) / ↑p₂] * !![-↑p, Complex.I; -Complex.I * ↑p₂, Complex.I * (↑η + Complex.I * ↑β)] = !![↑(2 * β * q), ↑q * Complex.I * ↑kk; -↑q * Complex.I * ↑kk, ↑q * ((↑(1 + kk) * ((2 * ↑p * ↑p₂ - ↑r) / ↑p₂ - 4 * ↑β) + ↑kk') / ↑p₂)]` | propext, Classical.choice, Quot.sound |
| `Hminus_full._simp_1_1` | `Mathverify.HminusFull` | `∀ {z : ℝ}, (↑z = 0) = (z = 0)` | propext, Classical.choice, Quot.sound |
| `Hminus_full._simp_1_2` | `Mathverify.HminusFull` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 2] [NeZero 2], (2 = 0) = False` | propext |
| `Hminus_full._simp_1_3` | `Mathverify.HminusFull` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 3] [NeZero 3], (3 = 0) = False` | propext |
| `Hminus_full._simp_1_4` | `Mathverify.HminusFull` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 4] [NeZero 4], (4 = 0) = False` | propext |
| `Hminus_full._simp_1_5` | `Mathverify.HminusFull` | `∀ {M₀ : Type u_1} [inst : Mul M₀] [inst_1 : Zero M₀] [NoZeroDivisors M₀] {a b : M₀}, a ≠ 0 → b ≠ 0 → (a * b = 0) = False` | propext |
| `Hminus_full._simp_1_6` | `Mathverify.HminusFull` | `∀ {M₀ : Type u_1} [inst : MonoidWithZero M₀] {a : M₀} [IsReduced M₀] (n : ℕ), a ≠ 0 → (a ^ n = 0) = False` | propext |
| `Hminus_full._simp_1_7` | `Mathverify.HminusFull` | `∀ {G₀ : Type u_3} [inst : GroupWithZero G₀] {a : G₀} (n : ℤ), a ≠ 0 → (a ^ n = 0) = False` | propext, Classical.choice, Quot.sound |
| `Hminus_full._simp_1_8` | `Mathverify.HminusFull` | `∀ {R : Type u_1} [inst : AddMonoidWithOne R] [CharZero R] (n : ℕ), (↑n + 1 = 0) = False` | propext |
| `conj_I_alpha_subtracts_two_beta` | `Mathverify.HminusFull` | `∀ (η β : ℝ), (starRingEnd ℂ) (Complex.I * (↑η + Complex.I * ↑β)) = -(Complex.I * (↑η + Complex.I * ↑β)) - 2 * ↑β` | propext, Classical.choice, Quot.sound |
| `Hplus_full` | `Mathverify.HplusFull` | `∀ (p p₂ r q β η : ℝ), p₂ ≠ 0 → !![-↑(2 * (p - β) * q), 0; 0, ↑(2 * (p - β) * q) / ↑p₂ - ↑q * ↑r / ↑p₂ ^ 2] + !![-↑p, Complex.I; -Complex.I * ↑p₂, -Complex.I * (↑η + Complex.I * ↑β)].conjTranspose * !![-↑q, 0; 0, ↑q / ↑p₂] + !![-↑q, 0; 0, ↑q / ↑p₂] * !![-↑p, Complex.I; -Complex.I * ↑p₂, -Complex.I * (↑η + Complex.I * ↑β)] = !![↑(2 * β * q), 0; 0, ↑q * ((2 * ↑p * ↑p₂ - ↑r) / ↑p₂ ^ 2)]` | propext, Classical.choice, Quot.sound |
| `Hplus_full._simp_1_1` | `Mathverify.HplusFull` | `∀ {z : ℝ}, (↑z = 0) = (z = 0)` | propext, Classical.choice, Quot.sound |
| `Hplus_full._simp_1_2` | `Mathverify.HplusFull` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 2] [NeZero 2], (2 = 0) = False` | propext |
| `Hplus_full._simp_1_3` | `Mathverify.HplusFull` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 3] [NeZero 3], (3 = 0) = False` | propext |
| `Hplus_full._simp_1_4` | `Mathverify.HplusFull` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 4] [NeZero 4], (4 = 0) = False` | propext |
| `Hplus_full._simp_1_5` | `Mathverify.HplusFull` | `∀ {M₀ : Type u_1} [inst : Mul M₀] [inst_1 : Zero M₀] [NoZeroDivisors M₀] {a b : M₀}, a ≠ 0 → b ≠ 0 → (a * b = 0) = False` | propext |
| `Hplus_full._simp_1_6` | `Mathverify.HplusFull` | `∀ {M₀ : Type u_1} [inst : MonoidWithZero M₀] {a : M₀} [IsReduced M₀] (n : ℕ), a ≠ 0 → (a ^ n = 0) = False` | propext |
| `Hplus_full._simp_1_7` | `Mathverify.HplusFull` | `∀ {G₀ : Type u_3} [inst : GroupWithZero G₀] {a : G₀} (n : ℤ), a ≠ 0 → (a ^ n = 0) = False` | propext, Classical.choice, Quot.sound |
| `Hplus_full._simp_1_8` | `Mathverify.HplusFull` | `∀ {R : Type u_1} [inst : AddMonoidWithOne R] [CharZero R] (n : ℕ), (↑n + 1 = 0) = False` | propext |
| `conj_neg_I_alpha` | `Mathverify.HplusFull` | `∀ (η β : ℝ), (starRingEnd ℂ) (-(Complex.I * (↑η + Complex.I * ↑β))) = ↑β + Complex.I * ↑η` | propext, Classical.choice, Quot.sound |
| `conj_neg_I_alpha_adds_two_beta` | `Mathverify.HplusFull` | `∀ (η β : ℝ), (starRingEnd ℂ) (-(Complex.I * (↑η + Complex.I * ↑β))) = Complex.I * (↑η + Complex.I * ↑β) + 2 * ↑β` | propext, Classical.choice, Quot.sound |
| `H11_entry` | `Mathverify.LyapunovEntries` | `∀ (q φ' β q' J11 dJ11 A11 : ℝ), J11 = -q → dJ11 = -q' → q' = 2 * (φ' - β) * q → A11 = -φ' → dJ11 + A11 * J11 + J11 * A11 = 2 * β * q` | propext, Classical.choice, Quot.sound |
| `H22_cross` | `Mathverify.LyapunovEntries` | `∀ (q P α : ℂ), Complex.I * α * (q / P) + q / P * -(Complex.I * α) = 0` | propext, Classical.choice, Quot.sound |
| `H22_entry` | `Mathverify.LyapunovEntries` | `∀ (q φ' β P Φ3 q' J22 dJ22 : ℝ), J22 = q / P → dJ22 = q' / P - q * Φ3 / P ^ 2 → q' = 2 * (φ' - β) * q → dJ22 = q * (2 * φ' * P - 2 * β * P - Φ3) / P ^ 2` | propext, Classical.choice, Quot.sound |
| `H22_entry._simp_1_1` | `Mathverify.LyapunovEntries` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 2] [NeZero 2], (2 = 0) = False` | propext |
| `H22_entry._simp_1_2` | `Mathverify.LyapunovEntries` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 3] [NeZero 3], (3 = 0) = False` | propext |
| `H22_entry._simp_1_3` | `Mathverify.LyapunovEntries` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 4] [NeZero 4], (4 = 0) = False` | propext |
| `H22_entry._simp_1_4` | `Mathverify.LyapunovEntries` | `∀ {M₀ : Type u_1} [inst : Mul M₀] [inst_1 : Zero M₀] [NoZeroDivisors M₀] {a b : M₀}, a ≠ 0 → b ≠ 0 → (a * b = 0) = False` | propext |
| `H22_entry._simp_1_5` | `Mathverify.LyapunovEntries` | `∀ {M₀ : Type u_1} [inst : MonoidWithZero M₀] {a : M₀} [IsReduced M₀] (n : ℕ), a ≠ 0 → (a ^ n = 0) = False` | propext |
| `H22_entry._simp_1_6` | `Mathverify.LyapunovEntries` | `∀ {G₀ : Type u_3} [inst : GroupWithZero G₀] {a : G₀} (n : ℤ), a ≠ 0 → (a ^ n = 0) = False` | propext, Classical.choice, Quot.sound |
| `H22_entry._simp_1_7` | `Mathverify.LyapunovEntries` | `∀ {R : Type u_1} [inst : AddMonoidWithOne R] [CharZero R] (n : ℕ), (↑n + 1 = 0) = False` | propext |
| `Hm22_entry` | `Mathverify.LyapunovEntriesHminus` | `∀ (q φ' β P Φ3 T kk kk' q' dJ22 : ℝ), T = 2 * φ' - Φ3 / P → dJ22 = q' * (1 + kk) / P + q * kk' / P - q * (1 + kk) * Φ3 / P ^ 2 → q' = 2 * (φ' - β) * q → dJ22 = q * ((T - 2 * β) * (1 + kk) + kk') / P` | propext, Classical.choice, Quot.sound |
| `schur_structure` | `Mathverify.LyapunovEntriesHminus` | `∀ (q kk0 : ℂ), Complex.I * q * kk0 * -(Complex.I * q * kk0) = q * kk0 * (q * kk0)` | propext, Classical.choice, Quot.sound |
| `mason_geom_sum` | `Mathverify.MasonResolvent` | `∀ {n : Type} [inst : Fintype n] [inst_1 : DecidableEq n] (K : Matrix n n ℝ) (N : ℕ), (1 - K) * ∑ k ∈ Finset.range (N + 1), K ^ k = 1 - K ^ (N + 1)` | propext, Classical.choice, Quot.sound |
| `mason_geom_sum._abel_1_1` | `Mathverify.MasonResolvent` | `∀ {n : Type} [inst : Fintype n] [inst_1 : DecidableEq n] (K : Matrix n n ℝ) (N : ℕ), 1 - K ^ (N + 1) + (K ^ (N + 1) - K ^ (N + 2)) = 1 - K ^ (N + 1 + 1)` | propext, Classical.choice, Quot.sound |
| `mason_instance_two_thirds` | `Mathverify.MasonResolvent` | `15 • !![5; 1] = !![5, -5; 2, 1] * !![10; -5]` | propext, Classical.choice, Quot.sound |
| `mason_nilpotent_inverse` | `Mathverify.MasonResolvent` | `∀ {n : Type} [inst : Fintype n] [inst_1 : DecidableEq n] (K : Matrix n n ℝ) (N : ℕ), K ^ (N + 1) = 0 → (1 - K) * ∑ k ∈ Finset.range (N + 1), K ^ k = 1` | propext, Classical.choice, Quot.sound |
| `mason_two_kernel` | `Mathverify.MasonResolvent` | `∀ (a b c d f₁ f₂ : ℝ), (a * d - b * c) • !![f₁; f₂] = !![a, b; c, d] * !![d * f₁ - b * f₂; a * f₂ - c * f₁]` | propext, Classical.choice, Quot.sound |
| `ssz_block_kernel` | `Mathverify.MasonResolvent` | `∀ (b v w R₁ R₂ : ℝ), (4 * b * w - v * v) • !![R₁; R₂] = !![2 * b, v; v, 2 * w] * !![2 * w * R₁ - v * R₂; 2 * b * R₂ - v * R₁]` | propext, Classical.choice, Quot.sound |
| `OperatorEquiv.ker_iff_2x2` | `Mathverify.OperatorEquiv` | `∀ (a b c x y : ℝ), 0 < c → 0 ≤ a - b * b / c → (OperatorEquiv.q2 a b c x y = 0 ↔ OperatorEquiv.schur a b c * x = 0 ∧ y + b * x / c = 0)` | propext, Classical.choice, Quot.sound |
| `OperatorEquiv.ker_iff_block` | `Mathverify.OperatorEquiv` | `∀ (a b c f x y z : ℝ), 0 < c → 0 < f → 0 ≤ a - b * b / c → (Sylvester3x3.q3 a b c 0 0 f x y z = 0 ↔ OperatorEquiv.schur a b c * x = 0 ∧ y + b * x / c = 0 ∧ z = 0)` | propext, Classical.choice, Quot.sound |
| `OperatorEquiv.projection_still_fails` | `Mathverify.OperatorEquiv` | `∀ (a b c d e f : ℝ), 0 < c → ¬∀ (x y z : ℝ), Sylvester3x3.q3 a b c d e f x y z = Sylvester3x3.q3 a b c d e f x 0 z` | propext, Classical.choice, Quot.sound |
| `OperatorEquiv.psd_iff_reduced` | `Mathverify.OperatorEquiv` | `∀ (a b c f : ℝ), 0 < c → ((∀ (x y z : ℝ), 0 ≤ Sylvester3x3.q3 a b c 0 0 f x y z) ↔ 0 ≤ a - b * b / c ∧ 0 ≤ f)` | propext, Classical.choice, Quot.sound |
| `OperatorEquiv.psd_iff_schur_nonneg` | `Mathverify.OperatorEquiv` | `∀ (a b c : ℝ), 0 < c → ((∀ (x y : ℝ), 0 ≤ OperatorEquiv.q2 a b c x y) ↔ 0 ≤ OperatorEquiv.schur a b c)` | propext, Classical.choice, Quot.sound |
| `OperatorEquiv.q2._proof_1` | `Mathverify.OperatorEquiv` | `(1 + 1).AtLeastTwo` | propext |
| `OperatorEquiv.q2.eq_1` | `Mathverify.OperatorEquiv` | `∀ (a b c x y : ℝ), OperatorEquiv.q2 a b c x y = a * x * x + 2 * b * x * y + c * y * y` | propext, Classical.choice, Quot.sound |
| `OperatorEquiv.q2_min` | `Mathverify.OperatorEquiv` | `∀ (a b c x y : ℝ), 0 < c → OperatorEquiv.schur a b c * x ^ 2 ≤ OperatorEquiv.q2 a b c x y` | propext, Classical.choice, Quot.sound |
| `OperatorEquiv.q2_min_eq_iff` | `Mathverify.OperatorEquiv` | `∀ (a b c x y : ℝ), c ≠ 0 → (OperatorEquiv.q2 a b c x y = OperatorEquiv.schur a b c * x ^ 2 ↔ y + b * x / c = 0)` | propext, Classical.choice, Quot.sound |
| `OperatorEquiv.q2_schur_decomp` | `Mathverify.OperatorEquiv` | `∀ (a b c x y : ℝ), c ≠ 0 → OperatorEquiv.q2 a b c x y = OperatorEquiv.schur a b c * x ^ 2 + c * (y + b * x / c) ^ 2` | propext, Classical.choice, Quot.sound |
| `OperatorEquiv.q3_block_split` | `Mathverify.OperatorEquiv` | `∀ (a b c f x y z : ℝ), Sylvester3x3.q3 a b c 0 0 f x y z = OperatorEquiv.q2 a b c x y + f * z ^ 2` | propext, Classical.choice, Quot.sound |
| `OperatorEquiv.q3_schur_decomp` | `Mathverify.OperatorEquiv` | `∀ (a b c f x y z : ℝ), c ≠ 0 → Sylvester3x3.q3 a b c 0 0 f x y z = OperatorEquiv.schur a b c * x ^ 2 + c * (y + b * x / c) ^ 2 + f * z ^ 2` | propext, Classical.choice, Quot.sound |
| `OperatorEquiv.schur.eq_1` | `Mathverify.OperatorEquiv` | `∀ (a b c : ℝ), OperatorEquiv.schur a b c = a - b * b / c` | propext, Classical.choice, Quot.sound |
| `OperatorEquiv.schur_shift_differs_from_projection` | `Mathverify.OperatorEquiv` | `∀ (a b c x : ℝ), 0 < c → b * x ≠ 0 → OperatorEquiv.q2 a b c x (-b * x / c) ≠ OperatorEquiv.q2 a b c x 0` | propext, Classical.choice, Quot.sound |
| `OperatorEquiv.schur_shift_differs_from_projection._simp_1_2` | `Mathverify.OperatorEquiv` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 2] [NeZero 2], (2 = 0) = False` | propext |
| `OperatorEquiv.schur_shift_differs_from_projection._simp_1_3` | `Mathverify.OperatorEquiv` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 3] [NeZero 3], (3 = 0) = False` | propext |
| `OperatorEquiv.schur_shift_differs_from_projection._simp_1_4` | `Mathverify.OperatorEquiv` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 4] [NeZero 4], (4 = 0) = False` | propext |
| `OperatorEquiv.schur_shift_differs_from_projection._simp_1_5` | `Mathverify.OperatorEquiv` | `∀ {M₀ : Type u_1} [inst : Mul M₀] [inst_1 : Zero M₀] [NoZeroDivisors M₀] {a b : M₀}, a ≠ 0 → b ≠ 0 → (a * b = 0) = False` | propext |
| `OperatorEquiv.schur_shift_differs_from_projection._simp_1_6` | `Mathverify.OperatorEquiv` | `∀ {M₀ : Type u_1} [inst : MonoidWithZero M₀] {a : M₀} [IsReduced M₀] (n : ℕ), a ≠ 0 → (a ^ n = 0) = False` | propext |
| `OperatorEquiv.schur_shift_differs_from_projection._simp_1_7` | `Mathverify.OperatorEquiv` | `∀ {G₀ : Type u_3} [inst : GroupWithZero G₀] {a : G₀} (n : ℤ), a ≠ 0 → (a ^ n = 0) = False` | propext, Classical.choice, Quot.sound |
| `OperatorEquiv.schur_shift_differs_from_projection._simp_1_8` | `Mathverify.OperatorEquiv` | `∀ {R : Type u_1} [inst : AddMonoidWithOne R] [CharZero R] (n : ℕ), (↑n + 1 = 0) = False` | propext |
| `no_go_core` | `Mathverify.P0NoGo` | `∀ {q f : ℝ → ℝ}, Continuous q → (∀ (x : ℝ), 0 ≤ q x) → Continuous f → (∀ᵐ (x : ℝ), f x ≠ 0) → MeasureTheory.Integrable (fun x => q x * f x ^ 2) MeasureTheory.volume → ∫ (x : ℝ), q x * f x ^ 2 = 0 → q = 0` | propext, Classical.choice, Quot.sound |
| `no_go_core._simp_1_1` | `Mathverify.P0NoGo` | `∀ {α : Type u} {β : Type v} {f : α → β} {s : Set β} {a : α}, (a ∈ f ⁻¹' s) = (f a ∈ s)` | propext |
| `no_go_core._simp_1_2` | `Mathverify.P0NoGo` | `∀ {α : Type u_1} [inst : Preorder α] {b x : α}, (x ∈ Set.Ioi b) = (b < x)` | propext |
| `folge_identitaet` | `Mathverify.Proof` | `∀ (n : ℕ), (n + 1) ^ 2 = n ^ 2 + 2 * n + 1` | propext |
| `quadriert` | `Mathverify.Proof` | `∀ (a b : ℝ), (a + b) * (a + b) = a * a + 2 * a * b + b * b` | propext, Classical.choice, Quot.sound |
| `sagnac_area_circle` | `Mathverify.Proof` | `∀ {π : ℝ} (c R Ω : ℝ), 0 < c → 0 < R → 0 < Ω → Ω * R < c → SagnacFormal.deltaT (2 * π * R) c (Ω * R) = 4 * (π * R ^ 2) * Ω / (c ^ 2 - (Ω * R) ^ 2)` | propext, Classical.choice, Quot.sound |
| `wp_klein` | `Mathverify.Proof` | `2 ^ 10 = 1024` | propext, Classical.choice, Quot.sound |
| `CritOrTrivial._proof_1` | `Mathverify.RhReduction` | `(1 + 1).AtLeastTwo` | propext |
| `prefactor_one_sub_ne_zero` | `Mathverify.RhReduction` | `∀ {s : ℂ}, s.re < 1 / 2 → s ≠ 0 → (∀ (n : ℕ), s ≠ -↑n) → 2 * (2 * ↑Real.pi) ^ (-(1 - s)) * Complex.Gamma (1 - s) * Complex.cos (↑Real.pi * (1 - s) / 2) ≠ 0` | propext, Classical.choice, Quot.sound |
| `prefactor_one_sub_ne_zero._proof_1_1` | `Mathverify.RhReduction` | `∀ k < 0, ¬k ≤ -1 → False` | propext, Quot.sound |
| `prefactor_one_sub_ne_zero._proof_1_2` | `Mathverify.RhReduction` | `∀ (k : ℤ), 0 < k → ¬0 ≤ k → False` | propext, Quot.sound |
| `prefactor_one_sub_ne_zero._proof_1_3` | `Mathverify.RhReduction` | `∀ (k : ℤ), ↑k.toNat = k → ¬↑(2 * k.toNat) = 2 * k → False` | propext, Quot.sound |
| `rh_from_right_nonvanishing` | `Mathverify.RhReduction` | `(∀ (s : ℂ), 1 / 2 < s.re → s ≠ 1 → riemannZeta s ≠ 0) → ∀ (s : ℂ), riemannZeta s = 0 → s ≠ 1 → CritOrTrivial s` | propext, Classical.choice, Quot.sound |
| `SSZKineticPos.det_of_row_dominance` | `Mathverify.SSZKineticPos` | `∀ (a b c : ℝ), 0 < a → 0 < c → \|b\| < a ∧ \|b\| < c → b * b < a * c` | propext, Classical.choice, Quot.sound |
| `SSZKineticPos.quadForm_2x2_pos` | `Mathverify.SSZKineticPos` | `∀ (a b c u v : ℝ), 0 < a → b * b < a * c → u ≠ 0 ∨ v ≠ 0 → 0 < a * u * u + 2 * b * u * v + c * v * v` | propext, Classical.choice, Quot.sound |
| `SagnacFormal.deltaT.eq_1` | `Mathverify.SagnacFormal` | `∀ (L c v : ℝ), SagnacFormal.deltaT L c v = L / (c - v) - L / (c + v)` | propext, Classical.choice, Quot.sound |
| `SagnacFormal.deltaT_at_rest` | `Mathverify.SagnacFormal` | `∀ (L c : ℝ), SagnacFormal.deltaT L c 0 = 0` | propext, Classical.choice, Quot.sound |
| `SagnacFormal.deltaT_neg` | `Mathverify.SagnacFormal` | `∀ (L c v : ℝ), 0 < L → 0 < c → v < 0 → -c < v → SagnacFormal.deltaT L c v < 0` | propext, Classical.choice, Quot.sound |
| `SagnacFormal.deltaT_pos` | `Mathverify.SagnacFormal` | `∀ (L c v : ℝ), 0 < L → 0 < c → 0 < v → v < c → 0 < SagnacFormal.deltaT L c v` | propext, Classical.choice, Quot.sound |
| `SagnacFormal.deltaT_pos._simp_1_1` | `Mathverify.SagnacFormal` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 2] [NeZero 2], (2 = 0) = False` | propext |
| `SagnacFormal.deltaT_pos._simp_1_2` | `Mathverify.SagnacFormal` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 3] [NeZero 3], (3 = 0) = False` | propext |
| `SagnacFormal.deltaT_pos._simp_1_3` | `Mathverify.SagnacFormal` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 4] [NeZero 4], (4 = 0) = False` | propext |
| `SagnacFormal.deltaT_pos._simp_1_4` | `Mathverify.SagnacFormal` | `∀ {M₀ : Type u_1} [inst : Mul M₀] [inst_1 : Zero M₀] [NoZeroDivisors M₀] {a b : M₀}, a ≠ 0 → b ≠ 0 → (a * b = 0) = False` | propext |
| `SagnacFormal.deltaT_pos._simp_1_5` | `Mathverify.SagnacFormal` | `∀ {M₀ : Type u_1} [inst : MonoidWithZero M₀] {a : M₀} [IsReduced M₀] (n : ℕ), a ≠ 0 → (a ^ n = 0) = False` | propext |
| `SagnacFormal.deltaT_pos._simp_1_6` | `Mathverify.SagnacFormal` | `∀ {G₀ : Type u_3} [inst : GroupWithZero G₀] {a : G₀} (n : ℤ), a ≠ 0 → (a ^ n = 0) = False` | propext, Classical.choice, Quot.sound |
| `SagnacFormal.deltaT_pos._simp_1_7` | `Mathverify.SagnacFormal` | `∀ {R : Type u_1} [inst : AddMonoidWithOne R] [CharZero R] (n : ℕ), (↑n + 1 = 0) = False` | propext |
| `SagnacFormal.deltaT_reverse` | `Mathverify.SagnacFormal` | `∀ (L c v : ℝ), SagnacFormal.deltaT L c (-v) = -SagnacFormal.deltaT L c v` | propext, Classical.choice, Quot.sound |
| `schur_Hminus` | `Mathverify.SchurHminus` | `∀ {q β P T kk kk' H11 H12 H21 H22 : ℝ}, 0 < β → 0 < P → q ≠ 0 → H11 = 2 * β * q → H12 * H21 = q * q * kk * kk → H22 = q * ((T - 2 * β) * (1 + kk) + kk') / P → H22 - H12 * H21 / H11 = q * ((T - 2 * β) * (1 + kk) + kk' - P * kk ^ 2 / (2 * β)) / P` | propext, Classical.choice, Quot.sound |
| `schur_Hminus._simp_1_1` | `Mathverify.SchurHminus` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 2] [NeZero 2], (2 = 0) = False` | propext |
| `schur_Hminus._simp_1_2` | `Mathverify.SchurHminus` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 3] [NeZero 3], (3 = 0) = False` | propext |
| `schur_Hminus._simp_1_3` | `Mathverify.SchurHminus` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 4] [NeZero 4], (4 = 0) = False` | propext |
| `schur_Hminus._simp_1_4` | `Mathverify.SchurHminus` | `∀ {M₀ : Type u_1} [inst : Mul M₀] [inst_1 : Zero M₀] [NoZeroDivisors M₀] {a b : M₀}, a ≠ 0 → b ≠ 0 → (a * b = 0) = False` | propext |
| `schur_Hminus._simp_1_5` | `Mathverify.SchurHminus` | `∀ {M₀ : Type u_1} [inst : MonoidWithZero M₀] {a : M₀} [IsReduced M₀] (n : ℕ), a ≠ 0 → (a ^ n = 0) = False` | propext |
| `schur_Hminus._simp_1_6` | `Mathverify.SchurHminus` | `∀ {G₀ : Type u_3} [inst : GroupWithZero G₀] {a : G₀} (n : ℤ), a ≠ 0 → (a ^ n = 0) = False` | propext, Classical.choice, Quot.sound |
| `schur_Hminus._simp_1_7` | `Mathverify.SchurHminus` | `∀ {R : Type u_1} [inst : AddMonoidWithOne R] [CharZero R] (n : ℕ), (↑n + 1 = 0) = False` | propext |
| `schur_cross_mul` | `Mathverify.SchurMinusFull` | `∀ (q kk : ℝ), ↑q * Complex.I * ↑kk * (-↑q * Complex.I * ↑kk) = ↑q * ↑q * ↑kk * ↑kk` | propext, Classical.choice, Quot.sound |
| `schur_hminus_g_form` | `Mathverify.SchurMinusFull` | `∀ (p p₂ r β kk kk' : ℝ), 0 < β → p₂ ≠ 0 → 2 * β * (((1 + kk) * ((2 * p * p₂ - r) / p₂ - 4 * β) + kk') / p₂) - kk * kk = 2 * β * (((1 + kk) * ((2 * p * p₂ - r) / p₂ - 4 * β) + kk' - p₂ * kk * kk / (2 * β)) / p₂)` | propext, Classical.choice, Quot.sound |
| `schur_hminus_g_form._simp_1_1` | `Mathverify.SchurMinusFull` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 2] [NeZero 2], (2 = 0) = False` | propext |
| `schur_hminus_g_form._simp_1_2` | `Mathverify.SchurMinusFull` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 3] [NeZero 3], (3 = 0) = False` | propext |
| `schur_hminus_g_form._simp_1_3` | `Mathverify.SchurMinusFull` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 4] [NeZero 4], (4 = 0) = False` | propext |
| `schur_hminus_g_form._simp_1_4` | `Mathverify.SchurMinusFull` | `∀ {M₀ : Type u_1} [inst : Mul M₀] [inst_1 : Zero M₀] [NoZeroDivisors M₀] {a b : M₀}, a ≠ 0 → b ≠ 0 → (a * b = 0) = False` | propext |
| `schur_hminus_g_form._simp_1_5` | `Mathverify.SchurMinusFull` | `∀ {M₀ : Type u_1} [inst : MonoidWithZero M₀] {a : M₀} [IsReduced M₀] (n : ℕ), a ≠ 0 → (a ^ n = 0) = False` | propext |
| `schur_hminus_g_form._simp_1_6` | `Mathverify.SchurMinusFull` | `∀ {G₀ : Type u_3} [inst : GroupWithZero G₀] {a : G₀} (n : ℤ), a ≠ 0 → (a ^ n = 0) = False` | propext, Classical.choice, Quot.sound |
| `schur_hminus_g_form._simp_1_7` | `Mathverify.SchurMinusFull` | `∀ {R : Type u_1} [inst : AddMonoidWithOne R] [CharZero R] (n : ℕ), (↑n + 1 = 0) = False` | propext |
| `schur_phantom_gap` | `Mathverify.SchurMinusFull` | `∀ (x β kk : ℝ), (1 + kk) * (x - 2 * β) - (1 + kk) * (x - 4 * β) = 2 * β * (1 + kk)` | propext, Classical.choice, Quot.sound |
| `ipr_bound_sharp_at_balance` | `Mathverify.SpectralDiagnostics` | `∀ (a : ℝ), 0 ≤ a → (2 * a) ^ 2 / 2 = a * a + a * a` | propext, Classical.choice, Quot.sound |
| `ipr_lower_bound` | `Mathverify.SpectralDiagnostics` | `∀ (a b r : ℝ), 0 ≤ a → 0 ≤ b → 0 ≤ r → a * a + b * b + r * r ≥ (a + b) ^ 2 / 2` | propext, Classical.choice, Quot.sound |
| `neff_point_mass` | `Mathverify.SpectralDiagnostics` | `1 / (1 * 1 + 0 * 0 + 0 * 0) = 1` | propext, Classical.choice, Quot.sound |
| `neff_two_mode_bound` | `Mathverify.SpectralDiagnostics` | `∀ (a b r : ℝ), 0 ≤ a → 0 ≤ b → 0 ≤ r → 0 < a * a + b * b + r * r → 19 / 20 ≤ a + b → 1 / (a * a + b * b + r * r) ≤ 800 / 361` | propext, Classical.choice, Quot.sound |
| `neff_uniform_three` | `Mathverify.SpectralDiagnostics` | `1 / ((1 / 3) ^ 2 + (1 / 3) ^ 2 + (1 / 3) ^ 2) = 3` | propext, Classical.choice, Quot.sound |
| `two_mode_convexity` | `Mathverify.SpectralDiagnostics` | `∀ (a b : ℝ), 2 * (a * a + b * b) ≥ (a + b) ^ 2` | propext, Classical.choice, Quot.sound |
| `SszFinal.cone_relation_iff` | `Mathverify.SszFinal` | `∀ (A B D : ℝ), B ≠ 0 → (A / B = D * D ↔ A = D * D * B)` | propext, Classical.choice, Quot.sound |
| `SszFinal.cone_relation_iff._simp_1_1` | `Mathverify.SszFinal` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 2] [NeZero 2], (2 = 0) = False` | propext |
| `SszFinal.cone_relation_iff._simp_1_2` | `Mathverify.SszFinal` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 3] [NeZero 3], (3 = 0) = False` | propext |
| `SszFinal.cone_relation_iff._simp_1_3` | `Mathverify.SszFinal` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 4] [NeZero 4], (4 = 0) = False` | propext |
| `SszFinal.cone_relation_iff._simp_1_4` | `Mathverify.SszFinal` | `∀ {M₀ : Type u_1} [inst : Mul M₀] [inst_1 : Zero M₀] [NoZeroDivisors M₀] {a b : M₀}, a ≠ 0 → b ≠ 0 → (a * b = 0) = False` | propext |
| `SszFinal.cone_relation_iff._simp_1_5` | `Mathverify.SszFinal` | `∀ {M₀ : Type u_1} [inst : MonoidWithZero M₀] {a : M₀} [IsReduced M₀] (n : ℕ), a ≠ 0 → (a ^ n = 0) = False` | propext |
| `SszFinal.cone_relation_iff._simp_1_6` | `Mathverify.SszFinal` | `∀ {G₀ : Type u_3} [inst : GroupWithZero G₀] {a : G₀} (n : ℤ), a ≠ 0 → (a ^ n = 0) = False` | propext, Classical.choice, Quot.sound |
| `SszFinal.cone_relation_iff._simp_1_7` | `Mathverify.SszFinal` | `∀ {R : Type u_1} [inst : AddMonoidWithOne R] [CharZero R] (n : ℕ), (↑n + 1 = 0) = False` | propext |
| `SszFinal.cos_two_no_real_solution` | `Mathverify.SszFinal` | `∀ (k : ℝ), Real.cos k ≠ 2` | propext, Classical.choice, Quot.sound |
| `SszFinal.kappa_zeta_invariant` | `Mathverify.SszFinal` | `∀ (kappa zeta a : ℝ), a ≠ 0 → kappa / a * (a * zeta) = kappa * zeta` | propext, Classical.choice, Quot.sound |
| `SszFinal.kappa_zeta_invariant._simp_1_1` | `Mathverify.SszFinal` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 2] [NeZero 2], (2 = 0) = False` | propext |
| `SszFinal.kappa_zeta_invariant._simp_1_2` | `Mathverify.SszFinal` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 3] [NeZero 3], (3 = 0) = False` | propext |
| `SszFinal.kappa_zeta_invariant._simp_1_3` | `Mathverify.SszFinal` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 4] [NeZero 4], (4 = 0) = False` | propext |
| `SszFinal.kappa_zeta_invariant._simp_1_4` | `Mathverify.SszFinal` | `∀ {M₀ : Type u_1} [inst : Mul M₀] [inst_1 : Zero M₀] [NoZeroDivisors M₀] {a b : M₀}, a ≠ 0 → b ≠ 0 → (a * b = 0) = False` | propext |
| `SszFinal.kappa_zeta_invariant._simp_1_5` | `Mathverify.SszFinal` | `∀ {M₀ : Type u_1} [inst : MonoidWithZero M₀] {a : M₀} [IsReduced M₀] (n : ℕ), a ≠ 0 → (a ^ n = 0) = False` | propext |
| `SszFinal.kappa_zeta_invariant._simp_1_6` | `Mathverify.SszFinal` | `∀ {G₀ : Type u_3} [inst : GroupWithZero G₀] {a : G₀} (n : ℤ), a ≠ 0 → (a ^ n = 0) = False` | propext, Classical.choice, Quot.sound |
| `SszFinal.kappa_zeta_invariant._simp_1_7` | `Mathverify.SszFinal` | `∀ {R : Type u_1} [inst : AddMonoidWithOne R] [CharZero R] (n : ℕ), (↑n + 1 = 0) = False` | propext |
| `SszFinal.laplace_symbol_forces_cos_two` | `Mathverify.SszFinal` | `∀ (k : ℝ), 4 - 2 * Real.cos k = 0 → Real.cos k ≥ 2` | propext, Classical.choice, Quot.sound |
| `SszFinal.mass_gap_nonzero` | `Mathverify.SszFinal` | `∀ (theta eps : ℝ), theta ≠ 0 → eps ≠ 0 → theta / eps ≠ 0` | propext, Classical.choice, Quot.sound |
| `SszFinal.nonunitary_when_offdiagonal` | `Mathverify.SszFinal` | `∀ (u a : ℝ), u ≠ 0 → a ≠ 0 → 2 * u * a ≠ 0` | propext, Classical.choice, Quot.sound |
| `SszFinal.norm_condition` | `Mathverify.SszFinal` | `∀ (e : ℝ), 1 / (1 + e * e) + e * e / (1 + e * e) = 1` | propext, Classical.choice, Quot.sound |
| `SszFinal.protocol_a_shortening` | `Mathverify.SszFinal` | `∀ (f0 D dr c : ℝ), D ≠ 0 → c ≠ 0 → f0 * D * (dr / (c * D)) = f0 * dr / c` | propext, Classical.choice, Quot.sound |
| `SszFinal.protocol_a_shortening._simp_1_1` | `Mathverify.SszFinal` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 2] [NeZero 2], (2 = 0) = False` | propext |
| `SszFinal.protocol_a_shortening._simp_1_2` | `Mathverify.SszFinal` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 3] [NeZero 3], (3 = 0) = False` | propext |
| `SszFinal.protocol_a_shortening._simp_1_3` | `Mathverify.SszFinal` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 4] [NeZero 4], (4 = 0) = False` | propext |
| `SszFinal.protocol_a_shortening._simp_1_4` | `Mathverify.SszFinal` | `∀ {M₀ : Type u_1} [inst : Mul M₀] [inst_1 : Zero M₀] [NoZeroDivisors M₀] {a b : M₀}, a ≠ 0 → b ≠ 0 → (a * b = 0) = False` | propext |
| `SszFinal.protocol_a_shortening._simp_1_5` | `Mathverify.SszFinal` | `∀ {M₀ : Type u_1} [inst : MonoidWithZero M₀] {a : M₀} [IsReduced M₀] (n : ℕ), a ≠ 0 → (a ^ n = 0) = False` | propext |
| `SszFinal.protocol_a_shortening._simp_1_6` | `Mathverify.SszFinal` | `∀ {G₀ : Type u_3} [inst : GroupWithZero G₀] {a : G₀} (n : ℤ), a ≠ 0 → (a ^ n = 0) = False` | propext, Classical.choice, Quot.sound |
| `SszFinal.protocol_a_shortening._simp_1_7` | `Mathverify.SszFinal` | `∀ {R : Type u_1} [inst : AddMonoidWithOne R] [CharZero R] (n : ℕ), (↑n + 1 = 0) = False` | propext |
| `SszFinal.unitarity_condition_algebra` | `Mathverify.SszFinal` | `∀ (u a : ℝ), u * u + a * a = 1 → u * u = 1 - a * a` | propext, Classical.choice, Quot.sound |
| `SszFinal2.F1_ne_F2_at_one` | `Mathverify.SszFinal2` | `1 + 1 / 10 ≠ 1 / (1 + 1 / 10)` | propext, Classical.choice, Quot.sound |
| `SszFinal2.coin_norm_preserving` | `Mathverify.SszFinal2` | `∀ (c s p q : ℂ), c * star c + s * star s = 1 → c * star s + s * star c = 0 → (c * p + s * q) * (star c * star p + star s * star q) + (s * p + c * q) * (star s * star p + star c * star q) = p * star p + q * star q` | propext, Classical.choice, Quot.sound |
| `SszFinal2.generic_norm_double` | `Mathverify.SszFinal2` | `∀ (t : ℝ), t * t = 2 → t ≠ 0 → (1 / t + 1 / t) * (1 / t + 1 / t) = 2` | propext, Classical.choice, Quot.sound |
| `SszFinal2.scalar_two_neighbor_doubles_normsq` | `Mathverify.SszFinal2` | `∀ (u a : ℝ), u = 1 / √2 → a = 1 / √2 → (u + a) * (u + a) + (u + a) * (u + a) = 2 * (1 + 1)` | propext, Classical.choice, Quot.sound |
| `SszFinal2.sqrt2_cell_doubles_normsq` | `Mathverify.SszFinal2` | `(1 / √2 + 1 / √2) * (1 / √2 + 1 / √2) = 2` | propext, Classical.choice, Quot.sound |
| `SszFinal2.two_admissible_distinct_F` | `Mathverify.SszFinal2` | `∃ F₁ F₂, (∀ (ζ : ℝ), 0 ≤ ζ → F₁ ζ > 0 ∧ F₂ ζ > 0) ∧ F₁ 0 = 1 ∧ F₂ 0 = 1 ∧ F₁ 1 ≠ F₂ 1` | propext, Classical.choice, Quot.sound |
| `SszItem9.betaOf._proof_1` | `Mathverify.SszItem9Unterbestimmung` | `(4 + 1).AtLeastTwo` | propext |
| `SszItem9.betaOf._proof_2` | `Mathverify.SszItem9Unterbestimmung` | `(1 + 1).AtLeastTwo` | propext |
| `SszItem9.betaOf.eq_1` | `Mathverify.SszItem9Unterbestimmung` | `∀ (p : ℝ), SszItem9.betaOf p = 5 / 2 - p / 2` | propext, Classical.choice, Quot.sound |
| `SszItem9.beta_p0_eq_5_half` | `Mathverify.SszItem9Unterbestimmung` | `SszItem9.betaOf 0 = 5 / 2` | propext, Classical.choice, Quot.sound |
| `SszItem9.beta_p3_eq_1` | `Mathverify.SszItem9Unterbestimmung` | `SszItem9.betaOf 3 = 1` | propext, Classical.choice, Quot.sound |
| `SszItem9.counterexample_nonzero` | `Mathverify.SszItem9Unterbestimmung` | `∀ (a : ℝ), a ≠ 0 → deriv (fun x => 1 + 2 * a * x) 0 ≠ 0` | propext, Classical.choice, Quot.sound |
| `SszItem9.decoupling_slope` | `Mathverify.SszItem9Unterbestimmung` | `∀ (b : ℝ), deriv (fun x => Real.exp (b * x ^ 2)) 0 = 0` | propext, Classical.choice, Quot.sound |
| `SszItem9.deriv_A2_quadratic_at_zero` | `Mathverify.SszItem9Unterbestimmung` | `∀ (b : ℝ), deriv (fun x => Real.exp (b * x ^ 2)) 0 = 0` | propext, Classical.choice, Quot.sound |
| `SszItem9.deriv_linear_coupling_at_zero` | `Mathverify.SszItem9Unterbestimmung` | `∀ (a : ℝ), deriv (fun x => 1 + 2 * a * x) 0 = 2 * a` | propext, Classical.choice, Quot.sound |
| `SszItem9.endpoints_differ` | `Mathverify.SszItem9Unterbestimmung` | `SszItem9.betaOf 0 ≠ SszItem9.betaOf 3` | propext, Classical.choice, Quot.sound |
| `SszItem9.sol_p3_initial` | `Mathverify.SszItem9Unterbestimmung` | `∀ (M C r0 Ξ0 : ℝ), SszItem9.sol_p3 M C r0 = Ξ0 → Ξ0 = (-2 / (M / r0 + C)) ^ (1 / 2) - 1` | propext, Classical.choice, Quot.sound |
| `SszItem9.sol_p3_original_claim_is_false` | `Mathverify.SszItem9Unterbestimmung` | `¬∀ (M C r : ℝ), r ≠ 0 → -2 / (M / r + C) > 0 → SszItem9.sszt_eq 3 M (fun x => SszItem9.sol_p3 M C x) r` | propext, Classical.choice, Quot.sound |
| `SszItem9.sol_p3_satisfies_quarter_mass` | `Mathverify.SszItem9Unterbestimmung` | `∀ (M C r : ℝ), r ≠ 0 → M / r + C ≠ 0 → -2 / (M / r + C) > 0 → deriv (fun x => SszItem9.sol_p3 M C x) r = -(M / (4 * r ^ 2)) * (1 + SszItem9.sol_p3 M C r) ^ 3` | propext, Classical.choice, Quot.sound |
| `SszItem9.sol_p3_satisfies_quarter_mass._simp_1_1` | `Mathverify.SszItem9Unterbestimmung` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 2] [NeZero 2], (2 = 0) = False` | propext |
| `SszItem9.sol_p3_satisfies_quarter_mass._simp_1_2` | `Mathverify.SszItem9Unterbestimmung` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 3] [NeZero 3], (3 = 0) = False` | propext |
| `SszItem9.sol_p3_satisfies_quarter_mass._simp_1_3` | `Mathverify.SszItem9Unterbestimmung` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 4] [NeZero 4], (4 = 0) = False` | propext |
| `SszItem9.sol_p3_satisfies_quarter_mass._simp_1_4` | `Mathverify.SszItem9Unterbestimmung` | `∀ {M₀ : Type u_1} [inst : Mul M₀] [inst_1 : Zero M₀] [NoZeroDivisors M₀] {a b : M₀}, a ≠ 0 → b ≠ 0 → (a * b = 0) = False` | propext |
| `SszItem9.sol_p3_satisfies_quarter_mass._simp_1_5` | `Mathverify.SszItem9Unterbestimmung` | `∀ {M₀ : Type u_1} [inst : MonoidWithZero M₀] {a : M₀} [IsReduced M₀] (n : ℕ), a ≠ 0 → (a ^ n = 0) = False` | propext |
| `SszItem9.sol_p3_satisfies_quarter_mass._simp_1_6` | `Mathverify.SszItem9Unterbestimmung` | `∀ {G₀ : Type u_3} [inst : GroupWithZero G₀] {a : G₀} (n : ℤ), a ≠ 0 → (a ^ n = 0) = False` | propext, Classical.choice, Quot.sound |
| `SszItem9.sol_p3_satisfies_quarter_mass._simp_1_7` | `Mathverify.SszItem9Unterbestimmung` | `∀ {R : Type u_1} [inst : AddMonoidWithOne R] [CharZero R] (n : ℕ), (↑n + 1 = 0) = False` | propext |
| `SszItem9.sszt_eq.eq_1` | `Mathverify.SszItem9Unterbestimmung` | `∀ (p M : ℝ) (Ξ : ℝ → ℝ) (r : ℝ), SszItem9.sszt_eq p M Ξ r = (deriv Ξ r = -(M / r ^ 2) * (1 + Ξ r) ^ p)` | propext, Classical.choice, Quot.sound |
| `a_u0_expansion` | `Mathverify.SszP0Isotropic` | `∀ (a2 s1 w : ℝ), 1 - 2 * (w + s1 * w ^ 2) + a2 * (w + s1 * w ^ 2) ^ 2 = 1 - 2 * w + (a2 - 2 * s1) * w ^ 2 + 2 * a2 * s1 * w ^ 3 + a2 * s1 ^ 2 * w ^ 4` | propext, Classical.choice, Quot.sound |
| `beta_coefficient` | `Mathverify.SszP0Isotropic` | `∀ (a2 b1 s1 : ℝ), b1 + 2 * s1 = 0 → a2 - 2 * s1 = a2 + b1` | propext, Classical.choice, Quot.sound |
| `gamma_coefficient` | `Mathverify.SszP0Isotropic` | `∀ (b1 s1 : ℝ), b1 + 2 * s1 = 0 → -2 * s1 = b1` | propext, Classical.choice, Quot.sound |
| `inversion_remainder` | `Mathverify.SszP0Isotropic` | `∀ (s1 s2 w : ℝ), (1 + s1 * (w + s1 * w ^ 2) + s2 * (w + s1 * w ^ 2) ^ 2) * w - (w + s1 * w ^ 2) = (s1 ^ 2 + s2) * w ^ 3 + 2 * s1 * s2 * w ^ 4 + s1 ^ 2 * s2 * w ^ 5` | propext, Classical.choice, Quot.sound |
| `isotropy_diff` | `Mathverify.SszP0Isotropic` | `∀ (b1 b2 s1 s2 u : ℝ), (1 + s1 * u + s2 * u ^ 2) ^ 2 * (1 + b1 * u + b2 * u ^ 2) - (1 - s2 * u ^ 2) ^ 2 = (b1 + 2 * s1) * u + (s1 ^ 2 + 2 * s1 * b1 + b2 + 4 * s2) * u ^ 2 + (2 * s1 * s2 + 2 * s1 * b2 + s1 ^ 2 * b1 + 2 * s2 * b1) * u ^ 3 + (2 * s1 * b1 * s2 + s1 ^ 2 * b2 + 2 * s2 * b2) * u ^ 4 + (2 * s1 * b2 * s2 + b1 * s2 ^ 2) * u ^ 5 + b2 * s2 ^ 2 * u ^ 6` | propext, Classical.choice, Quot.sound |
| `isotropy_solution` | `Mathverify.SszP0Isotropic` | `∀ (b1 b2 s1 s2 : ℝ), b1 + 2 * s1 = 0 → s1 ^ 2 + 2 * s1 * b1 + b2 + 4 * s2 = 0 → s1 = -b1 / 2 ∧ s2 = (3 * b1 ^ 2 - 4 * b2) / 16` | propext, Classical.choice, Quot.sound |
| `k2_first_order` | `Mathverify.SszP0Isotropic` | `∀ (b1 s1 s2 w : ℝ), (1 + s1 * (w + s1 * w ^ 2) + s2 * (w + s1 * w ^ 2) ^ 2) ^ 2 * (1 + b1 * w) = 1 + (2 * s1 + b1) * w + (3 * s1 ^ 2 + 2 * s2 + 2 * s1 * b1) * w ^ 2 + (6 * s1 * s2 + 3 * s1 ^ 2 * b1 + 2 * s1 ^ 3 + 2 * s2 * b1) * w ^ 3 + (6 * s1 * b1 * s2 + 8 * s1 ^ 2 * s2 + 2 * s1 ^ 3 * b1 + s1 ^ 4 + s2 ^ 2) * w ^ 4 + (4 * s1 * s2 ^ 2 + 8 * s1 ^ 2 * s2 * b1 + 6 * s1 ^ 3 * s2 + s1 ^ 4 * b1 + s2 ^ 2 * b1) * w ^ 5 + (4 * s1 * b1 * s2 ^ 2 + 6 * s1 ^ 2 * s2 ^ 2 + 2 * s1 ^ 4 * s2 + 6 * s1 ^ 3 * s2 * b1) * w ^ 6 + (6 * s1 ^ 2 * s2 ^ 2 * b1 + 4 * s1 ^ 3 * s2 ^ 2 + 2 * s1 ^ 4 * s2 * b1) * w ^ 7 + (4 * s1 ^ 3 * s2 ^ 2 * b1 + s1 ^ 4 * s2 ^ 2) * w ^ 8 + b1 * s1 ^ 4 * s2 ^ 2 * w ^ 9` | propext, Classical.choice, Quot.sound |
| `negprobe_flat_map` | `Mathverify.SszP0Isotropic` | `∀ (b1 : ℝ), b1 ≠ 0 → b1 + 2 * 0 ≠ 0` | propext, Classical.choice, Quot.sound |
| `p0_beta_chain` | `Mathverify.SszP0Isotropic` | `(3 + 2) / 2 = 5 / 2` | propext, Classical.choice, Quot.sound |
| `p0_gamma_chain` | `Mathverify.SszP0Isotropic` | `2 / 2 = 1` | propext, Classical.choice, Quot.sound |
| `p0_isotropic_s1` | `Mathverify.SszP0Isotropic` | `2 + 2 * -1 = 0` | propext, Classical.choice, Quot.sound |
| `p0_isotropy_residual_check` | `Mathverify.SszP0Isotropic` | `(-1) ^ 2 + 2 * -1 * 2 + 1 + 4 * (1 / 2) = 0` | propext, Classical.choice, Quot.sound |
| `ppn_from_isotropy` | `Mathverify.SszP0Isotropic` | `∀ (a2 b1 b2 s1 s2 : ℝ), b1 + 2 * s1 = 0 → s1 ^ 2 + 2 * s1 * b1 + b2 + 4 * s2 = 0 → 2 * -s1 = b1 ∧ a2 - 2 * s1 = a2 + b1` | propext, Classical.choice, Quot.sound |
| `p0_a2_truncation` | `Mathverify.SszP0Metrics` | `∀ (u : ℝ), (1 + u) ^ 2 * (1 - 2 * u + 3 * u ^ 2) = 1 + 4 * u ^ 3 + 3 * u ^ 4` | propext, Classical.choice, Quot.sound |
| `p0_b1_expansion` | `Mathverify.SszP0Metrics` | `∀ (u : ℝ), (1 + u) ^ 2 = 1 + 2 * u + u ^ 2` | propext, Classical.choice, Quot.sound |
| `p0_gamma_beta_instantiation` | `Mathverify.SszP0Metrics` | `(3 + 2) / 2 = 5 / 2 ∧ 2 / 2 = 1` | propext, Classical.choice, Quot.sound |
| `p0_misner_sharp` | `Mathverify.SszP0Metrics` | `∀ (r l : ℝ), r ≠ 0 → l ≠ 0 → r + l ≠ 0 → r * (1 - 1 / (1 + l / r) ^ 2) / (2 * l) = r * (2 * r + l) / (2 * (r + l) ^ 2)` | propext, Classical.choice, Quot.sound |
| `p0_ms_at_two_l` | `Mathverify.SszP0Metrics` | `∀ (l : ℝ), l ≠ 0 → 2 * l * (2 * (2 * l) + l) / (2 * (2 * l + l) ^ 2) = 5 / 9` | propext, Classical.choice, Quot.sound |
| `p0_perihelion_ratio_half` | `Mathverify.SszP0Metrics` | `(2 + 2 * 1 - 5 / 2) / 3 = 1 / 2` | propext, Classical.choice, Quot.sound |
| `split_diagnostic_one_over_289` | `Mathverify.SszP0Metrics` | `1 - 4 * (2 / 3 * 3 / 4) / (2 / 3 + 3 / 4) ^ 2 = 1 / 289` | propext, Classical.choice, Quot.sound |
| `split_diagnostic_one_over_290` | `Mathverify.SszP0Metrics` | `1 - (2 / 3 + 3 / 4) ^ 2 / (2 * ((2 / 3) ^ 2 + (3 / 4) ^ 2)) = 1 / 290` | propext, Classical.choice, Quot.sound |
| `split_diagnostics_distinct` | `Mathverify.SszP0Metrics` | `1 / 290 ≠ 1 / 289` | propext, Classical.choice, Quot.sound |
| `tinv_s_components` | `Mathverify.SszP0Metrics` | `68 / 100 / (24 / 25) = 17 / 24 ∧ -1 / 25 * 25 / 24 = -1 / 24 ∧ 68 / 100 / (24 / 25) = 17 / 24 ∧ -1 / 25 * 25 / 24 = -1 / 24` | propext, Classical.choice, Quot.sound |
| `twofold_det_factorization` | `Mathverify.SszP0Metrics` | `∀ (w k : ℝ), (w ^ 2 - 7 / 10 * k ^ 2) ^ 2 - (1 / 5 * w ^ 2 - 1 / 10 * k ^ 2) ^ 2 = 24 / 25 * (w ^ 2 - 2 / 3 * k ^ 2) * (w ^ 2 - 3 / 4 * k ^ 2)` | propext, Classical.choice, Quot.sound |
| `twofold_eigen_three_quarters` | `Mathverify.SszP0Metrics` | `(3 / 4) ^ 2 - 17 / 12 * (3 / 4) + 1 / 2 = 0` | propext, Classical.choice, Quot.sound |
| `twofold_eigen_two_thirds` | `Mathverify.SszP0Metrics` | `(2 / 3) ^ 2 - 17 / 12 * (2 / 3) + 1 / 2 = 0` | propext, Classical.choice, Quot.sound |
| `Sylvester3x3.det3.eq_1` | `Mathverify.Sylvester3x3` | `∀ (a b c d e f : ℝ), Sylvester3x3.det3 a b c d e f = a * (c * f - e * e) - b * (b * f - e * d) + d * (b * e - c * d)` | propext, Classical.choice, Quot.sound |
| `Sylvester3x3.det3_block` | `Mathverify.Sylvester3x3` | `∀ (a b c f : ℝ), Sylvester3x3.det3 a b c 0 0 f = (a * c - b * b) * f` | propext, Classical.choice, Quot.sound |
| `Sylvester3x3.q3._proof_1` | `Mathverify.Sylvester3x3` | `(1 + 1).AtLeastTwo` | propext |
| `Sylvester3x3.q3.eq_1` | `Mathverify.Sylvester3x3` | `∀ (a b c d e f x y z : ℝ), Sylvester3x3.q3 a b c d e f x y z = a * x * x + 2 * b * x * y + c * y * y + 2 * d * x * z + 2 * e * y * z + f * z * z` | propext, Classical.choice, Quot.sound |
| `Sylvester3x3.q3_decomp` | `Mathverify.Sylvester3x3` | `∀ (a b c d e f x y z : ℝ), a ≠ 0 → a * c - b * b ≠ 0 → Sylvester3x3.q3 a b c d e f x y z = a * (x + (b * y + d * z) / a) ^ 2 + (a * c - b * b) / a * (y + (a * e - b * d) / (a * c - b * b) * z) ^ 2 + Sylvester3x3.det3 a b c d e f / (a * c - b * b) * z ^ 2` | propext, Classical.choice, Quot.sound |
| `Sylvester3x3.q3_decomp._simp_1_3` | `Mathverify.Sylvester3x3` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 2] [NeZero 2], (2 = 0) = False` | propext |
| `Sylvester3x3.q3_decomp._simp_1_4` | `Mathverify.Sylvester3x3` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 3] [NeZero 3], (3 = 0) = False` | propext |
| `Sylvester3x3.q3_decomp._simp_1_5` | `Mathverify.Sylvester3x3` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 4] [NeZero 4], (4 = 0) = False` | propext |
| `Sylvester3x3.q3_decomp._simp_1_6` | `Mathverify.Sylvester3x3` | `∀ {M₀ : Type u_1} [inst : Mul M₀] [inst_1 : Zero M₀] [NoZeroDivisors M₀] {a b : M₀}, a ≠ 0 → b ≠ 0 → (a * b = 0) = False` | propext |
| `Sylvester3x3.q3_decomp._simp_1_7` | `Mathverify.Sylvester3x3` | `∀ {M₀ : Type u_1} [inst : MonoidWithZero M₀] {a : M₀} [IsReduced M₀] (n : ℕ), a ≠ 0 → (a ^ n = 0) = False` | propext |
| `Sylvester3x3.q3_decomp._simp_1_8` | `Mathverify.Sylvester3x3` | `∀ {G₀ : Type u_3} [inst : GroupWithZero G₀] {a : G₀} (n : ℤ), a ≠ 0 → (a ^ n = 0) = False` | propext, Classical.choice, Quot.sound |
| `Sylvester3x3.q3_decomp._simp_1_9` | `Mathverify.Sylvester3x3` | `∀ {R : Type u_1} [inst : AddMonoidWithOne R] [CharZero R] (n : ℕ), (↑n + 1 = 0) = False` | propext |
| `Sylvester3x3.sylvester_3x3` | `Mathverify.Sylvester3x3` | `∀ (a b c d e f x y z : ℝ), 0 < a → 0 < a * c - b * b → 0 < Sylvester3x3.det3 a b c d e f → x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0 → 0 < Sylvester3x3.q3 a b c d e f x y z` | propext, Classical.choice, Quot.sound |
| `Sylvester3x3.sylvester_3x3_block` | `Mathverify.Sylvester3x3` | `∀ (a b c f x y z : ℝ), 0 < a → 0 < a * c - b * b → 0 < f → x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0 → 0 < Sylvester3x3.q3 a b c 0 0 f x y z` | propext, Classical.choice, Quot.sound |
| `volterraUminus.eq_1` | `Mathverify.VolterraCore` | `∀ (θ : ℝ → ℂ) (α : ℂ) (x : ℝ), volterraUminus θ α x = Complex.exp (-Complex.I * α * ↑x) * ∫ (y : ℝ) in Set.Iic x, Complex.exp (Complex.I * α * ↑y) * θ y` | propext, Classical.choice, Quot.sound |
| `volterraUplus.eq_1` | `Mathverify.VolterraCore` | `∀ (θ : ℝ → ℂ) (α : ℂ) (x : ℝ), volterraUplus θ α x = -Complex.exp (-Complex.I * α * ↑x) * ∫ (y : ℝ) in Set.Ioi x, Complex.exp (Complex.I * α * ↑y) * θ y` | propext, Classical.choice, Quot.sound |
| `volterra_difference_identity` | `Mathverify.VolterraCore` | `∀ {θ : ℝ → ℂ} {α : ℂ}, MeasureTheory.Integrable (fun y => Complex.exp (Complex.I * α * ↑y) * θ y) MeasureTheory.volume → ∀ (x : ℝ), volterraUminus θ α x - volterraUplus θ α x = Complex.exp (-Complex.I * α * ↑x) * ∫ (y : ℝ), Complex.exp (Complex.I * α * ↑y) * θ y` | propext, Classical.choice, Quot.sound |
| `volterra_states_equal_at_zero` | `Mathverify.VolterraCore` | `∀ {θ : ℝ → ℂ} {α : ℂ}, MeasureTheory.Integrable (fun y => Complex.exp (Complex.I * α * ↑y) * θ y) MeasureTheory.volume → ∫ (y : ℝ), Complex.exp (Complex.I * α * ↑y) * θ y = 0 → ∀ (x : ℝ), volterraUminus θ α x = volterraUplus θ α x` | propext, Classical.choice, Quot.sound |

## RH – RIEMANN: Positive Primzahlinversion und kritischer Verlust

| Satz | Modul | Elaborierter Typ | Axiome |
|---|---|---|---|
| `EulerTransfer.endpoint` | `EulerTransfer` | `∀ {t : ℝ}, 1 - 2 * t ≠ 0 → (1 + t ^ 2 / (1 - 2 * t)) * (1 - t ^ 2) - 1 = t ^ 3 * (2 - t) / (1 - 2 * t)` | propext, Classical.choice, Quot.sound |
| `EulerTransfer.localFactor` | `EulerTransfer` | `∀ {x y : ℝ}, 1 - x - y ≠ 0 → (1 - x) * (1 - y) / (1 - x - y) = 1 + x * y / (1 - x - y)` | propext, Classical.choice, Quot.sound |
| `Exclusion.commonSign` | `Exclusion` | `∀ {d r s : ℕ}, d.Coprime r → d.Coprime s → r.Coprime s → ArithmeticFunction.moebius (d * r) * ArithmeticFunction.moebius (d * s) = ArithmeticFunction.moebius d ^ 2 * ArithmeticFunction.moebius (r * s)` | propext, Classical.choice, Quot.sound |
| `Exclusion.finiteInverse` | `Exclusion` | `∀ {α : Type u_1} [inst : AddCommGroup α] (D : α →+ α) (x : α) (n : ℕ), ∑ j ∈ Finset.range n, (⇑D)^[j] (x - D x) = x - (⇑D)^[n] x` | propext, Classical.choice, Quot.sound |
| `Exclusion.finiteInverse._abel_1_1` | `Exclusion` | `∀ {α : Type u_1} [inst : AddCommGroup α] (D : α →+ α) (x : α) (n : ℕ), x - (⇑D)^[n] x + ((⇑D)^[n] x - (⇑D)^[n] (D x)) = x - (⇑D)^[n] (D x)` | propext |
| `Exclusion.insertSign` | `Exclusion` | `∀ {p n : ℕ}, Nat.Prime p → p.Coprime n → ArithmeticFunction.moebius (p * n) = -ArithmeticFunction.moebius n` | propext, Classical.choice, Quot.sound |
| `Exclusion.oneSided` | `Exclusion` | `∀ (q : ℕ → ℝ) (n : ℕ) {l C : ℝ}, 0 ≤ l → l < 1 → 0 ≤ C → (∀ j ∈ Finset.range n, q j ≤ C * l ^ j) → ∑ j ∈ Finset.range n, q j ≤ C / (1 - l)` | propext, Classical.choice, Quot.sound |
| `GcdRearrange.bounds_of_mem_pair` | `GcdRearrange` | `∀ {N : ℕ} {p : ℕ × ℕ}, p ∈ GcdRearrange.pairSet N → 1 ≤ p.1 ∧ p.1 ≤ N ∧ 1 ≤ p.2 ∧ p.2 ≤ N ∧ Squarefree p.1 ∧ Squarefree p.2` | propext, Classical.choice, Quot.sound |
| `GcdRearrange.gcd_rearrange` | `GcdRearrange` | `∀ (N : ℕ) (W : ℕ → ℂ), ∑ p ∈ GcdRearrange.pairSet N, ↑(ArithmeticFunction.moebius p.1) * ↑(ArithmeticFunction.moebius p.2) * W (p.1 * p.2) = ∑ t ∈ GcdRearrange.tripleSet N, ↑(ArithmeticFunction.moebius t.1) * ↑(ArithmeticFunction.moebius t.1) * ↑(ArithmeticFunction.moebius t.2.1) * ↑(ArithmeticFunction.moebius t.2.2) * W (t.1 * t.1 * t.2.1 * t.2.2)` | propext, Classical.choice, Quot.sound |
| `GcdRearrange.gcd_rearrange_full` | `GcdRearrange` | `∀ (N : ℕ) (W : ℕ → ℂ), ∑ a ∈ Finset.Icc 1 N, ∑ b ∈ Finset.Icc 1 N, ↑(ArithmeticFunction.moebius a) * ↑(ArithmeticFunction.moebius b) * W (a * b) = ∑ t ∈ GcdRearrange.tripleSet N, ↑(ArithmeticFunction.moebius t.1) * ↑(ArithmeticFunction.moebius t.1) * ↑(ArithmeticFunction.moebius t.2.1) * ↑(ArithmeticFunction.moebius t.2.2) * W (t.1 * t.1 * t.2.1 * t.2.2)` | propext, Classical.choice, Quot.sound |
| `GcdRearrange.gcd_rearrange_weighted` | `GcdRearrange` | `∀ (N : ℕ) (W : ℕ → ℂ), ∑ a ∈ Finset.Icc 1 N, ∑ b ∈ Finset.Icc 1 N, ↑(ArithmeticFunction.moebius a) * ↑(ArithmeticFunction.moebius b) * (↑(a * b))⁻¹ * W (a * b) = ∑ t ∈ GcdRearrange.tripleSet N, ↑(ArithmeticFunction.moebius t.1) * ↑(ArithmeticFunction.moebius t.1) * ↑(ArithmeticFunction.moebius t.2.1) * ↑(ArithmeticFunction.moebius t.2.2) * (↑(t.1 * t.1 * t.2.1 * t.2.2))⁻¹ * W (t.1 * t.1 * t.2.1 * t.2.2)` | propext, Classical.choice, Quot.sound |
| `GcdRearrange.pairSet.eq_1` | `GcdRearrange` | `∀ (N : ℕ), GcdRearrange.pairSet N = {p ∈ Finset.Icc 1 N ×ˢ Finset.Icc 1 N \| Squarefree p.1 ∧ Squarefree p.2}` | propext, Classical.choice, Quot.sound |
| `GcdRearrange.toPair.eq_1` | `GcdRearrange` | `∀ (t : ℕ × ℕ × ℕ), GcdRearrange.toPair t = (t.1 * t.2.1, t.1 * t.2.2)` | – |
| `GcdRearrange.toPair_mem` | `GcdRearrange` | `∀ {N : ℕ} {t : ℕ × ℕ × ℕ}, t ∈ GcdRearrange.tripleSet N → GcdRearrange.toPair t ∈ GcdRearrange.pairSet N` | propext, Classical.choice, Quot.sound |
| `GcdRearrange.toPair_toTriple` | `GcdRearrange` | `∀ {N : ℕ} {p : ℕ × ℕ}, p ∈ GcdRearrange.pairSet N → GcdRearrange.toPair (GcdRearrange.toTriple p) = p` | propext, Classical.choice, Quot.sound |
| `GcdRearrange.toTriple.eq_1` | `GcdRearrange` | `∀ (p : ℕ × ℕ), GcdRearrange.toTriple p = (p.1.gcd p.2, p.1 / p.1.gcd p.2, p.2 / p.1.gcd p.2)` | – |
| `GcdRearrange.toTriple_mem` | `GcdRearrange` | `∀ {N : ℕ} {p : ℕ × ℕ}, p ∈ GcdRearrange.pairSet N → GcdRearrange.toTriple p ∈ GcdRearrange.tripleSet N` | propext, Classical.choice, Quot.sound |
| `GcdRearrange.toTriple_toPair` | `GcdRearrange` | `∀ {N : ℕ} {t : ℕ × ℕ × ℕ}, t ∈ GcdRearrange.tripleSet N → GcdRearrange.toTriple (GcdRearrange.toPair t) = t` | propext, Classical.choice, Quot.sound |
| `GcdRearrange.tripleSet.eq_1` | `GcdRearrange` | `∀ (N : ℕ), GcdRearrange.tripleSet N = {t ∈ Finset.Icc 1 N ×ˢ Finset.Icc 1 N ×ˢ Finset.Icc 1 N \| t.1.Coprime t.2.1 ∧ t.1.Coprime t.2.2 ∧ t.2.1.Coprime t.2.2 ∧ Squarefree t.1 ∧ Squarefree t.2.1 ∧ Squarefree t.2.2 ∧ t.1 * t.2.1 ≤ N ∧ t.1 * t.2.2 ≤ N}` | propext, Classical.choice, Quot.sound |
| `_private.GcdRearrange.0.GcdRearrange.gcd_split_reconstruct` | `GcdRearrange` | `∀ {d r s : ℕ}, r.gcd s = 1 → (d * r).gcd (d * s) = d` | propext, Quot.sound |
| `_private.GcdRearrange.0.GcdRearrange.moebius_gcd_split` | `GcdRearrange` | `∀ {a b : ℕ}, Squarefree a → Squarefree b → ArithmeticFunction.moebius (a.gcd b) ^ 2 * ArithmeticFunction.moebius (a / a.gcd b) * ArithmeticFunction.moebius (b / a.gcd b) = ArithmeticFunction.moebius a * ArithmeticFunction.moebius b` | propext, Classical.choice, Quot.sound |
| `gcd_split_reconstruct` | `GcdSplit` | `∀ {d r s : ℕ}, r.gcd s = 1 → (d * r).gcd (d * s) = d` | propext, Quot.sound |
| `gcd_split_squarefree` | `GcdSplit` | `∀ {d r : ℕ}, Squarefree (d * r) ↔ d.Coprime r ∧ Squarefree d ∧ Squarefree r` | propext, Classical.choice, Quot.sound |
| `gcd_split_structure` | `GcdSplit` | `∀ {a b : ℕ}, Squarefree a → Squarefree b → (a / a.gcd b).Coprime (b / a.gcd b) ∧ (a.gcd b).Coprime (a / a.gcd b) ∧ (a.gcd b).Coprime (b / a.gcd b)` | propext, Classical.choice, Quot.sound |
| `moebius_gcd_split` | `GcdSplit` | `∀ {a b : ℕ}, Squarefree a → Squarefree b → ArithmeticFunction.moebius (a.gcd b) ^ 2 * ArithmeticFunction.moebius (a / a.gcd b) * ArithmeticFunction.moebius (b / a.gcd b) = ArithmeticFunction.moebius a * ArithmeticFunction.moebius b` | propext, Classical.choice, Quot.sound |
| `divisorsAntidiagonal_eq_sum_divisors` | `MuMuCoefficients` | `∀ {M : Type u_1} [inst : AddCommMonoid M] {m : ℕ}, m ≠ 0 → ∀ (f : ℕ → ℕ → M), ∑ x ∈ m.divisorsAntidiagonal, f x.1 x.2 = ∑ r ∈ m.divisors, f r (m / r)` | propext, Classical.choice, Quot.sound |
| `mumu_coefficient` | `MuMuCoefficients` | `∀ {d m : ℕ}, Squarefree d → Squarefree m → d.Coprime m → (ArithmeticFunction.moebius * ArithmeticFunction.moebius) (d ^ 2 * m) = ArithmeticFunction.moebius m * ↑m.divisors.card` | propext, Classical.choice, Quot.sound |
| `mumu_eq_zero_of_prime_cube_dvd` | `MuMuCoefficients` | `∀ {n : ℕ}, (ArithmeticFunction.moebius * ArithmeticFunction.moebius) n ≠ 0 → ∀ {p : ℕ}, Nat.Prime p → ¬p ^ 3 ∣ n` | propext, Classical.choice, Quot.sound |
| `mumu_ne_zero_split` | `MuMuCoefficients` | `∀ {n : ℕ}, (ArithmeticFunction.moebius * ArithmeticFunction.moebius) n ≠ 0 → ∃ a b, n = a * b ∧ Squarefree a ∧ Squarefree b` | propext, Classical.choice, Quot.sound |
| `mumu_square` | `MuMuCoefficients` | `∀ {d : ℕ}, Squarefree d → (ArithmeticFunction.moebius * ArithmeticFunction.moebius) (d ^ 2) = 1` | propext, Classical.choice, Quot.sound |
| `mumu_squarefree` | `MuMuCoefficients` | `∀ {m : ℕ}, Squarefree m → (ArithmeticFunction.moebius * ArithmeticFunction.moebius) m = ArithmeticFunction.moebius m * ↑m.divisors.card` | propext, Classical.choice, Quot.sound |
| `not_prime_cube_dvd_mul` | `MuMuCoefficients` | `∀ {a b p : ℕ}, Squarefree a → Squarefree b → Nat.Prime p → ¬p ^ 3 ∣ a * b` | propext, Classical.choice, Quot.sound |
| `multilinear_parity` | `Multilinear` | `∀ (l : List ℕ), (∀ a ∈ l, Squarefree a) → (List.map (fun a => ArithmeticFunction.moebius a) l).prod = (-1) ^ (List.map (fun a => ArithmeticFunction.cardFactors a) l).sum` | propext, Classical.choice, Quot.sound |
| `multilinear_parity_two` | `Multilinear` | `∀ (a b : ℕ), Squarefree a → Squarefree b → ArithmeticFunction.moebius a * ArithmeticFunction.moebius b = (-1) ^ (ArithmeticFunction.cardFactors a + ArithmeticFunction.cardFactors b)` | propext, Classical.choice, Quot.sound |
| `even_class_decomp` | `ParityIndicator` | `∀ (N : ℕ) (w : ℕ → ℕ → ℚ), (∑ a ∈ Finset.Icc 1 N, ∑ b ∈ Finset.Icc 1 N, if Squarefree a ∧ Squarefree b ∧ (ArithmeticFunction.cardFactors a + ArithmeticFunction.cardFactors b) % 2 = 0 then w a b else 0) = ∑ a ∈ Finset.Icc 1 N, ∑ b ∈ Finset.Icc 1 N, if Squarefree a ∧ Squarefree b then ↑(1 + ArithmeticFunction.moebius a * ArithmeticFunction.moebius b) / 2 * w a b else 0` | propext, Classical.choice, Quot.sound |
| `moebius_split_sign` | `ParityIndicator` | `∀ {n : ℕ}, Squarefree n → ∀ {d : ℕ}, d ∣ n → ArithmeticFunction.moebius d * ArithmeticFunction.moebius (n / d) = ArithmeticFunction.moebius n` | propext, Classical.choice, Quot.sound |
| `moebius_split_sign_pow` | `ParityIndicator` | `∀ {n : ℕ}, Squarefree n → ∀ {d : ℕ}, d ∣ n → ArithmeticFunction.moebius d * ArithmeticFunction.moebius (n / d) = (-1) ^ ArithmeticFunction.cardFactors n` | propext, Classical.choice, Quot.sound |
| `neg_one_pow_parity` | `ParityIndicator` | `∀ (n : ℕ), (-1) ^ n = if n % 2 = 0 then 1 else -1` | propext, Quot.sound |
| `neg_one_pow_parity._proof_1_1` | `ParityIndicator` | `∀ (n : ℕ), n % 2 = 0 → ¬n = 2 * (n / 2) → False` | propext, Quot.sound |
| `neg_one_pow_parity._proof_1_2` | `ParityIndicator` | `∀ (n : ℕ), ¬n % 2 = 0 → ¬n = 2 * (n / 2) + 1 → False` | propext, Quot.sound |
| `parity_indicator` | `ParityIndicator` | `∀ (a b : ℕ), Squarefree a → Squarefree b → ↑(1 + ArithmeticFunction.moebius a * ArithmeticFunction.moebius b) / 2 = if (ArithmeticFunction.cardFactors a + ArithmeticFunction.cardFactors b) % 2 = 0 then 1 else 0` | propext, Classical.choice, Quot.sound |
| `PrimeCoefficient.coeff.eq_1` | `PrimeCoefficient` | `∀ (d r s : ℕ), PrimeCoefficient.coeff d r s = if r.Coprime s ∧ d.Coprime r ∧ d.Coprime s then ArithmeticFunction.moebius r * ArithmeticFunction.moebius s else 0` | propext, Classical.choice, Quot.sound |
| `PrimeCoefficient.deletePrime` | `PrimeCoefficient` | `∀ {p d : ℕ}, Nat.Prime p → ¬p ∣ d → ∀ (r s : ℕ), PrimeCoefficient.coeff d r s = (PrimeCoefficient.coeff (d * p) r s - if p ∣ r then PrimeCoefficient.coeff (d * p) (r / p) s else 0) - if p ∣ s then PrimeCoefficient.coeff (d * p) r (s / p) else 0` | propext, Classical.choice, Quot.sound |
| `PrimeCoefficient.deletePrime._simp_1_2` | `PrimeCoefficient` | `∀ {m n k : ℕ}, (m * n).Coprime k = (m.Coprime k ∧ n.Coprime k)` | propext, Quot.sound |
| `PrimeCoefficient.gcdCoefficient` | `PrimeCoefficient` | `∀ {a b : ℕ}, 0 < a → ArithmeticFunction.moebius a * ArithmeticFunction.moebius b = ArithmeticFunction.moebius (a.gcd b) ^ 2 * PrimeCoefficient.coeff (a.gcd b) (a / a.gcd b) (b / a.gcd b)` | propext, Classical.choice, Quot.sound |
| `_private.PrimeCoefficient.0.PrimeCoefficient.leftTerm` | `PrimeCoefficient` | `∀ {p d : ℕ}, Nat.Prime p → ¬p ∣ d → ∀ (r s : ℕ), PrimeCoefficient.coeff d (p * r) s = -PrimeCoefficient.coeff (d * p) r s` | propext, Classical.choice, Quot.sound |
| `_private.PrimeCoefficient.0.PrimeCoefficient.leftTerm._simp_1_2` | `PrimeCoefficient` | `∀ {m n k : ℕ}, (m * n).Coprime k = (m.Coprime k ∧ n.Coprime k)` | propext, Quot.sound |
| `_private.PrimeCoefficient.0.PrimeCoefficient.leftTerm._simp_1_3` | `PrimeCoefficient` | `∀ {k m n : ℕ}, k.Coprime (m * n) = (k.Coprime m ∧ k.Coprime n)` | propext, Quot.sound |
| `_private.PrimeCoefficient.0.PrimeCoefficient.swap` | `PrimeCoefficient` | `∀ (d r s : ℕ), PrimeCoefficient.coeff d r s = PrimeCoefficient.coeff d s r` | propext, Classical.choice, Quot.sound |
| `_private.PrimeCoefficient.0.PrimeCoefficient.swap._simp_1_2` | `PrimeCoefficient` | `∀ {a b : Prop}, (a ∧ b) = (b ∧ a)` | propext |
| `_private.PrimeCoefficient.0.PrimeCoefficient.swap._simp_1_3` | `PrimeCoefficient` | `∀ {a b c : Prop}, ((a ∧ b) ∧ c) = (a ∧ b ∧ c)` | propext |
| `Rectangle.floorScale` | `Rectangle` | `∀ (A : ℝ) (p : ℕ), ⌊A / ↑p⌋₊ = ⌊A⌋₊ / p` | propext, Classical.choice, Quot.sound |
| `Rectangle.shift` | `Rectangle` | `∀ (p d A B : ℕ), Nat.Prime p → ¬p ∣ d → ∀ (w : ℕ → ℕ → ℝ), Rectangle.box d A B w = (Rectangle.box (d * p) A B w - Rectangle.box (d * p) (A / p) B fun r s => w (p * r) s) - Rectangle.box (d * p) A (B / p) fun r s => w r (p * s)` | propext, Classical.choice, Quot.sound |
| `_private.Rectangle.0.Rectangle.extract` | `Rectangle` | `∀ (p A : ℕ), 0 < p → ∀ (f : ℕ → ℝ), (∑ r ∈ Finset.Icc 1 A, if p ∣ r then f r else 0) = ∑ n ∈ Finset.Icc 1 (A / p), f (p * n)` | propext, Classical.choice, Quot.sound |
| `_private.Rectangle.0.Rectangle.extract._proof_1_2` | `Rectangle` | `∀ (p A k : ℕ), ¬1 ≤ k + 1 → False` | propext, Quot.sound |
| `_private.Rectangle.0.Rectangle.extract._simp_1_1` | `Rectangle` | `∀ {α : Type u_1} [inst : Preorder α] [inst_1 : LocallyFiniteOrder α] {a b x : α}, (x ∈ Finset.Icc a b) = (a ≤ x ∧ x ≤ b)` | propext, Classical.choice, Quot.sound |
| `choose_sub_two_le` | `ResidualFactor` | `∀ {i j : ℕ}, 2 ≤ i → 2 ≤ j → (i + j - 4).choose (i - 2) ≤ (i + j - 2).choose (i - 1)` | propext, Classical.choice, Quot.sound |
| `choose_sub_two_le._proof_1_1` | `ResidualFactor` | `∀ {i j : ℕ}, 2 ≤ i → 2 ≤ j → ¬i - 1 = i + j - 2 - (j - 1) → False` | propext, Quot.sound |
| `choose_sub_two_le._proof_1_2` | `ResidualFactor` | `∀ {i j : ℕ}, 2 ≤ i → 2 ≤ j → ¬j - 1 ≤ i + j - 2 → False` | propext, Quot.sound |
| `choose_sub_two_le._proof_1_3` | `ResidualFactor` | `∀ {i j : ℕ}, 2 ≤ i → 2 ≤ j → ¬i - 2 = i + j - 4 - (j - 2) → False` | propext, Quot.sound |
| `choose_sub_two_le._proof_1_4` | `ResidualFactor` | `∀ {i j : ℕ}, 2 ≤ i → 2 ≤ j → ¬j - 2 ≤ i + j - 4 → False` | propext, Quot.sound |
| `choose_sub_two_le._proof_1_5` | `ResidualFactor` | `∀ {i j : ℕ}, 2 ≤ i → 2 ≤ j → ¬i + j - 2 = i + j - 3 + 1 → False` | propext, Quot.sound |
| `choose_sub_two_le._proof_1_6` | `ResidualFactor` | `∀ {i : ℕ} {j : ℕ}, 2 ≤ j → ¬j - 1 = j - 2 + 1 → False` | propext, Quot.sound |
| `choose_sub_two_le._proof_1_7` | `ResidualFactor` | `∀ {i j : ℕ}, 2 ≤ i → 2 ≤ j → ¬i + j - 4 ≤ i + j - 3 → False` | propext, Quot.sound |
| `choose_sub_two_le._proof_1_8` | `ResidualFactor` | `∀ {i j : ℕ}, (i + j - 4).choose (j - 2) ≤ (i + j - 3).choose (j - 2) → ¬(i + j - 4).choose (j - 2) ≤ (i + j - 3).choose (j - 2) + (i + j - 3).choose (j - 1) → False` | propext, Quot.sound |
| `choose_succ_succ_add` | `ResidualFactor` | `∀ (n k : ℕ), (n + 1).choose (k + 1) = n.choose k + n.choose (k + 1)` | – |
| `one_div_sqrt_le` | `ResidualFactor` | `∀ (p : ℕ), 5 ≤ p → 1 / √↑p ≤ 13 / 29` | propext, Classical.choice, Quot.sound |
| `one_div_sqrt_le._proof_1_1` | `ResidualFactor` | `∀ (p : ℕ), 5 ≤ p → ¬0 < p → False` | propext, Quot.sound |
| `residualCoeff.eq_1` | `ResidualFactor` | `∀ (i j : ℕ), residualCoeff i j = transportCoeff i j - if 0 < i ∧ 0 < j then transportCoeff (i - 1) (j - 1) else 0` | – |
| `residualCoeff_const` | `ResidualFactor` | `residualCoeff 0 0 = 1` | propext |
| `residualCoeff_degree` | `ResidualFactor` | `∀ (i j : ℕ), (i, j) ≠ (0, 0) → residualCoeff i j ≠ 0 → 3 ≤ i + j` | propext, Classical.choice, Quot.sound |
| `residualCoeff_degree._proof_1_1` | `ResidualFactor` | `∀ (i j : ℕ), 0 < i → 0 < j → ¬(i = 1 ∧ j = 1) → ¬3 ≤ i + j → False` | propext, Classical.choice, Quot.sound |
| `residualCoeff_nonneg` | `ResidualFactor` | `∀ (i j : ℕ), 0 ≤ residualCoeff i j` | propext, Classical.choice, Quot.sound |
| `residualCoeff_nonneg._proof_1_1` | `ResidualFactor` | `∀ (j : ℕ), 0 < 1 ∧ 0 < j → ¬j = 1 → j - 1 = 0 → False` | propext, Quot.sound |
| `residualCoeff_nonneg._proof_1_2` | `ResidualFactor` | `∀ (i : ℕ), ¬i = 1 → 0 < i ∧ 0 < 1 → i - 1 = 0 → False` | propext, Quot.sound |
| `residualCoeff_nonneg._proof_1_3` | `ResidualFactor` | `∀ (i j : ℕ), 0 < i ∧ 0 < j → ¬i = 1 → ¬j = 1 → ¬0 < i - 1 → False` | propext, Quot.sound |
| `residualCoeff_nonneg._proof_1_4` | `ResidualFactor` | `∀ (i j : ℕ), 0 < i ∧ 0 < j → ¬j = 1 → ¬0 < j - 1 → False` | propext, Quot.sound |
| `residualCoeff_nonneg._proof_1_5` | `ResidualFactor` | `∀ (i j : ℕ), 0 < i ∧ 0 < j → ¬i = 1 → ¬j = 1 → ¬2 ≤ i → False` | propext, Quot.sound |
| `residualCoeff_nonneg._proof_1_6` | `ResidualFactor` | `∀ (i j : ℕ), 0 < i ∧ 0 < j → ¬j = 1 → ¬2 ≤ j → False` | propext, Quot.sound |
| `residualCoeff_nonneg._proof_1_7` | `ResidualFactor` | `∀ (i j : ℕ), 0 < i ∧ 0 < j → ¬i - 1 + (j - 1) - 2 = i + j - 4 → False` | propext, Quot.sound |
| `residualCoeff_nonneg._proof_1_8` | `ResidualFactor` | `∀ (i j : ℕ), 0 < i ∧ 0 < j → ¬i - 1 - 1 = i - 2 → False` | propext, Quot.sound |
| `residualCoeff_nonneg._proof_1_9` | `ResidualFactor` | `∀ (i j : ℕ), transportCoeff (i - 1) (j - 1) ≤ ↑((i + j - 2).choose (i - 1)) → ¬0 ≤ ↑((i + j - 2).choose (i - 1)) - transportCoeff (i - 1) (j - 1) → False` | propext, Quot.sound |
| `residualCoeff_one_one` | `ResidualFactor` | `residualCoeff 1 1 = 0` | propext, Classical.choice, Quot.sound |
| `residualCoeff_unit` | `ResidualFactor` | `∀ (j : ℕ), 2 ≤ j → residualCoeff 1 j = 1` | propext, Classical.choice, Quot.sound |
| `residualCoeff_unit._proof_1_1` | `ResidualFactor` | `∀ (j : ℕ), 2 ≤ j → ¬0 < j → False` | propext, Quot.sound |
| `residualCoeff_unit._proof_1_2` | `ResidualFactor` | `∀ (j : ℕ), 2 ≤ j → j - 1 = 0 → False` | propext, Quot.sound |
| `residualCoeff_zero_mixed` | `ResidualFactor` | `∀ (i j : ℕ), i = 0 ∧ j ≠ 0 ∨ j = 0 ∧ i ≠ 0 → residualCoeff i j = 0` | propext |
| `residualDiag._proof_1` | `ResidualFactor` | `(1 + 1).AtLeastTwo` | propext |
| `residualDiag_bound` | `ResidualFactor` | `∀ (p : ℕ), 5 ≤ p → residualDiag p ≤ 1 + 15 * ↑p ^ (-(3 / 2))` | propext, Classical.choice, Quot.sound |
| `residualDiag_bound._proof_1_1` | `ResidualFactor` | `∀ (p : ℕ), 5 ≤ p → ¬0 < p → False` | propext, Quot.sound |
| `residualDiag_excess_nonneg` | `ResidualFactor` | `∀ (p : ℕ), 5 ≤ p → 0 ≤ residualDiag p - 1` | propext, Classical.choice, Quot.sound |
| `residualDiag_excess_nonneg._proof_1_1` | `ResidualFactor` | `∀ (p : ℕ), 5 ≤ p → ¬0 < p → False` | propext, Quot.sound |
| `residual_excess_summable` | `ResidualFactor` | `Summable fun n => if Nat.Prime n ∧ 5 ≤ n then residualDiag n - 1 else 0` | propext, Classical.choice, Quot.sound |
| `transportCoeff.eq_1` | `ResidualFactor` | `∀ (i j : ℕ), transportCoeff i j = if i = 0 ∧ j = 0 then 1 else if 0 < i ∧ 0 < j then ↑((i + j - 2).choose (i - 1)) else 0` | – |
| `transportCoeff_choose` | `ResidualFactor` | `∀ {i j : ℕ}, 0 < i → 0 < j → transportCoeff i j = ↑((i + j - 2).choose (i - 1))` | propext |
| `transportCoeff_choose._simp_1_1` | `ResidualFactor` | `∀ {α : Type u_1} [inst : Preorder α] {a b : α}, b < a → (a = b) = False` | propext |
| `transportCoeff_convolution` | `ResidualFactor` | `∀ (m i j : ℕ), min i j = m → ∑ k ∈ Finset.range (m + 1), residualCoeff (i - k) (j - k) = transportCoeff i j` | propext, Classical.choice, Quot.sound |
| `transportCoeff_convolution._proof_1_1` | `ResidualFactor` | `∀ (i j : ℕ), min i j = 0 → ¬(i = 0 ∨ j = 0) → False` | propext, Quot.sound |
| `transportCoeff_convolution._proof_1_4` | `ResidualFactor` | `∀ (m i j : ℕ), min i j = m + 1 → ¬0 < i → False` | propext, Quot.sound |
| `transportCoeff_convolution._proof_1_5` | `ResidualFactor` | `∀ (m i j : ℕ), min i j = m + 1 → 0 < i → ¬0 < j → False` | propext, Quot.sound |
| `transportCoeff_convolution._proof_1_6` | `ResidualFactor` | `∀ (m i j : ℕ), min i j = m + 1 → 0 < i → 0 < j → ¬min (i - 1) (j - 1) = m → False` | propext, Quot.sound |
| `transportCoeff_convolution._proof_1_7` | `ResidualFactor` | `∀ (m i j k : ℕ), ¬i - (k + 1) = i - 1 - k → False` | propext, Quot.sound |
| `transportCoeff_convolution._proof_1_8` | `ResidualFactor` | `∀ (m i j k : ℕ), ¬j - (k + 1) = j - 1 - k → False` | propext, Quot.sound |
| `transportCoeff_convolution._proof_1_9` | `ResidualFactor` | `∀ (m i j : ℕ), ¬transportCoeff (i - 1) (j - 1) + (transportCoeff i j - transportCoeff (i - 1) (j - 1)) = transportCoeff i j → False` | propext, Quot.sound |
| `transportCoeff_origin` | `ResidualFactor` | `transportCoeff 0 0 = 1` | propext |
| `transportCoeff_zero_left` | `ResidualFactor` | `∀ {j : ℕ}, j ≠ 0 → transportCoeff 0 j = 0` | propext |
| `transportCoeff_zero_right` | `ResidualFactor` | `∀ {i : ℕ}, i ≠ 0 → transportCoeff i 0 = 0` | propext |
| `SquarefreeSupport.abel` | `SquarefreeSupport` | `∀ {α : Type u_1} [inst : CommRing α] (a f : ℕ → α) (D : ℕ), ∑ k ∈ Finset.range (D + 1), a k * f k = (∑ i ∈ Finset.range (D + 1), a i) * f D - ∑ k ∈ Finset.range D, (∑ i ∈ Finset.range (k + 1), a i) * (f (k + 1) - f k)` | propext, Classical.choice, Quot.sound |
| `SquarefreeSupport.moebiusSq_sum` | `SquarefreeSupport` | `∀ {n : ℕ}, ArithmeticFunction.moebius n ^ 2 = ∑ d ∈ n.divisors, if d * d ∣ n then ArithmeticFunction.moebius d else 0` | propext, Classical.choice, Quot.sound |
| `SquarefreeSupport.moebiusSq_sum._simp_1_1` | `SquarefreeSupport` | `∀ {n m : ℕ}, (n ∈ m.divisors) = (n ∣ m ∧ m ≠ 0)` | propext, Classical.choice, Quot.sound |
| `SquarefreeSupport.moebiusSq_sum._simp_1_2` | `SquarefreeSupport` | `∀ {a b c : Prop}, ((a ∧ b) ∧ c) = (a ∧ b ∧ c)` | propext |
| `SquarefreeSupport.reindex` | `SquarefreeSupport` | `∀ (g : ℕ → ℝ) (N : ℕ), ∑ n ∈ Finset.Ico 1 (N + 1), ↑(ArithmeticFunction.moebius n) ^ 2 * g n = ∑ d ∈ Finset.Ico 1 (N + 1), ↑(ArithmeticFunction.moebius d) * ∑ m ∈ Finset.Ico 1 (N + 1), if d * d * m ≤ N then g (d * d * m) else 0` | propext, Classical.choice, Quot.sound |
| `SquarefreeSupport.reindex._proof_1_1` | `SquarefreeSupport` | `∀ (N n : ℕ), 1 ≤ n → n = 0 → False` | propext, Quot.sound |
| `SquarefreeSupport.transferTrivial` | `SquarefreeSupport` | `∀ {f : ℕ → ℝ} {Y L F : ℝ}, 0 ≤ L → 0 ≤ F → 0 < Y → (∀ (k : ℕ), \|f k\| ≤ F) → (∀ (k : ℕ), \|f (k + 1) - f k\| ≤ L / Y) → ∀ (D : ℕ), \|∑ k ∈ Finset.range (D + 1), ↑(ArithmeticFunction.moebius k) * f k\| ≤ F * (↑D + 1) + L * ↑D * (↑D + 1) / (2 * Y)` | propext, Classical.choice, Quot.sound |
| `SquarefreeSupport.weightFactor` | `SquarefreeSupport` | `∀ {w : ℕ → ℝ} {N d m : ℕ}, 1 ≤ d → (if d * d * m ≤ N then w (d * d * m) / (↑d * ↑d * ↑m) else 0) = 1 / ↑(d * d) * if d * d * m ≤ N then w (d * d * m) / ↑m else 0` | propext, Classical.choice, Quot.sound |
| `SquarefreeSupport.weightFactor._simp_1_1` | `SquarefreeSupport` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 2] [NeZero 2], (2 = 0) = False` | propext |
| `SquarefreeSupport.weightFactor._simp_1_2` | `SquarefreeSupport` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 3] [NeZero 3], (3 = 0) = False` | propext |
| `SquarefreeSupport.weightFactor._simp_1_3` | `SquarefreeSupport` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 4] [NeZero 4], (4 = 0) = False` | propext |
| `SquarefreeSupport.weightFactor._simp_1_4` | `SquarefreeSupport` | `∀ {M₀ : Type u_1} [inst : Mul M₀] [inst_1 : Zero M₀] [NoZeroDivisors M₀] {a b : M₀}, a ≠ 0 → b ≠ 0 → (a * b = 0) = False` | propext |
| `SquarefreeSupport.weightFactor._simp_1_5` | `SquarefreeSupport` | `∀ {M₀ : Type u_1} [inst : MonoidWithZero M₀] {a : M₀} [IsReduced M₀] (n : ℕ), a ≠ 0 → (a ^ n = 0) = False` | propext |
| `SquarefreeSupport.weightFactor._simp_1_6` | `SquarefreeSupport` | `∀ {G₀ : Type u_3} [inst : GroupWithZero G₀] {a : G₀} (n : ℤ), a ≠ 0 → (a ^ n = 0) = False` | propext, Classical.choice, Quot.sound |
| `SquarefreeSupport.weightFactor._simp_1_7` | `SquarefreeSupport` | `∀ {R : Type u_1} [inst : AddMonoidWithOne R] [CharZero R] (n : ℕ), (↑n + 1 = 0) = False` | propext |
| `RectTransport.transfer` | `Transport` | `∀ {S : Type u_1} (D : (S → ℝ) →ₗ[ℝ] S → ℝ), Monotone ⇑D → ∀ (q x h : S → ℝ) (s : S) (n : ℕ) {l C : ℝ}, 0 ≤ l → l < 1 → 0 ≤ h s → 0 ≤ C → q ≤ C • h → x = q + D x → D h = l • h → (⇑D)^[n] x s = 0 → x s ≤ C / (1 - l) * h s` | propext, Classical.choice, Quot.sound |
| `RectTransport.transfer._abel_1_1` | `Transport` | `∀ {S : Type u_1} (D : (S → ℝ) →ₗ[ℝ] S → ℝ) (q x : S → ℝ) (k : ℕ), ∑ j ∈ Finset.range k, (⇑D)^[j] q + ((⇑D)^[k] q + (⇑D)^[k] (D x)) = ∑ x ∈ Finset.range k, (⇑D)^[x] q + (⇑D)^[k] q + (⇑D)^[k] (D x)` | propext, Classical.choice, Quot.sound |
| `moebius_mul_moebius_mul_zeta` | `VaughanIdentity` | `∀ {R : Type u_1} [inst : CommRing R], ↑ArithmeticFunction.moebius * ↑ArithmeticFunction.zeta = 1 → ↑ArithmeticFunction.moebius * ↑ArithmeticFunction.moebius * ↑ArithmeticFunction.zeta = ↑ArithmeticFunction.moebius` | propext, Classical.choice, Quot.sound |
| `moebius_mul_moebius_paritaet` | `VaughanIdentity` | `∀ {a b : ℕ}, Squarefree a → Squarefree b → ArithmeticFunction.moebius a * ArithmeticFunction.moebius b = (-1) ^ (ArithmeticFunction.cardFactors a + ArithmeticFunction.cardFactors b)` | propext, Classical.choice, Quot.sound |
| `moebius_mul_zeta_int` | `VaughanIdentity` | `ArithmeticFunction.moebius * ↑ArithmeticFunction.zeta = 1` | propext, Classical.choice, Quot.sound |
| `paritaet_diagonal_gerade` | `VaughanIdentity` | `∀ {m : ℕ}, Squarefree m → ArithmeticFunction.moebius m * ArithmeticFunction.moebius m = (-1) ^ (2 * ArithmeticFunction.cardFactors m)` | propext, Classical.choice, Quot.sound |
| `vaughan_identity` | `VaughanIdentity` | `∀ {R : Type u_1} [inst : CommRing R] (a : ArithmeticFunction R), ↑ArithmeticFunction.moebius * ↑ArithmeticFunction.zeta = 1 → ↑ArithmeticFunction.moebius = a + a - a * a * ↑ArithmeticFunction.zeta + (↑ArithmeticFunction.moebius - a) * (↑ArithmeticFunction.moebius - a) * ↑ArithmeticFunction.zeta` | propext, Classical.choice, Quot.sound |

## SSZ-Core – SSZ: Carmen Core 0.4 (zeitlich-phasenbezogener Kern)

| Satz | Modul | Elaborierter Typ | Axiome |
|---|---|---|---|
| `CarmenCore.clockRate.eq_1` | `CarmenCore.Clock` | `∀ (N : ℝ), CarmenCore.clockRate N = 4 / N` | propext, Classical.choice, Quot.sound |
| `CarmenCore.clock_rate_decreases` | `CarmenCore.Clock` | `∀ (N M : ℝ), 0 < N → N < M → CarmenCore.clockRate M < CarmenCore.clockRate N` | propext, Classical.choice, Quot.sound |
| `CarmenCore.duration_scale_invariant` | `CarmenCore.Clock` | `∀ (T U k : ℝ), U ≠ 0 → k ≠ 0 → k * T / (k * U) = T / U` | propext, Classical.choice, Quot.sound |
| `CarmenCore.duration_scale_invariant._simp_1_1` | `CarmenCore.Clock` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 2] [NeZero 2], (2 = 0) = False` | propext |
| `CarmenCore.duration_scale_invariant._simp_1_2` | `CarmenCore.Clock` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 3] [NeZero 3], (3 = 0) = False` | propext |
| `CarmenCore.duration_scale_invariant._simp_1_3` | `CarmenCore.Clock` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 4] [NeZero 4], (4 = 0) = False` | propext |
| `CarmenCore.duration_scale_invariant._simp_1_4` | `CarmenCore.Clock` | `∀ {M₀ : Type u_1} [inst : Mul M₀] [inst_1 : Zero M₀] [NoZeroDivisors M₀] {a b : M₀}, a ≠ 0 → b ≠ 0 → (a * b = 0) = False` | propext |
| `CarmenCore.duration_scale_invariant._simp_1_5` | `CarmenCore.Clock` | `∀ {M₀ : Type u_1} [inst : MonoidWithZero M₀] {a : M₀} [IsReduced M₀] (n : ℕ), a ≠ 0 → (a ^ n = 0) = False` | propext |
| `CarmenCore.duration_scale_invariant._simp_1_6` | `CarmenCore.Clock` | `∀ {G₀ : Type u_3} [inst : GroupWithZero G₀] {a : G₀} (n : ℤ), a ≠ 0 → (a ^ n = 0) = False` | propext, Classical.choice, Quot.sound |
| `CarmenCore.duration_scale_invariant._simp_1_7` | `CarmenCore.Clock` | `∀ {R : Type u_1} [inst : AddMonoidWithOne R] [CharZero R] (n : ℕ), (↑n + 1 = 0) = False` | propext |
| `CarmenCore.energy_convention_conflict` | `CarmenCore.Clock` | `∀ (h f N : ℝ), h ≠ 0 → f ≠ 0 → h * f * (N / 4) = h * f → N = 4` | propext, Classical.choice, Quot.sound |
| `CarmenCore.factor_rate_inverse` | `CarmenCore.Clock` | `∀ (N : ℝ), N ≠ 0 → CarmenCore.segmentFactor N * CarmenCore.clockRate N = 1` | propext, Classical.choice, Quot.sound |
| `CarmenCore.latency.eq_1` | `CarmenCore.Clock` | `∀ (a b c d : ℝ), CarmenCore.latency a b c d = a + b + c + d` | propext, Classical.choice, Quot.sound |
| `CarmenCore.noninteger_effective_count` | `CarmenCore.Clock` | `CarmenCore.latency 1 1 1 (1 / 2) = 7 / 2` | propext, Classical.choice, Quot.sound |
| `CarmenCore.operational_rate` | `CarmenCore.Clock` | `∀ (t0 N : ℝ), t0 ≠ 0 → N ≠ 0 → 4 * t0 / (N * t0) = CarmenCore.clockRate N` | propext, Classical.choice, Quot.sound |
| `CarmenCore.positive_latency` | `CarmenCore.Clock` | `∀ (a b c d : ℝ), 0 < a → 0 < b → 0 < c → 0 < d → 0 < CarmenCore.latency a b c d` | propext, Classical.choice, Quot.sound |
| `CarmenCore.rate_positive` | `CarmenCore.Clock` | `∀ (N : ℝ), 0 < N → 0 < CarmenCore.clockRate N` | propext, Classical.choice, Quot.sound |
| `CarmenCore.reference_factor` | `CarmenCore.Clock` | `CarmenCore.segmentFactor 4 = 1` | propext, Classical.choice, Quot.sound |
| `CarmenCore.reference_rate` | `CarmenCore.Clock` | `CarmenCore.clockRate 4 = 1` | propext, Classical.choice, Quot.sound |
| `CarmenCore.reference_xi` | `CarmenCore.Clock` | `CarmenCore.xi 4 = 0` | propext, Classical.choice, Quot.sound |
| `CarmenCore.same_frequency_forces_reference` | `CarmenCore.Clock` | `∀ (f0 N : ℝ), 0 < f0 → 0 < N → CarmenCore.structuralFrequency f0 N = CarmenCore.coordinateClockFrequency f0 N → N = 4` | propext, Classical.choice, Quot.sound |
| `CarmenCore.same_latency_different_phases` | `CarmenCore.Clock` | `CarmenCore.latency 1 1 1 1 = CarmenCore.latency (1 / 2) (3 / 2) 1 1 ∧ 1 ≠ 1 / 2` | propext, Classical.choice, Quot.sound |
| `CarmenCore.segmentFactor._proof_1` | `CarmenCore.Clock` | `(3 + 1).AtLeastTwo` | propext |
| `CarmenCore.segmentFactor.eq_1` | `CarmenCore.Clock` | `∀ (N : ℝ), CarmenCore.segmentFactor N = N / 4` | propext, Classical.choice, Quot.sound |
| `CarmenCore.structural_clock_product` | `CarmenCore.Clock` | `∀ (f0 N : ℝ), N ≠ 0 → CarmenCore.structuralFrequency f0 N * CarmenCore.coordinateClockFrequency f0 N = f0 ^ 2` | propext, Classical.choice, Quot.sound |
| `CarmenCore.structural_clock_product._simp_1_1` | `CarmenCore.Clock` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 2] [NeZero 2], (2 = 0) = False` | propext |
| `CarmenCore.structural_clock_product._simp_1_2` | `CarmenCore.Clock` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 3] [NeZero 3], (3 = 0) = False` | propext |
| `CarmenCore.structural_clock_product._simp_1_3` | `CarmenCore.Clock` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 4] [NeZero 4], (4 = 0) = False` | propext |
| `CarmenCore.structural_clock_product._simp_1_4` | `CarmenCore.Clock` | `∀ {M₀ : Type u_1} [inst : Mul M₀] [inst_1 : Zero M₀] [NoZeroDivisors M₀] {a b : M₀}, a ≠ 0 → b ≠ 0 → (a * b = 0) = False` | propext |
| `CarmenCore.structural_clock_product._simp_1_5` | `CarmenCore.Clock` | `∀ {M₀ : Type u_1} [inst : MonoidWithZero M₀] {a : M₀} [IsReduced M₀] (n : ℕ), a ≠ 0 → (a ^ n = 0) = False` | propext |
| `CarmenCore.structural_clock_product._simp_1_6` | `CarmenCore.Clock` | `∀ {G₀ : Type u_3} [inst : GroupWithZero G₀] {a : G₀} (n : ℤ), a ≠ 0 → (a ^ n = 0) = False` | propext, Classical.choice, Quot.sound |
| `CarmenCore.structural_clock_product._simp_1_7` | `CarmenCore.Clock` | `∀ {R : Type u_1} [inst : AddMonoidWithOne R] [CharZero R] (n : ℕ), (↑n + 1 = 0) = False` | propext |
| `CarmenCore.structural_frequency_increases` | `CarmenCore.Clock` | `∀ (f0 N M : ℝ), 0 < f0 → N < M → CarmenCore.structuralFrequency f0 N < CarmenCore.structuralFrequency f0 M` | propext, Classical.choice, Quot.sound |
| `CarmenCore.xi.eq_1` | `CarmenCore.Clock` | `∀ (N : ℝ), CarmenCore.xi N = CarmenCore.segmentFactor N - 1` | propext, Classical.choice, Quot.sound |
| `CarmenCore.xi_nonneg_iff` | `CarmenCore.Clock` | `∀ (N : ℝ), 0 ≤ CarmenCore.xi N ↔ 4 ≤ N` | propext, Classical.choice, Quot.sound |
| `CarmenCore.factorization_rectangle` | `CarmenCore.Factorization` | `∀ {ι κ : Type} (D : ι → κ → ℝ), (∃ a b, ∀ (i : ι) (j : κ), D i j = a i * b j) → ∀ (i k : ι) (j l : κ), D i j * D k l = D i l * D k j` | propext, Classical.choice, Quot.sound |
| `CarmenCore.factorization_unique_normalized` | `CarmenCore.Factorization` | `∀ {ι κ : Type} (i0 : ι) (a a' : ι → ℝ) (b b' : κ → ℝ) (j0 : κ), a i0 = 1 → a' i0 = 1 → b j0 ≠ 0 → (∀ (i : ι) (j : κ), a i * b j = a' i * b' j) → a = a' ∧ b = b'` | propext, Classical.choice, Quot.sound |
| `CarmenCore.factors_not_identified` | `CarmenCore.Factorization` | `CarmenCore.totalRate 1 2 = CarmenCore.totalRate 2 1 ∧ 1 ≠ 2` | propext, Classical.choice, Quot.sound |
| `CarmenCore.rank_one_rectangle` | `CarmenCore.Factorization` | `∀ (a b c d : ℝ), a * c * (b * d) = a * d * (b * c)` | propext, Classical.choice, Quot.sound |
| `CarmenCore.rectangle_factorization` | `CarmenCore.Factorization` | `∀ {ι κ : Type} (i0 : ι) (j0 : κ) (D : ι → κ → ℝ), D i0 j0 ≠ 0 → (∀ (i : ι) (j : κ), D i j * D i0 j0 = D i j0 * D i0 j) → ∃ a b, ∀ (i : ι) (j : κ), D i j = a i * b j` | propext, Classical.choice, Quot.sound |
| `CarmenCore.totalRate.eq_1` | `CarmenCore.Factorization` | `∀ (i o : ℝ), CarmenCore.totalRate i o = 1 / (i * o)` | propext, Classical.choice, Quot.sound |
| `CarmenCore.total_rate_degeneracy` | `CarmenCore.Factorization` | `∀ (i o k : ℝ), i ≠ 0 → o ≠ 0 → k ≠ 0 → CarmenCore.totalRate (k * i) (o / k) = CarmenCore.totalRate i o` | propext, Classical.choice, Quot.sound |
| `CarmenCore.total_rate_factor` | `CarmenCore.Factorization` | `∀ (i o : ℝ), i ≠ 0 → o ≠ 0 → CarmenCore.totalRate i o = 1 / i * (1 / o)` | propext, Classical.choice, Quot.sound |
| `CarmenCore.clock_frequency_ratio` | `CarmenCore.Frequency` | `∀ (f N M : ℝ), f ≠ 0 → N ≠ 0 → M ≠ 0 → CarmenCore.coordinateClockFrequency f M / CarmenCore.coordinateClockFrequency f N = N / M` | propext, Classical.choice, Quot.sound |
| `CarmenCore.closed_edges_exact` | `CarmenCore.Frequency` | `∀ {ι : Type} (o : ι) (d : ι → ι → ℝ), CarmenCore.triangleClosed d → CarmenCore.exactEdges d` | propext, Classical.choice, Quot.sound |
| `CarmenCore.common_redshift_preserves_order` | `CarmenCore.Frequency` | `∀ (D a b : ℝ), 0 < D → (D * a < D * b ↔ a < b)` | propext, Classical.choice, Quot.sound |
| `CarmenCore.common_redshift_ratio` | `CarmenCore.Frequency` | `∀ (D a b : ℝ), D ≠ 0 → b ≠ 0 → D * a / (D * b) = a / b` | propext, Classical.choice, Quot.sound |
| `CarmenCore.common_redshift_ratio._simp_1_1` | `CarmenCore.Frequency` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 2] [NeZero 2], (2 = 0) = False` | propext |
| `CarmenCore.common_redshift_ratio._simp_1_2` | `CarmenCore.Frequency` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 3] [NeZero 3], (3 = 0) = False` | propext |
| `CarmenCore.common_redshift_ratio._simp_1_3` | `CarmenCore.Frequency` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 4] [NeZero 4], (4 = 0) = False` | propext |
| `CarmenCore.common_redshift_ratio._simp_1_4` | `CarmenCore.Frequency` | `∀ {M₀ : Type u_1} [inst : Mul M₀] [inst_1 : Zero M₀] [NoZeroDivisors M₀] {a b : M₀}, a ≠ 0 → b ≠ 0 → (a * b = 0) = False` | propext |
| `CarmenCore.common_redshift_ratio._simp_1_5` | `CarmenCore.Frequency` | `∀ {M₀ : Type u_1} [inst : MonoidWithZero M₀] {a : M₀} [IsReduced M₀] (n : ℕ), a ≠ 0 → (a ^ n = 0) = False` | propext |
| `CarmenCore.common_redshift_ratio._simp_1_6` | `CarmenCore.Frequency` | `∀ {G₀ : Type u_3} [inst : GroupWithZero G₀] {a : G₀} (n : ℤ), a ≠ 0 → (a ^ n = 0) = False` | propext, Classical.choice, Quot.sound |
| `CarmenCore.common_redshift_ratio._simp_1_7` | `CarmenCore.Frequency` | `∀ {R : Type u_1} [inst : AddMonoidWithOne R] [CharZero R] (n : ℕ), (↑n + 1 = 0) = False` | propext |
| `CarmenCore.edge_residual_obstruction` | `CarmenCore.Frequency` | `∀ {ι : Type} (d : ι → ι → ℝ) (i j k : ι), d i j + d j k + d k i ≠ 0 → ¬CarmenCore.exactEdges d` | propext, Classical.choice, Quot.sound |
| `CarmenCore.endpoint_log_triangle` | `CarmenCore.Frequency` | `∀ (a b c : ℝ), 0 < a → 0 < b → 0 < c → Real.log (a / b) + Real.log (b / c) + Real.log (c / a) = 0` | propext, Classical.choice, Quot.sound |
| `CarmenCore.endpoint_triangle` | `CarmenCore.Frequency` | `∀ (a b c : ℝ), a ≠ 0 → b ≠ 0 → c ≠ 0 → a / b * (b / c) * (c / a) = 1` | propext, Classical.choice, Quot.sound |
| `CarmenCore.endpoint_triangle_not_curvature_detector` | `CarmenCore.Frequency` | `∀ (a b c : ℝ), 0 < a → 0 < b → 0 < c → Real.log (a / b) + Real.log (b / c) + Real.log (c / a) = 0` | propext, Classical.choice, Quot.sound |
| `CarmenCore.exact_edges_closed` | `CarmenCore.Frequency` | `∀ {ι : Type} (d : ι → ι → ℝ), CarmenCore.exactEdges d → CarmenCore.triangleClosed d` | propext, Classical.choice, Quot.sound |
| `CarmenCore.inverse_ratios_conflict` | `CarmenCore.Frequency` | `∀ (N M : ℝ), 0 < N → 0 < M → N / M = M / N → N = M` | propext, Classical.choice, Quot.sound |
| `CarmenCore.locked_signal_no_shift` | `CarmenCore.Frequency` | `∀ (f D1 D2 : ℝ), D1 ≠ 0 → D2 ≠ 0 → f * D1 / D1 = f * D2 / D2` | propext, Classical.choice, Quot.sound |
| `CarmenCore.locked_signal_no_shift._simp_1_1` | `CarmenCore.Frequency` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 2] [NeZero 2], (2 = 0) = False` | propext |
| `CarmenCore.locked_signal_no_shift._simp_1_2` | `CarmenCore.Frequency` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 3] [NeZero 3], (3 = 0) = False` | propext |
| `CarmenCore.locked_signal_no_shift._simp_1_3` | `CarmenCore.Frequency` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 4] [NeZero 4], (4 = 0) = False` | propext |
| `CarmenCore.locked_signal_no_shift._simp_1_4` | `CarmenCore.Frequency` | `∀ {M₀ : Type u_1} [inst : Mul M₀] [inst_1 : Zero M₀] [NoZeroDivisors M₀] {a b : M₀}, a ≠ 0 → b ≠ 0 → (a * b = 0) = False` | propext |
| `CarmenCore.locked_signal_no_shift._simp_1_5` | `CarmenCore.Frequency` | `∀ {M₀ : Type u_1} [inst : MonoidWithZero M₀] {a : M₀} [IsReduced M₀] (n : ℕ), a ≠ 0 → (a ^ n = 0) = False` | propext |
| `CarmenCore.locked_signal_no_shift._simp_1_6` | `CarmenCore.Frequency` | `∀ {G₀ : Type u_3} [inst : GroupWithZero G₀] {a : G₀} (n : ℤ), a ≠ 0 → (a ^ n = 0) = False` | propext, Classical.choice, Quot.sound |
| `CarmenCore.locked_signal_no_shift._simp_1_7` | `CarmenCore.Frequency` | `∀ {R : Type u_1} [inst : AddMonoidWithOne R] [CharZero R] (n : ℕ), (↑n + 1 = 0) = False` | propext |
| `CarmenCore.stationary_redshift` | `CarmenCore.Frequency` | `∀ (N : ℝ), N ≠ 0 → 1 / CarmenCore.clockRate N - 1 = CarmenCore.xi N` | propext, Classical.choice, Quot.sound |
| `CarmenCore.stationary_redshift._simp_1_1` | `CarmenCore.Frequency` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 2] [NeZero 2], (2 = 0) = False` | propext |
| `CarmenCore.stationary_redshift._simp_1_2` | `CarmenCore.Frequency` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 3] [NeZero 3], (3 = 0) = False` | propext |
| `CarmenCore.stationary_redshift._simp_1_3` | `CarmenCore.Frequency` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 4] [NeZero 4], (4 = 0) = False` | propext |
| `CarmenCore.stationary_redshift._simp_1_4` | `CarmenCore.Frequency` | `∀ {M₀ : Type u_1} [inst : Mul M₀] [inst_1 : Zero M₀] [NoZeroDivisors M₀] {a b : M₀}, a ≠ 0 → b ≠ 0 → (a * b = 0) = False` | propext |
| `CarmenCore.stationary_redshift._simp_1_5` | `CarmenCore.Frequency` | `∀ {M₀ : Type u_1} [inst : MonoidWithZero M₀] {a : M₀} [IsReduced M₀] (n : ℕ), a ≠ 0 → (a ^ n = 0) = False` | propext |
| `CarmenCore.stationary_redshift._simp_1_6` | `CarmenCore.Frequency` | `∀ {G₀ : Type u_3} [inst : GroupWithZero G₀] {a : G₀} (n : ℤ), a ≠ 0 → (a ^ n = 0) = False` | propext, Classical.choice, Quot.sound |
| `CarmenCore.stationary_redshift._simp_1_7` | `CarmenCore.Frequency` | `∀ {R : Type u_1} [inst : AddMonoidWithOne R] [CharZero R] (n : ℕ), (↑n + 1 = 0) = False` | propext |
| `CarmenCore.stationary_signal_ratio` | `CarmenCore.Frequency` | `∀ (f N M : ℝ), f ≠ 0 → N ≠ 0 → M ≠ 0 → CarmenCore.localSignalFrequency f M / CarmenCore.localSignalFrequency f N = M / N` | propext, Classical.choice, Quot.sound |
| `CarmenCore.triangle_gauge_invariant` | `CarmenCore.Frequency` | `∀ (ab bc ca pa pb pc : ℝ), ab + pa - pb + (bc + pb - pc) + (ca + pc - pa) = ab + bc + ca` | propext, Classical.choice, Quot.sound |
| `CarmenCore.v15Boost.eq_1` | `CarmenCore.MomentTransport` | `∀ (g s t x : ℝ), CarmenCore.v15Boost g s t x = (g * t - s * x, g * x - s * t)` | propext, Classical.choice, Quot.sound |
| `CarmenCore.v15Cartesian._proof_1` | `CarmenCore.MomentTransport` | `(1 + 1).AtLeastTwo` | propext |
| `CarmenCore.v15Cartesian.eq_1` | `CarmenCore.MomentTransport` | `∀ (p m : ℝ), CarmenCore.v15Cartesian p m = ((p + m) / 2, (p - m) / 2)` | propext, Classical.choice, Quot.sound |
| `CarmenCore.v15Null.eq_1` | `CarmenCore.MomentTransport` | `∀ (t x : ℝ), CarmenCore.v15Null t x = (t + x, t - x)` | propext, Classical.choice, Quot.sound |
| `CarmenCore.v15Scale.eq_1` | `CarmenCore.MomentTransport` | `∀ (r : ℝ) (z : ℝ × ℝ), CarmenCore.v15Scale r z = (z.1 / r, r * z.2)` | propext, Classical.choice, Quot.sound |
| `CarmenCore.v15_aberration_den` | `CarmenCore.MomentTransport` | `∀ (b x : ℝ), \|b\| < 1 → \|x\| ≤ 1 → 0 < 1 - b * x` | propext, Classical.choice, Quot.sound |
| `CarmenCore.v15_aberration_inverse` | `CarmenCore.MomentTransport` | `∀ (b x : ℝ), 1 - b * x ≠ 0 → 1 - b ^ 2 ≠ 0 → CarmenCore.v15Aberration (-b) (CarmenCore.v15Aberration b x) = x` | propext, Classical.choice, Quot.sound |
| `CarmenCore.v15_aberration_square` | `CarmenCore.MomentTransport` | `∀ (b x : ℝ), 1 - b * x ≠ 0 → 1 - CarmenCore.v15Aberration b x ^ 2 = (1 - b ^ 2) * (1 - x ^ 2) / (1 - b * x) ^ 2` | propext, Classical.choice, Quot.sound |
| `CarmenCore.v15_boost_comp` | `CarmenCore.MomentTransport` | `∀ (g s a b t x : ℝ), CarmenCore.v15Boost g s (CarmenCore.v15Boost a b t x).1 (CarmenCore.v15Boost a b t x).2 = CarmenCore.v15Boost (g * a + s * b) (g * b + s * a) t x` | propext, Classical.choice, Quot.sound |
| `CarmenCore.v15_boost_factors` | `CarmenCore.MomentTransport` | `∀ (g s : ℝ), g ^ 2 - s ^ 2 = 1 → (g - s) * (g + s) = 1` | propext, Classical.choice, Quot.sound |
| `CarmenCore.v15_boost_interval` | `CarmenCore.MomentTransport` | `∀ (g s t x : ℝ), g ^ 2 - s ^ 2 = 1 → (CarmenCore.v15Boost g s t x).1 ^ 2 - (CarmenCore.v15Boost g s t x).2 ^ 2 = t ^ 2 - x ^ 2` | propext, Classical.choice, Quot.sound |
| `CarmenCore.v15_boost_inverse` | `CarmenCore.MomentTransport` | `∀ (g s t x : ℝ), g ^ 2 - s ^ 2 = 1 → CarmenCore.v15Boost g (-s) (CarmenCore.v15Boost g s t x).1 (CarmenCore.v15Boost g s t x).2 = (t, x)` | propext, Classical.choice, Quot.sound |
| `CarmenCore.v15_boost_null` | `CarmenCore.MomentTransport` | `∀ (g s t x : ℝ), CarmenCore.v15Null (CarmenCore.v15Boost g s t x).1 (CarmenCore.v15Boost g s t x).2 = ((g - s) * (t + x), (g + s) * (t - x))` | propext, Classical.choice, Quot.sound |
| `CarmenCore.v15_cartesian_inverse` | `CarmenCore.MomentTransport` | `∀ (p m : ℝ), CarmenCore.v15Null (CarmenCore.v15Cartesian p m).1 (CarmenCore.v15Cartesian p m).2 = (p, m)` | propext, Classical.choice, Quot.sound |
| `CarmenCore.v15_cocycle` | `CarmenCore.MomentTransport` | `∀ {G : Type u_1} [inst : Group G] (L2 L1 B0 B1 B2 : G), B2⁻¹ * L2 * B1 * (B1⁻¹ * L1 * B0) = B2⁻¹ * (L2 * L1) * B0` | propext |
| `CarmenCore.v15_cocycle._simp_1_1` | `CarmenCore.MomentTransport` | `∀ {G : Type u_1} [inst : DivInvMonoid G] (x : G), x⁻¹ = x ^ (-1)` | – |
| `CarmenCore.v15_cocycle._simp_1_2` | `CarmenCore.MomentTransport` | `∀ {G : Type u_1} [inst : DivInvMonoid G] (a : G) (n : ℕ), a ^ n = a ^ ↑n` | – |
| `CarmenCore.v15_cocycle._simp_1_3` | `CarmenCore.MomentTransport` | `∀ {α : Type u_1} [inst : DivisionMonoid α] (a : α) (m n : ℤ), (a ^ m) ^ n = a ^ (m * n)` | propext |
| `CarmenCore.v15_cocycle._simp_1_4` | `CarmenCore.MomentTransport` | `∀ {G : Type u_1} [inst : Semigroup G] (a b c : G), a * (b * c) = a * b * c` | – |
| `CarmenCore.v15_cocycle._simp_1_5` | `CarmenCore.MomentTransport` | `∀ {G : Type u_3} [inst : Group G] (a : G) (m n : ℤ), a ^ m * a ^ n = a ^ (m + n)` | propext |
| `CarmenCore.v15_cocycle._simp_1_6` | `CarmenCore.MomentTransport` | `∀ {G : Type u_3} [inst : Group G] (a : G) (n : ℤ), a ^ n * a = a ^ (n + 1)` | propext |
| `CarmenCore.v15_cocycle._simp_1_7` | `CarmenCore.MomentTransport` | `∀ {G : Type u_3} [inst : Group G] (a : G) (n : ℤ), a * a ^ n = a ^ (1 + n)` | propext |
| `CarmenCore.v15_label_roundtrip` | `CarmenCore.MomentTransport` | `∀ {ι : Type u_1} {α : Type u_2} {δ : Type u_3} (p : ι → α) (T : α → δ) (R : δ → α), Function.LeftInverse R T → R ∘ T ∘ p = p` | Quot.sound |
| `CarmenCore.v15_null_interval` | `CarmenCore.MomentTransport` | `∀ (t x : ℝ), (CarmenCore.v15Null t x).1 * (CarmenCore.v15Null t x).2 = t ^ 2 - x ^ 2` | propext, Classical.choice, Quot.sound |
| `CarmenCore.v15_null_inverse` | `CarmenCore.MomentTransport` | `∀ (t x : ℝ), CarmenCore.v15Cartesian (CarmenCore.v15Null t x).1 (CarmenCore.v15Null t x).2 = (t, x)` | propext, Classical.choice, Quot.sound |
| `CarmenCore.v15_rotation_inverse` | `CarmenCore.MomentTransport` | `∀ (a b x y : ℝ), a ^ 2 + b ^ 2 = 1 → a * (a * x - b * y) + b * (b * x + a * y) = x ∧ -b * (a * x - b * y) + a * (b * x + a * y) = y` | propext, Classical.choice, Quot.sound |
| `CarmenCore.v15_rotation_norm` | `CarmenCore.MomentTransport` | `∀ (a b x y : ℝ), a ^ 2 + b ^ 2 = 1 → (a * x - b * y) ^ 2 + (b * x + a * y) ^ 2 = x ^ 2 + y ^ 2` | propext, Classical.choice, Quot.sound |
| `CarmenCore.v15_scale_comp` | `CarmenCore.MomentTransport` | `∀ (r s : ℝ) (z : ℝ × ℝ), CarmenCore.v15Scale r (CarmenCore.v15Scale s z) = CarmenCore.v15Scale (r * s) z` | propext, Classical.choice, Quot.sound |
| `CarmenCore.v15_scale_interval` | `CarmenCore.MomentTransport` | `∀ (r : ℝ), r ≠ 0 → ∀ (z : ℝ × ℝ), (CarmenCore.v15Scale r z).1 * (CarmenCore.v15Scale r z).2 = z.1 * z.2` | propext, Classical.choice, Quot.sound |
| `CarmenCore.v15_scale_interval._simp_1_2` | `CarmenCore.MomentTransport` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 2] [NeZero 2], (2 = 0) = False` | propext |
| `CarmenCore.v15_scale_interval._simp_1_3` | `CarmenCore.MomentTransport` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 3] [NeZero 3], (3 = 0) = False` | propext |
| `CarmenCore.v15_scale_interval._simp_1_4` | `CarmenCore.MomentTransport` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 4] [NeZero 4], (4 = 0) = False` | propext |
| `CarmenCore.v15_scale_interval._simp_1_5` | `CarmenCore.MomentTransport` | `∀ {M₀ : Type u_1} [inst : Mul M₀] [inst_1 : Zero M₀] [NoZeroDivisors M₀] {a b : M₀}, a ≠ 0 → b ≠ 0 → (a * b = 0) = False` | propext |
| `CarmenCore.v15_scale_interval._simp_1_6` | `CarmenCore.MomentTransport` | `∀ {M₀ : Type u_1} [inst : MonoidWithZero M₀] {a : M₀} [IsReduced M₀] (n : ℕ), a ≠ 0 → (a ^ n = 0) = False` | propext |
| `CarmenCore.v15_scale_interval._simp_1_7` | `CarmenCore.MomentTransport` | `∀ {G₀ : Type u_3} [inst : GroupWithZero G₀] {a : G₀} (n : ℤ), a ≠ 0 → (a ^ n = 0) = False` | propext, Classical.choice, Quot.sound |
| `CarmenCore.v15_scale_interval._simp_1_8` | `CarmenCore.MomentTransport` | `∀ {R : Type u_1} [inst : AddMonoidWithOne R] [CharZero R] (n : ℕ), (↑n + 1 = 0) = False` | propext |
| `CarmenCore.v15_scale_inverse` | `CarmenCore.MomentTransport` | `∀ (r : ℝ), r ≠ 0 → ∀ (z : ℝ × ℝ), CarmenCore.v15Scale r⁻¹ (CarmenCore.v15Scale r z) = z` | propext, Classical.choice, Quot.sound |
| `CarmenCore.v15_tetra_fourth_norm` | `CarmenCore.MomentTransport` | `1 / 4 + 3 / 4 * (-1 / 3) ^ 4 - 1 / 5 = 8 / 135` | propext, Classical.choice, Quot.sound |
| `CarmenCore.v15_tetra_third_norm` | `CarmenCore.MomentTransport` | `1 / 4 + 3 / 4 * (-1 / 3) ^ 3 = 2 / 9` | propext, Classical.choice, Quot.sound |
| `CarmenCore.v15_weighted_invariant` | `CarmenCore.MomentTransport` | `∀ {ι : Type u_1} {α : Type u_2} [inst : Fintype ι] (w : ι → ℝ) (p : ι → α) (T : α → α) (f : α → ℝ), (∀ (x : α), f (T x) = f x) → CarmenCore.v15Weighted w (T ∘ p) f = CarmenCore.v15Weighted w p f` | propext, Classical.choice, Quot.sound |
| `CarmenCore.v15_weighted_mass` | `CarmenCore.MomentTransport` | `∀ {ι : Type u_1} {α : Type u_2} {δ : Type u_3} [inst : Fintype ι] (w : ι → ℝ) (p : ι → α) (T : α → δ), (CarmenCore.v15Weighted w (T ∘ p) fun x => 1) = CarmenCore.v15Weighted w p fun x => 1` | propext, Classical.choice, Quot.sound |
| `CarmenCore.v15_weighted_pullback` | `CarmenCore.MomentTransport` | `∀ {ι : Type u_1} {α : Type u_2} {δ : Type u_3} [inst : Fintype ι] (w : ι → ℝ) (p : ι → α) (T : α → δ) (f : δ → ℝ), CarmenCore.v15Weighted w (T ∘ p) f = CarmenCore.v15Weighted w p (f ∘ T)` | propext, Classical.choice, Quot.sound |
| `CarmenCore.v15_weighted_roundtrip` | `CarmenCore.MomentTransport` | `∀ {ι : Type u_1} {α : Type u_2} {δ : Type u_3} [inst : Fintype ι] (w : ι → ℝ) (p : ι → α) (T : α → δ) (R : δ → α), Function.LeftInverse R T → ∀ (f : α → ℝ), CarmenCore.v15Weighted w (R ∘ T ∘ p) f = CarmenCore.v15Weighted w p f` | propext, Classical.choice, Quot.sound |
| `CarmenCore.v15_wigner_example_nontrivial` | `CarmenCore.MomentTransport` | `15 / 113 ≠ 0` | propext, Classical.choice, Quot.sound |
| `CarmenCore.v15_wigner_example_unit` | `CarmenCore.MomentTransport` | `112 ^ 2 / 113 ^ 2 + 15 ^ 2 / 113 ^ 2 = 1` | propext, Classical.choice, Quot.sound |
| `CarmenCore.angle._proof_1` | `CarmenCore.Phase` | `(1 + 1).AtLeastTwo` | propext |
| `CarmenCore.angle.eq_1` | `CarmenCore.Phase` | `∀ (n : ℕ), CarmenCore.angle n = ↑n * (Real.pi / 2)` | propext, Classical.choice, Quot.sound |
| `CarmenCore.arbitrary_cycle` | `CarmenCore.Phase` | `∀ (m n : ℕ), (n + m) % m = n % m` | propext |
| `CarmenCore.fibonacci_ratio_selects_golden` | `CarmenCore.Phase` | `∀ (g : ℝ), 0 < g → ∀ (R : ℝ), R ≠ 0 → R * g ^ 2 = R * g + R → g = CarmenCore.golden` | propext, Classical.choice, Quot.sound |
| `CarmenCore.four_from_quarter` | `CarmenCore.Phase` | `∀ (N : ℝ), N * (Real.pi / 2) = 2 * Real.pi → N = 4` | propext, Classical.choice, Quot.sound |
| `CarmenCore.four_phase_does_not_fix_duration` | `CarmenCore.Phase` | `∀ (a b : ℝ), 0 < a → 0 < b → a ≠ b → 0 < 4 * a ∧ 0 < 4 * b ∧ 4 * a ≠ 4 * b` | propext, Classical.choice, Quot.sound |
| `CarmenCore.full_angle` | `CarmenCore.Phase` | `∀ (n : ℕ), CarmenCore.angle (n + 4) - CarmenCore.angle n = 2 * Real.pi` | propext, Classical.choice, Quot.sound |
| `CarmenCore.golden._proof_1` | `CarmenCore.Phase` | `(4 + 1).AtLeastTwo` | propext |
| `CarmenCore.golden_gt_one` | `CarmenCore.Phase` | `1 < CarmenCore.golden` | propext, Classical.choice, Quot.sound |
| `CarmenCore.golden_pos` | `CarmenCore.Phase` | `0 < CarmenCore.golden` | propext, Classical.choice, Quot.sound |
| `CarmenCore.golden_sq` | `CarmenCore.Phase` | `CarmenCore.golden ^ 2 = CarmenCore.golden + 1` | propext, Classical.choice, Quot.sound |
| `CarmenCore.golden_unique_positive` | `CarmenCore.Phase` | `∀ (g : ℝ), 0 < g → g ^ 2 = g + 1 → g = CarmenCore.golden` | propext, Classical.choice, Quot.sound |
| `CarmenCore.growth.eq_1` | `CarmenCore.Phase` | `∀ (R : ℝ) (n : ℕ), CarmenCore.growth R n = R * CarmenCore.golden ^ n` | propext, Classical.choice, Quot.sound |
| `CarmenCore.growth_cycle` | `CarmenCore.Phase` | `∀ (R : ℝ) (n : ℕ), CarmenCore.growth R (n + 4) = CarmenCore.golden ^ 4 * CarmenCore.growth R n` | propext, Classical.choice, Quot.sound |
| `CarmenCore.growth_fibonacci` | `CarmenCore.Phase` | `∀ (R : ℝ) (n : ℕ), CarmenCore.growth R (n + 2) = CarmenCore.growth R (n + 1) + CarmenCore.growth R n` | propext, Classical.choice, Quot.sound |
| `CarmenCore.growth_positive` | `CarmenCore.Phase` | `∀ (R : ℝ), 0 < R → ∀ (n : ℕ), 0 < CarmenCore.growth R n` | propext, Classical.choice, Quot.sound |
| `CarmenCore.growth_state_not_periodic` | `CarmenCore.Phase` | `∀ (R : ℝ), 0 < R → ∀ (n : ℕ), CarmenCore.growth R n < CarmenCore.growth R (n + 4)` | propext, Classical.choice, Quot.sound |
| `CarmenCore.growth_step` | `CarmenCore.Phase` | `∀ (R : ℝ) (n : ℕ), CarmenCore.growth R (n + 1) = CarmenCore.golden * CarmenCore.growth R n` | propext, Classical.choice, Quot.sound |
| `CarmenCore.growth_strict_step` | `CarmenCore.Phase` | `∀ (R : ℝ), 0 < R → ∀ (n : ℕ), CarmenCore.growth R n < CarmenCore.growth R (n + 1)` | propext, Classical.choice, Quot.sound |
| `CarmenCore.phase_first_return` | `CarmenCore.Phase` | `∀ (n : ℕ), 0 < n → CarmenCore.phase n = 0 → 4 ≤ n` | propext, Quot.sound |
| `CarmenCore.phase_first_return._proof_1_1` | `CarmenCore.Phase` | `∀ (n : ℕ), 0 < n → n % 4 = 0 → ¬4 ≤ n → False` | propext, Quot.sound |
| `CarmenCore.phase_lt_four` | `CarmenCore.Phase` | `∀ (n : ℕ), CarmenCore.phase n < 4` | – |
| `CarmenCore.phase_not_injective` | `CarmenCore.Phase` | `¬Function.Injective CarmenCore.phase` | propext, Quot.sound |
| `CarmenCore.phase_not_injective._proof_1_1` | `CarmenCore.Phase` | `0 = 4 → False` | propext, Quot.sound |
| `CarmenCore.phase_period` | `CarmenCore.Phase` | `∀ (n : ℕ), CarmenCore.phase (n + 4) = CarmenCore.phase n` | propext, Quot.sound |
| `CarmenCore.phase_period._proof_1_1` | `CarmenCore.Phase` | `∀ (n : ℕ), ¬(n + 4) % 4 = n % 4 → False` | propext, Quot.sound |
| `CarmenCore.quarter_angle` | `CarmenCore.Phase` | `∀ (n : ℕ), CarmenCore.angle (n + 1) - CarmenCore.angle n = Real.pi / 2` | propext, Classical.choice, Quot.sound |
| `CarmenCore.centeredChart.eq_1` | `CarmenCore.PhaseGeometry` | `∀ (a b c : ℝ), CarmenCore.centeredChart a b c = ![a, b, c, -a - b - c]` | propext, Classical.choice, Quot.sound |
| `CarmenCore.centered_chart` | `CarmenCore.PhaseGeometry` | `∀ (a b c : ℝ), ∑ i, CarmenCore.centeredChart a b c i = 0` | propext, Classical.choice, Quot.sound |
| `CarmenCore.centered_chart_injective` | `CarmenCore.PhaseGeometry` | `∀ (a b c A B C : ℝ), CarmenCore.centeredChart a b c = CarmenCore.centeredChart A B C → a = A ∧ b = B ∧ c = C` | propext, Classical.choice, Quot.sound |
| `CarmenCore.centered_chart_surjective` | `CarmenCore.PhaseGeometry` | `∀ (x : Fin 4 → ℝ), ∑ i, x i = 0 → CarmenCore.centeredChart (x 0) (x 1) (x 2) = x` | propext, Classical.choice, Quot.sound |
| `CarmenCore.cycle_chart_det` | `CarmenCore.PhaseGeometry` | `CarmenCore.det3 (-1) (-1) (-1) 1 0 0 0 1 0 = -1` | propext, Classical.choice, Quot.sound |
| `CarmenCore.cycle_reverses_volume` | `CarmenCore.PhaseGeometry` | `∀ (a b c d e f g h i : ℝ), CarmenCore.det3 (-a - d - g) (-b - e - h) (-c - f - i) a b c d e f = -CarmenCore.det3 a b c d e f g h i` | propext, Classical.choice, Quot.sound |
| `CarmenCore.cyclicQ._proof_1` | `CarmenCore.PhaseGeometry` | `(1 + 1).AtLeastTwo` | propext |
| `CarmenCore.cyclic_centered` | `CarmenCore.PhaseGeometry` | `∀ (p a : ℝ), CarmenCore.cyclicQ p (-1 - 2 * p) a a a a = 0` | propext, Classical.choice, Quot.sound |
| `CarmenCore.cyclic_decomposition` | `CarmenCore.PhaseGeometry` | `∀ (p q a b c d : ℝ), CarmenCore.cyclicQ p q a b c d = (1 + 2 * p + q) / 4 * (a + b + c + d) ^ 2 + (1 - q) / 2 * ((a - c) ^ 2 + (b - d) ^ 2) + (1 - 2 * p + q) / 4 * (a - b + c - d) ^ 2` | propext, Classical.choice, Quot.sound |
| `CarmenCore.cyclic_family_nonnegative` | `CarmenCore.PhaseGeometry` | `∀ (p a b c d : ℝ), -1 ≤ p → p ≤ 0 → 0 ≤ CarmenCore.cyclicQ p (-1 - 2 * p) a b c d` | propext, Classical.choice, Quot.sound |
| `CarmenCore.cyclic_invariance` | `CarmenCore.PhaseGeometry` | `∀ (p q a b c d : ℝ), CarmenCore.cyclicQ p q a b c d = CarmenCore.cyclicQ p q b c d a` | propext, Classical.choice, Quot.sound |
| `CarmenCore.cyclic_nonregular_example` | `CarmenCore.PhaseGeometry` | `(∀ (a b c d : ℝ), 0 ≤ CarmenCore.cyclicQ (-1 / 4) (-1 / 2) a b c d) ∧ -1 / 4 ≠ -1 / 2` | propext, Classical.choice, Quot.sound |
| `CarmenCore.cyclic_planar_countermodel` | `CarmenCore.PhaseGeometry` | `∀ (a b c d : ℝ), CarmenCore.cyclicQ 0 (-1) a b c d = (a - c) ^ 2 + (b - d) ^ 2` | propext, Classical.choice, Quot.sound |
| `CarmenCore.cyclic_strict_centered` | `CarmenCore.PhaseGeometry` | `∀ (p a b c d : ℝ), -1 < p → p < 0 → a + b + c + d = 0 → a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ d ≠ 0 → 0 < CarmenCore.cyclicQ p (-1 - 2 * p) a b c d` | propext, Classical.choice, Quot.sound |
| `CarmenCore.det3.eq_1` | `CarmenCore.PhaseGeometry` | `∀ (a b c d e f g h i : ℝ), CarmenCore.det3 a b c d e f g h i = a * (e * i - f * h) - b * (d * i - f * g) + c * (d * h - e * g)` | propext, Classical.choice, Quot.sound |
| `CarmenCore.equal_pairs_select_tetrahedron` | `CarmenCore.PhaseGeometry` | `∀ (p q : ℝ), 1 + 2 * p + q = 0 → p = q → p = -1 / 3 ∧ q = -1 / 3` | propext, Classical.choice, Quot.sound |
| `CarmenCore.gram._proof_1` | `CarmenCore.PhaseGeometry` | `(11 + 1).AtLeastTwo` | propext |
| `CarmenCore.gram.eq_1` | `CarmenCore.PhaseGeometry` | `∀ (i j : Fin 4), CarmenCore.gram i j = (∑ k, CarmenCore.labelVector i k * CarmenCore.labelVector j k) / 12` | propext, Classical.choice, Quot.sound |
| `CarmenCore.labelVector._proof_1` | `CarmenCore.PhaseGeometry` | `(2 + 1).AtLeastTwo` | propext |
| `CarmenCore.labelVector.eq_1` | `CarmenCore.PhaseGeometry` | `∀ (i k : Fin 4), CarmenCore.labelVector i k = if i = k then 3 else -1` | propext, Classical.choice, Quot.sound |
| `CarmenCore.label_centered` | `CarmenCore.PhaseGeometry` | `∀ (i : Fin 4), ∑ k, CarmenCore.labelVector i k = 0` | propext, Classical.choice, Quot.sound |
| `CarmenCore.label_gram` | `CarmenCore.PhaseGeometry` | `∀ (i j : Fin 4), CarmenCore.gram i j = if i = j then 1 else -1 / 3` | propext, Classical.choice, Quot.sound |
| `CarmenCore.label_offdiag` | `CarmenCore.PhaseGeometry` | `∀ (i j : Fin 4), i ≠ j → CarmenCore.gram i j = -1 / 3` | propext, Classical.choice, Quot.sound |
| `CarmenCore.label_sum_zero` | `CarmenCore.PhaseGeometry` | `∀ (k : Fin 4), ∑ i, CarmenCore.labelVector i k = 0` | propext, Classical.choice, Quot.sound |
| `CarmenCore.label_unit` | `CarmenCore.PhaseGeometry` | `∀ (i : Fin 4), CarmenCore.gram i i = 1` | propext, Classical.choice, Quot.sound |
| `CarmenCore.dual_involution` | `CarmenCore.PhysicalLimits` | `∀ (c v : ℝ), c ≠ 0 → v ≠ 0 → CarmenCore.dualScale c (CarmenCore.dualScale c v) = v` | propext, Classical.choice, Quot.sound |
| `CarmenCore.dual_outside_light_scale` | `CarmenCore.PhysicalLimits` | `∀ (c v : ℝ), 0 < v → v < c → c < CarmenCore.dualScale c v` | propext, Classical.choice, Quot.sound |
| `CarmenCore.dual_product` | `CarmenCore.PhysicalLimits` | `∀ (c v : ℝ), v ≠ 0 → v * CarmenCore.dualScale c v = c ^ 2` | propext, Classical.choice, Quot.sound |
| `CarmenCore.dual_product._simp_1_1` | `CarmenCore.PhysicalLimits` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 2] [NeZero 2], (2 = 0) = False` | propext |
| `CarmenCore.dual_product._simp_1_2` | `CarmenCore.PhysicalLimits` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 3] [NeZero 3], (3 = 0) = False` | propext |
| `CarmenCore.dual_product._simp_1_3` | `CarmenCore.PhysicalLimits` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 4] [NeZero 4], (4 = 0) = False` | propext |
| `CarmenCore.dual_product._simp_1_4` | `CarmenCore.PhysicalLimits` | `∀ {M₀ : Type u_1} [inst : Mul M₀] [inst_1 : Zero M₀] [NoZeroDivisors M₀] {a b : M₀}, a ≠ 0 → b ≠ 0 → (a * b = 0) = False` | propext |
| `CarmenCore.dual_product._simp_1_5` | `CarmenCore.PhysicalLimits` | `∀ {M₀ : Type u_1} [inst : MonoidWithZero M₀] {a : M₀} [IsReduced M₀] (n : ℕ), a ≠ 0 → (a ^ n = 0) = False` | propext |
| `CarmenCore.dual_product._simp_1_6` | `CarmenCore.PhysicalLimits` | `∀ {G₀ : Type u_3} [inst : GroupWithZero G₀] {a : G₀} (n : ℤ), a ≠ 0 → (a ^ n = 0) = False` | propext, Classical.choice, Quot.sound |
| `CarmenCore.dual_product._simp_1_7` | `CarmenCore.PhysicalLimits` | `∀ {R : Type u_1} [inst : AddMonoidWithOne R] [CharZero R] (n : ℕ), (↑n + 1 = 0) = False` | propext |
| `CarmenCore.dual_redshift_square` | `CarmenCore.PhysicalLimits` | `∀ (c v : ℝ), c ≠ 0 → v ≠ 0 → 1 - (c / CarmenCore.dualScale c v) ^ 2 = 1 - (v / c) ^ 2` | propext, Classical.choice, Quot.sound |
| `CarmenCore.dual_redshift_square._simp_1_1` | `CarmenCore.PhysicalLimits` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 2] [NeZero 2], (2 = 0) = False` | propext |
| `CarmenCore.dual_redshift_square._simp_1_2` | `CarmenCore.PhysicalLimits` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 3] [NeZero 3], (3 = 0) = False` | propext |
| `CarmenCore.dual_redshift_square._simp_1_3` | `CarmenCore.PhysicalLimits` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 4] [NeZero 4], (4 = 0) = False` | propext |
| `CarmenCore.dual_redshift_square._simp_1_4` | `CarmenCore.PhysicalLimits` | `∀ {M₀ : Type u_1} [inst : Mul M₀] [inst_1 : Zero M₀] [NoZeroDivisors M₀] {a b : M₀}, a ≠ 0 → b ≠ 0 → (a * b = 0) = False` | propext |
| `CarmenCore.dual_redshift_square._simp_1_5` | `CarmenCore.PhysicalLimits` | `∀ {M₀ : Type u_1} [inst : MonoidWithZero M₀] {a : M₀} [IsReduced M₀] (n : ℕ), a ≠ 0 → (a ^ n = 0) = False` | propext |
| `CarmenCore.dual_redshift_square._simp_1_6` | `CarmenCore.PhysicalLimits` | `∀ {G₀ : Type u_3} [inst : GroupWithZero G₀] {a : G₀} (n : ℤ), a ≠ 0 → (a ^ n = 0) = False` | propext, Classical.choice, Quot.sound |
| `CarmenCore.dual_redshift_square._simp_1_7` | `CarmenCore.PhysicalLimits` | `∀ {R : Type u_1} [inst : AddMonoidWithOne R] [CharZero R] (n : ℕ), (↑n + 1 = 0) = False` | propext |
| `CarmenCore.elasticEnergy._proof_1` | `CarmenCore.PhysicalLimits` | `(1 + 1).AtLeastTwo` | propext |
| `CarmenCore.elasticEnergy.eq_1` | `CarmenCore.PhysicalLimits` | `∀ (K N s : ℝ), CarmenCore.elasticEnergy K N s = K * N * s ^ 2 / 2` | propext, Classical.choice, Quot.sound |
| `CarmenCore.elastic_energy_scale` | `CarmenCore.PhysicalLimits` | `∀ (K N s a : ℝ), CarmenCore.elasticEnergy (a * K) N s = a * CarmenCore.elasticEnergy K N s` | propext, Classical.choice, Quot.sound |
| `CarmenCore.elastic_mass_calibration_free` | `CarmenCore.PhysicalLimits` | `CarmenCore.elasticEnergy 1 4 1 ≠ CarmenCore.elasticEnergy 2 4 1` | propext, Classical.choice, Quot.sound |
| `CarmenCore.frequency_ratio_has_scale_freedom` | `CarmenCore.PhysicalLimits` | `∀ (a b k : ℝ), b ≠ 0 → k ≠ 0 → k * a / (k * b) = a / b` | propext, Classical.choice, Quot.sound |
| `CarmenCore.odd_scalar_selection_zero` | `CarmenCore.PhysicalLimits` | `∀ (F : ℝ → ℝ) (x : ℝ), F x = -F x → F x = 0` | propext, Classical.choice, Quot.sound |
| `CarmenCore.same_lapse_different_null_speeds` | `CarmenCore.PhysicalLimits` | `1 * 1 / 1 ≠ 1 * 1 / 2` | propext, Classical.choice, Quot.sound |
| `CarmenCore.same_mismatch_opposite_velocity` | `CarmenCore.PhysicalLimits` | `∀ (v : ℝ), v ≠ 0 → v ^ 2 = (-v) ^ 2 ∧ v ≠ -v` | propext, Classical.choice, Quot.sound |
| `CarmenCore.static_null_relation` | `CarmenCore.PhysicalLimits` | `∀ (A L v c : ℝ), L ≠ 0 → L * v = A * c → v = A * c / L` | propext, Classical.choice, Quot.sound |
| `CarmenCore.two_coordinate_det_zero` | `CarmenCore.PhysicalLimits` | `∀ (a b c d e f x y z u v w : ℝ), CarmenCore.det3 (a * x + b * u) (a * y + b * v) (a * z + b * w) (c * x + d * u) (c * y + d * v) (c * z + d * w) (e * x + f * u) (e * y + f * v) (e * z + f * w) = 0` | propext, Classical.choice, Quot.sound |
| `CarmenCore.velocity_add_opposite` | `CarmenCore.PhysicalLimits` | `∀ (u : ℝ), \|u\| < 1 → (u + -u) / (1 + u * -u) = 0` | propext, Classical.choice, Quot.sound |
| `CarmenCore.velocity_add_regular` | `CarmenCore.PhysicalLimits` | `∀ (u v : ℝ), \|u\| < 1 → \|v\| < 1 → 0 < 1 + u * v` | propext, Classical.choice, Quot.sound |
| `CarmenCore.chartEta.eq_1` | `CarmenCore.RapidityChart` | `∀ (b : ℝ), CarmenCore.chartEta b = (Real.log (1 + b) - Real.log (1 - b)) / 2` | propext, Classical.choice, Quot.sound |
| `CarmenCore.chartEven.eq_1` | `CarmenCore.RapidityChart` | `∀ (b : ℝ), CarmenCore.chartEven b = 1 / (1 - b ^ 2)` | propext, Classical.choice, Quot.sound |
| `CarmenCore.chartIsotropic.eq_1` | `CarmenCore.RapidityChart` | `∀ (b : ℝ), CarmenCore.chartIsotropic b = if b = 0 then 1 else CarmenCore.chartEta b / b` | propext, Classical.choice, Quot.sound |
| `CarmenCore.chartOdd.eq_1` | `CarmenCore.RapidityChart` | `∀ (b : ℝ), CarmenCore.chartOdd b = b / (1 - b ^ 2)` | propext, Classical.choice, Quot.sound |
| `CarmenCore.chartPlus._proof_1` | `CarmenCore.RapidityChart` | `(1 + 1).AtLeastTwo` | propext |
| `CarmenCore.chartRatio.eq_1` | `CarmenCore.RapidityChart` | `∀ (b : ℝ), CarmenCore.chartRatio b = (1 + b) / (1 - b)` | propext, Classical.choice, Quot.sound |
| `CarmenCore.chart_beta_isotropic` | `CarmenCore.RapidityChart` | `∀ (b : ℝ), b * CarmenCore.chartIsotropic b = CarmenCore.chartEta b` | propext, Classical.choice, Quot.sound |
| `CarmenCore.chart_beta_isotropic._simp_1_2` | `CarmenCore.RapidityChart` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 2] [NeZero 2], (2 = 0) = False` | propext |
| `CarmenCore.chart_beta_isotropic._simp_1_3` | `CarmenCore.RapidityChart` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 3] [NeZero 3], (3 = 0) = False` | propext |
| `CarmenCore.chart_beta_isotropic._simp_1_4` | `CarmenCore.RapidityChart` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 4] [NeZero 4], (4 = 0) = False` | propext |
| `CarmenCore.chart_beta_isotropic._simp_1_5` | `CarmenCore.RapidityChart` | `∀ {M₀ : Type u_1} [inst : Mul M₀] [inst_1 : Zero M₀] [NoZeroDivisors M₀] {a b : M₀}, a ≠ 0 → b ≠ 0 → (a * b = 0) = False` | propext |
| `CarmenCore.chart_beta_isotropic._simp_1_6` | `CarmenCore.RapidityChart` | `∀ {M₀ : Type u_1} [inst : MonoidWithZero M₀] {a : M₀} [IsReduced M₀] (n : ℕ), a ≠ 0 → (a ^ n = 0) = False` | propext |
| `CarmenCore.chart_beta_isotropic._simp_1_7` | `CarmenCore.RapidityChart` | `∀ {G₀ : Type u_3} [inst : GroupWithZero G₀] {a : G₀} (n : ℤ), a ≠ 0 → (a ^ n = 0) = False` | propext, Classical.choice, Quot.sound |
| `CarmenCore.chart_beta_isotropic._simp_1_8` | `CarmenCore.RapidityChart` | `∀ {R : Type u_1} [inst : AddMonoidWithOne R] [CharZero R] (n : ℕ), (↑n + 1 = 0) = False` | propext |
| `CarmenCore.chart_beta_isotropic_derivative` | `CarmenCore.RapidityChart` | `∀ (b : ℝ), \|b\| < 1 → HasDerivAt (fun x => x * CarmenCore.chartIsotropic x) (CarmenCore.chartEven b) b` | propext, Classical.choice, Quot.sound |
| `CarmenCore.chart_coeff_inverse` | `CarmenCore.RapidityChart` | `∀ (k : ℕ) (a : ℝ), (2 * ↑k + 1) * (a / (2 * ↑k + 1)) = a` | propext, Classical.choice, Quot.sound |
| `CarmenCore.chart_coeff_inverse._simp_1_1` | `CarmenCore.RapidityChart` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 2] [NeZero 2], (2 = 0) = False` | propext |
| `CarmenCore.chart_coeff_inverse._simp_1_2` | `CarmenCore.RapidityChart` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 3] [NeZero 3], (3 = 0) = False` | propext |
| `CarmenCore.chart_coeff_inverse._simp_1_3` | `CarmenCore.RapidityChart` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 4] [NeZero 4], (4 = 0) = False` | propext |
| `CarmenCore.chart_coeff_inverse._simp_1_4` | `CarmenCore.RapidityChart` | `∀ {M₀ : Type u_1} [inst : Mul M₀] [inst_1 : Zero M₀] [NoZeroDivisors M₀] {a b : M₀}, a ≠ 0 → b ≠ 0 → (a * b = 0) = False` | propext |
| `CarmenCore.chart_coeff_inverse._simp_1_5` | `CarmenCore.RapidityChart` | `∀ {M₀ : Type u_1} [inst : MonoidWithZero M₀] {a : M₀} [IsReduced M₀] (n : ℕ), a ≠ 0 → (a ^ n = 0) = False` | propext |
| `CarmenCore.chart_coeff_inverse._simp_1_6` | `CarmenCore.RapidityChart` | `∀ {G₀ : Type u_3} [inst : GroupWithZero G₀] {a : G₀} (n : ℤ), a ≠ 0 → (a ^ n = 0) = False` | propext, Classical.choice, Quot.sound |
| `CarmenCore.chart_coeff_inverse._simp_1_7` | `CarmenCore.RapidityChart` | `∀ {R : Type u_1} [inst : AddMonoidWithOne R] [CharZero R] (n : ℕ), (↑n + 1 = 0) = False` | propext |
| `CarmenCore.chart_coeff_roundtrip` | `CarmenCore.RapidityChart` | `∀ (k : ℕ) (a : ℝ), (2 * ↑k + 1) * a / (2 * ↑k + 1) = a` | propext, Classical.choice, Quot.sound |
| `CarmenCore.chart_coeff_roundtrip._simp_1_1` | `CarmenCore.RapidityChart` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 2] [NeZero 2], (2 = 0) = False` | propext |
| `CarmenCore.chart_coeff_roundtrip._simp_1_2` | `CarmenCore.RapidityChart` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 3] [NeZero 3], (3 = 0) = False` | propext |
| `CarmenCore.chart_coeff_roundtrip._simp_1_3` | `CarmenCore.RapidityChart` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 4] [NeZero 4], (4 = 0) = False` | propext |
| `CarmenCore.chart_coeff_roundtrip._simp_1_4` | `CarmenCore.RapidityChart` | `∀ {M₀ : Type u_1} [inst : Mul M₀] [inst_1 : Zero M₀] [NoZeroDivisors M₀] {a b : M₀}, a ≠ 0 → b ≠ 0 → (a * b = 0) = False` | propext |
| `CarmenCore.chart_coeff_roundtrip._simp_1_5` | `CarmenCore.RapidityChart` | `∀ {M₀ : Type u_1} [inst : MonoidWithZero M₀] {a : M₀} [IsReduced M₀] (n : ℕ), a ≠ 0 → (a ^ n = 0) = False` | propext |
| `CarmenCore.chart_coeff_roundtrip._simp_1_6` | `CarmenCore.RapidityChart` | `∀ {G₀ : Type u_3} [inst : GroupWithZero G₀] {a : G₀} (n : ℤ), a ≠ 0 → (a ^ n = 0) = False` | propext, Classical.choice, Quot.sound |
| `CarmenCore.chart_coeff_roundtrip._simp_1_7` | `CarmenCore.RapidityChart` | `∀ {R : Type u_1} [inst : AddMonoidWithOne R] [CharZero R] (n : ℕ), (↑n + 1 = 0) = False` | propext |
| `CarmenCore.chart_directed_minus` | `CarmenCore.RapidityChart` | `∀ (b : ℝ), \|b\| < 1 → CarmenCore.chartEven b - CarmenCore.chartOdd b = 1 / (1 + b)` | propext, Classical.choice, Quot.sound |
| `CarmenCore.chart_directed_plus` | `CarmenCore.RapidityChart` | `∀ (b : ℝ), \|b\| < 1 → CarmenCore.chartEven b + CarmenCore.chartOdd b = 1 / (1 - b)` | propext, Classical.choice, Quot.sound |
| `CarmenCore.chart_eta_derivative` | `CarmenCore.RapidityChart` | `∀ (b : ℝ), \|b\| < 1 → HasDerivAt CarmenCore.chartEta (CarmenCore.chartEven b) b` | propext, Classical.choice, Quot.sound |
| `CarmenCore.chart_eta_exp_ratio` | `CarmenCore.RapidityChart` | `∀ (b : ℝ), \|b\| < 1 → Real.exp (2 * CarmenCore.chartEta b) = CarmenCore.chartRatio b` | propext, Classical.choice, Quot.sound |
| `CarmenCore.chart_eta_reverse` | `CarmenCore.RapidityChart` | `∀ (b : ℝ), CarmenCore.chartEta (-b) = -CarmenCore.chartEta b` | propext, Classical.choice, Quot.sound |
| `CarmenCore.chart_eta_zero` | `CarmenCore.RapidityChart` | `CarmenCore.chartEta 0 = 0` | propext, Classical.choice, Quot.sound |
| `CarmenCore.chart_even_noninjective` | `CarmenCore.RapidityChart` | `¬Function.Injective CarmenCore.chartEven` | propext, Classical.choice, Quot.sound |
| `CarmenCore.chart_even_reverse` | `CarmenCore.RapidityChart` | `∀ (b : ℝ), CarmenCore.chartEven (-b) = CarmenCore.chartEven b` | propext, Classical.choice, Quot.sound |
| `CarmenCore.chart_geom_finite_remainder` | `CarmenCore.RapidityChart` | `∀ (b : ℝ) (n : ℕ), (1 - b ^ 2) * CarmenCore.chartGeom b n = 1 - (b ^ 2) ^ n` | propext, Classical.choice, Quot.sound |
| `CarmenCore.chart_inverse_ratio` | `CarmenCore.RapidityChart` | `∀ (b : ℝ), \|b\| < 1 → CarmenCore.chartInverse (CarmenCore.chartRatio b) = b` | propext, Classical.choice, Quot.sound |
| `CarmenCore.chart_inverse_sublight` | `CarmenCore.RapidityChart` | `∀ (r : ℝ), 0 < r → \|CarmenCore.chartInverse r\| < 1` | propext, Classical.choice, Quot.sound |
| `CarmenCore.chart_isotropic_noninjective` | `CarmenCore.RapidityChart` | `¬Function.Injective CarmenCore.chartIsotropic` | propext, Classical.choice, Quot.sound |
| `CarmenCore.chart_isotropic_reverse` | `CarmenCore.RapidityChart` | `∀ (b : ℝ), CarmenCore.chartIsotropic (-b) = CarmenCore.chartIsotropic b` | propext, Classical.choice, Quot.sound |
| `CarmenCore.chart_isotropic_reverse._simp_1_2` | `CarmenCore.RapidityChart` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 2] [NeZero 2], (2 = 0) = False` | propext |
| `CarmenCore.chart_isotropic_reverse._simp_1_3` | `CarmenCore.RapidityChart` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 3] [NeZero 3], (3 = 0) = False` | propext |
| `CarmenCore.chart_isotropic_reverse._simp_1_4` | `CarmenCore.RapidityChart` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 4] [NeZero 4], (4 = 0) = False` | propext |
| `CarmenCore.chart_isotropic_reverse._simp_1_5` | `CarmenCore.RapidityChart` | `∀ {M₀ : Type u_1} [inst : Mul M₀] [inst_1 : Zero M₀] [NoZeroDivisors M₀] {a b : M₀}, a ≠ 0 → b ≠ 0 → (a * b = 0) = False` | propext |
| `CarmenCore.chart_isotropic_reverse._simp_1_6` | `CarmenCore.RapidityChart` | `∀ {M₀ : Type u_1} [inst : MonoidWithZero M₀] {a : M₀} [IsReduced M₀] (n : ℕ), a ≠ 0 → (a ^ n = 0) = False` | propext |
| `CarmenCore.chart_isotropic_reverse._simp_1_7` | `CarmenCore.RapidityChart` | `∀ {G₀ : Type u_3} [inst : GroupWithZero G₀] {a : G₀} (n : ℤ), a ≠ 0 → (a ^ n = 0) = False` | propext, Classical.choice, Quot.sound |
| `CarmenCore.chart_isotropic_reverse._simp_1_8` | `CarmenCore.RapidityChart` | `∀ {R : Type u_1} [inst : AddMonoidWithOne R] [CharZero R] (n : ℕ), (↑n + 1 = 0) = False` | propext |
| `CarmenCore.chart_isotropic_zero` | `CarmenCore.RapidityChart` | `CarmenCore.chartIsotropic 0 = 1` | propext, Classical.choice, Quot.sound |
| `CarmenCore.chart_measured_inverse` | `CarmenCore.RapidityChart` | `∀ (p m : ℝ), 0 < p → 0 < m → CarmenCore.chartInverse (p / m) = (p - m) / (p + m)` | propext, Classical.choice, Quot.sound |
| `CarmenCore.chart_measured_inverse._simp_1_1` | `CarmenCore.RapidityChart` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 2] [NeZero 2], (2 = 0) = False` | propext |
| `CarmenCore.chart_measured_inverse._simp_1_2` | `CarmenCore.RapidityChart` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 3] [NeZero 3], (3 = 0) = False` | propext |
| `CarmenCore.chart_measured_inverse._simp_1_3` | `CarmenCore.RapidityChart` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 4] [NeZero 4], (4 = 0) = False` | propext |
| `CarmenCore.chart_measured_inverse._simp_1_4` | `CarmenCore.RapidityChart` | `∀ {M₀ : Type u_1} [inst : Mul M₀] [inst_1 : Zero M₀] [NoZeroDivisors M₀] {a b : M₀}, a ≠ 0 → b ≠ 0 → (a * b = 0) = False` | propext |
| `CarmenCore.chart_measured_inverse._simp_1_5` | `CarmenCore.RapidityChart` | `∀ {M₀ : Type u_1} [inst : MonoidWithZero M₀] {a : M₀} [IsReduced M₀] (n : ℕ), a ≠ 0 → (a ^ n = 0) = False` | propext |
| `CarmenCore.chart_measured_inverse._simp_1_6` | `CarmenCore.RapidityChart` | `∀ {G₀ : Type u_3} [inst : GroupWithZero G₀] {a : G₀} (n : ℤ), a ≠ 0 → (a ^ n = 0) = False` | propext, Classical.choice, Quot.sound |
| `CarmenCore.chart_measured_inverse._simp_1_7` | `CarmenCore.RapidityChart` | `∀ {R : Type u_1} [inst : AddMonoidWithOne R] [CharZero R] (n : ℕ), (↑n + 1 = 0) = False` | propext |
| `CarmenCore.chart_norm_hyperbola` | `CarmenCore.RapidityChart` | `∀ (b : ℝ), \|b\| < 1 → CarmenCore.chartEven b ^ 2 - CarmenCore.chartOdd b ^ 2 = CarmenCore.chartEven b` | propext, Classical.choice, Quot.sound |
| `CarmenCore.chart_odd_reverse` | `CarmenCore.RapidityChart` | `∀ (b : ℝ), CarmenCore.chartOdd (-b) = -CarmenCore.chartOdd b` | propext, Classical.choice, Quot.sound |
| `CarmenCore.chart_pair_invariant` | `CarmenCore.RapidityChart` | `∀ (b D : ℝ), D ≠ 0 → D ^ 2 = 1 - b ^ 2 → ∀ (u v : ℝ × ℝ), CarmenCore.chartMinkowski (CarmenCore.relativeTransfer b D u) (CarmenCore.relativeTransfer b D v) = CarmenCore.chartMinkowski u v` | propext, Classical.choice, Quot.sound |
| `CarmenCore.chart_pair_inverse` | `CarmenCore.RapidityChart` | `∀ (p m : ℝ), CarmenCore.chartPlus p m + CarmenCore.chartMinus p m = p ∧ CarmenCore.chartPlus p m - CarmenCore.chartMinus p m = m` | propext, Classical.choice, Quot.sound |
| `CarmenCore.chart_pair_product` | `CarmenCore.RapidityChart` | `∀ (p m : ℝ), CarmenCore.chartPlus p m ^ 2 - CarmenCore.chartMinus p m ^ 2 = p * m` | propext, Classical.choice, Quot.sound |
| `CarmenCore.chart_ratio_composition` | `CarmenCore.RapidityChart` | `∀ (a b : ℝ), \|a\| < 1 → \|b\| < 1 → 1 + a * b ≠ 0 → 1 - (a + b) / (1 + a * b) ≠ 0 → CarmenCore.chartRatio ((a + b) / (1 + a * b)) = CarmenCore.chartRatio a * CarmenCore.chartRatio b` | propext, Classical.choice, Quot.sound |
| `CarmenCore.chart_ratio_inverse` | `CarmenCore.RapidityChart` | `∀ (r : ℝ), 0 < r → CarmenCore.chartRatio (CarmenCore.chartInverse r) = r` | propext, Classical.choice, Quot.sound |
| `CarmenCore.chart_ratio_positive` | `CarmenCore.RapidityChart` | `∀ (b : ℝ), \|b\| < 1 → 0 < CarmenCore.chartRatio b` | propext, Classical.choice, Quot.sound |
| `CarmenCore.chart_ratio_reverse` | `CarmenCore.RapidityChart` | `∀ (b : ℝ), \|b\| < 1 → CarmenCore.chartRatio (-b) * CarmenCore.chartRatio b = 1` | propext, Classical.choice, Quot.sound |
| `CarmenCore.chart_reconstruct_beta` | `CarmenCore.RapidityChart` | `∀ (b : ℝ), \|b\| < 1 → CarmenCore.chartOdd b / CarmenCore.chartEven b = b` | propext, Classical.choice, Quot.sound |
| `CarmenCore.chart_reconstruct_beta._simp_1_1` | `CarmenCore.RapidityChart` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 2] [NeZero 2], (2 = 0) = False` | propext |
| `CarmenCore.chart_reconstruct_beta._simp_1_2` | `CarmenCore.RapidityChart` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 3] [NeZero 3], (3 = 0) = False` | propext |
| `CarmenCore.chart_reconstruct_beta._simp_1_3` | `CarmenCore.RapidityChart` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 4] [NeZero 4], (4 = 0) = False` | propext |
| `CarmenCore.chart_reconstruct_beta._simp_1_4` | `CarmenCore.RapidityChart` | `∀ {M₀ : Type u_1} [inst : Mul M₀] [inst_1 : Zero M₀] [NoZeroDivisors M₀] {a b : M₀}, a ≠ 0 → b ≠ 0 → (a * b = 0) = False` | propext |
| `CarmenCore.chart_reconstruct_beta._simp_1_5` | `CarmenCore.RapidityChart` | `∀ {M₀ : Type u_1} [inst : MonoidWithZero M₀] {a : M₀} [IsReduced M₀] (n : ℕ), a ≠ 0 → (a ^ n = 0) = False` | propext |
| `CarmenCore.chart_reconstruct_beta._simp_1_6` | `CarmenCore.RapidityChart` | `∀ {G₀ : Type u_3} [inst : GroupWithZero G₀] {a : G₀} (n : ℤ), a ≠ 0 → (a ^ n = 0) = False` | propext, Classical.choice, Quot.sound |
| `CarmenCore.chart_reconstruct_beta._simp_1_7` | `CarmenCore.RapidityChart` | `∀ {R : Type u_1} [inst : AddMonoidWithOne R] [CharZero R] (n : ℕ), (↑n + 1 = 0) = False` | propext |
| `CarmenCore.chart_reconstruct_common_scale` | `CarmenCore.RapidityChart` | `∀ (p m : ℝ), 0 < p → 0 < m → 2 * p * m / (p + m) / (1 - (p - m) / (p + m)) = p ∧ 2 * p * m / (p + m) / (1 + (p - m) / (p + m)) = m` | propext, Classical.choice, Quot.sound |
| `CarmenCore.chart_series_reverse` | `CarmenCore.RapidityChart` | `∀ (b : ℝ) (n : ℕ), CarmenCore.chartSeries (-b) n = CarmenCore.chartSeries b n` | propext, Classical.choice, Quot.sound |
| `CarmenCore.chart_series_zero` | `CarmenCore.RapidityChart` | `∀ (n : ℕ), 0 < n → CarmenCore.chartSeries 0 n = 1` | propext, Classical.choice, Quot.sound |
| `CarmenCore.chart_series_zero._proof_1_1` | `CarmenCore.RapidityChart` | `0 < 0 → False` | propext, Quot.sound |
| `CarmenCore.chart_series_zero._proof_1_2` | `CarmenCore.RapidityChart` | `∀ (n k : ℕ), 2 * (k + 1) = 0 → False` | propext, Quot.sound |
| `CarmenCore.clockMinus.eq_1` | `CarmenCore.RelativePhase` | `∀ (T β D : ℝ), CarmenCore.clockMinus T β D = D * CarmenCore.minusTime T β` | propext, Classical.choice, Quot.sound |
| `CarmenCore.clockPlus.eq_1` | `CarmenCore.RelativePhase` | `∀ (T β D : ℝ), CarmenCore.clockPlus T β D = D * CarmenCore.plusTime T β` | propext, Classical.choice, Quot.sound |
| `CarmenCore.clock_pair_inverse` | `CarmenCore.RelativePhase` | `∀ (T β D : ℝ), T ≠ 0 → D ≠ 0 → 1 - β ≠ 0 → 1 + β ≠ 0 → 2 * CarmenCore.clockPlus T β D * CarmenCore.clockMinus T β D / (T * (CarmenCore.clockPlus T β D + CarmenCore.clockMinus T β D)) = D` | propext, Classical.choice, Quot.sound |
| `CarmenCore.clock_pair_nulltest_iff` | `CarmenCore.RelativePhase` | `∀ (T β D : ℝ), T ≠ 0 → \|β\| < 1 → (CarmenCore.clockPlus T β D * CarmenCore.clockMinus T β D = T ^ 2 ↔ D ^ 2 = 1 - β ^ 2)` | propext, Classical.choice, Quot.sound |
| `CarmenCore.clock_pair_product` | `CarmenCore.RelativePhase` | `∀ (T β D : ℝ), 1 - β ≠ 0 → 1 + β ≠ 0 → CarmenCore.clockPlus T β D * CarmenCore.clockMinus T β D = D ^ 2 * T ^ 2 / (1 - β ^ 2)` | propext, Classical.choice, Quot.sound |
| `CarmenCore.clock_pair_product._simp_1_1` | `CarmenCore.RelativePhase` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 2] [NeZero 2], (2 = 0) = False` | propext |
| `CarmenCore.clock_pair_product._simp_1_2` | `CarmenCore.RelativePhase` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 3] [NeZero 3], (3 = 0) = False` | propext |
| `CarmenCore.clock_pair_product._simp_1_3` | `CarmenCore.RelativePhase` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 4] [NeZero 4], (4 = 0) = False` | propext |
| `CarmenCore.clock_pair_product._simp_1_4` | `CarmenCore.RelativePhase` | `∀ {M₀ : Type u_1} [inst : Mul M₀] [inst_1 : Zero M₀] [NoZeroDivisors M₀] {a b : M₀}, a ≠ 0 → b ≠ 0 → (a * b = 0) = False` | propext |
| `CarmenCore.clock_pair_product._simp_1_5` | `CarmenCore.RelativePhase` | `∀ {M₀ : Type u_1} [inst : MonoidWithZero M₀] {a : M₀} [IsReduced M₀] (n : ℕ), a ≠ 0 → (a ^ n = 0) = False` | propext |
| `CarmenCore.clock_pair_product._simp_1_6` | `CarmenCore.RelativePhase` | `∀ {G₀ : Type u_3} [inst : GroupWithZero G₀] {a : G₀} (n : ℤ), a ≠ 0 → (a ^ n = 0) = False` | propext, Classical.choice, Quot.sound |
| `CarmenCore.clock_pair_product._simp_1_7` | `CarmenCore.RelativePhase` | `∀ {R : Type u_1} [inst : AddMonoidWithOne R] [CharZero R] (n : ℕ), (↑n + 1 = 0) = False` | propext |
| `CarmenCore.composition_radicand` | `CarmenCore.RelativePhase` | `∀ (a b : ℝ), 1 + a * b ≠ 0 → 1 - ((a + b) / (1 + a * b)) ^ 2 = (1 - a ^ 2) * (1 - b ^ 2) / (1 + a * b) ^ 2` | propext, Classical.choice, Quot.sound |
| `CarmenCore.cyclicQ.eq_1` | `CarmenCore.RelativePhase` | `∀ (p q a b c d : ℝ), CarmenCore.cyclicQ p q a b c d = a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + 2 * p * (a * b + b * c + c * d + d * a) + 2 * q * (a * c + b * d)` | propext, Classical.choice, Quot.sound |
| `CarmenCore.cyclic_relative_mode_action` | `CarmenCore.RelativePhase` | `∀ (a b c d : ℝ), (b - d, c - a, b - c + d - a) = (b - d, -(a - c), -(a - b + c - d))` | propext, Classical.choice, Quot.sound |
| `CarmenCore.directed_product_identity` | `CarmenCore.RelativePhase` | `∀ (β D : ℝ), D ≠ 0 → (1 - β) / D * ((1 + β) / D) = (1 - β ^ 2) / D ^ 2` | propext, Classical.choice, Quot.sound |
| `CarmenCore.directed_reciprocity_iff` | `CarmenCore.RelativePhase` | `∀ (β D : ℝ), D ≠ 0 → ((1 - β) / D * ((1 + β) / D) = 1 ↔ D ^ 2 = 1 - β ^ 2)` | propext, Classical.choice, Quot.sound |
| `CarmenCore.goldQuarter.eq_1` | `CarmenCore.RelativePhase` | `∀ (x : ℝ × ℝ), CarmenCore.goldQuarter x = (-CarmenCore.golden * x.2, CarmenCore.golden * x.1)` | propext, Classical.choice, Quot.sound |
| `CarmenCore.gold_quarter_det` | `CarmenCore.RelativePhase` | `CarmenCore.golden * CarmenCore.golden = CarmenCore.golden ^ 2` | propext, Classical.choice, Quot.sound |
| `CarmenCore.gold_quarter_fourth` | `CarmenCore.RelativePhase` | `∀ (x : ℝ × ℝ), CarmenCore.goldQuarter (CarmenCore.goldQuarter (CarmenCore.goldQuarter (CarmenCore.goldQuarter x))) = (CarmenCore.golden ^ 4 * x.1, CarmenCore.golden ^ 4 * x.2)` | propext, Classical.choice, Quot.sound |
| `CarmenCore.gold_quarter_norm` | `CarmenCore.RelativePhase` | `∀ (x : ℝ × ℝ), (CarmenCore.goldQuarter x).1 ^ 2 + (CarmenCore.goldQuarter x).2 ^ 2 = CarmenCore.golden ^ 2 * (x.1 ^ 2 + x.2 ^ 2)` | propext, Classical.choice, Quot.sound |
| `CarmenCore.gold_quarter_squared` | `CarmenCore.RelativePhase` | `∀ (x : ℝ × ℝ), CarmenCore.goldQuarter (CarmenCore.goldQuarter x) = (-CarmenCore.golden ^ 2 * x.1, -CarmenCore.golden ^ 2 * x.2)` | propext, Classical.choice, Quot.sound |
| `CarmenCore.minusTime.eq_1` | `CarmenCore.RelativePhase` | `∀ (T b : ℝ), CarmenCore.minusTime T b = T / (1 + b)` | propext, Classical.choice, Quot.sound |
| `CarmenCore.no_common_nonzero_form` | `CarmenCore.RelativePhase` | `∀ (a b d β D : ℝ), D ≠ 0 → β ≠ 0 → (∀ (x : ℝ × ℝ), CarmenCore.qform a b d (CarmenCore.quarter x) = CarmenCore.qform a b d x) → (∀ (x : ℝ × ℝ), CarmenCore.qform a b d (CarmenCore.relativeTransfer β D x) = CarmenCore.qform a b d x) → a = 0 ∧ b = 0 ∧ d = 0` | propext, Classical.choice, Quot.sound |
| `CarmenCore.nonrelativistic_clock_counterexample` | `CarmenCore.RelativePhase` | `CarmenCore.clockPlus 1 (3 / 5) 1 * CarmenCore.clockMinus 1 (3 / 5) 1 ≠ 1` | propext, Classical.choice, Quot.sound |
| `CarmenCore.phaseMetric.eq_1` | `CarmenCore.RelativePhase` | `∀ (x : ℝ × ℝ), CarmenCore.phaseMetric x = x.1 ^ 2 - x.2 ^ 2` | propext, Classical.choice, Quot.sound |
| `CarmenCore.phase_quarter_norm` | `CarmenCore.RelativePhase` | `∀ (x : ℝ × ℝ), (CarmenCore.quarter x).1 ^ 2 + (CarmenCore.quarter x).2 ^ 2 = x.1 ^ 2 + x.2 ^ 2` | propext, Classical.choice, Quot.sound |
| `CarmenCore.plusTime.eq_1` | `CarmenCore.RelativePhase` | `∀ (T b : ℝ), CarmenCore.plusTime T b = T / (1 - b)` | propext, Classical.choice, Quot.sound |
| `CarmenCore.positive_reversible_rate` | `CarmenCore.RelativePhase` | `∀ (β D : ℝ), 0 < D → (∀ (x : ℝ × ℝ), CarmenCore.relativeTransfer β D (CarmenCore.relativeTransfer (-β) D x) = x) → D = √(1 - β ^ 2)` | propext, Classical.choice, Quot.sound |
| `CarmenCore.qform._proof_1` | `CarmenCore.RelativePhase` | `(1 + 1).AtLeastTwo` | propext |
| `CarmenCore.qform.eq_1` | `CarmenCore.RelativePhase` | `∀ (a b d : ℝ) (x : ℝ × ℝ), CarmenCore.qform a b d x = a * x.1 ^ 2 + 2 * b * x.1 * x.2 + d * x.2 ^ 2` | propext, Classical.choice, Quot.sound |
| `CarmenCore.quarter.eq_1` | `CarmenCore.RelativePhase` | `∀ (x : ℝ × ℝ), CarmenCore.quarter x = (-x.2, x.1)` | propext, Classical.choice, Quot.sound |
| `CarmenCore.quarter_flips_difference` | `CarmenCore.RelativePhase` | `∀ (x : ℝ × ℝ), CarmenCore.phaseMetric (CarmenCore.quarter x) = -CarmenCore.phaseMetric x` | propext, Classical.choice, Quot.sound |
| `CarmenCore.quarter_fourth` | `CarmenCore.RelativePhase` | `∀ (x : ℝ × ℝ), CarmenCore.quarter (CarmenCore.quarter (CarmenCore.quarter (CarmenCore.quarter x))) = x` | propext, Classical.choice, Quot.sound |
| `CarmenCore.quarter_invariant_form` | `CarmenCore.RelativePhase` | `∀ (a b d : ℝ), (∀ (x : ℝ × ℝ), CarmenCore.qform a b d (CarmenCore.quarter x) = CarmenCore.qform a b d x) → a = d ∧ b = 0` | propext, Classical.choice, Quot.sound |
| `CarmenCore.quarter_reverses_transfer` | `CarmenCore.RelativePhase` | `∀ (β D : ℝ) (x : ℝ × ℝ), CarmenCore.quarter (CarmenCore.relativeTransfer β D x) = CarmenCore.relativeTransfer (-β) D (CarmenCore.quarter x)` | propext, Classical.choice, Quot.sound |
| `CarmenCore.quarter_squared` | `CarmenCore.RelativePhase` | `∀ (x : ℝ × ℝ), CarmenCore.quarter (CarmenCore.quarter x) = (-x.1, -x.2)` | propext, Classical.choice, Quot.sound |
| `CarmenCore.relativeTransfer.eq_1` | `CarmenCore.RelativePhase` | `∀ (β D : ℝ) (x : ℝ × ℝ), CarmenCore.relativeTransfer β D x = ((x.1 + β * x.2) / D, (β * x.1 + x.2) / D)` | propext, Classical.choice, Quot.sound |
| `CarmenCore.relative_composition` | `CarmenCore.RelativePhase` | `∀ (a b D E : ℝ), D ≠ 0 → E ≠ 0 → 1 + a * b ≠ 0 → ∀ (x : ℝ × ℝ), CarmenCore.relativeTransfer a D (CarmenCore.relativeTransfer b E x) = CarmenCore.relativeTransfer ((a + b) / (1 + a * b)) (D * E / (1 + a * b)) x` | propext, Classical.choice, Quot.sound |
| `CarmenCore.reversible_segment_invariant` | `CarmenCore.RelativePhase` | `∀ (β D : ℝ), D ≠ 0 → D ^ 2 = 1 - β ^ 2 → (4 / D) ^ 2 * (1 - β ^ 2) = 16` | propext, Classical.choice, Quot.sound |
| `CarmenCore.second_cycle_selects_equal_pairs` | `CarmenCore.RelativePhase` | `∀ (p q : ℝ), (∀ (a b c d : ℝ), CarmenCore.cyclicQ p q a b c d = CarmenCore.cyclicQ p q c a d b) → p = q` | propext, Classical.choice, Quot.sound |
| `CarmenCore.transfer_composition_polynomial` | `CarmenCore.RelativePhase` | `∀ (a b x y : ℝ), x + b * y + a * (b * x + y) = (1 + a * b) * x + (a + b) * y ∧ a * (x + b * y) + (b * x + y) = (a + b) * x + (1 + a * b) * y` | propext, Classical.choice, Quot.sound |
| `CarmenCore.transfer_null_coordinates` | `CarmenCore.RelativePhase` | `∀ (β D : ℝ) (x : ℝ × ℝ), (CarmenCore.relativeTransfer β D x).1 + (CarmenCore.relativeTransfer β D x).2 = (1 + β) / D * (x.1 + x.2) ∧ (CarmenCore.relativeTransfer β D x).1 - (CarmenCore.relativeTransfer β D x).2 = (1 - β) / D * (x.1 - x.2)` | propext, Classical.choice, Quot.sound |
| `CarmenCore.transfer_preserves_difference` | `CarmenCore.RelativePhase` | `∀ (β D : ℝ), D ≠ 0 → D ^ 2 = 1 - β ^ 2 → ∀ (x : ℝ × ℝ), CarmenCore.phaseMetric (CarmenCore.relativeTransfer β D x) = CarmenCore.phaseMetric x` | propext, Classical.choice, Quot.sound |
| `CarmenCore.transfer_reverse_product` | `CarmenCore.RelativePhase` | `∀ (β D : ℝ), D ≠ 0 → ∀ (x : ℝ × ℝ), CarmenCore.relativeTransfer β D (CarmenCore.relativeTransfer (-β) D x) = ((1 - β ^ 2) / D ^ 2 * x.1, (1 - β ^ 2) / D ^ 2 * x.2)` | propext, Classical.choice, Quot.sound |
| `CarmenCore.transfer_reversibility_iff` | `CarmenCore.RelativePhase` | `∀ (β D : ℝ), D ≠ 0 → ((∀ (x : ℝ × ℝ), CarmenCore.relativeTransfer β D (CarmenCore.relativeTransfer (-β) D x) = x) ↔ D ^ 2 = 1 - β ^ 2)` | propext, Classical.choice, Quot.sound |
| `CarmenCore.two_cycle_equal_modes` | `CarmenCore.RelativePhase` | `∀ (p q : ℝ), 1 + 2 * p + q = 0 → (∀ (a b c d : ℝ), CarmenCore.cyclicQ p q a b c d = CarmenCore.cyclicQ p q c a d b) → 1 - q = 4 / 3 ∧ 1 - 2 * p + q = 4 / 3` | propext, Classical.choice, Quot.sound |
| `CarmenCore.two_cycles_select_tetrahedron` | `CarmenCore.RelativePhase` | `∀ (p q : ℝ), 1 + 2 * p + q = 0 → (∀ (a b c d : ℝ), CarmenCore.cyclicQ p q a b c d = CarmenCore.cyclicQ p q c a d b) → p = -1 / 3 ∧ q = -1 / 3` | propext, Classical.choice, Quot.sound |
| `CarmenCore.circle_area_relation` | `CarmenCore.Sagnac` | `∀ (R w c : ℝ), c ^ 2 - (w * R) ^ 2 ≠ 0 → 2 * (2 * Real.pi * R) * (w * R) / (c ^ 2 - (w * R) ^ 2) = 4 * (Real.pi * R ^ 2) * w / (c ^ 2 - (w * R) ^ 2)` | propext, Classical.choice, Quot.sound |
| `CarmenCore.circle_area_relation._simp_1_1` | `CarmenCore.Sagnac` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 2] [NeZero 2], (2 = 0) = False` | propext |
| `CarmenCore.circle_area_relation._simp_1_2` | `CarmenCore.Sagnac` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 3] [NeZero 3], (3 = 0) = False` | propext |
| `CarmenCore.circle_area_relation._simp_1_3` | `CarmenCore.Sagnac` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 4] [NeZero 4], (4 = 0) = False` | propext |
| `CarmenCore.circle_area_relation._simp_1_4` | `CarmenCore.Sagnac` | `∀ {M₀ : Type u_1} [inst : Mul M₀] [inst_1 : Zero M₀] [NoZeroDivisors M₀] {a b : M₀}, a ≠ 0 → b ≠ 0 → (a * b = 0) = False` | propext |
| `CarmenCore.circle_area_relation._simp_1_5` | `CarmenCore.Sagnac` | `∀ {M₀ : Type u_1} [inst : MonoidWithZero M₀] {a : M₀} [IsReduced M₀] (n : ℕ), a ≠ 0 → (a ^ n = 0) = False` | propext |
| `CarmenCore.circle_area_relation._simp_1_6` | `CarmenCore.Sagnac` | `∀ {G₀ : Type u_3} [inst : GroupWithZero G₀] {a : G₀} (n : ℤ), a ≠ 0 → (a ^ n = 0) = False` | propext, Classical.choice, Quot.sound |
| `CarmenCore.circle_area_relation._simp_1_7` | `CarmenCore.Sagnac` | `∀ {R : Type u_1} [inst : AddMonoidWithOne R] [CharZero R] (n : ℕ), (↑n + 1 = 0) = False` | propext |
| `CarmenCore.geometric_remainder` | `CarmenCore.Sagnac` | `∀ (b : ℝ) (n : ℕ), (1 - b) * ∑ j ∈ Finset.range n, b ^ j = 1 - b ^ n` | propext, Classical.choice, Quot.sound |
| `CarmenCore.geometric_series_limit_error` | `CarmenCore.Sagnac` | `∀ (T b : ℝ) (n : ℕ), 1 - b ≠ 0 → T / (1 - b) - T * ∑ j ∈ Finset.range n, b ^ j = T * b ^ n / (1 - b)` | propext, Classical.choice, Quot.sound |
| `CarmenCore.geometric_series_limit_error._simp_1_1` | `CarmenCore.Sagnac` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 2] [NeZero 2], (2 = 0) = False` | propext |
| `CarmenCore.geometric_series_limit_error._simp_1_2` | `CarmenCore.Sagnac` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 3] [NeZero 3], (3 = 0) = False` | propext |
| `CarmenCore.geometric_series_limit_error._simp_1_3` | `CarmenCore.Sagnac` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 4] [NeZero 4], (4 = 0) = False` | propext |
| `CarmenCore.geometric_series_limit_error._simp_1_4` | `CarmenCore.Sagnac` | `∀ {M₀ : Type u_1} [inst : Mul M₀] [inst_1 : Zero M₀] [NoZeroDivisors M₀] {a b : M₀}, a ≠ 0 → b ≠ 0 → (a * b = 0) = False` | propext |
| `CarmenCore.geometric_series_limit_error._simp_1_5` | `CarmenCore.Sagnac` | `∀ {M₀ : Type u_1} [inst : MonoidWithZero M₀] {a : M₀} [IsReduced M₀] (n : ℕ), a ≠ 0 → (a ^ n = 0) = False` | propext |
| `CarmenCore.geometric_series_limit_error._simp_1_6` | `CarmenCore.Sagnac` | `∀ {G₀ : Type u_3} [inst : GroupWithZero G₀] {a : G₀} (n : ℤ), a ≠ 0 → (a ^ n = 0) = False` | propext, Classical.choice, Quot.sound |
| `CarmenCore.geometric_series_limit_error._simp_1_7` | `CarmenCore.Sagnac` | `∀ {R : Type u_1} [inst : AddMonoidWithOne R] [CharZero R] (n : ℕ), (↑n + 1 = 0) = False` | propext |
| `CarmenCore.sagnac_detector_ratio` | `CarmenCore.Sagnac` | `∀ (p m D : ℝ), D ≠ 0 → p + m ≠ 0 → (D * p - D * m) / (D * p + D * m) = (p - m) / (p + m)` | propext, Classical.choice, Quot.sound |
| `CarmenCore.sagnac_detector_ratio._simp_1_1` | `CarmenCore.Sagnac` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 2] [NeZero 2], (2 = 0) = False` | propext |
| `CarmenCore.sagnac_detector_ratio._simp_1_2` | `CarmenCore.Sagnac` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 3] [NeZero 3], (3 = 0) = False` | propext |
| `CarmenCore.sagnac_detector_ratio._simp_1_3` | `CarmenCore.Sagnac` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 4] [NeZero 4], (4 = 0) = False` | propext |
| `CarmenCore.sagnac_detector_ratio._simp_1_4` | `CarmenCore.Sagnac` | `∀ {M₀ : Type u_1} [inst : Mul M₀] [inst_1 : Zero M₀] [NoZeroDivisors M₀] {a b : M₀}, a ≠ 0 → b ≠ 0 → (a * b = 0) = False` | propext |
| `CarmenCore.sagnac_detector_ratio._simp_1_5` | `CarmenCore.Sagnac` | `∀ {M₀ : Type u_1} [inst : MonoidWithZero M₀] {a : M₀} [IsReduced M₀] (n : ℕ), a ≠ 0 → (a ^ n = 0) = False` | propext |
| `CarmenCore.sagnac_detector_ratio._simp_1_6` | `CarmenCore.Sagnac` | `∀ {G₀ : Type u_3} [inst : GroupWithZero G₀] {a : G₀} (n : ℤ), a ≠ 0 → (a ^ n = 0) = False` | propext, Classical.choice, Quot.sound |
| `CarmenCore.sagnac_detector_ratio._simp_1_7` | `CarmenCore.Sagnac` | `∀ {R : Type u_1} [inst : AddMonoidWithOne R] [CharZero R] (n : ℕ), (↑n + 1 = 0) = False` | propext |
| `CarmenCore.sagnac_difference` | `CarmenCore.Sagnac` | `∀ (T b : ℝ), 1 - b ≠ 0 → 1 + b ≠ 0 → CarmenCore.plusTime T b - CarmenCore.minusTime T b = 2 * T * b / (1 - b ^ 2)` | propext, Classical.choice, Quot.sound |
| `CarmenCore.sagnac_difference._simp_1_1` | `CarmenCore.Sagnac` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 2] [NeZero 2], (2 = 0) = False` | propext |
| `CarmenCore.sagnac_difference._simp_1_2` | `CarmenCore.Sagnac` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 3] [NeZero 3], (3 = 0) = False` | propext |
| `CarmenCore.sagnac_difference._simp_1_3` | `CarmenCore.Sagnac` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 4] [NeZero 4], (4 = 0) = False` | propext |
| `CarmenCore.sagnac_difference._simp_1_4` | `CarmenCore.Sagnac` | `∀ {M₀ : Type u_1} [inst : Mul M₀] [inst_1 : Zero M₀] [NoZeroDivisors M₀] {a b : M₀}, a ≠ 0 → b ≠ 0 → (a * b = 0) = False` | propext |
| `CarmenCore.sagnac_difference._simp_1_5` | `CarmenCore.Sagnac` | `∀ {M₀ : Type u_1} [inst : MonoidWithZero M₀] {a : M₀} [IsReduced M₀] (n : ℕ), a ≠ 0 → (a ^ n = 0) = False` | propext |
| `CarmenCore.sagnac_difference._simp_1_6` | `CarmenCore.Sagnac` | `∀ {G₀ : Type u_3} [inst : GroupWithZero G₀] {a : G₀} (n : ℤ), a ≠ 0 → (a ^ n = 0) = False` | propext, Classical.choice, Quot.sound |
| `CarmenCore.sagnac_difference._simp_1_7` | `CarmenCore.Sagnac` | `∀ {R : Type u_1} [inst : AddMonoidWithOne R] [CharZero R] (n : ℕ), (↑n + 1 = 0) = False` | propext |
| `CarmenCore.sagnac_direction_reversal` | `CarmenCore.Sagnac` | `∀ (T b : ℝ), CarmenCore.plusTime T (-b) = CarmenCore.minusTime T b` | propext, Classical.choice, Quot.sound |
| `CarmenCore.sagnac_normalized` | `CarmenCore.Sagnac` | `∀ (T b : ℝ), T ≠ 0 → 1 - b ≠ 0 → 1 + b ≠ 0 → (CarmenCore.plusTime T b - CarmenCore.minusTime T b) / (CarmenCore.plusTime T b + CarmenCore.minusTime T b) = b` | propext, Classical.choice, Quot.sound |
| `CarmenCore.sagnac_normalized._simp_1_1` | `CarmenCore.Sagnac` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 2] [NeZero 2], (2 = 0) = False` | propext |
| `CarmenCore.sagnac_normalized._simp_1_2` | `CarmenCore.Sagnac` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 3] [NeZero 3], (3 = 0) = False` | propext |
| `CarmenCore.sagnac_normalized._simp_1_3` | `CarmenCore.Sagnac` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 4] [NeZero 4], (4 = 0) = False` | propext |
| `CarmenCore.sagnac_normalized._simp_1_4` | `CarmenCore.Sagnac` | `∀ {M₀ : Type u_1} [inst : Mul M₀] [inst_1 : Zero M₀] [NoZeroDivisors M₀] {a b : M₀}, a ≠ 0 → b ≠ 0 → (a * b = 0) = False` | propext |
| `CarmenCore.sagnac_normalized._simp_1_5` | `CarmenCore.Sagnac` | `∀ {M₀ : Type u_1} [inst : MonoidWithZero M₀] {a : M₀} [IsReduced M₀] (n : ℕ), a ≠ 0 → (a ^ n = 0) = False` | propext |
| `CarmenCore.sagnac_normalized._simp_1_6` | `CarmenCore.Sagnac` | `∀ {G₀ : Type u_3} [inst : GroupWithZero G₀] {a : G₀} (n : ℤ), a ≠ 0 → (a ^ n = 0) = False` | propext, Classical.choice, Quot.sound |
| `CarmenCore.sagnac_normalized._simp_1_7` | `CarmenCore.Sagnac` | `∀ {R : Type u_1} [inst : AddMonoidWithOne R] [CharZero R] (n : ℕ), (↑n + 1 = 0) = False` | propext |
| `CarmenCore.sagnac_sum` | `CarmenCore.Sagnac` | `∀ (T b : ℝ), 1 - b ≠ 0 → 1 + b ≠ 0 → CarmenCore.plusTime T b + CarmenCore.minusTime T b = 2 * T / (1 - b ^ 2)` | propext, Classical.choice, Quot.sound |
| `CarmenCore.sagnac_sum._simp_1_1` | `CarmenCore.Sagnac` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 2] [NeZero 2], (2 = 0) = False` | propext |
| `CarmenCore.sagnac_sum._simp_1_2` | `CarmenCore.Sagnac` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 3] [NeZero 3], (3 = 0) = False` | propext |
| `CarmenCore.sagnac_sum._simp_1_3` | `CarmenCore.Sagnac` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 4] [NeZero 4], (4 = 0) = False` | propext |
| `CarmenCore.sagnac_sum._simp_1_4` | `CarmenCore.Sagnac` | `∀ {M₀ : Type u_1} [inst : Mul M₀] [inst_1 : Zero M₀] [NoZeroDivisors M₀] {a b : M₀}, a ≠ 0 → b ≠ 0 → (a * b = 0) = False` | propext |
| `CarmenCore.sagnac_sum._simp_1_5` | `CarmenCore.Sagnac` | `∀ {M₀ : Type u_1} [inst : MonoidWithZero M₀] {a : M₀} [IsReduced M₀] (n : ℕ), a ≠ 0 → (a ^ n = 0) = False` | propext |
| `CarmenCore.sagnac_sum._simp_1_6` | `CarmenCore.Sagnac` | `∀ {G₀ : Type u_3} [inst : GroupWithZero G₀] {a : G₀} (n : ℤ), a ≠ 0 → (a ^ n = 0) = False` | propext, Classical.choice, Quot.sound |
| `CarmenCore.sagnac_sum._simp_1_7` | `CarmenCore.Sagnac` | `∀ {R : Type u_1} [inst : AddMonoidWithOne R] [CharZero R] (n : ℕ), (↑n + 1 = 0) = False` | propext |
| `CarmenCore.geometric_remainder_tends_zero` | `CarmenCore.SpiralRelativity` | `∀ (T β : ℝ), \|β\| < 1 → Filter.Tendsto (fun n => T / (1 - β) - T * ∑ j ∈ Finset.range n, β ^ j) Filter.atTop (nhds 0)` | propext, Classical.choice, Quot.sound |
| `CarmenCore.lorentz.eq_1` | `CarmenCore.SpiralRelativity` | `∀ (β : ℝ), CarmenCore.lorentz β = 1 / √(1 - β ^ 2)` | propext, Classical.choice, Quot.sound |
| `CarmenCore.lorentz_positive` | `CarmenCore.SpiralRelativity` | `∀ (β : ℝ), \|β\| < 1 → 0 < CarmenCore.lorentz β` | propext, Classical.choice, Quot.sound |
| `CarmenCore.lorentz_rest` | `CarmenCore.SpiralRelativity` | `CarmenCore.lorentz 0 = 1` | propext, Classical.choice, Quot.sound |
| `CarmenCore.lorentz_square` | `CarmenCore.SpiralRelativity` | `∀ (β : ℝ), \|β\| < 1 → CarmenCore.lorentz β ^ 2 * (1 - β ^ 2) = 1` | propext, Classical.choice, Quot.sound |
| `CarmenCore.phase_only_not_strict_clock` | `CarmenCore.SpiralRelativity` | `∀ (F : ℕ → ℝ), ¬StrictMono fun n => F (CarmenCore.phase n)` | propext, Classical.choice, Quot.sound |
| `CarmenCore.pi_lt_two_golden` | `CarmenCore.SpiralRelativity` | `Real.pi < 2 * CarmenCore.golden` | propext, Classical.choice, Quot.sound |
| `CarmenCore.pi_not_two_golden_under_bound` | `CarmenCore.SpiralRelativity` | `Real.pi < 22 / 7 → Real.pi < 2 * CarmenCore.golden` | propext, Classical.choice, Quot.sound |
| `CarmenCore.sagnac_proper_sum` | `CarmenCore.SpiralRelativity` | `∀ (T β : ℝ), \|β\| < 1 → (CarmenCore.plusTime T β + CarmenCore.minusTime T β) * √(1 - β ^ 2) = 2 * T * CarmenCore.lorentz β` | propext, Classical.choice, Quot.sound |
| `CarmenCore.sagnac_proper_sum._simp_1_1` | `CarmenCore.SpiralRelativity` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 2] [NeZero 2], (2 = 0) = False` | propext |
| `CarmenCore.sagnac_proper_sum._simp_1_2` | `CarmenCore.SpiralRelativity` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 3] [NeZero 3], (3 = 0) = False` | propext |
| `CarmenCore.sagnac_proper_sum._simp_1_3` | `CarmenCore.SpiralRelativity` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 4] [NeZero 4], (4 = 0) = False` | propext |
| `CarmenCore.sagnac_proper_sum._simp_1_4` | `CarmenCore.SpiralRelativity` | `∀ {M₀ : Type u_1} [inst : Mul M₀] [inst_1 : Zero M₀] [NoZeroDivisors M₀] {a b : M₀}, a ≠ 0 → b ≠ 0 → (a * b = 0) = False` | propext |
| `CarmenCore.sagnac_proper_sum._simp_1_5` | `CarmenCore.SpiralRelativity` | `∀ {M₀ : Type u_1} [inst : MonoidWithZero M₀] {a : M₀} [IsReduced M₀] (n : ℕ), a ≠ 0 → (a ^ n = 0) = False` | propext |
| `CarmenCore.sagnac_proper_sum._simp_1_6` | `CarmenCore.SpiralRelativity` | `∀ {G₀ : Type u_3} [inst : GroupWithZero G₀] {a : G₀} (n : ℤ), a ≠ 0 → (a ^ n = 0) = False` | propext, Classical.choice, Quot.sound |
| `CarmenCore.sagnac_proper_sum._simp_1_7` | `CarmenCore.SpiralRelativity` | `∀ {R : Type u_1} [inst : AddMonoidWithOne R] [CharZero R] (n : ℕ), (↑n + 1 = 0) = False` | propext |
| `CarmenCore.segmentation_product_clock` | `CarmenCore.SpiralRelativity` | `∀ (β k : ℝ), \|β\| < 1 → k ≠ 0 → CarmenCore.clockRate (4 * CarmenCore.lorentz β * k) = √(1 - β ^ 2) / k` | propext, Classical.choice, Quot.sound |
| `CarmenCore.spiral._proof_1` | `CarmenCore.SpiralRelativity` | `(1 + 1).AtLeastTwo` | propext |
| `CarmenCore.spiral.eq_1` | `CarmenCore.SpiralRelativity` | `∀ (R θ : ℝ), CarmenCore.spiral R θ = R * Real.exp (2 * θ / Real.pi * Real.log CarmenCore.golden)` | propext, Classical.choice, Quot.sound |
| `CarmenCore.spiral_discrete` | `CarmenCore.SpiralRelativity` | `∀ (R : ℝ) (n : ℕ), CarmenCore.spiral R (CarmenCore.angle n) = CarmenCore.growth R n` | propext, Classical.choice, Quot.sound |
| `CarmenCore.spiral_full_turn` | `CarmenCore.SpiralRelativity` | `∀ (R θ : ℝ), CarmenCore.spiral R (θ + 2 * Real.pi) = CarmenCore.golden ^ 4 * CarmenCore.spiral R θ` | propext, Classical.choice, Quot.sound |
| `CarmenCore.spiral_log_index` | `CarmenCore.SpiralRelativity` | `∀ (R θ : ℝ), R ≠ 0 → Real.log (CarmenCore.spiral R θ / R) = 2 * θ / Real.pi * Real.log CarmenCore.golden` | propext, Classical.choice, Quot.sound |
| `CarmenCore.spiral_quarter` | `CarmenCore.SpiralRelativity` | `∀ (R θ : ℝ), CarmenCore.spiral R (θ + Real.pi / 2) = CarmenCore.golden * CarmenCore.spiral R θ` | propext, Classical.choice, Quot.sound |
| `CarmenCore.spiral_quarter._simp_1_1` | `CarmenCore.SpiralRelativity` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 2] [NeZero 2], (2 = 0) = False` | propext |
| `CarmenCore.spiral_quarter._simp_1_2` | `CarmenCore.SpiralRelativity` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 3] [NeZero 3], (3 = 0) = False` | propext |
| `CarmenCore.spiral_quarter._simp_1_3` | `CarmenCore.SpiralRelativity` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 4] [NeZero 4], (4 = 0) = False` | propext |
| `CarmenCore.spiral_quarter._simp_1_4` | `CarmenCore.SpiralRelativity` | `∀ {M₀ : Type u_1} [inst : Mul M₀] [inst_1 : Zero M₀] [NoZeroDivisors M₀] {a b : M₀}, a ≠ 0 → b ≠ 0 → (a * b = 0) = False` | propext |
| `CarmenCore.spiral_quarter._simp_1_5` | `CarmenCore.SpiralRelativity` | `∀ {M₀ : Type u_1} [inst : MonoidWithZero M₀] {a : M₀} [IsReduced M₀] (n : ℕ), a ≠ 0 → (a ^ n = 0) = False` | propext |
| `CarmenCore.spiral_quarter._simp_1_6` | `CarmenCore.SpiralRelativity` | `∀ {G₀ : Type u_3} [inst : GroupWithZero G₀] {a : G₀} (n : ℤ), a ≠ 0 → (a ^ n = 0) = False` | propext, Classical.choice, Quot.sound |
| `CarmenCore.spiral_quarter._simp_1_7` | `CarmenCore.SpiralRelativity` | `∀ {R : Type u_1} [inst : AddMonoidWithOne R] [CharZero R] (n : ℕ), (↑n + 1 = 0) = False` | propext |
| `CarmenCore.spiral_zero` | `CarmenCore.SpiralRelativity` | `∀ (R : ℝ), CarmenCore.spiral R 0 = R` | propext, Classical.choice, Quot.sound |
| `CarmenCore.sublight_radicand` | `CarmenCore.SpiralRelativity` | `∀ (β : ℝ), \|β\| < 1 → 0 < 1 - β ^ 2` | propext, Classical.choice, Quot.sound |
| `CarmenCore.finite_path_time` | `CarmenCore.Traversal` | `∀ (n : ℕ) (s : ℕ → ℝ) (c : ℝ), ∑ j ∈ Finset.range n, s j / c = (∑ j ∈ Finset.range n, s j) / c` | propext, Classical.choice, Quot.sound |
| `CarmenCore.frequency_not_traversal_alone` | `CarmenCore.Traversal` | `CarmenCore.traversal 1 1 4 ≠ CarmenCore.traversal 2 1 4` | propext, Classical.choice, Quot.sound |
| `CarmenCore.opticalFactor.eq_1` | `CarmenCore.Traversal` | `∀ (Lr D : ℝ), CarmenCore.opticalFactor Lr D = Lr / D` | propext, Classical.choice, Quot.sound |
| `CarmenCore.optical_and_ruler_not_both_same` | `CarmenCore.Traversal` | `∀ (s D : ℝ), s ≠ 0 → D ≠ 0 → CarmenCore.opticalFactor s D = s → D = 1` | propext, Classical.choice, Quot.sound |
| `CarmenCore.optical_to_ruler` | `CarmenCore.Traversal` | `∀ (s Lr D : ℝ), D ≠ 0 → s = CarmenCore.opticalFactor Lr D → Lr = s * D` | propext, Classical.choice, Quot.sound |
| `CarmenCore.period_product` | `CarmenCore.Traversal` | `∀ (f : ℝ), f ≠ 0 → f * CarmenCore.period f = 1` | propext, Classical.choice, Quot.sound |
| `CarmenCore.phase_increment_additive` | `CarmenCore.Traversal` | `∀ (k a b : ℝ), k * (a + b) = k * a + k * b` | propext, Classical.choice, Quot.sound |
| `CarmenCore.radial_time_factor` | `CarmenCore.Traversal` | `∀ (Lr D c : ℝ), D ≠ 0 → c ≠ 0 → CarmenCore.radialTimePerLength Lr D c = CarmenCore.opticalFactor Lr D / c` | propext, Classical.choice, Quot.sound |
| `CarmenCore.radial_time_factor._simp_1_1` | `CarmenCore.Traversal` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 2] [NeZero 2], (2 = 0) = False` | propext |
| `CarmenCore.radial_time_factor._simp_1_2` | `CarmenCore.Traversal` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 3] [NeZero 3], (3 = 0) = False` | propext |
| `CarmenCore.radial_time_factor._simp_1_3` | `CarmenCore.Traversal` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 4] [NeZero 4], (4 = 0) = False` | propext |
| `CarmenCore.radial_time_factor._simp_1_4` | `CarmenCore.Traversal` | `∀ {M₀ : Type u_1} [inst : Mul M₀] [inst_1 : Zero M₀] [NoZeroDivisors M₀] {a b : M₀}, a ≠ 0 → b ≠ 0 → (a * b = 0) = False` | propext |
| `CarmenCore.radial_time_factor._simp_1_5` | `CarmenCore.Traversal` | `∀ {M₀ : Type u_1} [inst : MonoidWithZero M₀] {a : M₀} [IsReduced M₀] (n : ℕ), a ≠ 0 → (a ^ n = 0) = False` | propext |
| `CarmenCore.radial_time_factor._simp_1_6` | `CarmenCore.Traversal` | `∀ {G₀ : Type u_3} [inst : GroupWithZero G₀] {a : G₀} (n : ℤ), a ≠ 0 → (a ^ n = 0) = False` | propext, Classical.choice, Quot.sound |
| `CarmenCore.radial_time_factor._simp_1_7` | `CarmenCore.Traversal` | `∀ {R : Type u_1} [inst : AddMonoidWithOne R] [CharZero R] (n : ℕ), (↑n + 1 = 0) = False` | propext |
| `CarmenCore.rsg_inverse_rate_flat_radial_ruler` | `CarmenCore.Traversal` | `∀ (S D Lr : ℝ), S ≠ 0 → D ≠ 0 → D = 1 / S → S = CarmenCore.opticalFactor Lr D → Lr = 1` | propext, Classical.choice, Quot.sound |
| `CarmenCore.same_clock_different_optical` | `CarmenCore.Traversal` | `CarmenCore.opticalFactor 1 1 ≠ CarmenCore.opticalFactor 2 1` | propext, Classical.choice, Quot.sound |
| `CarmenCore.traversal.eq_1` | `CarmenCore.Traversal` | `∀ (L f N : ℝ), CarmenCore.traversal L f N = L * f / N` | propext, Classical.choice, Quot.sound |
| `CarmenCore.traversal_energy` | `CarmenCore.Traversal` | `∀ (L f N h : ℝ), L ≠ 0 → N ≠ 0 → h * CarmenCore.traversal L f N * N / L = h * f` | propext, Classical.choice, Quot.sound |
| `CarmenCore.traversal_energy._simp_1_1` | `CarmenCore.Traversal` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 2] [NeZero 2], (2 = 0) = False` | propext |
| `CarmenCore.traversal_energy._simp_1_2` | `CarmenCore.Traversal` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 3] [NeZero 3], (3 = 0) = False` | propext |
| `CarmenCore.traversal_energy._simp_1_3` | `CarmenCore.Traversal` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 4] [NeZero 4], (4 = 0) = False` | propext |
| `CarmenCore.traversal_energy._simp_1_4` | `CarmenCore.Traversal` | `∀ {M₀ : Type u_1} [inst : Mul M₀] [inst_1 : Zero M₀] [NoZeroDivisors M₀] {a b : M₀}, a ≠ 0 → b ≠ 0 → (a * b = 0) = False` | propext |
| `CarmenCore.traversal_energy._simp_1_5` | `CarmenCore.Traversal` | `∀ {M₀ : Type u_1} [inst : MonoidWithZero M₀] {a : M₀} [IsReduced M₀] (n : ℕ), a ≠ 0 → (a ^ n = 0) = False` | propext |
| `CarmenCore.traversal_energy._simp_1_6` | `CarmenCore.Traversal` | `∀ {G₀ : Type u_3} [inst : GroupWithZero G₀] {a : G₀} (n : ℤ), a ≠ 0 → (a ^ n = 0) = False` | propext, Classical.choice, Quot.sound |
| `CarmenCore.traversal_energy._simp_1_7` | `CarmenCore.Traversal` | `∀ {R : Type u_1} [inst : AddMonoidWithOne R] [CharZero R] (n : ℕ), (↑n + 1 = 0) = False` | propext |
| `CarmenCore.traversal_per_cycle` | `CarmenCore.Traversal` | `∀ (L f N : ℝ), f ≠ 0 → N ≠ 0 → CarmenCore.traversal L f N * CarmenCore.period f = L / N` | propext, Classical.choice, Quot.sound |
| `CarmenCore.traversal_per_cycle._simp_1_1` | `CarmenCore.Traversal` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 2] [NeZero 2], (2 = 0) = False` | propext |
| `CarmenCore.traversal_per_cycle._simp_1_2` | `CarmenCore.Traversal` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 3] [NeZero 3], (3 = 0) = False` | propext |
| `CarmenCore.traversal_per_cycle._simp_1_3` | `CarmenCore.Traversal` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 4] [NeZero 4], (4 = 0) = False` | propext |
| `CarmenCore.traversal_per_cycle._simp_1_4` | `CarmenCore.Traversal` | `∀ {M₀ : Type u_1} [inst : Mul M₀] [inst_1 : Zero M₀] [NoZeroDivisors M₀] {a b : M₀}, a ≠ 0 → b ≠ 0 → (a * b = 0) = False` | propext |
| `CarmenCore.traversal_per_cycle._simp_1_5` | `CarmenCore.Traversal` | `∀ {M₀ : Type u_1} [inst : MonoidWithZero M₀] {a : M₀} [IsReduced M₀] (n : ℕ), a ≠ 0 → (a ^ n = 0) = False` | propext |
| `CarmenCore.traversal_per_cycle._simp_1_6` | `CarmenCore.Traversal` | `∀ {G₀ : Type u_3} [inst : GroupWithZero G₀] {a : G₀} (n : ℤ), a ≠ 0 → (a ^ n = 0) = False` | propext, Classical.choice, Quot.sound |
| `CarmenCore.traversal_per_cycle._simp_1_7` | `CarmenCore.Traversal` | `∀ {R : Type u_1} [inst : AddMonoidWithOne R] [CharZero R] (n : ℕ), (↑n + 1 = 0) = False` | propext |
| `CarmenCore.wavelength_input_reproduces_c_over_lambda` | `CarmenCore.Traversal` | `∀ (N0 old new c : ℝ), N0 ≠ 0 → old ≠ 0 → new ≠ 0 → c / old * N0 / CarmenCore.countFromWavelength N0 old new = c / new` | propext, Classical.choice, Quot.sound |
| `CarmenCore.wavelength_input_reproduces_c_over_lambda._simp_1_1` | `CarmenCore.Traversal` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 2] [NeZero 2], (2 = 0) = False` | propext |
| `CarmenCore.wavelength_input_reproduces_c_over_lambda._simp_1_2` | `CarmenCore.Traversal` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 3] [NeZero 3], (3 = 0) = False` | propext |
| `CarmenCore.wavelength_input_reproduces_c_over_lambda._simp_1_3` | `CarmenCore.Traversal` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 4] [NeZero 4], (4 = 0) = False` | propext |
| `CarmenCore.wavelength_input_reproduces_c_over_lambda._simp_1_4` | `CarmenCore.Traversal` | `∀ {M₀ : Type u_1} [inst : Mul M₀] [inst_1 : Zero M₀] [NoZeroDivisors M₀] {a b : M₀}, a ≠ 0 → b ≠ 0 → (a * b = 0) = False` | propext |
| `CarmenCore.wavelength_input_reproduces_c_over_lambda._simp_1_5` | `CarmenCore.Traversal` | `∀ {M₀ : Type u_1} [inst : MonoidWithZero M₀] {a : M₀} [IsReduced M₀] (n : ℕ), a ≠ 0 → (a ^ n = 0) = False` | propext |
| `CarmenCore.wavelength_input_reproduces_c_over_lambda._simp_1_6` | `CarmenCore.Traversal` | `∀ {G₀ : Type u_3} [inst : GroupWithZero G₀] {a : G₀} (n : ℤ), a ≠ 0 → (a ^ n = 0) = False` | propext, Classical.choice, Quot.sound |
| `CarmenCore.wavelength_input_reproduces_c_over_lambda._simp_1_7` | `CarmenCore.Traversal` | `∀ {R : Type u_1} [inst : AddMonoidWithOne R] [CharZero R] (n : ℕ), (↑n + 1 = 0) = False` | propext |
| `CarmenCore.wavelength_substitution` | `CarmenCore.Traversal` | `∀ (N0 old new f : ℝ), N0 ≠ 0 → old ≠ 0 → new ≠ 0 → f * N0 / CarmenCore.countFromWavelength N0 old new = f * old / new` | propext, Classical.choice, Quot.sound |
| `CarmenCore.wavelength_substitution._simp_1_1` | `CarmenCore.Traversal` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 2] [NeZero 2], (2 = 0) = False` | propext |
| `CarmenCore.wavelength_substitution._simp_1_2` | `CarmenCore.Traversal` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 3] [NeZero 3], (3 = 0) = False` | propext |
| `CarmenCore.wavelength_substitution._simp_1_3` | `CarmenCore.Traversal` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 4] [NeZero 4], (4 = 0) = False` | propext |
| `CarmenCore.wavelength_substitution._simp_1_4` | `CarmenCore.Traversal` | `∀ {M₀ : Type u_1} [inst : Mul M₀] [inst_1 : Zero M₀] [NoZeroDivisors M₀] {a b : M₀}, a ≠ 0 → b ≠ 0 → (a * b = 0) = False` | propext |
| `CarmenCore.wavelength_substitution._simp_1_5` | `CarmenCore.Traversal` | `∀ {M₀ : Type u_1} [inst : MonoidWithZero M₀] {a : M₀} [IsReduced M₀] (n : ℕ), a ≠ 0 → (a ^ n = 0) = False` | propext |
| `CarmenCore.wavelength_substitution._simp_1_6` | `CarmenCore.Traversal` | `∀ {G₀ : Type u_3} [inst : GroupWithZero G₀] {a : G₀} (n : ℤ), a ≠ 0 → (a ^ n = 0) = False` | propext, Classical.choice, Quot.sound |
| `CarmenCore.wavelength_substitution._simp_1_7` | `CarmenCore.Traversal` | `∀ {R : Type u_1} [inst : AddMonoidWithOne R] [CharZero R] (n : ℕ), (↑n + 1 = 0) = False` | propext |

## SSZ-GM – SSZ: Gesamtmanuskript V1-V12 (algebraische und strukturelle Saetze)

| Satz | Modul | Elaborierter Typ | Axiome |
|---|---|---|---|
| `SSZPaper.Analytic.CapAdmissible._proof_1` | `SSZAnalyticTargets` | `MeasureTheory.OuterMeasureClass (MeasureTheory.Measure SSZPaper.Analytic.Space) SSZPaper.Analytic.Space` | propext, Classical.choice, Quot.sound |
| `SSZPaper.Analytic.MatterProfile.mk.inj` | `SSZAnalyticTargets` | `∀ {re im re_1 im_1 : SSZPaper.Analytic.RealProfile}, { re := re, im := im } = { re := re_1, im := im_1 } → re = re_1 ∧ im = im_1` | propext, Classical.choice, Quot.sound |
| `SSZPaper.Analytic.MatterProfile.mk.injEq` | `SSZAnalyticTargets` | `∀ (re im re_1 im_1 : SSZPaper.Analytic.RealProfile), ({ re := re, im := im } = { re := re_1, im := im_1 }) = (re = re_1 ∧ im = im_1)` | propext, Classical.choice, Quot.sound |
| `SSZPaper.Analytic.MatterProfile.mk.sizeOf_spec` | `SSZAnalyticTargets` | `∀ (re im : SSZPaper.Analytic.RealProfile), sizeOf { re := re, im := im } = 1 + sizeOf re + sizeOf im` | propext, Classical.choice, Quot.sound |
| `SSZPaper.Analytic.Parameters.GPos` | `SSZAnalyticTargets` | `∀ (self : SSZPaper.Analytic.Parameters), 0 < self.G` | propext, Classical.choice, Quot.sound |
| `SSZPaper.Analytic.Parameters.bPos` | `SSZAnalyticTargets` | `∀ (self : SSZPaper.Analytic.Parameters), 0 < self.b` | propext, Classical.choice, Quot.sound |
| `SSZPaper.Analytic.Parameters.ellPos` | `SSZAnalyticTargets` | `∀ (self : SSZPaper.Analytic.Parameters), 0 < self.ell` | propext, Classical.choice, Quot.sound |
| `SSZPaper.Analytic.Parameters.lamLt` | `SSZAnalyticTargets` | `∀ (self : SSZPaper.Analytic.Parameters), self.lam < self.m ^ 2` | propext, Classical.choice, Quot.sound |
| `SSZPaper.Analytic.Parameters.lamPos` | `SSZAnalyticTargets` | `∀ (self : SSZPaper.Analytic.Parameters), 0 < self.lam` | propext, Classical.choice, Quot.sound |
| `SSZPaper.Analytic.Parameters.mPos` | `SSZAnalyticTargets` | `∀ (self : SSZPaper.Analytic.Parameters), 0 < self.m` | propext, Classical.choice, Quot.sound |
| `SSZPaper.Analytic.Parameters.mk.inj` | `SSZAnalyticTargets` | `∀ {m lam b G ell : ℝ} {mPos : 0 < m} {lamPos : 0 < lam} {lamLt : lam < m ^ 2} {bPos : 0 < b} {GPos : 0 < G} {ellPos : 0 < ell} {m_1 lam_1 b_1 G_1 ell_1 : ℝ} {mPos_1 : 0 < m_1} {lamPos_1 : 0 < lam_1} {lamLt_1 : lam_1 < m_1 ^ 2} {bPos_1 : 0 < b_1} {GPos_1 : 0 < G_1} {ellPos_1 : 0 < ell_1}, { m := m, lam := lam, b := b, G := G, ell := ell, mPos := mPos, lamPos := lamPos, lamLt := lamLt, bPos := bPos, GPos := GPos, ellPos := ellPos } = { m := m_1, lam := lam_1, b := b_1, G := G_1, ell := ell_1, mPos := mPos_1, lamPos := lamPos_1, lamLt := lamLt_1, bPos := bPos_1, GPos := GPos_1, ellPos := ellPos_1 } → m = m_1 ∧ lam = lam_1 ∧ b = b_1 ∧ G = G_1 ∧ ell = ell_1` | propext, Classical.choice, Quot.sound |
| `SSZPaper.Analytic.Parameters.mk.injEq` | `SSZAnalyticTargets` | `∀ (m lam b G ell : ℝ) (mPos : 0 < m) (lamPos : 0 < lam) (lamLt : lam < m ^ 2) (bPos : 0 < b) (GPos : 0 < G) (ellPos : 0 < ell) (m_1 lam_1 b_1 G_1 ell_1 : ℝ) (mPos_1 : 0 < m_1) (lamPos_1 : 0 < lam_1) (lamLt_1 : lam_1 < m_1 ^ 2) (bPos_1 : 0 < b_1) (GPos_1 : 0 < G_1) (ellPos_1 : 0 < ell_1), ({ m := m, lam := lam, b := b, G := G, ell := ell, mPos := mPos, lamPos := lamPos, lamLt := lamLt, bPos := bPos, GPos := GPos, ellPos := ellPos } = { m := m_1, lam := lam_1, b := b_1, G := G_1, ell := ell_1, mPos := mPos_1, lamPos := lamPos_1, lamLt := lamLt_1, bPos := bPos_1, GPos := GPos_1, ellPos := ellPos_1 }) = (m = m_1 ∧ lam = lam_1 ∧ b = b_1 ∧ G = G_1 ∧ ell = ell_1)` | propext, Classical.choice, Quot.sound |
| `SSZPaper.Analytic.Parameters.mk.sizeOf_spec` | `SSZAnalyticTargets` | `∀ (m lam b G ell : ℝ) (mPos : 0 < m) (lamPos : 0 < lam) (lamLt : lam < m ^ 2) (bPos : 0 < b) (GPos : 0 < G) (ellPos : 0 < ell), sizeOf { m := m, lam := lam, b := b, G := G, ell := ell, mPos := mPos, lamPos := lamPos, lamLt := lamLt, bPos := bPos, GPos := GPos, ellPos := ellPos } = 1 + sizeOf m + sizeOf lam + sizeOf b + sizeOf G + sizeOf ell + sizeOf mPos + sizeOf lamPos + sizeOf lamLt + sizeOf bPos + sizeOf GPos + sizeOf ellPos` | propext, Classical.choice, Quot.sound |
| `SSZPaper.Analytic.RealProfile.fL2` | `SSZAnalyticTargets` | `∀ (self : SSZPaper.Analytic.RealProfile), MeasureTheory.MemLp self.f 2 MeasureTheory.volume` | propext, Classical.choice, Quot.sound |
| `SSZPaper.Analytic.RealProfile.gradL2` | `SSZAnalyticTargets` | `∀ (self : SSZPaper.Analytic.RealProfile) (i : Fin 3), MeasureTheory.MemLp (self.grad i) 2 MeasureTheory.volume` | propext, Classical.choice, Quot.sound |
| `SSZPaper.Analytic.RealProfile.mk.inj` | `SSZAnalyticTargets` | `∀ {f : SSZPaper.Analytic.Space → ℝ} {grad : Fin 3 → SSZPaper.Analytic.Space → ℝ} {fL2 : MeasureTheory.MemLp f 2 MeasureTheory.volume} {gradL2 : ∀ (i : Fin 3), MeasureTheory.MemLp (grad i) 2 MeasureTheory.volume} {weak : SSZPaper.Analytic.WeakGradient f grad} {f_1 : SSZPaper.Analytic.Space → ℝ} {grad_1 : Fin 3 → SSZPaper.Analytic.Space → ℝ} {fL2_1 : MeasureTheory.MemLp f_1 2 MeasureTheory.volume} {gradL2_1 : ∀ (i : Fin 3), MeasureTheory.MemLp (grad_1 i) 2 MeasureTheory.volume} {weak_1 : SSZPaper.Analytic.WeakGradient f_1 grad_1}, { f := f, grad := grad, fL2 := fL2, gradL2 := gradL2, weak := weak } = { f := f_1, grad := grad_1, fL2 := fL2_1, gradL2 := gradL2_1, weak := weak_1 } → f = f_1 ∧ grad = grad_1` | propext, Classical.choice, Quot.sound |
| `SSZPaper.Analytic.RealProfile.mk.injEq` | `SSZAnalyticTargets` | `∀ (f : SSZPaper.Analytic.Space → ℝ) (grad : Fin 3 → SSZPaper.Analytic.Space → ℝ) (fL2 : MeasureTheory.MemLp f 2 MeasureTheory.volume) (gradL2 : ∀ (i : Fin 3), MeasureTheory.MemLp (grad i) 2 MeasureTheory.volume) (weak : SSZPaper.Analytic.WeakGradient f grad) (f_1 : SSZPaper.Analytic.Space → ℝ) (grad_1 : Fin 3 → SSZPaper.Analytic.Space → ℝ) (fL2_1 : MeasureTheory.MemLp f_1 2 MeasureTheory.volume) (gradL2_1 : ∀ (i : Fin 3), MeasureTheory.MemLp (grad_1 i) 2 MeasureTheory.volume) (weak_1 : SSZPaper.Analytic.WeakGradient f_1 grad_1), ({ f := f, grad := grad, fL2 := fL2, gradL2 := gradL2, weak := weak } = { f := f_1, grad := grad_1, fL2 := fL2_1, gradL2 := gradL2_1, weak := weak_1 }) = (f = f_1 ∧ grad = grad_1)` | propext, Classical.choice, Quot.sound |
| `SSZPaper.Analytic.RealProfile.mk.sizeOf_spec` | `SSZAnalyticTargets` | `∀ (f : SSZPaper.Analytic.Space → ℝ) (grad : Fin 3 → SSZPaper.Analytic.Space → ℝ) (fL2 : MeasureTheory.MemLp f 2 MeasureTheory.volume) (gradL2 : ∀ (i : Fin 3), MeasureTheory.MemLp (grad i) 2 MeasureTheory.volume) (weak : SSZPaper.Analytic.WeakGradient f grad), sizeOf { f := f, grad := grad, fL2 := fL2, gradL2 := gradL2, weak := weak } = 1 + sizeOf fL2` | propext, Classical.choice, Quot.sound |
| `SSZPaper.Analytic.RealProfile.weak` | `SSZAnalyticTargets` | `∀ (self : SSZPaper.Analytic.RealProfile), SSZPaper.Analytic.WeakGradient self.f self.grad` | propext, Classical.choice, Quot.sound |
| `SSZPaper.Analytic.SegmentProfile.gradL2` | `SSZAnalyticTargets` | `∀ (self : SSZPaper.Analytic.SegmentProfile) (i : Fin 3), MeasureTheory.MemLp (self.grad i) 2 MeasureTheory.volume` | propext, Classical.choice, Quot.sound |
| `SSZPaper.Analytic.SegmentProfile.mk.inj` | `SSZAnalyticTargets` | `∀ {y : SSZPaper.Analytic.Space → ℝ} {grad : Fin 3 → SSZPaper.Analytic.Space → ℝ} {yL6 : MeasureTheory.MemLp y 6 MeasureTheory.volume} {gradL2 : ∀ (i : Fin 3), MeasureTheory.MemLp (grad i) 2 MeasureTheory.volume} {weak : SSZPaper.Analytic.WeakGradient y grad} {y_1 : SSZPaper.Analytic.Space → ℝ} {grad_1 : Fin 3 → SSZPaper.Analytic.Space → ℝ} {yL6_1 : MeasureTheory.MemLp y_1 6 MeasureTheory.volume} {gradL2_1 : ∀ (i : Fin 3), MeasureTheory.MemLp (grad_1 i) 2 MeasureTheory.volume} {weak_1 : SSZPaper.Analytic.WeakGradient y_1 grad_1}, { y := y, grad := grad, yL6 := yL6, gradL2 := gradL2, weak := weak } = { y := y_1, grad := grad_1, yL6 := yL6_1, gradL2 := gradL2_1, weak := weak_1 } → y = y_1 ∧ grad = grad_1` | propext, Classical.choice, Quot.sound |
| `SSZPaper.Analytic.SegmentProfile.mk.injEq` | `SSZAnalyticTargets` | `∀ (y : SSZPaper.Analytic.Space → ℝ) (grad : Fin 3 → SSZPaper.Analytic.Space → ℝ) (yL6 : MeasureTheory.MemLp y 6 MeasureTheory.volume) (gradL2 : ∀ (i : Fin 3), MeasureTheory.MemLp (grad i) 2 MeasureTheory.volume) (weak : SSZPaper.Analytic.WeakGradient y grad) (y_1 : SSZPaper.Analytic.Space → ℝ) (grad_1 : Fin 3 → SSZPaper.Analytic.Space → ℝ) (yL6_1 : MeasureTheory.MemLp y_1 6 MeasureTheory.volume) (gradL2_1 : ∀ (i : Fin 3), MeasureTheory.MemLp (grad_1 i) 2 MeasureTheory.volume) (weak_1 : SSZPaper.Analytic.WeakGradient y_1 grad_1), ({ y := y, grad := grad, yL6 := yL6, gradL2 := gradL2, weak := weak } = { y := y_1, grad := grad_1, yL6 := yL6_1, gradL2 := gradL2_1, weak := weak_1 }) = (y = y_1 ∧ grad = grad_1)` | propext, Classical.choice, Quot.sound |
| `SSZPaper.Analytic.SegmentProfile.mk.sizeOf_spec` | `SSZAnalyticTargets` | `∀ (y : SSZPaper.Analytic.Space → ℝ) (grad : Fin 3 → SSZPaper.Analytic.Space → ℝ) (yL6 : MeasureTheory.MemLp y 6 MeasureTheory.volume) (gradL2 : ∀ (i : Fin 3), MeasureTheory.MemLp (grad i) 2 MeasureTheory.volume) (weak : SSZPaper.Analytic.WeakGradient y grad), sizeOf { y := y, grad := grad, yL6 := yL6, gradL2 := gradL2, weak := weak } = 1 + sizeOf yL6` | propext, Classical.choice, Quot.sound |
| `SSZPaper.Analytic.SegmentProfile.weak` | `SSZAnalyticTargets` | `∀ (self : SSZPaper.Analytic.SegmentProfile), SSZPaper.Analytic.WeakGradient self.y self.grad` | propext, Classical.choice, Quot.sound |
| `SSZPaper.Analytic.SegmentProfile.yL6` | `SSZAnalyticTargets` | `∀ (self : SSZPaper.Analytic.SegmentProfile), MeasureTheory.MemLp self.y 6 MeasureTheory.volume` | propext, Classical.choice, Quot.sound |
| `SSZPaper.Analytic.W2._proof_1` | `SSZAnalyticTargets` | `(7 + 1).AtLeastTwo` | propext |
| `SSZPaper.Analytic.weightedNorm._proof_1` | `SSZAnalyticTargets` | `(3 + 1).AtLeastTwo` | propext |
| `SSZPaper.Analytic.weightedV._proof_1` | `SSZAnalyticTargets` | `(1 + 1).AtLeastTwo` | propext |
| `SSZPaper.Angular.closed_system_stress_cancellation` | `SSZAngularMoments` | `∀ (rho p wall : ℝ), wall = -p → rho + p + wall = rho` | propext, Classical.choice, Quot.sound |
| `SSZPaper.Angular.equal_weight_from_row_norm` | `SSZAngularMoments` | `∀ (w : ℝ), 4 * w = 1 → w = 1 / 4` | propext, Classical.choice, Quot.sound |
| `SSZPaper.Angular.fourth_axis` | `SSZAngularMoments` | `SSZPaper.Angular.rawMoment 4 1 0 0 / 9 = 1 / 9` | propext, Classical.choice, Quot.sound |
| `SSZPaper.Angular.fourth_vertex` | `SSZAngularMoments` | `∀ (t : ℝ), 3 * t ^ 2 = 1 → SSZPaper.Angular.rawMoment 4 t t t / 9 = 7 / 27` | propext, Classical.choice, Quot.sound |
| `SSZPaper.Angular.interception_fourth_average` | `SSZAngularMoments` | `∀ (M2 M4 : ℝ), M2 = 1 / 3 → (3 + 6 * M2 - M4) / 8 = (5 - M4) / 8` | propext, Classical.choice, Quot.sound |
| `SSZPaper.Angular.interception_quadratic` | `SSZAngularMoments` | `∀ (b mu t : ℝ), (1 - b ^ 2) * t ^ 2 - 2 * b * mu * t - 1 = 0 → (1 - b ^ 2) * t ^ 2 = 1 + 2 * b * mu * t` | propext, Classical.choice, Quot.sound |
| `SSZPaper.Angular.interception_second_average` | `SSZAngularMoments` | `∀ (M2 : ℝ), M2 = 1 / 3 → (1 + M2) / 2 = 2 / 3` | propext, Classical.choice, Quot.sound |
| `SSZPaper.Angular.projection_series_fourth_difference` | `SSZAngularMoments` | `1 / 5 - 1 / 9 = 4 / 45` | propext, Classical.choice, Quot.sound |
| `SSZPaper.Angular.radiation_boost` | `SSZAngularMoments` | `∀ (rho p gamma beta : ℝ), p = rho / 3 → gamma ^ 2 * beta * (rho + p) = 4 / 3 * gamma ^ 2 * beta * rho` | propext, Classical.choice, Quot.sound |
| `SSZPaper.Angular.radiation_enthalpy` | `SSZAngularMoments` | `∀ (rho p : ℝ), p = rho / 3 → rho + p = 4 * rho / 3` | propext, Classical.choice, Quot.sound |
| `SSZPaper.Angular.rawMoment._proof_1` | `SSZAngularMoments` | `(3 + 1).AtLeastTwo` | propext |
| `SSZPaper.Angular.rawMoment.eq_1` | `SSZAngularMoments` | `∀ (k : ℕ) (x y z : ℝ), SSZPaper.Angular.rawMoment k x y z = ((x + y + z) ^ k + (x - y - z) ^ k + (-x + y - z) ^ k + (-x - y + z) ^ k) / 4` | propext, Classical.choice, Quot.sound |
| `SSZPaper.Angular.raw_moment_four` | `SSZAngularMoments` | `∀ (x y z : ℝ), SSZPaper.Angular.rawMoment 4 x y z = 3 * (x ^ 2 + y ^ 2 + z ^ 2) ^ 2 - 2 * (x ^ 4 + y ^ 4 + z ^ 4)` | propext, Classical.choice, Quot.sound |
| `SSZPaper.Angular.raw_moment_four_lower` | `SSZAngularMoments` | `∀ (x y z : ℝ), x ^ 2 + y ^ 2 + z ^ 2 = 1 → 1 ≤ SSZPaper.Angular.rawMoment 4 x y z` | propext, Classical.choice, Quot.sound |
| `SSZPaper.Angular.raw_moment_four_upper` | `SSZAngularMoments` | `∀ (x y z : ℝ), x ^ 2 + y ^ 2 + z ^ 2 = 1 → SSZPaper.Angular.rawMoment 4 x y z ≤ 7 / 3` | propext, Classical.choice, Quot.sound |
| `SSZPaper.Angular.raw_moment_one` | `SSZAngularMoments` | `∀ (x y z : ℝ), SSZPaper.Angular.rawMoment 1 x y z = 0` | propext, Classical.choice, Quot.sound |
| `SSZPaper.Angular.raw_moment_three` | `SSZAngularMoments` | `∀ (x y z : ℝ), SSZPaper.Angular.rawMoment 3 x y z = 6 * x * y * z` | propext, Classical.choice, Quot.sound |
| `SSZPaper.Angular.raw_moment_two` | `SSZAngularMoments` | `∀ (x y z : ℝ), SSZPaper.Angular.rawMoment 2 x y z = x ^ 2 + y ^ 2 + z ^ 2` | propext, Classical.choice, Quot.sound |
| `SSZPaper.Angular.tetra_angle_from_row_orthogonality` | `SSZAngularMoments` | `∀ (d : ℝ), 1 + 3 * d = 0 → d = -1 / 3` | propext, Classical.choice, Quot.sound |
| `SSZPaper.Analytic.TwoSidedMorreyCubeBound._proof_1` | `SSZClosureLogic` | `(1 + 1).AtLeastTwo` | propext |
| `SSZPaper.Analytic.TwoSidedMorreyCubeBound._proof_2` | `SSZClosureLogic` | `MeasureTheory.OuterMeasureClass (MeasureTheory.Measure SSZPaper.Analytic.Space) SSZPaper.Analytic.Space` | propext, Classical.choice, Quot.sound |
| `SSZPaper.Analytic.cap_existence_from_compactness` | `SSZClosureLogic` | `∀ (p : SSZPaper.Analytic.Parameters), (∀ cap > 0, Nonempty (SSZPaper.Analytic.CapDomain p cap)) → (∀ cap > 0, ∀ Q > 0, ∃ u, SSZPaper.Analytic.capFunctional p cap Q u < p.m * Q) → SSZPaper.Analytic.CapCompactnessTarget p → SSZPaper.Analytic.CappedGravityExistenceTarget p` | propext, Classical.choice, Quot.sound |
| `SSZPaper.Analytic.flat_minimum_from_compactness` | `SSZClosureLogic` | `∀ (p : SSZPaper.Analytic.Parameters) (Q e : ℝ), 0 < Q → e < p.m * Q → SSZPaper.InfimumWitness (SSZPaper.Analytic.flatFunctional p Q) e → SSZPaper.Analytic.FlatCompactnessTarget p → ∃ f, SSZPaper.GlobalMinimum (SSZPaper.Analytic.flatFunctional p Q) f` | propext, Classical.choice, Quot.sound |
| `SSZPaper.Analytic.quartic_existence_from_compactness` | `SSZClosureLogic` | `∀ (p : SSZPaper.Analytic.Parameters), SSZPaper.Analytic.QuarticPositiveInfimumTarget p → (∀ Q > 0, ∃ u, SSZPaper.Analytic.quarticFunctional p Q u < p.m * Q) → SSZPaper.Analytic.QuarticCompactnessTarget p → SSZPaper.Analytic.QuarticSmallChargeTarget p` | propext, Classical.choice, Quot.sound |
| `SSZPaper.Analytic.two_sided_lapse_from_morrey` | `SSZClosureLogic` | `∀ (p : SSZPaper.Analytic.Parameters) (Q C : ℝ), 0 < C → SSZPaper.Analytic.TwoSidedMorreyCubeBound p Q C → ∀ (u : SSZPaper.Analytic.QuarticDomain p), SSZPaper.Analytic.quarticFunctional p Q u ≤ 1 / (8 * C) → ∀ᵐ (x : SSZPaper.Analytic.Space), 1 / 4 ≤ Real.exp ((↑u).2.y x) ∧ Real.exp ((↑u).2.y x) ≤ 9 / 4` | propext, Classical.choice, Quot.sound |
| `SSZPaper.clipped_cube_implies_two_sided_lapse` | `SSZClosureLogic` | `∀ (y : ℝ), \|min 1 (Real.exp (y / 2) - 1)\| ^ 3 ≤ 1 / 8 → 1 / 4 ≤ Real.exp y ∧ Real.exp y ≤ 9 / 4` | propext, Classical.choice, Quot.sound |
| `SSZPaper.clipped_exp_lapse_bounds` | `SSZClosureLogic` | `∀ (y : ℝ), \|min 1 (Real.exp (y / 2) - 1)\| ≤ 1 / 2 → 1 / 4 ≤ Real.exp y ∧ Real.exp y ≤ 9 / 4` | propext, Classical.choice, Quot.sound |
| `SSZPaper.minimizing_sequence_from_witness` | `SSZClosureLogic` | `∀ {X : Type u_1} (E : X → ℝ) (e : ℝ), SSZPaper.InfimumWitness E e → ∃ seq, SSZPaper.Analytic.MinimizingSequence E e seq` | propext, Classical.choice, Quot.sound |
| `SSZPaper.negative_linear_dominates` | `SSZClosureLogic` | `∀ (base a B R E : ℝ), 0 < R → B < a * R → E ≤ base - a / R + B / R ^ 2 → E < base` | propext, Classical.choice, Quot.sound |
| `SSZPaper.negative_linear_dominates._simp_1_1` | `SSZClosureLogic` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 2] [NeZero 2], (2 = 0) = False` | propext |
| `SSZPaper.negative_linear_dominates._simp_1_2` | `SSZClosureLogic` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 3] [NeZero 3], (3 = 0) = False` | propext |
| `SSZPaper.negative_linear_dominates._simp_1_3` | `SSZClosureLogic` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 4] [NeZero 4], (4 = 0) = False` | propext |
| `SSZPaper.negative_linear_dominates._simp_1_4` | `SSZClosureLogic` | `∀ {M₀ : Type u_1} [inst : Mul M₀] [inst_1 : Zero M₀] [NoZeroDivisors M₀] {a b : M₀}, a ≠ 0 → b ≠ 0 → (a * b = 0) = False` | propext |
| `SSZPaper.negative_linear_dominates._simp_1_5` | `SSZClosureLogic` | `∀ {M₀ : Type u_1} [inst : MonoidWithZero M₀] {a : M₀} [IsReduced M₀] (n : ℕ), a ≠ 0 → (a ^ n = 0) = False` | propext |
| `SSZPaper.negative_linear_dominates._simp_1_6` | `SSZClosureLogic` | `∀ {G₀ : Type u_3} [inst : GroupWithZero G₀] {a : G₀} (n : ℤ), a ≠ 0 → (a ^ n = 0) = False` | propext, Classical.choice, Quot.sound |
| `SSZPaper.negative_linear_dominates._simp_1_7` | `SSZClosureLogic` | `∀ {R : Type u_1} [inst : AddMonoidWithOne R] [CharZero R] (n : ℕ), (↑n + 1 = 0) = False` | propext |
| `SSZPaper.positive_binding_phase_boundary` | `SSZClosureLogic` | `∀ (e : ℝ → ℝ) (m qmin : ℝ), 0 < qmin → (∀ q > 0, e q ≤ m * q) → (∀ (q : ℝ), 0 < q → q ≤ qmin → m * q ≤ e q) → (∃ q > 0, e q < m * q) → (∀ (q r : ℝ), 0 < q → q ≤ r → e q < m * q → e r < m * r) → (∀ (q : ℝ), 0 < q → e q < m * q → ∃ r, 0 < r ∧ r < q ∧ e r < m * r) → ∃ qc ≥ qmin, (∀ (q : ℝ), 0 < q → q ≤ qc → e q = m * q) ∧ ∀ (q : ℝ), qc < q → e q < m * q` | propext, Classical.choice, Quot.sound |
| `SSZPaper.strict_subadditive_of_ratio` | `SSZClosureLogic` | `∀ (e : ℝ → ℝ) (q r : ℝ), 0 < q → 0 < r → e (q + r) / (q + r) < e q / q → e (q + r) / (q + r) < e r / r → e (q + r) < e q + e r` | propext, Classical.choice, Quot.sound |
| `SSZPaper.Critical.all_energy_ge_iff_upper_bound` | `SSZCriticalEndpoint` | `∀ {X : Type u_1} (J H : X → ℝ) (C s : ℝ), (∀ (x : X), 0 < J x) → 0 ≤ s → ((∀ (x : X), C ≤ SSZPaper.Plateau.energy J H s x) ↔ ∀ (x : X), SSZPaper.Critical.score J H C x ≤ s)` | propext, Classical.choice, Quot.sound |
| `SSZPaper.Critical.capacity_product_bound` | `SSZCriticalEndpoint` | `∀ (a b W : ℝ), 0 ≤ a → 0 ≤ b → a + b ≤ W → 4 * a * b ≤ W ^ 2` | propext, Classical.choice, Quot.sound |
| `SSZPaper.Critical.capacity_scale_minimum` | `SSZCriticalEndpoint` | `∀ (W a : ℝ), 0 ≤ W → 0 < a → 2 * W ≤ a * W + W / a` | propext, Classical.choice, Quot.sound |
| `SSZPaper.Critical.capacity_scale_minimum._simp_1_1` | `SSZCriticalEndpoint` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 2] [NeZero 2], (2 = 0) = False` | propext |
| `SSZPaper.Critical.capacity_scale_minimum._simp_1_2` | `SSZCriticalEndpoint` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 3] [NeZero 3], (3 = 0) = False` | propext |
| `SSZPaper.Critical.capacity_scale_minimum._simp_1_3` | `SSZCriticalEndpoint` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 4] [NeZero 4], (4 = 0) = False` | propext |
| `SSZPaper.Critical.capacity_scale_minimum._simp_1_4` | `SSZCriticalEndpoint` | `∀ {M₀ : Type u_1} [inst : Mul M₀] [inst_1 : Zero M₀] [NoZeroDivisors M₀] {a b : M₀}, a ≠ 0 → b ≠ 0 → (a * b = 0) = False` | propext |
| `SSZPaper.Critical.capacity_scale_minimum._simp_1_5` | `SSZCriticalEndpoint` | `∀ {M₀ : Type u_1} [inst : MonoidWithZero M₀] {a : M₀} [IsReduced M₀] (n : ℕ), a ≠ 0 → (a ^ n = 0) = False` | propext |
| `SSZPaper.Critical.capacity_scale_minimum._simp_1_6` | `SSZCriticalEndpoint` | `∀ {G₀ : Type u_3} [inst : GroupWithZero G₀] {a : G₀} (n : ℤ), a ≠ 0 → (a ^ n = 0) = False` | propext, Classical.choice, Quot.sound |
| `SSZPaper.Critical.capacity_scale_minimum._simp_1_7` | `SSZCriticalEndpoint` | `∀ {R : Type u_1} [inst : AddMonoidWithOne R] [CharZero R] (n : ℕ), (↑n + 1 = 0) = False` | propext |
| `SSZPaper.Critical.capacity_virial` | `SSZCriticalEndpoint` | `∀ (W2 W4 : ℝ), W2 - W4 = 0 → W2 = W4 ∧ W2 = (W2 + W4) / 2` | propext, Classical.choice, Quot.sound |
| `SSZPaper.Critical.concrete_endpoint_attainment` | `SSZCriticalEndpoint` | `∀ (p : SSZPaper.Analytic.Parameters) (C Q : ℝ) (u : SSZPaper.Analytic.QuarticDomain p), 0 < Q → (SSZPaper.Analytic.quarticFunctional p Q u = C ↔ SSZPaper.Critical.quarticScore p C u = Q ^ 2)` | propext, Classical.choice, Quot.sound |
| `SSZPaper.Critical.concrete_threshold_iff` | `SSZCriticalEndpoint` | `∀ (p : SSZPaper.Analytic.Parameters) (C Q : ℝ) (u : SSZPaper.Analytic.QuarticDomain p), C ≤ SSZPaper.Analytic.quarticFunctional p Q u ↔ SSZPaper.Critical.quarticScore p C u ≤ Q ^ 2` | propext, Classical.choice, Quot.sound |
| `SSZPaper.Critical.endpoint_attainment_iff_score` | `SSZCriticalEndpoint` | `∀ {X : Type u_1} (J H : X → ℝ) (C sStar : ℝ) (x : X), 0 < J x → 0 < sStar → (SSZPaper.Plateau.energy J H sStar x = C ↔ SSZPaper.Critical.score J H C x = sStar)` | propext, Classical.choice, Quot.sound |
| `SSZPaper.Critical.endpoint_minimum_iff_supremum` | `SSZCriticalEndpoint` | `∀ {X : Type u_1} (J H : X → ℝ) (C sStar : ℝ), (∀ (x : X), 0 < J x) → 0 < sStar → SSZPaper.InfimumWitness (SSZPaper.Plateau.energy J H sStar) C → ((∃ x, SSZPaper.GlobalMinimum (SSZPaper.Plateau.energy J H sStar) x) ↔ ∃ x, SSZPaper.Critical.score J H C x = sStar)` | propext, Classical.choice, Quot.sound |
| `SSZPaper.Critical.endpoint_secant_lower` | `SSZCriticalEndpoint` | `∀ {X : Type u_1} (J H : X → ℝ) (C s t e : ℝ) (x : X), 0 < J x → t < s → SSZPaper.Plateau.energy J H s x = C → SSZPaper.InfimumWitness (SSZPaper.Plateau.energy J H t) e → 1 / (4 * J x) ≤ (C - e) / (s - t)` | propext, Classical.choice, Quot.sound |
| `SSZPaper.Critical.energy_ge_iff_score_le` | `SSZCriticalEndpoint` | `∀ {X : Type u_1} (J H : X → ℝ) (C s : ℝ) (x : X), 0 < J x → 0 ≤ s → (C ≤ SSZPaper.Plateau.energy J H s x ↔ SSZPaper.Critical.score J H C x ≤ s)` | propext, Classical.choice, Quot.sound |
| `SSZPaper.Critical.exact_threshold_supremum` | `SSZCriticalEndpoint` | `∀ {X : Type u_1} (J H : X → ℝ) (C sStar : ℝ), (∀ (x : X), 0 < J x) → 0 < sStar → (∀ (x : X), C ≤ SSZPaper.Plateau.energy J H sStar x) → (∀ (t : ℝ), 0 ≤ t → t < sStar → ∃ x, SSZPaper.Plateau.energy J H t x < C) → SSZPaper.Critical.SupWitness (SSZPaper.Critical.score J H C) sStar` | propext, Classical.choice, Quot.sound |
| `SSZPaper.Critical.positive_slope_bounds_norm` | `SSZCriticalEndpoint` | `∀ (J L : ℝ), 0 < J → 0 < L → L ≤ 1 / (4 * J) → J ≤ 1 / (4 * L)` | propext, Classical.choice, Quot.sound |
| `SSZPaper.Critical.score._proof_1` | `SSZCriticalEndpoint` | `(3 + 1).AtLeastTwo` | propext |
| `SSZPaper.Critical.slope_implies_capacity_gap` | `SSZCriticalEndpoint` | `∀ (s L J K H W E : ℝ), 0 ≤ s → L ≤ 1 / (4 * J) → K = s / (4 * J) → W ≤ H → E = K + H → W ≤ E - s * L` | propext, Classical.choice, Quot.sound |
| `SSZPaper.DiamondV11.acoustic_nonnegative` | `SSZDiamondFeedback` | `∀ (W s : ℝ), s ≤ W → 0 ≤ W - s` | propext, Classical.choice, Quot.sound |
| `SSZPaper.DiamondV11.coefficient_exchange` | `SSZDiamondFeedback` | `∀ (M qdot qddot a u Vq : ℝ), M * qddot = a * u ^ 2 / 2 - Vq → M * qdot * qddot + Vq * qdot = a * qdot * u ^ 2 / 2` | propext, Classical.choice, Quot.sound |
| `SSZPaper.DiamondV11.cross_weight_witness` | `SSZDiamondFeedback` | `∀ (d : ℝ), (d - -d - -d + d) / 4 = d ∧ d + -d + -d + d = 0` | propext, Classical.choice, Quot.sound |
| `SSZPaper.DiamondV11.front_lower_square` | `SSZDiamondFeedback` | `∀ (p q s : ℝ), p ^ 2 + q ^ 2 + s ^ 2 = 1 → s ^ 2 ≤ 2 * p * q → 1 ≤ (p + q) ^ 2` | propext, Classical.choice, Quot.sound |
| `SSZPaper.DiamondV11.front_upper_square` | `SSZDiamondFeedback` | `∀ (p q s : ℝ), p ^ 2 + q ^ 2 + s ^ 2 = 1 → (p + q) ^ 2 ≤ 2` | propext, Classical.choice, Quot.sound |
| `SSZPaper.DiamondV11.haar_sixth_correction` | `SSZDiamondFeedback` | `1 / 840 - 4 / 315 / 12 = 1 / 7560` | propext, Classical.choice, Quot.sound |
| `SSZPaper.DiamondV11.isotropic_weighted_raw` | `SSZDiamondFeedback` | `∀ (b x y z : ℝ), b * ((x + y + z) ^ 2 + (x - y - z) ^ 2 + (-x + y - z) ^ 2 + (-x - y + z) ^ 2) / 4 = b * (x ^ 2 + y ^ 2 + z ^ 2)` | propext, Classical.choice, Quot.sound |
| `SSZPaper.DiamondV11.leading_dispersion_negative` | `SSZDiamondFeedback` | `∀ (r2 m4 : ℝ), r2 < 1 / 3 → 1 / 9 ≤ m4 → r2 / 12 - m4 / 4 < 0` | propext, Classical.choice, Quot.sound |
| `SSZPaper.DiamondV11.matter_exchange` | `SSZDiamondFeedback` | `∀ (a adot u udot f : ℝ), a * udot + adot * u = -f → adot * u ^ 2 / 2 + a * u * udot + f * u = -adot * u ^ 2 / 2` | propext, Classical.choice, Quot.sound |
| `SSZPaper.DiamondV11.optical_upper` | `SSZDiamondFeedback` | `∀ (W s : ℝ), s ≤ W → W + s ≤ 2 * W` | propext, Classical.choice, Quot.sound |
| `SSZPaper.DiamondV11.pair_variance_four` | `SSZDiamondFeedback` | `∀ (a b c d x y z t : ℝ), (a + b + c + d) * (a * x ^ 2 + b * y ^ 2 + c * z ^ 2 + d * t ^ 2) - (a * x + b * y + c * z + d * t) ^ 2 = a * b * (x - y) ^ 2 + a * c * (x - z) ^ 2 + a * d * (x - t) ^ 2 + b * c * (y - z) ^ 2 + b * d * (y - t) ^ 2 + c * d * (z - t) ^ 2` | propext, Classical.choice, Quot.sound |
| `SSZPaper.DiamondV11.plus_obstruction` | `SSZDiamondFeedback` | `∀ (x y : ℝ), x = y → x = -y → x = 0` | propext, Classical.choice, Quot.sound |
| `SSZPaper.DiamondV11.relaxation_quadratic` | `SSZDiamondFeedback` | `∀ (eps v w : ℝ), eps * v * (eps * w) = eps ^ 2 * v * w` | propext, Classical.choice, Quot.sound |
| `SSZPaper.DiamondV11.spectral_gap` | `SSZDiamondFeedback` | `∀ (W s : ℝ), W + s - (W - s) = 2 * s` | propext, Classical.choice, Quot.sound |
| `SSZPaper.DiamondV11.spectral_root_minus` | `SSZDiamondFeedback` | `∀ (W s : ℝ), (W - (W - s)) ^ 2 - s ^ 2 = 0` | propext, Classical.choice, Quot.sound |
| `SSZPaper.DiamondV11.spectral_root_plus` | `SSZDiamondFeedback` | `∀ (W s : ℝ), (W - (W + s)) ^ 2 - s ^ 2 = 0` | propext, Classical.choice, Quot.sound |
| `SSZPaper.DiamondV11.tetra_difference_center` | `SSZDiamondFeedback` | `∀ (p1 p2 p3 p4 : ℝ), p1 + p2 + p3 + p4 = 0 → p1 - p4 + (p2 - p4) + (p3 - p4) = -4 * p4` | propext, Classical.choice, Quot.sound |
| `SSZPaper.DiamondV11.tetra_difference_det_raw` | `SSZDiamondFeedback` | `2 * (0 * -2 - 2 * -2) - 2 * (2 * -2 - 0 * -2) + 0 * (2 * 2 - 0 * 0) = 16` | propext, Classical.choice, Quot.sound |
| `SSZPaper.DiamondV11.total_exchange_zero` | `SSZDiamondFeedback` | `∀ (A B em ec : ℝ), em = -A + B → ec = A - B → em + ec = 0` | propext, Classical.choice, Quot.sound |
| `SSZPaper.DiamondV11.weighted_diagonal_raw` | `SSZDiamondFeedback` | `∀ (a b c d : ℝ), (a * 1 ^ 2 + b * 1 ^ 2 + c * (-1) ^ 2 + d * (-1) ^ 2) / 4 = (a + b + c + d) / 4` | propext, Classical.choice, Quot.sound |
| `SSZPaper.lorentz_quadratic_normal_form` | `SSZDirectedGeometry` | `∀ (D c b1 b2 b3 s1 s2 s3 dt x1 x2 x3 : ℝ), D ≠ 0 → (D ^ 2 * (-(c * dt) ^ 2 + (s1 * (x1 - b1 * dt)) ^ 2 + (s2 * (x2 - b2 * dt)) ^ 2 + (s3 * (x3 - b3 * dt)) ^ 2) = 0 ↔ (c * dt) ^ 2 = (s1 * (x1 - b1 * dt)) ^ 2 + (s2 * (x2 - b2 * dt)) ^ 2 + (s3 * (x3 - b3 * dt)) ^ 2)` | propext, Classical.choice, Quot.sound |
| `SSZPaper.symmetricDet3._proof_1` | `SSZDirectedGeometry` | `(1 + 1).AtLeastTwo` | propext |
| `SSZPaper.symmetricDet3.eq_1` | `SSZDirectedGeometry` | `∀ (a b c d e f : ℝ), SSZPaper.symmetricDet3 a b c d e f = a * b * c + 2 * d * e * f - a * f ^ 2 - b * e ^ 2 - c * d ^ 2` | propext, Classical.choice, Quot.sound |
| `SSZPaper.tetraCovDetScaled.eq_1` | `SSZDirectedGeometry` | `∀ (x y z : ℝ), SSZPaper.tetraCovDetScaled x y z = SSZPaper.symmetricDet3 (1 - x ^ 2) (1 - y ^ 2) (1 - z ^ 2) (z - x * y) (y - x * z) (x - y * z)` | propext, Classical.choice, Quot.sound |
| `SSZPaper.tetra_covariance_determinant` | `SSZDirectedGeometry` | `∀ (w1 w2 w3 w4 : ℝ), w1 + w2 + w3 + w4 = 1 → SSZPaper.tetraCovDetScaled (SSZPaper.tetraX w1 w2 w3 w4) (SSZPaper.tetraY w1 w2 w3 w4) (SSZPaper.tetraZ w1 w2 w3 w4) = 256 * w1 * w2 * w3 * w4` | propext, Classical.choice, Quot.sound |
| `SSZPaper.tetra_covariance_determinant_normalized` | `SSZDirectedGeometry` | `∀ (w1 w2 w3 w4 : ℝ), w1 + w2 + w3 + w4 = 1 → SSZPaper.tetraCovDetScaled (SSZPaper.tetraX w1 w2 w3 w4) (SSZPaper.tetraY w1 w2 w3 w4) (SSZPaper.tetraZ w1 w2 w3 w4) / 27 = 256 / 27 * w1 * w2 * w3 * w4` | propext, Classical.choice, Quot.sound |
| `SSZPaper.tetra_covariance_positive_det` | `SSZDirectedGeometry` | `∀ (w1 w2 w3 w4 : ℝ), w1 + w2 + w3 + w4 = 1 → 0 < w1 → 0 < w2 → 0 < w3 → 0 < w4 → 0 < SSZPaper.tetraCovDetScaled (SSZPaper.tetraX w1 w2 w3 w4) (SSZPaper.tetraY w1 w2 w3 w4) (SSZPaper.tetraZ w1 w2 w3 w4)` | propext, Classical.choice, Quot.sound |
| `SSZPaper.tetra_front_exceeds_continuum` | `SSZDirectedGeometry` | `∀ (c t : ℝ), 0 < c → 0 < t → c * t < √3 * c * t` | propext, Classical.choice, Quot.sound |
| `SSZPaper.tetra_front_projection` | `SSZDirectedGeometry` | `∀ (c t : ℝ), 4 * (3 * c * t / (4 * √3)) = √3 * c * t` | propext, Classical.choice, Quot.sound |
| `SSZPaper.tetra_front_projection._simp_1_1` | `SSZDirectedGeometry` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 2] [NeZero 2], (2 = 0) = False` | propext |
| `SSZPaper.tetra_front_projection._simp_1_2` | `SSZDirectedGeometry` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 3] [NeZero 3], (3 = 0) = False` | propext |
| `SSZPaper.tetra_front_projection._simp_1_3` | `SSZDirectedGeometry` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 4] [NeZero 4], (4 = 0) = False` | propext |
| `SSZPaper.tetra_front_projection._simp_1_4` | `SSZDirectedGeometry` | `∀ {M₀ : Type u_1} [inst : Mul M₀] [inst_1 : Zero M₀] [NoZeroDivisors M₀] {a b : M₀}, a ≠ 0 → b ≠ 0 → (a * b = 0) = False` | propext |
| `SSZPaper.tetra_front_projection._simp_1_5` | `SSZDirectedGeometry` | `∀ {M₀ : Type u_1} [inst : MonoidWithZero M₀] {a : M₀} [IsReduced M₀] (n : ℕ), a ≠ 0 → (a ^ n = 0) = False` | propext |
| `SSZPaper.tetra_front_projection._simp_1_6` | `SSZDirectedGeometry` | `∀ {G₀ : Type u_3} [inst : GroupWithZero G₀] {a : G₀} (n : ℤ), a ≠ 0 → (a ^ n = 0) = False` | propext, Classical.choice, Quot.sound |
| `SSZPaper.tetra_front_projection._simp_1_7` | `SSZDirectedGeometry` | `∀ {R : Type u_1} [inst : AddMonoidWithOne R] [CharZero R] (n : ℕ), (↑n + 1 = 0) = False` | propext |
| `SSZPaper.tetra_isotropic_vacuum` | `SSZDirectedGeometry` | `SSZPaper.tetraCovDetScaled 0 0 0 / 27 = 1 / 27` | propext, Classical.choice, Quot.sound |
| `SSZPaper.tetra_weight_boundary` | `SSZDirectedGeometry` | `∀ (w1 w2 w3 w4 : ℝ), w1 + w2 + w3 + w4 = 1 → w1 * w2 * w3 * w4 = 0 → SSZPaper.tetraCovDetScaled (SSZPaper.tetraX w1 w2 w3 w4) (SSZPaper.tetraY w1 w2 w3 w4) (SSZPaper.tetraZ w1 w2 w3 w4) = 0` | propext, Classical.choice, Quot.sound |
| `SSZPaper.tetra_weight_reconstruction` | `SSZDirectedGeometry` | `∀ (w1 w2 w3 w4 x y z : ℝ), w1 + w2 + w3 + w4 = 1 → x = SSZPaper.tetraX w1 w2 w3 w4 → y = SSZPaper.tetraY w1 w2 w3 w4 → z = SSZPaper.tetraZ w1 w2 w3 w4 → w1 = (1 + x + y + z) / 4 ∧ w2 = (1 + x - y - z) / 4 ∧ w3 = (1 - x + y - z) / 4 ∧ w4 = (1 - x - y + z) / 4` | propext, Classical.choice, Quot.sound |
| `SSZPaper.variance_positive_semidefinite` | `SSZDirectedGeometry` | `∀ (w1 w2 w3 w4 x1 x2 x3 x4 b : ℝ), 0 ≤ w1 → 0 ≤ w2 → 0 ≤ w3 → 0 ≤ w4 → 0 ≤ w1 * (x1 - b) ^ 2 + w2 * (x2 - b) ^ 2 + w3 * (x3 - b) ^ 2 + w4 * (x4 - b) ^ 2` | propext, Classical.choice, Quot.sound |
| `SSZPaper.weighted_centering` | `SSZDirectedGeometry` | `∀ (w1 w2 w3 w4 x1 x2 x3 x4 b : ℝ), w1 + w2 + w3 + w4 = 1 → b = w1 * x1 + w2 * x2 + w3 * x3 + w4 * x4 → w1 * (x1 - b) ^ 2 + w2 * (x2 - b) ^ 2 + w3 * (x3 - b) ^ 2 + w4 * (x4 - b) ^ 2 = w1 * x1 ^ 2 + w2 * x2 ^ 2 + w3 * x3 ^ 2 + w4 * x4 ^ 2 - b ^ 2` | propext, Classical.choice, Quot.sound |
| `SSZPaper.extremal_autocorrelation` | `SSZDiscreteNoGo` | `∀ (a : ℤ → ℂ) (l r : ℤ), l ≤ r → (∀ (i : ℤ), i < l ∨ r < i → a i = 0) → ∑ i ∈ Finset.Icc l r, a (i + (r - l)) * star (a i) = a r * star (a l)` | propext, Classical.choice, Quot.sound |
| `SSZPaper.extremal_autocorrelation._proof_1_1` | `SSZDiscreteNoGo` | `∀ (l r i : ℤ), l < i → ¬r < i + (r - l) → False` | propext, Quot.sound |
| `SSZPaper.extremal_autocorrelation._proof_1_2` | `SSZDiscreteNoGo` | `∀ (l r : ℤ), ¬l + (r - l) = r → False` | propext, Quot.sound |
| `SSZPaper.scalar_finite_support_no_go` | `SSZDiscreteNoGo` | `∀ (a : ℤ → ℂ) (l r : ℤ), l ≤ r → a l ≠ 0 → a r ≠ 0 → (∀ (i : ℤ), i < l ∨ r < i → a i = 0) → (∀ (d : ℤ), d ≠ 0 → ∑ i ∈ Finset.Icc l r, a (i + d) * star (a i) = 0) → l = r` | propext, Classical.choice, Quot.sound |
| `SSZPaper.scalar_finite_support_no_go._proof_1_1` | `SSZDiscreteNoGo` | `∀ (l r : ℤ), ¬l = r → r - l = 0 → False` | propext, Quot.sound |
| `SSZPaper.second_order_double_root_minus` | `SSZDiscreteNoGo` | `∀ (A B : ℝ) (n : ℕ), (-1) ^ (n + 2) * (A + B * ↑(n + 2)) = -2 * ((-1) ^ (n + 1) * (A + B * ↑(n + 1))) - (-1) ^ n * (A + B * ↑n)` | propext, Classical.choice, Quot.sound |
| `SSZPaper.second_order_double_root_plus` | `SSZDiscreteNoGo` | `∀ (A B : ℝ) (n : ℕ), A + B * ↑(n + 2) = 2 * (A + B * ↑(n + 1)) - (A + B * ↑n)` | propext, Classical.choice, Quot.sound |
| `SSZPaper.second_order_endpoint_degenerate` | `SSZDiscreteNoGo` | `∀ (v : ℝ), SSZPaper.waveEnergy 1 v v = 0 ∧ SSZPaper.waveEnergy (-1) (-v) v = 0` | propext, Classical.choice, Quot.sound |
| `SSZPaper.second_order_energy_conserved` | `SSZDiscreteNoGo` | `∀ (a u v : ℝ), SSZPaper.waveEnergy a (2 * a * u - v) u = SSZPaper.waveEnergy a u v` | propext, Classical.choice, Quot.sound |
| `SSZPaper.second_order_energy_decomposition` | `SSZDiscreteNoGo` | `∀ (a u v : ℝ), SSZPaper.waveEnergy a u v = (u - a * v) ^ 2 + (1 - a ^ 2) * v ^ 2` | propext, Classical.choice, Quot.sound |
| `SSZPaper.second_order_energy_nonnegative` | `SSZDiscreteNoGo` | `∀ (a u v : ℝ), a ^ 2 ≤ 1 → 0 ≤ SSZPaper.waveEnergy a u v` | propext, Classical.choice, Quot.sound |
| `SSZPaper.waveEnergy._proof_1` | `SSZDiscreteNoGo` | `(1 + 1).AtLeastTwo` | propext |
| `SSZPaper.Analytic.LowEnergyLapse._proof_1` | `SSZEnergyBridges` | `(3 + 1).AtLeastTwo` | propext |
| `SSZPaper.Analytic.LowEnergyLapse._proof_2` | `SSZEnergyBridges` | `MeasureTheory.OuterMeasureClass (MeasureTheory.Measure SSZPaper.Analytic.Space) SSZPaper.Analytic.Space` | propext, Classical.choice, Quot.sound |
| `SSZPaper.Analytic.SegmentProfile.mk.congr_simp` | `SSZEnergyBridges` | `∀ (y y_1 : SSZPaper.Analytic.Space → ℝ) (e_y : y = y_1) (grad grad_1 : Fin 3 → SSZPaper.Analytic.Space → ℝ) (e_grad : grad = grad_1) (yL6 : MeasureTheory.MemLp y 6 MeasureTheory.volume) (gradL2 : ∀ (i : Fin 3), MeasureTheory.MemLp (grad i) 2 MeasureTheory.volume) (weak : SSZPaper.Analytic.WeakGradient y grad), { y := y, grad := grad, yL6 := yL6, gradL2 := gradL2, weak := weak } = { y := y_1, grad := grad_1, yL6 := ⋯, gradL2 := ⋯, weak := ⋯ }` | propext, Classical.choice, Quot.sound |
| `SSZPaper.Analytic.W2.eq_1` | `SSZEnergyBridges` | `∀ (p : SSZPaper.Analytic.Parameters) (y : SSZPaper.Analytic.SegmentProfile), SSZPaper.Analytic.W2 p y = (∫ (x : SSZPaper.Analytic.Space), SSZPaper.Analytic.fieldGradientSq y x) / (8 * Real.pi * p.G)` | propext, Classical.choice, Quot.sound |
| `SSZPaper.Analytic.W2_nonnegative` | `SSZEnergyBridges` | `∀ (p : SSZPaper.Analytic.Parameters) (y : SSZPaper.Analytic.SegmentProfile), 0 ≤ SSZPaper.Analytic.W2 p y` | propext, Classical.choice, Quot.sound |
| `SSZPaper.Analytic.W4.eq_1` | `SSZEnergyBridges` | `∀ (p : SSZPaper.Analytic.Parameters) (y : SSZPaper.Analytic.SegmentProfile), SSZPaper.Analytic.W4 p y = p.ell ^ 2 / (8 * Real.pi * p.G) * ∫ (x : SSZPaper.Analytic.Space), Real.exp (2 * y.y x) * SSZPaper.Analytic.fieldGradientSq y x ^ 2` | propext, Classical.choice, Quot.sound |
| `SSZPaper.Analytic.W4_nonnegative` | `SSZEnergyBridges` | `∀ (p : SSZPaper.Analytic.Parameters) (y : SSZPaper.Analytic.SegmentProfile), 0 ≤ SSZPaper.Analytic.W4 p y` | propext, Classical.choice, Quot.sound |
| `SSZPaper.Analytic.capped_functional_lower` | `SSZEnergyBridges` | `∀ (p : SSZPaper.Analytic.Parameters) (cap Q : ℝ) (u : SSZPaper.Analytic.CapDomain p cap), SSZPaper.Analytic.mstar p * Real.exp (-cap) * Q + SSZPaper.Analytic.matterT (↑u).1 + SSZPaper.Analytic.W2 p (↑u).2 ≤ SSZPaper.Analytic.capFunctional p cap Q u` | propext, Classical.choice, Quot.sound |
| `SSZPaper.Analytic.capped_functional_positive` | `SSZEnergyBridges` | `∀ (p : SSZPaper.Analytic.Parameters) (cap Q : ℝ), 0 < Q → ∀ (u : SSZPaper.Analytic.CapDomain p cap), 0 < SSZPaper.Analytic.capFunctional p cap Q u` | propext, Classical.choice, Quot.sound |
| `SSZPaper.Analytic.capped_infimum_le_flat` | `SSZEnergyBridges` | `∀ (p : SSZPaper.Analytic.Parameters) (cap Q eC eF : ℝ), 0 ≤ cap → SSZPaper.InfimumWitness (SSZPaper.Analytic.capFunctional p cap Q) eC → SSZPaper.InfimumWitness (SSZPaper.Analytic.flatFunctional p Q) eF → eC ≤ eF` | propext, Classical.choice, Quot.sound |
| `SSZPaper.Analytic.capped_infimum_lower` | `SSZEnergyBridges` | `∀ (p : SSZPaper.Analytic.Parameters) (cap Q : ℝ), Nonempty (SSZPaper.Analytic.CapDomain p cap) → ∃ e ≥ SSZPaper.Analytic.mstar p * Real.exp (-cap) * Q, SSZPaper.InfimumWitness (SSZPaper.Analytic.capFunctional p cap Q) e` | propext, Classical.choice, Quot.sound |
| `SSZPaper.Analytic.collapse_target_from_profiles` | `SSZEnergyBridges` | `∀ (p : SSZPaper.Analytic.Parameters), (∀ Q > 0, ∀ eps > 0, ∃ u, SSZPaper.Analytic.gravityFunctional p Q u < eps) → SSZPaper.Analytic.UnboundedGravityCollapseTarget p` | propext, Classical.choice, Quot.sound |
| `SSZPaper.Analytic.collapse_target_from_sequence` | `SSZEnergyBridges` | `∀ (p : SSZPaper.Analytic.Parameters) (seq : ℝ → ℕ → SSZPaper.Analytic.GravityDomain p), (∀ Q > 0, Filter.Tendsto (fun n => SSZPaper.Analytic.gravityFunctional p Q (seq Q n)) Filter.atTop (nhds 0)) → SSZPaper.Analytic.UnboundedGravityCollapseTarget p` | propext, Classical.choice, Quot.sound |
| `SSZPaper.Analytic.concrete_potential_lower` | `SSZEnergyBridges` | `∀ (p : SSZPaper.Analytic.Parameters) (u : ℝ), 0 ≤ u → SSZPaper.Analytic.mstar p ^ 2 * u ≤ SSZPaper.Analytic.potential p u` | propext, Classical.choice, Quot.sound |
| `SSZPaper.Analytic.concrete_potential_nonnegative` | `SSZEnergyBridges` | `∀ (p : SSZPaper.Analytic.Parameters) (u : ℝ), 0 ≤ u → 0 ≤ SSZPaper.Analytic.potential p u` | propext, Classical.choice, Quot.sound |
| `SSZPaper.Analytic.concrete_potential_upper` | `SSZEnergyBridges` | `∀ (p : SSZPaper.Analytic.Parameters) (u : ℝ), 0 ≤ u → SSZPaper.Analytic.potential p u ≤ p.m ^ 2 * u` | propext, Classical.choice, Quot.sound |
| `SSZPaper.Analytic.density_nonnegative` | `SSZEnergyBridges` | `∀ (f : SSZPaper.Analytic.MatterProfile) (x : SSZPaper.Analytic.Space), 0 ≤ SSZPaper.Analytic.density f x` | propext, Classical.choice, Quot.sound |
| `SSZPaper.Analytic.fieldGradientSq.eq_1` | `SSZEnergyBridges` | `∀ (y : SSZPaper.Analytic.SegmentProfile) (x : SSZPaper.Analytic.Space), SSZPaper.Analytic.fieldGradientSq y x = ∑ i, y.grad i x ^ 2` | propext, Classical.choice, Quot.sound |
| `SSZPaper.Analytic.fieldGradient_nonnegative` | `SSZEnergyBridges` | `∀ (y : SSZPaper.Analytic.SegmentProfile) (x : SSZPaper.Analytic.Space), 0 ≤ SSZPaper.Analytic.fieldGradientSq y x` | propext, Classical.choice, Quot.sound |
| `SSZPaper.Analytic.flatEnergy.eq_1` | `SSZEnergyBridges` | `∀ (p : SSZPaper.Analytic.Parameters) (Q : ℝ) (f : SSZPaper.Analytic.MatterProfile), SSZPaper.Analytic.flatEnergy p Q f = Q ^ 2 / (4 * SSZPaper.Analytic.normSq f) + SSZPaper.Analytic.matterT f + SSZPaper.Analytic.matterV p f` | propext, Classical.choice, Quot.sound |
| `SSZPaper.Analytic.flatToCap._proof_1` | `SSZEnergyBridges` | `∀ (p : SSZPaper.Analytic.Parameters) (cap : ℝ), 0 ≤ cap → ∀ (f : SSZPaper.Analytic.FlatDomain p), SSZPaper.Analytic.GravityAdmissible p (↑f, SSZPaper.Analytic.vacuum).1 (↑f, SSZPaper.Analytic.vacuum).2 ∧ ∀ᵐ (x : SSZPaper.Analytic.Space), -cap ≤ (↑f, SSZPaper.Analytic.vacuum).2.y x ∧ (↑f, SSZPaper.Analytic.vacuum).2.y x ≤ 0` | propext, Classical.choice, Quot.sound |
| `SSZPaper.Analytic.flatToCap_energy` | `SSZEnergyBridges` | `∀ (p : SSZPaper.Analytic.Parameters) (cap Q : ℝ) (hc : 0 ≤ cap) (f : SSZPaper.Analytic.FlatDomain p), SSZPaper.Analytic.capFunctional p cap Q (SSZPaper.Analytic.flatToCap p cap hc f) = SSZPaper.Analytic.flatFunctional p Q f` | propext, Classical.choice, Quot.sound |
| `SSZPaper.Analytic.flatToQuartic._proof_1` | `SSZEnergyBridges` | `∀ (p : SSZPaper.Analytic.Parameters) (f : SSZPaper.Analytic.FlatDomain p), SSZPaper.Analytic.GravityAdmissible p (↑f, SSZPaper.Analytic.vacuum).1 (↑f, SSZPaper.Analytic.vacuum).2 ∧ MeasureTheory.Integrable (fun x => Real.exp (2 * (↑f, SSZPaper.Analytic.vacuum).2.y x) * SSZPaper.Analytic.fieldGradientSq (↑f, SSZPaper.Analytic.vacuum).2 x ^ 2) MeasureTheory.volume` | propext, Classical.choice, Quot.sound |
| `SSZPaper.Analytic.flatToQuartic_energy` | `SSZEnergyBridges` | `∀ (p : SSZPaper.Analytic.Parameters) (Q : ℝ) (f : SSZPaper.Analytic.FlatDomain p), SSZPaper.Analytic.quarticFunctional p Q (SSZPaper.Analytic.flatToQuartic p f) = SSZPaper.Analytic.flatFunctional p Q f` | propext, Classical.choice, Quot.sound |
| `SSZPaper.Analytic.flat_functional_coercive` | `SSZEnergyBridges` | `∀ (p : SSZPaper.Analytic.Parameters) (Q : ℝ) (f : SSZPaper.Analytic.FlatDomain p), SSZPaper.Analytic.mstar p * Q + SSZPaper.Analytic.matterT ↑f ≤ SSZPaper.Analytic.flatFunctional p Q f` | propext, Classical.choice, Quot.sound |
| `SSZPaper.Analytic.flat_infimum_lower` | `SSZEnergyBridges` | `∀ (p : SSZPaper.Analytic.Parameters) (Q : ℝ), Nonempty (SSZPaper.Analytic.FlatDomain p) → ∃ e ≥ SSZPaper.Analytic.mstar p * Q, SSZPaper.InfimumWitness (SSZPaper.Analytic.flatFunctional p Q) e` | propext, Classical.choice, Quot.sound |
| `SSZPaper.Analytic.flat_integrated_lower` | `SSZEnergyBridges` | `∀ (p : SSZPaper.Analytic.Parameters) (f : SSZPaper.Analytic.MatterProfile), SSZPaper.Analytic.FlatAdmissible p f → SSZPaper.Analytic.mstar p ^ 2 * SSZPaper.Analytic.normSq f ≤ SSZPaper.Analytic.matterV p f` | propext, Classical.choice, Quot.sound |
| `SSZPaper.Analytic.flat_integrated_upper` | `SSZEnergyBridges` | `∀ (p : SSZPaper.Analytic.Parameters) (f : SSZPaper.Analytic.MatterProfile), SSZPaper.Analytic.FlatAdmissible p f → SSZPaper.Analytic.matterV p f ≤ p.m ^ 2 * SSZPaper.Analytic.normSq f` | propext, Classical.choice, Quot.sound |
| `SSZPaper.Analytic.gravityEnergy.eq_1` | `SSZEnergyBridges` | `∀ (p : SSZPaper.Analytic.Parameters) (Q : ℝ) (f : SSZPaper.Analytic.MatterProfile) (y : SSZPaper.Analytic.SegmentProfile), SSZPaper.Analytic.gravityEnergy p Q f y = Q ^ 2 / (4 * SSZPaper.Analytic.weightedNorm f y) + SSZPaper.Analytic.matterT f + SSZPaper.Analytic.weightedV p f y + SSZPaper.Analytic.W2 p y` | propext, Classical.choice, Quot.sound |
| `SSZPaper.Analytic.gravity_energy_lower_of_lapse` | `SSZEnergyBridges` | `∀ (p : SSZPaper.Analytic.Parameters) (d Q : ℝ) (f : SSZPaper.Analytic.MatterProfile) (y : SSZPaper.Analytic.SegmentProfile), SSZPaper.Analytic.GravityAdmissible p f y → 0 < d → (∀ᵐ (x : SSZPaper.Analytic.Space), d ≤ Real.exp (y.y x)) → SSZPaper.Analytic.mstar p * d * Q + SSZPaper.Analytic.matterT f + SSZPaper.Analytic.W2 p y ≤ SSZPaper.Analytic.gravityEnergy p Q f y` | propext, Classical.choice, Quot.sound |
| `SSZPaper.Analytic.gravity_energy_strict_positive` | `SSZEnergyBridges` | `∀ (p : SSZPaper.Analytic.Parameters) (Q : ℝ), 0 < Q → ∀ (f : SSZPaper.Analytic.MatterProfile) (y : SSZPaper.Analytic.SegmentProfile), SSZPaper.Analytic.GravityAdmissible p f y → 0 < SSZPaper.Analytic.gravityEnergy p Q f y` | propext, Classical.choice, Quot.sound |
| `SSZPaper.Analytic.infimum_witness_from_lower_bound` | `SSZEnergyBridges` | `∀ {X : Type u_1} (E : X → ℝ), Nonempty X → ∀ (a : ℝ), (∀ (x : X), a ≤ E x) → ∃ e ≥ a, SSZPaper.InfimumWitness E e` | propext, Classical.choice, Quot.sound |
| `SSZPaper.Analytic.lapse_from_cube_bound` | `SSZEnergyBridges` | `∀ (y : ℝ), max 0 (1 - Real.exp (y / 2)) ^ 3 ≤ 1 / 8 → 1 / 4 ≤ Real.exp y` | propext, Classical.choice, Quot.sound |
| `SSZPaper.Analytic.matterT_nonnegative` | `SSZEnergyBridges` | `∀ (f : SSZPaper.Analytic.MatterProfile), 0 ≤ SSZPaper.Analytic.matterT f` | propext, Classical.choice, Quot.sound |
| `SSZPaper.Analytic.matterV.eq_1` | `SSZEnergyBridges` | `∀ (p : SSZPaper.Analytic.Parameters) (f : SSZPaper.Analytic.MatterProfile), SSZPaper.Analytic.matterV p f = ∫ (x : SSZPaper.Analytic.Space), SSZPaper.Analytic.potential p (SSZPaper.Analytic.density f x)` | propext, Classical.choice, Quot.sound |
| `SSZPaper.Analytic.morrey_cube_yields_lapse` | `SSZEnergyBridges` | `∀ (p : SSZPaper.Analytic.Parameters) (Q C : ℝ), 0 < C → SSZPaper.Analytic.MorreyCubeBound p Q C → SSZPaper.Analytic.LowEnergyLapse p Q (1 / (8 * C))` | propext, Classical.choice, Quot.sound |
| `SSZPaper.Analytic.mstar_positive` | `SSZEnergyBridges` | `∀ (p : SSZPaper.Analytic.Parameters), 0 < SSZPaper.Analytic.mstar p` | propext, Classical.choice, Quot.sound |
| `SSZPaper.Analytic.mstar_square` | `SSZEnergyBridges` | `∀ (p : SSZPaper.Analytic.Parameters), SSZPaper.Analytic.mstar p ^ 2 = p.m ^ 2 - p.lam` | propext, Classical.choice, Quot.sound |
| `SSZPaper.Analytic.normSq.eq_1` | `SSZEnergyBridges` | `∀ (f : SSZPaper.Analytic.MatterProfile), SSZPaper.Analytic.normSq f = ∫ (x : SSZPaper.Analytic.Space), SSZPaper.Analytic.density f x` | propext, Classical.choice, Quot.sound |
| `SSZPaper.Analytic.quarticEnergy.eq_1` | `SSZEnergyBridges` | `∀ (p : SSZPaper.Analytic.Parameters) (Q : ℝ) (f : SSZPaper.Analytic.MatterProfile) (y : SSZPaper.Analytic.SegmentProfile), SSZPaper.Analytic.quarticEnergy p Q f y = SSZPaper.Analytic.gravityEnergy p Q f y + SSZPaper.Analytic.W4 p y` | propext, Classical.choice, Quot.sound |
| `SSZPaper.Analytic.quartic_functional_gap` | `SSZEnergyBridges` | `∀ (p : SSZPaper.Analytic.Parameters) (Q E0 : ℝ), SSZPaper.Analytic.LowEnergyLapse p Q E0 → ∀ (u : SSZPaper.Analytic.QuarticDomain p), min E0 (SSZPaper.Analytic.mstar p * Q / 4) ≤ SSZPaper.Analytic.quarticFunctional p Q u` | propext, Classical.choice, Quot.sound |
| `SSZPaper.Analytic.quartic_functional_positive_bound` | `SSZEnergyBridges` | `∀ (p : SSZPaper.Analytic.Parameters) (Q E0 : ℝ), 0 < Q → 0 < E0 → SSZPaper.Analytic.LowEnergyLapse p Q E0 → ∃ a > 0, ∀ (u : SSZPaper.Analytic.QuarticDomain p), a ≤ SSZPaper.Analytic.quarticFunctional p Q u` | propext, Classical.choice, Quot.sound |
| `SSZPaper.Analytic.quartic_infimum_le_flat` | `SSZEnergyBridges` | `∀ (p : SSZPaper.Analytic.Parameters) (Q eR eF : ℝ), SSZPaper.InfimumWitness (SSZPaper.Analytic.quarticFunctional p Q) eR → SSZPaper.InfimumWitness (SSZPaper.Analytic.flatFunctional p Q) eF → eR ≤ eF` | propext, Classical.choice, Quot.sound |
| `SSZPaper.Analytic.quartic_positive_infimum_from_lapse` | `SSZEnergyBridges` | `∀ (p : SSZPaper.Analytic.Parameters), Nonempty (SSZPaper.Analytic.QuarticDomain p) → (∀ Q > 0, ∃ E0 > 0, SSZPaper.Analytic.LowEnergyLapse p Q E0) → SSZPaper.Analytic.QuarticPositiveInfimumTarget p` | propext, Classical.choice, Quot.sound |
| `SSZPaper.Analytic.quartic_positive_infimum_from_morrey` | `SSZEnergyBridges` | `∀ (p : SSZPaper.Analytic.Parameters), Nonempty (SSZPaper.Analytic.QuarticDomain p) → (∀ Q > 0, ∃ C > 0, SSZPaper.Analytic.MorreyCubeBound p Q C) → SSZPaper.Analytic.QuarticPositiveInfimumTarget p` | propext, Classical.choice, Quot.sound |
| `SSZPaper.Analytic.vacuum._proof_1` | `SSZEnergyBridges` | `(5 + 1).AtLeastTwo` | propext |
| `SSZPaper.Analytic.vacuum._proof_2` | `SSZEnergyBridges` | `MeasureTheory.MemLp (fun x => 0) 6 MeasureTheory.volume` | propext, Classical.choice, Quot.sound |
| `SSZPaper.Analytic.vacuum._proof_3` | `SSZEnergyBridges` | `(1 + 1).AtLeastTwo` | propext |
| `SSZPaper.Analytic.vacuum._proof_4` | `SSZEnergyBridges` | `∀ (i : Fin 3), MeasureTheory.MemLp (fun x => 0) 2 MeasureTheory.volume` | propext, Classical.choice, Quot.sound |
| `SSZPaper.Analytic.vacuum._proof_5` | `SSZEnergyBridges` | `∀ (i : Fin 3) (test : SSZPaper.Analytic.Space → ℝ), ContDiff ℝ ⊤ test → HasCompactSupport test → ∫ (x : SSZPaper.Analytic.Space), 0 * (fderiv ℝ test x) (Pi.single i 1) = -∫ (x : SSZPaper.Analytic.Space), 0 * test x` | propext, Classical.choice, Quot.sound |
| `SSZPaper.Analytic.vacuum.eq_1` | `SSZEnergyBridges` | `SSZPaper.Analytic.vacuum = { y := fun x => 0, grad := fun x x_1 => 0, yL6 := SSZPaper.Analytic.vacuum._proof_2, gradL2 := SSZPaper.Analytic.vacuum._proof_4, weak := SSZPaper.Analytic.vacuum._proof_5 }` | propext, Classical.choice, Quot.sound |
| `SSZPaper.Analytic.vacuum_field_energy` | `SSZEnergyBridges` | `∀ (p : SSZPaper.Analytic.Parameters), SSZPaper.Analytic.W2 p SSZPaper.Analytic.vacuum = 0 ∧ SSZPaper.Analytic.W4 p SSZPaper.Analytic.vacuum = 0` | propext, Classical.choice, Quot.sound |
| `SSZPaper.Analytic.vacuum_gravity_admissible` | `SSZEnergyBridges` | `∀ (p : SSZPaper.Analytic.Parameters) (f : SSZPaper.Analytic.FlatDomain p), SSZPaper.Analytic.GravityAdmissible p (↑f) SSZPaper.Analytic.vacuum` | propext, Classical.choice, Quot.sound |
| `SSZPaper.Analytic.vacuum_weighted_norm` | `SSZEnergyBridges` | `∀ (f : SSZPaper.Analytic.MatterProfile), SSZPaper.Analytic.weightedNorm f SSZPaper.Analytic.vacuum = SSZPaper.Analytic.normSq f` | propext, Classical.choice, Quot.sound |
| `SSZPaper.Analytic.vacuum_weighted_potential` | `SSZEnergyBridges` | `∀ (p : SSZPaper.Analytic.Parameters) (f : SSZPaper.Analytic.MatterProfile), SSZPaper.Analytic.weightedV p f SSZPaper.Analytic.vacuum = SSZPaper.Analytic.matterV p f` | propext, Classical.choice, Quot.sound |
| `SSZPaper.Analytic.weightedNorm.eq_1` | `SSZEnergyBridges` | `∀ (f : SSZPaper.Analytic.MatterProfile) (y : SSZPaper.Analytic.SegmentProfile), SSZPaper.Analytic.weightedNorm f y = ∫ (x : SSZPaper.Analytic.Space), Real.exp (-4 * y.y x) * SSZPaper.Analytic.density f x` | propext, Classical.choice, Quot.sound |
| `SSZPaper.Analytic.weightedV.eq_1` | `SSZEnergyBridges` | `∀ (p : SSZPaper.Analytic.Parameters) (f : SSZPaper.Analytic.MatterProfile) (y : SSZPaper.Analytic.SegmentProfile), SSZPaper.Analytic.weightedV p f y = ∫ (x : SSZPaper.Analytic.Space), Real.exp (-2 * y.y x) * SSZPaper.Analytic.potential p (SSZPaper.Analytic.density f x)` | propext, Classical.choice, Quot.sound |
| `SSZPaper.Analytic.weightedV_nonnegative` | `SSZEnergyBridges` | `∀ (p : SSZPaper.Analytic.Parameters) (f : SSZPaper.Analytic.MatterProfile) (y : SSZPaper.Analytic.SegmentProfile), 0 ≤ SSZPaper.Analytic.weightedV p f y` | propext, Classical.choice, Quot.sound |
| `SSZPaper.Analytic.weighted_integrand_lower` | `SSZEnergyBridges` | `∀ (p : SSZPaper.Analytic.Parameters) (d : ℝ) (f : SSZPaper.Analytic.MatterProfile) (y : SSZPaper.Analytic.SegmentProfile) (x : SSZPaper.Analytic.Space), 0 < d → d ≤ Real.exp (y.y x) → (SSZPaper.Analytic.mstar p * d) ^ 2 * (Real.exp (-4 * y.y x) * SSZPaper.Analytic.density f x) ≤ Real.exp (-2 * y.y x) * SSZPaper.Analytic.potential p (SSZPaper.Analytic.density f x)` | propext, Classical.choice, Quot.sound |
| `SSZPaper.Analytic.weighted_integrand_nonnegative` | `SSZEnergyBridges` | `∀ (p : SSZPaper.Analytic.Parameters) (f : SSZPaper.Analytic.MatterProfile) (y : SSZPaper.Analytic.SegmentProfile) (x : SSZPaper.Analytic.Space), 0 ≤ Real.exp (-2 * y.y x) * SSZPaper.Analytic.potential p (SSZPaper.Analytic.density f x)` | propext, Classical.choice, Quot.sound |
| `SSZPaper.Analytic.weighted_integrated_lower` | `SSZEnergyBridges` | `∀ (p : SSZPaper.Analytic.Parameters) (d : ℝ) (f : SSZPaper.Analytic.MatterProfile) (y : SSZPaper.Analytic.SegmentProfile), SSZPaper.Analytic.GravityAdmissible p f y → 0 < d → (∀ᵐ (x : SSZPaper.Analytic.Space), d ≤ Real.exp (y.y x)) → (SSZPaper.Analytic.mstar p * d) ^ 2 * SSZPaper.Analytic.weightedNorm f y ≤ SSZPaper.Analytic.weightedV p f y` | propext, Classical.choice, Quot.sound |
| `SSZPaper.bounded_variation_mass_defect` | `SSZGravityIdentities` | `∀ (K T V W M E R : ℝ), E = K + T + V + W → -3 * K + T + 3 * V + W = 0 → M = 4 * K - 2 * V - R → M - E = -R` | propext, Classical.choice, Quot.sound |
| `SSZPaper.canonical_mass_ppn_conflict` | `SSZGravityIdentities` | `∀ (W nu M E gamma : ℝ), 0 < W → M - E = (1 - nu) * W → gamma = -nu → ¬(M = E ∧ gamma = 1)` | propext, Classical.choice, Quot.sound |
| `SSZPaper.deflection_second_order_difference` | `SSZGravityIdentities` | `∀ (eps : ℝ), 4 * eps + 4 * Real.pi * eps ^ 2 - (4 * eps + 15 * Real.pi / 4 * eps ^ 2) = Real.pi / 4 * eps ^ 2` | propext, Classical.choice, Quot.sound |
| `SSZPaper.exponential_optical_factor` | `SSZGravityIdentities` | `∀ (y : ℝ), Real.exp (-2 * y) = Real.exp (-y) ^ 2` | propext, Classical.choice, Quot.sound |
| `SSZPaper.exponential_static_mass` | `SSZGravityIdentities` | `∀ (K T V W M E : ℝ), E = K + T + V + W → -3 * K + T + 3 * V + W = 0 → M = 4 * K - 2 * V → M = E` | propext, Classical.choice, Quot.sound |
| `SSZPaper.general_static_mass_difference` | `SSZGravityIdentities` | `∀ (K T V W nu J M E : ℝ), E = K + T + V + W → -3 * K + T + 3 * V + W = 0 → M = 2 * W + (1 - 3 * nu) * K + (1 + nu) * T + (1 + 3 * nu) * V + J → M - E = (1 - nu) * W + J` | propext, Classical.choice, Quot.sound |
| `SSZPaper.mass_matching_weighted` | `SSZGravityIdentities` | `∀ (W nu M E J : ℝ), M - E = (1 - nu) * W + J → J = (nu - 1) * W → M = E` | propext, Classical.choice, Quot.sound |
| `SSZPaper.minimal_scalar_reciprocal_obstruction` | `SSZGravityIdentities` | `∀ (r G B A omega f fp : ℝ), 0 < r → 0 < G → 0 < B → 0 < A → omega ≠ 0 → f ≠ 0 → 16 * Real.pi * G * r * (B * omega ^ 2 * f ^ 2 / A + fp ^ 2) > 0` | propext, Classical.choice, Quot.sound |
| `SSZPaper.optical_lapse_factor` | `SSZGravityIdentities` | `∀ (chi : ℝ), chi ≠ 0 → 1 / chi / chi = 1 / chi ^ 2` | propext, Classical.choice, Quot.sound |
| `SSZPaper.ppn_optical_second_order_difference` | `SSZGravityIdentities` | `∀ (u : ℝ), 1 + 2 * u + 2 * u ^ 2 - (1 + 2 * u + 7 / 4 * u ^ 2) = u ^ 2 / 4` | propext, Classical.choice, Quot.sound |
| `SSZPaper.quartic_static_mass` | `SSZGravityIdentities` | `∀ (K T V W2 W4 M E : ℝ), E = K + T + V + W2 + W4 → -3 * K + T + 3 * V + W2 - W4 = 0 → M = 4 * K - 2 * V + 2 * W4 → M = E` | propext, Classical.choice, Quot.sound |
| `SSZPaper.stationary_trace_mass` | `SSZGravityIdentities` | `∀ (K T V E : ℝ), E = K + T + V → -3 * K + T + 3 * V = 0 → -(2 * K - 2 * T - 4 * V) = E` | propext, Classical.choice, Quot.sound |
| `SSZPaper.unweighted_quartic_mass_defect` | `SSZGravityIdentities` | `∀ (K T V W2 W4 M E : ℝ), E = K + T + V + W2 + W4 → -3 * K + T + 3 * V + W2 - W4 = 0 → M = 4 * K - 2 * V → M - E = -2 * W4` | propext, Classical.choice, Quot.sound |
| `SSZPaper.direct_segment_factor_square` | `SSZInverseSagnac` | `∀ (p m : ℝ), 0 < p → 0 < m → ((p + m) / (2 * √(p * m))) ^ 2 * (1 - SSZPaper.observedBeta p m ^ 2) = 1` | propext, Classical.choice, Quot.sound |
| `SSZPaper.inverse_lapse` | `SSZInverseSagnac` | `∀ (A D b : ℝ), 1 - b ^ 2 ≠ 0 → D ^ 2 = A * (1 - b ^ 2) → D ^ 2 / (1 - b ^ 2) = A` | propext, Classical.choice, Quot.sound |
| `SSZPaper.metric_sagnac_asymmetry` | `SSZInverseSagnac` | `∀ (D b w : ℝ), D ≠ 0 → b ≠ 0 → b - w ≠ 0 → b + w ≠ 0 → (D / (b - w) - D / (b + w)) / (D / (b - w) + D / (b + w)) = w / b` | propext, Classical.choice, Quot.sound |
| `SSZPaper.metric_sagnac_asymmetry._simp_1_1` | `SSZInverseSagnac` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 2] [NeZero 2], (2 = 0) = False` | propext |
| `SSZPaper.metric_sagnac_asymmetry._simp_1_2` | `SSZInverseSagnac` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 3] [NeZero 3], (3 = 0) = False` | propext |
| `SSZPaper.metric_sagnac_asymmetry._simp_1_3` | `SSZInverseSagnac` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 4] [NeZero 4], (4 = 0) = False` | propext |
| `SSZPaper.metric_sagnac_asymmetry._simp_1_4` | `SSZInverseSagnac` | `∀ {M₀ : Type u_1} [inst : Mul M₀] [inst_1 : Zero M₀] [NoZeroDivisors M₀] {a b : M₀}, a ≠ 0 → b ≠ 0 → (a * b = 0) = False` | propext |
| `SSZPaper.metric_sagnac_asymmetry._simp_1_5` | `SSZInverseSagnac` | `∀ {M₀ : Type u_1} [inst : MonoidWithZero M₀] {a : M₀} [IsReduced M₀] (n : ℕ), a ≠ 0 → (a ^ n = 0) = False` | propext |
| `SSZPaper.metric_sagnac_asymmetry._simp_1_6` | `SSZInverseSagnac` | `∀ {G₀ : Type u_3} [inst : GroupWithZero G₀] {a : G₀} (n : ℤ), a ≠ 0 → (a ^ n = 0) = False` | propext, Classical.choice, Quot.sound |
| `SSZPaper.metric_sagnac_asymmetry._simp_1_7` | `SSZInverseSagnac` | `∀ {R : Type u_1} [inst : AddMonoidWithOne R] [CharZero R] (n : ℕ), (↑n + 1 = 0) = False` | propext |
| `SSZPaper.metric_sagnac_product` | `SSZInverseSagnac` | `∀ (D B c b w : ℝ), c ≠ 0 → b - w ≠ 0 → b + w ≠ 0 → c ^ 2 * D ^ 2 = B * (b ^ 2 - w ^ 2) → D / (b - w) * (D / (b + w)) = B / c ^ 2` | propext, Classical.choice, Quot.sound |
| `SSZPaper.observed_beta_sq` | `SSZInverseSagnac` | `∀ (p m : ℝ), 0 < p → 0 < m → 1 - SSZPaper.observedBeta p m ^ 2 = 4 * p * m / (p + m) ^ 2` | propext, Classical.choice, Quot.sound |
| `SSZPaper.observed_beta_subunit` | `SSZInverseSagnac` | `∀ (p m : ℝ), 0 < p → 0 < m → \|SSZPaper.observedBeta p m\| < 1` | propext, Classical.choice, Quot.sound |
| `SSZPaper.positive_rank_one` | `SSZInverseSagnac` | `∀ {X : Type u_1} {Y : Type u_2} (D : X → Y → ℝ) (x₀ : X) (y₀ : Y), (∀ (x : X) (y : Y), 0 < D x y) → (∀ (x x' : X) (y y' : Y), D x y * D x' y' = D x y' * D x' y) → ∃ a b, (∀ (x : X), 0 < a x) ∧ (∀ (y : Y), 0 < b y) ∧ ∀ (x : X) (y : Y), D x y = a x * b y` | propext, Classical.choice, Quot.sound |
| `SSZPaper.positive_rank_one._simp_1_1` | `SSZInverseSagnac` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 2] [NeZero 2], (2 = 0) = False` | propext |
| `SSZPaper.positive_rank_one._simp_1_2` | `SSZInverseSagnac` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 3] [NeZero 3], (3 = 0) = False` | propext |
| `SSZPaper.positive_rank_one._simp_1_3` | `SSZInverseSagnac` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 4] [NeZero 4], (4 = 0) = False` | propext |
| `SSZPaper.positive_rank_one._simp_1_4` | `SSZInverseSagnac` | `∀ {M₀ : Type u_1} [inst : Mul M₀] [inst_1 : Zero M₀] [NoZeroDivisors M₀] {a b : M₀}, a ≠ 0 → b ≠ 0 → (a * b = 0) = False` | propext |
| `SSZPaper.positive_rank_one._simp_1_5` | `SSZInverseSagnac` | `∀ {M₀ : Type u_1} [inst : MonoidWithZero M₀] {a : M₀} [IsReduced M₀] (n : ℕ), a ≠ 0 → (a ^ n = 0) = False` | propext |
| `SSZPaper.positive_rank_one._simp_1_6` | `SSZInverseSagnac` | `∀ {G₀ : Type u_3} [inst : GroupWithZero G₀] {a : G₀} (n : ℤ), a ≠ 0 → (a ^ n = 0) = False` | propext, Classical.choice, Quot.sound |
| `SSZPaper.positive_rank_one._simp_1_7` | `SSZInverseSagnac` | `∀ {R : Type u_1} [inst : AddMonoidWithOne R] [CharZero R] (n : ℕ), (↑n + 1 = 0) = False` | propext |
| `SSZPaper.rank_one_iff` | `SSZInverseSagnac` | `∀ {X : Type u_1} {Y : Type u_2} (D : X → Y → ℝ) (x₀ : X) (y₀ : Y), D x₀ y₀ ≠ 0 → ((∀ (x x' : X) (y y' : Y), D x y * D x' y' = D x y' * D x' y) ↔ ∃ a b, ∀ (x : X) (y : Y), D x y = a x * b y)` | propext, Classical.choice, Quot.sound |
| `SSZPaper.separable_cross_product` | `SSZInverseSagnac` | `∀ {X : Type u_1} {Y : Type u_2} (a : X → ℝ) (b : Y → ℝ) (x₁ x₂ : X) (y₁ y₂ : Y), a x₁ * b y₁ * (a x₂ * b y₂) = a x₁ * b y₂ * (a x₂ * b y₁)` | propext, Classical.choice, Quot.sound |
| `SSZPaper.three_clock_A` | `SSZInverseSagnac` | `∀ (A B c shift : ℝ), SSZPaper.clockSquare A B c shift 0 + B / c ^ 2 * shift ^ 2 = A` | propext, Classical.choice, Quot.sound |
| `SSZPaper.three_clock_B` | `SSZInverseSagnac` | `∀ (A B c shift w : ℝ), c ≠ 0 → w ≠ 0 → c ^ 2 * (2 * SSZPaper.clockSquare A B c shift 0 - SSZPaper.clockSquare A B c shift w - SSZPaper.clockSquare A B c shift (-w)) / (2 * w ^ 2) = B` | propext, Classical.choice, Quot.sound |
| `SSZPaper.three_clock_shift` | `SSZInverseSagnac` | `∀ (A B c shift w : ℝ), c ≠ 0 → w ≠ 0 → B ≠ 0 → c ^ 2 * (SSZPaper.clockSquare A B c shift w - SSZPaper.clockSquare A B c shift (-w)) / (4 * B * w) = shift` | propext, Classical.choice, Quot.sound |
| `SSZPaper.chargeTerm._proof_1` | `SSZMatterEnergy` | `(3 + 1).AtLeastTwo` | propext |
| `SSZPaper.charge_lower_bound` | `SSZMatterEnergy` | `∀ (Q I m : ℝ), 0 < I → m * Q ≤ SSZPaper.chargeTerm Q I + m ^ 2 * I` | propext, Classical.choice, Quot.sound |
| `SSZPaper.critical_attraction` | `SSZMatterEnergy` | `∀ (m w I T V : ℝ), T + 3 * V = 3 * w ^ 2 * I → w ^ 2 * I + T + V = m * (2 * w * I) → m ^ 2 * I - V = (m - w) * (m + 2 * w) * I` | propext, Classical.choice, Quot.sound |
| `SSZPaper.critical_gradient` | `SSZMatterEnergy` | `∀ (m w I T V : ℝ), T + 3 * V = 3 * w ^ 2 * I → w ^ 2 * I + T + V = m * (2 * w * I) → T = 3 * w * (m - w) * I` | propext, Classical.choice, Quot.sound |
| `SSZPaper.integrated_trace` | `SSZMatterEnergy` | `∀ (K T V : ℝ), T + 3 * V = 3 * K → -(2 * K - 2 * T - 4 * V) = K + T + V` | propext, Classical.choice, Quot.sound |
| `SSZPaper.matter_coercivity` | `SSZMatterEnergy` | `∀ (Q I T V m : ℝ), 0 < I → 0 ≤ T → m ^ 2 * I ≤ V → m * Q ≤ SSZPaper.energyParts Q I T V` | propext, Classical.choice, Quot.sound |
| `SSZPaper.no_binding_small_norm` | `SSZMatterEnergy` | `∀ (Q I T G m a : ℝ), 0 < I → 0 ≤ T → a ≤ 1 → G ≤ a * T → m * Q ≤ SSZPaper.energyParts Q I T (m ^ 2 * I - G)` | propext, Classical.choice, Quot.sound |
| `SSZPaper.proportional_charge_split` | `SSZMatterEnergy` | `∀ (Q I J : ℝ), 0 < I → 0 < J → SSZPaper.chargeTerm Q (I + J) = SSZPaper.chargeTerm (Q * I / (I + J)) I + SSZPaper.chargeTerm (Q * J / (I + J)) J` | propext, Classical.choice, Quot.sound |
| `SSZPaper.proportional_charge_split._simp_1_1` | `SSZMatterEnergy` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 2] [NeZero 2], (2 = 0) = False` | propext |
| `SSZPaper.proportional_charge_split._simp_1_2` | `SSZMatterEnergy` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 3] [NeZero 3], (3 = 0) = False` | propext |
| `SSZPaper.proportional_charge_split._simp_1_3` | `SSZMatterEnergy` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 4] [NeZero 4], (4 = 0) = False` | propext |
| `SSZPaper.proportional_charge_split._simp_1_4` | `SSZMatterEnergy` | `∀ {M₀ : Type u_1} [inst : Mul M₀] [inst_1 : Zero M₀] [NoZeroDivisors M₀] {a b : M₀}, a ≠ 0 → b ≠ 0 → (a * b = 0) = False` | propext |
| `SSZPaper.proportional_charge_split._simp_1_5` | `SSZMatterEnergy` | `∀ {M₀ : Type u_1} [inst : MonoidWithZero M₀] {a : M₀} [IsReduced M₀] (n : ℕ), a ≠ 0 → (a ^ n = 0) = False` | propext |
| `SSZPaper.proportional_charge_split._simp_1_6` | `SSZMatterEnergy` | `∀ {G₀ : Type u_3} [inst : GroupWithZero G₀] {a : G₀} (n : ℤ), a ≠ 0 → (a ^ n = 0) = False` | propext, Classical.choice, Quot.sound |
| `SSZPaper.proportional_charge_split._simp_1_7` | `SSZMatterEnergy` | `∀ {R : Type u_1} [inst : AddMonoidWithOne R] [CharZero R] (n : ℕ), (↑n + 1 = 0) = False` | propext |
| `SSZPaper.rest_frequency_energy` | `SSZMatterEnergy` | `∀ (w I T V Q : ℝ), Q = 2 * w * I → 0 < I → 0 < w → T + 3 * V = 3 * w ^ 2 * I → (w ^ 2 * I + T + V) / Q = w + T / (3 * w * I)` | propext, Classical.choice, Quot.sound |
| `SSZPaper.scale_energy` | `SSZMatterEnergy` | `∀ (Q I T V L : ℝ), I ≠ 0 → L ≠ 0 → SSZPaper.energyParts (L ^ 3 * Q) (L ^ 3 * I) (L * T) (L ^ 3 * V) = L ^ 3 * SSZPaper.energyParts Q I T V - (L ^ 3 - L) * T` | propext, Classical.choice, Quot.sound |
| `SSZPaper.strict_subadditivity_of_ratio` | `SSZMatterEnergy` | `∀ (e : ℝ → ℝ) (Q q : ℝ), 0 < q → 0 < Q - q → e Q / Q < e q / q → e Q / Q < e (Q - q) / (Q - q) → e Q < e q + e (Q - q)` | propext, Classical.choice, Quot.sound |
| `SSZPaper.strict_subadditivity_of_ratio._simp_1_1` | `SSZMatterEnergy` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 2] [NeZero 2], (2 = 0) = False` | propext |
| `SSZPaper.strict_subadditivity_of_ratio._simp_1_2` | `SSZMatterEnergy` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 3] [NeZero 3], (3 = 0) = False` | propext |
| `SSZPaper.strict_subadditivity_of_ratio._simp_1_3` | `SSZMatterEnergy` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 4] [NeZero 4], (4 = 0) = False` | propext |
| `SSZPaper.strict_subadditivity_of_ratio._simp_1_4` | `SSZMatterEnergy` | `∀ {M₀ : Type u_1} [inst : Mul M₀] [inst_1 : Zero M₀] [NoZeroDivisors M₀] {a b : M₀}, a ≠ 0 → b ≠ 0 → (a * b = 0) = False` | propext |
| `SSZPaper.strict_subadditivity_of_ratio._simp_1_5` | `SSZMatterEnergy` | `∀ {M₀ : Type u_1} [inst : MonoidWithZero M₀] {a : M₀} [IsReduced M₀] (n : ℕ), a ≠ 0 → (a ^ n = 0) = False` | propext |
| `SSZPaper.strict_subadditivity_of_ratio._simp_1_6` | `SSZMatterEnergy` | `∀ {G₀ : Type u_3} [inst : GroupWithZero G₀] {a : G₀} (n : ℤ), a ≠ 0 → (a ^ n = 0) = False` | propext, Classical.choice, Quot.sound |
| `SSZPaper.strict_subadditivity_of_ratio._simp_1_7` | `SSZMatterEnergy` | `∀ {R : Type u_1} [inst : AddMonoidWithOne R] [CharZero R] (n : ℕ), (↑n + 1 = 0) = False` | propext |
| `SSZPaper.threshold_kink_test` | `SSZMatterEnergy` | `∀ (m w : ℝ), w < m → ∀ (right left : ℝ), left = m → right ≤ w → right < left` | propext, Classical.choice, Quot.sound |
| `SSZPaper.virial_energy` | `SSZMatterEnergy` | `∀ (K T V : ℝ), T + 3 * V = 3 * K → K + T + V = 2 * K + 2 * T / 3` | propext, Classical.choice, Quot.sound |
| `SSZPaper.MetricV9.centered_tetra_positive` | `SSZMetricReconstruction` | `∀ (w1 w2 w3 w4 x1 x2 x3 x4 : ℝ), 0 < w1 → 0 < w2 → 0 < w3 → 0 < w4 → w1 * x1 ^ 2 + w2 * x2 ^ 2 + w3 * x3 ^ 2 + w4 * x4 ^ 2 = 0 → x1 = 0 ∧ x2 = 0 ∧ x3 = 0 ∧ x4 = 0` | propext, Classical.choice, Quot.sound |
| `SSZPaper.MetricV9.clock_factorization` | `SSZMetricReconstruction` | `∀ (A gamma XiOut XiIn : ℝ), A = 1 / (1 + XiOut) → gamma = 1 + XiIn → A / gamma = 1 / ((1 + XiOut) * (1 + XiIn))` | propext, Classical.choice, Quot.sound |
| `SSZPaper.MetricV9.clock_local_speed` | `SSZMetricReconstruction` | `∀ (A s v : ℝ), A ^ 2 * (1 - (v / s) ^ 2) = A ^ 2 - A ^ 2 / s ^ 2 * v ^ 2` | propext, Classical.choice, Quot.sound |
| `SSZPaper.MetricV9.clock_local_speed._simp_1_1` | `SSZMetricReconstruction` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 2] [NeZero 2], (2 = 0) = False` | propext |
| `SSZPaper.MetricV9.clock_local_speed._simp_1_2` | `SSZMetricReconstruction` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 3] [NeZero 3], (3 = 0) = False` | propext |
| `SSZPaper.MetricV9.clock_local_speed._simp_1_3` | `SSZMetricReconstruction` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 4] [NeZero 4], (4 = 0) = False` | propext |
| `SSZPaper.MetricV9.clock_local_speed._simp_1_4` | `SSZMetricReconstruction` | `∀ {M₀ : Type u_1} [inst : Mul M₀] [inst_1 : Zero M₀] [NoZeroDivisors M₀] {a b : M₀}, a ≠ 0 → b ≠ 0 → (a * b = 0) = False` | propext |
| `SSZPaper.MetricV9.clock_local_speed._simp_1_5` | `SSZMetricReconstruction` | `∀ {M₀ : Type u_1} [inst : MonoidWithZero M₀] {a : M₀} [IsReduced M₀] (n : ℕ), a ≠ 0 → (a ^ n = 0) = False` | propext |
| `SSZPaper.MetricV9.clock_local_speed._simp_1_6` | `SSZMetricReconstruction` | `∀ {G₀ : Type u_3} [inst : GroupWithZero G₀] {a : G₀} (n : ℤ), a ≠ 0 → (a ^ n = 0) = False` | propext, Classical.choice, Quot.sound |
| `SSZPaper.MetricV9.clock_local_speed._simp_1_7` | `SSZMetricReconstruction` | `∀ {R : Type u_1} [inst : AddMonoidWithOne R] [CharZero R] (n : ℕ), (↑n + 1 = 0) = False` | propext |
| `SSZPaper.MetricV9.comoving_clock_square` | `SSZMetricReconstruction` | `∀ (A s b v : ℝ), s ≠ 0 → v = b → A ^ 2 * (1 - (v - b) ^ 2 / s ^ 2) = A ^ 2` | propext, Classical.choice, Quot.sound |
| `SSZPaper.MetricV9.cone_conformal_invariance` | `SSZMetricReconstruction` | `∀ (q A : ℝ), A ≠ 0 → (A ^ 2 * q = 0 ↔ q = 0)` | propext, Classical.choice, Quot.sound |
| `SSZPaper.MetricV9.cone_drift_expand` | `SSZMetricReconstruction` | `∀ (t b1 b2 b3 k1 k2 k3 q : ℝ), -(t + b1 * k1 + b2 * k2 + b3 * k3) ^ 2 + q = -t ^ 2 - 2 * t * (b1 * k1 + b2 * k2 + b3 * k3) + q - (b1 * k1 + b2 * k2 + b3 * k3) ^ 2` | propext, Classical.choice, Quot.sound |
| `SSZPaper.MetricV9.diagonal_metric_determinant` | `SSZMetricReconstruction` | `∀ (A B : ℝ), 0 < A → 0 < B → -A ^ 2 * B ^ 3 < 0` | propext, Classical.choice, Quot.sound |
| `SSZPaper.MetricV9.einstein_time_jet` | `SSZMetricReconstruction` | `∀ (lapA lapB normA normB dot : ℝ), lapA + normA + dot + SSZPaper.MetricV9.scalarJet lapA lapB normA normB dot / 2 = -2 * lapB - normB` | propext, Classical.choice, Quot.sound |
| `SSZPaper.MetricV9.exponential_B_from_speed` | `SSZMetricReconstruction` | `∀ (A : ℝ), A ≠ 0 → A ^ 2 / (A ^ 2) ^ 2 = 1 / A ^ 2` | propext, Classical.choice, Quot.sound |
| `SSZPaper.MetricV9.exponential_einstein_jet` | `SSZMetricReconstruction` | `∀ (lap norm : ℝ), -2 * -lap - norm = 2 * lap - norm` | propext, Classical.choice, Quot.sound |
| `SSZPaper.MetricV9.exponential_scalar_jet` | `SSZMetricReconstruction` | `∀ (lap norm : ℝ), SSZPaper.MetricV9.scalarJet lap (-lap) norm norm (-norm) = 2 * (lap - norm)` | propext, Classical.choice, Quot.sound |
| `SSZPaper.MetricV9.exponential_spatial_ricci_jet` | `SSZMetricReconstruction` | `∀ (ai aj aij d lap norm : ℝ), aij + ai * aj - d * (-lap + norm) - SSZPaper.MetricV9.mixedJet ai aj aij (-ai) (-aj) d (-norm) = d * lap - 2 * ai * aj` | propext, Classical.choice, Quot.sound |
| `SSZPaper.MetricV9.exponential_time_jet` | `SSZMetricReconstruction` | `∀ (lap norm : ℝ), lap + norm - norm = lap` | propext, Classical.choice, Quot.sound |
| `SSZPaper.MetricV9.harmonic_exponential_nonvacuum` | `SSZMetricReconstruction` | `∀ (A norm : ℝ), 0 < A → 0 < norm → A ^ 2 * SSZPaper.MetricV9.scalarJet 0 0 norm norm (-norm) < 0` | propext, Classical.choice, Quot.sound |
| `SSZPaper.MetricV9.hessian_trace` | `SSZMetricReconstruction` | `∀ (lapA normA dot : ℝ), lapA + normA - 2 * dot + 3 * dot = lapA + normA + dot` | propext, Classical.choice, Quot.sound |
| `SSZPaper.MetricV9.inverse_lapse_curvature` | `SSZMetricReconstruction` | `∀ (q qi qj qij : ℝ), 1 / q * (2 * qi * qj / q ^ 3 - qij / q ^ 2) = 2 * qi * qj / q ^ 4 - qij / q ^ 3` | propext, Classical.choice, Quot.sound |
| `SSZPaper.MetricV9.inverse_lapse_curvature._simp_1_1` | `SSZMetricReconstruction` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 2] [NeZero 2], (2 = 0) = False` | propext |
| `SSZPaper.MetricV9.inverse_lapse_curvature._simp_1_2` | `SSZMetricReconstruction` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 3] [NeZero 3], (3 = 0) = False` | propext |
| `SSZPaper.MetricV9.inverse_lapse_curvature._simp_1_3` | `SSZMetricReconstruction` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 4] [NeZero 4], (4 = 0) = False` | propext |
| `SSZPaper.MetricV9.inverse_lapse_curvature._simp_1_4` | `SSZMetricReconstruction` | `∀ {M₀ : Type u_1} [inst : Mul M₀] [inst_1 : Zero M₀] [NoZeroDivisors M₀] {a b : M₀}, a ≠ 0 → b ≠ 0 → (a * b = 0) = False` | propext |
| `SSZPaper.MetricV9.inverse_lapse_curvature._simp_1_5` | `SSZMetricReconstruction` | `∀ {M₀ : Type u_1} [inst : MonoidWithZero M₀] {a : M₀} [IsReduced M₀] (n : ℕ), a ≠ 0 → (a ^ n = 0) = False` | propext |
| `SSZPaper.MetricV9.inverse_lapse_curvature._simp_1_6` | `SSZMetricReconstruction` | `∀ {G₀ : Type u_3} [inst : GroupWithZero G₀] {a : G₀} (n : ℤ), a ≠ 0 → (a ^ n = 0) = False` | propext, Classical.choice, Quot.sound |
| `SSZPaper.MetricV9.inverse_lapse_curvature._simp_1_7` | `SSZMetricReconstruction` | `∀ {R : Type u_1} [inst : AddMonoidWithOne R] [CharZero R] (n : ℕ), (↑n + 1 = 0) = False` | propext |
| `SSZPaper.MetricV9.isotropic_B_positive` | `SSZMetricReconstruction` | `∀ (A s : ℝ), 0 < A → 0 < s → 0 < A ^ 2 / s ^ 2` | propext, Classical.choice, Quot.sound |
| `SSZPaper.MetricV9.isotropic_B_reconstruction` | `SSZMetricReconstruction` | `∀ (A s B : ℝ), s ≠ 0 → B * s ^ 2 = A ^ 2 → B = A ^ 2 / s ^ 2` | propext, Classical.choice, Quot.sound |
| `SSZPaper.MetricV9.lapse_square_uniqueness` | `SSZMetricReconstruction` | `∀ (A C : ℝ), 0 < A → 0 < C → A ^ 2 = C ^ 2 → A = C` | propext, Classical.choice, Quot.sound |
| `SSZPaper.MetricV9.mixed_jet_exponential` | `SSZMetricReconstruction` | `∀ (ai aj aij d norm : ℝ), SSZPaper.MetricV9.mixedJet ai aj aij (-ai) (-aj) d (-norm) = aij + 3 * ai * aj - d * norm` | propext, Classical.choice, Quot.sound |
| `SSZPaper.MetricV9.mixed_jet_flat_space` | `SSZMetricReconstruction` | `∀ (ai aj aij d : ℝ), SSZPaper.MetricV9.mixedJet ai aj aij 0 0 d 0 = aij + ai * aj` | propext, Classical.choice, Quot.sound |
| `SSZPaper.MetricV9.mixed_jet_symmetric` | `SSZMetricReconstruction` | `∀ (ai aj aij bi bj d dot : ℝ), SSZPaper.MetricV9.mixedJet ai aj aij bi bj d dot = SSZPaper.MetricV9.mixedJet aj ai aij bj bi d dot` | propext, Classical.choice, Quot.sound |
| `SSZPaper.MetricV9.null_offdiagonal_test` | `SSZMetricReconstruction` | `∀ (a b c d : ℝ), b = -a → c = -a → 2 * a + b + c + 2 * d = 0 → d = 0` | propext, Classical.choice, Quot.sound |
| `SSZPaper.MetricV9.null_opposite_test` | `SSZMetricReconstruction` | `∀ (a b c : ℝ), a + 2 * b + c = 0 → a - 2 * b + c = 0 → b = 0 ∧ c = -a` | propext, Classical.choice, Quot.sound |
| `SSZPaper.MetricV9.pauli_det_scalar` | `SSZMetricReconstruction` | `∀ (omega shift x y z : ℝ), (omega - shift - z) * (omega - shift + z) - (x ^ 2 + y ^ 2) = (omega - shift) ^ 2 - (x ^ 2 + y ^ 2 + z ^ 2)` | propext, Classical.choice, Quot.sound |
| `SSZPaper.MetricV9.scalarJet._proof_1` | `SSZMetricReconstruction` | `(3 + 1).AtLeastTwo` | propext |
| `SSZPaper.MetricV9.scalarJet._proof_2` | `SSZMetricReconstruction` | `(1 + 1).AtLeastTwo` | propext |
| `SSZPaper.MetricV9.spatial_diffusion_second_moment` | `SSZMetricReconstruction` | `∀ (eps : ℝ), 1 / 2 * eps ^ 2 * (1 / 3) = eps ^ 2 / 6` | propext, Classical.choice, Quot.sound |
| `SSZPaper.MetricV9.spatial_ricci_trace` | `SSZMetricReconstruction` | `∀ (lap norm : ℝ), -lap + norm - 3 * (lap + norm) = -4 * lap - 2 * norm` | propext, Classical.choice, Quot.sound |
| `SSZPaper.MetricV9.tetra_affine_span` | `SSZMetricReconstruction` | `∀ (x y z d : ℝ), x + y + z = d → x - y - z = d → -x + y - z = d → -x - y + z = d → x = 0 ∧ y = 0 ∧ z = 0 ∧ d = 0` | propext, Classical.choice, Quot.sound |
| `SSZPaper.MetricV9.tetra_first_order_symbol` | `SSZMetricReconstruction` | `∀ (x y z : ℝ), x + y + z + (x - y - z) - (-x + y - z) - (-x - y + z) = 4 * x ∧ x + y + z - (x - y - z) + (-x + y - z) - (-x - y + z) = 4 * y ∧ x + y + z - (x - y - z) - (-x + y - z) + (-x - y + z) = 4 * z` | propext, Classical.choice, Quot.sound |
| `SSZPaper.Orientation.cycle_remainder_bound` | `SSZOrientationAverage` | `∀ (n r err : ℝ), 0 < n → 0 ≤ r → r ≤ 4 → \|err\| ≤ 2 * r → \|err / n\| ≤ 8 / n` | propext, Classical.choice, Quot.sound |
| `SSZPaper.Orientation.equal_configuration_weight` | `SSZOrientationAverage` | `∀ (s1 s2 s3 s4 s5 : ℝ), (s1 / 4 + s2 / 4 + s3 / 4 + s4 / 4 + s5 / 4) / 5 = (s1 + s2 + s3 + s4 + s5) / 20` | propext, Classical.choice, Quot.sound |
| `SSZPaper.Orientation.golden_conditions` | `SSZOrientationAverage` | `∀ (b : ℝ), b ^ 2 = b + 1 → (b - 1) ^ 2 + b ^ 2 = 3 ∧ (b - 1) * b = 1` | propext, Classical.choice, Quot.sound |
| `SSZPaper.Orientation.golden_fourth` | `SSZOrientationAverage` | `∀ (a b : ℝ), a ^ 2 + b ^ 2 = 3 → a * b = 1 → a ^ 4 + b ^ 4 = 7` | propext, Classical.choice, Quot.sound |
| `SSZPaper.Orientation.golden_sixth` | `SSZOrientationAverage` | `∀ (a b : ℝ), a ^ 2 + b ^ 2 = 3 → a * b = 1 → a ^ 6 + b ^ 6 = 18` | propext, Classical.choice, Quot.sound |
| `SSZPaper.Orientation.normalized_fourth` | `SSZOrientationAverage` | `∀ (a b x y z : ℝ), a ^ 2 + b ^ 2 = 3 → a * b = 1 → SSZPaper.Orientation.rawMoment 4 a b x y z / 9 = (x ^ 2 + y ^ 2 + z ^ 2) ^ 2 / 5` | propext, Classical.choice, Quot.sound |
| `SSZPaper.Orientation.normalized_second` | `SSZOrientationAverage` | `∀ (a b x y z : ℝ), a ^ 2 + b ^ 2 = 3 → SSZPaper.Orientation.rawMoment 2 a b x y z / 3 = (x ^ 2 + y ^ 2 + z ^ 2) / 3` | propext, Classical.choice, Quot.sound |
| `SSZPaper.Orientation.pairPower.eq_1` | `SSZOrientationAverage` | `∀ (k : ℕ) (u : ℝ), SSZPaper.Orientation.pairPower k u = u ^ k + (-u) ^ k` | propext, Classical.choice, Quot.sound |
| `SSZPaper.Orientation.rawMoment._proof_1` | `SSZOrientationAverage` | `(19 + 1).AtLeastTwo` | propext |
| `SSZPaper.Orientation.rawMoment.eq_1` | `SSZOrientationAverage` | `∀ (k : ℕ) (a b x y z : ℝ), SSZPaper.Orientation.rawMoment k a b x y z = (SSZPaper.Orientation.pairPower k (x + y + z) + SSZPaper.Orientation.pairPower k (x + y - z) + SSZPaper.Orientation.pairPower k (x - y + z) + SSZPaper.Orientation.pairPower k (x - y - z) + SSZPaper.Orientation.pairPower k (a * y + b * z) + SSZPaper.Orientation.pairPower k (a * y - b * z) + SSZPaper.Orientation.pairPower k (b * x + a * z) + SSZPaper.Orientation.pairPower k (b * x - a * z) + SSZPaper.Orientation.pairPower k (a * x + b * y) + SSZPaper.Orientation.pairPower k (a * x - b * y)) / 20` | propext, Classical.choice, Quot.sound |
| `SSZPaper.Orientation.raw_five` | `SSZOrientationAverage` | `∀ (a b x y z : ℝ), SSZPaper.Orientation.rawMoment 5 a b x y z = 0` | propext, Classical.choice, Quot.sound |
| `SSZPaper.Orientation.raw_four` | `SSZOrientationAverage` | `∀ (a b x y z : ℝ), a ^ 2 + b ^ 2 = 3 → a * b = 1 → SSZPaper.Orientation.rawMoment 4 a b x y z = 9 * (x ^ 2 + y ^ 2 + z ^ 2) ^ 2 / 5` | propext, Classical.choice, Quot.sound |
| `SSZPaper.Orientation.raw_one` | `SSZOrientationAverage` | `∀ (a b x y z : ℝ), SSZPaper.Orientation.rawMoment 1 a b x y z = 0` | propext, Classical.choice, Quot.sound |
| `SSZPaper.Orientation.raw_six` | `SSZOrientationAverage` | `∀ (a b x y z : ℝ), a ^ 2 + b ^ 2 = 3 → a * b = 1 → SSZPaper.Orientation.rawMoment 6 a b x y z = 4 * (x ^ 6 + y ^ 6 + z ^ 6) + (6 + 3 * a ^ 2) * (x ^ 4 * y ^ 2 + y ^ 4 * z ^ 2 + z ^ 4 * x ^ 2) + (6 + 3 * b ^ 2) * (x ^ 2 * y ^ 4 + y ^ 2 * z ^ 4 + z ^ 2 * x ^ 4) + 36 * x ^ 2 * y ^ 2 * z ^ 2` | propext, Classical.choice, Quot.sound |
| `SSZPaper.Orientation.raw_three` | `SSZOrientationAverage` | `∀ (a b x y z : ℝ), SSZPaper.Orientation.rawMoment 3 a b x y z = 0` | propext, Classical.choice, Quot.sound |
| `SSZPaper.Orientation.raw_two` | `SSZOrientationAverage` | `∀ (a b x y z : ℝ), a ^ 2 + b ^ 2 = 3 → SSZPaper.Orientation.rawMoment 2 a b x y z = x ^ 2 + y ^ 2 + z ^ 2` | propext, Classical.choice, Quot.sound |
| `SSZPaper.Orientation.raw_zero` | `SSZOrientationAverage` | `∀ (a b x y z : ℝ), SSZPaper.Orientation.rawMoment 0 a b x y z = 1` | propext, Classical.choice, Quot.sound |
| `SSZPaper.Orientation.sixth_axis` | `SSZOrientationAverage` | `∀ (a b : ℝ), a ^ 2 + b ^ 2 = 3 → a * b = 1 → SSZPaper.Orientation.rawMoment 6 a b 1 0 0 / 27 = 4 / 27` | propext, Classical.choice, Quot.sound |
| `SSZPaper.Orientation.sixth_axis_difference` | `SSZOrientationAverage` | `4 / 27 - 1 / 7 = 1 / 189` | propext, Classical.choice, Quot.sound |
| `SSZPaper.Orientation.tetraOK._proof_1` | `SSZOrientationAverage` | `(2 + 1).AtLeastTwo` | propext |
| `SSZPaper.Orientation.tetra_config_1` | `SSZOrientationAverage` | `∀ (a b : ℝ), a ^ 2 + b ^ 2 = 3 → a * b = 1 → b - a = 1 → SSZPaper.Orientation.tetraOK (-1, -1, -1) (-1, 1, 1) (1, -1, 1) (1, 1, -1)` | propext, Classical.choice, Quot.sound |
| `SSZPaper.Orientation.tetra_config_2` | `SSZOrientationAverage` | `∀ (a b : ℝ), a ^ 2 + b ^ 2 = 3 → a * b = 1 → b - a = 1 → SSZPaper.Orientation.tetraOK (-1, -1, 1) (0, -a, -b) (-a, b, 0) (b, 0, a)` | propext, Classical.choice, Quot.sound |
| `SSZPaper.Orientation.tetra_config_3` | `SSZOrientationAverage` | `∀ (a b : ℝ), a ^ 2 + b ^ 2 = 3 → a * b = 1 → b - a = 1 → SSZPaper.Orientation.tetraOK (-1, 1, -1) (-a, -b, 0) (b, 0, -a) (0, a, b)` | propext, Classical.choice, Quot.sound |
| `SSZPaper.Orientation.tetra_config_4` | `SSZOrientationAverage` | `∀ (a b : ℝ), a ^ 2 + b ^ 2 = 3 → a * b = 1 → b - a = 1 → SSZPaper.Orientation.tetraOK (1, -1, -1) (-b, 0, -a) (0, -a, b) (a, b, 0)` | propext, Classical.choice, Quot.sound |
| `SSZPaper.Orientation.tetra_config_5` | `SSZOrientationAverage` | `∀ (a b : ℝ), a ^ 2 + b ^ 2 = 3 → a * b = 1 → b - a = 1 → SSZPaper.Orientation.tetraOK (1, 1, 1) (0, a, -b) (-b, 0, a) (a, -b, 0)` | propext, Classical.choice, Quot.sound |
| `SSZPaper.attraction_linear_bound` | `SSZPotential` | `∀ (lam b u : ℝ), 0 ≤ lam → 0 < b → 0 ≤ u → SSZPaper.attractivePart lam b u ≤ lam * u` | propext, Classical.choice, Quot.sound |
| `SSZPaper.attraction_nonnegative` | `SSZPotential` | `∀ (lam b u : ℝ), 0 ≤ lam → 0 < b → 0 ≤ u → 0 ≤ SSZPaper.attractivePart lam b u` | propext, Classical.choice, Quot.sound |
| `SSZPaper.potential_attraction_identity` | `SSZPotential` | `∀ (m2 lam b u : ℝ), (m2 + lam) * u - SSZPaper.saturatingPotential m2 lam b u = SSZPaper.attractivePart lam b u` | propext, Classical.choice, Quot.sound |
| `SSZPaper.potential_lower` | `SSZPotential` | `∀ (m2 lam b u : ℝ), 0 ≤ lam → 0 < b → 0 ≤ u → m2 * u ≤ SSZPaper.saturatingPotential m2 lam b u` | propext, Classical.choice, Quot.sound |
| `SSZPaper.potential_upper` | `SSZPotential` | `∀ (m2 lam b u : ℝ), 0 ≤ lam → 0 < b → 0 ≤ u → SSZPaper.saturatingPotential m2 lam b u ≤ (m2 + lam) * u` | propext, Classical.choice, Quot.sound |
| `SSZPaper.potential_upper._simp_1_1` | `SSZPotential` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 2] [NeZero 2], (2 = 0) = False` | propext |
| `SSZPaper.potential_upper._simp_1_2` | `SSZPotential` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 3] [NeZero 3], (3 = 0) = False` | propext |
| `SSZPaper.potential_upper._simp_1_3` | `SSZPotential` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 4] [NeZero 4], (4 = 0) = False` | propext |
| `SSZPaper.potential_upper._simp_1_4` | `SSZPotential` | `∀ {M₀ : Type u_1} [inst : Mul M₀] [inst_1 : Zero M₀] [NoZeroDivisors M₀] {a b : M₀}, a ≠ 0 → b ≠ 0 → (a * b = 0) = False` | propext |
| `SSZPaper.potential_upper._simp_1_5` | `SSZPotential` | `∀ {M₀ : Type u_1} [inst : MonoidWithZero M₀] {a : M₀} [IsReduced M₀] (n : ℕ), a ≠ 0 → (a ^ n = 0) = False` | propext |
| `SSZPaper.potential_upper._simp_1_6` | `SSZPotential` | `∀ {G₀ : Type u_3} [inst : GroupWithZero G₀] {a : G₀} (n : ℤ), a ≠ 0 → (a ^ n = 0) = False` | propext, Classical.choice, Quot.sound |
| `SSZPaper.potential_upper._simp_1_7` | `SSZPotential` | `∀ {R : Type u_1} [inst : AddMonoidWithOne R] [CharZero R] (n : ℕ), (↑n + 1 = 0) = False` | propext |
| `SSZPaper.Analytic.UpperTruncatedMorreyCubeBound._proof_1` | `SSZQuarticGlobal` | `(1 + 1).AtLeastTwo` | propext |
| `SSZPaper.Analytic.UpperTruncatedMorreyCubeBound._proof_2` | `SSZQuarticGlobal` | `MeasureTheory.OuterMeasureClass (MeasureTheory.Measure SSZPaper.Analytic.Space) SSZPaper.Analytic.Space` | propext, Classical.choice, Quot.sound |
| `SSZPaper.Analytic.arbitrary_budget_upper_lapse` | `SSZQuarticGlobal` | `∀ (p : SSZPaper.Analytic.Parameters) (Q C E0 : ℝ), 0 < C → 0 ≤ E0 → SSZPaper.Analytic.UpperTruncatedMorreyCubeBound p Q C → ∀ (u : SSZPaper.Analytic.QuarticDomain p), SSZPaper.Analytic.quarticFunctional p Q u ≤ E0 → ∀ᵐ (x : SSZPaper.Analytic.Space), Real.exp ((↑u).2.y x) < (2 + 2 * C * E0) ^ 2` | propext, Classical.choice, Quot.sound |
| `SSZPaper.Analytic.general_budget_lower_lapse` | `SSZQuarticGlobal` | `∀ (p : SSZPaper.Analytic.Parameters) (Q C E0 : ℝ), 0 < C → 0 ≤ E0 → C * E0 < 1 → SSZPaper.Analytic.MorreyCubeBound p Q C → ∀ (u : SSZPaper.Analytic.QuarticDomain p), SSZPaper.Analytic.quarticFunctional p Q u ≤ E0 → ∀ᵐ (x : SSZPaper.Analytic.Space), (1 - C * E0) ^ 2 / 9 ≤ Real.exp ((↑u).2.y x)` | propext, Classical.choice, Quot.sound |
| `SSZPaper.binding_below_energy_threshold` | `SSZQuarticGlobal` | `∀ (m Q C e : ℝ), 0 < m → 0 < C → Q ≤ 1 / (m * C) → e < m * Q → e < 1 / C` | propext, Classical.choice, Quot.sound |
| `SSZPaper.explicit_clipping_radius` | `SSZQuarticGlobal` | `∀ (x : ℝ), 0 ≤ x → 0 < 1 + 2 * x ∧ (1 + 2 * x + 1) * x < (1 + 2 * x) ^ 3` | propext, Classical.choice, Quot.sound |
| `SSZPaper.lower_lapse_general_budget` | `SSZQuarticGlobal` | `∀ (y x : ℝ), 0 ≤ x → x < 1 → max 0 (1 - Real.exp (y / 2)) ^ 3 ≤ x → (1 - x) ^ 2 / 9 ≤ Real.exp y` | propext, Classical.choice, Quot.sound |
| `SSZPaper.upper_lapse_from_truncation` | `SSZQuarticGlobal` | `∀ (y R x : ℝ), 0 < R → 0 ≤ x → min R (max 0 (Real.exp (y / 2) - 1)) ^ 3 ≤ (R + 1) * x → (R + 1) * x < R ^ 3 → Real.exp y < (1 + R) ^ 2` | propext, Classical.choice, Quot.sound |
| `SSZPaper.Plateau.affine_energy` | `SSZQuarticPlateau` | `∀ {X : Type u_1} (J H : X → ℝ) (s t a : ℝ) (x : X), J x ≠ 0 → SSZPaper.Plateau.energy J H (a * s + (1 - a) * t) x = a * SSZPaper.Plateau.energy J H s x + (1 - a) * SSZPaper.Plateau.energy J H t x` | propext, Classical.choice, Quot.sound |
| `SSZPaper.Plateau.concrete_J_positive` | `SSZQuarticPlateau` | `∀ (p : SSZPaper.Analytic.Parameters) (u : SSZPaper.Analytic.QuarticDomain p), 0 < SSZPaper.Plateau.J4 p u` | propext, Classical.choice, Quot.sound |
| `SSZPaper.Plateau.concrete_energy_identity` | `SSZQuarticPlateau` | `∀ (p : SSZPaper.Analytic.Parameters) (Q : ℝ) (u : SSZPaper.Analytic.QuarticDomain p), SSZPaper.Analytic.quarticFunctional p Q u = SSZPaper.Plateau.energy (SSZPaper.Plateau.J4 p) (SSZPaper.Plateau.H4 p) (Q ^ 2) u` | propext, Classical.choice, Quot.sound |
| `SSZPaper.Plateau.concrete_plateau_no_minimum` | `SSZQuarticPlateau` | `∀ (p : SSZPaper.Analytic.Parameters) (q Q E : ℝ), 0 < q → q < Q → SSZPaper.InfimumWitness (SSZPaper.Analytic.quarticFunctional p q) E → SSZPaper.InfimumWitness (SSZPaper.Analytic.quarticFunctional p Q) E → ¬∃ u, SSZPaper.GlobalMinimum (SSZPaper.Analytic.quarticFunctional p Q) u` | propext, Classical.choice, Quot.sound |
| `SSZPaper.Plateau.core_gap_inner` | `SSZQuarticPlateau` | `∀ (A B Δ r z : ℝ), 0 < r → 2 * A * r ≤ Δ → Δ ≤ A * r + B * z / r → Δ * r ≤ 2 * B * z` | propext, Classical.choice, Quot.sound |
| `SSZPaper.Plateau.core_gap_outer` | `SSZQuarticPlateau` | `∀ (A B Δ z : ℝ), 0 < A → Δ * (Δ / (2 * A)) ≤ 2 * B * z → Δ ^ 2 ≤ 4 * A * B * z` | propext, Classical.choice, Quot.sound |
| `SSZPaper.Plateau.energy._proof_1` | `SSZQuarticPlateau` | `(3 + 1).AtLeastTwo` | propext |
| `SSZPaper.Plateau.hardy_gap_combination` | `SSZQuarticPlateau` | `∀ (Δ J Js Jw T V A B μ C : ℝ), 0 < μ → 0 ≤ T → 0 ≤ V → J = Js + Jw → Δ ^ 2 * Js ≤ 16 * B ^ 2 * T → μ ^ 2 * Δ ^ 2 * Jw ≤ 4 * A * B * V → 16 * B ^ 2 ≤ C ^ 2 → 4 * A * B ≤ μ ^ 2 * C ^ 2 → Δ ^ 2 * J ≤ C ^ 2 * (T + V)` | propext, Classical.choice, Quot.sound |
| `SSZPaper.Plateau.infimum_concave` | `SSZQuarticPlateau` | `∀ {X : Type u_1} (J H : X → ℝ) (s t a e d k : ℝ), (∀ (x : X), 0 < J x) → 0 ≤ a → a ≤ 1 → SSZPaper.InfimumWitness (SSZPaper.Plateau.energy J H s) e → SSZPaper.InfimumWitness (SSZPaper.Plateau.energy J H t) d → SSZPaper.InfimumWitness (SSZPaper.Plateau.energy J H (a * s + (1 - a) * t)) k → a * e + (1 - a) * d ≤ k` | propext, Classical.choice, Quot.sound |
| `SSZPaper.Plateau.infimum_monotone` | `SSZQuarticPlateau` | `∀ {X : Type u_1} (J H : X → ℝ) (s t e d : ℝ), (∀ (x : X), 0 < J x) → s ≤ t → SSZPaper.InfimumWitness (SSZPaper.Plateau.energy J H s) e → SSZPaper.InfimumWitness (SSZPaper.Plateau.energy J H t) d → e ≤ d` | propext, Classical.choice, Quot.sound |
| `SSZPaper.Plateau.matter_energy_gap` | `SSZQuarticPlateau` | `∀ (Q C Δ J L : ℝ), 0 ≤ Q → 0 < C → 0 ≤ Δ → 0 < J → 0 ≤ L → Δ ^ 2 * J ≤ C ^ 2 * L → Q * Δ ≤ C * (Q ^ 2 / (4 * J) + L)` | propext, Classical.choice, Quot.sound |
| `SSZPaper.Plateau.matter_energy_gap._simp_1_1` | `SSZQuarticPlateau` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 2] [NeZero 2], (2 = 0) = False` | propext |
| `SSZPaper.Plateau.matter_energy_gap._simp_1_2` | `SSZQuarticPlateau` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 3] [NeZero 3], (3 = 0) = False` | propext |
| `SSZPaper.Plateau.matter_energy_gap._simp_1_3` | `SSZQuarticPlateau` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 4] [NeZero 4], (4 = 0) = False` | propext |
| `SSZPaper.Plateau.matter_energy_gap._simp_1_4` | `SSZQuarticPlateau` | `∀ {M₀ : Type u_1} [inst : Mul M₀] [inst_1 : Zero M₀] [NoZeroDivisors M₀] {a b : M₀}, a ≠ 0 → b ≠ 0 → (a * b = 0) = False` | propext |
| `SSZPaper.Plateau.matter_energy_gap._simp_1_5` | `SSZQuarticPlateau` | `∀ {M₀ : Type u_1} [inst : MonoidWithZero M₀] {a : M₀} [IsReduced M₀] (n : ℕ), a ≠ 0 → (a ^ n = 0) = False` | propext |
| `SSZPaper.Plateau.matter_energy_gap._simp_1_6` | `SSZQuarticPlateau` | `∀ {G₀ : Type u_3} [inst : GroupWithZero G₀] {a : G₀} (n : ℤ), a ≠ 0 → (a ^ n = 0) = False` | propext, Classical.choice, Quot.sound |
| `SSZPaper.Plateau.matter_energy_gap._simp_1_7` | `SSZQuarticPlateau` | `∀ {R : Type u_1} [inst : AddMonoidWithOne R] [CharZero R] (n : ℕ), (↑n + 1 = 0) = False` | propext |
| `SSZPaper.Plateau.plateau_excludes_attainment` | `SSZQuarticPlateau` | `∀ {X : Type u_1} (J H : X → ℝ) (s t E : ℝ), (∀ (x : X), 0 < J x) → t < s → SSZPaper.InfimumWitness (SSZPaper.Plateau.energy J H t) E → SSZPaper.InfimumWitness (SSZPaper.Plateau.energy J H s) E → ¬∃ x, SSZPaper.GlobalMinimum (SSZPaper.Plateau.energy J H s) x` | propext, Classical.choice, Quot.sound |
| `SSZPaper.Plateau.plateau_from_upper_and_lower` | `SSZQuarticPlateau` | `∀ {X : Type u_1} (E : X → ℝ) (e C : ℝ), SSZPaper.InfimumWitness E e → (∀ (x : X), C ≤ E x) → e ≤ C → e = C` | propext, Classical.choice, Quot.sound |
| `SSZPaper.Plateau.plateau_lower_bound` | `SSZQuarticPlateau` | `∀ (Q C E W M : ℝ), 0 < C → C ≤ Q → W < E → Q * (E - W) ≤ C * M → E ≤ W + M` | propext, Classical.choice, Quot.sound |
| `SSZPaper.Plateau.plateau_strict_bound` | `SSZQuarticPlateau` | `∀ (Q C E W M : ℝ), 0 < C → C < Q → W < E → Q * (E - W) ≤ C * M → E < W + M` | propext, Classical.choice, Quot.sound |
| `SSZPaper.Plateau.secant_controls_charge_term` | `SSZQuarticPlateau` | `∀ {X : Type u_1} (J H : X → ℝ) (s t e : ℝ) (x : X), SSZPaper.InfimumWitness (SSZPaper.Plateau.energy J H t) e → (s - t) / (4 * J x) ≤ SSZPaper.Plateau.energy J H s x - e` | propext, Classical.choice, Quot.sound |
| `SSZPaper.cap_energy_lower` | `SSZRegularization` | `∀ (Q J T V W m d : ℝ), 0 < J → 0 ≤ T → 0 ≤ W → (m * d) ^ 2 * J ≤ V → m * d * Q ≤ Q ^ 2 / (4 * J) + T + V + W` | propext, Classical.choice, Quot.sound |
| `SSZPaper.cap_energy_positive` | `SSZRegularization` | `∀ (Q J T V W m d : ℝ), 0 < Q → 0 < m → 0 < d → 0 < J → 0 ≤ T → 0 ≤ W → (m * d) ^ 2 * J ≤ V → 0 < Q ^ 2 / (4 * J) + T + V + W` | propext, Classical.choice, Quot.sound |
| `SSZPaper.cap_scaling_energy` | `SSZRegularization` | `∀ (K T V W L : ℝ), L ^ 3 * K + L * T + L ^ 3 * V + L * W = L ^ 3 * (K + T + V + W) - (L ^ 3 - L) * (T + W)` | propext, Classical.choice, Quot.sound |
| `SSZPaper.collapse_charge_scaling` | `SSZRegularization` | `∀ (Q m a : ℝ), 0 < Q → 0 < m → 0 < a → Q ^ 2 / (4 * (a ^ 4 * (Q / (2 * m) / a ^ 3))) = m * Q / (2 * a)` | propext, Classical.choice, Quot.sound |
| `SSZPaper.collapse_potential_scaling` | `SSZRegularization` | `∀ (Q m a : ℝ), 0 < m → 0 < a → a ^ 2 * m ^ 2 * (Q / (2 * m) / a ^ 3) = m * Q / (2 * a)` | propext, Classical.choice, Quot.sound |
| `SSZPaper.collapse_potential_scaling._simp_1_1` | `SSZRegularization` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 2] [NeZero 2], (2 = 0) = False` | propext |
| `SSZPaper.collapse_potential_scaling._simp_1_2` | `SSZRegularization` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 3] [NeZero 3], (3 = 0) = False` | propext |
| `SSZPaper.collapse_potential_scaling._simp_1_3` | `SSZRegularization` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 4] [NeZero 4], (4 = 0) = False` | propext |
| `SSZPaper.collapse_potential_scaling._simp_1_4` | `SSZRegularization` | `∀ {M₀ : Type u_1} [inst : Mul M₀] [inst_1 : Zero M₀] [NoZeroDivisors M₀] {a b : M₀}, a ≠ 0 → b ≠ 0 → (a * b = 0) = False` | propext |
| `SSZPaper.collapse_potential_scaling._simp_1_5` | `SSZRegularization` | `∀ {M₀ : Type u_1} [inst : MonoidWithZero M₀] {a : M₀} [IsReduced M₀] (n : ℕ), a ≠ 0 → (a ^ n = 0) = False` | propext |
| `SSZPaper.collapse_potential_scaling._simp_1_6` | `SSZRegularization` | `∀ {G₀ : Type u_3} [inst : GroupWithZero G₀] {a : G₀} (n : ℤ), a ≠ 0 → (a ^ n = 0) = False` | propext, Classical.choice, Quot.sound |
| `SSZPaper.collapse_potential_scaling._simp_1_7` | `SSZRegularization` | `∀ {R : Type u_1} [inst : AddMonoidWithOne R] [CharZero R] (n : ℕ), (↑n + 1 = 0) = False` | propext |
| `SSZPaper.gradient_characteristic_excess` | `SSZRegularization` | `∀ (ell w g k : ℝ), 0 < ell → 0 < w → 0 < g → 1 < 1 + 2 * ell ^ 2 * w * g + 4 * ell ^ 2 * w * k ^ 2` | propext, Classical.choice, Quot.sound |
| `SSZPaper.positive_principal_matrix_direction` | `SSZRegularization` | `∀ (ell w g k normk : ℝ), 0 ≤ w → 0 ≤ g → 0 < normk → 0 < (1 + 2 * ell ^ 2 * w * g) * normk + 4 * ell ^ 2 * w * k ^ 2` | propext, Classical.choice, Quot.sound |
| `SSZPaper.quartic_gap_from_small_energy` | `SSZRegularization` | `∀ (E E0 m Q : ℝ), (E ≤ E0 → m * Q / 4 ≤ E) → min E0 (m * Q / 4) ≤ E` | propext, Classical.choice, Quot.sound |
| `SSZPaper.quartic_scaling_energy` | `SSZRegularization` | `∀ (K T V W2 W4 L : ℝ), L ^ 3 * K + L * T + L ^ 3 * V + L * W2 + W4 / L = L ^ 3 * (K + T + V + W2 + W4) - (L ^ 3 - L) * (T + W2) - (L ^ 3 - 1 / L) * W4` | propext, Classical.choice, Quot.sound |
| `SSZPaper.scaling_strict_gain` | `SSZRegularization` | `∀ (L X W : ℝ), 1 < L → 0 < X → 0 ≤ W → 0 < (L ^ 3 - L) * X + (L ^ 3 - 1 / L) * W` | propext, Classical.choice, Quot.sound |
| `SSZPaper.small_energy_gap_positive` | `SSZRegularization` | `∀ (E E0 m Q : ℝ), 0 < E0 → 0 < m → 0 < Q → (E ≤ E0 → m * Q / 4 ≤ E) → 0 < E` | propext, Classical.choice, Quot.sound |
| `SSZPaper.weighted_potential_pointwise` | `SSZRegularization` | `∀ (chi d m u P : ℝ), 0 < chi → 0 < d → d ≤ chi → 0 ≤ u → m ^ 2 * u ≤ P → (m * d) ^ 2 * (u / chi ^ 4) ≤ P / chi ^ 2` | propext, Classical.choice, Quot.sound |
| `SSZPaper.weighted_potential_pointwise._simp_1_1` | `SSZRegularization` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 2] [NeZero 2], (2 = 0) = False` | propext |
| `SSZPaper.weighted_potential_pointwise._simp_1_2` | `SSZRegularization` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 3] [NeZero 3], (3 = 0) = False` | propext |
| `SSZPaper.weighted_potential_pointwise._simp_1_3` | `SSZRegularization` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 4] [NeZero 4], (4 = 0) = False` | propext |
| `SSZPaper.weighted_potential_pointwise._simp_1_4` | `SSZRegularization` | `∀ {M₀ : Type u_1} [inst : Mul M₀] [inst_1 : Zero M₀] [NoZeroDivisors M₀] {a b : M₀}, a ≠ 0 → b ≠ 0 → (a * b = 0) = False` | propext |
| `SSZPaper.weighted_potential_pointwise._simp_1_5` | `SSZRegularization` | `∀ {M₀ : Type u_1} [inst : MonoidWithZero M₀] {a : M₀} [IsReduced M₀] (n : ℕ), a ≠ 0 → (a ^ n = 0) = False` | propext |
| `SSZPaper.weighted_potential_pointwise._simp_1_6` | `SSZRegularization` | `∀ {G₀ : Type u_3} [inst : GroupWithZero G₀] {a : G₀} (n : ℤ), a ≠ 0 → (a ^ n = 0) = False` | propext, Classical.choice, Quot.sound |
| `SSZPaper.weighted_potential_pointwise._simp_1_7` | `SSZRegularization` | `∀ {R : Type u_1} [inst : AddMonoidWithOne R] [CharZero R] (n : ℕ), (↑n + 1 = 0) = False` | propext |
| `SSZPaper.RotationDynamics.average_equal` | `SSZRotationDynamics` | `∀ (a b c d t : ℝ), a = t → b = t → c = t → d = t → (a + b + c + d) / 4 = t` | propext, Classical.choice, Quot.sound |
| `SSZPaper.RotationDynamics.canonical_fourth` | `SSZRotationDynamics` | `SSZPaper.RotationDynamics.lambda4 (1 / 3) = 229 / 729` | propext, Classical.choice, Quot.sound |
| `SSZPaper.RotationDynamics.canonical_third` | `SSZRotationDynamics` | `SSZPaper.RotationDynamics.lambda3 (1 / 3) = 143 / 243` | propext, Classical.choice, Quot.sound |
| `SSZPaper.RotationDynamics.diffusion_coefficient` | `SSZRotationDynamics` | `∀ (a : ℝ), 1 / 16 * a ^ 2 * (4 / 3) = a ^ 2 / 12` | propext, Classical.choice, Quot.sound |
| `SSZPaper.RotationDynamics.fourth_gap_factorization` | `SSZRotationDynamics` | `∀ (c : ℝ), 1 - SSZPaper.RotationDynamics.lambda4 c = 10 * (1 - c) * (2 * c + 1) ^ 2 / 27` | propext, Classical.choice, Quot.sound |
| `SSZPaper.RotationDynamics.fourth_gap_positive` | `SSZRotationDynamics` | `∀ c < 1, 2 * c + 1 ≠ 0 → SSZPaper.RotationDynamics.lambda4 c < 1` | propext, Classical.choice, Quot.sound |
| `SSZPaper.RotationDynamics.fourth_step_eigenvalue` | `SSZRotationDynamics` | `∀ (c d : ℝ), d ^ 2 = 16 * (1 - c ^ 2) / 27 → 5 / 8 * (7 / 27) + 3 / 8 * SSZPaper.RotationDynamics.rotatedFourth c d - 1 / 5 = SSZPaper.RotationDynamics.lambda4 c * (7 / 27 - 1 / 5)` | propext, Classical.choice, Quot.sound |
| `SSZPaper.RotationDynamics.integral_average_of_equal_integrals` | `SSZRotationDynamics` | `∀ {G : Type u_1} [inst : MeasurableSpace G] (mu : MeasureTheory.Measure G) (f g h k : G → ℝ) (t : ℝ), MeasureTheory.Integrable f mu → MeasureTheory.Integrable g mu → MeasureTheory.Integrable h mu → MeasureTheory.Integrable k mu → ∫ (x : G), f x ∂mu = t → ∫ (x : G), g x ∂mu = t → ∫ (x : G), h x ∂mu = t → ∫ (x : G), k x ∂mu = t → (∫ (x : G), f x + g x + h x + k x ∂mu) / 4 = t` | propext, Classical.choice, Quot.sound |
| `SSZPaper.RotationDynamics.iterate_scalar` | `SSZRotationDynamics` | `∀ (a q : ℝ) (m : ℕ → ℝ), m 0 = a → (∀ (n : ℕ), m (n + 1) = q * m n) → ∀ (n : ℕ), m n = q ^ n * a` | propext, Classical.choice, Quot.sound |
| `SSZPaper.RotationDynamics.lambda3._proof_1` | `SSZRotationDynamics` | `(5 + 1).AtLeastTwo` | propext |
| `SSZPaper.RotationDynamics.lambda3._proof_2` | `SSZRotationDynamics` | `(6 + 1).AtLeastTwo` | propext |
| `SSZPaper.RotationDynamics.lambda3.eq_1` | `SSZRotationDynamics` | `∀ (c : ℝ), SSZPaper.RotationDynamics.lambda3 c = (8 * c ^ 3 - 6 * c + 7) / 9` | propext, Classical.choice, Quot.sound |
| `SSZPaper.RotationDynamics.lambda4._proof_1` | `SSZRotationDynamics` | `(39 + 1).AtLeastTwo` | propext |
| `SSZPaper.RotationDynamics.lambda4._proof_2` | `SSZRotationDynamics` | `(29 + 1).AtLeastTwo` | propext |
| `SSZPaper.RotationDynamics.lambda4._proof_3` | `SSZRotationDynamics` | `(16 + 1).AtLeastTwo` | propext |
| `SSZPaper.RotationDynamics.lambda4._proof_4` | `SSZRotationDynamics` | `(26 + 1).AtLeastTwo` | propext |
| `SSZPaper.RotationDynamics.lambda4.eq_1` | `SSZRotationDynamics` | `∀ (c : ℝ), SSZPaper.RotationDynamics.lambda4 c = (40 * c ^ 3 - 30 * c + 17) / 27` | propext, Classical.choice, Quot.sound |
| `SSZPaper.RotationDynamics.pair_fourth` | `SSZRotationDynamics` | `∀ (d : ℝ), d = -1 / 3 → (1 + 2 * d ^ 2) / 15 = 11 / 135` | propext, Classical.choice, Quot.sound |
| `SSZPaper.RotationDynamics.pair_fourth_not_independent` | `SSZRotationDynamics` | `11 / 135 ≠ 1 / 9` | propext, Classical.choice, Quot.sound |
| `SSZPaper.RotationDynamics.pair_second` | `SSZRotationDynamics` | `∀ (d : ℝ), d = -1 / 3 → d / 3 = -1 / 9` | propext, Classical.choice, Quot.sound |
| `SSZPaper.RotationDynamics.rotatedThird._proof_1` | `SSZRotationDynamics` | `(2 + 1).AtLeastTwo` | propext |
| `SSZPaper.RotationDynamics.rotated_fourth_formula` | `SSZRotationDynamics` | `∀ (c d : ℝ), d ^ 2 = 16 * (1 - c ^ 2) / 27 → SSZPaper.RotationDynamics.rotatedFourth c d = (512 * c ^ 3 - 384 * c + 439) / 2187` | propext, Classical.choice, Quot.sound |
| `SSZPaper.RotationDynamics.rotated_third_formula` | `SSZRotationDynamics` | `∀ (c d : ℝ), d ^ 2 = 16 * (1 - c ^ 2) / 27 → SSZPaper.RotationDynamics.rotatedThird c d = (128 * c ^ 3 - 96 * c + 22) / 243` | propext, Classical.choice, Quot.sound |
| `SSZPaper.RotationDynamics.sphere_even_moment_recurrence` | `SSZRotationDynamics` | `∀ (k : ℕ), 1 / (2 * ↑k + 1) * (2 * ↑k + 1) = 1` | propext, Classical.choice, Quot.sound |
| `SSZPaper.RotationDynamics.tetra_second_symbol` | `SSZRotationDynamics` | `∀ (x y z : ℝ), (x + y + z) ^ 2 + (x - y - z) ^ 2 + (-x + y - z) ^ 2 + (-x - y + z) ^ 2 = 4 * (x ^ 2 + y ^ 2 + z ^ 2)` | propext, Classical.choice, Quot.sound |
| `SSZPaper.RotationDynamics.tetra_symmetry_no_mixing` | `SSZRotationDynamics` | `SSZPaper.RotationDynamics.lambda3 (-1 / 2) = 1 ∧ SSZPaper.RotationDynamics.lambda4 (-1 / 2) = 1` | propext, Classical.choice, Quot.sound |
| `SSZPaper.RotationDynamics.third_gap_factorization` | `SSZRotationDynamics` | `∀ (c : ℝ), 1 - SSZPaper.RotationDynamics.lambda3 c = 2 * (1 - c) * (2 * c + 1) ^ 2 / 9` | propext, Classical.choice, Quot.sound |
| `SSZPaper.RotationDynamics.third_gap_positive` | `SSZRotationDynamics` | `∀ c < 1, 2 * c + 1 ≠ 0 → SSZPaper.RotationDynamics.lambda3 c < 1` | propext, Classical.choice, Quot.sound |
| `SSZPaper.RotationDynamics.third_step_eigenvalue` | `SSZRotationDynamics` | `∀ (c d : ℝ), d ^ 2 = 16 * (1 - c ^ 2) / 27 → 5 / 8 * (2 / 9) + 3 / 8 * SSZPaper.RotationDynamics.rotatedThird c d = SSZPaper.RotationDynamics.lambda3 c * (2 / 9)` | propext, Classical.choice, Quot.sound |
| `SSZPaper.RotationDynamics.transition_normalization` | `SSZRotationDynamics` | `1 / 2 + 8 * (1 / 16) = 1` | propext, Classical.choice, Quot.sound |
| `SSZPaper.RotationDynamics.u._proof_1` | `SSZRotationDynamics` | `(7 + 1).AtLeastTwo` | propext |
| `SSZPaper.RotationDynamics.u._proof_2` | `SSZRotationDynamics` | `(8 + 1).AtLeastTwo` | propext |
| `SSZPaper.RotationDynamics.v._proof_1` | `SSZRotationDynamics` | `(3 + 1).AtLeastTwo` | propext |
| `SSZPaper.clockRate.eq_1` | `SSZSegmentationCore` | `∀ (s : ℝ), SSZPaper.clockRate s = 1 / s` | propext, Classical.choice, Quot.sound |
| `SSZPaper.composition_cross_term` | `SSZSegmentationCore` | `∀ (x y : ℝ), SSZPaper.segmentFactor x * SSZPaper.segmentFactor y - 1 = x + y + x * y` | propext, Classical.choice, Quot.sound |
| `SSZPaper.effectiveCount._proof_1` | `SSZSegmentationCore` | `(3 + 1).AtLeastTwo` | propext |
| `SSZPaper.effective_length_clock` | `SSZSegmentationCore` | `∀ (L s : ℝ), s ≠ 0 → L * s * SSZPaper.clockRate s = L` | propext, Classical.choice, Quot.sound |
| `SSZPaper.effective_length_clock._simp_1_1` | `SSZSegmentationCore` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 2] [NeZero 2], (2 = 0) = False` | propext |
| `SSZPaper.effective_length_clock._simp_1_2` | `SSZSegmentationCore` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 3] [NeZero 3], (3 = 0) = False` | propext |
| `SSZPaper.effective_length_clock._simp_1_3` | `SSZSegmentationCore` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 4] [NeZero 4], (4 = 0) = False` | propext |
| `SSZPaper.effective_length_clock._simp_1_4` | `SSZSegmentationCore` | `∀ {M₀ : Type u_1} [inst : Mul M₀] [inst_1 : Zero M₀] [NoZeroDivisors M₀] {a b : M₀}, a ≠ 0 → b ≠ 0 → (a * b = 0) = False` | propext |
| `SSZPaper.effective_length_clock._simp_1_5` | `SSZSegmentationCore` | `∀ {M₀ : Type u_1} [inst : MonoidWithZero M₀] {a : M₀} [IsReduced M₀] (n : ℕ), a ≠ 0 → (a ^ n = 0) = False` | propext |
| `SSZPaper.effective_length_clock._simp_1_6` | `SSZSegmentationCore` | `∀ {G₀ : Type u_3} [inst : GroupWithZero G₀] {a : G₀} (n : ℤ), a ≠ 0 → (a ^ n = 0) = False` | propext, Classical.choice, Quot.sound |
| `SSZPaper.effective_length_clock._simp_1_7` | `SSZSegmentationCore` | `∀ {R : Type u_1} [inst : AddMonoidWithOne R] [CharZero R] (n : ℕ), (↑n + 1 = 0) = False` | propext |
| `SSZPaper.longitudinal_force` | `SSZSegmentationCore` | `∀ (m S c v ap : ℝ), c ≠ 0 → S ^ 2 * (c ^ 2 - v ^ 2) = c ^ 2 → m * S * ap + m * S ^ 3 * (v * ap) * v / c ^ 2 = m * S ^ 3 * ap` | propext, Classical.choice, Quot.sound |
| `SSZPaper.longitudinal_force._simp_1_1` | `SSZSegmentationCore` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 2] [NeZero 2], (2 = 0) = False` | propext |
| `SSZPaper.longitudinal_force._simp_1_2` | `SSZSegmentationCore` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 3] [NeZero 3], (3 = 0) = False` | propext |
| `SSZPaper.longitudinal_force._simp_1_3` | `SSZSegmentationCore` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 4] [NeZero 4], (4 = 0) = False` | propext |
| `SSZPaper.longitudinal_force._simp_1_4` | `SSZSegmentationCore` | `∀ {M₀ : Type u_1} [inst : Mul M₀] [inst_1 : Zero M₀] [NoZeroDivisors M₀] {a b : M₀}, a ≠ 0 → b ≠ 0 → (a * b = 0) = False` | propext |
| `SSZPaper.longitudinal_force._simp_1_5` | `SSZSegmentationCore` | `∀ {M₀ : Type u_1} [inst : MonoidWithZero M₀] {a : M₀} [IsReduced M₀] (n : ℕ), a ≠ 0 → (a ^ n = 0) = False` | propext |
| `SSZPaper.longitudinal_force._simp_1_6` | `SSZSegmentationCore` | `∀ {G₀ : Type u_3} [inst : GroupWithZero G₀] {a : G₀} (n : ℤ), a ≠ 0 → (a ^ n = 0) = False` | propext, Classical.choice, Quot.sound |
| `SSZPaper.longitudinal_force._simp_1_7` | `SSZSegmentationCore` | `∀ {R : Type u_1} [inst : AddMonoidWithOne R] [CharZero R] (n : ℕ), (↑n + 1 = 0) = False` | propext |
| `SSZPaper.reciprocal_clock_product` | `SSZSegmentationCore` | `∀ (s t : ℝ), SSZPaper.clockRate (s * t) = SSZPaper.clockRate s * SSZPaper.clockRate t` | propext, Classical.choice, Quot.sound |
| `SSZPaper.scalar_composition_no_go` | `SSZSegmentationCore` | `∀ (S : ℝ → ℝ), (∀ (x : ℝ), 0 < S x) → (∀ (x y : ℝ), S (x + y) = S x * S y) → (∀ (x : ℝ), S (-x) = S x) → ∀ (x : ℝ), S x = 1` | propext, Classical.choice, Quot.sound |
| `SSZPaper.speed_bound_from_transfer` | `SSZSegmentationCore` | `∀ (S J : ℝ), 0 < S → S ^ 2 - J ^ 2 = 1 → (J / S) ^ 2 < 1` | propext, Classical.choice, Quot.sound |
| `SSZPaper.state_conversion` | `SSZSegmentationCore` | `∀ (s : ℝ), s ≠ 0 → 4 / SSZPaper.effectiveCount s = SSZPaper.clockRate s` | propext, Classical.choice, Quot.sound |
| `SSZPaper.V12.angular_charge_drift` | `SSZTensorNewtonV12` | `∀ (x y px py l : ℝ), (x + l * px) * py - (y + l * py) * px = x * py - y * px` | propext, Classical.choice, Quot.sound |
| `SSZPaper.V12.angular_charge_radial_kick` | `SSZTensorNewtonV12` | `∀ (x y px py l : ℝ), x * (py - l * y) - y * (px - l * x) = x * py - y * px` | propext, Classical.choice, Quot.sound |
| `SSZPaper.V12.clock_fourth_power` | `SSZTensorNewtonV12` | `∀ (A a D W p : ℝ), a ≠ 0 → W ≠ 0 → D = 4 * p / W → A ^ 4 = D / a → A ^ 4 * (a * W) = 4 * p` | propext, Classical.choice, Quot.sound |
| `SSZPaper.V12.clock_fourth_power._simp_1_1` | `SSZTensorNewtonV12` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 2] [NeZero 2], (2 = 0) = False` | propext |
| `SSZPaper.V12.clock_fourth_power._simp_1_2` | `SSZTensorNewtonV12` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 3] [NeZero 3], (3 = 0) = False` | propext |
| `SSZPaper.V12.clock_fourth_power._simp_1_3` | `SSZTensorNewtonV12` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 4] [NeZero 4], (4 = 0) = False` | propext |
| `SSZPaper.V12.clock_fourth_power._simp_1_4` | `SSZTensorNewtonV12` | `∀ {M₀ : Type u_1} [inst : Mul M₀] [inst_1 : Zero M₀] [NoZeroDivisors M₀] {a b : M₀}, a ≠ 0 → b ≠ 0 → (a * b = 0) = False` | propext |
| `SSZPaper.V12.clock_fourth_power._simp_1_5` | `SSZTensorNewtonV12` | `∀ {M₀ : Type u_1} [inst : MonoidWithZero M₀] {a : M₀} [IsReduced M₀] (n : ℕ), a ≠ 0 → (a ^ n = 0) = False` | propext |
| `SSZPaper.V12.clock_fourth_power._simp_1_6` | `SSZTensorNewtonV12` | `∀ {G₀ : Type u_3} [inst : GroupWithZero G₀] {a : G₀} (n : ℤ), a ≠ 0 → (a ^ n = 0) = False` | propext, Classical.choice, Quot.sound |
| `SSZPaper.V12.clock_fourth_power._simp_1_7` | `SSZTensorNewtonV12` | `∀ {R : Type u_1} [inst : AddMonoidWithOne R] [CharZero R] (n : ℕ), (↑n + 1 = 0) = False` | propext |
| `SSZPaper.V12.complex_source_balance` | `SSZTensorNewtonV12` | `∀ (K T V Jq Js : ℝ), Jq = K - V / 2 → Js = -T - 3 * V / 2 → Jq + Js = K - T - 2 * V` | propext, Classical.choice, Quot.sound |
| `SSZPaper.V12.cone_norm_ambiguity` | `SSZTensorNewtonV12` | `∀ (Z a b : ℝ), Z ≠ 0 → a ≠ 0 → Z * b / (Z * a) = b / a` | propext, Classical.choice, Quot.sound |
| `SSZPaper.V12.cone_norm_ambiguity._simp_1_1` | `SSZTensorNewtonV12` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 2] [NeZero 2], (2 = 0) = False` | propext |
| `SSZPaper.V12.cone_norm_ambiguity._simp_1_2` | `SSZTensorNewtonV12` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 3] [NeZero 3], (3 = 0) = False` | propext |
| `SSZPaper.V12.cone_norm_ambiguity._simp_1_3` | `SSZTensorNewtonV12` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 4] [NeZero 4], (4 = 0) = False` | propext |
| `SSZPaper.V12.cone_norm_ambiguity._simp_1_4` | `SSZTensorNewtonV12` | `∀ {M₀ : Type u_1} [inst : Mul M₀] [inst_1 : Zero M₀] [NoZeroDivisors M₀] {a b : M₀}, a ≠ 0 → b ≠ 0 → (a * b = 0) = False` | propext |
| `SSZPaper.V12.cone_norm_ambiguity._simp_1_5` | `SSZTensorNewtonV12` | `∀ {M₀ : Type u_1} [inst : MonoidWithZero M₀] {a : M₀} [IsReduced M₀] (n : ℕ), a ≠ 0 → (a ^ n = 0) = False` | propext |
| `SSZPaper.V12.cone_norm_ambiguity._simp_1_6` | `SSZTensorNewtonV12` | `∀ {G₀ : Type u_3} [inst : GroupWithZero G₀] {a : G₀} (n : ℤ), a ≠ 0 → (a ^ n = 0) = False` | propext, Classical.choice, Quot.sound |
| `SSZPaper.V12.cone_norm_ambiguity._simp_1_7` | `SSZTensorNewtonV12` | `∀ {R : Type u_1} [inst : AddMonoidWithOne R] [CharZero R] (n : ℕ), (↑n + 1 = 0) = False` | propext |
| `SSZPaper.V12.detSym._proof_1` | `SSZTensorNewtonV12` | `(1 + 1).AtLeastTwo` | propext |
| `SSZPaper.V12.edge_charge_kick` | `SSZTensorNewtonV12` | `∀ (x y X Y px py PX PY l : ℝ), x * (py - l * (y - Y)) - y * (px - l * (x - X)) + X * (PY + l * (y - Y)) - Y * (PX + l * (x - X)) = x * py - y * px + X * PY - Y * PX` | propext, Classical.choice, Quot.sound |
| `SSZPaper.V12.four_weight_right_inverse` | `SSZTensorNewtonV12` | `∀ (t p q r : ℝ), have a := t + p + q + r; have b := t - p - q + r; have c := t - p + q - r; have d := t + p - q - r; (a + b + c + d) / 4 = t ∧ (a - b - c + d) / 4 = p ∧ (a - b + c - d) / 4 = q ∧ (a + b - c - d) / 4 = r` | propext, Classical.choice, Quot.sound |
| `SSZPaper.V12.frame_right_inverse_diag` | `SSZTensorNewtonV12` | `∀ (x y z : ℝ), have t := (x + y + z) / 3; have u := -(3 / 80) * (40 * (x - t) + 44 * (y - t)); have v := -(3 / 80) * (20 * (x - t) - 8 * (y - t)); t - 8 * u / 45 - 44 * v / 45 = x ∧ t - 20 * u / 45 + 40 * v / 45 = y ∧ t + 28 * u / 45 + 4 * v / 45 = z` | propext, Classical.choice, Quot.sound |
| `SSZPaper.V12.lapse_log_relation` | `SSZTensorNewtonV12` | `∀ (q s : ℝ), (3 * s - q) / 4 + (q + s) / 4 = s` | propext, Classical.choice, Quot.sound |
| `SSZPaper.V12.mass_term_preserves_difference` | `SSZTensorNewtonV12` | `∀ (a b m2 : ℝ), a + m2 - (b + m2) = a - b` | propext, Classical.choice, Quot.sound |
| `SSZPaper.V12.maxwell_coefficient_product` | `SSZTensorNewtonV12` | `∀ (A B : ℝ), A ≠ 0 → B ≠ 0 → B / A * (A / B) = 1` | propext, Classical.choice, Quot.sound |
| `SSZPaper.V12.newton_linear_matching` | `SSZTensorNewtonV12` | `∀ (q s U : ℝ), q - 3 * s = 4 * U → q + s = 4 * U → q = 4 * U ∧ s = 0` | propext, Classical.choice, Quot.sound |
| `SSZPaper.V12.optical_curvature_opposite` | `SSZTensorNewtonV12` | `∀ (c2 k2 gap : ℝ), 0 < c2 → 0 < k2 → gap - c2 * k2 < gap + c2 * k2` | propext, Classical.choice, Quot.sound |
| `SSZPaper.V12.optical_haar_correction` | `SSZTensorNewtonV12` | `1 / 840 - 4 / 315 / 12 = 1 / 7560` | propext, Classical.choice, Quot.sound |
| `SSZPaper.V12.poisson_normalization` | `SSZTensorNewtonV12` | `∀ (G rho lap : ℝ), G ≠ 0 → lap / (64 * Real.pi * G) = -rho / 4 → lap = -16 * Real.pi * G * rho` | propext, Classical.choice, Quot.sound |
| `SSZPaper.V12.reciprocal_equal_diagonal` | `SSZTensorNewtonV12` | `∀ (a b c d : ℝ), (a + b + c + d) / 4 = (a * 1 ^ 2 + b * (-1) ^ 2 + c * 1 ^ 2 + d * (-1) ^ 2) / 4 ∧ (a + b + c + d) / 4 = (a * 1 ^ 2 + b * (-1) ^ 2 + c * (-1) ^ 2 + d * 1 ^ 2) / 4` | propext, Classical.choice, Quot.sound |
| `SSZPaper.V12.rest_source_quarter` | `SSZTensorNewtonV12` | `∀ (K V T rho Jq Js : ℝ), K = V → T = 0 → rho = K + T + V → Jq = K - V / 2 → Js = -T - 3 * V / 2 → Jq = rho / 4 ∧ Js = -3 * rho / 4` | propext, Classical.choice, Quot.sound |
| `SSZPaper.V12.rotated_frame_diag_rank` | `SSZTensorNewtonV12` | `-8 / 45 * (40 / 45) - -44 / 45 * (-20 / 45) = -16 / 27` | propext, Classical.choice, Quot.sound |
| `SSZPaper.V12.stiffness_det_from_scaled` | `SSZTensorNewtonV12` | `∀ (D W a b c d : ℝ), W ≠ 0 → (4 * W) ^ 3 * D = 256 * W ^ 2 * a * b * c * d → D = 4 * a * b * c * d / W` | propext, Classical.choice, Quot.sound |
| `SSZPaper.V12.tetra_scaled_det` | `SSZTensorNewtonV12` | `∀ (a b c d : ℝ), have W := a + b + c + d; have x := a + b - c - d; have y := a - b + c - d; have z := a - b - c + d; SSZPaper.V12.detSym (W ^ 2 - x ^ 2) (W ^ 2 - y ^ 2) (W ^ 2 - z ^ 2) (W * z - x * y) (W * y - x * z) (W * x - y * z) = 256 * W ^ 2 * a * b * c * d` | propext, Classical.choice, Quot.sound |
| `SSZPaper.V12.tt_diagonal_trace` | `SSZTensorNewtonV12` | `∀ (p q : ℝ), p + -p + 0 = 0 ∧ q - q = 0` | propext, Classical.choice, Quot.sound |
| `SSZPaper.V12.volume_exponent` | `SSZTensorNewtonV12` | `∀ (q s : ℝ), (3 * s - q) / 4 + 3 * (q + s) / 4 = (q + 3 * s) / 2` | propext, Classical.choice, Quot.sound |
| `SSZPaper.TraversalV10.cfl_strict` | `SSZTraversalDensity` | `∀ (r L : ℝ), 0 ≤ r → L ≤ 12 → 3 * r < 1 → r * L < 4` | propext, Classical.choice, Quot.sound |
| `SSZPaper.TraversalV10.density_common_factor_cone` | `SSZTraversalDensity` | `∀ (a b z : ℝ), z ≠ 0 → z * b / (z * a) = b / a` | propext, Classical.choice, Quot.sound |
| `SSZPaper.TraversalV10.density_common_factor_cone._simp_1_1` | `SSZTraversalDensity` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 2] [NeZero 2], (2 = 0) = False` | propext |
| `SSZPaper.TraversalV10.density_common_factor_cone._simp_1_2` | `SSZTraversalDensity` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 3] [NeZero 3], (3 = 0) = False` | propext |
| `SSZPaper.TraversalV10.density_common_factor_cone._simp_1_3` | `SSZTraversalDensity` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 4] [NeZero 4], (4 = 0) = False` | propext |
| `SSZPaper.TraversalV10.density_common_factor_cone._simp_1_4` | `SSZTraversalDensity` | `∀ {M₀ : Type u_1} [inst : Mul M₀] [inst_1 : Zero M₀] [NoZeroDivisors M₀] {a b : M₀}, a ≠ 0 → b ≠ 0 → (a * b = 0) = False` | propext |
| `SSZPaper.TraversalV10.density_common_factor_cone._simp_1_5` | `SSZTraversalDensity` | `∀ {M₀ : Type u_1} [inst : MonoidWithZero M₀] {a : M₀} [IsReduced M₀] (n : ℕ), a ≠ 0 → (a ^ n = 0) = False` | propext |
| `SSZPaper.TraversalV10.density_common_factor_cone._simp_1_6` | `SSZTraversalDensity` | `∀ {G₀ : Type u_3} [inst : GroupWithZero G₀] {a : G₀} (n : ℤ), a ≠ 0 → (a ^ n = 0) = False` | propext, Classical.choice, Quot.sound |
| `SSZPaper.TraversalV10.density_common_factor_cone._simp_1_7` | `SSZTraversalDensity` | `∀ {R : Type u_1} [inst : AddMonoidWithOne R] [CharZero R] (n : ℕ), (↑n + 1 = 0) = False` | propext |
| `SSZPaper.TraversalV10.density_cone_identity` | `SSZTraversalDensity` | `∀ (A C a b : ℝ), A ≠ 0 → C ≠ 0 → a = C ^ 3 / A → b = A * C → b / a = A ^ 2 / C ^ 2` | propext, Classical.choice, Quot.sound |
| `SSZPaper.TraversalV10.density_det_diagonal` | `SSZTraversalDensity` | `∀ (A C : ℝ), A ≠ 0 → -(C ^ 3 / A) * (A * C) ^ 3 = -(A ^ 2 * C ^ 6)` | propext, Classical.choice, Quot.sound |
| `SSZPaper.TraversalV10.density_det_diagonal._simp_1_1` | `SSZTraversalDensity` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 2] [NeZero 2], (2 = 0) = False` | propext |
| `SSZPaper.TraversalV10.density_det_diagonal._simp_1_2` | `SSZTraversalDensity` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 3] [NeZero 3], (3 = 0) = False` | propext |
| `SSZPaper.TraversalV10.density_det_diagonal._simp_1_3` | `SSZTraversalDensity` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 4] [NeZero 4], (4 = 0) = False` | propext |
| `SSZPaper.TraversalV10.density_det_diagonal._simp_1_4` | `SSZTraversalDensity` | `∀ {M₀ : Type u_1} [inst : Mul M₀] [inst_1 : Zero M₀] [NoZeroDivisors M₀] {a b : M₀}, a ≠ 0 → b ≠ 0 → (a * b = 0) = False` | propext |
| `SSZPaper.TraversalV10.density_det_diagonal._simp_1_5` | `SSZTraversalDensity` | `∀ {M₀ : Type u_1} [inst : MonoidWithZero M₀] {a : M₀} [IsReduced M₀] (n : ℕ), a ≠ 0 → (a ^ n = 0) = False` | propext |
| `SSZPaper.TraversalV10.density_det_diagonal._simp_1_6` | `SSZTraversalDensity` | `∀ {G₀ : Type u_3} [inst : GroupWithZero G₀] {a : G₀} (n : ℤ), a ≠ 0 → (a ^ n = 0) = False` | propext, Classical.choice, Quot.sound |
| `SSZPaper.TraversalV10.density_det_diagonal._simp_1_7` | `SSZTraversalDensity` | `∀ {R : Type u_1} [inst : AddMonoidWithOne R] [CharZero R] (n : ℕ), (↑n + 1 = 0) = False` | propext |
| `SSZPaper.TraversalV10.density_lapse_product` | `SSZTraversalDensity` | `∀ (A C a b : ℝ), A ≠ 0 → a = C ^ 3 / A → b = A * C → b ^ 3 = a * A ^ 4` | propext, Classical.choice, Quot.sound |
| `SSZPaper.TraversalV10.density_lapse_product._simp_1_1` | `SSZTraversalDensity` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 2] [NeZero 2], (2 = 0) = False` | propext |
| `SSZPaper.TraversalV10.density_lapse_product._simp_1_2` | `SSZTraversalDensity` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 3] [NeZero 3], (3 = 0) = False` | propext |
| `SSZPaper.TraversalV10.density_lapse_product._simp_1_3` | `SSZTraversalDensity` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 4] [NeZero 4], (4 = 0) = False` | propext |
| `SSZPaper.TraversalV10.density_lapse_product._simp_1_4` | `SSZTraversalDensity` | `∀ {M₀ : Type u_1} [inst : Mul M₀] [inst_1 : Zero M₀] [NoZeroDivisors M₀] {a b : M₀}, a ≠ 0 → b ≠ 0 → (a * b = 0) = False` | propext |
| `SSZPaper.TraversalV10.density_lapse_product._simp_1_5` | `SSZTraversalDensity` | `∀ {M₀ : Type u_1} [inst : MonoidWithZero M₀] {a : M₀} [IsReduced M₀] (n : ℕ), a ≠ 0 → (a ^ n = 0) = False` | propext |
| `SSZPaper.TraversalV10.density_lapse_product._simp_1_6` | `SSZTraversalDensity` | `∀ {G₀ : Type u_3} [inst : GroupWithZero G₀] {a : G₀} (n : ℤ), a ≠ 0 → (a ^ n = 0) = False` | propext, Classical.choice, Quot.sound |
| `SSZPaper.TraversalV10.density_lapse_product._simp_1_7` | `SSZTraversalDensity` | `∀ {R : Type u_1} [inst : AddMonoidWithOne R] [CharZero R] (n : ℕ), (↑n + 1 = 0) = False` | propext |
| `SSZPaper.TraversalV10.density_scale_det` | `SSZTraversalDensity` | `∀ (d z : ℝ), -(z ^ 4 * d) = z ^ 4 * -d` | propext, Classical.choice, Quot.sound |
| `SSZPaper.TraversalV10.density_squared_product` | `SSZTraversalDensity` | `∀ (A C a b : ℝ), A ≠ 0 → a = C ^ 3 / A → b = A * C → a * b = C ^ 4` | propext, Classical.choice, Quot.sound |
| `SSZPaper.TraversalV10.density_squared_product._simp_1_1` | `SSZTraversalDensity` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 2] [NeZero 2], (2 = 0) = False` | propext |
| `SSZPaper.TraversalV10.density_squared_product._simp_1_2` | `SSZTraversalDensity` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 3] [NeZero 3], (3 = 0) = False` | propext |
| `SSZPaper.TraversalV10.density_squared_product._simp_1_3` | `SSZTraversalDensity` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 4] [NeZero 4], (4 = 0) = False` | propext |
| `SSZPaper.TraversalV10.density_squared_product._simp_1_4` | `SSZTraversalDensity` | `∀ {M₀ : Type u_1} [inst : Mul M₀] [inst_1 : Zero M₀] [NoZeroDivisors M₀] {a b : M₀}, a ≠ 0 → b ≠ 0 → (a * b = 0) = False` | propext |
| `SSZPaper.TraversalV10.density_squared_product._simp_1_5` | `SSZTraversalDensity` | `∀ {M₀ : Type u_1} [inst : MonoidWithZero M₀] {a : M₀} [IsReduced M₀] (n : ℕ), a ≠ 0 → (a ^ n = 0) = False` | propext |
| `SSZPaper.TraversalV10.density_squared_product._simp_1_6` | `SSZTraversalDensity` | `∀ {G₀ : Type u_3} [inst : GroupWithZero G₀] {a : G₀} (n : ℤ), a ≠ 0 → (a ^ n = 0) = False` | propext, Classical.choice, Quot.sound |
| `SSZPaper.TraversalV10.density_squared_product._simp_1_7` | `SSZTraversalDensity` | `∀ {R : Type u_1} [inst : AddMonoidWithOne R] [CharZero R] (n : ℕ), (↑n + 1 = 0) = False` | propext |
| `SSZPaper.TraversalV10.edge_energy_identity` | `SSZTraversalDensity` | `∀ (u v : ℝ), u * (u - v) + v * (v - u) = (u - v) ^ 2` | propext, Classical.choice, Quot.sound |
| `SSZPaper.TraversalV10.laplace_symbol_corner` | `SSZTraversalDensity` | `∀ (h : ℝ), 3 * (4 - -1 - -1 - -1 - -1) / (2 * h ^ 2) = 12 / h ^ 2` | propext, Classical.choice, Quot.sound |
| `SSZPaper.TraversalV10.laplace_symbol_nonnegative` | `SSZTraversalDensity` | `∀ (c1 c2 c3 c4 h : ℝ), c1 ≤ 1 → c2 ≤ 1 → c3 ≤ 1 → c4 ≤ 1 → 0 ≤ 3 * (4 - c1 - c2 - c3 - c4) / (2 * h ^ 2)` | propext, Classical.choice, Quot.sound |
| `SSZPaper.TraversalV10.laplace_symbol_upper` | `SSZTraversalDensity` | `∀ (c1 c2 c3 c4 h : ℝ), h ≠ 0 → -1 ≤ c1 → -1 ≤ c2 → -1 ≤ c3 → -1 ≤ c4 → 3 * (4 - c1 - c2 - c3 - c4) / (2 * h ^ 2) ≤ 12 / h ^ 2` | propext, Classical.choice, Quot.sound |
| `SSZPaper.TraversalV10.leapfrog_invariant` | `SSZTraversalDensity` | `∀ (x y z q : ℝ), z = 2 * q * y - x → z ^ 2 + y ^ 2 - 2 * q * z * y = y ^ 2 + x ^ 2 - 2 * q * y * x` | propext, Classical.choice, Quot.sound |
| `SSZPaper.TraversalV10.leapfrog_midpoint_identity` | `SSZTraversalDensity` | `∀ (x y d k : ℝ), (x - y) ^ 2 / 2 + d ^ 2 * k * x * y / 2 = (1 - d ^ 2 * k / 4) * (x - y) ^ 2 / 2 + d ^ 2 * k * ((x + y) / 2) ^ 2 / 2` | propext, Classical.choice, Quot.sound |
| `SSZPaper.TraversalV10.leapfrog_positive` | `SSZTraversalDensity` | `∀ (x y q : ℝ), q ^ 2 < 1 → x ≠ 0 ∨ y ≠ 0 → 0 < x ^ 2 + y ^ 2 - 2 * q * x * y` | propext, Classical.choice, Quot.sound |
| `SSZPaper.TraversalV10.leapfrog_square_completion` | `SSZTraversalDensity` | `∀ (x y q : ℝ), x ^ 2 + y ^ 2 - 2 * q * x * y = (x - q * y) ^ 2 + (1 - q ^ 2) * y ^ 2` | propext, Classical.choice, Quot.sound |
| `SSZPaper.TraversalV10.positive_fourth_unique` | `SSZTraversalDensity` | `∀ (x y : ℝ), 0 < x → 0 < y → x ^ 4 = y ^ 4 → x = y` | propext, Classical.choice, Quot.sound |
| `SSZPaper.TraversalV10.schwarzschild_spatial_density` | `SSZTraversalDensity` | `∀ (u : ℝ), (1 - u / 2) * (1 + u / 2) = 1 - u ^ 2 / 4` | propext, Classical.choice, Quot.sound |
| `SSZPaper.TraversalV10.second_order_metric_jet` | `SSZTraversalDensity` | `∀ (a2 b2 beta : ℝ), (3 * b2 - a2) / 2 + 6 = 2 * beta → a2 - 3 * b2 = 12 - 4 * beta` | propext, Classical.choice, Quot.sound |
| `SSZPaper.TraversalV10.tetra_fourth_raw` | `SSZTraversalDensity` | `∀ (x y z : ℝ), (x + y + z) ^ 4 + (x - y - z) ^ 4 + (-x + y - z) ^ 4 + (-x - y + z) ^ 4 = 4 * (x ^ 4 + y ^ 4 + z ^ 4 + 6 * x ^ 2 * y ^ 2 + 6 * x ^ 2 * z ^ 2 + 6 * y ^ 2 * z ^ 2)` | propext, Classical.choice, Quot.sound |
| `SSZPaper.TraversalV10.tetra_second_raw` | `SSZTraversalDensity` | `∀ (x y z : ℝ), (x + y + z) ^ 2 + (x - y - z) ^ 2 + (-x + y - z) ^ 2 + (-x - y + z) ^ 2 = 4 * (x ^ 2 + y ^ 2 + z ^ 2)` | propext, Classical.choice, Quot.sound |
| `SSZPaper.TraversalV10.tetra_sixth_raw` | `SSZTraversalDensity` | `∀ (x y z : ℝ), (x + y + z) ^ 6 + (x - y - z) ^ 6 + (-x + y - z) ^ 6 + (-x - y + z) ^ 6 = 4 * (x ^ 6 + y ^ 6 + z ^ 6 + 15 * (x ^ 4 * y ^ 2 + x ^ 4 * z ^ 2 + y ^ 4 * x ^ 2 + y ^ 4 * z ^ 2 + z ^ 4 * x ^ 2 + z ^ 4 * y ^ 2) + 90 * x ^ 2 * y ^ 2 * z ^ 2)` | propext, Classical.choice, Quot.sound |
| `SSZPaper.TraversalV10.time_edge_product` | `SSZTraversalDensity` | `∀ (x y z : ℝ), z * y - y * x = y * (z - x)` | propext, Classical.choice, Quot.sound |
| `SSZPaper.TraversalV10.weak_field_gr_first` | `SSZTraversalDensity` | `∀ (a1 b1 : ℝ), a1 - 3 * b1 = 4 → a1 + b1 = 4 → a1 = 4 ∧ b1 = 0` | propext, Classical.choice, Quot.sound |
| `SSZPaper.TraversalV10.weak_field_linear_solution` | `SSZTraversalDensity` | `∀ (a1 b1 gamma : ℝ), a1 - 3 * b1 = 4 → a1 + b1 = 4 * gamma → a1 = 1 + 3 * gamma ∧ b1 = gamma - 1` | propext, Classical.choice, Quot.sound |
| `SSZPaper.binding_is_upward_closed` | `SSZVariationalLogic` | `∀ (e : ℝ → ℝ) (m q Q : ℝ), 0 < q → q ≤ Q → (∀ (x y : ℝ), 0 < x → x ≤ y → e y / y ≤ e x / x) → e q < m * q → e Q < m * Q` | propext, Classical.choice, Quot.sound |
| `SSZPaper.charge_sequence_transfer` | `SSZVariationalLogic` | `∀ (I Q Qn : ℝ), I ≠ 0 → Qn ^ 2 / (4 * I) - Q ^ 2 / (4 * I) = (Qn - Q) * (Qn + Q) / (4 * I)` | propext, Classical.choice, Quot.sound |
| `SSZPaper.collapse_no_global_minimum` | `SSZVariationalLogic` | `∀ {X : Type u_1} (E : X → ℝ), (∀ (x : X), 0 < E x) → (∀ eps > 0, ∃ x, E x < eps) → SSZPaper.InfimumWitness E 0 ∧ ¬∃ x, SSZPaper.GlobalMinimum E x` | propext, Classical.choice, Quot.sound |
| `SSZPaper.conservation_stability` | `SSZVariationalLogic` | `∀ {X : Type u_1} [inst : MetricSpace X] (M : Set X) (E Q : X → ℝ) (flow : ℝ → X → X) (e q : ℝ), (∀ (t : ℝ) (x : X), E (flow t x) = E x) → (∀ (t : ℝ) (x : X), Q (flow t x) = Q x) → (∀ eta > 0, ∃ delta > 0, ∀ (x : X), (∃ u ∈ M, dist x u < delta) → \|E x - e\| < eta ∧ \|Q x - q\| < eta) → (∀ eps > 0, ∃ eta > 0, ∀ (x : X), \|E x - e\| < eta → \|Q x - q\| < eta → ∃ u ∈ M, dist x u < eps) → ∀ eps > 0, ∃ delta > 0, ∀ (x : X), (∃ u ∈ M, dist x u < delta) → ∀ (t : ℝ), ∃ u ∈ M, dist (flow t x) u < eps` | propext, Classical.choice, Quot.sound |
| `SSZPaper.exact_threshold_mass_remainder` | `SSZVariationalLogic` | `∀ (Q m E q e : ℝ), E = m * Q → e + m * (Q - q) ≤ E → m * q ≤ e → e = m * q` | propext, Classical.choice, Quot.sound |
| `SSZPaper.infimum_witness_unique` | `SSZVariationalLogic` | `∀ {X : Type u_1} (E : X → ℝ) (e d : ℝ), SSZPaper.InfimumWitness E e → SSZPaper.InfimumWitness E d → e = d` | propext, Classical.choice, Quot.sound |
| `SSZPaper.lower_bound_excludes_zero_infimum` | `SSZVariationalLogic` | `∀ {X : Type u_1} (E : X → ℝ) (a : ℝ), 0 < a → (∀ (x : X), a ≤ E x) → ¬SSZPaper.InfimumWitness E 0` | propext, Classical.choice, Quot.sound |
| `SSZPaper.minimizer_attains_infimum` | `SSZVariationalLogic` | `∀ {X : Type u_1} (E : X → ℝ) (e : ℝ) (x : X), SSZPaper.InfimumWitness E e → SSZPaper.GlobalMinimum E x → E x = e` | propext, Classical.choice, Quot.sound |
| `SSZPaper.no_minimizer_below_threshold` | `SSZVariationalLogic` | `∀ {X : Type u_1} (E : ℝ → X → ℝ) (m Q Qc : ℝ), Q < Qc → (∀ (q : ℝ), Q ≤ q → q < Qc → ∀ (f : X), m * q ≤ E q f) → (∀ (f : X) (q : ℝ), Q < q → q < Qc → E Q f = m * Q → ∃ g, E q g < m * q) → ¬∃ f, E Q f = m * Q` | propext, Classical.choice, Quot.sound |
| `SSZPaper.strict_subadditivity_excludes_split` | `SSZVariationalLogic` | `∀ (e : ℝ → ℝ) (Q q : ℝ), e Q < e q + e (Q - q) → e q + e (Q - q) ≤ e Q → False` | propext, Classical.choice, Quot.sound |
| `SSZPaper.clock_inertia_identity` | `SSZWalkDynamics` | `∀ (S cq : ℝ), S ≠ 0 → cq ≠ 0 → S ^ 3 / cq * (cq / S) = S ^ 2` | propext, Classical.choice, Quot.sound |
| `SSZPaper.complement_branch` | `SSZWalkDynamics` | `∀ (s cq se : ℝ), s * -cq / se = -(s * cq / se)` | propext, Classical.choice, Quot.sound |
| `SSZPaper.effective_work_transform` | `SSZWalkDynamics` | `∀ (v dp dE dP de f : ℝ), dE = v * dp → dP = f * dp → de = f * dE → de = v * dP` | propext, Classical.choice, Quot.sound |
| `SSZPaper.fold_curvature` | `SSZWalkDynamics` | `∀ (C s : ℝ), 0 < C → s ≠ 0 → -C * s ^ 2 < 0` | propext, Classical.choice, Quot.sound |
| `SSZPaper.gap_at_fixed_speed_square` | `SSZWalkDynamics` | `∀ (C s sq cq se : ℝ), C ≠ 0 → se ≠ 0 → sq ^ 2 + cq ^ 2 = 1 → se ^ 2 = s ^ 2 + C ^ 2 * sq ^ 2 → C ^ 2 + s ^ 2 = 1 → (s * cq / se) ^ 2 = 1 - (C * sq / se) ^ 2 / C ^ 2` | propext, Classical.choice, Quot.sound |
| `SSZPaper.gap_at_fixed_speed_square._simp_1_1` | `SSZWalkDynamics` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 2] [NeZero 2], (2 = 0) = False` | propext |
| `SSZPaper.gap_at_fixed_speed_square._simp_1_2` | `SSZWalkDynamics` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 3] [NeZero 3], (3 = 0) = False` | propext |
| `SSZPaper.gap_at_fixed_speed_square._simp_1_3` | `SSZWalkDynamics` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 4] [NeZero 4], (4 = 0) = False` | propext |
| `SSZPaper.gap_at_fixed_speed_square._simp_1_4` | `SSZWalkDynamics` | `∀ {M₀ : Type u_1} [inst : Mul M₀] [inst_1 : Zero M₀] [NoZeroDivisors M₀] {a b : M₀}, a ≠ 0 → b ≠ 0 → (a * b = 0) = False` | propext |
| `SSZPaper.gap_at_fixed_speed_square._simp_1_5` | `SSZWalkDynamics` | `∀ {M₀ : Type u_1} [inst : MonoidWithZero M₀] {a : M₀} [IsReduced M₀] (n : ℕ), a ≠ 0 → (a ^ n = 0) = False` | propext |
| `SSZPaper.gap_at_fixed_speed_square._simp_1_6` | `SSZWalkDynamics` | `∀ {G₀ : Type u_3} [inst : GroupWithZero G₀] {a : G₀} (n : ℤ), a ≠ 0 → (a ^ n = 0) = False` | propext, Classical.choice, Quot.sound |
| `SSZPaper.gap_at_fixed_speed_square._simp_1_7` | `SSZWalkDynamics` | `∀ {R : Type u_1} [inst : AddMonoidWithOne R] [CharZero R] (n : ℕ), (↑n + 1 = 0) = False` | propext |
| `SSZPaper.mixed_clock_gap` | `SSZWalkDynamics` | `∀ (x y z : ℝ), 1 - z ^ 2 - (x ^ 2 + y ^ 2) = 2 * (1 - (1 + x ^ 2 + y ^ 2 + z ^ 2) / 2)` | propext, Classical.choice, Quot.sound |
| `SSZPaper.mixed_clock_order` | `SSZWalkDynamics` | `∀ (x y z : ℝ), x ^ 2 + y ^ 2 + z ^ 2 ≤ 1 → x ^ 2 + y ^ 2 ≤ 1 - z ^ 2` | propext, Classical.choice, Quot.sound |
| `SSZPaper.secant_polynomial` | `SSZWalkDynamics` | `∀ (q : ℝ), (1 - q ^ 2 / 2 + q ^ 4 / 24 - q ^ 6 / 720) * (1 + q ^ 2 / 2 + 5 * q ^ 4 / 24 + 61 * q ^ 6 / 720) = 1 - 11 * q ^ 8 / 320 + 7 * q ^ 10 / 2160 - 61 * q ^ 12 / 518400` | propext, Classical.choice, Quot.sound |
| `SSZPaper.variable_coin_work` | `SSZWalkDynamics` | `∀ (C s cq sq ce se v dtheta dq : ℝ), ce = C * cq → sq ^ 2 + cq ^ 2 = 1 → v = C * sq / se → ce * (s * cq / se * dtheta + v * dq) - v * (-s * sq * dtheta + C * cq * dq) = C * s / se * dtheta` | propext, Classical.choice, Quot.sound |
| `SSZPaper.walk_beta_derivative_algebra` | `SSZWalkDynamics` | `∀ (C s cq sq se : ℝ), se ≠ 0 → se ^ 2 = s ^ 2 + C ^ 2 * sq ^ 2 → C * cq / se - C ^ 3 * sq ^ 2 * cq / se ^ 3 = C * s ^ 2 * cq / se ^ 3` | propext, Classical.choice, Quot.sound |
| `SSZPaper.walk_beta_derivative_algebra._simp_1_1` | `SSZWalkDynamics` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 2] [NeZero 2], (2 = 0) = False` | propext |
| `SSZPaper.walk_beta_derivative_algebra._simp_1_2` | `SSZWalkDynamics` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 3] [NeZero 3], (3 = 0) = False` | propext |
| `SSZPaper.walk_beta_derivative_algebra._simp_1_3` | `SSZWalkDynamics` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 4] [NeZero 4], (4 = 0) = False` | propext |
| `SSZPaper.walk_beta_derivative_algebra._simp_1_4` | `SSZWalkDynamics` | `∀ {M₀ : Type u_1} [inst : Mul M₀] [inst_1 : Zero M₀] [NoZeroDivisors M₀] {a b : M₀}, a ≠ 0 → b ≠ 0 → (a * b = 0) = False` | propext |
| `SSZPaper.walk_beta_derivative_algebra._simp_1_5` | `SSZWalkDynamics` | `∀ {M₀ : Type u_1} [inst : MonoidWithZero M₀] {a : M₀} [IsReduced M₀] (n : ℕ), a ≠ 0 → (a ^ n = 0) = False` | propext |
| `SSZPaper.walk_beta_derivative_algebra._simp_1_6` | `SSZWalkDynamics` | `∀ {G₀ : Type u_3} [inst : GroupWithZero G₀] {a : G₀} (n : ℤ), a ≠ 0 → (a ^ n = 0) = False` | propext, Classical.choice, Quot.sound |
| `SSZPaper.walk_beta_derivative_algebra._simp_1_7` | `SSZWalkDynamics` | `∀ {R : Type u_1} [inst : AddMonoidWithOne R] [CharZero R] (n : ℕ), (↑n + 1 = 0) = False` | propext |
| `SSZPaper.walk_mass_shell` | `SSZWalkDynamics` | `∀ (C s q e c : ℝ), c ≠ 0 → e ^ 2 = s ^ 2 + C ^ 2 * q ^ 2 → e ^ 2 - c ^ 2 * (C * q / c) ^ 2 = s ^ 2` | propext, Classical.choice, Quot.sound |
| `SSZPaper.walk_mass_shell._simp_1_1` | `SSZWalkDynamics` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 2] [NeZero 2], (2 = 0) = False` | propext |
| `SSZPaper.walk_mass_shell._simp_1_2` | `SSZWalkDynamics` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 3] [NeZero 3], (3 = 0) = False` | propext |
| `SSZPaper.walk_mass_shell._simp_1_3` | `SSZWalkDynamics` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 4] [NeZero 4], (4 = 0) = False` | propext |
| `SSZPaper.walk_mass_shell._simp_1_4` | `SSZWalkDynamics` | `∀ {M₀ : Type u_1} [inst : Mul M₀] [inst_1 : Zero M₀] [NoZeroDivisors M₀] {a b : M₀}, a ≠ 0 → b ≠ 0 → (a * b = 0) = False` | propext |
| `SSZPaper.walk_mass_shell._simp_1_5` | `SSZWalkDynamics` | `∀ {M₀ : Type u_1} [inst : MonoidWithZero M₀] {a : M₀} [IsReduced M₀] (n : ℕ), a ≠ 0 → (a ^ n = 0) = False` | propext |
| `SSZPaper.walk_mass_shell._simp_1_6` | `SSZWalkDynamics` | `∀ {G₀ : Type u_3} [inst : GroupWithZero G₀] {a : G₀} (n : ℤ), a ≠ 0 → (a ^ n = 0) = False` | propext, Classical.choice, Quot.sound |
| `SSZPaper.walk_mass_shell._simp_1_7` | `SSZWalkDynamics` | `∀ {R : Type u_1} [inst : AddMonoidWithOne R] [CharZero R] (n : ℕ), (↑n + 1 = 0) = False` | propext |
| `SSZPaper.walk_sine_identity` | `SSZWalkDynamics` | `∀ (C s cq sq ce se : ℝ), C ^ 2 + s ^ 2 = 1 → cq ^ 2 + sq ^ 2 = 1 → ce ^ 2 + se ^ 2 = 1 → ce = C * cq → se ^ 2 = s ^ 2 + C ^ 2 * sq ^ 2` | propext, Classical.choice, Quot.sound |

## SSZ-Uhr – SSZ: Traversal-Uhr und innere Segmentierung

| Satz | Modul | Elaborierter Typ | Axiome |
|---|---|---|---|
| `BandLimit.dispersion` | `BandLimit` | `∀ (a b : ℝ), Filter.Tendsto (fun t => Real.arccos (Real.cos (a * t) * Real.cos (b * t)) / t) (nhdsWithin 0 (Set.Ioi 0)) (nhds √(a ^ 2 + b ^ 2))` | propext, Classical.choice, Quot.sound |
| `BandLimit.dispersion._simp_1_1` | `BandLimit` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 2] [NeZero 2], (2 = 0) = False` | propext |
| `BandLimit.dispersion._simp_1_2` | `BandLimit` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 3] [NeZero 3], (3 = 0) = False` | propext |
| `BandLimit.dispersion._simp_1_3` | `BandLimit` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 4] [NeZero 4], (4 = 0) = False` | propext |
| `BandLimit.dispersion._simp_1_4` | `BandLimit` | `∀ {M₀ : Type u_1} [inst : Mul M₀] [inst_1 : Zero M₀] [NoZeroDivisors M₀] {a b : M₀}, a ≠ 0 → b ≠ 0 → (a * b = 0) = False` | propext |
| `BandLimit.dispersion._simp_1_5` | `BandLimit` | `∀ {M₀ : Type u_1} [inst : MonoidWithZero M₀] {a : M₀} [IsReduced M₀] (n : ℕ), a ≠ 0 → (a ^ n = 0) = False` | propext |
| `BandLimit.dispersion._simp_1_6` | `BandLimit` | `∀ {G₀ : Type u_3} [inst : GroupWithZero G₀] {a : G₀} (n : ℤ), a ≠ 0 → (a ^ n = 0) = False` | propext, Classical.choice, Quot.sound |
| `BandLimit.dispersion._simp_1_7` | `BandLimit` | `∀ {R : Type u_1} [inst : AddMonoidWithOne R] [CharZero R] (n : ℕ), (↑n + 1 = 0) = False` | propext |
| `_private.BandLimit.0.BandLimit.halfSq` | `BandLimit` | `∀ (u : ℝ), 2 * (1 - Real.cos u) = u ^ 2 * Real.sinc (u / 2) ^ 2` | propext, Classical.choice, Quot.sound |
| `InnerSegmentation.M_sym.eq_1` | `ComovingPhaseAndSymmetry` | `∀ (q : ℝ), InnerSegmentation.M_sym q = (InnerSegmentation.S_half q).conjTranspose * InnerSegmentation.sigmaX * InnerSegmentation.S_half q` | propext, Classical.choice, Quot.sound |
| `InnerSegmentation.M_sym_eq_rotated_pauli` | `ComovingPhaseAndSymmetry` | `∀ (q : ℝ), InnerSegmentation.M_sym q = ↑(Real.cos q) • InnerSegmentation.sigmaX - ↑(Real.sin q) • InnerSegmentation.sigmaY` | propext, Classical.choice, Quot.sound |
| `InnerSegmentation.S_half._proof_1` | `ComovingPhaseAndSymmetry` | `(1 + 1).AtLeastTwo` | propext |
| `InnerSegmentation.S_half.eq_1` | `ComovingPhaseAndSymmetry` | `∀ (q : ℝ), InnerSegmentation.S_half q = Matrix.diagonal ![Complex.exp (-(Complex.I * (↑q / 2))), Complex.exp (Complex.I * (↑q / 2))]` | propext, Classical.choice, Quot.sound |
| `InnerSegmentation.S_half_unitary` | `ComovingPhaseAndSymmetry` | `∀ (q : ℝ), (InnerSegmentation.S_half q).conjTranspose * InnerSegmentation.S_half q = 1 ∧ InnerSegmentation.S_half q * (InnerSegmentation.S_half q).conjTranspose = 1` | propext, Classical.choice, Quot.sound |
| `InnerSegmentation.U_sym_eigenstate_bloch_and_mass_invariance` | `ComovingPhaseAndSymmetry` | `∀ {θ : ℝ}, 0 < θ → θ < Real.pi / 2 → ∀ (q : ℝ), have v := InnerSegmentation.vSym θ q; have S := Complex.normSq (v 0) + Complex.normSq (v 1); have J := Complex.normSq (v 0) - Complex.normSq (v 1); have sx := 2 * ((starRingEnd ℂ) (v 0) * v 1).re / S; have sy := 2 * ((starRingEnd ℂ) (v 0) * v 1).im / S; have mExp := (star v ⬝ᵥ (InnerSegmentation.M_sym q).mulVec v).re / S; (InnerSegmentation.U_sym θ q).mulVec v = Complex.exp (-Complex.I * ↑(InnerSegmentation.eps θ q)) • v ∧ 0 < S ∧ J / S = InnerSegmentation.betaG θ q ∧ √(S ^ 2 - J ^ 2) / S = InnerSegmentation.dSR θ q ∧ sx = InnerSegmentation.dSR θ q ∧ sy = 0 ∧ mExp = InnerSegmentation.dGap θ q` | propext, Classical.choice, Quot.sound |
| `InnerSegmentation.U_sym_eigenstate_bloch_and_mass_invariance._simp_1_3` | `ComovingPhaseAndSymmetry` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 2] [NeZero 2], (2 = 0) = False` | propext |
| `InnerSegmentation.U_sym_eigenstate_bloch_and_mass_invariance._simp_1_4` | `ComovingPhaseAndSymmetry` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 3] [NeZero 3], (3 = 0) = False` | propext |
| `InnerSegmentation.U_sym_eigenstate_bloch_and_mass_invariance._simp_1_5` | `ComovingPhaseAndSymmetry` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 4] [NeZero 4], (4 = 0) = False` | propext |
| `InnerSegmentation.U_sym_eigenstate_bloch_and_mass_invariance._simp_1_6` | `ComovingPhaseAndSymmetry` | `∀ {M₀ : Type u_1} [inst : Mul M₀] [inst_1 : Zero M₀] [NoZeroDivisors M₀] {a b : M₀}, a ≠ 0 → b ≠ 0 → (a * b = 0) = False` | propext |
| `InnerSegmentation.U_sym_eigenstate_bloch_and_mass_invariance._simp_1_7` | `ComovingPhaseAndSymmetry` | `∀ {M₀ : Type u_1} [inst : MonoidWithZero M₀] {a : M₀} [IsReduced M₀] (n : ℕ), a ≠ 0 → (a ^ n = 0) = False` | propext |
| `InnerSegmentation.U_sym_eigenstate_bloch_and_mass_invariance._simp_1_8` | `ComovingPhaseAndSymmetry` | `∀ {G₀ : Type u_3} [inst : GroupWithZero G₀] {a : G₀} (n : ℤ), a ≠ 0 → (a ^ n = 0) = False` | propext, Classical.choice, Quot.sound |
| `InnerSegmentation.U_sym_eigenstate_bloch_and_mass_invariance._simp_1_9` | `ComovingPhaseAndSymmetry` | `∀ {R : Type u_1} [inst : AddMonoidWithOne R] [CharZero R] (n : ℕ), (↑n + 1 = 0) = False` | propext |
| `InnerSegmentation.U_sym_unitary_conj` | `ComovingPhaseAndSymmetry` | `∀ (θ q : ℝ), InnerSegmentation.U_sym θ q = (InnerSegmentation.S_half q).conjTranspose * InnerSegmentation.U_phys θ q * InnerSegmentation.S_half q` | propext, Classical.choice, Quot.sound |
| `InnerSegmentation.abs_beta_lt_cos_iff` | `ComovingPhaseAndSymmetry` | `∀ {θ β : ℝ}, \|β\| < 1 → 0 ≤ θ → θ < Real.pi / 2 → (\|β\| < Real.cos θ ↔ \|InnerSegmentation.uParam β * Real.tan θ\| < 1) ∧ (\|β\| < Real.cos θ ↔ InnerSegmentation.gammaV β * Real.sin θ < 1)` | propext, Classical.choice, Quot.sound |
| `InnerSegmentation.comovingPhaseSmooth.eq_1` | `ComovingPhaseAndSymmetry` | `∀ (θ β : ℝ), InnerSegmentation.comovingPhaseSmooth θ β = Real.arcsin (InnerSegmentation.gammaV β * Real.sin θ) - β * InnerSegmentation.qStar θ β` | propext, Classical.choice, Quot.sound |
| `InnerSegmentation.comovingPhase_integral` | `ComovingPhaseAndSymmetry` | `∀ {θ β : ℝ}, \|β\| < 1 → 0 ≤ θ → θ < Real.pi / 2 → \|β\| < Real.cos θ → InnerSegmentation.comovingPhase θ β = 1 / InnerSegmentation.gammaV β * ∫ (s : ℝ) in 0..θ, √(1 - (InnerSegmentation.uParam β * Real.tan s) ^ 2)` | propext, Classical.choice, Quot.sound |
| `InnerSegmentation.comovingPhase_three_clock_comparison` | `ComovingPhaseAndSymmetry` | `∀ {θ β : ℝ}, \|β\| < 1 → 0 < θ → θ < Real.pi / 2 → \|β\| < Real.cos θ → InnerSegmentation.comovingPhase θ β ≤ θ / InnerSegmentation.gammaV β * (1 - InnerSegmentation.uParam β ^ 2 * θ ^ 2 / 6) ∧ InnerSegmentation.dGap θ (InnerSegmentation.qStar θ β) / InnerSegmentation.dSR θ (InnerSegmentation.qStar θ β) ≤ 1 - InnerSegmentation.uParam β ^ 2 * θ ^ 2 / 2 ∧ ∫ (s : ℝ) in 0..θ, 1 - InnerSegmentation.uParam β ^ 2 * s ^ 2 / 2 - (InnerSegmentation.uParam β ^ 2 / 3 + InnerSegmentation.uParam β ^ 4 / 8) * s ^ 4 = θ * (1 - InnerSegmentation.uParam β ^ 2 * θ ^ 2 / 6 - (InnerSegmentation.uParam β ^ 2 / 15 + InnerSegmentation.uParam β ^ 4 / 40) * θ ^ 4)` | propext, Classical.choice, Quot.sound |
| `InnerSegmentation.hasDerivAt_comovingPhase` | `ComovingPhaseAndSymmetry` | `∀ {s β : ℝ}, \|β\| < 1 → 0 < s → s < Real.pi / 2 → \|β\| < Real.cos s → HasDerivAt (fun t => InnerSegmentation.comovingPhase t β) (1 / InnerSegmentation.gammaV β * √(1 - (InnerSegmentation.uParam β * Real.tan s) ^ 2)) s` | propext, Classical.choice, Quot.sound |
| `InnerSegmentation.hasDerivAt_comovingPhaseSmooth` | `ComovingPhaseAndSymmetry` | `∀ {s β : ℝ}, \|β\| < 1 → 0 ≤ s → s < Real.pi / 2 → \|β\| < Real.cos s → HasDerivAt (fun t => InnerSegmentation.comovingPhaseSmooth t β) (1 / InnerSegmentation.gammaV β * √(1 - (InnerSegmentation.uParam β * Real.tan s) ^ 2)) s` | propext, Classical.choice, Quot.sound |
| `InnerSegmentation.hasDerivAt_comovingPhaseSmooth._simp_1_2` | `ComovingPhaseAndSymmetry` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 2] [NeZero 2], (2 = 0) = False` | propext |
| `InnerSegmentation.hasDerivAt_comovingPhaseSmooth._simp_1_3` | `ComovingPhaseAndSymmetry` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 3] [NeZero 3], (3 = 0) = False` | propext |
| `InnerSegmentation.hasDerivAt_comovingPhaseSmooth._simp_1_4` | `ComovingPhaseAndSymmetry` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 4] [NeZero 4], (4 = 0) = False` | propext |
| `InnerSegmentation.hasDerivAt_comovingPhaseSmooth._simp_1_5` | `ComovingPhaseAndSymmetry` | `∀ {M₀ : Type u_1} [inst : Mul M₀] [inst_1 : Zero M₀] [NoZeroDivisors M₀] {a b : M₀}, a ≠ 0 → b ≠ 0 → (a * b = 0) = False` | propext |
| `InnerSegmentation.hasDerivAt_comovingPhaseSmooth._simp_1_6` | `ComovingPhaseAndSymmetry` | `∀ {M₀ : Type u_1} [inst : MonoidWithZero M₀] {a : M₀} [IsReduced M₀] (n : ℕ), a ≠ 0 → (a ^ n = 0) = False` | propext |
| `InnerSegmentation.hasDerivAt_comovingPhaseSmooth._simp_1_7` | `ComovingPhaseAndSymmetry` | `∀ {G₀ : Type u_3} [inst : GroupWithZero G₀] {a : G₀} (n : ℤ), a ≠ 0 → (a ^ n = 0) = False` | propext, Classical.choice, Quot.sound |
| `InnerSegmentation.hasDerivAt_comovingPhaseSmooth._simp_1_8` | `ComovingPhaseAndSymmetry` | `∀ {R : Type u_1} [inst : AddMonoidWithOne R] [CharZero R] (n : ℕ), (↑n + 1 = 0) = False` | propext |
| `InnerSegmentation.qStar.eq_1` | `ComovingPhaseAndSymmetry` | `∀ (θ β : ℝ), InnerSegmentation.qStar θ β = Real.arcsin (InnerSegmentation.uParam β * Real.tan θ)` | propext, Classical.choice, Quot.sound |
| `InnerSegmentation.qStar_and_eps_identity` | `ComovingPhaseAndSymmetry` | `∀ {θ β : ℝ}, \|β\| < 1 → 0 ≤ θ → θ < Real.pi / 2 → \|β\| < Real.cos θ → Real.cos (InnerSegmentation.qStar θ β) = √(1 - (InnerSegmentation.uParam β * Real.tan θ) ^ 2) ∧ InnerSegmentation.eps θ (InnerSegmentation.qStar θ β) = Real.arcsin (InnerSegmentation.gammaV β * Real.sin θ) ∧ (0 < θ → InnerSegmentation.betaG θ (InnerSegmentation.qStar θ β) = β)` | propext, Classical.choice, Quot.sound |
| `InnerSegmentation.qStar_and_eps_identity._simp_1_1` | `ComovingPhaseAndSymmetry` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 2] [NeZero 2], (2 = 0) = False` | propext |
| `InnerSegmentation.qStar_and_eps_identity._simp_1_2` | `ComovingPhaseAndSymmetry` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 3] [NeZero 3], (3 = 0) = False` | propext |
| `InnerSegmentation.qStar_and_eps_identity._simp_1_3` | `ComovingPhaseAndSymmetry` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 4] [NeZero 4], (4 = 0) = False` | propext |
| `InnerSegmentation.qStar_and_eps_identity._simp_1_4` | `ComovingPhaseAndSymmetry` | `∀ {M₀ : Type u_1} [inst : Mul M₀] [inst_1 : Zero M₀] [NoZeroDivisors M₀] {a b : M₀}, a ≠ 0 → b ≠ 0 → (a * b = 0) = False` | propext |
| `InnerSegmentation.qStar_and_eps_identity._simp_1_5` | `ComovingPhaseAndSymmetry` | `∀ {M₀ : Type u_1} [inst : MonoidWithZero M₀] {a : M₀} [IsReduced M₀] (n : ℕ), a ≠ 0 → (a ^ n = 0) = False` | propext |
| `InnerSegmentation.qStar_and_eps_identity._simp_1_6` | `ComovingPhaseAndSymmetry` | `∀ {G₀ : Type u_3} [inst : GroupWithZero G₀] {a : G₀} (n : ℤ), a ≠ 0 → (a ^ n = 0) = False` | propext, Classical.choice, Quot.sound |
| `InnerSegmentation.qStar_and_eps_identity._simp_1_7` | `ComovingPhaseAndSymmetry` | `∀ {R : Type u_1} [inst : AddMonoidWithOne R] [CharZero R] (n : ℕ), (↑n + 1 = 0) = False` | propext |
| `InnerSegmentation.vSym.eq_1` | `ComovingPhaseAndSymmetry` | `∀ (θ q : ℝ), InnerSegmentation.vSym θ q = (InnerSegmentation.S_half q).conjTranspose.mulVec (InnerSegmentation.vPlus θ q)` | propext, Classical.choice, Quot.sound |
| `_private.ComovingPhaseAndSymmetry.0.InnerSegmentation.conj_exp_I_half` | `ComovingPhaseAndSymmetry` | `∀ (q : ℝ), (starRingEnd ℂ) (Complex.exp (Complex.I * (↑q / 2))) = Complex.exp (-(Complex.I * (↑q / 2)))` | propext, Classical.choice, Quot.sound |
| `_private.ComovingPhaseAndSymmetry.0.InnerSegmentation.conj_exp_neg_I_half` | `ComovingPhaseAndSymmetry` | `∀ (q : ℝ), (starRingEnd ℂ) (Complex.exp (-(Complex.I * (↑q / 2)))) = Complex.exp (Complex.I * (↑q / 2))` | propext, Classical.choice, Quot.sound |
| `_private.ComovingPhaseAndSymmetry.0.InnerSegmentation.gammaV_pos` | `ComovingPhaseAndSymmetry` | `∀ {β : ℝ}, \|β\| < 1 → 0 < InnerSegmentation.gammaV β` | propext, Classical.choice, Quot.sound |
| `_private.ComovingPhaseAndSymmetry.0.InnerSegmentation.normSq_exp_I_half` | `ComovingPhaseAndSymmetry` | `∀ (q : ℝ), Complex.normSq (Complex.exp (Complex.I * (↑q / 2))) = 1` | propext, Classical.choice, Quot.sound |
| `_private.ComovingPhaseAndSymmetry.0.InnerSegmentation.normSq_exp_neg_I_half` | `ComovingPhaseAndSymmetry` | `∀ (q : ℝ), Complex.normSq (Complex.exp (-(Complex.I * (↑q / 2)))) = 1` | propext, Classical.choice, Quot.sound |
| `_private.ComovingPhaseAndSymmetry.0.InnerSegmentation.one_add_u_sq` | `ComovingPhaseAndSymmetry` | `∀ {β : ℝ}, \|β\| < 1 → 1 + InnerSegmentation.uParam β ^ 2 = InnerSegmentation.gammaV β ^ 2` | propext, Classical.choice, Quot.sound |
| `_private.ComovingPhaseAndSymmetry.0.InnerSegmentation.one_sub_beta_sq_pos` | `ComovingPhaseAndSymmetry` | `∀ {β : ℝ}, \|β\| < 1 → 0 < 1 - β ^ 2` | propext, Classical.choice, Quot.sound |
| `InnerSegmentation.U_phys.eq_1` | `FiniteTraversalClock` | `∀ (θ q : ℝ), InnerSegmentation.U_phys θ q = Matrix.diagonal ![Complex.exp (-Complex.I * ↑q), Complex.exp (Complex.I * ↑q)] * ReferenceQuantumWalk.coin θ` | propext, Classical.choice, Quot.sound |
| `InnerSegmentation.abs_cos_mul_cos_lt_one` | `FiniteTraversalClock` | `∀ {θ : ℝ}, 0 < θ → θ < Real.pi / 2 → ∀ (q : ℝ), \|Real.cos θ * Real.cos q\| < 1` | propext, Classical.choice, Quot.sound |
| `InnerSegmentation.cos_eps` | `FiniteTraversalClock` | `∀ {θ : ℝ}, 0 < θ → θ < Real.pi / 2 → ∀ (q : ℝ), Real.cos (InnerSegmentation.eps θ q) = Real.cos θ * Real.cos q` | propext, Classical.choice, Quot.sound |
| `InnerSegmentation.dGap_continuum_limit` | `FiniteTraversalClock` | `∀ {θ : ℝ}, 0 < θ → θ < Real.pi / 2 → Filter.Tendsto (fun q => InnerSegmentation.dGap θ q / InnerSegmentation.dSR θ q) (nhds 0) (nhds 1)` | propext, Classical.choice, Quot.sound |
| `InnerSegmentation.dGap_div_dSR` | `FiniteTraversalClock` | `∀ {θ : ℝ}, 0 < θ → θ < Real.pi / 2 → ∀ (q : ℝ), InnerSegmentation.dGap θ q / InnerSegmentation.dSR θ q = Real.cos q` | propext, Classical.choice, Quot.sound |
| `InnerSegmentation.dGap_div_dSR._simp_1_1` | `FiniteTraversalClock` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 2] [NeZero 2], (2 = 0) = False` | propext |
| `InnerSegmentation.dGap_div_dSR._simp_1_2` | `FiniteTraversalClock` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 3] [NeZero 3], (3 = 0) = False` | propext |
| `InnerSegmentation.dGap_div_dSR._simp_1_3` | `FiniteTraversalClock` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 4] [NeZero 4], (4 = 0) = False` | propext |
| `InnerSegmentation.dGap_div_dSR._simp_1_4` | `FiniteTraversalClock` | `∀ {M₀ : Type u_1} [inst : Mul M₀] [inst_1 : Zero M₀] [NoZeroDivisors M₀] {a b : M₀}, a ≠ 0 → b ≠ 0 → (a * b = 0) = False` | propext |
| `InnerSegmentation.dGap_div_dSR._simp_1_5` | `FiniteTraversalClock` | `∀ {M₀ : Type u_1} [inst : MonoidWithZero M₀] {a : M₀} [IsReduced M₀] (n : ℕ), a ≠ 0 → (a ^ n = 0) = False` | propext |
| `InnerSegmentation.dGap_div_dSR._simp_1_6` | `FiniteTraversalClock` | `∀ {G₀ : Type u_3} [inst : GroupWithZero G₀] {a : G₀} (n : ℤ), a ≠ 0 → (a ^ n = 0) = False` | propext, Classical.choice, Quot.sound |
| `InnerSegmentation.dGap_div_dSR._simp_1_7` | `FiniteTraversalClock` | `∀ {R : Type u_1} [inst : AddMonoidWithOne R] [CharZero R] (n : ℕ), (↑n + 1 = 0) = False` | propext |
| `InnerSegmentation.dGap_eq_dSR_mul_cos` | `FiniteTraversalClock` | `∀ {θ : ℝ}, 0 < θ → θ < Real.pi / 2 → ∀ (q : ℝ), InnerSegmentation.dGap θ q = InnerSegmentation.dSR θ q * Real.cos q` | propext, Classical.choice, Quot.sound |
| `InnerSegmentation.dGap_fixed_velocity` | `FiniteTraversalClock` | `∀ {θ : ℝ}, 0 < θ → θ < Real.pi / 2 → ∀ (q : ℝ), Real.sin q = InnerSegmentation.betaG θ q / InnerSegmentation.dSR θ q * Real.tan θ ∧ \|InnerSegmentation.betaG θ q\| ≤ Real.cos θ ∧ (0 ≤ Real.cos q → InnerSegmentation.dGap θ q / InnerSegmentation.dSR θ q = √(1 - (InnerSegmentation.betaG θ q / InnerSegmentation.dSR θ q) ^ 2 * Real.tan θ ^ 2))` | propext, Classical.choice, Quot.sound |
| `InnerSegmentation.dGap_fixed_velocity._simp_1_1` | `FiniteTraversalClock` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 2] [NeZero 2], (2 = 0) = False` | propext |
| `InnerSegmentation.dGap_fixed_velocity._simp_1_2` | `FiniteTraversalClock` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 3] [NeZero 3], (3 = 0) = False` | propext |
| `InnerSegmentation.dGap_fixed_velocity._simp_1_3` | `FiniteTraversalClock` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 4] [NeZero 4], (4 = 0) = False` | propext |
| `InnerSegmentation.dGap_fixed_velocity._simp_1_4` | `FiniteTraversalClock` | `∀ {M₀ : Type u_1} [inst : Mul M₀] [inst_1 : Zero M₀] [NoZeroDivisors M₀] {a b : M₀}, a ≠ 0 → b ≠ 0 → (a * b = 0) = False` | propext |
| `InnerSegmentation.dGap_fixed_velocity._simp_1_5` | `FiniteTraversalClock` | `∀ {M₀ : Type u_1} [inst : MonoidWithZero M₀] {a : M₀} [IsReduced M₀] (n : ℕ), a ≠ 0 → (a ^ n = 0) = False` | propext |
| `InnerSegmentation.dGap_fixed_velocity._simp_1_6` | `FiniteTraversalClock` | `∀ {G₀ : Type u_3} [inst : GroupWithZero G₀] {a : G₀} (n : ℤ), a ≠ 0 → (a ^ n = 0) = False` | propext, Classical.choice, Quot.sound |
| `InnerSegmentation.dGap_fixed_velocity._simp_1_7` | `FiniteTraversalClock` | `∀ {R : Type u_1} [inst : AddMonoidWithOne R] [CharZero R] (n : ℕ), (↑n + 1 = 0) = False` | propext |
| `InnerSegmentation.dGap_ratio_taylor_bounds` | `FiniteTraversalClock` | `∀ {θ : ℝ}, 0 < θ → θ < Real.pi / 2 → ∀ (q : ℝ), 1 - q ^ 2 / 2 ≤ InnerSegmentation.dGap θ q / InnerSegmentation.dSR θ q ∧ InnerSegmentation.dGap θ q / InnerSegmentation.dSR θ q ≤ 1 - q ^ 2 / 2 + q ^ 4 / 24` | propext, Classical.choice, Quot.sound |
| `InnerSegmentation.dGap_ratio_taylor_bounds._simp_1_1` | `FiniteTraversalClock` | `∀ {R : Type u_1} [inst : AddMonoidWithOne R] [CharZero R] (n : ℕ) [inst_2 : n.AtLeastTwo], (OfNat.ofNat n = 0) = False` | propext |
| `InnerSegmentation.dSR_eq_sin_div_sin` | `FiniteTraversalClock` | `∀ {θ : ℝ}, 0 < θ → θ < Real.pi / 2 → ∀ (q : ℝ), InnerSegmentation.dSR θ q = Real.sin θ / Real.sin (InnerSegmentation.eps θ q)` | propext, Classical.choice, Quot.sound |
| `InnerSegmentation.dSR_pos` | `FiniteTraversalClock` | `∀ {θ : ℝ}, 0 < θ → θ < Real.pi / 2 → ∀ (q : ℝ), 0 < InnerSegmentation.dSR θ q` | propext, Classical.choice, Quot.sound |
| `InnerSegmentation.hasDerivAt_eps_q` | `FiniteTraversalClock` | `∀ {θ : ℝ}, 0 < θ → θ < Real.pi / 2 → ∀ (q : ℝ), HasDerivAt (fun x => InnerSegmentation.eps θ x) (InnerSegmentation.betaG θ q) q` | propext, Classical.choice, Quot.sound |
| `InnerSegmentation.hasDerivAt_eps_theta` | `FiniteTraversalClock` | `∀ {θ : ℝ}, 0 < θ → θ < Real.pi / 2 → ∀ (q : ℝ), HasDerivAt (fun t => InnerSegmentation.eps t q) (InnerSegmentation.dGap θ q) θ` | propext, Classical.choice, Quot.sound |
| `InnerSegmentation.hasDerivAt_omega_alpha` | `FiniteTraversalClock` | `∀ {τ c α k : ℝ}, 0 < τ → 0 < α * τ → α * τ < Real.pi / 2 → HasDerivAt (fun α' => InnerSegmentation.omega τ c α' k) (InnerSegmentation.dGap (α * τ) (c * τ * k)) α` | propext, Classical.choice, Quot.sound |
| `InnerSegmentation.hasDerivAt_omega_alpha._simp_1_1` | `FiniteTraversalClock` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 2] [NeZero 2], (2 = 0) = False` | propext |
| `InnerSegmentation.hasDerivAt_omega_alpha._simp_1_2` | `FiniteTraversalClock` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 3] [NeZero 3], (3 = 0) = False` | propext |
| `InnerSegmentation.hasDerivAt_omega_alpha._simp_1_3` | `FiniteTraversalClock` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 4] [NeZero 4], (4 = 0) = False` | propext |
| `InnerSegmentation.hasDerivAt_omega_alpha._simp_1_4` | `FiniteTraversalClock` | `∀ {M₀ : Type u_1} [inst : Mul M₀] [inst_1 : Zero M₀] [NoZeroDivisors M₀] {a b : M₀}, a ≠ 0 → b ≠ 0 → (a * b = 0) = False` | propext |
| `InnerSegmentation.hasDerivAt_omega_alpha._simp_1_5` | `FiniteTraversalClock` | `∀ {M₀ : Type u_1} [inst : MonoidWithZero M₀] {a : M₀} [IsReduced M₀] (n : ℕ), a ≠ 0 → (a ^ n = 0) = False` | propext |
| `InnerSegmentation.hasDerivAt_omega_alpha._simp_1_6` | `FiniteTraversalClock` | `∀ {G₀ : Type u_3} [inst : GroupWithZero G₀] {a : G₀} (n : ℤ), a ≠ 0 → (a ^ n = 0) = False` | propext, Classical.choice, Quot.sound |
| `InnerSegmentation.hasDerivAt_omega_alpha._simp_1_7` | `FiniteTraversalClock` | `∀ {R : Type u_1} [inst : AddMonoidWithOne R] [CharZero R] (n : ℕ), (↑n + 1 = 0) = False` | propext |
| `InnerSegmentation.hasDerivAt_omega_k` | `FiniteTraversalClock` | `∀ {τ c α k : ℝ}, 0 < τ → 0 < α * τ → α * τ < Real.pi / 2 → HasDerivAt (fun k' => InnerSegmentation.omega τ c α k') (c * InnerSegmentation.betaG (α * τ) (c * τ * k)) k` | propext, Classical.choice, Quot.sound |
| `InnerSegmentation.hasDerivAt_omega_k._simp_1_1` | `FiniteTraversalClock` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 2] [NeZero 2], (2 = 0) = False` | propext |
| `InnerSegmentation.hasDerivAt_omega_k._simp_1_2` | `FiniteTraversalClock` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 3] [NeZero 3], (3 = 0) = False` | propext |
| `InnerSegmentation.hasDerivAt_omega_k._simp_1_3` | `FiniteTraversalClock` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 4] [NeZero 4], (4 = 0) = False` | propext |
| `InnerSegmentation.hasDerivAt_omega_k._simp_1_4` | `FiniteTraversalClock` | `∀ {M₀ : Type u_1} [inst : Mul M₀] [inst_1 : Zero M₀] [NoZeroDivisors M₀] {a b : M₀}, a ≠ 0 → b ≠ 0 → (a * b = 0) = False` | propext |
| `InnerSegmentation.hasDerivAt_omega_k._simp_1_5` | `FiniteTraversalClock` | `∀ {M₀ : Type u_1} [inst : MonoidWithZero M₀] {a : M₀} [IsReduced M₀] (n : ℕ), a ≠ 0 → (a ^ n = 0) = False` | propext |
| `InnerSegmentation.hasDerivAt_omega_k._simp_1_6` | `FiniteTraversalClock` | `∀ {G₀ : Type u_3} [inst : GroupWithZero G₀] {a : G₀} (n : ℤ), a ≠ 0 → (a ^ n = 0) = False` | propext, Classical.choice, Quot.sound |
| `InnerSegmentation.hasDerivAt_omega_k._simp_1_7` | `FiniteTraversalClock` | `∀ {R : Type u_1} [inst : AddMonoidWithOne R] [CharZero R] (n : ℕ), (↑n + 1 = 0) = False` | propext |
| `InnerSegmentation.legendre_envelope_fixed_vg` | `FiniteTraversalClock` | `∀ {τ c α v_g : ℝ} {k : ℝ → ℝ} {dk : ℝ}, 0 < τ → 0 < α * τ → α * τ < Real.pi / 2 → HasDerivAt k dk α → c * InnerSegmentation.betaG (α * τ) (c * τ * k α) = v_g → HasDerivAt (fun α' => InnerSegmentation.omega τ c α' (k α') - k α' * v_g) (InnerSegmentation.dGap (α * τ) (c * τ * k α)) α` | propext, Classical.choice, Quot.sound |
| `InnerSegmentation.legendre_envelope_fixed_vg._simp_1_1` | `FiniteTraversalClock` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 2] [NeZero 2], (2 = 0) = False` | propext |
| `InnerSegmentation.legendre_envelope_fixed_vg._simp_1_2` | `FiniteTraversalClock` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 3] [NeZero 3], (3 = 0) = False` | propext |
| `InnerSegmentation.legendre_envelope_fixed_vg._simp_1_3` | `FiniteTraversalClock` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 4] [NeZero 4], (4 = 0) = False` | propext |
| `InnerSegmentation.legendre_envelope_fixed_vg._simp_1_4` | `FiniteTraversalClock` | `∀ {M₀ : Type u_1} [inst : Mul M₀] [inst_1 : Zero M₀] [NoZeroDivisors M₀] {a b : M₀}, a ≠ 0 → b ≠ 0 → (a * b = 0) = False` | propext |
| `InnerSegmentation.legendre_envelope_fixed_vg._simp_1_5` | `FiniteTraversalClock` | `∀ {M₀ : Type u_1} [inst : MonoidWithZero M₀] {a : M₀} [IsReduced M₀] (n : ℕ), a ≠ 0 → (a ^ n = 0) = False` | propext |
| `InnerSegmentation.legendre_envelope_fixed_vg._simp_1_6` | `FiniteTraversalClock` | `∀ {G₀ : Type u_3} [inst : GroupWithZero G₀] {a : G₀} (n : ℤ), a ≠ 0 → (a ^ n = 0) = False` | propext, Classical.choice, Quot.sound |
| `InnerSegmentation.legendre_envelope_fixed_vg._simp_1_7` | `FiniteTraversalClock` | `∀ {R : Type u_1} [inst : AddMonoidWithOne R] [CharZero R] (n : ℕ), (↑n + 1 = 0) = False` | propext |
| `InnerSegmentation.one_sub_cos_mul_cos_sq_pos` | `FiniteTraversalClock` | `∀ {θ : ℝ}, 0 < θ → θ < Real.pi / 2 → ∀ (q : ℝ), 0 < 1 - (Real.cos θ * Real.cos q) ^ 2` | propext, Classical.choice, Quot.sound |
| `InnerSegmentation.secant_taylor_sixth_order` | `FiniteTraversalClock` | `∀ (q : ℝ), (1 - q ^ 2 / 2 + q ^ 4 / 24 - q ^ 6 / 720) * (1 + q ^ 2 / 2 + 5 * q ^ 4 / 24 + 61 * q ^ 6 / 720) = 1 - 11 * q ^ 8 / 320 + 7 * q ^ 10 / 2160 - 61 * q ^ 12 / 518400` | propext, Classical.choice, Quot.sound |
| `InnerSegmentation.sin_eps_eq_sqrt` | `FiniteTraversalClock` | `∀ (θ q : ℝ), Real.sin (InnerSegmentation.eps θ q) = √(1 - (Real.cos θ * Real.cos q) ^ 2)` | propext, Classical.choice, Quot.sound |
| `InnerSegmentation.sin_eps_pos` | `FiniteTraversalClock` | `∀ {θ : ℝ}, 0 < θ → θ < Real.pi / 2 → ∀ (q : ℝ), 0 < Real.sin (InnerSegmentation.eps θ q)` | propext, Classical.choice, Quot.sound |
| `InnerSegmentation.sin_eps_sq` | `FiniteTraversalClock` | `∀ {θ : ℝ}, 0 < θ → θ < Real.pi / 2 → ∀ (q : ℝ), Real.sin (InnerSegmentation.eps θ q) ^ 2 = 1 - (Real.cos θ * Real.cos q) ^ 2` | propext, Classical.choice, Quot.sound |
| `InnerSegmentation.sin_eps_sq_sub_beta_num` | `FiniteTraversalClock` | `∀ {θ : ℝ}, 0 < θ → θ < Real.pi / 2 → ∀ (q : ℝ), Real.sin (InnerSegmentation.eps θ q) ^ 2 - (Real.cos θ * Real.sin q) ^ 2 = Real.sin θ ^ 2` | propext, Classical.choice, Quot.sound |
| `InnerSegmentation.vPlus.eq_1` | `FiniteTraversalClock` | `∀ (θ q : ℝ), InnerSegmentation.vPlus θ q = ![Complex.I * Complex.exp (-Complex.I * ↑q) * ↑(Real.sin θ), Complex.exp (-Complex.I * ↑q) * ↑(Real.cos θ) - Complex.exp (-Complex.I * ↑(InnerSegmentation.eps θ q))]` | propext, Classical.choice, Quot.sound |
| `InnerSegmentation.walk_density_ratio` | `FiniteTraversalClock` | `∀ {θ : ℝ}, 0 < θ → θ < Real.pi / 2 → ∀ {q : ℝ}, Real.cos q ≠ 0 → 1 / InnerSegmentation.dGap θ q / (1 / InnerSegmentation.dSR θ q) = 1 / Real.cos q` | propext, Classical.choice, Quot.sound |
| `InnerSegmentation.walk_eigenstate_bloch_trinity` | `FiniteTraversalClock` | `∀ {θ : ℝ}, 0 < θ → θ < Real.pi / 2 → ∀ (q : ℝ), have v := InnerSegmentation.vPlus θ q; have ρp := Complex.normSq (v 0); have ρm := Complex.normSq (v 1); have S := ρp + ρm; have J := ρp - ρm; have sx := 2 * ((starRingEnd ℂ) (v 0) * v 1).re / S; have sy := 2 * ((starRingEnd ℂ) (v 0) * v 1).im / S; 0 < S ∧ J / S = InnerSegmentation.betaG θ q ∧ √(S ^ 2 - J ^ 2) / S = InnerSegmentation.dSR θ q ∧ sx = InnerSegmentation.dGap θ q ∧ sy = InnerSegmentation.dSR θ q * Real.sin q ∧ sx ^ 2 + sy ^ 2 = InnerSegmentation.dSR θ q ^ 2` | propext, Classical.choice, Quot.sound |
| `InnerSegmentation.walk_eigenstate_bloch_trinity._simp_1_1` | `FiniteTraversalClock` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 2] [NeZero 2], (2 = 0) = False` | propext |
| `InnerSegmentation.walk_eigenstate_bloch_trinity._simp_1_2` | `FiniteTraversalClock` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 3] [NeZero 3], (3 = 0) = False` | propext |
| `InnerSegmentation.walk_eigenstate_bloch_trinity._simp_1_3` | `FiniteTraversalClock` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 4] [NeZero 4], (4 = 0) = False` | propext |
| `InnerSegmentation.walk_eigenstate_bloch_trinity._simp_1_4` | `FiniteTraversalClock` | `∀ {M₀ : Type u_1} [inst : Mul M₀] [inst_1 : Zero M₀] [NoZeroDivisors M₀] {a b : M₀}, a ≠ 0 → b ≠ 0 → (a * b = 0) = False` | propext |
| `InnerSegmentation.walk_eigenstate_bloch_trinity._simp_1_5` | `FiniteTraversalClock` | `∀ {M₀ : Type u_1} [inst : MonoidWithZero M₀] {a : M₀} [IsReduced M₀] (n : ℕ), a ≠ 0 → (a ^ n = 0) = False` | propext |
| `InnerSegmentation.walk_eigenstate_bloch_trinity._simp_1_6` | `FiniteTraversalClock` | `∀ {G₀ : Type u_3} [inst : GroupWithZero G₀] {a : G₀} (n : ℤ), a ≠ 0 → (a ^ n = 0) = False` | propext, Classical.choice, Quot.sound |
| `InnerSegmentation.walk_eigenstate_bloch_trinity._simp_1_7` | `FiniteTraversalClock` | `∀ {R : Type u_1} [inst : AddMonoidWithOne R] [CharZero R] (n : ℕ), (↑n + 1 = 0) = False` | propext |
| `InnerSegmentation.walk_eigenstate_eq` | `FiniteTraversalClock` | `∀ {θ : ℝ}, 0 < θ → θ < Real.pi / 2 → ∀ (q : ℝ), (InnerSegmentation.U_phys θ q).mulVec (InnerSegmentation.vPlus θ q) = Complex.exp (-Complex.I * ↑(InnerSegmentation.eps θ q)) • InnerSegmentation.vPlus θ q` | propext, Classical.choice, Quot.sound |
| `InnerSegmentation.walk_eigenstate_eq._simp_1_3` | `FiniteTraversalClock` | `∀ (x : ℝ), Complex.cos ↑x = ↑(Real.cos x)` | propext, Classical.choice, Quot.sound |
| `InnerSegmentation.walk_eigenstate_eq._simp_1_4` | `FiniteTraversalClock` | `∀ (x : ℝ), Complex.sin ↑x = ↑(Real.sin x)` | propext, Classical.choice, Quot.sound |
| `_private.FiniteTraversalClock.0.InnerSegmentation.exp_neg_I_mul_cos_add` | `FiniteTraversalClock` | `∀ (x : ℝ), Complex.exp (-Complex.I * ↑x) = ↑(Real.cos x) - Complex.I * ↑(Real.sin x)` | propext, Classical.choice, Quot.sound |
| `_private.FiniteTraversalClock.0.InnerSegmentation.exp_pos_I_mul_cos_add` | `FiniteTraversalClock` | `∀ (x : ℝ), Complex.exp (Complex.I * ↑x) = ↑(Real.cos x) + Complex.I * ↑(Real.sin x)` | propext, Classical.choice, Quot.sound |
| `antiDiffusionAmplifier` | `FirstOrderCone` | `∀ (n : ℕ) (c δ : Fin n → ℝ) (k : ℝ), ↑(1 + ∑ j, c j * (1 - Real.cos (k * δ j))) - Complex.I * ↑(∑ j, c j * Real.sin (k * δ j)) = 1 - ∑ j, ↑(c j) * (Complex.exp (Complex.I * (↑k * ↑(δ j))) - 1)` | propext, Classical.choice, Quot.sound |
| `antiDiffusion_grows` | `FirstOrderCone` | `∀ (n : ℕ) (c δ : Fin n → ℝ), (∀ (j : Fin n), 0 ≤ c j) → ∀ (k : ℝ), 1 ≤ ‖1 - ∑ j, ↑(c j) * (Complex.exp (Complex.I * (↑k * ↑(δ j))) - 1)‖` | propext, Classical.choice, Quot.sound |
| `antiDiffusion_modulusOne` | `FirstOrderCone` | `∀ (n : ℕ) (c δ : Fin n → ℝ), (∀ (j : Fin n), 0 ≤ c j) → ∀ (k : ℝ), ‖1 - ∑ j, ↑(c j) * (Complex.exp (Complex.I * (↑k * ↑(δ j))) - 1)‖ = 1 → ∑ j, c j * (1 - Real.cos (k * δ j)) = 0 ∧ ∑ j, c j * Real.sin (k * δ j) = 0` | propext, Classical.choice, Quot.sound |
| `antiDiffusion_sqNorm` | `FirstOrderCone` | `∀ (n : ℕ) (c δ : Fin n → ℝ) (k : ℝ), ‖1 - ∑ j, ↑(c j) * (Complex.exp (Complex.I * (↑k * ↑(δ j))) - 1)‖ ^ 2 = (1 + ∑ j, c j * (1 - Real.cos (k * δ j))) ^ 2 + (∑ j, c j * Real.sin (k * δ j)) ^ 2` | propext, Classical.choice, Quot.sound |
| `diffusionAmplifier` | `FirstOrderCone` | `∀ (n : ℕ) (c δ : Fin n → ℝ) (k : ℝ), ↑(1 - ∑ j, c j * (1 - Real.cos (k * δ j))) + Complex.I * ↑(∑ j, c j * Real.sin (k * δ j)) = 1 + ∑ j, ↑(c j) * (Complex.exp (Complex.I * (↑k * ↑(δ j))) - 1)` | propext, Classical.choice, Quot.sound |
| `diffusion_contractive` | `FirstOrderCone` | `∀ (n : ℕ) (c δ : Fin n → ℝ), (∀ (j : Fin n), 0 ≤ c j) → ∑ j, c j ≤ 1 → ∀ (k : ℝ), ‖1 + ∑ j, ↑(c j) * (Complex.exp (Complex.I * (↑k * ↑(δ j))) - 1)‖ ≤ 1` | propext, Classical.choice, Quot.sound |
| `diffusion_modulusOne` | `FirstOrderCone` | `∀ (n : ℕ) (c δ : Fin n → ℝ), (∀ (j : Fin n), 0 ≤ c j) → ∑ j, c j < 1 → ∀ (k : ℝ), ‖1 + ∑ j, ↑(c j) * (Complex.exp (Complex.I * (↑k * ↑(δ j))) - 1)‖ = 1 → ∑ j, c j * (1 - Real.cos (k * δ j)) = 0 ∧ ∑ j, c j * Real.sin (k * δ j) = 0` | propext, Classical.choice, Quot.sound |
| `diffusion_pairwise` | `FirstOrderCone` | `∀ (n : ℕ) (c δ : Fin n → ℝ) (k : ℝ), (∑ j, c j) ^ 2 - (∑ j, c j * Real.cos (k * δ j)) ^ 2 - (∑ j, c j * Real.sin (k * δ j)) ^ 2 = ∑ j, ∑ l, c j * c l * (1 - Real.cos (k * δ j - k * δ l))` | propext, Classical.choice, Quot.sound |
| `diffusion_pairwise._simp_1_1` | `FirstOrderCone` | `∀ {ι : Type u_1} {G : Type u_5} {s : Finset ι} [inst : SubtractionCommMonoid G] (f g : ι → G), ∑ x ∈ s, f x - ∑ x ∈ s, g x = ∑ x ∈ s, (f x - g x)` | propext, Quot.sound |
| `diffusion_sqNorm` | `FirstOrderCone` | `∀ (n : ℕ) (c δ : Fin n → ℝ) (k : ℝ), ‖1 + ∑ j, ↑(c j) * (Complex.exp (Complex.I * (↑k * ↑(δ j))) - 1)‖ ^ 2 = (1 - ∑ j, c j * (1 - Real.cos (k * δ j))) ^ 2 + (∑ j, c j * Real.sin (k * δ j)) ^ 2` | propext, Classical.choice, Quot.sound |
| `FourierCoin.U.eq_1` | `FourierCoin` | `∀ (t q : ℝ), FourierCoin.U t q = Matrix.diagonal ![↑(Real.cos q) + Complex.I * ↑(Real.sin q), ↑(Real.cos q) - Complex.I * ↑(Real.sin q)] * ReferenceQuantumWalk.coin t` | propext, Classical.choice, Quot.sound |
| `FourierCoin.detU` | `FourierCoin` | `∀ (t q : ℝ), (FourierCoin.U t q).det = 1` | propext, Classical.choice, Quot.sound |
| `FourierCoin.detU._simp_1_2` | `FourierCoin` | `∀ (x : ℝ), Complex.cos ↑x = ↑(Real.cos x)` | propext, Classical.choice, Quot.sound |
| `FourierCoin.detU._simp_1_3` | `FourierCoin` | `∀ (x : ℝ), Complex.sin ↑x = ↑(Real.sin x)` | propext, Classical.choice, Quot.sound |
| `FourierCoin.responseLimit` | `FourierCoin` | `∀ (κ : ℝ), Filter.Tendsto (fun x => (1 + κ) * (x * Real.cos x / Real.sin x)) (nhdsWithin 0 {0}ᶜ) (nhds (1 + κ))` | propext, Classical.choice, Quot.sound |
| `FourierCoin.traceU` | `FourierCoin` | `∀ (t q : ℝ), (FourierCoin.U t q).trace = 2 * ↑(Real.cos t) * ↑(Real.cos q)` | propext, Classical.choice, Quot.sound |
| `InnerSegmentation.coord_vs_local_velocity_mismatch` | `InnerOuterSegmentation` | `∀ {A B c Ω : ℝ}, 0 < A → A ≠ 1 → 0 < B → 0 < c → Ω ≠ 0 → 0 ≤ A - B / c ^ 2 * Ω ^ 2 → 0 ≤ 1 - (√B * Ω) ^ 2 / c ^ 2 → √(A - B / c ^ 2 * Ω ^ 2) ≠ √A * √(1 - (√B * Ω) ^ 2 / c ^ 2)` | propext, Classical.choice, Quot.sound |
| `InnerSegmentation.gauge_ambiguity` | `InnerOuterSegmentation` | `∀ {Si So h : ℝ}, 0 < h → 1 / (h * Si * (So / h)) = 1 / (Si * So)` | propext, Classical.choice, Quot.sound |
| `InnerSegmentation.gauge_ambiguity._simp_1_1` | `InnerOuterSegmentation` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 2] [NeZero 2], (2 = 0) = False` | propext |
| `InnerSegmentation.gauge_ambiguity._simp_1_2` | `InnerOuterSegmentation` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 3] [NeZero 3], (3 = 0) = False` | propext |
| `InnerSegmentation.gauge_ambiguity._simp_1_3` | `InnerOuterSegmentation` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 4] [NeZero 4], (4 = 0) = False` | propext |
| `InnerSegmentation.gauge_ambiguity._simp_1_4` | `InnerOuterSegmentation` | `∀ {M₀ : Type u_1} [inst : Mul M₀] [inst_1 : Zero M₀] [NoZeroDivisors M₀] {a b : M₀}, a ≠ 0 → b ≠ 0 → (a * b = 0) = False` | propext |
| `InnerSegmentation.gauge_ambiguity._simp_1_5` | `InnerOuterSegmentation` | `∀ {M₀ : Type u_1} [inst : MonoidWithZero M₀] {a : M₀} [IsReduced M₀] (n : ℕ), a ≠ 0 → (a ^ n = 0) = False` | propext |
| `InnerSegmentation.gauge_ambiguity._simp_1_6` | `InnerOuterSegmentation` | `∀ {G₀ : Type u_3} [inst : GroupWithZero G₀] {a : G₀} (n : ℤ), a ≠ 0 → (a ^ n = 0) = False` | propext, Classical.choice, Quot.sound |
| `InnerSegmentation.gauge_ambiguity._simp_1_7` | `InnerOuterSegmentation` | `∀ {R : Type u_1} [inst : AddMonoidWithOne R] [CharZero R] (n : ℕ), (↑n + 1 = 0) = False` | propext |
| `InnerSegmentation.gauge_factor_exists` | `InnerOuterSegmentation` | `∀ {Si1 So1 Si2 So2 : ℝ}, 0 < Si1 → 0 < So1 → 0 < Si2 → 0 < So2 → 1 / (Si1 * So1) = 1 / (Si2 * So2) → ∃ h, 0 < h ∧ Si2 = h * Si1 ∧ So2 = So1 / h` | propext, Classical.choice, Quot.sound |
| `InnerSegmentation.log_decomposition_deriv` | `InnerOuterSegmentation` | `∀ {S_in S_out : ℝ → ℝ} {dS_in dS_out t : ℝ}, 0 < S_in t → 0 < S_out t → HasDerivAt S_in dS_in t → HasDerivAt S_out dS_out t → have D := fun s => 1 / (S_in s * S_out s); HasDerivAt (fun s => -Real.log (D s)) (dS_in / S_in t + dS_out / S_out t) t ∧ HasDerivAt (fun s => Real.log (S_in s) + Real.log (S_out s)) (dS_in / S_in t + dS_out / S_out t) t` | propext, Classical.choice, Quot.sound |
| `InnerSegmentation.log_decomposition_deriv._simp_1_1` | `InnerOuterSegmentation` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 2] [NeZero 2], (2 = 0) = False` | propext |
| `InnerSegmentation.log_decomposition_deriv._simp_1_2` | `InnerOuterSegmentation` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 3] [NeZero 3], (3 = 0) = False` | propext |
| `InnerSegmentation.log_decomposition_deriv._simp_1_3` | `InnerOuterSegmentation` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 4] [NeZero 4], (4 = 0) = False` | propext |
| `InnerSegmentation.log_decomposition_deriv._simp_1_4` | `InnerOuterSegmentation` | `∀ {M₀ : Type u_1} [inst : Mul M₀] [inst_1 : Zero M₀] [NoZeroDivisors M₀] {a b : M₀}, a ≠ 0 → b ≠ 0 → (a * b = 0) = False` | propext |
| `InnerSegmentation.log_decomposition_deriv._simp_1_5` | `InnerOuterSegmentation` | `∀ {M₀ : Type u_1} [inst : MonoidWithZero M₀] {a : M₀} [IsReduced M₀] (n : ℕ), a ≠ 0 → (a ^ n = 0) = False` | propext |
| `InnerSegmentation.log_decomposition_deriv._simp_1_6` | `InnerOuterSegmentation` | `∀ {G₀ : Type u_3} [inst : GroupWithZero G₀] {a : G₀} (n : ℤ), a ≠ 0 → (a ^ n = 0) = False` | propext, Classical.choice, Quot.sound |
| `InnerSegmentation.log_decomposition_deriv._simp_1_7` | `InnerOuterSegmentation` | `∀ {R : Type u_1} [inst : AddMonoidWithOne R] [CharZero R] (n : ℕ), (↑n + 1 = 0) = False` | propext |
| `InnerSegmentation.log_decomposition_path` | `InnerOuterSegmentation` | `∀ {Si1 Si2 So1 So2 : ℝ}, 0 < Si1 → 0 < Si2 → 0 < So1 → 0 < So2 → have D1 := 1 / (Si1 * So1); have D2 := 1 / (Si2 * So2); -Real.log (D2 / D1) = Real.log (Si2 / Si1) + Real.log (So2 / So1)` | propext, Classical.choice, Quot.sound |
| `InnerSegmentation.stationary_metric_factorization` | `InnerOuterSegmentation` | `∀ {A B c Ω ϖ : ℝ}, 0 < A → 0 < B → 0 < c → (√B * (Ω - ϖ) / √A) ^ 2 < c ^ 2 → have v_local := √B * (Ω - ϖ) / √A; have S_out := 1 / √A; have S_in := 1 / √(1 - v_local ^ 2 / c ^ 2); √(A - B / c ^ 2 * (Ω - ϖ) ^ 2) = √A * √(1 - v_local ^ 2 / c ^ 2) ∧ √(A - B / c ^ 2 * (Ω - ϖ) ^ 2) = 1 / (S_in * S_out)` | propext, Classical.choice, Quot.sound |
| `InnerSegmentation.stationary_metric_factorization._simp_1_1` | `InnerOuterSegmentation` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 2] [NeZero 2], (2 = 0) = False` | propext |
| `InnerSegmentation.stationary_metric_factorization._simp_1_2` | `InnerOuterSegmentation` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 3] [NeZero 3], (3 = 0) = False` | propext |
| `InnerSegmentation.stationary_metric_factorization._simp_1_3` | `InnerOuterSegmentation` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 4] [NeZero 4], (4 = 0) = False` | propext |
| `InnerSegmentation.stationary_metric_factorization._simp_1_4` | `InnerOuterSegmentation` | `∀ {M₀ : Type u_1} [inst : Mul M₀] [inst_1 : Zero M₀] [NoZeroDivisors M₀] {a b : M₀}, a ≠ 0 → b ≠ 0 → (a * b = 0) = False` | propext |
| `InnerSegmentation.stationary_metric_factorization._simp_1_5` | `InnerOuterSegmentation` | `∀ {M₀ : Type u_1} [inst : MonoidWithZero M₀] {a : M₀} [IsReduced M₀] (n : ℕ), a ≠ 0 → (a ^ n = 0) = False` | propext |
| `InnerSegmentation.stationary_metric_factorization._simp_1_6` | `InnerOuterSegmentation` | `∀ {G₀ : Type u_3} [inst : GroupWithZero G₀] {a : G₀} (n : ℤ), a ≠ 0 → (a ^ n = 0) = False` | propext, Classical.choice, Quot.sound |
| `InnerSegmentation.stationary_metric_factorization._simp_1_7` | `InnerOuterSegmentation` | `∀ {R : Type u_1} [inst : AddMonoidWithOne R] [CharZero R] (n : ℕ), (↑n + 1 = 0) = False` | propext |
| `InnerSegmentation.three_platform_acceleration_invariance` | `InnerOuterSegmentation` | `∀ {c v R1 R2 : ℝ}, 0 < c → \|v\| < c → v ≠ 0 → 0 < R1 → 0 < R2 → have D_SR := √(1 - (v / c) ^ 2); have γ := 1 / D_SR; have a1 := γ ^ 2 * v ^ 2 / R1; have a2 := γ ^ 2 * v ^ 2 / R2; 0 < D_SR ∧ a1 / a2 = R2 / R1 ∧ (R1 ≠ R2 → a1 ≠ a2)` | propext, Classical.choice, Quot.sound |
| `InnerSegmentation.blochRho._proof_1` | `MixedStateClock` | `(1 + 1).AtLeastTwo` | propext |
| `InnerSegmentation.blochRho.eq_1` | `MixedStateClock` | `∀ (x y z : ℝ), InnerSegmentation.blochRho x y z = (1 / 2) • (1 + ↑x • InnerSegmentation.sigmaX + ↑y • InnerSegmentation.sigmaY + ↑z • InnerSegmentation.sigmaZ)` | propext, Classical.choice, Quot.sound |
| `InnerSegmentation.dPerpBloch.eq_1` | `MixedStateClock` | `∀ (x y : ℝ), InnerSegmentation.dPerpBloch x y = √(x ^ 2 + y ^ 2)` | propext, Classical.choice, Quot.sound |
| `InnerSegmentation.dStromBloch.eq_1` | `MixedStateClock` | `∀ (z : ℝ), InnerSegmentation.dStromBloch z = √(1 - z ^ 2)` | propext, Classical.choice, Quot.sound |
| `InnerSegmentation.maximally_mixed_counterexample` | `MixedStateClock` | `InnerSegmentation.blochRho 0 0 0 = (1 / 2) • 1 ∧ InnerSegmentation.dPerpBloch 0 0 = 0 ∧ InnerSegmentation.dStromBloch 0 = 1 ∧ (InnerSegmentation.blochRho 0 0 0 * InnerSegmentation.blochRho 0 0 0).trace.re = 1 / 2` | propext, Classical.choice, Quot.sound |
| `InnerSegmentation.mixed_state_clock_gap` | `MixedStateClock` | `∀ {x y z : ℝ}, x ^ 2 + y ^ 2 + z ^ 2 ≤ 1 → InnerSegmentation.dStromBloch z ^ 2 - InnerSegmentation.dPerpBloch x y ^ 2 = 1 - (x ^ 2 + y ^ 2 + z ^ 2) ∧ 1 - (x ^ 2 + y ^ 2 + z ^ 2) = 2 * (1 - (InnerSegmentation.blochRho x y z * InnerSegmentation.blochRho x y z).trace.re) ∧ 0 ≤ InnerSegmentation.dStromBloch z ^ 2 - InnerSegmentation.dPerpBloch x y ^ 2` | propext, Classical.choice, Quot.sound |
| `InnerSegmentation.purity_iff_clock_eq` | `MixedStateClock` | `∀ {x y z : ℝ}, x ^ 2 + y ^ 2 + z ^ 2 ≤ 1 → (InnerSegmentation.dPerpBloch x y = InnerSegmentation.dStromBloch z ↔ x ^ 2 + y ^ 2 + z ^ 2 = 1) ∧ (x ^ 2 + y ^ 2 + z ^ 2 = 1 ↔ (InnerSegmentation.blochRho x y z * InnerSegmentation.blochRho x y z).trace.re = 1) ∧ (x ^ 2 + y ^ 2 + z ^ 2 < 1 ↔ InnerSegmentation.dPerpBloch x y < InnerSegmentation.dStromBloch z)` | propext, Classical.choice, Quot.sound |
| `InnerSegmentation.rhoExpect.eq_1` | `MixedStateClock` | `∀ (x y z : ℝ) (v : Fin 2 → ℂ), InnerSegmentation.rhoExpect x y z v = star v ⬝ᵥ (InnerSegmentation.blochRho x y z).mulVec v` | propext, Classical.choice, Quot.sound |
| `InnerSegmentation.rho_hermitian_and_trace` | `MixedStateClock` | `∀ (x y z : ℝ), (InnerSegmentation.blochRho x y z).conjTranspose = InnerSegmentation.blochRho x y z ∧ (InnerSegmentation.blochRho x y z).trace = 1` | propext, Classical.choice, Quot.sound |
| `InnerSegmentation.rho_pos_iff_bloch_ball` | `MixedStateClock` | `∀ (x y z : ℝ), (∀ (v : Fin 2 → ℂ), 0 ≤ (InnerSegmentation.rhoExpect x y z v).re) ↔ x ^ 2 + y ^ 2 + z ^ 2 ≤ 1` | propext, Classical.choice, Quot.sound |
| `InnerSegmentation.rho_purity_and_det` | `MixedStateClock` | `∀ (x y z : ℝ), (InnerSegmentation.blochRho x y z * InnerSegmentation.blochRho x y z).trace = ↑((1 + x ^ 2 + y ^ 2 + z ^ 2) / 2) ∧ (InnerSegmentation.blochRho x y z).det = ↑((1 - (x ^ 2 + y ^ 2 + z ^ 2)) / 4)` | propext, Classical.choice, Quot.sound |
| `InnerSegmentation.sigmaX.eq_1` | `MixedStateClock` | `InnerSegmentation.sigmaX = !![0, 1; 1, 0]` | propext, Classical.choice, Quot.sound |
| `InnerSegmentation.sigmaY.eq_1` | `MixedStateClock` | `InnerSegmentation.sigmaY = !![0, -Complex.I; Complex.I, 0]` | propext, Classical.choice, Quot.sound |
| `InnerSegmentation.sigmaZ.eq_1` | `MixedStateClock` | `InnerSegmentation.sigmaZ = !![1, 0; 0, -1]` | propext, Classical.choice, Quot.sound |
| `_private.MixedStateClock.0.InnerSegmentation.rhoExpect_re` | `MixedStateClock` | `∀ (x y z : ℝ) (v : Fin 2 → ℂ), (InnerSegmentation.rhoExpect x y z v).re = 1 / 2 * ((1 + z) * ((v 0).re ^ 2 + (v 0).im ^ 2) + (1 - z) * ((v 1).re ^ 2 + (v 1).im ^ 2) + 2 * x * ((v 0).re * (v 1).re + (v 0).im * (v 1).im) + 2 * y * ((v 0).re * (v 1).im - (v 0).im * (v 1).re))` | propext, Classical.choice, Quot.sound |
| `MovingSource.angularRemainder` | `MovingSource` | `∀ (u b : ℝ), 1 - b ^ 2 * u ^ 2 ≠ 0 → 1 / (1 - b ^ 2 * u ^ 2) - 1 - b ^ 2 * u ^ 2 = b ^ 4 * u ^ 4 / (1 - b ^ 2 * u ^ 2)` | propext, Classical.choice, Quot.sound |
| `MovingSource.inertia` | `MovingSource` | `∀ {K c I V m N T : ℝ}, 0 < c → K * (3 * I) / 2 = -V → 2 * T + V = 0 → m * N + K * I / c ^ 2 = m * N + 4 * T / (3 * c ^ 2)` | propext, Classical.choice, Quot.sound |
| `ReferenceQuantumWalk.coin.eq_1` | `ReferenceQuantumWalk` | `∀ (θ : ℝ), ReferenceQuantumWalk.coin θ = !![↑(Real.cos θ), -Complex.I * ↑(Real.sin θ); -Complex.I * ↑(Real.sin θ), ↑(Real.cos θ)]` | propext, Classical.choice, Quot.sound |
| `ReferenceQuantumWalk.coin_two_sided` | `ReferenceQuantumWalk` | `∀ (θ : ℝ), (ReferenceQuantumWalk.coin θ).conjTranspose * ReferenceQuantumWalk.coin θ = 1 ∧ ReferenceQuantumWalk.coin θ * (ReferenceQuantumWalk.coin θ).conjTranspose = 1` | propext, Classical.choice, Quot.sound |
| `ReferenceQuantumWalk.density.eq_1` | `ReferenceQuantumWalk` | `∀ (v : Fin 2 → ℂ), ReferenceQuantumWalk.density v = Complex.normSq (v 0) + Complex.normSq (v 1)` | propext, Classical.choice, Quot.sound |
| `ReferenceQuantumWalk.density_coin` | `ReferenceQuantumWalk` | `∀ (θ : ℝ) (v : Fin 2 → ℂ), ReferenceQuantumWalk.density ((ReferenceQuantumWalk.coin θ).mulVec v) = ReferenceQuantumWalk.density v` | propext, Classical.choice, Quot.sound |
| `ReferenceQuantumWalk.locality_on_integers` | `ReferenceQuantumWalk` | `∀ (θ : ℤ → ℝ) (ψ : ReferenceQuantumWalk.State ℤ) (x : ℤ), ψ (x - 1) = 0 → ψ (x + 1) = 0 → ReferenceQuantumWalk.update (fun z => z - 1) (fun z => z + 1) θ ψ x = 0` | propext, Classical.choice, Quot.sound |
| `ReferenceQuantumWalk.ntimes_probability` | `ReferenceQuantumWalk` | `∀ {X : Type u_1} [inst : Fintype X] (l r : X ≃ X) (θ : ℕ → X → ℝ) (ψ : ReferenceQuantumWalk.State X) (n : ℕ), ReferenceQuantumWalk.probability (Nat.rec ψ (fun j v => ReferenceQuantumWalk.update (⇑l) (⇑r) (θ j) v) n) = ReferenceQuantumWalk.probability ψ` | propext, Classical.choice, Quot.sound |
| `ReferenceQuantumWalk.onSite.eq_1` | `ReferenceQuantumWalk` | `∀ {X : Type u_1} (θ : X → ℝ) (ψ : ReferenceQuantumWalk.State X) (x : X), ReferenceQuantumWalk.onSite θ ψ x = (ReferenceQuantumWalk.coin (θ x)).mulVec (ψ x)` | propext, Classical.choice, Quot.sound |
| `ReferenceQuantumWalk.probability.eq_1` | `ReferenceQuantumWalk` | `∀ {X : Type u_1} [inst : Fintype X] (ψ : ReferenceQuantumWalk.State X), ReferenceQuantumWalk.probability ψ = ∑ x, ReferenceQuantumWalk.density (ψ x)` | propext, Classical.choice, Quot.sound |
| `ReferenceQuantumWalk.probability_update` | `ReferenceQuantumWalk` | `∀ {X : Type u_1} [inst : Fintype X] (l r : X ≃ X) (θ : X → ℝ) (ψ : ReferenceQuantumWalk.State X), ReferenceQuantumWalk.probability (ReferenceQuantumWalk.update (⇑l) (⇑r) θ ψ) = ReferenceQuantumWalk.probability ψ` | propext, Classical.choice, Quot.sound |
| `ReferenceQuantumWalk.transport._proof_1` | `ReferenceQuantumWalk` | `NeZero (1 + 1)` | propext |
| `ReferenceQuantumWalk.transport.eq_1` | `ReferenceQuantumWalk` | `∀ {X : Type u_1} (l r : X → X) (ψ : ReferenceQuantumWalk.State X) (x : X), ReferenceQuantumWalk.transport l r ψ x = ![ψ (l x) 0, ψ (r x) 1]` | propext, Classical.choice, Quot.sound |
| `ReferenceQuantumWalk.undo.eq_1` | `ReferenceQuantumWalk` | `∀ {X : Type u_1} (l r : X ≃ X) (θ : X → ℝ) (ψ : ReferenceQuantumWalk.State X) (x : X), ReferenceQuantumWalk.undo l r θ ψ x = (ReferenceQuantumWalk.coin (θ x)).conjTranspose.mulVec (ReferenceQuantumWalk.transport (⇑l.symm) (⇑r.symm) ψ x)` | propext, Classical.choice, Quot.sound |
| `ReferenceQuantumWalk.update.eq_1` | `ReferenceQuantumWalk` | `∀ {X : Type u_1} (l r : X → X) (θ : X → ℝ) (ψ : ReferenceQuantumWalk.State X), ReferenceQuantumWalk.update l r θ ψ = ReferenceQuantumWalk.transport l r (ReferenceQuantumWalk.onSite θ ψ)` | propext, Classical.choice, Quot.sound |
| `ReferenceQuantumWalk.update_reversible` | `ReferenceQuantumWalk` | `∀ {X : Type u_1} (l r : X ≃ X) (θ : X → ℝ), Function.LeftInverse (ReferenceQuantumWalk.undo l r θ) (ReferenceQuantumWalk.update (⇑l) (⇑r) θ) ∧ Function.RightInverse (ReferenceQuantumWalk.undo l r θ) (ReferenceQuantumWalk.update (⇑l) (⇑r) θ)` | propext, Classical.choice, Quot.sound |
| `InnerSegmentation.Tminus_eq_T0_div` | `SagnacFactorization` | `∀ {L c v : ℝ}, 0 < c → InnerSegmentation.Tminus L c v = InnerSegmentation.T0 L c / (1 + v / c)` | propext, Classical.choice, Quot.sound |
| `InnerSegmentation.Tminus_eq_T0_div._simp_1_1` | `SagnacFactorization` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 2] [NeZero 2], (2 = 0) = False` | propext |
| `InnerSegmentation.Tminus_eq_T0_div._simp_1_2` | `SagnacFactorization` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 3] [NeZero 3], (3 = 0) = False` | propext |
| `InnerSegmentation.Tminus_eq_T0_div._simp_1_3` | `SagnacFactorization` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 4] [NeZero 4], (4 = 0) = False` | propext |
| `InnerSegmentation.Tminus_eq_T0_div._simp_1_4` | `SagnacFactorization` | `∀ {M₀ : Type u_1} [inst : Mul M₀] [inst_1 : Zero M₀] [NoZeroDivisors M₀] {a b : M₀}, a ≠ 0 → b ≠ 0 → (a * b = 0) = False` | propext |
| `InnerSegmentation.Tminus_eq_T0_div._simp_1_5` | `SagnacFactorization` | `∀ {M₀ : Type u_1} [inst : MonoidWithZero M₀] {a : M₀} [IsReduced M₀] (n : ℕ), a ≠ 0 → (a ^ n = 0) = False` | propext |
| `InnerSegmentation.Tminus_eq_T0_div._simp_1_6` | `SagnacFactorization` | `∀ {G₀ : Type u_3} [inst : GroupWithZero G₀] {a : G₀} (n : ℤ), a ≠ 0 → (a ^ n = 0) = False` | propext, Classical.choice, Quot.sound |
| `InnerSegmentation.Tminus_eq_T0_div._simp_1_7` | `SagnacFactorization` | `∀ {R : Type u_1} [inst : AddMonoidWithOne R] [CharZero R] (n : ℕ), (↑n + 1 = 0) = False` | propext |
| `InnerSegmentation.Tplus_eq_T0_div` | `SagnacFactorization` | `∀ {L c v : ℝ}, 0 < c → InnerSegmentation.Tplus L c v = InnerSegmentation.T0 L c / (1 - v / c)` | propext, Classical.choice, Quot.sound |
| `InnerSegmentation.Tplus_eq_T0_div._simp_1_1` | `SagnacFactorization` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 2] [NeZero 2], (2 = 0) = False` | propext |
| `InnerSegmentation.Tplus_eq_T0_div._simp_1_2` | `SagnacFactorization` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 3] [NeZero 3], (3 = 0) = False` | propext |
| `InnerSegmentation.Tplus_eq_T0_div._simp_1_3` | `SagnacFactorization` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 4] [NeZero 4], (4 = 0) = False` | propext |
| `InnerSegmentation.Tplus_eq_T0_div._simp_1_4` | `SagnacFactorization` | `∀ {M₀ : Type u_1} [inst : Mul M₀] [inst_1 : Zero M₀] [NoZeroDivisors M₀] {a b : M₀}, a ≠ 0 → b ≠ 0 → (a * b = 0) = False` | propext |
| `InnerSegmentation.Tplus_eq_T0_div._simp_1_5` | `SagnacFactorization` | `∀ {M₀ : Type u_1} [inst : MonoidWithZero M₀] {a : M₀} [IsReduced M₀] (n : ℕ), a ≠ 0 → (a ^ n = 0) = False` | propext |
| `InnerSegmentation.Tplus_eq_T0_div._simp_1_6` | `SagnacFactorization` | `∀ {G₀ : Type u_3} [inst : GroupWithZero G₀] {a : G₀} (n : ℤ), a ≠ 0 → (a ^ n = 0) = False` | propext, Classical.choice, Quot.sound |
| `InnerSegmentation.Tplus_eq_T0_div._simp_1_7` | `SagnacFactorization` | `∀ {R : Type u_1} [inst : AddMonoidWithOne R] [CharZero R] (n : ℕ), (↑n + 1 = 0) = False` | propext |
| `InnerSegmentation.cosh_rapidity` | `SagnacFactorization` | `∀ {β : ℝ}, \|β\| < 1 → Real.cosh (InnerSegmentation.rapidity β) = InnerSegmentation.gamma β` | propext, Classical.choice, Quot.sound |
| `InnerSegmentation.exp_neg_rapidity` | `SagnacFactorization` | `∀ {β : ℝ}, \|β\| < 1 → Real.exp (-InnerSegmentation.rapidity β) = √((1 - β) / (1 + β))` | propext, Classical.choice, Quot.sound |
| `InnerSegmentation.exp_rapidity` | `SagnacFactorization` | `∀ {β : ℝ}, \|β\| < 1 → Real.exp (InnerSegmentation.rapidity β) = √((1 + β) / (1 - β))` | propext, Classical.choice, Quot.sound |
| `InnerSegmentation.galilean_acoustic_counterexample` | `SagnacFactorization` | `∀ {L c_s v : ℝ}, 0 < L → 0 < c_s → \|v\| < c_s → have D_gal := 1; have τp := D_gal * InnerSegmentation.Tplus L c_s v; have τm := D_gal * InnerSegmentation.Tminus L c_s v; √(InnerSegmentation.Tplus L c_s v * InnerSegmentation.Tminus L c_s v) / InnerSegmentation.T0 L c_s = InnerSegmentation.gamma (v / c_s) ∧ τp = InnerSegmentation.T0 L c_s * Real.cosh (InnerSegmentation.rapidity (v / c_s)) * Real.exp (InnerSegmentation.rapidity (v / c_s)) ∧ τm = InnerSegmentation.T0 L c_s * Real.cosh (InnerSegmentation.rapidity (v / c_s)) * Real.exp (-InnerSegmentation.rapidity (v / c_s)) ∧ τp * τm = InnerSegmentation.T0 L c_s ^ 2 * InnerSegmentation.gamma (v / c_s) ^ 2` | propext, Classical.choice, Quot.sound |
| `InnerSegmentation.proper_time_identities` | `SagnacFactorization` | `∀ {L c v : ℝ}, 0 < c → \|v\| < c → have β := v / c; have η := InnerSegmentation.rapidity β; have D_in := 1 / Real.cosh η; have τp := D_in * InnerSegmentation.Tplus L c v; have τm := D_in * InnerSegmentation.Tminus L c v; τp = InnerSegmentation.T0 L c * Real.exp η ∧ τm = InnerSegmentation.T0 L c * Real.exp (-η) ∧ τp * τm = InnerSegmentation.T0 L c ^ 2 ∧ τp + τm = 2 * InnerSegmentation.T0 L c * InnerSegmentation.gamma β ∧ τp - τm = 2 * InnerSegmentation.T0 L c * InnerSegmentation.gamma β * β ∧ c * (τp + τm) / 2 = InnerSegmentation.gamma β * L` | propext, Classical.choice, Quot.sound |
| `InnerSegmentation.proper_time_identities._simp_1_1` | `SagnacFactorization` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 2] [NeZero 2], (2 = 0) = False` | propext |
| `InnerSegmentation.proper_time_identities._simp_1_2` | `SagnacFactorization` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 3] [NeZero 3], (3 = 0) = False` | propext |
| `InnerSegmentation.proper_time_identities._simp_1_3` | `SagnacFactorization` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 4] [NeZero 4], (4 = 0) = False` | propext |
| `InnerSegmentation.proper_time_identities._simp_1_4` | `SagnacFactorization` | `∀ {M₀ : Type u_1} [inst : Mul M₀] [inst_1 : Zero M₀] [NoZeroDivisors M₀] {a b : M₀}, a ≠ 0 → b ≠ 0 → (a * b = 0) = False` | propext |
| `InnerSegmentation.proper_time_identities._simp_1_5` | `SagnacFactorization` | `∀ {M₀ : Type u_1} [inst : MonoidWithZero M₀] {a : M₀} [IsReduced M₀] (n : ℕ), a ≠ 0 → (a ^ n = 0) = False` | propext |
| `InnerSegmentation.proper_time_identities._simp_1_6` | `SagnacFactorization` | `∀ {G₀ : Type u_3} [inst : GroupWithZero G₀] {a : G₀} (n : ℤ), a ≠ 0 → (a ^ n = 0) = False` | propext, Classical.choice, Quot.sound |
| `InnerSegmentation.proper_time_identities._simp_1_7` | `SagnacFactorization` | `∀ {R : Type u_1} [inst : AddMonoidWithOne R] [CharZero R] (n : ℕ), (↑n + 1 = 0) = False` | propext |
| `InnerSegmentation.rapidity._proof_1` | `SagnacFactorization` | `(1 + 1).AtLeastTwo` | propext |
| `InnerSegmentation.sagnac_arith_mean` | `SagnacFactorization` | `∀ {L c v : ℝ}, 0 < L → 0 < c → \|v\| < c → (InnerSegmentation.Tplus L c v + InnerSegmentation.Tminus L c v) / (2 * InnerSegmentation.T0 L c) = InnerSegmentation.gamma (v / c) ^ 2` | propext, Classical.choice, Quot.sound |
| `InnerSegmentation.sagnac_geom_mean` | `SagnacFactorization` | `∀ {L c v : ℝ}, 0 < L → 0 < c → \|v\| < c → √(InnerSegmentation.Tplus L c v * InnerSegmentation.Tminus L c v) / InnerSegmentation.T0 L c = InnerSegmentation.gamma (v / c)` | propext, Classical.choice, Quot.sound |
| `InnerSegmentation.sagnac_geom_mean._simp_1_1` | `SagnacFactorization` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 2] [NeZero 2], (2 = 0) = False` | propext |
| `InnerSegmentation.sagnac_geom_mean._simp_1_2` | `SagnacFactorization` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 3] [NeZero 3], (3 = 0) = False` | propext |
| `InnerSegmentation.sagnac_geom_mean._simp_1_3` | `SagnacFactorization` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 4] [NeZero 4], (4 = 0) = False` | propext |
| `InnerSegmentation.sagnac_geom_mean._simp_1_4` | `SagnacFactorization` | `∀ {M₀ : Type u_1} [inst : Mul M₀] [inst_1 : Zero M₀] [NoZeroDivisors M₀] {a b : M₀}, a ≠ 0 → b ≠ 0 → (a * b = 0) = False` | propext |
| `InnerSegmentation.sagnac_geom_mean._simp_1_5` | `SagnacFactorization` | `∀ {M₀ : Type u_1} [inst : MonoidWithZero M₀] {a : M₀} [IsReduced M₀] (n : ℕ), a ≠ 0 → (a ^ n = 0) = False` | propext |
| `InnerSegmentation.sagnac_geom_mean._simp_1_6` | `SagnacFactorization` | `∀ {G₀ : Type u_3} [inst : GroupWithZero G₀] {a : G₀} (n : ℤ), a ≠ 0 → (a ^ n = 0) = False` | propext, Classical.choice, Quot.sound |
| `InnerSegmentation.sagnac_geom_mean._simp_1_7` | `SagnacFactorization` | `∀ {R : Type u_1} [inst : AddMonoidWithOne R] [CharZero R] (n : ℕ), (↑n + 1 = 0) = False` | propext |
| `InnerSegmentation.sagnac_rapidity_factorization` | `SagnacFactorization` | `∀ {L c v : ℝ}, 0 < c → \|v\| < c → InnerSegmentation.Tplus L c v = InnerSegmentation.T0 L c * Real.cosh (InnerSegmentation.rapidity (v / c)) * Real.exp (InnerSegmentation.rapidity (v / c)) ∧ InnerSegmentation.Tminus L c v = InnerSegmentation.T0 L c * Real.cosh (InnerSegmentation.rapidity (v / c)) * Real.exp (-InnerSegmentation.rapidity (v / c))` | propext, Classical.choice, Quot.sound |
| `InnerSegmentation.sagnac_rapidity_factorization._simp_1_1` | `SagnacFactorization` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 2] [NeZero 2], (2 = 0) = False` | propext |
| `InnerSegmentation.sagnac_rapidity_factorization._simp_1_2` | `SagnacFactorization` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 3] [NeZero 3], (3 = 0) = False` | propext |
| `InnerSegmentation.sagnac_rapidity_factorization._simp_1_3` | `SagnacFactorization` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 4] [NeZero 4], (4 = 0) = False` | propext |
| `InnerSegmentation.sagnac_rapidity_factorization._simp_1_4` | `SagnacFactorization` | `∀ {M₀ : Type u_1} [inst : Mul M₀] [inst_1 : Zero M₀] [NoZeroDivisors M₀] {a b : M₀}, a ≠ 0 → b ≠ 0 → (a * b = 0) = False` | propext |
| `InnerSegmentation.sagnac_rapidity_factorization._simp_1_5` | `SagnacFactorization` | `∀ {M₀ : Type u_1} [inst : MonoidWithZero M₀] {a : M₀} [IsReduced M₀] (n : ℕ), a ≠ 0 → (a ^ n = 0) = False` | propext |
| `InnerSegmentation.sagnac_rapidity_factorization._simp_1_6` | `SagnacFactorization` | `∀ {G₀ : Type u_3} [inst : GroupWithZero G₀] {a : G₀} (n : ℤ), a ≠ 0 → (a ^ n = 0) = False` | propext, Classical.choice, Quot.sound |
| `InnerSegmentation.sagnac_rapidity_factorization._simp_1_7` | `SagnacFactorization` | `∀ {R : Type u_1} [inst : AddMonoidWithOne R] [CharZero R] (n : ℕ), (↑n + 1 = 0) = False` | propext |
| `InnerSegmentation.sinh_rapidity` | `SagnacFactorization` | `∀ {β : ℝ}, \|β\| < 1 → Real.sinh (InnerSegmentation.rapidity β) = β * InnerSegmentation.gamma β` | propext, Classical.choice, Quot.sound |
| `InnerSegmentation.tanh_rapidity` | `SagnacFactorization` | `∀ {β : ℝ}, \|β\| < 1 → Real.tanh (InnerSegmentation.rapidity β) = β` | propext, Classical.choice, Quot.sound |
| `InnerSegmentation.tanh_rapidity._simp_1_1` | `SagnacFactorization` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 2] [NeZero 2], (2 = 0) = False` | propext |
| `InnerSegmentation.tanh_rapidity._simp_1_2` | `SagnacFactorization` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 3] [NeZero 3], (3 = 0) = False` | propext |
| `InnerSegmentation.tanh_rapidity._simp_1_3` | `SagnacFactorization` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 4] [NeZero 4], (4 = 0) = False` | propext |
| `InnerSegmentation.tanh_rapidity._simp_1_4` | `SagnacFactorization` | `∀ {M₀ : Type u_1} [inst : Mul M₀] [inst_1 : Zero M₀] [NoZeroDivisors M₀] {a b : M₀}, a ≠ 0 → b ≠ 0 → (a * b = 0) = False` | propext |
| `InnerSegmentation.tanh_rapidity._simp_1_5` | `SagnacFactorization` | `∀ {M₀ : Type u_1} [inst : MonoidWithZero M₀] {a : M₀} [IsReduced M₀] (n : ℕ), a ≠ 0 → (a ^ n = 0) = False` | propext |
| `InnerSegmentation.tanh_rapidity._simp_1_6` | `SagnacFactorization` | `∀ {G₀ : Type u_3} [inst : GroupWithZero G₀] {a : G₀} (n : ℤ), a ≠ 0 → (a ^ n = 0) = False` | propext, Classical.choice, Quot.sound |
| `InnerSegmentation.tanh_rapidity._simp_1_7` | `SagnacFactorization` | `∀ {R : Type u_1} [inst : AddMonoidWithOne R] [CharZero R] (n : ℕ), (↑n + 1 = 0) = False` | propext |
| `_private.SagnacFactorization.0.InnerSegmentation.one_sub_sq_pos` | `SagnacFactorization` | `∀ {β : ℝ}, \|β\| < 1 → 0 < 1 - β ^ 2` | propext, Classical.choice, Quot.sound |
| `cfl_iff` | `SecondOrderCone` | `∀ (lam hk : ℝ), \|1 - 2 * lam ^ 2 * Real.sin (hk / 2) ^ 2\| ≤ 1 ↔ lam ^ 2 * Real.sin (hk / 2) ^ 2 ≤ 1` | propext, Classical.choice, Quot.sound |
| `cfl_necessary` | `SecondOrderCone` | `∀ (lam : ℝ), (∀ (hk : ℝ), lam ^ 2 * Real.sin (hk / 2) ^ 2 ≤ 1) → lam ^ 2 ≤ 1` | propext, Classical.choice, Quot.sound |
| `cfl_sufficient` | `SecondOrderCone` | `∀ (lam hk : ℝ), lam ^ 2 ≤ 1 → lam ^ 2 * Real.sin (hk / 2) ^ 2 ≤ 1` | propext, Classical.choice, Quot.sound |
| `cos_half_angle` | `SecondOrderCone` | `∀ (x : ℝ), Real.cos x = 1 - 2 * Real.sin (x / 2) ^ 2` | propext, Classical.choice, Quot.sound |
| `noUnitRoot` | `SecondOrderCone` | `∀ (a : ℝ), 1 < \|a\| → ∀ (z : ℂ), z ^ 2 - ↑(2 * a) * z + 1 = 0 → ‖z‖ ≠ 1` | propext, Classical.choice, Quot.sound |
| `noUnitRoot._simp_1_1` | `SecondOrderCone` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 2] [NeZero 2], (2 = 0) = False` | propext |
| `noUnitRoot._simp_1_2` | `SecondOrderCone` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 3] [NeZero 3], (3 = 0) = False` | propext |
| `noUnitRoot._simp_1_3` | `SecondOrderCone` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 4] [NeZero 4], (4 = 0) = False` | propext |
| `noUnitRoot._simp_1_4` | `SecondOrderCone` | `∀ {M₀ : Type u_1} [inst : Mul M₀] [inst_1 : Zero M₀] [NoZeroDivisors M₀] {a b : M₀}, a ≠ 0 → b ≠ 0 → (a * b = 0) = False` | propext |
| `noUnitRoot._simp_1_5` | `SecondOrderCone` | `∀ {M₀ : Type u_1} [inst : MonoidWithZero M₀] {a : M₀} [IsReduced M₀] (n : ℕ), a ≠ 0 → (a ^ n = 0) = False` | propext |
| `noUnitRoot._simp_1_6` | `SecondOrderCone` | `∀ {G₀ : Type u_3} [inst : GroupWithZero G₀] {a : G₀} (n : ℤ), a ≠ 0 → (a ^ n = 0) = False` | propext, Classical.choice, Quot.sound |
| `noUnitRoot._simp_1_7` | `SecondOrderCone` | `∀ {R : Type u_1} [inst : AddMonoidWithOne R] [CharZero R] (n : ℕ), (↑n + 1 = 0) = False` | propext |
| `secondOrderCharPoly` | `SecondOrderCone` | `∀ (z : ℂ) (hk lam : ℝ), z ^ 2 - 2 * z + 1 = ↑(lam ^ 2) * z * (Complex.exp (Complex.I * ↑hk) - 2 + Complex.exp (-(Complex.I * ↑hk))) ↔ z ^ 2 - ↑(2 * (1 - 2 * lam ^ 2 * Real.sin (hk / 2) ^ 2)) * z + 1 = 0` | propext, Classical.choice, Quot.sound |
| `unitCircleRoot` | `SecondOrderCone` | `∀ (a : ℝ), \|a\| ≤ 1 → ∀ (z : ℂ), z ^ 2 - ↑(2 * a) * z + 1 = 0 → ‖z‖ = 1` | propext, Classical.choice, Quot.sound |
| `InnerSegmentation.canonical_mass_shell_violation_at_half_pi` | `SegmentationInertia` | `∀ {hbar c τ θ : ℝ}, 0 < hbar → 0 < c → 0 < τ → 0 < θ → have E_can := hbar * InnerSegmentation.eps θ (Real.pi / 2) / τ; have p_can := hbar * (Real.pi / 2) / (c * τ); have m_can := hbar * θ / (c ^ 2 * τ); InnerSegmentation.eps θ (Real.pi / 2) = Real.pi / 2 ∧ E_can ^ 2 - c ^ 2 * p_can ^ 2 = 0 ∧ E_can ^ 2 - c ^ 2 * p_can ^ 2 ≠ m_can ^ 2 * c ^ 4` | propext, Classical.choice, Quot.sound |
| `InnerSegmentation.canonical_vs_effective_strict_ineq` | `SegmentationInertia` | `∀ {hbar c τ θ q : ℝ}, 0 < hbar → 0 < c → 0 < τ → 0 < θ → θ < Real.pi / 2 → 0 < q → InnerSegmentation.effEnergy hbar τ θ q < hbar * InnerSegmentation.eps θ q / τ ∧ InnerSegmentation.effMomentum hbar c τ θ q < hbar * q / (c * τ) ∧ InnerSegmentation.effMass hbar c τ θ < hbar * θ / (c ^ 2 * τ)` | propext, Classical.choice, Quot.sound |
| `InnerSegmentation.dot3._proof_1` | `SegmentationInertia` | `NeZero (2 + 1)` | propext |
| `InnerSegmentation.eps.eq_1` | `SegmentationInertia` | `∀ (θ q : ℝ), InnerSegmentation.eps θ q = Real.arccos (Real.cos θ * Real.cos q)` | propext, Classical.choice, Quot.sound |
| `InnerSegmentation.finite_walk_mass_shell` | `SegmentationInertia` | `∀ {hbar c τ θ : ℝ}, 0 < hbar → 0 < c → 0 < τ → 0 < θ → θ < Real.pi / 2 → ∀ (q : ℝ), have E := InnerSegmentation.effEnergy hbar τ θ q; have P := InnerSegmentation.effMomentum hbar c τ θ q; have M := InnerSegmentation.effMass hbar c τ θ; E ^ 2 - c ^ 2 * P ^ 2 = M ^ 2 * c ^ 4 ∧ c * InnerSegmentation.betaG θ q = c ^ 2 * P / E ∧ E / (M * c ^ 2) = Real.sin (InnerSegmentation.eps θ q) / Real.sin θ ∧ E / (M * c ^ 2) = 1 / InnerSegmentation.dSR θ q` | propext, Classical.choice, Quot.sound |
| `InnerSegmentation.finite_walk_mass_shell._simp_1_1` | `SegmentationInertia` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 2] [NeZero 2], (2 = 0) = False` | propext |
| `InnerSegmentation.finite_walk_mass_shell._simp_1_2` | `SegmentationInertia` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 3] [NeZero 3], (3 = 0) = False` | propext |
| `InnerSegmentation.finite_walk_mass_shell._simp_1_3` | `SegmentationInertia` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 4] [NeZero 4], (4 = 0) = False` | propext |
| `InnerSegmentation.finite_walk_mass_shell._simp_1_4` | `SegmentationInertia` | `∀ {M₀ : Type u_1} [inst : Mul M₀] [inst_1 : Zero M₀] [NoZeroDivisors M₀] {a b : M₀}, a ≠ 0 → b ≠ 0 → (a * b = 0) = False` | propext |
| `InnerSegmentation.finite_walk_mass_shell._simp_1_5` | `SegmentationInertia` | `∀ {M₀ : Type u_1} [inst : MonoidWithZero M₀] {a : M₀} [IsReduced M₀] (n : ℕ), a ≠ 0 → (a ^ n = 0) = False` | propext |
| `InnerSegmentation.finite_walk_mass_shell._simp_1_6` | `SegmentationInertia` | `∀ {G₀ : Type u_3} [inst : GroupWithZero G₀] {a : G₀} (n : ℤ), a ≠ 0 → (a ^ n = 0) = False` | propext, Classical.choice, Quot.sound |
| `InnerSegmentation.finite_walk_mass_shell._simp_1_7` | `SegmentationInertia` | `∀ {R : Type u_1} [inst : AddMonoidWithOne R] [CharZero R] (n : ℕ), (↑n + 1 = 0) = False` | propext |
| `InnerSegmentation.force_parallel_inertia` | `SegmentationInertia` | `∀ {v a : Fin 3 → ℝ} {m c lam : ℝ}, 0 < c → InnerSegmentation.normSq3 v < c ^ 2 → (∀ (i : Fin 3), a i = lam * v i) → ∀ (i : Fin 3), m * InnerSegmentation.sVec c v * a i + m * InnerSegmentation.sVec c v ^ 3 / c ^ 2 * InnerSegmentation.dot3 v a * v i = m * InnerSegmentation.sVec c v ^ 3 * a i` | propext, Classical.choice, Quot.sound |
| `InnerSegmentation.force_parallel_inertia._simp_1_1` | `SegmentationInertia` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 2] [NeZero 2], (2 = 0) = False` | propext |
| `InnerSegmentation.force_parallel_inertia._simp_1_2` | `SegmentationInertia` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 3] [NeZero 3], (3 = 0) = False` | propext |
| `InnerSegmentation.force_parallel_inertia._simp_1_3` | `SegmentationInertia` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 4] [NeZero 4], (4 = 0) = False` | propext |
| `InnerSegmentation.force_parallel_inertia._simp_1_4` | `SegmentationInertia` | `∀ {M₀ : Type u_1} [inst : Mul M₀] [inst_1 : Zero M₀] [NoZeroDivisors M₀] {a b : M₀}, a ≠ 0 → b ≠ 0 → (a * b = 0) = False` | propext |
| `InnerSegmentation.force_parallel_inertia._simp_1_5` | `SegmentationInertia` | `∀ {M₀ : Type u_1} [inst : MonoidWithZero M₀] {a : M₀} [IsReduced M₀] (n : ℕ), a ≠ 0 → (a ^ n = 0) = False` | propext |
| `InnerSegmentation.force_parallel_inertia._simp_1_6` | `SegmentationInertia` | `∀ {G₀ : Type u_3} [inst : GroupWithZero G₀] {a : G₀} (n : ℤ), a ≠ 0 → (a ^ n = 0) = False` | propext, Classical.choice, Quot.sound |
| `InnerSegmentation.force_parallel_inertia._simp_1_7` | `SegmentationInertia` | `∀ {R : Type u_1} [inst : AddMonoidWithOne R] [CharZero R] (n : ℕ), (↑n + 1 = 0) = False` | propext |
| `InnerSegmentation.force_perp_and_stationary_rotation` | `SegmentationInertia` | `∀ {v : ℝ → Fin 3 → ℝ} {a : Fin 3 → ℝ} {m c t : ℝ}, 0 < c → InnerSegmentation.normSq3 (v t) < c ^ 2 → (∀ (i : Fin 3), HasDerivAt (fun s => v s i) (a i) t) → InnerSegmentation.dot3 (v t) a = 0 → HasDerivAt (fun s => InnerSegmentation.sVec c (v s)) 0 t ∧ ∀ (i : Fin 3), HasDerivAt (fun s => m * InnerSegmentation.sVec c (v s) * v s i) (m * InnerSegmentation.sVec c (v t) * a i) t` | propext, Classical.choice, Quot.sound |
| `InnerSegmentation.hasDerivAt_S_vec` | `SegmentationInertia` | `∀ {v : ℝ → Fin 3 → ℝ} {a : Fin 3 → ℝ} {c t : ℝ}, 0 < c → InnerSegmentation.normSq3 (v t) < c ^ 2 → (∀ (i : Fin 3), HasDerivAt (fun s => v s i) (a i) t) → HasDerivAt (fun s => InnerSegmentation.sVec c (v s)) (InnerSegmentation.sVec c (v t) ^ 3 / c ^ 2 * InnerSegmentation.dot3 (v t) a) t` | propext, Classical.choice, Quot.sound |
| `InnerSegmentation.hasDerivAt_S_vec._simp_1_2` | `SegmentationInertia` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 2] [NeZero 2], (2 = 0) = False` | propext |
| `InnerSegmentation.hasDerivAt_S_vec._simp_1_3` | `SegmentationInertia` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 3] [NeZero 3], (3 = 0) = False` | propext |
| `InnerSegmentation.hasDerivAt_S_vec._simp_1_4` | `SegmentationInertia` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 4] [NeZero 4], (4 = 0) = False` | propext |
| `InnerSegmentation.hasDerivAt_S_vec._simp_1_5` | `SegmentationInertia` | `∀ {M₀ : Type u_1} [inst : Mul M₀] [inst_1 : Zero M₀] [NoZeroDivisors M₀] {a b : M₀}, a ≠ 0 → b ≠ 0 → (a * b = 0) = False` | propext |
| `InnerSegmentation.hasDerivAt_S_vec._simp_1_6` | `SegmentationInertia` | `∀ {M₀ : Type u_1} [inst : MonoidWithZero M₀] {a : M₀} [IsReduced M₀] (n : ℕ), a ≠ 0 → (a ^ n = 0) = False` | propext |
| `InnerSegmentation.hasDerivAt_S_vec._simp_1_7` | `SegmentationInertia` | `∀ {G₀ : Type u_3} [inst : GroupWithZero G₀] {a : G₀} (n : ℤ), a ≠ 0 → (a ^ n = 0) = False` | propext, Classical.choice, Quot.sound |
| `InnerSegmentation.hasDerivAt_S_vec._simp_1_8` | `SegmentationInertia` | `∀ {R : Type u_1} [inst : AddMonoidWithOne R] [CharZero R] (n : ℕ), (↑n + 1 = 0) = False` | propext |
| `InnerSegmentation.relativistic_force_law` | `SegmentationInertia` | `∀ {v : ℝ → Fin 3 → ℝ} {a : Fin 3 → ℝ} {m c t : ℝ}, 0 < c → InnerSegmentation.normSq3 (v t) < c ^ 2 → (∀ (i : Fin 3), HasDerivAt (fun s => v s i) (a i) t) → ∀ (i : Fin 3), HasDerivAt (fun s => m * InnerSegmentation.sVec c (v s) * v s i) (m * InnerSegmentation.sVec c (v t) * a i + m * InnerSegmentation.sVec c (v t) ^ 3 / c ^ 2 * InnerSegmentation.dot3 (v t) a * v t i) t` | propext, Classical.choice, Quot.sound |
| `InnerSegmentation.sVec.eq_1` | `SegmentationInertia` | `∀ (c : ℝ) (v : Fin 3 → ℝ), InnerSegmentation.sVec c v = 1 / √(1 - InnerSegmentation.normSq3 v / c ^ 2)` | propext, Classical.choice, Quot.sound |
| `InnerSegmentation.segmentation_ode_unique_lorentz` | `SegmentationInertia` | `∀ {S : ℝ → ℝ} {c : ℝ}, 0 < c → S 0 = 1 → (∀ (u : ℝ), \|u\| < c → ∃ dS, HasDerivAt S dS u ∧ (c ^ 2 - u ^ 2) * dS = u * S u) → ∀ {v : ℝ}, \|v\| < c → S v = 1 / √(1 - v ^ 2 / c ^ 2) ∧ 1 / S v = √(1 - v ^ 2 / c ^ 2) ∧ S v - 1 = 1 / √(1 - v ^ 2 / c ^ 2) - 1` | propext, Classical.choice, Quot.sound |
| `InnerSegmentation.segmentation_ode_unique_lorentz._simp_1_1` | `SegmentationInertia` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 2] [NeZero 2], (2 = 0) = False` | propext |
| `InnerSegmentation.segmentation_ode_unique_lorentz._simp_1_2` | `SegmentationInertia` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 3] [NeZero 3], (3 = 0) = False` | propext |
| `InnerSegmentation.segmentation_ode_unique_lorentz._simp_1_3` | `SegmentationInertia` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 4] [NeZero 4], (4 = 0) = False` | propext |
| `InnerSegmentation.segmentation_ode_unique_lorentz._simp_1_4` | `SegmentationInertia` | `∀ {M₀ : Type u_1} [inst : Mul M₀] [inst_1 : Zero M₀] [NoZeroDivisors M₀] {a b : M₀}, a ≠ 0 → b ≠ 0 → (a * b = 0) = False` | propext |
| `InnerSegmentation.segmentation_ode_unique_lorentz._simp_1_5` | `SegmentationInertia` | `∀ {M₀ : Type u_1} [inst : MonoidWithZero M₀] {a : M₀} [IsReduced M₀] (n : ℕ), a ≠ 0 → (a ^ n = 0) = False` | propext |
| `InnerSegmentation.segmentation_ode_unique_lorentz._simp_1_6` | `SegmentationInertia` | `∀ {G₀ : Type u_3} [inst : GroupWithZero G₀] {a : G₀} (n : ℤ), a ≠ 0 → (a ^ n = 0) = False` | propext, Classical.choice, Quot.sound |
| `InnerSegmentation.segmentation_ode_unique_lorentz._simp_1_7` | `SegmentationInertia` | `∀ {R : Type u_1} [inst : AddMonoidWithOne R] [CharZero R] (n : ℕ), (↑n + 1 = 0) = False` | propext |
| `InnerSegmentation.work_energy_ode_from_segmentation` | `SegmentationInertia` | `∀ {S : ℝ → ℝ} {dS m c v : ℝ}, m ≠ 0 → HasDerivAt S dS v → have E := fun u => m * c ^ 2 * S u; have p := fun u => m * u * S u; HasDerivAt E (m * c ^ 2 * dS) v ∧ HasDerivAt p (m * S v + m * v * dS) v ∧ (m * c ^ 2 * dS = v * (m * S v + m * v * dS) ↔ (c ^ 2 - v ^ 2) * dS = v * S v)` | propext, Classical.choice, Quot.sound |
| `TraversalClock.clockDerivative` | `TraversalClock` | `∀ {θ : ℝ → ℝ} {a : ℝ}, HasDerivAt θ a 0 → HasDerivAt (fun s => Real.exp s * θ s) (θ 0 + a) 0` | propext, Classical.choice, Quot.sound |
| `TraversalClock.continuumRatio` | `TraversalClock` | `Filter.Tendsto (fun x => x * Real.cos x / Real.sin x) (nhdsWithin 0 {0}ᶜ) (nhds 1)` | propext, Classical.choice, Quot.sound |
| `TraversalClock.requiredSlope` | `TraversalClock` | `∀ (θ a b : ℝ), b ≠ 0 → (b * (θ + a) = b * Real.tan θ ↔ a = Real.tan θ - θ)` | propext, Classical.choice, Quot.sound |
| `TraversalClock.virial` | `TraversalClock` | `∀ (T V : ℝ), deriv (fun l => l ^ 2 * T + l * V) 1 = 0 → 2 * T + V = 0 ∧ T + V = -T` | propext, Classical.choice, Quot.sound |
| `InnerSegmentation.scalar_composition_nogo` | `TwoComponentTransfer` | `∀ (S : ℝ → ℝ), (∀ (η : ℝ), 0 < S η) → (∀ (η : ℝ), S (-η) = S η) → (∀ (η₁ η₂ : ℝ), S (η₁ + η₂) = S η₁ * S η₂) → ∀ (η : ℝ), S η = 1` | propext, Classical.choice, Quot.sound |
| `InnerSegmentation.spinor_current_identity` | `TwoComponentTransfer` | `∀ (ψ : Fin 2 → ℂ), have ρp := Complex.normSq (ψ 0); have ρm := Complex.normSq (ψ 1); have S := ρp + ρm; have J := ρp - ρm; S ^ 2 - J ^ 2 = 4 * ρp * ρm` | propext, Classical.choice, Quot.sound |
| `InnerSegmentation.spinor_current_lorentz` | `TwoComponentTransfer` | `∀ {ψ : Fin 2 → ℂ}, 0 < Complex.normSq (ψ 0) → 0 < Complex.normSq (ψ 1) → have ρp := Complex.normSq (ψ 0); have ρm := Complex.normSq (ψ 1); have S := ρp + ρm; have J := ρp - ρm; have n := √(S ^ 2 - J ^ 2); have β := J / S; 0 < n ∧ n / S = √(1 - β ^ 2) ∧ S / n = 1 / √(1 - β ^ 2)` | propext, Classical.choice, Quot.sound |
| `InnerSegmentation.transfer_invariant_deriv` | `TwoComponentTransfer` | `∀ {S J : ℝ → ℝ}, (∀ (η : ℝ), HasDerivAt S (J η) η) → (∀ (η : ℝ), HasDerivAt J (S η) η) → ∀ (η : ℝ), HasDerivAt (fun x => S x ^ 2 - J x ^ 2) 0 η` | propext, Classical.choice, Quot.sound |
| `InnerSegmentation.transfer_lorentz_factor` | `TwoComponentTransfer` | `∀ (η : ℝ), have S := Real.cosh η; have J := Real.sinh η; have β := J / S; S ^ 2 - J ^ 2 = 1 ∧ S = 1 / √(1 - β ^ 2) ∧ 1 / S = √(1 - β ^ 2)` | propext, Classical.choice, Quot.sound |
| `InnerSegmentation.transfer_ode_solution` | `TwoComponentTransfer` | `∀ (η : ℝ), HasDerivAt Real.cosh (Real.sinh η) η ∧ HasDerivAt Real.sinh (Real.cosh η) η ∧ Real.cosh 0 = 1 ∧ Real.sinh 0 = 0` | propext, Classical.choice, Quot.sound |
| `InnerSegmentation.transfer_ode_unique` | `TwoComponentTransfer` | `∀ {S J : ℝ → ℝ}, (∀ (η : ℝ), HasDerivAt S (J η) η) → (∀ (η : ℝ), HasDerivAt J (S η) η) → S 0 = 1 → J 0 = 0 → ∀ (η : ℝ), S η = Real.cosh η ∧ J η = Real.sinh η` | propext, Classical.choice, Quot.sound |

## SSZ-V16 – SSZ: Phasenmodell V16 - Geometry through Correlation

| Satz | Modul | Elaborierter Typ | Axiome |
|---|---|---|---|
| `CarmenCore.V16.denom._proof_1` | `Correlation` | `(1 + 1).AtLeastTwo` | propext |
| `CarmenCore.V16.denom_difference` | `Correlation` | `∀ (b q r u : ℝ), CarmenCore.V16.denom b q u - CarmenCore.V16.denom b r u = 2 * b ^ 2 * (r - q) * u * (1 - u)` | propext, Classical.choice, Quot.sound |
| `CarmenCore.V16.denom_lower` | `Correlation` | `∀ (b q u : ℝ), q ≤ 1 → 0 ≤ u → u ≤ 1 → 1 - b ^ 2 ≤ CarmenCore.V16.denom b q u` | propext, Classical.choice, Quot.sound |
| `CarmenCore.V16.denom_positive` | `Correlation` | `∀ (b q u : ℝ), b ^ 2 < 1 → q ≤ 1 → 0 ≤ u → u ≤ 1 → 0 < CarmenCore.V16.denom b q u` | propext, Classical.choice, Quot.sound |
| `CarmenCore.V16.denom_strict` | `Correlation` | `∀ (b q r u : ℝ), b ≠ 0 → q < r → 0 < u → u < 1 → CarmenCore.V16.denom b r u < CarmenCore.V16.denom b q u` | propext, Classical.choice, Quot.sound |
| `CarmenCore.V16.fourth_covariance` | `Correlation` | `∀ (q : ℝ), (7 + 6 * q + 2 * q ^ 2) / 15 - (2 / 5 + 1 / 9) = (-2 + 18 * q + 6 * q ^ 2) / 45` | propext, Classical.choice, Quot.sound |
| `CarmenCore.V16.fourth_orthogonal` | `Correlation` | `(-2 + 18 * 0 + 6 * 0 ^ 2) / 45 = -2 / 45` | propext, Classical.choice, Quot.sound |
| `CarmenCore.V16.kernel_pair_difference` | `Correlation` | `∀ (b q r u : ℝ), CarmenCore.V16.denom b q u ≠ 0 → CarmenCore.V16.denom b r u ≠ 0 → 1 / CarmenCore.V16.denom b r u - 1 / CarmenCore.V16.denom b q u = 2 * b ^ 2 * (r - q) * u * (1 - u) / (CarmenCore.V16.denom b q u * CarmenCore.V16.denom b r u)` | propext, Classical.choice, Quot.sound |
| `CarmenCore.V16.reciprocal_difference` | `Correlation` | `∀ (a b : ℝ), a ≠ 0 → b ≠ 0 → 1 / b - 1 / a = (a - b) / (a * b)` | propext, Classical.choice, Quot.sound |
| `CarmenCore.V16.reciprocal_difference._simp_1_1` | `Correlation` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 2] [NeZero 2], (2 = 0) = False` | propext |
| `CarmenCore.V16.reciprocal_difference._simp_1_2` | `Correlation` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 3] [NeZero 3], (3 = 0) = False` | propext |
| `CarmenCore.V16.reciprocal_difference._simp_1_3` | `Correlation` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 4] [NeZero 4], (4 = 0) = False` | propext |
| `CarmenCore.V16.reciprocal_difference._simp_1_4` | `Correlation` | `∀ {M₀ : Type u_1} [inst : Mul M₀] [inst_1 : Zero M₀] [NoZeroDivisors M₀] {a b : M₀}, a ≠ 0 → b ≠ 0 → (a * b = 0) = False` | propext |
| `CarmenCore.V16.reciprocal_difference._simp_1_5` | `Correlation` | `∀ {M₀ : Type u_1} [inst : MonoidWithZero M₀] {a : M₀} [IsReduced M₀] (n : ℕ), a ≠ 0 → (a ^ n = 0) = False` | propext |
| `CarmenCore.V16.reciprocal_difference._simp_1_6` | `Correlation` | `∀ {G₀ : Type u_3} [inst : GroupWithZero G₀] {a : G₀} (n : ℤ), a ≠ 0 → (a ^ n = 0) = False` | propext, Classical.choice, Quot.sound |
| `CarmenCore.V16.reciprocal_difference._simp_1_7` | `Correlation` | `∀ {R : Type u_1} [inst : AddMonoidWithOne R] [CharZero R] (n : ℕ), (↑n + 1 = 0) = False` | propext |
| `CarmenCore.V16.second_covariance` | `Correlation` | `∀ (q : ℝ), (2 + q) / 3 - 2 / 3 = q / 3` | propext, Classical.choice, Quot.sound |
| `CarmenCore.V16.tetra_gram_action` | `Correlation` | `∀ (a b c d : ℝ), a + b + c + d = 0 → a - (b + c + d) / 3 = 4 * a / 3` | propext, Classical.choice, Quot.sound |
| `CarmenCore.V16.tetra_gram_row` | `Correlation` | `1 + 3 * (-1 / 3) = 0` | propext, Classical.choice, Quot.sound |
| `CarmenCore.V16.tetra_second` | `Correlation` | `-1 / 3 / 3 = -1 / 9` | propext, Classical.choice, Quot.sound |
| `CarmenCore.V16.tetra_variance_sixth` | `Correlation` | `(2 / √3) ^ 2 / 105 = 4 / 315` | propext, Classical.choice, Quot.sound |

## SSZ-V17 – SSZ: Phasenmodell V17 - Geometry from Phase Relations

| Satz | Modul | Elaborierter Typ | Axiome |
|---|---|---|---|
| `SSZ.V17.centered_row_sum` | `PhaseRelations` | `1 + 3 * (-1 / 3) = 0` | propext, Classical.choice, Quot.sound |
| `SSZ.V17.covariance_distinct` | `PhaseRelations` | `-1 / 4 * (1 / 4) = -1 / 16` | propext, Classical.choice, Quot.sound |
| `SSZ.V17.cyclic_centering` | `PhaseRelations` | `∀ (p q : ℝ), 1 + 2 * p + q = 0 → q = -1 - 2 * p` | propext, Classical.choice, Quot.sound |
| `SSZ.V17.equal_offdiag` | `PhaseRelations` | `∀ (q : ℝ), 1 + 3 * q = 0 → q = -1 / 3` | propext, Classical.choice, Quot.sound |
| `SSZ.V17.generic_simplex` | `PhaseRelations` | `∀ (m q : ℝ), m > 1 → 1 + (m - 1) * q = 0 → q = -1 / (m - 1)` | propext, Classical.choice, Quot.sound |
| `SSZ.V17.normalized_distinct` | `PhaseRelations` | `-1 / 16 / (3 / 16) = -1 / 3` | propext, Classical.choice, Quot.sound |
| `SSZ.V17.simplex_eigenvalue` | `PhaseRelations` | `∀ (x y z w : ℝ), x + y + z + w = 0 → x - y / 3 - z / 3 - w / 3 = 4 * x / 3` | propext, Classical.choice, Quot.sound |
| `SSZ.V17.variance_quarter` | `PhaseRelations` | `1 / 4 - (1 / 4) ^ 2 = 3 / 16` | propext, Classical.choice, Quot.sound |

## SSZ-V18 – SSZ: Phasenmodell V18 - The Hidden Alternating Mode

| Satz | Modul | Elaborierter Typ | Axiome |
|---|---|---|---|
| `SSZ.V18.alternating_cancel` | `AlternatingMode` | `∀ (a b : ℝ), a + b + (a - b) = 2 * a` | propext, Classical.choice, Quot.sound |
| `SSZ.V18.detector_inverse` | `AlternatingMode` | `∀ (m a b c : ℝ), (m + a + c - (m + b - c) + (m - a + c) - (m - b - c)) / 4 = c` | propext, Classical.choice, Quot.sound |
| `SSZ.V18.first_quadrature` | `AlternatingMode` | `∀ (m a c : ℝ), (m + a + c - (m - a + c)) / 2 = a` | propext, Classical.choice, Quot.sound |
| `SSZ.V18.latency_sum` | `AlternatingMode` | `∀ (m c : ℝ), m + c + (m - c) + (m + c) + (m - c) = 4 * m` | propext, Classical.choice, Quot.sound |
| `SSZ.V18.mean_inverse` | `AlternatingMode` | `∀ (m a b c : ℝ), (m + a + c + (m + b - c) + (m - a + c) + (m - b - c)) / 4 = m` | propext, Classical.choice, Quot.sound |
| `SSZ.V18.nonlinear_detector` | `AlternatingMode` | `∀ (m a b : ℝ), ((m + a) ^ 2 - (m + b) ^ 2 + (m - a) ^ 2 - (m - b) ^ 2) / 4 = (a ^ 2 - b ^ 2) / 2` | propext, Classical.choice, Quot.sound |
| `SSZ.V18.quadrature_identity` | `AlternatingMode` | `∀ (x y : ℝ), x ^ 2 + y ^ 2 = 1 → (x ^ 2 - y ^ 2) ^ 2 + (2 * x * y) ^ 2 = 1` | propext, Classical.choice, Quot.sound |
| `SSZ.V18.second_quadrature` | `AlternatingMode` | `∀ (m b c : ℝ), (m + b - c - (m - b - c)) / 2 = b` | propext, Classical.choice, Quot.sound |

## SSZ-V19 – SSZ: Phasenmodell V19 - Phase Correlations and Stress-Energy

| Satz | Modul | Elaborierter Typ | Axiome |
|---|---|---|---|
| `SSZ.V19.boost_flux` | `PhaseStress` | `∀ (u γ β : ℝ), γ ^ 2 * β * (u + u / 3) = 4 / 3 * u * γ ^ 2 * β` | propext, Classical.choice, Quot.sound |
| `SSZ.V19.enthalpy` | `PhaseStress` | `∀ (u : ℝ), u + u / 3 = 4 * u / 3` | propext, Classical.choice, Quot.sound |
| `SSZ.V19.fourth_norm` | `PhaseStress` | `1 / 4 + 3 / 4 * (-1 / 3) ^ 4 - 1 / 5 = 8 / 135` | propext, Classical.choice, Quot.sound |
| `SSZ.V19.full_extension_diagonal` | `PhaseStress` | `∀ (b : ℝ), 1 + 2 * b = 0 → b = -1 / 2` | propext, Classical.choice, Quot.sound |
| `SSZ.V19.null_coefficient` | `PhaseStress` | `∀ (a : ℝ), 1 + a / 4 = 0 → a = -4` | propext, Classical.choice, Quot.sound |
| `SSZ.V19.null_off_diagonal` | `PhaseStress` | `-1 / 3 - 1 = -4 / 3` | propext, Classical.choice, Quot.sound |
| `SSZ.V19.pair_cone` | `PhaseStress` | `∀ (x y : ℝ), 0 ≤ x → 0 ≤ y → x ^ 2 + y ^ 2 - (x + y) ^ 2 ≤ 0` | propext, Classical.choice, Quot.sound |
| `SSZ.V19.relative_entry` | `PhaseStress` | `4 / 3 - 1 / 3 = 1` | propext, Classical.choice, Quot.sound |
| `SSZ.V19.third_norm` | `PhaseStress` | `1 / 4 + 3 / 4 * (-1 / 3) ^ 3 = 2 / 9` | propext, Classical.choice, Quot.sound |
| `SSZ.V19.trace_radiation` | `PhaseStress` | `∀ (u : ℝ), -u + 3 * (u / 3) = 0` | propext, Classical.choice, Quot.sound |

## SSZ-V20 – SSZ: Phasenmodell V20 - Causal Phase Geometry and Conservation

| Satz | Modul | Elaborierter Typ | Axiome |
|---|---|---|---|
| `SSZV20.conformal_scale` | `CausalPhase` | `∀ (r s q : ℝ), r ^ 2 * q - r ^ 2 * s ^ 2 = r ^ 2 * (q - s ^ 2)` | propext, Classical.choice, Quot.sound |
| `SSZV20.contrast_identity` | `CausalPhase` | `∀ (a b c d : ℝ), 4 / 3 * (a * a + b * b + c * c + d * d) - 4 / 3 * (a + b + c + d) ^ 2 = -(8 / 3) * (a * b + a * c + a * d + b * c + b * d + c * d)` | propext, Classical.choice, Quot.sound |
| `SSZV20.fixed_basis_no_exchange` | `CausalPhase` | `∀ {V : Type u_1} [AddGroup V] (K : V → V), Function.Injective K → ∀ (x y : V), K x = K y → x = y` | – |
| `SSZV20.positive_contrast` | `CausalPhase` | `∀ (a b c d : ℝ), 0 ≤ a → 0 ≤ b → 0 ≤ c → 0 ≤ d → a * a + b * b + c * c + d * d ≤ (a + b + c + d) ^ 2` | propext, Classical.choice, Quot.sound |
| `SSZV20.pure_null` | `CausalPhase` | `∀ (a : ℝ), 4 / 3 * a ^ 2 - 4 / 3 * a ^ 2 = 0` | propext, Classical.choice, Quot.sound |
| `SSZV20.radiation_step` | `CausalPhase` | `∀ (φ a : ℝ), φ ≠ 0 → a ≠ 0 → 1 / (φ * a) ^ 4 = 1 / φ ^ 4 * (1 / a ^ 4)` | propext, Classical.choice, Quot.sound |
| `SSZV20.sharp_selector` | `CausalPhase` | `∀ (α : ℝ), 1 - α = 0 → α = 1` | propext, Classical.choice, Quot.sound |

## SSZ-V21 – SSZ: Phasenmodell V21 - Phase Mass

| Satz | Modul | Elaborierter Typ | Axiome |
|---|---|---|---|
| `SSZV21.contrast_mass` | `PhaseMass` | `∀ (a b c d : ℝ), SSZV21.massSq a b c d = (a + b + c + d) ^ 2 - (4 / 3 * (a * a + b * b + c * c + d * d) - 1 / 3 * (a + b + c + d) ^ 2)` | propext, Classical.choice, Quot.sound |
| `SSZV21.equal_mass` | `PhaseMass` | `∀ (a : ℝ), SSZV21.massSq a a a a = 16 * a ^ 2` | propext, Classical.choice, Quot.sound |
| `SSZV21.massSq._proof_1` | `PhaseMass` | `(7 + 1).AtLeastTwo` | propext |
| `SSZV21.massSq._proof_2` | `PhaseMass` | `(2 + 1).AtLeastTwo` | propext |
| `SSZV21.mass_max_identity` | `PhaseMass` | `∀ (a b c d : ℝ), (a + b + c + d) ^ 2 - SSZV21.massSq a b c d = 4 / 3 * ((a - (a + b + c + d) / 4) ^ 2 + (b - (a + b + c + d) / 4) ^ 2 + (c - (a + b + c + d) / 4) ^ 2 + (d - (a + b + c + d) / 4) ^ 2)` | propext, Classical.choice, Quot.sound |
| `SSZV21.mass_nonneg` | `PhaseMass` | `∀ (a b c d : ℝ), 0 ≤ a → 0 ≤ b → 0 ≤ c → 0 ≤ d → 0 ≤ SSZV21.massSq a b c d` | propext, Classical.choice, Quot.sound |
| `SSZV21.mode_mass` | `PhaseMass` | `∀ (m a b d : ℝ), SSZV21.massSq (m + a + d) (m + b - d) (m - a + d) (m - b - d) = 16 * m ^ 2 - 8 / 3 * (a ^ 2 + b ^ 2) - 16 / 3 * d ^ 2` | propext, Classical.choice, Quot.sound |
| `SSZV21.pure_mass` | `PhaseMass` | `∀ (a : ℝ), SSZV21.massSq a 0 0 0 = 0` | propext, Classical.choice, Quot.sound |
| `SSZV21.scale_mass` | `PhaseMass` | `∀ (r a b c d : ℝ), SSZV21.massSq (r * a) (r * b) (r * c) (r * d) = r ^ 2 * SSZV21.massSq a b c d` | propext, Classical.choice, Quot.sound |

## SSZ-V22 – SSZ: Phasenmodell V22 - Phase Binding

| Satz | Modul | Elaborierter Typ | Axiome |
|---|---|---|---|
| `SSZ.V22.energy_fraction` | `PhaseBinding` | `∀ (Er Es : ℝ), Er = 2 * Es → 3 * Er = 2 * (Er + Es)` | propext, Classical.choice, Quot.sound |
| `SSZ.V22.equilibrium_scale` | `PhaseBinding` | `∀ (B R p : ℝ), p ≠ 0 → 2 * (B / p ^ 3) * (p * R) ^ 3 = 2 * B * R ^ 3` | propext, Classical.choice, Quot.sound |
| `SSZ.V22.equilibrium_scale._simp_1_1` | `PhaseBinding` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 2] [NeZero 2], (2 = 0) = False` | propext |
| `SSZ.V22.equilibrium_scale._simp_1_2` | `PhaseBinding` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 3] [NeZero 3], (3 = 0) = False` | propext |
| `SSZ.V22.equilibrium_scale._simp_1_3` | `PhaseBinding` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 4] [NeZero 4], (4 = 0) = False` | propext |
| `SSZ.V22.equilibrium_scale._simp_1_4` | `PhaseBinding` | `∀ {M₀ : Type u_1} [inst : Mul M₀] [inst_1 : Zero M₀] [NoZeroDivisors M₀] {a b : M₀}, a ≠ 0 → b ≠ 0 → (a * b = 0) = False` | propext |
| `SSZ.V22.equilibrium_scale._simp_1_5` | `PhaseBinding` | `∀ {M₀ : Type u_1} [inst : MonoidWithZero M₀] {a : M₀} [IsReduced M₀] (n : ℕ), a ≠ 0 → (a ^ n = 0) = False` | propext |
| `SSZ.V22.equilibrium_scale._simp_1_6` | `PhaseBinding` | `∀ {G₀ : Type u_3} [inst : GroupWithZero G₀] {a : G₀} (n : ℤ), a ≠ 0 → (a ^ n = 0) = False` | propext, Classical.choice, Quot.sound |
| `SSZ.V22.equilibrium_scale._simp_1_7` | `PhaseBinding` | `∀ {R : Type u_1} [inst : AddMonoidWithOne R] [CharZero R] (n : ℕ), (↑n + 1 = 0) = False` | propext |
| `SSZ.V22.mode_energy_rate` | `PhaseBinding` | `∀ (q v k : ℝ), v * (-k * q) + k * q * v = 0` | propext, Classical.choice, Quot.sound |
| `SSZ.V22.radial_gap` | `PhaseBinding` | `∀ (x : ℝ), x ≠ 0 → (2 / x + x ^ 2) / 3 - 1 = (x - 1) ^ 2 * (x + 2) / (3 * x)` | propext, Classical.choice, Quot.sound |
| `SSZ.V22.radial_gap_nonneg` | `PhaseBinding` | `∀ (x : ℝ), 0 < x → 0 ≤ (x - 1) ^ 2 * (x + 2) / (3 * x)` | propext, Classical.choice, Quot.sound |
| `SSZ.V22.stress_cancel` | `PhaseBinding` | `∀ (Er Es : ℝ), Er = 2 * Es → Er / 3 - 2 * Es / 3 = 0` | propext, Classical.choice, Quot.sound |

## SSZ-V23 – SSZ: Phasenmodell V23 - Intrinsic Phase Binding

| Satz | Modul | Elaborierter Typ | Axiome |
|---|---|---|---|
| `SSZ.V23.charge_lower_identity` | `IntrinsicPhaseBinding` | `∀ (q n w : ℝ), n ≠ 0 → q ^ 2 / (4 * n) + w ^ 2 * n - w * q = (q - 2 * w * n) ^ 2 / (4 * n)` | propext, Classical.choice, Quot.sound |
| `SSZ.V23.dilation_curvature` | `IntrinsicPhaseBinding` | `∀ (a c : ℝ), 0 < a → 0 ≤ c → 0 < 12 * a + 6 * c` | propext, Classical.choice, Quot.sound |
| `SSZ.V23.fixed_charge_lower` | `IntrinsicPhaseBinding` | `∀ (q n w : ℝ), 0 < n → w * q ≤ q ^ 2 / (4 * n) + w ^ 2 * n` | propext, Classical.choice, Quot.sound |
| `SSZ.V23.potential_lower` | `IntrinsicPhaseBinding` | `∀ (s g a b : ℝ), 0 ≤ s → 0 ≤ g → s * b ≤ s * (g * (s - a) ^ 2 + b)` | propext, Classical.choice, Quot.sound |
| `SSZ.V23.potential_square` | `IntrinsicPhaseBinding` | `∀ (s m l g : ℝ), g ≠ 0 → m ^ 2 * s - l * s ^ 2 + g * s ^ 3 = s * (g * (s - l / (2 * g)) ^ 2 + (m ^ 2 - l ^ 2 / (4 * g)))` | propext, Classical.choice, Quot.sound |
| `SSZ.V23.potential_square._simp_1_1` | `IntrinsicPhaseBinding` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 2] [NeZero 2], (2 = 0) = False` | propext |
| `SSZ.V23.potential_square._simp_1_2` | `IntrinsicPhaseBinding` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 3] [NeZero 3], (3 = 0) = False` | propext |
| `SSZ.V23.potential_square._simp_1_3` | `IntrinsicPhaseBinding` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 4] [NeZero 4], (4 = 0) = False` | propext |
| `SSZ.V23.potential_square._simp_1_4` | `IntrinsicPhaseBinding` | `∀ {M₀ : Type u_1} [inst : Mul M₀] [inst_1 : Zero M₀] [NoZeroDivisors M₀] {a b : M₀}, a ≠ 0 → b ≠ 0 → (a * b = 0) = False` | propext |
| `SSZ.V23.potential_square._simp_1_5` | `IntrinsicPhaseBinding` | `∀ {M₀ : Type u_1} [inst : MonoidWithZero M₀] {a : M₀} [IsReduced M₀] (n : ℕ), a ≠ 0 → (a ^ n = 0) = False` | propext |
| `SSZ.V23.potential_square._simp_1_6` | `IntrinsicPhaseBinding` | `∀ {G₀ : Type u_3} [inst : GroupWithZero G₀] {a : G₀} (n : ℤ), a ≠ 0 → (a ^ n = 0) = False` | propext, Classical.choice, Quot.sound |
| `SSZ.V23.potential_square._simp_1_7` | `IntrinsicPhaseBinding` | `∀ {R : Type u_1} [inst : AddMonoidWithOne R] [CharZero R] (n : ℕ), (↑n + 1 = 0) = False` | propext |
| `SSZ.V23.stress_difference` | `IntrinsicPhaseBinding` | `∀ (a b c : ℝ), a + b - c - (a - b - c) = 2 * b` | propext, Classical.choice, Quot.sound |
| `SSZ.V23.virial_pressure` | `IntrinsicPhaseBinding` | `∀ (a b c : ℝ), -3 * a + b + 3 * c = 0 → a - c - b / 3 = 0` | propext, Classical.choice, Quot.sound |

## SSZ-V24 – SSZ: Phasenmodell V24 - Discrete Phase Resonance

| Satz | Modul | Elaborierter Typ | Axiome |
|---|---|---|---|
| `SSZ.V24.angular_source` | `DiscretePhaseResonance` | `∀ (x y : ℝ), -y * (4 * x ^ 3 - 12 * x * y ^ 2) + x * (-12 * x ^ 2 * y + 4 * y ^ 3) = 16 * x * y * (y ^ 2 - x ^ 2)` | propext, Classical.choice, Quot.sound |
| `SSZ.V24.anisotropy._proof_1` | `DiscretePhaseResonance` | `(5 + 1).AtLeastTwo` | propext |
| `SSZ.V24.complete_square` | `DiscretePhaseResonance` | `∀ (m l g s : ℝ), g ≠ 0 → m ^ 2 * s - l * s ^ 2 + g * s ^ 3 = s * (g * (s - l / (2 * g)) ^ 2 + (m ^ 2 - l ^ 2 / (4 * g)))` | propext, Classical.choice, Quot.sound |
| `SSZ.V24.complete_square._simp_1_1` | `DiscretePhaseResonance` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 2] [NeZero 2], (2 = 0) = False` | propext |
| `SSZ.V24.complete_square._simp_1_2` | `DiscretePhaseResonance` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 3] [NeZero 3], (3 = 0) = False` | propext |
| `SSZ.V24.complete_square._simp_1_3` | `DiscretePhaseResonance` | `∀ {α : Type u_2} [inst : Zero α] [inst_1 : OfNat α 4] [NeZero 4], (4 = 0) = False` | propext |
| `SSZ.V24.complete_square._simp_1_4` | `DiscretePhaseResonance` | `∀ {M₀ : Type u_1} [inst : Mul M₀] [inst_1 : Zero M₀] [NoZeroDivisors M₀] {a b : M₀}, a ≠ 0 → b ≠ 0 → (a * b = 0) = False` | propext |
| `SSZ.V24.complete_square._simp_1_5` | `DiscretePhaseResonance` | `∀ {M₀ : Type u_1} [inst : MonoidWithZero M₀] {a : M₀} [IsReduced M₀] (n : ℕ), a ≠ 0 → (a ^ n = 0) = False` | propext |
| `SSZ.V24.complete_square._simp_1_6` | `DiscretePhaseResonance` | `∀ {G₀ : Type u_3} [inst : GroupWithZero G₀] {a : G₀} (n : ℤ), a ≠ 0 → (a ^ n = 0) = False` | propext, Classical.choice, Quot.sound |
| `SSZ.V24.complete_square._simp_1_7` | `DiscretePhaseResonance` | `∀ {R : Type u_1} [inst : AddMonoidWithOne R] [CharZero R] (n : ℕ), (↑n + 1 = 0) = False` | propext |
| `SSZ.V24.harmonic_scaling` | `DiscretePhaseResonance` | `∀ (a x y : ℝ), SSZ.V24.anisotropy (a * x) (a * y) = a ^ 4 * SSZ.V24.anisotropy x y` | propext, Classical.choice, Quot.sound |
| `SSZ.V24.noncontinuous_example` | `DiscretePhaseResonance` | `SSZ.V24.anisotropy 1 0 ≠ SSZ.V24.anisotropy (√2 / 2) (√2 / 2)` | propext, Classical.choice, Quot.sound |
| `SSZ.V24.quarter_invariance` | `DiscretePhaseResonance` | `∀ (x y : ℝ), SSZ.V24.anisotropy (-y) x = SSZ.V24.anisotropy x y` | propext, Classical.choice, Quot.sound |
| `SSZ.V24.quartic_control` | `DiscretePhaseResonance` | `∀ (m g s : ℝ), 0 ≤ m → 0 ≤ g → 2 * m * √g * s ≤ m ^ 2 + g * s ^ 2` | propext, Classical.choice, Quot.sound |
