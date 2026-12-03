/-
§16 ContinuousSpectralCertificate — beweisbares globales Eigenwert- und
Rayleigh-Untergrenzengate und Negativprobe ohne Abdeckungs- oder
Fehlerannahme.

Umgebung (WORKSTATE.md): offline geprüft mit Lean 4.35.0-rc4, Mathlib
2da3ab0a20dc0c66f56a557e37df39f7d36cb953. Kein Fit, kein sorry, keine
Axiom-Injektion; Originaldateien werden nicht berührt (Research Integrity,
RESEARCH_INTEGRITY_NO_FITTING_NO_CIRCULARITY.md §5/§7: ein kompilierter
Satz über idealisierte Eingaben zertifiziert keine reale Produktionskette —
genau deshalb wird hier auch keine behauptet).

Inhalt:
  1. λ_actual := Rayleigh-Minimum (sInf über die Einheitssphäre, homogen),
     λ_grid_cert := Minimum über ein endliches Raster.
  2. Annahmefreies globales Gate: λ_actual ≥ c genau dann, wenn die
     Quadratform überall durch c·‖u‖² kontrolliert wird (Definitionsebene).
  3. Unterscheidung Weyl/Rayleigh: ein einzelner Eigenwert (Weyl) liefert
     nur λ_actual ≤ μ; die explizit ausgewiesene Rayleigh-Annahme
     (Eigenvektor + globale Schranke) ist die Brücke zu λ_actual = μ.
  4. Zentrale annahmefreie Aussage: das Raster-Minimum ist stets eine
     OBERE Schranke für λ_actual (rayleighMin_le_gridCert).
  5. Korrigiertes Gate λ_actual ≥ λ_grid_cert − L·h NUR unter drei
     offengelegten Annahmen: Erreichbarkeit des Infinums, Cover-Radius h,
     Lipschitz-Schranke L auf der Sphäre.
  6. Negativprobe (annahmefrei): für A = diag(0,1) auf ℝ² ist
     λ_actual = 0, und für JEDES nichtleere endliche Raster, das den
     Minimiererraum {u | u 1 = 0} meidet, gilt λ_grid_cert > 0; das naive
     Gate λ_actual ≥ λ_grid_cert ist also falsch — ohne jede Abdeckungs-,
     Lipschitz- oder Fehlerannahme, für beliebig feine endliche Raster.
     Ein positives Raster allein zertifiziert nichts nach unten.
-/
import Mathlib

open scoped InnerProductSpace

namespace ContinuousSpectralCertificate

/-- Jedes endliche reelle Punktset ist nach unten beschränkt. -/
lemma bddBelow_coe (Q : Finset ℝ) : BddBelow (↑Q : Set ℝ) := by
  rcases Q.eq_empty_or_nonempty with h0 | hne
  · refine ⟨0, fun y hy => ?_⟩
    simp [h0] at hy
  · obtain ⟨m, -, hmin⟩ : ∃ m ∈ Q, ∀ x ∈ Q, m ≤ x :=
      ⟨Q.min' hne, Finset.min'_mem Q hne, fun x hx => Finset.min'_le Q x hx⟩
    exact ⟨m, fun y hy => hmin y (Finset.mem_coe.mp hy)⟩

/-! ## 1. λ_actual, λ_grid_cert und das annahmefreie globale Gate -/

section RayleighGate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- λ_actual: das konkret definierte Rayleigh-Minimum — Infimum der Werte
⟪u, A u⟫_ℝ über die Einheitssphäre. Wegen der Homogenität der quadratischen
Form (quadForm_smul) ist dies das Infimum des Rayleigh-Quotienten
⟪u, A u⟫_ℝ / ‖u‖² über alle u ≠ 0. -/
noncomputable def rayleighMin (A : E →L[ℝ] E) : ℝ :=
  sInf ((fun u => ⟪u, A u⟫_ℝ) '' {u : E | ‖u‖ = 1})

/-- λ_grid_cert: Minimalwert der quadratischen Form über ein endliches
Raster G (auf unitärem G ist dies das Rayleigh-Minimum des Rasters). -/
noncomputable def gridCert (A : E →L[ℝ] E) (G : Finset E) : ℝ :=
  sInf (↑(G.image fun u => ⟪u, A u⟫_ℝ) : Set ℝ)

/-- Homogenität der quadratischen Form (Sphäre vs. Quotient). -/
lemma quadForm_smul (A : E →L[ℝ] E) (t : ℝ) (u : E) :
    ⟪t • u, A (t • u)⟫_ℝ = t * t * ⟪u, A u⟫_ℝ := by
  rw [map_smul, real_inner_smul_left, real_inner_smul_right]
  ring

omit [InnerProductSpace ℝ E] in
lemma norm_ne_zero_of_ne_zero {u : E} (hu : u ≠ 0) : ‖u‖ ≠ 0 := by
  intro h
  rw [norm_eq_zero] at h
  exact hu h

/-- Der auf ‖u‖⁻¹ skalierte Vektor liegt auf der Einheitssphäre. -/
lemma norm_smul_inv_self {u : E} (hu : u ≠ 0) : ‖(‖u‖⁻¹ : ℝ) • u‖ = 1 := by
  have hnu : ‖u‖ ≠ 0 := norm_ne_zero_of_ne_zero hu
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.2 (norm_nonneg u)),
    inv_mul_cancel₀ hnu]

/-- Die Sphärenwerte der quadratischen Form sind nach unten beschränkt
(Stetigkeit des stetigen linearen Operators). -/
lemma rayleighMin_bddBelow (A : E →L[ℝ] E) :
    BddBelow ((fun u => ⟪u, A u⟫_ℝ) '' {u : E | ‖u‖ = 1}) := by
  refine ⟨-‖A‖, fun y hy => ?_⟩
  obtain ⟨u, hu, rfl⟩ := hy
  have h1 : |⟪u, A u⟫_ℝ| ≤ ‖u‖ * ‖A u‖ := abs_real_inner_le_norm u (A u)
  have h2 : ‖A u‖ ≤ ‖A‖ * ‖u‖ := ContinuousLinearMap.le_opNorm A u
  rw [hu] at h1 h2
  have hq : -|⟪u, A u⟫_ℝ| ≤ ⟪u, A u⟫_ℝ := by
    rcases le_total 0 (⟪u, A u⟫_ℝ) with h | h
    · linarith [abs_of_nonneg h]
    · linarith [abs_of_nonpos h]
  linarith

/-- λ_actual liegt unter jedem Sphärenwert. -/
lemma rayleighMin_le (A : E →L[ℝ] E) {u : E} (hu : ‖u‖ = 1) :
    rayleighMin A ≤ ⟪u, A u⟫_ℝ := by
  exact csInf_le (rayleighMin_bddBelow A) (Set.mem_image_of_mem _ hu)

/-- λ_actual ≤ Rayleigh-Quotient an jeder nichttrivialen Stelle. -/
lemma rayleighMin_le_quotient (A : E →L[ℝ] E) {u : E} (hu : u ≠ 0) :
    rayleighMin A ≤ ⟪u, A u⟫_ℝ / ‖u‖ ^ 2 := by
  have hnu : ‖u‖ ≠ 0 := norm_ne_zero_of_ne_zero hu
  refine le_trans (rayleighMin_le A (norm_smul_inv_self hu)) ?_
  have hval : (‖u‖⁻¹ : ℝ) * ‖u‖⁻¹ * ⟪u, A u⟫_ℝ = ⟪u, A u⟫_ℝ / ‖u‖ ^ 2 := by
    field_simp
  rw [quadForm_smul, hval]

/-- Globale Untergrenze: eine einheitliche Quadratform-Untergrenze liefert
c ≤ λ_actual (annahmefrei, reine Definitionslogik). -/
lemma le_rayleighMin_of_forall (A : E →L[ℝ] E) {c : ℝ}
    (hglob : ∀ u : E, c * ‖u‖ ^ 2 ≤ ⟪u, A u⟫_ℝ) (hne : ∃ w : E, ‖w‖ = 1) :
    c ≤ rayleighMin A := by
  obtain ⟨w, hw⟩ := hne
  refine le_csInf ⟨⟪w, A w⟫_ℝ, Set.mem_image_of_mem _ hw⟩ ?_
  rintro y ⟨x, hx, rfl⟩
  rw [Set.mem_ofPred_eq] at hx
  simpa [hx] using hglob x

/-- **Das globale Rayleigh-Untergrenzengate (annahmefrei):**
λ_actual ≥ c genau dann, wenn die quadratische Form überall durch
c·‖u‖² kontrolliert wird. Ohne diese punktweise Kontrolle über den
ganz Raum gibt es kein beweisbares globales Untergrenzengate — siehe
die Negativprobe für endliche Raster. -/
theorem rayleighMin_ge_iff (A : E →L[ℝ] E) (c : ℝ) (hne : ∃ w : E, ‖w‖ = 1) :
    c ≤ rayleighMin A ↔ ∀ u : E, c * ‖u‖ ^ 2 ≤ ⟪u, A u⟫_ℝ := by
  constructor
  · intro hc u
    rcases eq_or_ne u 0 with h0 | h0
    · subst h0
      simp
    · have hnu : ‖u‖ ≠ 0 := norm_ne_zero_of_ne_zero h0
      have hq := rayleighMin_le_quotient A h0
      have h2 : c * ‖u‖ ^ 2 ≤ (⟪u, A u⟫_ℝ / ‖u‖ ^ 2) * ‖u‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (le_trans hc hq) (sq_nonneg ‖u‖)
      rwa [div_mul_cancel₀ (⟪u, A u⟫_ℝ) (pow_ne_zero 2 hnu)] at h2
  · exact fun hglob => le_rayleighMin_of_forall A hglob hne

/-! ## 2. Weyl- vs. Rayleigh-Annahme und die Brücke -/

/-- **Weyl-Richtung:** ein einzelner Eigenwert μ liefert nur die OBERE
Schranke λ_actual ≤ μ. Aus „μ ist Eigenwert“ folgt keine Untergrenze. -/
theorem rayleighMin_le_of_eigenvalue (A : E →L[ℝ] E) (μ : ℝ)
    (h : ∃ v : E, v ≠ 0 ∧ A v = μ • v) : rayleighMin A ≤ μ := by
  obtain ⟨v, hv0, hv⟩ := h
  have hnv : ‖v‖ ≠ 0 := norm_ne_zero_of_ne_zero hv0
  refine le_trans (rayleighMin_le A (norm_smul_inv_self hv0)) ?_
  have hval : (‖v‖⁻¹ : ℝ) * ‖v‖⁻¹ * ⟪v, A v⟫_ℝ = μ := by
    rw [hv, real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
  rw [quadForm_smul, hval]

/-- **Explizit ausgewiesene Rayleigh-Annahme** (Beweislast offen gelegt,
nicht axiomatisch injiziert): μ ist Eigenwert UND globale untere Schranke
der quadratischen Form. Im endlich-dimensionalen Fall ist dies für den
kleinsten Eigenwert eines selbstadjungierten Operators ein Satz
(Rayleigh-Ritz); hier wird die Last explizit getragen und für den
konkreten Gegenbeispiel-Operator auch nachgewiesen. -/
structure RayleighAssumption (A : E →L[ℝ] E) (μ : ℝ) : Prop where
  /-- Es gibt einen Eigenvektor zum Wert μ. -/
  eigvec : ∃ v : E, v ≠ 0 ∧ A v = μ • v
  /-- μ ist globale untere Schranke der quadratischen Form. -/
  lower : ∀ u : E, μ * ‖u‖ ^ 2 ≤ ⟪u, A u⟫_ℝ

/-- **Brücke:** unter der Rayleigh-Annahme ist λ_actual = μ.
(Weyl-Hälfte: Eigenwert ⟹ λ ≤ μ; Rayleigh-Hälfte: globale Schranke
⟹ μ ≤ λ. Beide Richtungen sind oben annahmefrei bewiesen.) -/
theorem rayleighMin_eq_of_rayleighAssumption (A : E →L[ℝ] E) {μ : ℝ}
    (h : RayleighAssumption A μ) (hne : ∃ w : E, ‖w‖ = 1) :
    rayleighMin A = μ :=
  le_antisymm (rayleighMin_le_of_eigenvalue A μ h.eigvec)
    (le_rayleighMin_of_forall A h.lower hne)

/-! ## 3. Rasterzertifikat: nur obere Schranke (annahmefrei) -/

/-- λ_grid_cert liegt unter jedem Rasterwert. -/
lemma gridCert_le (A : E →L[ℝ] E) {G : Finset E} {u : E} (hu : u ∈ G) :
    gridCert A G ≤ ⟪u, A u⟫_ℝ := by
  have hmem : ⟪u, A u⟫_ℝ ∈ ↑(G.image fun w => ⟪w, A w⟫_ℝ : Finset ℝ) :=
    Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨u, hu, rfl⟩)
  exact csInf_le (bddBelow_coe _) hmem

/-- **Zentrale annahmefreie Aussage:** das Raster-Minimum ist eine OBERE
Schranke für λ_actual. Als untere Schranke kann ein endliches Raster ohne
Zusatzannahmen niemals dienen (Negativprobe, §5). -/
theorem rayleighMin_le_gridCert (A : E →L[ℝ] E) {G : Finset E} (hG : G.Nonempty)
    (hunit : ∀ u ∈ G, ‖u‖ = 1) : rayleighMin A ≤ gridCert A G := by
  obtain ⟨x, hx⟩ := hG.image fun u => ⟪u, A u⟫_ℝ
  refine le_csInf ⟨x, Finset.mem_coe.mpr hx⟩ ?_
  rintro y hy
  obtain ⟨u, huG, huv⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
  rw [← huv]
  exact rayleighMin_le A (hunit u huG)

/-! ## 4. Korrigiertes Gate λ_actual ≥ λ_grid_cert − L·h
(nur unter drei offengelegten Annahmen) -/

/-- **Korrigiertes Gate:** unter (i) Erreichbarkeit des Infinums auf der
Sphäre, (ii) Cover-Radius h (jeder Sphärenpunkt liegt nahe am Raster),
(iii) Lipschitz-Schranke L der quadratischen Form auf der Sphäre gilt
λ_actual ≥ λ_grid_cert − L·h. Diese drei Annahmen (Abdeckung, Lipschitz,
Erreichbarkeit) sind genau die Beweislast, die §§14–16,22 separat
nachweisen verlangen — das naive Gate ohne sie ist falsch (§5). -/
theorem lipGate (A : E →L[ℝ] E) {G : Finset E} {L h : ℝ} (hL : 0 ≤ L)
    (hunit : ∀ u ∈ G, ‖u‖ = 1)
    (hcover : ∀ w : E, ‖w‖ = 1 → ∃ g ∈ G, dist w g ≤ h)
    (hLip : ∀ w₁ w₂ : E, ‖w₁‖ = 1 → ‖w₂‖ = 1 →
        |⟪w₁, A w₁⟫_ℝ - ⟪w₂, A w₂⟫_ℝ| ≤ L * dist w₁ w₂)
    (hatt : ∃ v : E, ‖v‖ = 1 ∧ rayleighMin A = ⟪v, A v⟫_ℝ) :
    rayleighMin A ≥ gridCert A G - L * h := by
  obtain ⟨v, hv1, hvq⟩ := hatt
  obtain ⟨g, hgG, hgd⟩ := hcover v hv1
  have hgc : gridCert A G ≤ ⟪g, A g⟫_ℝ := gridCert_le A hgG
  obtain ⟨hl1, -⟩ := abs_le.mp (hLip v g hv1 (hunit g hgG))
  calc rayleighMin A = ⟪v, A v⟫_ℝ := hvq
    _ ≥ ⟪g, A g⟫_ℝ - L * dist v g := by linarith
    _ ≥ gridCert A G - L * h := by
        have hmul : L * dist v g ≤ L * h := mul_le_mul_of_nonneg_left hgd hL
        linarith

end RayleighGate

/-! ## 5. Negativprobe: A = diag(0,1) auf ℝ² — kein endliches Raster
zertifiziert eine positive Untergrenze (annahmefrei) -/

/-- Der konkrete Gegenbeispiel-Operator: diag(0,1) auf ℝ², also
A u = (u 1) • e₁. Selbstadjungiert, positiv semidefinit; quadratische
Form ⟪u, A u⟫_ℝ = (u 1)². -/
noncomputable def A2 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.proj 1).smulRight (EuclideanSpace.single 1 (1:ℝ))

lemma A2_apply (u : EuclideanSpace ℝ (Fin 2)) :
    A2 u = (u 1) • EuclideanSpace.single 1 (1:ℝ) := by
  simp [A2, ContinuousLinearMap.smulRight_apply]

/-- Quadratische Form des Gegenbeispiels. -/
lemma quadForm_A2 (u : EuclideanSpace ℝ (Fin 2)) : ⟪u, A2 u⟫_ℝ = (u 1) ^ 2 := by
  rw [A2_apply, real_inner_smul_right, EuclideanSpace.inner_single_right, one_mul,
    conj_trivial, pow_two]

lemma single11_apply : (EuclideanSpace.single 1 (1:ℝ) : EuclideanSpace ℝ (Fin 2)) 1 = 1 := by
  simp

/-- Die Standard-Einheitsvektoren sind Sphärenpunkte. -/
lemma norm_single_one (i : Fin 2) :
    ‖(EuclideanSpace.single i (1:ℝ) : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
  have h2 : ‖EuclideanSpace.single i (1:ℝ)‖ ^ 2 = (1:ℝ) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, pow_two, EuclideanSpace.inner_single_left]
    simp
  have hnn : 0 ≤ ‖EuclideanSpace.single i (1:ℝ)‖ := norm_nonneg _
  have h' : ‖EuclideanSpace.single i (1:ℝ)‖ * ‖EuclideanSpace.single i (1:ℝ)‖
      = (1:ℝ) * 1 := by
    rw [← pow_two, ← pow_two]
    exact h2
  rcases mul_self_eq_mul_self_iff.mp h' with h1 | h1
  · exact h1
  · linarith

lemma single_one_ne_zero (i : Fin 2) :
    EuclideanSpace.single i (1:ℝ) ≠ (0 : EuclideanSpace ℝ (Fin 2)) := by
  intro h
  have h1 := norm_single_one i
  rw [h, norm_zero] at h1
  norm_num at h1

/-- e₀ ist Eigenvektor zum Eigenwert 0. -/
lemma A2_apply_e0 :
    A2 (EuclideanSpace.single 0 (1:ℝ)) = (0:ℝ) • EuclideanSpace.single 0 (1:ℝ) := by
  rw [A2_apply]
  simp

/-- Die Rayleigh-Annahme ist für A2 mit μ = 0 ERFÜLLT — die Brücke ist
somit für den Gegenbeispiel-Operator eine bewiesene Instanz, keine Annahme. -/
lemma A2_rayleighAssumption : RayleighAssumption A2 0 :=
  ⟨⟨EuclideanSpace.single 0 (1:ℝ), single_one_ne_zero 0, A2_apply_e0⟩,
   fun u => by
    rw [quadForm_A2]
    simpa using sq_nonneg (u 1)⟩

/-- λ_actual für den Gegenbeispiel-Operator ist 0 (via Brücke: e₀ ist
Eigenvektor zum Wert 0 mit globaler Schranke (u 1)² ≥ 0). -/
lemma rayleighMin_A2_eq_zero : rayleighMin A2 = 0 :=
  rayleighMin_eq_of_rayleighAssumption A2 A2_rayleighAssumption
    ⟨EuclideanSpace.single 1 (1:ℝ), norm_single_one 1⟩

/-- Für ein nichtleeres endliches Raster, das die Gerade {u | u 1 = 0}
meidet, ist λ_grid_cert strikt positiv. -/
theorem gridCert_A2_pos {G : Finset (EuclideanSpace ℝ (Fin 2))} (hG : G.Nonempty)
    (hmiss : ∀ u ∈ G, u 1 ≠ 0) : 0 < gridCert A2 G := by
  have hQne : (G.image fun u => ⟪u, A2 u⟫_ℝ).Nonempty := hG.image _
  obtain ⟨m, hmQ, hmin⟩ : ∃ m ∈ G.image (fun u => ⟪u, A2 u⟫_ℝ),
      ∀ x ∈ G.image (fun u => ⟪u, A2 u⟫_ℝ), m ≤ x :=
    ⟨(G.image fun u => ⟪u, A2 u⟫_ℝ).min' hQne, Finset.min'_mem _ hQne,
      fun x hx => Finset.min'_le _ x hx⟩
  obtain ⟨u₀, hu₀G, hq₀⟩ := Finset.mem_image.mp hmQ
  have hpos : 0 < m := by
    rw [← hq₀, quadForm_A2]
    exact sq_pos_of_ne_zero (hmiss u₀ hu₀G)
  have heq : gridCert A2 G = m := by
    simp only [gridCert]
    exact le_antisymm (csInf_le (bddBelow_coe _) (Finset.mem_coe.mpr hmQ))
      (le_csInf (Finset.coe_nonempty.mpr hQne)
        fun x hx => hmin x (Finset.mem_coe.mp hx))
  rw [heq]
  exact hpos

/-- **Negativprobe (annahmefrei, für beliebiges endliches Raster):**
Für jedes nichtleere endliche Raster G, das die Gerade {u | u 1 = 0}
meidet, gilt 0 < λ_grid_cert, aber λ_actual = 0. Das naive Gate
λ_actual ≥ λ_grid_cert ist also FALSCH — ohne jede Abdeckungs-,
Lipschitz- oder Fehlerannahme. Feinere endliche Raster ändern daran
nichts: der Minimierer liegt auf der gemiedenen Geraden, jede endliche
Punktmenge daneben erzeugt ein streng positives, aber ungültiges
„Zertifikat“. -/
theorem negativeProbe {G : Finset (EuclideanSpace ℝ (Fin 2))} (hG : G.Nonempty)
    (hmiss : ∀ u ∈ G, u 1 ≠ 0) :
    0 < gridCert A2 G ∧ ¬ (rayleighMin A2 ≥ gridCert A2 G) := by
  refine ⟨gridCert_A2_pos hG hmiss, ?_⟩
  intro hc
  rw [rayleighMin_A2_eq_zero] at hc
  exact lt_irrefl (gridCert A2 G)
    (lt_of_le_of_lt hc (gridCert_A2_pos hG hmiss))

/-- Konkretes positives Raster: G = {e₁} (unitär). Dann ist
λ_grid_cert = 1 (der maximal mögliche Wert!), λ_actual = 0, und das
naive Gate scheitert: 0 ≥ 1 ist falsch. -/
theorem negativeProbeExplicit :
    0 < gridCert A2 {EuclideanSpace.single 1 (1:ℝ)} ∧
    rayleighMin A2 = 0 ∧
    ¬ (rayleighMin A2 ≥ gridCert A2 {EuclideanSpace.single 1 (1:ℝ)}) := by
  have hcert : gridCert A2 {EuclideanSpace.single 1 (1:ℝ)} = 1 := by
    have himg : ({EuclideanSpace.single 1 (1:ℝ)} : Finset _).image
        (fun u => ⟪u, A2 u⟫_ℝ) = {(1:ℝ)} := by
      rw [Finset.image_singleton, quadForm_A2, single11_apply]
      simp
    simp only [gridCert, himg, Finset.coe_singleton, csInf_singleton]
  refine ⟨by rw [hcert]; norm_num, rayleighMin_A2_eq_zero, ?_⟩
  intro hc
  rw [rayleighMin_A2_eq_zero, hcert] at hc
  norm_num at hc

/-- **Weyl allein genügt nicht:** A2 hat den positiven Eigenwert μ = 1
(Eigenvektor e₁), aber λ_actual = 0 < 1. Ein Eigenwert liefert nur die
obere Schranke (rayleighMin_le_of_eigenvalue); die Untergrenzen-Brücke
braucht die volle Rayleigh-Annahme (Eigenvektor + globale Schranke). -/
theorem weylInsufficient :
    ∃ v : EuclideanSpace ℝ (Fin 2), v ≠ 0 ∧ A2 v = (1:ℝ) • v ∧ rayleighMin A2 < 1 := by
  refine ⟨EuclideanSpace.single 1 (1:ℝ), single_one_ne_zero 1, ?_, ?_⟩
  · rw [A2_apply, single11_apply, one_smul]
  · rw [rayleighMin_A2_eq_zero]
    norm_num

#print axioms rayleighMin_ge_iff
#print axioms rayleighMin_le_of_eigenvalue
#print axioms rayleighMin_eq_of_rayleighAssumption
#print axioms rayleighMin_le_gridCert
#print axioms lipGate
#print axioms rayleighMin_A2_eq_zero
#print axioms gridCert_A2_pos
#print axioms negativeProbe
#print axioms negativeProbeExplicit
#print axioms weylInsufficient

end ContinuousSpectralCertificate
