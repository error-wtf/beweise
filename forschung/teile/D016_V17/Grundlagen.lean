import Mathlib
/-
Grundlagen.lean – Teil D016 (V17 – Geometry from Phase Relations, TeX)
Textgrundlage: /home/error/Dokumente/SSZ_V17/manuscript.tex
SHA-256: bea692c5856cd9b9ad5e662ed6f953f509ba7a94bbf3d8a2417e72554ce8a9f4
Enthält: das endliche Ereignisensemble Ω = {0,1,2,3} mit dem gleichmäßigen Zählmaß, die
Indikatorfunktionen X_i und die zentrierten Variablen Y_i, die Kovarianzmatrix C, die
normierte Korrelationsmatrix G, den Projektor P auf den Kontrastraum, das Spektrum von G,
die Simplexaussage und die Gram-Faktorisierung in einem dreidimensionalen reellen
Hilbertraum (Aussagen D016-C001 bis D016-C011 und D016-C042).
-/
namespace Teil.D016_V17

/-- Das gleichmäßige Zählmaß auf Ω = Fin 4 als Erwartungsfunctional: E f = (1/4)·∑ f.
Definition nach D016-C002 (Zeile 18). -/
noncomputable def E (f : Fin 4 → ℝ) : ℝ := (∑ j, f j) / 4

@[simp] lemma Eval (f : Fin 4 → ℝ) : E f = (∑ j, f j) / 4 := rfl

/-- Indikatorfunktionen X_i(j) = 1_{j=i}. Definition nach D016-C002 (Zeile 18). -/
def X (i : Fin 4) : Fin 4 → ℝ := fun j => if j = i then (1:ℝ) else 0

@[simp] lemma Xval (i j : Fin 4) : X i j = if j = i then (1:ℝ) else 0 := rfl

/-- Zentrierte Indikatorvariablen Y_i = X_i − 1/4. Definition nach D016-C006 (Zeile 20). -/
noncomputable def Y (i : Fin 4) : Fin 4 → ℝ := fun j => X i j - (1:ℝ)/4

lemma Y_app (i j : Fin 4) : Y i j = X i j - (1:ℝ)/4 := rfl

@[simp] lemma Yval (i j : Fin 4) : Y i j = if j = i then (3:ℝ)/4 else -(1:ℝ)/4 := by
  by_cases h : j = i <;> simp [Y, X, h] <;> norm_num

/-- Hilfslemma: Summe einer fallweise konstanten Funktion über Fin 4. -/
lemma sum_ite_const (i : Fin 4) (a b : ℝ) : (∑ j, (if j = i then a else b)) = a + 3 * b := by
  rw [Fin.sum_univ_four]
  fin_cases i <;> simp <;> ring

/-- Definition nach D016-C006 (Zeile 20): die Zentrierung Y_i = X_i − 1/4 mit Zeilensummen null. -/
theorem D016_C006 : (∀ (i j : Fin 4), Y i j = X i j - (1:ℝ)/4) ∧
    (∀ i : Fin 4, ∑ j, Y i j = 0) := by
  refine ⟨fun i j => rfl, fun i => ?_⟩
  simp only [Yval, sum_ite_const]
  norm_num

/-- Definition nach D016-C002 (Zeile 18): Ω = Fin 4 mit dem gleichmäßigen Zählmaß E und den
Indikatoren X_i(j) = 1_{j=i}; das Phasenlabel j_n = n mod 4 ist die Identifikation
n ↦ n mod 4 auf Fin 4. -/
theorem D016_C002 : (∀ (i j : Fin 4), X i j = if j = i then (1:ℝ) else 0) ∧
    (∀ f : Fin 4 → ℝ, E f = (∑ j, f j) / 4) := ⟨fun _ _ => rfl, fun _ => rfl⟩

/-- D016-C003 (Zeile 18): die vier Indikator-Identitäten ∑_i X_i = 1, X_i X_j = 0 (i ≠ j),
X_i² = X_i, E X_i = 1/4 unter dem gleichmäßigen Zählmaß. -/
theorem D016_C003 : (∀ j : Fin 4, ∑ i, X i j = 1) ∧
    (∀ i j k : Fin 4, i ≠ j → X i k * X j k = 0) ∧
    (∀ i k : Fin 4, X i k * X i k = X i k) ∧
    (∀ i : Fin 4, E (X i) = (1:ℝ)/4) := by
  refine ⟨fun j => ?_, ?_, ?_, ?_⟩
  · simp
  · intro i j k hne
    by_cases hik : k = i
    · subst hik; simp [hne]
    · by_cases hjk : k = j
      · subst hjk; simp [hik]
      · simp [hik, hjk]
  · intro i k; by_cases h : k = i <;> simp [h]
  · intro i; simp

/-- Hilfslemma zu D016-C007: die Erwartung des Produkts Y_i Y_j. -/
lemma EY (i j : Fin 4) : E (fun k => Y i k * Y j k) = if i = j then (3:ℝ)/16 else -(1:ℝ)/16 := by
  rw [Eval, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> simp <;> norm_num

/-- Die Kovarianzmatrix C_ij = E(Y_i Y_j). Definition nach D016-C007 (Zeile 21). -/
noncomputable def Cm : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j => E (fun k => Y i k * Y j k)

@[simp] lemma Cmval (i j : Fin 4) : Cm i j = E (fun k => Y i k * Y j k) := rfl

/-- D016-C007 (Zeile 21): C_ij = E(Y_i Y_j) = (1/4)·δ_ij − 1/16. -/
theorem D016_C007 : ∀ i j : Fin 4, Cm i j = (if i = j then (1:ℝ)/4 else 0) - 1/16 := by
  intro i j
  rw [Cmval, EY]
  rcases eq_or_ne i j with h | h <;> simp only [h] <;> norm_num

/-- Die normierte Korrelationsmatrix G_ij = C_ij / (3/16). Definition nach D016-C008 (Zeile 21). -/
noncomputable def Gm : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j => Cm i j / ((3:ℝ)/16)

@[simp] lemma Gmval (i j : Fin 4) : Gm i j = (if i = j then (4:ℝ)/3 else 0) - 1/3 := by
  rw [Gm, Matrix.of_apply, D016_C007]
  rcases eq_or_ne i j with h | h <;> simp only [h] <;> norm_num

lemma Gm_diag (i : Fin 4) : Gm i i = 1 := by simp; norm_num

lemma Gm_off {i j : Fin 4} (h : i ≠ j) : Gm i j = -(1:ℝ)/3 := by
  rw [Gmval]; simp [h]; norm_num

/-- Normierte Kovarianz und ihre Einträge. -/
theorem D016_C008 (i j : Fin 4) :
    Gm i j = Cm i j / ((3:ℝ)/16) ∧ Gm i i = 1 ∧
    (i ≠ j → Gm i j = -(1:ℝ)/3) := ⟨rfl, Gm_diag i, Gm_off⟩
/-- Eintrageweise Multiplikation und Skalarisierung von 4×4-Matrizen (Hilfslemmas). -/
lemma mulM_app (M N : Matrix (Fin 4) (Fin 4) ℝ) (i j : Fin 4) :
    (M * N) i j = ∑ k, M i k * N k j := by
  rw [Matrix.mul_apply]

lemma smulM_app (r : ℝ) (M : Matrix (Fin 4) (Fin 4) ℝ) (i j : Fin 4) :
    (r • M) i j = r * M i j := rfl

/-- Der orthogonale Projektor P = I₄ − (1/4)·11ᵀ auf den Kontrastraum. Definition nach
D016-C009 (Zeile 22). -/
noncomputable def Pm : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j => if i = j then (3:ℝ)/4 else -(1:ℝ)/4

@[simp] lemma Pmval (i j : Fin 4) : Pm i j = if i = j then (3:ℝ)/4 else -(1:ℝ)/4 := rfl

lemma Pm_mulVec (v : Fin 4 → ℝ) (i : Fin 4) :
    Pm.mulVec v i = v i - (∑ j, v j)/4 := by
  rw [Matrix.mulVec_apply]
  show (∑ j, Pm i j * v j) = v i - (∑ j, v j)/4
  rw [Fin.sum_univ_four, Fin.sum_univ_four]
  fin_cases i <;> simp <;> ring

/-- D016-C009 (Zeile 22): G = (4/3)·P, wobei P = I₄ − (1/4)·11ᵀ symmetrisch und idempotent ist,
den Kontrastraum {v : ∑ v = 0} punktweise festhält und 1 auf null abbildet; umgekehrt gilt
Pᵥv = v nur auf dem Kontrastraum. -/
theorem D016_C009 : Gm = ((4:ℝ)/3) • Pm ∧ (∀ i j : Fin 4, Pm i j = Pm j i) ∧ (Pm * Pm = Pm) ∧
    (∀ v : Fin 4 → ℝ, Pm.mulVec v = fun i => v i - (∑ j, v j)/4) ∧
    (∀ v : Fin 4 → ℝ, (∑ j, v j) = 0 → Pm.mulVec v = v) ∧
    (∀ v : Fin 4 → ℝ, Pm.mulVec v = v → (∑ j, v j) = 0) := by
  refine ⟨?_, ?_, ?_, fun v => funext fun i => Pm_mulVec v i, ?_, ?_⟩
  · ext i j; rw [smulM_app, Pmval, Gmval]
    by_cases h : i = j <;> simp [h] <;> norm_num
  · intro i j; rw [Pmval, Pmval]; by_cases h : i = j
    · subst h; rfl
    · simp [h, Ne.symm h]
  · ext i j
    show (∑ k, Pm i k * Pm k j) = Pm i j
    rw [Fin.sum_univ_four]
    fin_cases i <;> fin_cases j <;> simp <;> norm_num
  · intro v hv; funext i; rw [Pm_mulVec, hv]; ring
  · intro v hv
    have h0 := congrFun hv (0:Fin 4)
    rw [Pm_mulVec] at h0
    linarith

/-- Der Kontrastraum 1^⊥ als Kern der Summenabbildung. Definition nach D016-C009 (Zeile 22). -/
def sumLm : (Fin 4 → ℝ) →ₗ[ℝ] ℝ where
  toFun v := ∑ j, v j
  map_add' v w := by simp [Finset.sum_add_distrib]
  map_smul' c v := by simp [Finset.mul_sum]

def Kontra : Submodule ℝ (Fin 4 → ℝ) := LinearMap.ker sumLm

lemma mem_Kontra (v : Fin 4 → ℝ) : v ∈ Kontra ↔ (∑ j, v j) = 0 := by
  show v ∈ LinearMap.ker sumLm ↔ _
  rw [LinearMap.mem_ker]
  rfl

lemma finrank_Kontra : Module.finrank ℝ ↥Kontra = 3 := by
  have h1 : sumLm.range = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro r
    refine ⟨Pi.single (0:Fin 4) r, ?_⟩
    simp [sumLm]
  have h2 := LinearMap.finrank_range_add_finrank_ker (K := ℝ) sumLm
  rw [h1, finrank_top] at h2
  have h3 : Module.finrank ℝ ℝ = 1 := by simp
  have h4 : Module.finrank ℝ (Fin 4 → ℝ) = 4 := by simp
  rw [h3, h4] at h2
  have h5 : Module.finrank ℝ ↥Kontra = Module.finrank ℝ ↥sumLm.ker := rfl
  rw [h5]
  linarith

lemma Gm_mulVec (v : Fin 4 → ℝ) (i : Fin 4) :
    Gm.mulVec v i = (4:ℝ)/3 * v i - (1:ℝ)/3 * (∑ j, v j) := by
  rw [Matrix.mulVec_apply]
  show (∑ j, Gm i j * v j) = (4:ℝ)/3 * v i - (1:ℝ)/3 * (∑ j, v j)
  rw [Fin.sum_univ_four, Fin.sum_univ_four]
  fin_cases i <;> simp <;> ring

lemma Gm_mulVecLin (v : Fin 4 → ℝ) (i : Fin 4) :
    Gm.mulVecLin v i = (4:ℝ)/3 * v i - (1:ℝ)/3 * (∑ j, v j) := Gm_mulVec v i

/-- Zeugenvektor (1, −1, 0, 0) für den Eigenwert 4/3 von G (Hilfsdefinition zu D016-C010). -/
def w42 : Fin 4 → ℝ := fun i => if i = 0 then (1:ℝ) else if i = 1 then -1 else 0

lemma w42_neq0 : w42 ≠ 0 := by
  intro h
  exact absurd (congrFun h 0) (by norm_num [w42, Pi.zero_apply])

lemma w42_eig : Gm.mulVec w42 = ((4:ℝ)/3) • w42 := by
  funext i
  rw [Gm_mulVec]
  have hs : (∑ j, w42 j) = 0 := by
    rw [Fin.sum_univ_four]
    norm_num [w42]
  simp only [Pi.smul_apply, smul_eq_mul, hs, mul_zero, sub_zero]

/-- D016-C010 (Zeile 22): G·1 = 0, G² = (4/3)·G, das Spektrum von G ist (0, 4/3, 4/3, 4/3):
jeder komplexe Eigenwert ist 0 oder 4/3, 0 ist einfach (Eigenraum = konstante Vektoren),
4/3 ist dreifach (Eigenraum = Kontrastraum, Dimension 3), und beide Eigenwerte werden
angenommen. -/
theorem D016_C010 :
    (Gm.mulVec (fun _ => (1:ℝ)) = 0) ∧ ((fun _ : Fin 4 => (1:ℝ)) ≠ 0) ∧
    (Gm * Gm = ((4:ℝ)/3) • Gm) ∧
    (∀ (lam : ℂ) (v : Fin 4 → ℂ), (Gm.map Complex.ofReal).mulVec v = lam • v → v ≠ 0 →
      lam = 0 ∨ lam = (4:ℝ)/3) ∧
    (∀ v : Fin 4 → ℝ, Gm.mulVec v = 0 ↔ ∃ c : ℝ, v = fun _ => c) ∧
    (∀ v : Fin 4 → ℝ, Gm.mulVec v = ((4:ℝ)/3) • v ↔ (∑ j, v j) = 0) ∧
    (∃ v : Fin 4 → ℝ, v ≠ 0 ∧ Gm.mulVec v = ((4:ℝ)/3) • v) ∧
    (Module.finrank ℝ ↥Kontra = 3) := by
  refine ⟨?_, by intro h; exact absurd (congrFun h 0) (by norm_num [Pi.zero_apply]),
    ?_, ?_, ?_, ?_, ⟨w42, w42_neq0, w42_eig⟩, finrank_Kontra⟩
  · funext i; rw [Gm_mulVec]; norm_num
  · ext i j
    show (∑ k, Gm i k * Gm k j) = (4:ℝ)/3 * Gm i j
    rw [Fin.sum_univ_four]
    fin_cases i <;> fin_cases j <;> simp <;> norm_num
  · intro lam v hv hv0
    have hGG : (Gm.map Complex.ofReal) * (Gm.map Complex.ofReal) = ((4:ℝ)/3 : ℂ) •
        (Gm.map Complex.ofReal) := by
      ext i j
      show (∑ k, (Gm.map Complex.ofReal) i k * (Gm.map Complex.ofReal) k j) =
        ((4:ℝ)/3 : ℂ) * (Gm.map Complex.ofReal) i j
      rw [Fin.sum_univ_four]
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.map_apply, Gmval] <;> norm_num
    have h2 : ((Gm.map Complex.ofReal) * (Gm.map Complex.ofReal)).mulVec v = lam ^ 2 • v := by
      rw [← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul, hv, smul_smul, ← pow_two]
    have h3 : ((Gm.map Complex.ofReal) * (Gm.map Complex.ofReal)).mulVec v =
        (((4:ℝ)/3 : ℂ) * lam) • v := by
      rw [hGG, Matrix.smul_mulVec, hv, smul_smul]
    have h4 : lam ^ 2 • v = (((4:ℝ)/3 : ℂ) * lam) • v := by rw [← h2, h3]
    have h5 : (lam ^ 2 - ((4:ℝ)/3 : ℂ) * lam) • v = 0 := by
      rw [sub_smul, h4, sub_self]
    rcases smul_eq_zero.mp h5 with h6 | h6
    · have h7 : lam * (lam - ((4:ℝ)/3 : ℂ)) = 0 := by
        have h8 : lam ^ 2 - ((4:ℝ)/3 : ℂ) * lam = lam * (lam - ((4:ℝ)/3 : ℂ)) := by ring
        rw [← h8]; exact h6
      rcases mul_eq_zero.mp h7 with h9 | h9
      · exact Or.inl h9
      · exact Or.inr (sub_eq_zero.mp h9)
    · exact absurd h6 hv0
  · intro v; constructor
    · intro hv
      refine ⟨(∑ j, v j)/4, funext fun i => ?_⟩
      have h := Gm_mulVec v i
      rw [hv, Pi.zero_apply] at h
      field_simp at h ⊢
      linarith
    · rintro ⟨c, rfl⟩
      funext i
      rw [Gm_mulVec]
      have hs : (∑ j : Fin 4, (fun _ => c) j) = 4 * c := by simp
      rw [hs, Pi.zero_apply]
      ring
  · intro v; constructor
    · intro hv
      have h := Gm_mulVec v 0
      rw [hv, Pi.smul_apply, smul_eq_mul] at h
      field_simp at h
      linarith
    · intro hv; funext i
      show Gm.mulVec v i = (4:ℝ)/3 * v i
      rw [Gm_mulVec, hv]
      ring

/-- Hilfslemma zu D016-C011: Erwartung unter Skalierung. -/
lemma exp_div (f g : Fin 4 → ℝ) (s : ℝ) (hs : s ≠ 0) :
    E (fun k => f k / s * (g k / s)) = E (fun k => f k * g k) / s ^ 2 := by
  rw [Eval, Eval]
  have hd : ∀ k : Fin 4, f k / s * (g k / s) = f k * g k / s ^ 2 := by
    intro k
    field_simp

  rw [Finset.sum_congr rfl fun k _ => hd k, ← Finset.sum_div]
  ring

/-- Das statistische Skalarprodukt (inneres Produkt von L²(Ω) unter dem gleichmäßigen
Zählmaß): Einnder u v = E(uv). Definition nach D016-C011 (Zeile 22). -/
noncomputable def Einnder (u v : Fin 4 → ℝ) : ℝ := E (fun k => u k * v k)

/-- Die normierten Simplexvektoren Y_i/√(3/16). Definition nach D016-C011 (Zeile 22). -/
noncomputable def usimp : Fin 4 → Fin 4 → ℝ := fun i k => Y i k / Real.sqrt ((3:ℝ)/16)

lemma usimpval (i k : Fin 4) : usimp i k = Y i k / Real.sqrt ((3:ℝ)/16) := rfl

lemma Einnder_usimp (i j : Fin 4) : Einnder (usimp i) (usimp j) = Gm i j := by
  have h1 : Einnder (usimp i) (usimp j) =
      E (fun k => Y i k * Y j k) / ((3:ℝ)/16) := by
    show E (fun k => usimp i k * usimp j k) = E (fun k => Y i k * Y j k) / ((3:ℝ)/16)
    simp only [usimpval]
    rw [exp_div (Y i) (Y j) _ (by positivity), Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3/16)]
  exact h1

/-- D016-C011 (Zeile 22): die vier Funktionen Y_i/√(3/16) bilden im reellen L²(Ω) einen
regulären Simplex: Einheitsvektoren (Norm 1 bezüglich des statistischen Skalarprodukts)
mit paarweisem innerem Produkt −1/3. -/
theorem D016_C011 : (∀ i : Fin 4, Einnder (usimp i) (usimp i) = 1) ∧
    (∀ i j : Fin 4, i ≠ j → Einnder (usimp i) (usimp j) = -(1:ℝ)/3) := by
  refine ⟨fun i => ?_, fun i j h => ?_⟩
  · rw [Einnder_usimp, Gm_diag]
  · rw [Einnder_usimp, Gm_off h]

/-- D016-C001 (Zeile 16): Hauptresultat – der gleich gewichtete Vierphasenzyklus über
zentrierte Indikatorfunktionen liefert eine normierte Kovarianzmatrix G mit Rang drei
und paarweisen Einträgen −1/3 (Diagonale 1). Die Konstruktion setzt keinen physikalischen
Raum voraus (der interpretative Teil ist unter D016-C012 als Deutung erfasst). -/
theorem D016_C001 : Matrix.rank Gm = 3 ∧ (∀ i j : Fin 4, i ≠ j → Gm i j = -(1:ℝ)/3) ∧
    (∀ i : Fin 4, Gm i i = 1) := by
  refine ⟨?_, fun i j h => Gm_off h, fun i => Gm_diag i⟩
  have h1 : ∀ w : Fin 4 → ℝ, (∑ j, w j) = 0 → ∃ v, Gm.mulVecLin v = w := by
    intro w hw
    refine ⟨((3:ℝ)/4) • w, funext fun i => ?_⟩
    show Gm.mulVec (((3:ℝ)/4) • w) i = w i
    rw [Gm_mulVec]
    have hsm : ∀ j : Fin 4, (((3:ℝ)/4) • w) j = (3:ℝ)/4 * w j := fun j => rfl
    have hsum : (∑ j : Fin 4, (3:ℝ)/4 * w j) = 0 := by
      rw [← Finset.mul_sum, hw]; ring
    simp only [hsm, hsum]
    ring
  have h2 : ∀ w : Fin 4 → ℝ, w ∈ LinearMap.range Gm.mulVecLin → (∑ j, w j) = 0 := by
    intro w ⟨v, hv⟩
    have hsum : (∑ i, Gm.mulVec v i) = 0 := by
      simp only [Fin.sum_univ_four, Gm_mulVec, Finset.sum_sub_distrib]
      ring
    rw [← hv]
    exact hsum
  have hrange : LinearMap.range Gm.mulVecLin = Kontra :=
    Submodule.ext fun w =>
      ⟨fun hm => (mem_Kontra w).mpr (h2 w hm), fun hw => LinearMap.mem_range.mpr (h1 w hw)⟩
  have hr : Matrix.rank Gm = Module.finrank ℝ (LinearMap.range Gm.mulVecLin) := rfl
  rw [hr, hrange, finrank_Kontra]

/-- Reelles inneres Produkt auf ℝ ist das gewöhnliche Produkt. -/
lemma inner_real (x y : ℝ) : @inner ℝ ℝ _ x y = x * y := by
  simp [RCLike.inner_apply, mul_comm]

/-- Hilfslemma: das innere Produkt in EuclideanSpace ℝ (Fin 3). -/
lemma eucl_inner (a b c d e f : ℝ) :
    @inner ℝ (EuclideanSpace ℝ (Fin 3)) _ !₂[a,b,c] !₂[d,e,f] = a*d + b*e + c*f := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, inner_real]
  simp

/-- Die vier Einheitsvektoren der Gram-Faktorisierung von G in ℝ³ (Koordinaten von
Y_i/√(3/16) in der Orthonormalbasis (√2·f, √2·g, h) des Kontrastraums). Definition nach
D016-C042 (Zeile 34). -/
noncomputable def u42 : Fin 4 → EuclideanSpace ℝ (Fin 3) := fun i =>
  if i = 0 then !₂[Real.sqrt (2/3), 0, Real.sqrt (1/3)]
  else if i = 1 then !₂[0, Real.sqrt (2/3), -Real.sqrt (1/3)]
  else if i = 2 then !₂[-Real.sqrt (2/3), 0, Real.sqrt (1/3)]
  else !₂[0, -Real.sqrt (2/3), -Real.sqrt (1/3)]

@[simp] lemma sqrt23 : Real.sqrt ((2:ℝ)/3) * Real.sqrt ((2:ℝ)/3) = 2/3 :=
  Real.mul_self_sqrt (by norm_num)
@[simp] lemma sqrt13 : Real.sqrt ((1:ℝ)/3) * Real.sqrt ((1:ℝ)/3) = 1/3 :=
  Real.mul_self_sqrt (by norm_num)

lemma u42_0 : u42 0 = !₂[Real.sqrt (2/3), 0, Real.sqrt (1/3)] := by simp [u42]
lemma u42_1 : u42 1 = !₂[0, Real.sqrt (2/3), -Real.sqrt (1/3)] := by simp [u42]
lemma u42_2 : u42 2 = !₂[-Real.sqrt (2/3), 0, Real.sqrt (1/3)] := by simp [u42]
lemma u42_3 : u42 3 = !₂[0, -Real.sqrt (2/3), -Real.sqrt (1/3)] := by simp [u42]

lemma Gm_01 : Gm (0:Fin 4) (1:Fin 4) = -(1:ℝ)/3 := Gm_off (by decide)
lemma Gm_02 : Gm (0:Fin 4) (2:Fin 4) = -(1:ℝ)/3 := Gm_off (by decide)
lemma Gm_03 : Gm (0:Fin 4) (3:Fin 4) = -(1:ℝ)/3 := Gm_off (by decide)
lemma Gm_12 : Gm (1:Fin 4) (2:Fin 4) = -(1:ℝ)/3 := Gm_off (by decide)
lemma Gm_13 : Gm (1:Fin 4) (3:Fin 4) = -(1:ℝ)/3 := Gm_off (by decide)
lemma Gm_23 : Gm (2:Fin 4) (3:Fin 4) = -(1:ℝ)/3 := Gm_off (by decide)

lemma gram42 (i j : Fin 4) :
    @inner ℝ (EuclideanSpace ℝ (Fin 3)) _ (u42 i) (u42 j) = Gm i j := by
  fin_cases i <;> fin_cases j <;>
    simp (config := { decide := true }) only [u42, Gmval, ↓reduceIte] <;>
    norm_num only [eucl_inner, neg_mul, mul_neg, sqrt13, sqrt23, zero_mul, mul_zero, neg_zero, add_zero, zero_add]

/-- D016-C042 (Zeile 34): Eine Gram-Faktorisierung liefert Einheitsvektoren in einem
abstrakten dreidimensionalen Hilbertraum: in EuclideanSpace ℝ (Fin 3) existieren
Vektoren u_i mit Gram-Matrix G (⟨u_i, u_j⟩ = G_ij) und Norm 1. -/
theorem D016_C042 : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 ∧
    (∀ i : Fin 4, ‖u42 i‖ = 1) ∧
    (∀ i j : Fin 4, @inner ℝ (EuclideanSpace ℝ (Fin 3)) _ (u42 i) (u42 j) = Gm i j) := by
  refine ⟨by simp, fun i => ?_, gram42⟩
  have hsq : ‖u42 i‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, gram42 i i, Gm_diag i]
  rcases sq_eq_one_iff.mp hsq with h1 | h1
  · exact h1
  · linarith [norm_nonneg (u42 i)]

end Teil.D016_V17

#print axioms Teil.D016_V17.D016_C001
#print axioms Teil.D016_V17.D016_C002
#print axioms Teil.D016_V17.D016_C003
#print axioms Teil.D016_V17.D016_C006
#print axioms Teil.D016_V17.D016_C007
#print axioms Teil.D016_V17.D016_C008
#print axioms Teil.D016_V17.D016_C009
#print axioms Teil.D016_V17.D016_C010
#print axioms Teil.D016_V17.D016_C011
#print axioms Teil.D016_V17.D016_C042
#print axioms Teil.D016_V17.Eval
#print axioms Teil.D016_V17.Xval
#print axioms Teil.D016_V17.Y_app
#print axioms Teil.D016_V17.Yval
#print axioms Teil.D016_V17.sum_ite_const
#print axioms Teil.D016_V17.EY
#print axioms Teil.D016_V17.Cmval
#print axioms Teil.D016_V17.Gmval
#print axioms Teil.D016_V17.Gm_diag
#print axioms Teil.D016_V17.Gm_off
#print axioms Teil.D016_V17.mulM_app
#print axioms Teil.D016_V17.smulM_app
#print axioms Teil.D016_V17.Pmval
#print axioms Teil.D016_V17.Pm_mulVec
#print axioms Teil.D016_V17.mem_Kontra
#print axioms Teil.D016_V17.finrank_Kontra
#print axioms Teil.D016_V17.Gm_mulVec
#print axioms Teil.D016_V17.Gm_mulVecLin
#print axioms Teil.D016_V17.exp_div
#print axioms Teil.D016_V17.Einnder_usimp
#print axioms Teil.D016_V17.inner_real
#print axioms Teil.D016_V17.eucl_inner
#print axioms Teil.D016_V17.gram42
#print axioms Teil.D016_V17.sqrt23
#print axioms Teil.D016_V17.sqrt13
#print axioms Teil.D016_V17.u42_0
#print axioms Teil.D016_V17.u42_1
#print axioms Teil.D016_V17.u42_2
#print axioms Teil.D016_V17.u42_3
#print axioms Teil.D016_V17.Gm_01
#print axioms Teil.D016_V17.Gm_02
#print axioms Teil.D016_V17.Gm_03
#print axioms Teil.D016_V17.Gm_12
#print axioms Teil.D016_V17.Gm_13
#print axioms Teil.D016_V17.Gm_23
#print axioms Teil.D016_V17.w42_neq0
#print axioms Teil.D016_V17.w42_eig
#print axioms Teil.D016_V17.usimpval
