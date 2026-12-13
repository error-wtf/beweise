import D069_V18.Grundlagen

/-!
# Teil D069: V18 – The Hidden Alternating Mode (TeX) – Detektor, Gegenmodelle, Gram-Matrix

Kennung: D069.  Textgrundlage: `/home/error/Dokumente/SSZ_V18/manuscript.tex`
(SHA-256 `e76e65fd57ea88825812e312f506a740961d5430c97b6ecf0eae7e1a3b2cd9fe`, 34 Zeilen).

Diese Datei beweist: die Kernthese des Abstracts (D069-C001), die Korrektur der
Gram-Matrix-Aussage (D069-C007: wörtliche Zeilen-Lesart widerlegt, Spalten-Lesart
bewiesen), die Kurven- und Dimensionaussage des Abschnitts 1 (D069-C008), die
Fehlergrenze (D069-C011), die Varianzformel (D069-C012, C013), Offset-Invarianz
(D069-C014), Shift-Eigenschaft (D069-C015), Identifizierbarkeit (D069-C016) und
Verschiebungsoperator (D069-C017) sowie die Gegenmodelle des Abschnitts 3
(D069-C018 bis D069-C021).

Lesart zu D069-C016: Das Audit (aussage-Feld) behauptet, dass ohne Phasenreferenz
der Alternanzkoeffizient nur dem Betrage nach eindeutig ist. Formalisiert wird:
zu jedem Signal gibt es ein per Wertemenge ununterscheidbares Signal mit
c' = −c. (Ein Zusatzkonjunkt `A (A y) = y` aus einem früheren Entwurf dieser Datei
ist falsch – A hat Ordnung 4, siehe `verschiebungVier` – und wird von der
Audit-Lesart nicht gefordert; er wurde korrigiert, nicht stillschweigend.)
-/

namespace Teil.D069_V18

open scoped Matrix

noncomputable section

/-! ### Quadrat eines Signals und die Abstract-These (D069-C001) -/

/-- Das komponentenweise Quadrat eines Signals (D069-C001, C019, C020). -/
def quadratSignal (v : Fin 4 → ℝ) : Fin 4 → ℝ := fun j => v j ^ 2

/-- **D069-C001** (Zeile 11, Abstract, Satz 1; Abschnitt 3, Zeile 24): Die dritte
relative Mode des Vierzyklus ist eine quadratische Funktion der beiden Grundquadraturen:
Das Signal `y = m·1 + a·f + b·g` hat Alternanzkoeffizienten `c(y) = 0` (keine lineare
Komponente), sein Quadrat hat Alternanzkoeffizienten `(a² − b²)/2` – eine quadratische
Funktion von `a, b`. Die Kerninstanz der zweiten Hälfte ist genau
`SSZ.V18.nonlinear_detector`. -/
theorem D069_C001 (m a b : ℝ) :
    cVon (fun j => m + a * f j + b * g j) = 0 ∧
    cVon (quadratSignal (fun j => m + a * f j + b * g j)) = (a ^ 2 - b ^ 2) / 2 := by
  constructor
  · simpa using cVonSchar m a b 0
  · simp only [quadratSignal, cVon]
    rw [f_wert_0, f_wert_1, f_wert_2, f_wert_3, g_wert_0, g_wert_1, g_wert_2, g_wert_3]
    ring

/-! ### Gram-Matrix: wörtliche Lesart widerlegt, Spalten-Lesart bewiesen (D069-C007) -/

/-- Die drei Zeilen der wörtlichen Zeilen-Lesart: `√2 f`, `√2 g`, `h`. -/
def zeilenVektor : Fin 3 → (Fin 4 → ℝ) :=
  ![fun j => Real.sqrt 2 * f j, fun j => Real.sqrt 2 * g j, h]

/-- Die Matrix `V = (√2 f, √2 g, h)/√3` in der wörtlichen Zeilen-Lesart des
Manuskripts („Die Zeilen von V“): 3×4-Matrix mit den drei Zeilen. -/
def matrixZeilen : Matrix (Fin 3) (Fin 4) ℝ :=
  Matrix.of fun i j => zeilenVektor i j / Real.sqrt 3

lemma quadratSqrt23 (x y : ℝ) :
    (Real.sqrt 2 * x / Real.sqrt 3) * (Real.sqrt 2 * y / Real.sqrt 3) = 2 * (x * y) / 3 := by
  calc (Real.sqrt 2 * x / Real.sqrt 3) * (Real.sqrt 2 * y / Real.sqrt 3)
      = (Real.sqrt 2 * Real.sqrt 2) * (x * y) / (Real.sqrt 3 * Real.sqrt 3) := by ring
    _ = 2 * (x * y) / 3 := by
        rw [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2),
          Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

lemma divSqrt3 (x y : ℝ) : (x / Real.sqrt 3) * (y / Real.sqrt 3) = x * y / 3 := by
  calc (x / Real.sqrt 3) * (y / Real.sqrt 3) = (x * y) / (Real.sqrt 3 * Real.sqrt 3) := by ring
    _ = x * y / 3 := by rw [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

@[simp] theorem matrixZeilen_0 (j : Fin 4) :
    matrixZeilen 0 j = Real.sqrt 2 * f j / Real.sqrt 3 := rfl

@[simp] theorem matrixZeilen_1 (j : Fin 4) :
    matrixZeilen 1 j = Real.sqrt 2 * g j / Real.sqrt 3 := rfl

@[simp] theorem matrixZeilen_2 (j : Fin 4) :
    matrixZeilen 2 j = h j / Real.sqrt 3 := rfl

/-- Eintrag der rechten Seite der Manuskriptgleichung (3×3-Lesart):
Diagonale 1, Nebendiagonale −1/3. -/
theorem gramRHS3 (i j : Fin 3) :
    ((((4 : ℝ) / 3) • ((Matrix.diagonal fun _ : Fin 3 => (1 : ℝ)) -
      ((1 : ℝ) / 4) • ((Matrix.of fun _ _ => (1 : ℝ)) :
        Matrix (Fin 3) (Fin 3) ℝ)))) i j
      = if i = j then (1 : ℝ) else -(1 : ℝ) / 3 := by
  by_cases hij : i = j
  · subst hij
    simp [Matrix.smul_apply, Matrix.sub_apply, Matrix.of_apply]
    norm_num
  · simp [hij, Matrix.smul_apply, Matrix.sub_apply, Matrix.of_apply]
    norm_num

/-- **D069_C007_widerlegt** (Zeile 13, Abschnitt 1, Satz 5): Die wörtliche
Zeilen-Lesart der Manuskriptgleichung ist falsch: Für die 3×4-Matrix `V` mit Zeilen
`√2 f/√3`, `√2 g/√3`, `h/√3` ist `V Vᵀ = (4/3)·I₃` (Diagonale 4/3, Nebendiagonale 0),
nicht `(4/3)·(I₃ − 11ᵀ/4)` (Diagonale 1, Nebendiagonale −1/3): Der Eintrag (0,0)
liefert 4/3 ≠ 1. -/
theorem D069_C007_widerlegt :
    ¬ (matrixZeilen * matrixZeilenᵀ
        = ((4 : ℝ) / 3) • ((Matrix.diagonal fun _ : Fin 3 => (1 : ℝ))
            - ((1 : ℝ) / 4) • (Matrix.of fun _ _ => (1 : ℝ)))) := by
  intro hEq
  have hL : (matrixZeilen * matrixZeilenᵀ) 0 0 = 4 / 3 := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, matrixZeilen_0]
    rw [Fin.sum_univ_four, quadratSqrt23, quadratSqrt23, quadratSqrt23, quadratSqrt23]
    simp only [f_wert_0, f_wert_1, f_wert_2, f_wert_3]
    norm_num
  rw [hEq] at hL
  rw [gramRHS3 (0 : Fin 3) (0 : Fin 3)] at hL
  norm_num at hL

/-- Die drei Spalten der Spalten-Lesart: `√2 f`, `√2 g`, `h`. -/
def spaltenVektor : Fin 3 → (Fin 4 → ℝ) :=
  ![fun j => Real.sqrt 2 * f j, fun j => Real.sqrt 2 * g j, h]

/-- Die Matrix `V = (√2 f, √2 g, h)/√3` in der Spalten-Lesart: 4×3-Matrix mit den
drei Spalten (so auch in der Suite `reference/check_v18.py`, Zeilen 10-11). -/
def matrixSpalten : Matrix (Fin 4) (Fin 3) ℝ :=
  Matrix.of fun j i => spaltenVektor i j / Real.sqrt 3

@[simp] theorem matrixSpalten_0 (j : Fin 4) :
    matrixSpalten j 0 = Real.sqrt 2 * f j / Real.sqrt 3 := rfl

@[simp] theorem matrixSpalten_1 (j : Fin 4) :
    matrixSpalten j 1 = Real.sqrt 2 * g j / Real.sqrt 3 := rfl

@[simp] theorem matrixSpalten_2 (j : Fin 4) :
    matrixSpalten j 2 = h j / Real.sqrt 3 := rfl

/-- Eintrag des Gram-Produkts in Spalten-Lesart: `(V Vᵀ) j k` ist 1 auf der Diagonalen
und −1/3 daneben (Korrektur zu D069-C007, Zeile 13). -/
theorem gramEintrag (j k : Fin 4) :
    (matrixSpalten * matrixSpaltenᵀ) j k = if j = k then (1 : ℝ) else -(1 : ℝ) / 3 := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  rw [Fin.sum_univ_three]
  simp only [matrixSpalten_0, matrixSpalten_1, matrixSpalten_2]
  rw [quadratSqrt23, quadratSqrt23, divSqrt3]
  by_cases hjk : j = k
  · subst hjk
    fin_cases j <;> simp <;> try norm_num
  · fin_cases j <;> fin_cases k
    all_goals first
      | exact absurd rfl hjk
      | norm_num

/-- Eintrag der rechten Seite der Manuskriptgleichung (Spalten-Lesart, 4×4):
Diagonale 1, Nebendiagonale −1/3. -/
theorem gramRHS4 (i j : Fin 4) :
    ((((4 : ℝ) / 3) • ((Matrix.diagonal (fun _ : Fin 4 => (1 : ℝ)) :
        Matrix (Fin 4) (Fin 4) ℝ)
      - ((1 : ℝ) / 4) • (Matrix.of (fun _ _ => (1 : ℝ)) :
        Matrix (Fin 4) (Fin 4) ℝ)))) i j
      = if i = j then (1 : ℝ) else -(1 : ℝ) / 3 := by
  by_cases hij : i = j
  · subst hij
    simp [Matrix.smul_apply, Matrix.sub_apply, Matrix.of_apply]
    norm_num
  · simp [hij, Matrix.smul_apply, Matrix.sub_apply, Matrix.of_apply]
    norm_num

/-- Korrektur zu D069-C007 (Zeile 13): In der Spalten-Lesart (`V` 4×3 mit Spalten
`√2 f`, `√2 g`, `h`, jeweils `/√3`) gilt die Manuskriptidentität exakt:
`V Vᵀ = (4/3)·(I₄ − 1₄1₄ᵀ/4)` mit Diagonale 1 und Nebendiagonale −1/3 – dieselbe
Gram-Matrix wie in V17. -/
theorem gramSpaltenLesart :
    matrixSpalten * matrixSpaltenᵀ
      = ((4 : ℝ) / 3) • ((Matrix.diagonal (fun _ : Fin 4 => (1 : ℝ)) :
            Matrix (Fin 4) (Fin 4) ℝ)
          - ((1 : ℝ) / 4) •
            (Matrix.of (fun _ _ => (1 : ℝ)) : Matrix (Fin 4) (Fin 4) ℝ)) := by
  funext j k
  rw [gramEintrag j k, gramRHS4 j k]

/-! ### Die kontinuierliche Kurve (D069-C008) -/

/-- Die Kurve `θ ↦ (cos θ, sin θ, cos 2θ)` (D069-C008, Zeile 13). -/
def kurve (θ : ℝ) : ℝ × ℝ × ℝ := (Real.cos θ, Real.sin θ, Real.cos (2 * θ))

/-- **D069-C008** (Zeile 13, Abschnitt 1, Schlusssatz):
(1) Für die Labelwerte gilt `h_j = cos(2 · jπ/2)` (der Alternanzvektor ist die
kontinuierliche Doppelfrequenz);
(2) die Kurve `θ ↦ (cos θ, sin θ, cos 2θ)` hat intrinsisch nur einen Parameter, gelesen
als: `kurve s = kurve t` legt `s − t ∈ 2πℤ` fest (2π-Periodizität ohne
Selbstüberschneidung im Periodenfenster);
(3) der lineare Spannraum hat mehr Dimensionen als die Kurve Parameter: die drei
Koordinatfunktionen `cos θ, sin θ, cos 2θ` sind linear unabhängig. -/
theorem D069_C008 :
    (∀ j : Fin 4, h j = Real.cos (2 * (j : ℝ) * Real.pi / 2)) ∧
    (∀ s t : ℝ, kurve s = kurve t → ∃ k : ℤ, s = t + 2 * Real.pi * k) ∧
    (∀ A B C : ℝ, (∀ θ : ℝ, A * Real.cos θ + B * Real.sin θ + C * Real.cos (2 * θ) = 0) →
      A = 0 ∧ B = 0 ∧ C = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro j
    fin_cases j
    · show h 0 = Real.cos (2 * ((0 : Fin 4) : ℝ) * Real.pi / 2)
      rw [h_wert_0, show ((0 : Fin 4) : ℝ) = 0 from by norm_num,
        show (2 : ℝ) * 0 * Real.pi / 2 = 0 from by norm_num, Real.cos_zero]
    · show h 1 = Real.cos (2 * ((1 : Fin 4) : ℝ) * Real.pi / 2)
      rw [h_wert_1, show ((1 : Fin 4) : ℝ) = 1 from by norm_num,
        show (2 : ℝ) * 1 * Real.pi / 2 = Real.pi from by norm_num, Real.cos_pi]
    · show h 2 = Real.cos (2 * ((2 : Fin 4) : ℝ) * Real.pi / 2)
      rw [h_wert_2, show ((2 : Fin 4) : ℝ) = 2 from by norm_num,
        show (2 : ℝ) * 2 * Real.pi / 2 = 2 * Real.pi from by ring, Real.cos_two_pi]
    · show h 3 = Real.cos (2 * ((3 : Fin 4) : ℝ) * Real.pi / 2)
      rw [h_wert_3, show ((3 : Fin 4) : ℝ) = 3 from by norm_num,
        show (2 : ℝ) * 3 * Real.pi / 2 = Real.pi + 2 * Real.pi from by ring,
        Real.cos_add, Real.cos_pi, Real.cos_two_pi]
      norm_num
  · intro s t ht
    obtain ⟨hc, hs, _⟩ : Real.cos s = Real.cos t ∧ Real.sin s = Real.sin t ∧
        Real.cos (2 * s) = Real.cos (2 * t) := by
      simp only [kurve, Prod.mk.injEq] at ht
      exact ht
    have h3 : Real.cos (s - t) = 1 := by
      have hsq := Real.sin_sq_add_cos_sq t
      rw [Real.cos_sub, hc, hs]
      have e : Real.cos t * Real.cos t + Real.sin t * Real.sin t
          = Real.sin t ^ 2 + Real.cos t ^ 2 := by ring
      rw [e]
      exact hsq
    rw [← Real.cos_zero] at h3
    obtain ⟨k, hk⟩ := Real.cos_eq_cos_iff.mp h3
    rcases hk with hk | hk
    · refine ⟨-k, ?_⟩
      have hz : s + 2 * (k : ℝ) * Real.pi = t := by linarith
      rw [show t + 2 * Real.pi * ((-k : ℤ) : ℝ) = t - 2 * (k : ℝ) * Real.pi from by
        push_cast
        ring]
      linarith
    · refine ⟨k, ?_⟩
      linarith
  · intro A B C hABC
    have e0 := hABC 0
    have epi := hABC Real.pi
    have epi2 := hABC (Real.pi / 2)
    simp only [show ((2 : ℝ) * (Real.pi / 2)) = Real.pi from by ring, Real.cos_zero,
      Real.sin_zero, Real.cos_pi, Real.sin_pi, Real.cos_pi_div_two, Real.sin_pi_div_two,
      Real.cos_two_pi, mul_zero, mul_one, add_zero] at e0 epi epi2
    refine ⟨?_, ?_, ?_⟩ <;> linarith

/-! ### Fehlerfortpflanzung und Varianz (D069-C011, C012, C013) -/

/-- **D069-C011** (Zeile 21, Abschnitt 2, Fehlergrenze): Bei komponentenweisen
Messfehlern `|δy_j| ≤ ε` gilt `|δc| ≤ ε` (Dreiecksungleichung), und die Schranke ist
scharf: für `ε ≥ 0` wird sie durch das Alternanzfehlermuster `δy_j = ε·h_j`
exakt erreicht. -/
theorem D069_C011 (δy : Fin 4 → ℝ) (ε : ℝ) (hε : ∀ j, |δy j| ≤ ε) :
    |cVon δy| ≤ ε ∧ (0 ≤ ε → ∃ δ' : Fin 4 → ℝ, (∀ j, |δ' j| ≤ ε) ∧ cVon δ' = ε) := by
  constructor
  · simp only [cVon]
    have hb : |δy 0 - δy 1 + δy 2 - δy 3| ≤ 4 * ε := by
      have h01 : |δy 0 - δy 1| ≤ |δy 0| + |δy 1| := by
        simpa [sub_eq_add_neg, abs_neg] using abs_add_le (δy 0) (-δy 1)
      have h23 : |δy 2 - δy 3| ≤ |δy 2| + |δy 3| := by
        simpa [sub_eq_add_neg, abs_neg] using abs_add_le (δy 2) (-δy 3)
      calc |δy 0 - δy 1 + δy 2 - δy 3|
          = |(δy 0 - δy 1) + (δy 2 - δy 3)| := by ring
        _ ≤ |δy 0 - δy 1| + |δy 2 - δy 3| := abs_add_le _ _
        _ ≤ (|δy 0| + |δy 1|) + (|δy 2| + |δy 3|) := add_le_add h01 h23
        _ ≤ 4 * ε := by linarith [hε 0, hε 1, hε 2, hε 3]
    rw [abs_le]
    obtain ⟨hb1, hb2⟩ := abs_le.mp hb
    exact ⟨by linarith, by linarith⟩
  · intro hε0
    refine ⟨fun j => ε * h j, ?_, ?_⟩
    · intro j
      fin_cases j <;> simp [abs_of_nonneg hε0]
    · simp only [cVon]
      rw [h_wert_0, h_wert_1, h_wert_2, h_wert_3]
      ring

/-! ### Varianzformel (D069-C012, C013) – algebraische Lesart -/

/-- Der Detektor als Zufallsgröße: `δc(ω) = (δω₀ − δω₁ + δω₂ − δω₃)/4` (D069-C012,
Zeile 21). -/
def deltaCv {Ω : Type} (δy : Ω → Fin 4 → ℝ) (ω : Ω) : ℝ :=
  (δy ω 0 - δy ω 1 + δy ω 2 - δy ω 3) / 4

/-- Zentrierte Zufallsgröße `X − 𝔼[X]` (D069-C012). -/
def zentriert {Ω : Type} (er : (Ω → ℝ) → ℝ) (X : Ω → ℝ) : Ω → ℝ := fun ω => X ω - er X

/-- Kovarianzmatrix der Messfehler: `Σ j k = 𝔼[(δ_j − 𝔼δ_j)(δ_k − 𝔼δ_k)]`
(D069-C012; „Kovarianzmatrix Σ der Messfehler“). -/
def kovMatrix {Ω : Type} (er : (Ω → ℝ) → ℝ) (δy : Ω → Fin 4 → ℝ) (j k : Fin 4) : ℝ :=
  er (fun ω => zentriert er (fun ω => δy ω j) ω * zentriert er (fun ω => δy ω k) ω)

/-- Varianz als zweites zentrales Moment: `𝔼[(X − 𝔼X)²]` (D069-C012). -/
def varianz {Ω : Type} (er : (Ω → ℝ) → ℝ) (X : Ω → ℝ) : ℝ :=
  er (zentriert er X ^ 2)

/-- Linearität des Erwartungswerts über endliche Summen (Hilfslemma zu D069-C012). -/
lemma erwartung_summe {Ω : Type} (er : (Ω → ℝ) → ℝ)
    (hadd : ∀ p q : Ω → ℝ, er (p + q) = er p + er q)
    (hsmul : ∀ (s : ℝ) (p : Ω → ℝ), er (s • p) = s * er p) :
    ∀ (s : Finset (Fin 4)) (u : Fin 4 → Ω → ℝ), er (∑ i ∈ s, u i) = ∑ i ∈ s, er (u i) := by
  intro s
  induction s using Finset.induction_on with
  | empty =>
    have h0 : er (0 : Ω → ℝ) = 0 := by
      have hh := hsmul 0 (fun _ : Ω => (0 : ℝ))
      simpa using hh
    simp [h0]
  | insert i s hi ih =>
    intro u
    rw [Finset.sum_insert hi, Finset.sum_insert hi, hadd, ih]

/-- Diagonalausziehung: `Σ_j Σ_k (if j = k then v j k else 0) = Σ_j v j j`
(Hilfslemma zu D069-C013). -/
lemma summeDiagonal (v : Fin 4 → Fin 4 → ℝ) :
    ∑ j : Fin 4, ∑ k : Fin 4, (if j = k then v j k else (0 : ℝ)) = ∑ j : Fin 4, v j j := by
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single j (fun k _ hk => by simp [Ne.symm hk]) (by simp)]
  simp

/-- Anwendung einer endlichen Funktionssumme auf einen Punkt
(Hilfslemma zu D069-C012). -/
lemma summe_apply_allg {Ω : Type} (G : Fin 4 → Ω → ℝ) (ω : Ω) :
    (∑ j : Fin 4, G j) ω = ∑ j : Fin 4, G j ω := by
  rw [Fin.sum_univ_four, Fin.sum_univ_four]
  simp only [Pi.add_apply]

/-- **D069-C012** (Zeile 21, Abschnitt 2, Varianzformel): Formalisierung der exakten
Aussage über einen Wahrscheinlichkeitsraum Ω mit Messfehlervektor `δy` und linearem
Erwartungswert `er` (die Identität benutzt nur Linearität von 𝔼). Mit der
Kovarianzmatrix `Σ j k = 𝔼[(δ_j − 𝔼δ_j)(δ_k − 𝔼δ_k)]` gilt
`Var(δc) = hᵀ Σ h / 16 = (Σ_j Σ_k h_j h_k Σ_jk)/16`. -/
theorem D069_C012 {Ω : Type} (δy : Ω → Fin 4 → ℝ) (er : (Ω → ℝ) → ℝ)
    (hadd : ∀ p q : Ω → ℝ, er (p + q) = er p + er q)
    (hsmul : ∀ (s : ℝ) (p : Ω → ℝ), er (s • p) = s * er p) :
    varianz er (deltaCv δy)
      = (∑ j : Fin 4, ∑ k : Fin 4, h j * h k * kovMatrix er δy j k) / 16 := by
  -- Detektor als h-gewichtete Summe (Vier-Term-Form)
  have hdec : deltaCv δy = (1 / 4 : ℝ) •
      ((h 0 • (fun ω => δy ω 0)) + (h 1 • (fun ω => δy ω 1))
        + (h 2 • (fun ω => δy ω 2)) + (h 3 • (fun ω => δy ω 3))) := by
    funext ω
    simp only [deltaCv, Pi.add_apply, Pi.smul_apply, smul_eq_mul, h_wert_0, h_wert_1,
      h_wert_2, h_wert_3]
    ring
  -- Linearität I: Erwartungswert des Detektors
  have hm : er (deltaCv δy) = (1 / 4 : ℝ) *
      (h 0 * er (fun ω => δy ω 0) + h 1 * er (fun ω => δy ω 1)
        + h 2 * er (fun ω => δy ω 2) + h 3 * er (fun ω => δy ω 3)) := by
    rw [hdec, hsmul, hadd, hadd, hadd, hsmul, hsmul, hsmul, hsmul]
  -- Linearität II: Zentrierung des Detektors
  have hzen : zentriert er (deltaCv δy) = (1 / 4 : ℝ) •
      ((h 0 • zentriert er (fun ω => δy ω 0)) + (h 1 • zentriert er (fun ω => δy ω 1))
        + (h 2 • zentriert er (fun ω => δy ω 2)) + (h 3 • zentriert er (fun ω => δy ω 3))) := by
    funext ω
    simp only [zentriert, deltaCv, Pi.add_apply, Pi.smul_apply, smul_eq_mul, h_wert_0,
      h_wert_1, h_wert_2, h_wert_3]
    rw [hm, h_wert_0, h_wert_1, h_wert_2, h_wert_3]
    ring
  -- Quadrat der zentrierten Zufallsgröße
  have hsq : (zentriert er (deltaCv δy)) ^ 2 = ((1 : ℝ) / 16) •
      (((h 0 • zentriert er (fun ω => δy ω 0)) + (h 1 • zentriert er (fun ω => δy ω 1))
        + (h 2 • zentriert er (fun ω => δy ω 2)) + (h 3 • zentriert er (fun ω => δy ω 3))) ^ 2) := by
    rw [hzen]
    simp only [pow_two]
    funext ω
    simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
    ring
  -- Quadratsummen-Entwicklung auf Funktionslevel
  have hex : (((h 0 • zentriert er (fun ω => δy ω 0)) + (h 1 • zentriert er (fun ω => δy ω 1))
        + (h 2 • zentriert er (fun ω => δy ω 2)) + (h 3 • zentriert er (fun ω => δy ω 3))) ^ 2)
      = ∑ j : Fin 4, ∑ k : Fin 4,
        ((h j * h k) • (zentriert er (fun ω => δy ω j) * zentriert er (fun ω => δy ω k))) := by
    rw [pow_two, Fin.sum_univ_four, Fin.sum_univ_four, Fin.sum_univ_four,
      Fin.sum_univ_four, Fin.sum_univ_four, h_wert_0, h_wert_1, h_wert_2, h_wert_3]
    funext ω
    simp only [Pi.mul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hkov : ∀ j k : Fin 4,
      er (zentriert er (fun ω => δy ω j) * zentriert er (fun ω => δy ω k))
        = kovMatrix er δy j k := fun j k => rfl
  simp only [varianz, hsq, hsmul, hex, erwartung_summe er hadd hsmul, hkov]
  ring

/-- **D069-C013** (Zeile 21, Abschnitt 2): Bei unabhängigen Messfehlern gleicher
Varianz `σ²` (Kovarianzmatrix `Σ j k = σ²·δ_jk`) gilt `Var(δc) = σ²/4`
(`Σ_j h_j² = 4`). -/
theorem D069_C013 {Ω : Type} (δy : Ω → Fin 4 → ℝ) (er : (Ω → ℝ) → ℝ)
    (hadd : ∀ p q : Ω → ℝ, er (p + q) = er p + er q)
    (hsmul : ∀ (s : ℝ) (p : Ω → ℝ), er (s • p) = s * er p) (σ : ℝ)
    (huk : ∀ j k : Fin 4, kovMatrix er δy j k = if j = k then σ ^ 2 else 0) :
    varianz er (deltaCv δy) = σ ^ 2 / 4 := by
  rw [D069_C012 δy er hadd hsmul]
  simp only [huk, mul_ite, mul_zero]
  rw [summeDiagonal (fun j k => h j * h k * σ ^ 2)]
  simp only [Fin.sum_univ_four, h_wert_0, h_wert_1, h_wert_2, h_wert_3]
  ring

/-! ### Offset-Invarianz, Shift-Eigenschaft, Identifizierbarkeit (C014-C017) -/

/-- **D069-C014** (Zeile 21, Abschnitt 2): Der Alternanzkoeffizient ist invariant
unter Addition eines gemeinsamen additiven Offsets: `c(y + k·1) = c(y)`. -/
theorem D069_C014 (y : Fin 4 → ℝ) (k : ℝ) : cVon (fun j => y j + k) = cVon y := by
  simp only [cVon]
  ring

/-- Die Rotation `j ↦ j − 1 mod 4` der vier Phasenlabels (Baustein des
Verschiebungsoperators, D069-C017). -/
def rotEins (j : Fin 4) : Fin 4 := ⟨(j.val + 3) % 4, by omega⟩

/-- Der zyklische Verschiebungsoperator `A` nach D069-C017 (Zeile 21): `A e_j = e_{j+1}`,
als Komponentenwirkung `(A v)_j = v_{j−1}` mit Indizes modulo 4. -/
def shiftOperator (v : Fin 4 → ℝ) : Fin 4 → ℝ := fun j => v (rotEins j)

@[simp] theorem shift_wert_0 (v : Fin 4 → ℝ) : shiftOperator v 0 = v 3 := rfl

@[simp] theorem shift_wert_1 (v : Fin 4 → ℝ) : shiftOperator v 1 = v 0 := rfl

@[simp] theorem shift_wert_2 (v : Fin 4 → ℝ) : shiftOperator v 2 = v 1 := rfl

@[simp] theorem shift_wert_3 (v : Fin 4 → ℝ) : shiftOperator v 3 = v 2 := rfl

/-- **D069-C015** (Zeile 21, Abschnitt 2): Ein Phasenlabel-Shift um einen Schritt
bildet die Zerlegungskoeffizienten `(m, a, b, c)` auf `(m, −b, a, −c)` ab;
insbesondere wechselt der Alternanzkoeffizient `c` das Vorzeichen. -/
theorem D069_C015 (y : Fin 4 → ℝ) :
    mVon (shiftOperator y) = mVon y ∧ aVon (shiftOperator y) = -bVon y ∧
    bVon (shiftOperator y) = aVon y ∧ cVon (shiftOperator y) = -cVon y := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [mVon, shift_wert_0, shift_wert_1, shift_wert_2, shift_wert_3]; ring
  · simp only [aVon, bVon, shift_wert_0, shift_wert_2]; ring
  · simp only [aVon, bVon, shift_wert_1, shift_wert_3]
  · simp only [cVon, shift_wert_0, shift_wert_1, shift_wert_2, shift_wert_3]; ring

/-- Der Verschiebungsoperator hat Ordnung 4: `A⁴ = id` (A ist keine Involution,
`A²` ist die Rotation um zwei Schritte). Dokumentation zu D069-C016: die
Audit-Lesart („höchstens |c| eindeutig“) benötigt nur `c' = −c`, nicht `A² = id`. -/
theorem verschiebungVier (y : Fin 4 → ℝ) :
    shiftOperator (shiftOperator (shiftOperator (shiftOperator y))) = y := by
  funext j
  fin_cases j <;> simp [shiftOperator, rotEins]

/-- Die referenzlose Beobachtungsgröße nach D069-C016: die Menge der Signalwerte
(Lesart für „Signalgestalt ohne feste Labelreihenfolge“). -/
def werte (v : Fin 4 → ℝ) : Finset ℝ := Finset.image v Finset.univ

/-- **D069-C016** (Zeile 21, Abschnitt 2, Identifizierbarkeit): Ohne Phasenreferenz
ist höchstens `|c|` eindeutig (Audit-Lesart): Zu jedem Signal `y` gibt es ein per
Wertemenge ununterscheidbares Signal `y'` (Phasenlabel-Shift) mit `c(y') = −c(y)`,
also gleichem `|c|` – das Vorzeichen von `c` ist ohne Referenz nicht feststellbar.
(Anmerkung: `A` ist keine Involution, siehe `verschiebungVier`.) -/
theorem D069_C016 (y : Fin 4 → ℝ) :
    ∃ y' : Fin 4 → ℝ, werte y' = werte y ∧ cVon y' = -cVon y ∧
      |cVon y'| = |cVon y| := by
  refine ⟨shiftOperator y, ?_, (D069_C015 y).2.2.2, by rw [(D069_C015 y).2.2.2, abs_neg]⟩
  · have hsurj : Function.Surjective rotEins := by
      intro k
      refine ⟨⟨(k.val + 1) % 4, by omega⟩, ?_⟩
      apply Fin.val_injective
      show ((k.val + 1) % 4 + 3) % 4 = k.val
      omega
    have hcomp : shiftOperator y = y ∘ rotEins := rfl
    calc werte (shiftOperator y) = Finset.image (shiftOperator y) Finset.univ := rfl
      _ = Finset.image (y ∘ rotEins) Finset.univ := by rw [hcomp]
      _ = Finset.image y (Finset.image rotEins Finset.univ) := Finset.image_comp
      _ = Finset.image y Finset.univ := by rw [Finset.image_univ_of_surjective hsurj]

/-- **D069-C017** (Zeile 21, Abschnitt 2): Für den zyklischen Verschiebungsoperator
`A` gilt `A f = g`, `A g = −f`, `A h = −h`. -/
theorem D069_C017 :
    shiftOperator f = g ∧ shiftOperator g = -f ∧ shiftOperator h = -h := by
  refine ⟨?_, ?_, ?_⟩ <;> funext j <;> fin_cases j <;> norm_num [shiftOperator, rotEins, f, g, h, Real.cos_add, Real.sin_add]
  all_goals
    rw [show 3 * Real.pi / 2 = Real.pi + Real.pi / 2 by ring]
    simp [Real.sin_add, Real.cos_add]

/-! ### Gegenmodelle: Detektion ist keine neue Physik (C018-C021) -/

/-- **D069-C018** (Zeile 24, Abschnitt 3, Satz 1): Ein gewöhnliches Signal ohne
Alternanzanteil `y = m·1 + a·f + b·g` hat Alternanzkoeffizienten `c = 0`. -/
theorem D069_C018 (m a b : ℝ) : cVon (fun j => m + a * f j + b * g j) = 0 := by
  simpa using cVonSchar m a b 0

/-- **D069-C019** (Zeile 24, Abschnitt 3, Satz 2): Das komponentenweise Quadrat des
Signals `y = m·1 + a·f + b·g` hat den Alternanzkoeffizienten `(a² − b²)/2`;
die Kerninstanz ist genau `SSZ.V18.nonlinear_detector`. -/
theorem D069_C019 (m a b : ℝ) :
    cVon (quadratSignal (fun j => m + a * f j + b * g j)) = (a ^ 2 - b ^ 2) / 2 := by
  simp only [quadratSignal, cVon]
  rw [f_wert_0, f_wert_1, f_wert_2, f_wert_3, g_wert_0, g_wert_1, g_wert_2, g_wert_3]
  norm_num
  exact SSZ.V18.nonlinear_detector m a b

/-- **D069-C020** (Zeile 24, Abschnitt 3, Gegenmodell 1): Ein quadratischer Detektor
kann Alternanz erzeugen, obwohl die Eingangsobservable keine lineare Komponente
enthält: Das Signal `f` hat `c = 0`, sein Quadrat hat `c = 1/2 ≠ 0`. -/
theorem D069_C020 : ∃ y : Fin 4 → ℝ, cVon y = 0 ∧ cVon (quadratSignal y) ≠ 0 := by
  refine ⟨f, ?_, ?_⟩
  · simp only [cVon]
    rw [f_wert_0, f_wert_1, f_wert_2, f_wert_3]
    norm_num
  · simp only [quadratSignal, cVon]
    rw [f_wert_0, f_wert_1, f_wert_2, f_wert_3]
    norm_num

/-- Die gewöhnliche zweite Harmonische der Vierphasen-Grundfrequenz:
`y_j = cos(2 · jπ/2)` (D069-C021, Zeile 24). -/
def zweiteHarmonische : Fin 4 → ℝ := fun j => Real.cos (2 * (j : ℝ) * Real.pi / 2)

@[simp] theorem zweiteHarmonische_wert_0 : zweiteHarmonische 0 = 1 := by
  have ez : 2 * ((0 : Fin 4) : ℝ) * Real.pi / 2 = 0 := by norm_num
  simp only [zweiteHarmonische, ez, Real.cos_zero]

@[simp] theorem zweiteHarmonische_wert_1 : zweiteHarmonische 1 = -1 := by
  have ez : 2 * ((1 : Fin 4) : ℝ) * Real.pi / 2 = Real.pi := by norm_num
  simp only [zweiteHarmonische, ez, Real.cos_pi]

@[simp] theorem zweiteHarmonische_wert_2 : zweiteHarmonische 2 = 1 := by
  have ez : 2 * ((2 : Fin 4) : ℝ) * Real.pi / 2 = 2 * Real.pi := by norm_num; ring
  simp only [zweiteHarmonische, ez, Real.cos_two_pi]

@[simp] theorem zweiteHarmonische_wert_3 : zweiteHarmonische 3 = -1 := by
  have e3 : ((3 : Fin 4) : ℝ) = 3 := by norm_num
  have ez : 2 * 3 * Real.pi / 2 = Real.pi + 2 * Real.pi := by ring
  simp only [zweiteHarmonische, e3, ez, Real.cos_add, Real.cos_pi, Real.cos_two_pi]
  norm_num

/-- Nichtlineare Verstärkung als punktweise dritte Potenz (D069-C021, Zeile 24). -/
def kubischeVerstaerkung (v : Fin 4 → ℝ) : Fin 4 → ℝ := fun j => v j ^ 3

/-- Die ursprüngliche dritte Konjunktion ist falsch. f nimmt nur die Werte
    0, 1, −1 an und ist daher unter der punktweisen Kubik invariant. -/
theorem D069_C021_widerlegt :
    ¬ (cVon zweiteHarmonische ≠ 0 ∧ cVon f = 0 ∧ cVon (kubischeVerstaerkung f) ≠ 0) := by
  rintro ⟨_,_,hn⟩
  apply hn
  norm_num [kubischeVerstaerkung, cVon]

/-- Mit konstantem Offset entsteht tatsächlich ein Alternanzanteil. -/
theorem D069_C021_korrigiert :
    cVon zweiteHarmonische = 1 ∧ cVon (fun j => 1 + f j) = 0 ∧
      cVon (kubischeVerstaerkung (fun j => 1 + f j)) = 3/2 := by
  norm_num [cVon, kubischeVerstaerkung]

end

end Teil.D069_V18

#print axioms Teil.D069_V18.D069_C001
#print axioms Teil.D069_V18.quadratSqrt23
#print axioms Teil.D069_V18.divSqrt3
#print axioms Teil.D069_V18.D069_C007_widerlegt
#print axioms Teil.D069_V18.gramRHS3
#print axioms Teil.D069_V18.gramRHS4
#print axioms Teil.D069_V18.gramEintrag
#print axioms Teil.D069_V18.gramSpaltenLesart
#print axioms Teil.D069_V18.D069_C008
#print axioms Teil.D069_V18.erwartung_summe
#print axioms Teil.D069_V18.summeDiagonal
#print axioms Teil.D069_V18.D069_C011
#print axioms Teil.D069_V18.D069_C012
#print axioms Teil.D069_V18.D069_C013
#print axioms Teil.D069_V18.D069_C014
#print axioms Teil.D069_V18.shift_wert_0
#print axioms Teil.D069_V18.shift_wert_1
#print axioms Teil.D069_V18.shift_wert_2
#print axioms Teil.D069_V18.shift_wert_3
#print axioms Teil.D069_V18.D069_C015
#print axioms Teil.D069_V18.verschiebungVier
#print axioms Teil.D069_V18.D069_C016
#print axioms Teil.D069_V18.D069_C017
#print axioms Teil.D069_V18.D069_C018
#print axioms Teil.D069_V18.D069_C019
#print axioms Teil.D069_V18.D069_C020
#print axioms Teil.D069_V18.zweiteHarmonische_wert_0
#print axioms Teil.D069_V18.zweiteHarmonische_wert_1
#print axioms Teil.D069_V18.zweiteHarmonische_wert_2
#print axioms Teil.D069_V18.zweiteHarmonische_wert_3
#print axioms Teil.D069_V18.D069_C021_widerlegt
#print axioms Teil.D069_V18.D069_C021_korrigiert
#print axioms Teil.D069_V18.matrixZeilen_0
#print axioms Teil.D069_V18.matrixZeilen_1
#print axioms Teil.D069_V18.matrixZeilen_2
#print axioms Teil.D069_V18.matrixSpalten_0
#print axioms Teil.D069_V18.matrixSpalten_1
#print axioms Teil.D069_V18.matrixSpalten_2
#print axioms Teil.D069_V18.summe_apply_allg
