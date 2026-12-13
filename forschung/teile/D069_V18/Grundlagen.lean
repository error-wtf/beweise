import AlternatingMode

/-!
# Teil D069: V18 – The Hidden Alternating Mode (TeX) – Grundlagen

Kennung: D069.  Textgrundlage: `/home/error/Dokumente/SSZ_V18/manuscript.tex`
(SHA-256 `e76e65fd57ea88825812e312f506a740961d5430c97b6ecf0eae7e1a3b2cd9fe`, 34 Zeilen).

Diese Datei formalisiert die Objekte der Einheit: die beiden Grundquadraturen `f`, `g`
und den Alternanzvektor `h` als reelle Funktionen auf den vier Phasenlabels
(Abschnitt 1, Zeile 13), das gleichgewichtete Ereignisskalarprodukt, die Orthogonalitäts-
und Basisaussagen (D069-C002 bis D069-C006) sowie den Zerlegungs- und Inversionssatz
(D069-C009, Zeilen 16-20) und die Folgerung `c = 0 ↔ y ∈ span{1,f,g}` (D069-C010).

Die vorhandene Lean-Gruppe `SSZ.V18` (forschung/ssz/phasemodelle/v18/AlternatingMode.lean,
acht Theoreme, hier über `import AlternatingMode` wiederverwendet) bleibt Namensraum der
Gruppe; alle Objekte dieses Teils liegen im eigenen Namensraum `Teil.D069_V18`.
-/

namespace Teil.D069_V18

noncomputable section

/-! ### Die Grundquadraturen und der Alternanzvektor (D069-C002) -/

/-- Definition nach D069-C002 (Zeile 13): die erste Grundquadratur
`f_j = cos(jπ/2)` als reelle Funktion auf den vier Phasenlabels `j = 0..3`. -/
def f (j : Fin 4) : ℝ := Real.cos ((j : ℝ) * Real.pi / 2)

/-- Definition nach D069-C002 (Zeile 13): die zweite Grundquadratur
`g_j = sin(jπ/2)` als reelle Funktion auf den vier Phasenlabels. -/
def g (j : Fin 4) : ℝ := Real.sin ((j : ℝ) * Real.pi / 2)

/-- Definition nach D069-C002 (Zeile 13): der Alternanzvektor `h_j = (−1)^j`
als reelle Funktion auf den vier Phasenlabels. -/
def h (j : Fin 4) : ℝ := (-1 : ℝ) ^ (j : ℕ)

@[simp] theorem f_wert_0 : f 0 = 1 := by
  have h0 : ((0 : Fin 4) : ℝ) * Real.pi / 2 = 0 := by norm_num
  simp only [f, h0]
  exact Real.cos_zero

@[simp] theorem f_wert_1 : f 1 = 0 := by
  have ezwei : ((1 : Fin 4) : ℝ) * Real.pi / 2 = Real.pi / 2 := by norm_num
  simp only [f, ezwei]
  exact Real.cos_pi_div_two

@[simp] theorem f_wert_2 : f 2 = -1 := by
  have ezwei : ((2 : Fin 4) : ℝ) * Real.pi / 2 = Real.pi := by norm_num
  simp only [f, ezwei]
  exact Real.cos_pi

@[simp] theorem f_wert_3 : f 3 = 0 := by
  have e3 : ((3 : Fin 4) : ℝ) = 3 := by norm_num
  have edrei : (3 : ℝ) * Real.pi / 2 = Real.pi + Real.pi / 2 := by ring
  rw [f, e3, edrei]
  rw [Real.cos_add, Real.cos_pi, Real.cos_pi_div_two, Real.sin_pi, Real.sin_pi_div_two]
  norm_num

@[simp] theorem g_wert_0 : g 0 = 0 := by
  have h0 : ((0 : Fin 4) : ℝ) * Real.pi / 2 = 0 := by norm_num
  simp only [g, h0]
  exact Real.sin_zero

@[simp] theorem g_wert_1 : g 1 = 1 := by
  have ezwei : ((1 : Fin 4) : ℝ) * Real.pi / 2 = Real.pi / 2 := by norm_num
  simp only [g, ezwei]
  exact Real.sin_pi_div_two

@[simp] theorem g_wert_2 : g 2 = 0 := by
  have ezwei : ((2 : Fin 4) : ℝ) * Real.pi / 2 = Real.pi := by norm_num
  simp only [g, ezwei]
  exact Real.sin_pi

@[simp] theorem g_wert_3 : g 3 = -1 := by
  have e3 : ((3 : Fin 4) : ℝ) = 3 := by norm_num
  have edrei : (3 : ℝ) * Real.pi / 2 = Real.pi + Real.pi / 2 := by ring
  rw [g, e3, edrei]
  rw [Real.sin_add, Real.cos_pi, Real.cos_pi_div_two, Real.sin_pi, Real.sin_pi_div_two]
  norm_num

@[simp] theorem h_wert_0 : h 0 = 1 := by simp only [h]; norm_num

@[simp] theorem h_wert_1 : h 1 = -1 := by simp only [h]; norm_num

@[simp] theorem h_wert_2 : h 2 = 1 := by simp only [h]; norm_num

@[simp] theorem h_wert_3 : h 3 = -1 := by simp only [h]; norm_num

/-- Der konstante Modus `1` (Konstantenvektor; Bestandteil der Basisaussagen
D069-C005/C006, Zeile 13). -/
def eins : Fin 4 → ℝ := fun _ => 1

/-- **D069-C002** (Zeile 13, Abschnitt 1, Satz 1): Definition der vier Labelwerte.
Die Funktionen sind definitionsgemäß `f_j = cos(jπ/2)`, `g_j = sin(jπ/2)`,
`h_j = (−1)^j`; der Satz hält zusätzlich die ausgewerteten Tabellen fest:
`f = (1, 0, −1, 0)`, `g = (0, 1, 0, −1)`, `h = (1, −1, 1, −1)`. -/
theorem D069_C002 :
    (∀ j : Fin 4, f j = Real.cos ((j : ℝ) * Real.pi / 2)) ∧
    (∀ j : Fin 4, g j = Real.sin ((j : ℝ) * Real.pi / 2)) ∧
    (∀ j : Fin 4, h j = (-1 : ℝ) ^ (j : ℕ)) ∧
    f = ![1, 0, -1, 0] ∧ g = ![0, 1, 0, -1] ∧ h = ![1, -1, 1, -1] := by
  refine ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, ?_, ?_, ?_⟩
  all_goals
    funext j
    fin_cases j <;> simp

/-- **D069-C003** (Zeile 13, Abschnitt 1, Satz 2): Punktweise (für jedes der vier
Phasenlabels) gilt `h_j = f_j^2 − g_j^2`, `f_j · g_j = 0` und `f_j^2 + g_j^2 = 1`
(Doppelwinkel-Struktur der vier Labelwerte). -/
theorem D069_C003 :
    ∀ j : Fin 4, h j = f j ^ 2 - g j ^ 2 ∧ f j * g j = 0 ∧ f j ^ 2 + g j ^ 2 = 1 := by
  intro j
  fin_cases j <;> simp

/-! ### Das gleichgewichtete Ereignisskalarprodukt (D069-C004, D069-C005) -/

/-- Definition nach D069-C004 (Zeile 13): das gleichgewichtete Ereignisskalarprodukt
auf den reellen Funktionen über vier Labels: `⟨x, y⟩ = (1/4) · Σ_j x_j y_j`. -/
def skalar (x y : Fin 4 → ℝ) : ℝ := (∑ j, x j * y j) / 4

/-- **D069-C004** (Zeile 13, Abschnitt 1, Satz 3): Das Skalarprodukt in expliziter
Form: `⟨x, y⟩ = (x₀y₀ + x₁y₁ + x₂y₂ + x₃y₃)/4` (ausgeschriebene Definition). -/
theorem D069_C004 (x y : Fin 4 → ℝ) :
    skalar x y = (x 0 * y 0 + x 1 * y 1 + x 2 * y 2 + x 3 * y 3) / 4 := by
  simp only [skalar, Fin.sum_univ_four]

/-- **D069-C005** (Zeile 13, Abschnitt 1, Satz 3): Unter `⟨x, y⟩ = (1/4) Σ x_j y_j`
sind `1, f, g, h` paarweise orthogonal (alle sechs Kreuzskalarprodukte null) mit
Normquadraten `⟨1,1⟩ = 1`, `⟨f,f⟩ = ⟨g,g⟩ = 1/2`, `⟨h,h⟩ = 1`. -/
theorem D069_C005 :
    skalar eins f = 0 ∧ skalar eins g = 0 ∧ skalar eins h = 0 ∧
    skalar f g = 0 ∧ skalar f h = 0 ∧ skalar g h = 0 ∧
    skalar eins eins = 1 ∧ skalar f f = 1 / 2 ∧ skalar g g = 1 / 2 ∧ skalar h h = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp [skalar, eins, Fin.sum_univ_four]
  all_goals norm_num

/-! ### Die Koeffizientenfunktionale des Zerlegungssatzes (D069-C009) -/

/-- Definition nach D069-C009 (Zeile 19): der Mittelwertmodus
`m(y) = (y₀ + y₁ + y₂ + y₃)/4`. -/
def mVon (y : Fin 4 → ℝ) : ℝ := (y 0 + y 1 + y 2 + y 3) / 4

/-- Definition nach D069-C009 (Zeile 19): der Koeffizient der ersten Grundquadratur
`a(y) = (y₀ − y₂)/2`. -/
def aVon (y : Fin 4 → ℝ) : ℝ := (y 0 - y 2) / 2

/-- Definition nach D069-C009 (Zeile 19): der Koeffizient der zweiten Grundquadratur
`b(y) = (y₁ − y₃)/2`. -/
def bVon (y : Fin 4 → ℝ) : ℝ := (y 1 - y 3) / 2

/-- Definition nach D069-C009 (Zeile 20, eingekasterte Formel): der Alternanzkoeffizient
(Detektor) `c(y) = (y₀ − y₁ + y₂ − y₃)/4`. -/
def cVon (y : Fin 4 → ℝ) : ℝ := (y 0 - y 1 + y 2 - y 3) / 4

/-- Die vier Koeffizienten der parametrisierten Schar `y_j = m + a f_j + b g_j + c h_j`
(sind genau die SSZ.V18-Identitäten `mean_inverse`, `first_quadrature`,
`second_quadrature`, `detector_inverse` an den vier Labels). -/
lemma mVonSchar (m a b c : ℝ) :
    mVon (fun j => m + a * f j + b * g j + c * h j) = m := by
  simp only [mVon]
  rw [f_wert_0, f_wert_1, f_wert_2, f_wert_3, g_wert_0, g_wert_1, g_wert_2, g_wert_3,
    h_wert_0, h_wert_1, h_wert_2, h_wert_3]
  ring

lemma aVonSchar (m a b c : ℝ) :
    aVon (fun j => m + a * f j + b * g j + c * h j) = a := by
  simp only [aVon]
  rw [f_wert_0, f_wert_2, g_wert_0, g_wert_2, h_wert_0, h_wert_2]
  ring

lemma bVonSchar (m a b c : ℝ) :
    bVon (fun j => m + a * f j + b * g j + c * h j) = b := by
  simp only [bVon]
  rw [f_wert_1, f_wert_3, g_wert_1, g_wert_3, h_wert_1, h_wert_3]
  ring

lemma cVonSchar (m a b c : ℝ) :
    cVon (fun j => m + a * f j + b * g j + c * h j) = c := by
  simp only [cVon]
  rw [f_wert_0, f_wert_1, f_wert_2, f_wert_3, g_wert_0, g_wert_1, g_wert_2, g_wert_3,
    h_wert_0, h_wert_1, h_wert_2, h_wert_3]
  ring

lemma mVon_add (x y : Fin 4 → ℝ) : mVon (x + y) = mVon x + mVon y := by
  simp [mVon, Pi.add_apply]; ring

lemma mVon_smul (s : ℝ) (x : Fin 4 → ℝ) : mVon (s • x) = s * mVon x := by
  simp [mVon, Pi.smul_apply]; ring

lemma aVon_add (x y : Fin 4 → ℝ) : aVon (x + y) = aVon x + aVon y := by
  simp [aVon, Pi.add_apply]; ring

lemma aVon_smul (s : ℝ) (x : Fin 4 → ℝ) : aVon (s • x) = s * aVon x := by
  simp [aVon, Pi.smul_apply]; ring

lemma bVon_add (x y : Fin 4 → ℝ) : bVon (x + y) = bVon x + bVon y := by
  simp [bVon, Pi.add_apply]; ring

lemma bVon_smul (s : ℝ) (x : Fin 4 → ℝ) : bVon (s • x) = s * bVon x := by
  simp [bVon, Pi.smul_apply]; ring

lemma cVon_add (x y : Fin 4 → ℝ) : cVon (x + y) = cVon x + cVon y := by
  simp [cVon, Pi.add_apply]; ring

lemma cVon_smul (s : ℝ) (x : Fin 4 → ℝ) : cVon (s • x) = s * cVon x := by
  simp [cVon, Pi.smul_apply]; ring

/-- **D069-C009** (Zeilen 16-20, Abschnitt 2, Hauptsatz): Für jede reelle,
phasenaufgelöste Observable `y : Fin 4 → ℝ` existiert genau eine Zerlegung
`y = m·1 + a·f + b·g + c·h`, und zwar mit den expliziten Koeffizienten
`m = (y₀+y₁+y₂+y₃)/4`, `a = (y₀−y₂)/2`, `b = (y₁−y₃)/2`, `c = (y₀−y₁+y₂−y₃)/4`.
Existenz ist der funktionsweise Rückrechnungsteil; die Eindeutigkeitsklausel sagt,
dass jede Zerlegung mit diesen Koeffizienten übereinstimmen muss. Die vier
Rückrechnungen sind genau die Identitäten `SSZ.V18.mean_inverse`,
`SSZ.V18.first_quadrature`, `SSZ.V18.second_quadrature` und
`SSZ.V18.detector_inverse` der Gruppe SSZ.V18. -/
theorem D069_C009 (y : Fin 4 → ℝ) :
    y = (fun j => mVon y + aVon y * f j + bVon y * g j + cVon y * h j) ∧
    ∀ m a b c : ℝ, (y = (fun j => m + a * f j + b * g j + c * h j)) →
      m = mVon y ∧ a = aVon y ∧ b = bVon y ∧ c = cVon y := by
  constructor
  · funext j
    fin_cases j <;> simp [mVon, aVon, bVon, cVon] <;> ring
  · intro m a b c hEq
    rw [hEq]
    exact ⟨(mVonSchar m a b c).symm, (aVonSchar m a b c).symm,
      (bVonSchar m a b c).symm, (cVonSchar m a b c).symm⟩

/-- Die Zerlegung von D069-C009 an einem einzelnen Label. -/
lemma zerlegungLabel (y : Fin 4 → ℝ) (j : Fin 4) :
    y j = mVon y + aVon y * f j + bVon y * g j + cVon y * h j :=
  congrFun (D069_C009 y).1 j

/-! ### Der lineare Raum der Konstanten und Grundquadraturen (D069-C010, D069-C006) -/

/-- **D069-C010** (Zeile 21, Abschnitt 2, Folgerung 1): `c = 0` genau dann, wenn `y`
im linearen Raum der Konstanten und Grundquadraturen liegt
(`y = m·1 + a·f + b·g`). -/
theorem D069_C010 (y : Fin 4 → ℝ) :
    cVon y = 0 ↔ ∃ m a b : ℝ, y = (fun j => m + a * f j + b * g j) := by
  constructor
  · intro hc
    refine ⟨mVon y, aVon y, bVon y, ?_⟩
    funext j
    rw [zerlegungLabel y j]
    simp [hc]
  · rintro ⟨m, a, b, rfl⟩
    have h0 := cVonSchar m a b 0
    simpa using h0

/-- Die Basisfamilie `[1, f, g, h]` als Familie in `(Fin 4 → ℝ)`
(gemäß D069-C006, Zeile 13). -/
def basisFamilie : Fin 4 → (Fin 4 → ℝ) := ![eins, f, g, h]

/-- **D069-C006** (Zeile 13, Abschnitt 1, Satz 4): Die Menge `{1, f, g, h}` ist eine
Basis des Raums aller reellen Funktionen auf vier Labels: die Familie
`[1, f, g, h]` ist linear unabhängig, und ihr Spann ist der ganze Raum
(`(Fin 4 → ℝ)` ist zu `ℝ^4` isomorph). -/
theorem D069_C006 :
    LinearIndependent ℝ basisFamilie ∧
    Submodule.span ℝ (Set.range basisFamilie) = ⊤ := by
  refine ⟨?_, ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro gs hg i
    have hentfaltet : ∑ k, gs k • basisFamilie k
        = gs 0 • eins + gs 1 • f + gs 2 • g + gs 3 • h := by
      rw [Fin.sum_univ_four]; simp [basisFamilie]
    rw [hentfaltet] at hg
    have hm0 : mVon (gs 0 • eins + gs 1 • f + gs 2 • g + gs 3 • h) = gs 0 := by
      rw [mVon_add, mVon_add, mVon_add, mVon_smul, mVon_smul, mVon_smul, mVon_smul]
      simp [mVon, eins]
      norm_num
    have ha0 : aVon (gs 0 • eins + gs 1 • f + gs 2 • g + gs 3 • h) = gs 1 := by
      rw [aVon_add, aVon_add, aVon_add, aVon_smul, aVon_smul, aVon_smul, aVon_smul]
      simp [aVon, eins]
    have hb0 : bVon (gs 0 • eins + gs 1 • f + gs 2 • g + gs 3 • h) = gs 2 := by
      rw [bVon_add, bVon_add, bVon_add, bVon_smul, bVon_smul, bVon_smul, bVon_smul]
      simp [bVon, eins]
    have hc0 : cVon (gs 0 • eins + gs 1 • f + gs 2 • g + gs 3 • h) = gs 3 := by
      rw [cVon_add, cVon_add, cVon_add, cVon_smul, cVon_smul, cVon_smul, cVon_smul]
      simp [cVon, eins]
      norm_num
    rw [hg] at hm0 ha0 hb0 hc0
    simp only [mVon, aVon, bVon, cVon] at hm0 ha0 hb0 hc0
    norm_num at hm0 ha0 hb0 hc0
    fin_cases i
    · exact hm0.symm
    · exact ha0.symm
    · exact hb0.symm
    · exact hc0.symm
  · refine le_antisymm le_top ?_
    rw [Submodule.top_le_span_range_iff_forall_exists_fun]
    intro y
    refine ⟨![mVon y, aVon y, bVon y, cVon y], ?_⟩
    rw [Fin.sum_univ_four]
    simp only [basisFamilie]
    simp
    funext j
    simp [eins]
    rw [zerlegungLabel y j]

end

end Teil.D069_V18

#print axioms Teil.D069_V18.f_wert_0
#print axioms Teil.D069_V18.f_wert_1
#print axioms Teil.D069_V18.f_wert_2
#print axioms Teil.D069_V18.f_wert_3
#print axioms Teil.D069_V18.g_wert_0
#print axioms Teil.D069_V18.g_wert_1
#print axioms Teil.D069_V18.g_wert_2
#print axioms Teil.D069_V18.g_wert_3
#print axioms Teil.D069_V18.h_wert_0
#print axioms Teil.D069_V18.h_wert_1
#print axioms Teil.D069_V18.h_wert_2
#print axioms Teil.D069_V18.h_wert_3
#print axioms Teil.D069_V18.D069_C002
#print axioms Teil.D069_V18.D069_C003
#print axioms Teil.D069_V18.D069_C004
#print axioms Teil.D069_V18.D069_C005
#print axioms Teil.D069_V18.mVonSchar
#print axioms Teil.D069_V18.aVonSchar
#print axioms Teil.D069_V18.bVonSchar
#print axioms Teil.D069_V18.cVonSchar
#print axioms Teil.D069_V18.mVon_add
#print axioms Teil.D069_V18.mVon_smul
#print axioms Teil.D069_V18.aVon_add
#print axioms Teil.D069_V18.aVon_smul
#print axioms Teil.D069_V18.bVon_add
#print axioms Teil.D069_V18.bVon_smul
#print axioms Teil.D069_V18.cVon_add
#print axioms Teil.D069_V18.cVon_smul
#print axioms Teil.D069_V18.D069_C009
#print axioms Teil.D069_V18.zerlegungLabel
#print axioms Teil.D069_V18.D069_C010
#print axioms Teil.D069_V18.D069_C006
