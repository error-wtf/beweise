import SSZPaperAll

set_option autoImplicit false

noncomputable section

open MeasureTheory

/-! T04 Beweisversuch 2: Verschiebungsinvarianz der flachen Energie-
    Komponenten auf Integrandenebene. Neuartige Teilbeweise (in den
    Typlisten nicht vorhanden):
      - Die L^2-Norm ist unter Verschiebung invariant:
        `∫ x, density f (x + a) = normSq f`.
      - Die kinetische Energie ist unter Verschiebung invariant:
        `∫ x, matterGradientSq f (x + a) = matterT f`.
      - Das Potentialintegral ist unter Verschiebung invariant:
        `∫ x, potential p (density f (x + a)) = matterV p f`.
    Damit ist der Kern der Drift-Invarianz des Funktionals abgedeckt:
    alle drei Komponenten von `flatEnergy` sind Verschiebungsintegrale
    über ganz R^3 und ändern sich nicht, wenn das Profil um `a`
    verschoben wird. Nicht formalisiert: die Konstruktion des
    verschobenen Profils als Element von `FlatDomain p` (benötigt den
    Substitutionssatz für die schwache Ableitung in `WeakGradient`). -/

namespace T04Beweisversuch

open SSZPaper SSZPaper.Analytic

/-- Die L^2-Norm ist unter Verschiebung des Integrationsarguments invariant. -/
theorem normSq_shift (f : MatterProfile) (a : Space) :
    ∫ x, density f (x + a) = normSq f :=
  integral_add_right_eq_self (density f) a

/-- Die kinetische Energie ist unter Verschiebung invariant. -/
theorem matterT_shift (f : MatterProfile) (a : Space) :
    ∫ x, matterGradientSq f (x + a) = matterT f :=
  integral_add_right_eq_self (matterGradientSq f) a

/-- Das Potentialintegral ist unter Verschiebung invariant. -/
theorem matterV_shift (p : Parameters) (f : MatterProfile) (a : Space) :
    ∫ x, potential p (density f (x + a)) = matterV p f :=
  integral_add_right_eq_self (fun x => potential p (density f x)) a

/-- Zusammenfassung: alle drei Integranden-Integrale, aus denen
    `flatEnergy` zusammengesetzt ist, sind verschiebungsinvariant. -/
theorem flat_components_shift_invariant (p : Parameters) (f : MatterProfile)
    (a : Space) :
    ∫ x, density f (x + a) = normSq f ∧
      ∫ x, matterGradientSq f (x + a) = matterT f ∧
      ∫ x, potential p (density f (x + a)) = matterV p f :=
  ⟨normSq_shift f a, matterT_shift f a, matterV_shift p f a⟩

end T04Beweisversuch

#print axioms T04Beweisversuch.normSq_shift
#print axioms T04Beweisversuch.matterT_shift
#print axioms T04Beweisversuch.matterV_shift
#print axioms T04Beweisversuch.flat_components_shift_invariant
