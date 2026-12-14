import Mathlib
import SSZPotential
import SSZVariationalLogic

/-! Korrekturfassung der produktiven Analytik (11.12.2026). Entstanden aus
    forschung/ssz/gesamtmanuskript/SSZAnalyticTargets.lean (commit aef83ca8fa4d, SHA-256 be6627781317c1c3…)
    durch Korrektur der Testklasse in `WeakGradient` (ein Token: `⊤` → `∞`) und mechanische Umbenennung
    der Modul- und Deklarationsnamen (Namensraum `SSZPaper.Korrektur`). Alle Zieltypen, Domänen,
    Funktionale und Energien sind unverändert übernommen. Herkunft: HERKUNFT_korrektur.json beim Erzeugungswerkzeug. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory
open scoped BigOperators
open scoped ContDiff

namespace SSZPaper.Korrektur.Analytic

/-- R^3 in coordinates. The Euclidean gradient energy is written
    explicitly as a sum of squares. -/
abbrev Space := Fin 3 → ℝ

/-- Weak derivative tested against compactly supported C^∞ real functions (`C_c^∞(ℝ³)`).
    The measure is the product Lebesgue measure.

    Korrekturfassung vom 11.12.2026 (IMPLEMENTIERUNGSKORREKTUR, keine Änderung der Mathematik):
    Die historische Fassung testete gegen `ContDiff ℝ ⊤ test`; in der gepinnten Mathlib ist
    `⊤ = ω : WithTop ℕ∞` die *analytische* Stufe, und jede kompakt getragene analytische Funktion
    auf ℝ³ ist 0. Damit bestand die Testklasse nur aus der Nullfunktion und die Relation
    setzte Feld und Gradient nicht in Beziehung. Beabsichtigt (Manuskriptkommentar: „smooth“)
    und hier verwendet: `∞ = ((⊤ : ℕ∞) : WithTop ℕ∞)`, also glatt. -/
def WeakGradient (f : Space → ℝ) (g : Fin 3 → Space → ℝ) : Prop :=
  ∀ (i : Fin 3) (test : Space → ℝ),
    ContDiff ℝ ∞ test → HasCompactSupport test →
    (∫ x, f x * (fderiv ℝ test x) (Pi.single i (1:ℝ))) =
      -(∫ x, g i x * test x)

/-- A concrete admissible real H^1 profile, with its weak gradient. -/
structure RealProfile where
  f : Space → ℝ
  grad : Fin 3 → Space → ℝ
  fL2 : MemLp f 2 volume
  gradL2 : ∀ i, MemLp (grad i) 2 volume
  weak : WeakGradient f grad

/-- Two real components of a complex H^1 field. -/
structure MatterProfile where
  re : RealProfile
  im : RealProfile

/-- Homogeneous H^1 gravitational field with vacuum asymptotic condition
    in the L^6 sense. -/
structure SegmentProfile where
  y : Space → ℝ
  grad : Fin 3 → Space → ℝ
  yL6 : MemLp y 6 volume
  gradL2 : ∀ i, MemLp (grad i) 2 volume
  weak : WeakGradient y grad

structure Parameters where
  m : ℝ
  lam : ℝ
  b : ℝ
  G : ℝ
  ell : ℝ
  mPos : 0 < m
  lamPos : 0 < lam
  lamLt : lam < m^2
  bPos : 0 < b
  GPos : 0 < G
  ellPos : 0 < ell

noncomputable def mstar (p : Parameters) : ℝ := Real.sqrt (p.m^2-p.lam)

noncomputable def potential (p : Parameters) (u : ℝ) : ℝ :=
  SSZPaper.saturatingPotential (p.m^2-p.lam) p.lam p.b u

def density (f : MatterProfile) (x : Space) : ℝ :=
  f.re.f x ^ 2 + f.im.f x ^ 2

def matterGradientSq (f : MatterProfile) (x : Space) : ℝ :=
  ∑ i : Fin 3, ((f.re.grad i x)^2 + (f.im.grad i x)^2)

def fieldGradientSq (y : SegmentProfile) (x : Space) : ℝ :=
  ∑ i : Fin 3, (y.grad i x)^2

noncomputable def normSq (f : MatterProfile) : ℝ := ∫ x, density f x
noncomputable def matterT (f : MatterProfile) : ℝ := ∫ x, matterGradientSq f x
noncomputable def matterV (p : Parameters) (f : MatterProfile) : ℝ :=
  ∫ x, potential p (density f x)

noncomputable def weightedNorm (f : MatterProfile) (y : SegmentProfile) : ℝ :=
  ∫ x, Real.exp (-4*y.y x) * density f x
noncomputable def weightedV (p : Parameters) (f : MatterProfile)
    (y : SegmentProfile) : ℝ :=
  ∫ x, Real.exp (-2*y.y x)*potential p (density f x)
noncomputable def W2 (p : Parameters) (y : SegmentProfile) : ℝ :=
  (∫ x, fieldGradientSq y x)/(8*Real.pi*p.G)
noncomputable def W4 (p : Parameters) (y : SegmentProfile) : ℝ :=
  p.ell^2/(8*Real.pi*p.G)*
    (∫ x, Real.exp (2*y.y x)*(fieldGradientSq y x)^2)

/-- Explicit domains avoid totalized integrals masking divergent energy. -/
def FlatAdmissible (p : Parameters) (f : MatterProfile) : Prop :=
  0 < normSq f ∧ Integrable (density f) ∧
  Integrable (matterGradientSq f) ∧
  Integrable (fun x => potential p (density f x))

def GravityAdmissible (p : Parameters) (f : MatterProfile) (y : SegmentProfile) : Prop :=
  FlatAdmissible p f ∧ 0 < weightedNorm f y ∧
  Integrable (fun x => Real.exp (-4*y.y x)*density f x) ∧
  Integrable (fun x => Real.exp (-2*y.y x)*potential p (density f x)) ∧
  Integrable (fieldGradientSq y)

def CapAdmissible (p : Parameters) (cap : ℝ) (f : MatterProfile)
    (y : SegmentProfile) : Prop :=
  GravityAdmissible p f y ∧
  (∀ᵐ x ∂volume, -cap ≤ y.y x ∧ y.y x ≤ 0)

def QuarticAdmissible (p : Parameters) (f : MatterProfile)
    (y : SegmentProfile) : Prop :=
  GravityAdmissible p f y ∧
  Integrable (fun x => Real.exp (2*y.y x)*(fieldGradientSq y x)^2)

noncomputable def flatEnergy (p : Parameters) (Q : ℝ) (f : MatterProfile) : ℝ :=
  Q^2/(4*normSq f)+matterT f+matterV p f

noncomputable def gravityEnergy (p : Parameters) (Q : ℝ)
    (f : MatterProfile) (y : SegmentProfile) : ℝ :=
  Q^2/(4*weightedNorm f y)+matterT f+weightedV p f y+W2 p y

noncomputable def quarticEnergy (p : Parameters) (Q : ℝ)
    (f : MatterProfile) (y : SegmentProfile) : ℝ :=
  gravityEnergy p Q f y+W4 p y

abbrev FlatDomain (p : Parameters) := {f : MatterProfile // FlatAdmissible p f}
abbrev GravityDomain (p : Parameters) :=
  {u : MatterProfile × SegmentProfile // GravityAdmissible p u.1 u.2}
abbrev CapDomain (p : Parameters) (cap : ℝ) :=
  {u : MatterProfile × SegmentProfile // CapAdmissible p cap u.1 u.2}
abbrev QuarticDomain (p : Parameters) :=
  {u : MatterProfile × SegmentProfile // QuarticAdmissible p u.1 u.2}

noncomputable def flatFunctional (p : Parameters) (Q : ℝ) :
    FlatDomain p → ℝ := fun f => flatEnergy p Q f.1
noncomputable def gravityFunctional (p : Parameters) (Q : ℝ) :
    GravityDomain p → ℝ := fun u => gravityEnergy p Q u.1.1 u.1.2
noncomputable def capFunctional (p : Parameters) (cap Q : ℝ) :
    CapDomain p cap → ℝ := fun u => gravityEnergy p Q u.1.1 u.1.2
noncomputable def quarticFunctional (p : Parameters) (Q : ℝ) :
    QuarticDomain p → ℝ := fun u => quarticEnergy p Q u.1.1 u.1.2

/-! The following definitions are target propositions, not proof declarations.
    In particular, they are never imported as hypotheses by the theorem files. -/
def FlatThresholdTarget (p : Parameters) : Prop :=
  ∃ Qc > 0, ∃ e : ℝ → ℝ,
    (∀ Q > 0, SSZPaper.InfimumWitness (flatFunctional p Q) (e Q)) ∧
    (∀ Q, 0 < Q → Q ≤ Qc → e Q=p.m*Q) ∧
    (∀ Q, Qc < Q → e Q<p.m*Q) ∧
    (∀ Q, 0 < Q → Q < Qc →
      ¬ ∃ f, SSZPaper.GlobalMinimum (flatFunctional p Q) f) ∧
    (∀ Q, Qc ≤ Q → ∃ f, SSZPaper.GlobalMinimum (flatFunctional p Q) f)

def UnboundedGravityCollapseTarget (p : Parameters) : Prop :=
  ∀ Q > 0,
    SSZPaper.InfimumWitness (gravityFunctional p Q) 0 ∧
      ¬ ∃ u, SSZPaper.GlobalMinimum (gravityFunctional p Q) u

def CappedGravityExistenceTarget (p : Parameters) : Prop :=
  ∀ cap > 0, ∀ Q > 0, ∃ e : ℝ,
    SSZPaper.InfimumWitness (capFunctional p cap Q) e ∧
    mstar p*Real.exp (-cap)*Q ≤ e ∧ e < p.m*Q ∧
    ∃ u, SSZPaper.GlobalMinimum (capFunctional p cap Q) u

def QuarticPositiveInfimumTarget (p : Parameters) : Prop :=
  ∀ Q > 0, ∃ e > 0,
    SSZPaper.InfimumWitness (quarticFunctional p Q) e

def QuarticSmallChargeTarget (p : Parameters) : Prop :=
  ∃ Q0 > 0, ∀ Q, 0 < Q → Q < Q0 →
    ∃ e, SSZPaper.InfimumWitness (quarticFunctional p Q) e ∧
    0 < e ∧ e < p.m*Q ∧
    ∃ u, SSZPaper.GlobalMinimum (quarticFunctional p Q) u


/-- Square of the H1 distance after translating the first field by a. -/
noncomputable def matterDistanceSq (f g : MatterProfile) (a : Space) : ℝ :=
  (∫ x, (f.re.f (x+a)-g.re.f x)^2+(f.im.f (x+a)-g.im.f x)^2) +
    ∫ x, ∑ i : Fin 3, ((f.re.grad i (x+a)-g.re.grad i x)^2 +
      (f.im.grad i (x+a)-g.im.grad i x)^2)

noncomputable def fieldDistanceSq (y z : SegmentProfile) (a : Space) : ℝ :=
  ∫ x, ∑ i : Fin 3, (y.grad i (x+a)-z.grad i x)^2

noncomputable def fieldDistanceFourth (y z : SegmentProfile) (a : Space) : ℝ :=
  ∫ x, (∑ i : Fin 3, (y.grad i (x+a)-z.grad i x)^2)^2

/-- Uniform in the essential-supremum sense, so representatives on null
    sets cannot spoil a compactness statement. -/
def FieldUniformConvergence (seq : ℕ → SegmentProfile) (y : SegmentProfile)
    (shift : ℕ → Space) : Prop :=
  ∀ eps > 0, ∃ N : ℕ, ∀ n ≥ N,
    ∀ᵐ x ∂volume, |(seq n).y (x+shift n)-y.y x| ≤ eps

def MinimizingSequence {X : Type*} (E : X → ℝ) (e : ℝ) (seq : ℕ → X) : Prop :=
  SSZPaper.InfimumWitness E e ∧
  Filter.Tendsto (fun n => E (seq n)) Filter.atTop (nhds e)

def FlatCompactnessTarget (p : Parameters) : Prop :=
  ∀ Q > 0, ∀ e < p.m*Q, ∀ seq : ℕ → FlatDomain p,
    MinimizingSequence (flatFunctional p Q) e seq →
    ∃ (f : FlatDomain p) (index : ℕ → ℕ) (shift : ℕ → Space),
      StrictMono index ∧ SSZPaper.GlobalMinimum (flatFunctional p Q) f ∧
      Filter.Tendsto
        (fun n => matterDistanceSq (seq (index n)).1 f.1 (shift n))
        Filter.atTop (nhds 0)

def CapCompactnessTarget (p : Parameters) : Prop :=
  ∀ cap > 0, ∀ Q > 0, ∀ e : ℝ, ∀ seq : ℕ → CapDomain p cap,
    MinimizingSequence (capFunctional p cap Q) e seq →
    ∃ (u : CapDomain p cap) (index : ℕ → ℕ) (shift : ℕ → Space),
      StrictMono index ∧ SSZPaper.GlobalMinimum (capFunctional p cap Q) u ∧
      Filter.Tendsto (fun n =>
        matterDistanceSq (seq (index n)).1.1 u.1.1 (shift n) +
        fieldDistanceSq (seq (index n)).1.2 u.1.2 (shift n))
        Filter.atTop (nhds 0)

def QuarticCompactnessTarget (p : Parameters) : Prop :=
  ∃ Q0 > 0, ∀ Q, 0 < Q → Q < Q0 → ∀ e : ℝ,
    ∀ seq : ℕ → QuarticDomain p,
    MinimizingSequence (quarticFunctional p Q) e seq →
    ∃ (u : QuarticDomain p) (index : ℕ → ℕ) (shift : ℕ → Space),
      StrictMono index ∧ SSZPaper.GlobalMinimum (quarticFunctional p Q) u ∧
      Filter.Tendsto (fun n =>
        matterDistanceSq (seq (index n)).1.1 u.1.1 (shift n) +
        fieldDistanceSq (seq (index n)).1.2 u.1.2 (shift n) +
        fieldDistanceFourth (seq (index n)).1.2 u.1.2 (shift n))
        Filter.atTop (nhds 0) ∧
      FieldUniformConvergence (fun n => (seq (index n)).1.2) u.1.2 shift

end SSZPaper.Korrektur.Analytic
