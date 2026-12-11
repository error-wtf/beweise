import SSZAnalyticTargets
import korrektur.M1Grund

/-! Vergleich der korrigierten Implementierung (M1) mit der historischen fehlerhaften (M0).
    Historische Implementierung: Testklasse analytisch (für kompakt getragene Testfunktionen nur 0),
    die Relation setzte Feld und Gradient nicht in Beziehung. Kennzeichnung der historischen Ergebnisse:
    IMPLEMENTIERUNGSFEHLER MIT FORMAL VERIFIZIERTEM GEGENMODELL.
    Dieses Modul importiert beide Fassungen nebeneinander (getrennte Namensräume) und weist nach:
    (1) jede korrekte Relation erfüllt die historische (C^∞-Tests umfassen die nichttrivialen nicht);
    (2) die historische Relation akzeptiert falsche Gradienten, die korrigierte nicht;
    (3) Codex' M1-Domänen (historische Domäne plus echte schwache Gradienten) sind genau die
        Domänen der Korrekturfassung, weil deren Profilstruktur die korrigierte Relation enthält. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set SSZPaper.Korrektur.Analytic
open scoped ContDiff Topology

namespace SSZ.M1

/-- (1) Übernahme (Codex, to_legacy): Die korrigierte Relation impliziert die historische. -/
theorem to_legacy {f : Space → ℝ} {g : Fin 3 → Space → ℝ} (h : WeakGradient f g) :
    SSZPaper.Analytic.WeakGradient f g := fun i t ht hs => h i t (ht.of_le le_top) hs

/-- (2) Codex' Negativkontrolle, übernommen und mit dem reparierten `integral_square_pos` bewiesen:
    Die historische Relation akzeptiert für das Feld 0 den falschen Gradienten `fun _ => b`;
    die korrigierte Relation weist ihn ab. -/
theorem legacy_accepts_false_gradient :
    ∃ b : Space → ℝ, ContDiff ℝ ∞ b ∧ HasCompactSupport b ∧ b 0 = 1 ∧
      SSZPaper.Analytic.WeakGradient (fun _ => 0) (fun _ => b) ∧
      ¬ WeakGradient (fun _ => 0) (fun _ => b) := by
  obtain ⟨b, hb, hs, h1⟩ := bump_exists
  refine ⟨b, hb, hs, h1, ?_, zero_gradient_rejected hb hs h1⟩
  intro i t ht hts
  have hz : t = fun _ => 0 := funext (analytic_compact_support_eq_zero ht hts)
  simp [hz]

/-- Die Parameter werden in beide Richtungen unverändert übernommen (gleiche Komponenten). -/
def toLegacyParams (p : Parameters) : SSZPaper.Analytic.Parameters :=
  ⟨p.m, p.lam, p.b, p.G, p.ell, p.mPos, p.lamPos, p.lamLt, p.bPos, p.GPos, p.ellPos⟩

def ofLegacyParams (p : SSZPaper.Analytic.Parameters) : Parameters :=
  ⟨p.m, p.lam, p.b, p.G, p.ell, p.mPos, p.lamPos, p.lamLt, p.bPos, p.GPos, p.ellPos⟩

/-- Überführung korrigierter Profile in die historische Struktur; Felder und L^p-Anteile bleiben. -/
def toLegacyReal (u : RealProfile) : SSZPaper.Analytic.RealProfile :=
  ⟨u.f, u.grad, u.fL2, u.gradL2, to_legacy u.weak⟩

noncomputable def toLegacyMatter (f : MatterProfile) : SSZPaper.Analytic.MatterProfile :=
  ⟨toLegacyReal f.re, toLegacyReal f.im⟩

noncomputable def toLegacySegment (y : SegmentProfile) : SSZPaper.Analytic.SegmentProfile :=
  ⟨y.y, y.grad, y.yL6, y.gradL2, to_legacy y.weak⟩

/-- Rückrichtung: ein historisches Profil, dessen Gradient die korrigierte Relation erfüllt,
    ist ein Profil der Korrekturfassung. -/
def ofLegacyReal (u : SSZPaper.Analytic.RealProfile) (hw : WeakGradient u.f u.grad) : RealProfile :=
  ⟨u.f, u.grad, u.fL2, u.gradL2, hw⟩

/-- (3a) Jedes Element der korrigierten Domänen ist ein Element von Codex' M1-Domäne
    (historische Domäne plus echte schwache Gradienten). -/
theorem toLegacyFlat_mem (p : Parameters) (f : FlatDomain p) :
    SSZPaper.Analytic.FlatAdmissible (toLegacyParams p) (toLegacyMatter f.1) ∧
      WeakGradient (toLegacyMatter f.1).re.f (toLegacyMatter f.1).re.grad ∧
      WeakGradient (toLegacyMatter f.1).im.f (toLegacyMatter f.1).im.grad :=
  ⟨f.2, f.1.re.weak, f.1.im.weak⟩

/-- (3b) Umgekehrt: Codex' M1-Profil ist zulässig in der Korrekturfassung. -/
theorem ofLegacyFlat_mem (p : SSZPaper.Analytic.Parameters) (u : SSZPaper.Analytic.MatterProfile)
    (hu : SSZPaper.Analytic.FlatAdmissible p u) (hwr : WeakGradient u.re.f u.re.grad)
    (hwi : WeakGradient u.im.f u.im.grad) :
    FlatAdmissible (ofLegacyParams p) ⟨ofLegacyReal u.re hwr, ofLegacyReal u.im hwi⟩ := hu

/-- (3c) Die Überführung ist bis auf Beweisfelder umkehrbar. -/
theorem toLegacy_ofLegacy (u : SSZPaper.Analytic.RealProfile) (hw : WeakGradient u.f u.grad) :
    toLegacyReal (ofLegacyReal u hw) = u := rfl

end SSZ.M1

#print axioms SSZ.M1.to_legacy
#print axioms SSZ.M1.legacy_accepts_false_gradient
#print axioms SSZ.M1.toLegacyFlat_mem
#print axioms SSZ.M1.ofLegacyFlat_mem
