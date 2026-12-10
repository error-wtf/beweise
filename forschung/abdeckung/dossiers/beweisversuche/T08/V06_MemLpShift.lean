import SSZPaperAll

/-! T08 Beweisversuch V06: Verschiebungsinvarianz der Lp-Struktur.
    Im Kompaktheitsargument des Sammeldossiers (Abschnitt 5) wird die
    verschobene Folge erneut als zulässige Folge benutzt; dafür muss die
    MemLp-Eigenschaft der Profilkomponenten unter Translation erhalten
    bleiben. Mathlib 4.35 bietet dafür keine fertige Instanz; hier wird
    der Weg über `AEStronglyMeasurable.comp_measurePreserving`,
    `eLpNorm'` (Explizitform) und `lintegral_map` vollständig ausgeführt.
    Ergebnis: `MemLp f q volume → MemLp (f ∘ (· + a)) q volume` für alle
    endlichen q - insbesondere q = 2 (Materie) und q = 6 (Feld).
    Offen bleibt danach nur noch der schwache Gradient (Kettenregel),
    nicht die Lp-Struktur.  Kategorie (a): neue Teilbeweise. -/

noncomputable section
open MeasureTheory Filter Real
open scoped ENNReal

namespace T08.V06

abbrev Sp := SSZPaper.Analytic.Space

/-- a.e.-Aussagen vererben sich unter Rechts-Translation. -/
theorem eventually_add_right {P : Sp → Prop} (a : Sp) (h : ∀ᵐ x ∂volume, P x) :
    ∀ᵐ x ∂volume, P (x + a) :=
  (eventually_add_right_iff volume a).mpr h

/-- a.e.-Gleichheit vererbt sich unter gleichzeitiger Translation. -/
theorem ae_shift_eq {R : Type*} (f g : Sp → R) (a : Sp) (h : f =ᵐ[volume] g) :
    (fun x => f (x + a)) =ᵐ[volume] (fun x => g (x + a)) :=
  eventually_add_right a h

/-- Für stark messbares `f` ist `‖f ·‖ₑ ^ q` messbar. -/
theorem measurable_enorm_pow {f : Sp → ℝ} (hf : StronglyMeasurable f) (q : ℝ) :
    Measurable (fun x => ‖f x‖ₑ ^ q) :=
  ((ContinuousENorm.continuous_enorm).measurable.comp
    hf.measurable).pow_const q

/-- Kernlemma: die endliche Lp-„Norm" `eLpNorm'` ist translationsinvariant. -/
theorem eLpNormShift (f : Sp → ℝ) (q : ℝ) (a : Sp)
    (hf : AEStronglyMeasurable f volume) :
    eLpNorm' (fun x => f (x + a)) q volume = eLpNorm' f q volume := by
  simp only [AEStronglyMeasurable] at hf
  obtain ⟨fm, hfm, hcongr⟩ := hf
  have hFm : Measurable (fun y => ‖fm y‖ₑ ^ q) := measurable_enorm_pow hfm q
  have hφ : Measurable (fun x : Sp => x + a) := Measurable.add_const measurable_id a
  have hmap : Measure.map (fun x : Sp => x + a) volume = volume :=
    MeasurePreserving.map_eq (measurePreserving_add_right volume a)
  simp only [eLpNorm']
  congr 1
  calc ∫⁻ x, ‖f (x + a)‖ₑ ^ q ∂volume
      = ∫⁻ x, ‖fm (x + a)‖ₑ ^ q ∂volume :=
        lintegral_congr_ae (ae_shift_eq (fun y => ‖f y‖ₑ ^ q)
          (fun y => ‖fm y‖ₑ ^ q) a
          (hcongr.mono fun y hy => by dsimp only; rw [hy]))
    _ = ∫⁻ y, ‖fm y‖ₑ ^ q ∂Measure.map (fun x : Sp => x + a) volume :=
        (lintegral_map hFm hφ).symm
    _ = ∫⁻ y, ‖f y‖ₑ ^ q ∂volume := by
        rw [hmap]
        exact lintegral_congr_ae
          (hcongr.mono fun y hy => by dsimp only; rw [hy])

/-- MemLp unter Translation für endlichen Exponenten q.
    Für q = ∞ fehlt der Esssup-Fall (für T08 nicht benötigt: q = 2, 6). -/
theorem memLp_shift {f : Sp → ℝ} {q : ℝ≥0∞} (hf : MemLp f q volume)
    (hqe : q ≠ ∞) (a : Sp) :
    MemLp (fun x => f (x + a)) q volume := by
  have hAES : AEStronglyMeasurable f volume := by
    by_contra hneg
    have hinf : eLpNorm f q volume = ∞ := by simp [eLpNorm, hneg]
    have hb := hf
    simp only [MemLp] at hb
    rw [hinf] at hb
    exact absurd hb (lt_irrefl (∞ : ℝ≥0∞))
  have hAESg : AEStronglyMeasurable (fun x => f (x + a)) volume :=
    hAES.comp_measurePreserving (measurePreserving_add_right volume a)
  have key : eLpNorm (fun x => f (x + a)) q volume = eLpNorm f q volume := by
    simp only [eLpNorm]
    rw [ite_eq_left hAESg, ite_eq_left hAES]
    by_cases hq0 : q = 0
    · rw [ite_eq_left hq0, ite_eq_left hq0]
    · rw [ite_eq_right hq0, ite_eq_right hq0, ite_eq_right hqe, ite_eq_right hqe,
        eLpNormShift f q.toReal a hAES]
  exact lt_of_eq_of_lt key hf

/-- Anwendung: L²-Komponenten (Materie) bleiben unter Translation in L². -/
theorem memLp2_shift {f : Sp → ℝ} (hf : MemLp f 2 volume) (a : Sp) :
    MemLp (fun x => f (x + a)) 2 volume :=
  memLp_shift hf (by simp) a

/-- Anwendung: L⁶-Komponenten (Feld) bleiben unter Translation in L⁶. -/
theorem memLp6_shift {f : Sp → ℝ} (hf : MemLp f 6 volume) (a : Sp) :
    MemLp (fun x => f (x + a)) 6 volume :=
  memLp_shift hf (by simp) a

end T08.V06

#print axioms T08.V06.eventually_add_right
#print axioms T08.V06.ae_shift_eq
#print axioms T08.V06.measurable_enorm_pow
#print axioms T08.V06.eLpNormShift
#print axioms T08.V06.memLp_shift
#print axioms T08.V06.memLp2_shift
#print axioms T08.V06.memLp6_shift
