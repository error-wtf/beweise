import korrektur.M1ClarksonL4

/-!
# Schwache Kompaktheit in Hilberträumen und L²-Folgenextraktion (P4-Grundlage)

1. `hilbert_bounded_seq_weak_subseq`: Jede normbeschränkte Folge in einem reellen
   Hilbertraum `E` besitzt eine schwach konvergente Teilfolge (über den separablen
   Abschluss der linearen Hülle und Sequential Banach–Alaoglu `WeakDual.isSeqCompact_closedBall`).
2. `hilbert_weak_norm_le`: Ist `x_k ⇀ x₀` schwach und `‖x_k‖ ≤ R`, so gilt `‖x₀‖ ≤ R`.
3. `hilbert_strong_of_weak_and_norm`: Schwache Konvergenz `x_k ⇀ x₀` zusammen mit
   Normkonvergenz `‖x_k‖ → ‖x₀‖` impliziert starke Konvergenz `‖x_k - x₀‖ → 0`.
4. `hilbert_tuple_bounded_seq_weak_subseq`: Gemeinsame schwach konvergente Teilfolge
   für endliche Familien `(Fin m → E)` normbeschränkter Folgen.
-/

set_option autoImplicit false
noncomputable section

namespace SSZ.M1

open Filter MeasureTheory
open scoped Topology InnerProductSpace

section HilbertWeak

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Eine Folge `x : ℕ → E` im Hilbertraum `E` mit `∀ n, ‖x n‖ ≤ R` besitzt eine
streng monotone Teilfolge `φ` und einen schwachen Grenzwert `x₀ : E` mit `‖x₀‖ ≤ R`,
sodass `⟪x (φ k), v⟫_ℝ → ⟪x₀, v⟫_ℝ` für alle `v : E`. -/
theorem hilbert_bounded_seq_weak_subseq (x : ℕ → E) {R : ℝ} (_hR : 0 ≤ R)
    (hx : ∀ n, ‖x n‖ ≤ R) :
    ∃ (φ : ℕ → ℕ) (x₀ : E), StrictMono φ ∧ ‖x₀‖ ≤ R ∧
      ∀ v : E, Tendsto (fun k => ⟪x (φ k), v⟫_ℝ) atTop (𝓝 ⟪x₀, v⟫_ℝ) := by
  let S : Submodule ℝ E := (Submodule.span ℝ (Set.range x)).topologicalClosure
  have : CompleteSpace S := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  have : TopologicalSpace.SeparableSpace S := by
    have hsep_range : TopologicalSpace.IsSeparable (Set.range x) :=
      (Set.countable_range x).isSeparable
    have hsep_span : TopologicalSpace.IsSeparable (Submodule.span ℝ (Set.range x) : Set E) :=
      hsep_range.span
    have hsep_closure : TopologicalSpace.IsSeparable (S : Set E) := hsep_span.closure
    exact hsep_closure.separableSpace
  let f : ℕ → WeakDual ℝ S := fun n =>
    StrongDual.toWeakDual (InnerProductSpace.toDual ℝ S
      ⟨x n, Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨n, rfl⟩)⟩)
  have hf_mem : ∀ n, f n ∈ WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ S) R := by
    intro n
    have hnorm : ‖WeakDual.toStrongDual (f n)‖ = ‖x n‖ := by
      change ‖InnerProductSpace.toDual ℝ S
        ⟨x n, Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨n, rfl⟩)⟩‖ = ‖x n‖
      rw [LinearIsometryEquiv.norm_map]
      rfl
    rw [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right (WeakDual.toStrongDual (f n)), hnorm]
    exact hx n
  have hcompact : IsSeqCompact
      (WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ S) R) :=
    WeakDual.isSeqCompact_closedBall (𝕜 := ℝ) (E := S) (0 : StrongDual ℝ S) R
  obtain ⟨ℓ, hℓ_mem, φ, hφ_mono, hφ_tend⟩ := hcompact hf_mem
  let x₀_sub : S := (InnerProductSpace.toDual ℝ S).symm (WeakDual.toStrongDual ℓ)
  refine ⟨φ, (x₀_sub : E), hφ_mono, ?_, ?_⟩
  · have hnorm : ‖x₀_sub‖ = ‖WeakDual.toStrongDual ℓ‖ := by
      change ‖(InnerProductSpace.toDual ℝ S).symm (WeakDual.toStrongDual ℓ)‖ = _
      exact LinearIsometryEquiv.norm_map _ _
    change ‖x₀_sub‖ ≤ R
    rw [hnorm]
    rw [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right (WeakDual.toStrongDual ℓ)] at hℓ_mem
    exact hℓ_mem
  · intro v
    let p : S := ⟨S.starProjection v, Submodule.starProjection_apply_mem S v⟩
    have hp_inner : ∀ s : S, ⟪(s : E), v⟫_ℝ = ⟪s, p⟫_ℝ := by
      intro s
      have hortho : v - (p : E) ∈ Sᗮ := Submodule.sub_starProjection_mem_orthogonal v
      have hzero : ⟪(s : E), v - (p : E)⟫_ℝ = 0 := hortho (s : E) s.2
      rw [inner_sub_right] at hzero
      linarith [show ⟪(s : E), (p : E)⟫_ℝ = ⟪s, p⟫_ℝ from rfl]
    have htend_p : Tendsto (fun k => f (φ k) p) atTop (𝓝 (ℓ p)) :=
      (WeakDual.eval_continuous p).continuousAt.tendsto.comp hφ_tend
    have h_eq : (fun k => ⟪x (φ k), v⟫_ℝ) = (fun k => f (φ k) p) := by
      ext k
      rw [hp_inner ⟨x (φ k), Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨φ k, rfl⟩)⟩]
      rfl
    have hlim_eq : ⟪(x₀_sub : E), v⟫_ℝ = ℓ p := by
      rw [hp_inner x₀_sub]
      exact InnerProductSpace.toDual_symm_apply
    rw [h_eq, hlim_eq]
    exact htend_p

omit [CompleteSpace E] in
/-- Schwache Konvergenz `x k ⇀ x₀` mit gleichmäßiger Normschranke `‖x k‖ ≤ R`
impliziert `‖x₀‖ ≤ R`. -/
theorem hilbert_weak_norm_le {x : ℕ → E} {x₀ : E} {R : ℝ} (hR : 0 ≤ R)
    (hx : ∀ k, ‖x k‖ ≤ R)
    (hweak : ∀ v : E, Tendsto (fun k => ⟪x k, v⟫_ℝ) atTop (𝓝 ⟪x₀, v⟫_ℝ)) :
    ‖x₀‖ ≤ R := by
  by_cases hx₀ : x₀ = 0
  · subst hx₀; simpa using hR
  · have hpos : 0 < ‖x₀‖ := norm_pos_iff.mpr hx₀
    have htend := hweak x₀
    have hle : ∀ k, ⟪x k, x₀⟫_ℝ ≤ R * ‖x₀‖ := fun k =>
      (real_inner_le_norm (x k) x₀).trans (mul_le_mul_of_nonneg_right (hx k) (norm_nonneg x₀))
    have hlim_le : ⟪x₀, x₀⟫_ℝ ≤ R * ‖x₀‖ :=
      le_of_tendsto htend (Eventually.of_forall hle)
    rw [real_inner_self_eq_norm_sq] at hlim_le
    nlinarith

omit [CompleteSpace E] in
/-- Im Hilbertraum folgt aus schwacher Konvergenz `x k ⇀ x₀` und Normkonvergenz
`‖x k‖ → ‖x₀‖` die starke Konvergenz `‖x k - x₀‖ → 0`. -/
theorem hilbert_strong_of_weak_and_norm {x : ℕ → E} {x₀ : E}
    (hweak : ∀ v : E, Tendsto (fun k => ⟪x k, v⟫_ℝ) atTop (𝓝 ⟪x₀, v⟫_ℝ))
    (hnorm : Tendsto (fun k => ‖x k‖) atTop (𝓝 ‖x₀‖)) :
    Tendsto (fun k => ‖x k - x₀‖) atTop (𝓝 0) := by
  have hsq : Tendsto (fun k => ‖x k - x₀‖ ^ 2) atTop (𝓝 0) := by
    have hid : (fun k => ‖x k - x₀‖ ^ 2) =
        fun k => ‖x k‖ ^ 2 - 2 * ⟪x k, x₀⟫_ℝ + ‖x₀‖ ^ 2 := by
      ext k
      rw [norm_sub_sq_real]
    rw [hid]
    have h1 : Tendsto (fun k => ‖x k‖ ^ 2) atTop (𝓝 (‖x₀‖ ^ 2)) := hnorm.pow 2
    have h2 : Tendsto (fun k => 2 * ⟪x k, x₀⟫_ℝ) atTop (𝓝 (2 * ⟪x₀, x₀⟫_ℝ)) :=
      (hweak x₀).const_mul 2
    have h3 : Tendsto (fun k => ‖x k‖ ^ 2 - 2 * ⟪x k, x₀⟫_ℝ + ‖x₀‖ ^ 2) atTop
        (𝓝 (‖x₀‖ ^ 2 - 2 * ⟪x₀, x₀⟫_ℝ + ‖x₀‖ ^ 2)) :=
      (h1.sub h2).add tendsto_const_nhds
    have hzero : ‖x₀‖ ^ 2 - 2 * ⟪x₀, x₀⟫_ℝ + ‖x₀‖ ^ 2 = 0 := by
      rw [real_inner_self_eq_norm_sq]; ring
    rwa [hzero] at h3
  have hsqrt : Tendsto (fun k => Real.sqrt (‖x k - x₀‖ ^ 2)) atTop (𝓝 (Real.sqrt 0)) :=
    Real.continuous_sqrt.continuousAt.tendsto.comp hsq
  simpa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsqrt

/-- Gemeinsame schwach konvergente Teilfolge für eine endliche Familie von Folgen
im Hilbertraum `E`. -/
theorem hilbert_tuple_bounded_seq_weak_subseq :
    ∀ (m : ℕ) (x : Fin m → ℕ → E) {R : ℝ}, 0 ≤ R → (∀ i n, ‖x i n‖ ≤ R) →
      ∃ (φ : ℕ → ℕ) (x₀ : Fin m → E), StrictMono φ ∧ (∀ i, ‖x₀ i‖ ≤ R) ∧
        ∀ i (v : E), Tendsto (fun k => ⟪x i (φ k), v⟫_ℝ) atTop (𝓝 ⟪x₀ i, v⟫_ℝ)
  | 0, _, _, _, _ => ⟨id, Fin.elim0, strictMono_id, fun i => i.elim0, fun i => i.elim0⟩
  | m + 1, x, R, hR, hx => by
    obtain ⟨φ₁, x₀_init, hφ₁, hx₀_init, hweak_init⟩ :=
      hilbert_tuple_bounded_seq_weak_subseq m (fun i n => x i.castSucc n) hR
        (fun i n => hx i.castSucc n)
    obtain ⟨φ₂, x₀_last, hφ₂, hx₀_last, hweak_last⟩ :=
      hilbert_bounded_seq_weak_subseq (fun k => x (Fin.last m) (φ₁ k)) hR
        (fun k => hx (Fin.last m) (φ₁ k))
    refine ⟨φ₁ ∘ φ₂, Fin.snoc x₀_init x₀_last, hφ₁.comp hφ₂, ?_, ?_⟩
    · intro i
      refine Fin.lastCases ?_ ?_ i
      · simpa using hx₀_last
      · intro j
        simpa using hx₀_init j
    · intro i v
      refine Fin.lastCases ?_ ?_ i
      · simpa using hweak_last v
      · intro j
        rw [Fin.snoc_castSucc]
        exact (hweak_init j v).comp hφ₂.tendsto_atTop

end HilbertWeak

end SSZ.M1

#print axioms SSZ.M1.hilbert_bounded_seq_weak_subseq
#print axioms SSZ.M1.hilbert_weak_norm_le
#print axioms SSZ.M1.hilbert_strong_of_weak_and_norm
#print axioms SSZ.M1.hilbert_tuple_bounded_seq_weak_subseq
