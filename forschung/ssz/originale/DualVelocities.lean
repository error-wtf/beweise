import Mathlib

/-!
D049, S. 1–3 und 6. Positive Beträge, Außenraum und explizite Matching-Prämisse.
Die Zusammenfassung vergleicht die Wurzeln, §2.3 deren Kehrwerte.
-/
noncomputable section
namespace SSZ.D049

def escape (c rs r : ℝ) : ℝ := c * Real.sqrt (rs / r)

def fall (c rs r : ℝ) : ℝ := c * Real.sqrt (r / rs)

def gammaS (c v : ℝ) : ℝ := 1 / Real.sqrt (1 - (c / v)^2)

def gammaGR (rs r : ℝ) : ℝ := 1 / Real.sqrt (1 - rs / r)

variable {c rs r v : ℝ}

/-- D049 §2.1 expressed directly in G, M and r. -/
theorem newton_escape {G M : ℝ} (hc : 0 < c) (hG : 0 < G) (hM : 0 < M) (hr : 0 < r) :
    Real.sqrt (2*G*M/r) = escape c (2*G*M/c^2) r := by
  unfold escape
  apply (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  field_simp

theorem fall_gt (hc : 0 < c) (hs : 0 < rs) (hr : rs < r) :
    c < fall c rs r := by
  have h : 1 < Real.sqrt (r / rs) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) ((one_lt_div hs).mpr hr)
  exact lt_mul_of_one_lt_right hc h

/-- D049 C010, C017, C033. The algebraic identity also holds for positive r below rs. -/
theorem product (hs : 0 < rs) (hr : 0 < r) (c : ℝ) :
    escape c rs r * fall c rs r = c^2 := by
  have h : Real.sqrt (rs/r) * Real.sqrt (r/rs) = 1 := by
    rw [← Real.sqrt_mul (by positivity), show rs/r * (r/rs) = 1 by field_simp, Real.sqrt_one]
  unfold escape fall
  rw [mul_mul_mul_comm, h, mul_one, sq]

/-- D049 C016. The equality of the roots alone determines the positive speed. -/
theorem of_roots (hc : 0 < c) (hs : 0 < rs) (hr : rs < r) (hv : 0 < v)
    (h : Real.sqrt (1 - (c/v)^2) = Real.sqrt (1 - rs/r)) :
    v = fall c rs r := by
  have hp := hs.trans hr
  have hb : 0 < 1 - rs/r := sub_pos.mpr ((div_lt_one hp).mpr hr)
  have ha : 0 < 1 - (c/v)^2 := Real.sqrt_pos.mp (h.symm ▸ Real.sqrt_pos.mpr hb)
  have he := congrArg (fun z : ℝ => z^2) h
  rw [Real.sq_sqrt ha.le, Real.sq_sqrt hb.le] at he
  have hd : (c/v)^2 = rs/r := by linarith
  have hi : (v/c)^2 = r/rs := by
    rw [← inv_div, inv_pow, hd, inv_div]
  have hvv : v/c = Real.sqrt (r/rs) := by
    rw [← hi, Real.sqrt_sq (by positivity)]
  exact (div_eq_iff hc.ne').mp hvv |>.trans (mul_comm _ _)

/-- D049 C016. Both implications, without presupposing v > c. -/
theorem matching_iff (hc : 0 < c) (hs : 0 < rs) (hr : rs < r) (hv : 0 < v) :
    gammaS c v = gammaGR rs r ↔ v = fall c rs r := by
  unfold gammaS gammaGR
  rw [one_div, one_div, inv_inj]
  refine ⟨of_roots hc hs hr hv, ?_⟩
  rintro rfl
  have hp := hs.trans hr
  have hh : (fall c rs r / c)^2 = r/rs := by
    unfold fall
    rw [mul_div_cancel_left₀ _ hc.ne', Real.sq_sqrt (by positivity)]
  rw [← inv_div, inv_pow, hh, inv_div]

/-- D049 §2.3. Existence and uniqueness establish non-vacuity for every exterior radius. -/
theorem unique_match (hc : 0 < c) (hs : 0 < rs) (hr : rs < r) :
    ∃! v, c < v ∧ gammaS c v = gammaGR rs r := by
  have h := fall_gt hc hs hr
  refine ⟨fall c rs r, ⟨h, (matching_iff hc hs hr (hc.trans h)).mpr rfl⟩, ?_⟩
  exact fun v hv => (matching_iff hc hs hr (hc.trans hv.1)).mp hv.2

/-- D049 C001, C010, C016, C017, C033. Exterior matching implies both duality formulas. -/
theorem matched_duality (hc : 0 < c) (hs : 0 < rs) (hr : rs < r) (hv : 0 < v)
    (h : gammaS c v = gammaGR rs r) :
    v / c = Real.sqrt (r / rs) ∧ c < v ∧
    escape c rs r / c * (v / c) = 1 ∧ escape c rs r * v = c^2 := by
  rw [(matching_iff hc hs hr hv).mp h]
  have hd := product hs (hs.trans hr) c
  refine ⟨?_, fall_gt hc hs hr, ?_, hd⟩
  · exact mul_div_cancel_left₀ _ hc.ne'
  · rw [div_mul_div_comm, hd, ← sq, div_self (by positivity)]

/-- D049 C001. The positive half-powers printed in the abstract give the same product. -/
theorem abstract_duality (hc : 0 < c) (hs : 0 < rs) (hr : rs < r) (hv : 0 < v)
    (h : Real.sqrt (1 - (c/v)^2) = Real.sqrt (1 - rs/r)) :
    escape c rs r * v = c^2 := by
  rw [of_roots hc hs hr hv h, product hs (hs.trans hr)]

/-- D049 C010 and C033. The unnormalised product under the redshift matching. -/
theorem product_of_matching (hc : 0 < c) (hs : 0 < rs) (hr : rs < r) (hv : 0 < v)
    (h : gammaS c v = gammaGR rs r) : escape c rs r * v = c^2 :=
  (matched_duality hc hs hr hv h).2.2.2

/-- D049 C016. The ratio and strict inequality derived from the matching. -/
theorem fall_ratio_of_matching (hc : 0 < c) (hs : 0 < rs) (hr : rs < r) (hv : 0 < v)
    (h : gammaS c v = gammaGR rs r) : v / c = Real.sqrt (r / rs) ∧ c < v := by
  obtain ⟨eq, gt, _⟩ := matched_duality hc hs hr hv h
  exact ⟨eq, gt⟩

/-- D049 C017. Both forms of the duality relation in §2.3. -/
theorem duality_of_matching (hc : 0 < c) (hs : 0 < rs) (hr : rs < r) (hv : 0 < v)
    (h : gammaS c v = gammaGR rs r) :
    escape c rs r / c * (v / c) = 1 ∧ escape c rs r * v = c^2 :=
  (matched_duality hc hs hr hv h).2.2

end SSZ.D049
#print axioms SSZ.D049.newton_escape
#print axioms SSZ.D049.fall_gt
#print axioms SSZ.D049.product
#print axioms SSZ.D049.of_roots
#print axioms SSZ.D049.matching_iff
#print axioms SSZ.D049.unique_match
#print axioms SSZ.D049.matched_duality
#print axioms SSZ.D049.abstract_duality
#print axioms SSZ.D049.product_of_matching
#print axioms SSZ.D049.fall_ratio_of_matching
#print axioms SSZ.D049.duality_of_matching
