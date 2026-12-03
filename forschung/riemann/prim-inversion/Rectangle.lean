import PrimeCoefficient
open Finset PrimeCoefficient
namespace Rectangle
private theorem extract (p A : ℕ) (hp : 0 < p) (f : ℕ → ℝ) :
    (∑ r ∈ Icc 1 A, if p ∣ r then f r else 0) = ∑ n ∈ Icc 1 (A/p), f (p*n) := by
  rw [← sum_filter]
  apply sum_bij' (fun r _ => r/p) (fun n _ => p*n)
  · intro r hr
    obtain ⟨hr,⟨k,rfl⟩⟩ := mem_filter.mp hr
    simp only [Nat.mul_div_cancel_left _ hp,mem_Icc] at *
    exact ⟨by cases k with | zero => simp at hr | succ k => omega,
      (Nat.le_div_iff_mul_le hp).mpr (by simpa [Nat.mul_comm] using hr.2)⟩
  · intro n hn
    obtain ⟨hn₁,hn₂⟩ := mem_Icc.mp hn
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hp hn₁,by simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le hp).mp hn₂⟩,dvd_mul_right _ _⟩
  · intro r hr; exact Nat.mul_div_cancel' (mem_filter.mp hr).2
  · intro n _; exact Nat.mul_div_cancel_left n hp
  · intro r hr; rw [Nat.mul_div_cancel' (mem_filter.mp hr).2]

noncomputable def box (d A B : ℕ) (w : ℕ → ℕ → ℝ) :=
  ∑ r ∈ Icc 1 A, ∑ s ∈ Icc 1 B, (coeff d r s : ℝ)*w r s

theorem shift (p d A B : ℕ) (hp : p.Prime) (hd : ¬p ∣ d) (w : ℕ → ℕ → ℝ) :
    box d A B w = box (d*p) A B w - box (d*p) (A/p) B (fun r s => w (p*r) s)
      - box (d*p) A (B/p) (fun r s => w r (p*s)) := by
  let c := coeff (d*p)
  have split (r s : ℕ) : (coeff d r s : ℝ)*w r s = (c r s : ℝ)*w r s -
      (if p ∣ r then (c (r/p) s : ℝ)*w r s else 0) -
      (if p ∣ s then (c r (s/p) : ℝ)*w r s else 0) := by
    have H := congrArg (fun z : ℤ => (z:ℝ)) (deletePrime hp hd r s)
    dsimp [c]; split_ifs at * <;> push_cast at H <;> rw [H] <;> ring
  unfold box
  simp_rw [split, sum_sub_distrib]
  have left (r : ℕ) : (∑ s ∈ Icc 1 B, if p ∣ r then (c (r/p) s : ℝ)*w r s else 0) =
      if p ∣ r then ∑ s ∈ Icc 1 B, (c (r/p) s : ℝ)*w r s else 0 := by by_cases h : p ∣ r <;> simp [h]
  have right (r : ℕ) := extract p B hp.pos (fun s => (c r (s/p) : ℝ)*w r s)
  simp_rw [left, right, extract p A hp.pos]; simp [c,hp.pos]

theorem floorScale (A : ℝ) (p : ℕ) : ⌊A / p⌋₊=⌊A⌋₊/p := Nat.floor_div_natCast A p
end Rectangle
#print axioms Rectangle.shift
#print axioms Rectangle.floorScale
