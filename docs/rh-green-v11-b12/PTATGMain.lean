import PTATGProducerClosure
import QuantitativeSectorRemainder
import LargestPrimeFactorSplit
import SignedMomentGrowth
import AbsoluteMomentGrowth
namespace GreenV11.B12
theorem sector_budget {L I C E A : ℝ} (n : ℕ)
    (hp : |C+I| ≤ E) (hi : |I-A| ≤ (2+(3:ℝ)/2*(3^n-1))*L) :
    |C+A| ≤ E + (2+(3:ℝ)/2*(3^n-1))*L := by
  rw [show C+A = (C+I)-(I-A) by ring]
  exact (abs_sub _ _).trans (add_le_add hp hi)
theorem coupled_lower {S L A B : ℝ} (hb : 0 ≤ B)
    (h : (S-A)^2+(L+A)^2+2*(S-A)*(L+A) ≤ B^2) :
    -B ≤ S+L := by
  rw [← coupled S L A]
  exact deficit _ _ _ hb h
end GreenV11.B12
