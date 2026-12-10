import Mathlib
open ArithmeticFunction
open scoped ArithmeticFunction.Moebius
namespace PrimeCoefficient
/-- Integer coefficient before division by the product. -/
noncomputable def coeff (d r s : ℕ) : ℤ :=
  if r.Coprime s ∧ d.Coprime r ∧ d.Coprime s then μ r * μ s else 0
private theorem swap (d r s : ℕ) : coeff d r s = coeff d s r := by
  simp [coeff,(Nat.coprime_comm : r.Coprime s ↔ s.Coprime r),and_comm,and_assoc,mul_comm]
private theorem leftTerm {p d : ℕ} (hp : p.Prime) (hd : ¬p ∣ d) (r s : ℕ) :
    coeff d (p*r) s = - coeff (d*p) r s := by
  have _hd' := (hp.coprime_iff_not_dvd.mpr hd).symm
  by_cases hr : p ∣ r
  · have hm : μ (p*r) = 0 := moebius_eq_zero_of_not_squarefree (fun h =>
      Nat.squarefree_iff_prime_squarefree.mp h p hp (mul_dvd_mul_left p hr))
    simp [coeff,Nat.coprime_mul_iff_left,Nat.coprime_mul_iff_right,hp.coprime_iff_not_dvd,hm,hr]
  · have hm : μ (p*r) = -μ r := by
      rw [isMultiplicative_moebius.2 (hp.coprime_iff_not_dvd.mpr hr),moebius_apply_prime hp]; ring
    simp [coeff,Nat.coprime_mul_iff_left,Nat.coprime_mul_iff_right,hp.coprime_iff_not_dvd,hr,hm]; split_ifs <;> simp_all

theorem deletePrime {p d : ℕ} (hp : p.Prime) (hd : ¬p ∣ d) (r s : ℕ) :
    coeff d r s = coeff (d*p) r s - (if p ∣ r then coeff (d*p) (r/p) s else 0)
      - (if p ∣ s then coeff (d*p) r (s/p) else 0) := by
  by_cases hr : p ∣ r
  · obtain ⟨k,rfl⟩ := hr
    have no : ∀ t, coeff (d*p) (p*k) t = 0 := by
      intro t; simp [coeff,Nat.coprime_mul_iff_left,hp.coprime_iff_not_dvd]
    simp [no,hp.pos,leftTerm hp hd]
  · by_cases hs : p ∣ s
    · obtain ⟨k,rfl⟩ := hs
      have no : coeff (d*p) r (p*k) = 0 := by simp [coeff,Nat.coprime_mul_iff_left,hp.coprime_iff_not_dvd]
      simp [hr,no,hp.pos,swap d r (p*k),leftTerm hp hd,swap (d*p) k r]
    · simp [coeff,hr,hs,Nat.coprime_mul_iff_left,hp.coprime_iff_not_dvd]
theorem gcdCoefficient {a b : ℕ} (ha : 0 < a) : μ a * μ b = μ (a.gcd b)^2 *
    coeff (a.gcd b) (a/(a.gcd b)) (b/(a.gcd b)) := by
  let d := a.gcd b
  let r := a/d
  let s := b/d
  have hr : d*r=a := Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)
  have hs : d*s=b := Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)
  have hrs : r.Coprime s := Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left b ha)
  change μ a * μ b = μ d ^2 * coeff d r s
  calc μ a * μ b = μ (d*r) * μ (d*s) := by rw [hr,hs]
       _ = _ := ?_
  by_cases u : d.Coprime r
  · by_cases v : d.Coprime s
    · have h : coeff d r s = μ r * μ s := ite_eq_left ⟨hrs,u,v⟩
      rw [h,isMultiplicative_moebius.2 u,isMultiplicative_moebius.2 v]; ring
    · simp [coeff,v,moebius_eq_zero_of_not_squarefree (fun h => v (Nat.coprime_of_squarefree_mul h))]
  · simp [coeff,u,moebius_eq_zero_of_not_squarefree (fun h => u (Nat.coprime_of_squarefree_mul h))]
end PrimeCoefficient
#print axioms PrimeCoefficient.deletePrime
#print axioms PrimeCoefficient.gcdCoefficient
