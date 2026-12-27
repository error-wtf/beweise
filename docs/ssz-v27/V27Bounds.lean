import V27Targets
namespace SSZPaper.Korrektur.Analytic
theorem explicit_gap (p : Parameters) {Q : ℝ} (h : 0 < Q) :
    0 < min (p.ell/(288*Real.sqrt 3*p.G)) (mstar p*Q/4) ∧
    ∃ e, min (p.ell/(288*Real.sqrt 3*p.G)) (mstar p*Q/4) ≤ e ∧
        SSZPaper.InfimumWitness (quarticFunctional p Q) e :=
  SSZ.M1.quartic_infimum_explicit p h

theorem binding (p : Parameters) (Q cap : ℝ) (hq : 0 < Q) (hc : 0 < cap) :
    (∃ e, SSZPaper.InfimumWitness (quarticFunctional p Q) e ∧ 0 < e ∧ e < p.m*Q) ∧
    ∃ u : CapDomain p cap, capFunctional p cap Q u < p.m * Q :=
  ⟨SSZ.M1.quartic_strict_binding p hq, SSZ.M1.cap_strict_binding p cap hc Q hq⟩
end SSZPaper.Korrektur.Analytic
