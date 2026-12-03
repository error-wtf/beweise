# Finite prime depletion of the Möbius low-frequency producer

Scope: exact arithmetic and norm estimates for any fixed finite set P of primes; no estimate uniform in P is assumed. The low-frequency producer remains open. This is separate from changing the physical Fourier cutoff or removing a finite number of zeros.

## PDE-01 — Removing finite Euler factors is a bounded invertible operation here

Let S(x)=Σ_{1≤n≤x}μ(n)/n for real x>0, zero for x<1. Set Q=∏_{p∈P}p and U_Q(x)=Σ_{n≤x,(n,Q)=1}μ(n)/n. For p prime let (D_p f)(x)=f(x/p)/p. If p does not divide Q, split a squarefree integer coprime to Q into numbers not divisible by p and numbers pm with p not dividing m. Since μ(pm)=−μ(m) in the latter case, exactly

    U_Q=(1−D_p)U_(Qp),
    S=∏_{p∈P}(1−D_p)U_Q,
    U_Q(x)=Σ_{d≤x, every prime of d in P} S(x/d)/d.

The inverse follows by telescoping in each D_p: f(x/p^j)=0 at sufficiently large j, and dilations commute. Independently, the inverse's coefficient of 1/n is Σ_{d|n, d P-smooth} μ(n/d). Factor this divisor sum locally: if p∈P divides n with exponent a≥1, the terms with p-adic exponent of n/d zero and one cancel, and all other terms have μ factor zero. If n is coprime to Q, only d=1 contributes. This proves the identity pointwise, including at the integers; it does not depend on analytically continuing a Dirichlet series. The inverse needs *all powers* of removed primes, not just their squarefree products.

For ε≥0 use

    N_ε(f)=sup_{X>0} X^(−ε/2) (∫_X^(2X) |f(x)|² dx)^(1/2),
    α=(1+ε)/2.

The supremum over all positive real starts is equivalent to dyadic starts for these functions: below 1 the functions vanish, and cover [X,2X] by at most two dyadic intervals with left endpoints between X/2 and 2X. Changing variables precisely gives N_ε(D_p f)=p^(-α) N_ε(f). On functions supported in [1,∞) it follows by triangle (or the finite sum on each physical interval and the geometric majorant) that

    N_ε(S) ≤ ∏_{p∈P}(1+p^(−α)) N_ε(U_Q),
    N_ε(U_Q) ≤ ∏_{p∈P}(1−p^(−α))^(-1) N_ε(S).

The inequalities are intended for finite norms on the right, and then imply finiteness on the left. For each fixed Q the critical family of subpower budgets is equivalent for S and U_Q. Thus sieving out any fixed list of primes, even with arbitrary exponents eliminated exactly, cannot convert a proven bound in one sector into something weaker than the known direct consumer unless the bound is itself weaker.

## PDE-02 — The generic inverse constant is sharp, not evidence about µ

Take f_ε(x)=1_(x≥1) x^((ε−1)/2). On any interval with X≥1 its normalized L² value equals C_ε>0 with C_ε²=∫_1^2 u^(ε−1)du; at X<1 the missing part only lowers this value. The inverse filter gives

    [(∏_{p∈P}(1−D_p)^(-1)) f_ε](x) = f_ε(x) Σ_{d≤x, P-smooth} d^(−α).

The multiplier on [X,2X] lies between its value at X and the full convergent product; as X→∞ these bounds converge to the same constant. Hence the generic inverse norm is exactly ∏(1−p^(−α))^(-1) in this norm. For 0≤ε≤1 these constants are unbounded as P runs through primes up to a growing cutoff: p^(−α)≥1/p and Euler's prime harmonic series diverges. This does not say the bound is sharp for the actual Möbius prefixes. It rules out claiming a uniform inverse estimate from dilation and geometric summation alone, and identifies the additional arithmetic requirement for growing multiplicative frequency groups.

## Scope and next test

Combining this with MOEBIUS_BLOCK_ENERGY.md localizes the low budget to controlled fluctuations plus signed coarse block centers. Finite prime depletion leaves the actual critical norm equivalent. The useful next target is cancellation *between* growing multiplicative groups in the coarse levels, or a separately justified signed Hankel estimate. Neither is supplied here; no claim about RH, a uniform-in-Q Möbius estimate or a new proof of Euler's prime harmonic divergence. This proof uses neither fitting nor asymptotic inference from the exact rational controls.
