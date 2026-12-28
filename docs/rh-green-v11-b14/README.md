# B14 · What cancellation is still needed at the critical weight?

Carmen Casu and Lino Casu · PTATG XI–XVIII working drafts, AI-assisted checks. [B13](../rh-green-v11-b13/README.md) remains open. This note gives a reformulation and a quantitative obstruction. **No unconditional RH conclusion follows.**

## Keep both cutoffs

Use a real log-window W supported on [0,L], L>0. Put Vₛ(t)=exp(−(1−s)t)W(t) for real s. Define

    F(y,N,s,x) = Σ_{n≤N, P⁺(n)≤y} μ(n) n^(−s) Vₛ(log n−x),
    E_s(N) = ∫ |F(N,N,s,x)|² dx.

Include n=1. At prime p the added squarefree integers are exactly pm with largest prime factor of m below p and m≤N/p. Thus with f=F(p⁻,N,s,x), g=F(p⁻,N/p,s,x−log p), the update is f−p^(−s)g. The energy increment integrates p^(−2s)g²−2p^(−s)fg. Omitting N/p changes the arithmetic cutoff. A prime-by-prime absolute majorant loses the sign of the cross term.

## An equivalent subpower test

For the **same W** at every weight, the two statements below are equivalent.

1. For each δ>0, sup_N E_{1/2+δ}(N) is finite.
2. For each η>0 there exists Cη independent of N such that E_{1/2}(N) ≤ Cη N^η for N≥1.

The exact finite-sum identity F(y,N,s+δ,x)=exp(−δx)F(y,N,s,x) follows termwise. Since x≤log N on the support, (1) gives (2) by choosing δ=η/2.

Conversely, fix δ>0 and 0<η<2δ. Partition the support into shells [j−L,j+1−L) for integers j≥0. There n≤exp(x+L)<exp(j+1), so both diagonal cutoffs can be reduced to M=min(N, floor(exp(j+1))). No omitted term contributes on that shell. Its tilted energy is at most

    exp(2δL−2δj) E_{1/2}(M) ≤ Cη exp(2δL+η) exp(−(2δ−η)j).

Summing gives a uniform bound Cη exp(2δL+η)/(1−exp(−(2δ−η))). In particular a **single** critical estimate O(N^η) covers only δ>η/2 via this argument. At equality the geometric majorant has ratio one. The proof uses the shell-local cutoff before bounding the energy, so the resulting constant has no hidden dependence on the final N.

## Why fixed logarithmic orders do not close this

The comparison function exp(−√x) decays faster than each fixed inverse power of x, yet exp(ax−√x) ≥ exp(ax/2) for x≥(2/a)² and a>0. Set x=log X. This example does not model Möbius correlations. It rules out a purely rate-based inference from arbitrarily many fixed log savings to a power saving without uniform control of the constants. The actual subpower test above remains unproved.

## Verification boundary

[ScaleTransfer.lean](ScaleTransfer.lean) checks the tilt factor, pointwise update of the square, conditional finite geometric bound and quantitative obstruction. Support localisation and integration are the paper argument above. [check.py](check.py) uses the derivative of the unit-integral fourfold box spline with a=log(5/4)/4. It independently rebuilds each prime cutoff, rejects the wrong sign, and compares 8- and 12-point Gauss quadrature on every interval between knots. [Results](results.txt) list N, critical energy and energy at s=5/8. These are finite floating-point checks. Run with Python 3 and NumPy.

The separate hybrid proof is not used in this argument.
