# RH-FACTORIAL-KERNEL-INVERSE-STABILITY

Status: RH OPEN. This track uses the fractional-part formula and ordinary Laguerre polynomials, not the Theta-Lift construction. Existing Xi normalization and the classical zero symmetry may be reused at the consumer. The external Alpöge reconstruction is separate and unchanged. Establishing another equivalent condition is not producer success.

## 1. Exact pole removal and two independent source derivations

For t≥0 write x=e^t, n=⌊x⌋ and r(t)=x−n. In Re s>1, integrating the absolutely convergent Dirichlet series by summation by parts gives ζ(s)=s∫₁∞⌊x⌋x^(−1−s)dx=s/(s−1)−s∫₁∞{x} x^(−1−s)dx. The last integral is holomorphic on Re s>0 by local exponential domination after x=e^t. Hence, with the removable value F(1)=1 and R(s)=∫₀∞e^(−st)r(t)dt,

    F(s)=(s−1)ζ(s)/s² = 1/s − (1−1/s)R(s).

The Laplace transform of ∫₀ᵗr(u)du is R(s)/s by Fubini, justified by 0≤r<1 and σ=Re s>0. Thus F=Laplace(f), f=1−r+∫₀ᵗr(u)du. The exact floor count gives ∫₀ᵗ⌊e^u⌋du=∑_{m≤x}(t−log m), including an equality point with zero contribution. Therefore ∫₀ᵗr=e^t−1−nt+log(n!) and f=n(1−t)+log(n!). In particular f(0)=1 and f=1−t in the first cell 0≤t<log 2. On [log n,log(n+1)), f has slope −n and the jump at log n is +1 for n≥2.

An independent source check in Re s>1: f=∑_{m≥1}g(t−log m), g(v)=1_{v≥0}(1−v). Absolute convergence of integrated norms follows from ∑m^(−σ)·∫₀∞(1+v)e^(−σv)dv<∞. Each translate contributes m^(−s)(1/s−1/s²), yielding F again. The locally finite identity for f is kernel-checked as `cell_eq_sum`; the integral/Fubini continuation is established analytically, not yet as a Lean declaration.

## 2. Unconditional sharper arithmetic majorant; Stirling separated

Put A_n=f(log n). Then A_1=1 and A_(n+1)−A_n=1−n log(1+1/n). For x≥0, 2x/(2+x)≤log(1+x)≤x: the derivative difference for the lower bound is x²/((1+x)(2+x)²), and the upper bound follows from integrating 1/(1+x)≤1. Therefore 0≤A_(n+1)−A_n≤(1/2)log((n+1)/n), whence 1≤A_n≤1+(log n)/2. Within the cell, 0≤n(t−log n)<n log(1+1/n)≤1 and f=A_n−n(t−log n). Consequently

    0 < f(t) ≤ 1+t/2  (t≥0).

The discrete proof is verified in `LEAN/FactorialKernel.lean` (`baseline`, `kernel_bounds`). This is stronger than 0≤f≤1+t and does not use a Stirling expansion.

Second derivation of the asymptotic structure: write u=x−n∈[0,1). Real Stirling with the next-term sign and bound [5] gives log(n!)=(n+1/2)log n−n+(log(2π))/2+1/(12n)+E_n, where −1/(360n³)≤E_n≤0. Then

    f(t) = t/2 + (log(2π))/2 − u + (u²−u+1/6)/(2n) + δ_n(u),
    |δ_n(u)| ≤ n^(−2).

Indeed the exact correction to t/2+(log(2π))/2−u is u−(n+1/2)log(1+u/n)+1/(12n)+E_n. Use log(1+y)=y−y²/2+η, 0≤η≤y³/3, and retain u²/(4n²)−(n+1/2)η+E_n for δ. This is a uniform arithmetic approximation, not a phase lower bound. On a vertical line Laplace transforms of both the leading oscillation and the rest may be small; an upper bound on the rest alone cannot compare them.

## 3. Laguerre transform, exact Parseval and cutoff budgets

Set s(w)=1/2+(1+w)/(1−w), w(s)=(s−3/2)/(s+1/2), and G=F(s(w))/(1−w) on the open unit disk. For ordinary Laguerre L_k, φ_k(t)=√2 e^(−t)L_k(2t) is an orthonormal basis of L²(0,∞;dt), from the standard complete system with weight e^(−x) after x=2t. [2][3] The generating function is ∑L_k(x)w^k=(1−w)^(−1)exp[−xw/(1−w)]. [1]

Let h=f e^(−t/2). On |w|<1 the series ∑φ_k w^k converges absolutely in L², since ||φ_k||₂=1. The generating function identifies its limit (e.g. pass to an a.e.-convergent subsequence of the L² partial sums). Pairing bilinearly with the real h and dividing by √2 gives G=∑b_k w^k with b_k=∫₀∞f(t)e^(−3t/2)L_k(2t)dt. This justifies the exchange on the whole disk without an unstated pointwise absolute majorant. In particular b_0=(2/9)ζ(3/2)>0 and G(−1/3)=3/4.

Parseval gives ∑|b_k|²=(1/2)∫₀∞f²e^(−t)dt≤5/4. Replacing h by 1_{t>T}h gives the exact difference energy at any T≥0, and

    ∑|b_k−b_k^(T)|² ≤ e^(−T)(T²+6T+10)/8 ≤ e^(−T)(T²+4T+5)/2.

At T=0 equality of full and tail energies holds; the bounds are not claimed sharp. An exact antiderivative of (1+t/2)²e^(−t) is −e^(−t)(t²+6t+10)/4. All coefficient orders share the same error budget. The tail theorem controls cutoff error, not quadrature or rounding. `FactorialEnergy.lean` formalizes source integrability, source bounds and generic Hilbert-basis Parseval; construction of this concrete Laguerre basis and the L² identification of the integrals are not yet in Lean.

## 4. Inverse recursion, exact Xi bridge and formal success condition

The existing J=ξ/2 normalization gives J(s)=(s³/4)π^(−s/2)Γ(s/2)F(s). The multiplier is analytic and nonzero on Re s>1/2. Using s′=2/(1−w)² and F(s(w))=(1−w)G(w), away from genuine zeros,

    H=J′(s(w))/J(s(w))
     = 3/s(w) − (log π)/2 + ψ(s(w)/2)/2 − (1−w)/2
       + ((1−w)²/2)G′(w)/G(w).

At w=−1/3 the formula is regular, since G=3/4. No separate (8/3)(−3)^k pole coefficients have to cancel. A genuine zero still produces a log-derivative pole. In Re s>1, F′/F=1/(s−1)−2/s−∑Λ(m)m^(−s) gives the exact overlap with `JumpLog`, and the transform of ∑Λ ramps divided by s(s−1) in `MellinPrime` is the same Dirichlet sum times that factor. No Euler series is asserted to converge on the critical half-strip. Convergent inverse stability supplies the full disk hypothesis for the existing Laguerre–Pringsheim consumer without a separate one-sided estimate; no additional implication in the reverse direction needs Pringsheim.

The unique formal reciprocal coefficients satisfy d_0=1/b_0 and d_k=−b_0^(-1)∑_{j=1}^k b_j d_(k−j). This is formalized through the power-series antidiagonal in `formal_inverse_coeff`. If limsup |d_k|^(1/k)≤1, the reciprocal series converges on the disk. Its product with G is identically 1 by the Cauchy product (or the identity theorem from the germ), so G is zero-free. Conversely if G is zero-free, 1/G is holomorphic on the disk, and Cauchy estimates give the stated limsup. The removable point and classical reflection then give the equivalence with RH. `LEAN/FactorialReciprocal.lean` verifies the removable zeta normalization, Xi product, analyticity of G and RH iff an analytic reciprocal of G exists on the disk. The binding of the concrete integral coefficients to the convergent reciprocal and the explicit digamma derivative formula remain analytic steps.

A usable weighted matrix target: for each fixed 0<r<1, build triangular T_N(r) with entries b_(i−j)r^(i−j) for 0≤j≤i≤N, and zero otherwise. The producer must give C_r<∞ independent of N with ||T_N(r)^(−1)||_(2→2)≤C_r. If the reciprocal is analytic, its radial multiplier 1/G(rw) is bounded on |w|≤1 and finite compression bounds the matrices; if the finite bounds hold, their first columns give ∑|d_k|²r^(2k)≤C_r² for each r, enough for analyticity on the disk. No uniformity as r↑1 is required. The unweighted criterion r=1 is too strong: G analytically extends across the disk image of each finite-height critical-line zero, and vanishes there. Boundedness would force a uniform bound for the analytic reciprocal in the disk (bounded multiplication, by evaluation on Hardy kernels), contradicted by such a zero. This does not rule out estimates at every fixed r<1.

## 5. Competing producer mechanisms and adversarial tests

- Arithmetic exactness. Re-indexing ∑_{j≤n}∑_{m|j}Λ(m) proves log(n!)=∑_{m≤n}Λ(m)⌊n/m⌋; the double-divisor sum is kernel-checked. With D_a=∑ a(m)δ_(log m) the locally finite convolution has D_a*D_b=D_(a*b); uniqueness at each cutoff follows because log m+log n=log(mn), counting divisors. Thus f=D_1*g, D_μ*f=g. This gives an exact signed renewal equation, not an inverse contraction: ∑|μ(m)| m^(−σ) diverges for 1/2<σ≤1 (primes suffice). On Re s>1 the reciprocal is s²/(s−1)∑μ(m)m^(−s); no transfer from absolute convergence there to the unit disk. The information not yet exploited quantitatively is the correlation of integer locations, exact cell slopes and signed dilation weights.
- Hardy/Schur/Toeplitz. Unit modulus on the boundary of the Blaschke factor (a−w)/(1−aw), 0<a<1, preserves H² energy but inserts an interior zero; G=1−2w illustrates d_k=2^k. Scaling does not change zeros. A Schur/contractivity certificate alone does not reject inner factors and Gram positivity of the forward transform is not a lower bound for T_N(r). A Hardy outerness proof would have to rule out the Blaschke factor (consult the known relationship to Nyman–Beurling and boundary logarithmic formulas [6][7]); no such exclusion is derived here.
- Certified polynomial inverse. No fitting: for exact Taylor truncations P_N,Q_M of G and its formal inverse, respectively, use weighted coefficient ℓ¹ norms and Cauchy–Schwarz. On |w|≤r,

      |1−Q_M G| ≤ ||1−P_N Q_M||_{1,r}
                    + ||Q_M||_{1,r}·√(5/4) r^(N+1)/√(1−r²).

  A bound <1 certifies G≠0 and gives a reciprocal bound by division. The script `EXPERIMENTS/factorial_disk_certificate.py` uses Acb coefficient balls, including their rounding uncertainty in both weighted norms. A fixed certificate never covers r↑1. It is not circular: the polynomial Q_M is a formal coefficient inverse around w=0, not an analytic inverse presumed on the certificate disk.

  Run at r=0.99, degree 768 (for both P and Q), 2700 bits: the combined upper bound is <0.025408, and ||Q||_{1,r}<7.135. This certifies sup_{|w|≤0.99}|1/G(w)|<8 and, by Cauchy, |d_k|≤8(100/99)^k for each k. This bound is for d_k, not an improvement claim for the old a_k or c_k logarithmic coefficients. It is unconditional, finite-radius and an interval computation, not a pure arithmetic proof or a novel zero-height record. The first-13 coefficient energy is enclosed in (0.60334701349331859, 0.60334701349331860); the factorial-cell quadrature at a finite cutoff is an independent non-certified diagnostic, not what certifies this interval. See `CHECKPOINTS/FACTORIAL_KERNEL/arb-disk-attempt02.log` and `controls-final.log` in that directory.
- GAUSS and XI-SHIFT, from the existing registry, preserve many analytic features and inject zeros. For c=4 (registered Gaussian and X1) or c=1 (user Xi-shift), cosh(c(s−1/2))+cosh(c/4) vanishes exactly at 3/4+iπ/c; for Xi it multiplies J, so the added zero cannot be canceled. These controls do not reproduce the literal f or its arithmetic Euler identity. They reject positivity/symmetry-only transports, not the factorial-specific hypotheses.
- Stronger local falsifier (independent of GAUSS/XI-SHIFT). Fix any σ∈(1/2,1) and pick a nonzero nonnegative smooth χ supported in a compact subinterval of (0,log 2). The exact kernel has strict positive margins below and above its majorant there. Weight by e^(−σt). At frequency τ the transforms of χ(t)cos(τt) and χ(t)sin(τt) tend respectively to c/2 and −ic/2 as τ→∞, c=∫χe^(−σt)>0: expand into frequencies 0 and 2τ and use Riemann–Lebesgue. Also F(σ+iτ)=o(1) since f e^(−σt) is integrable. Solve the invertible real 2×2 system for two real coefficients so their modulated bump cancels F at σ+iτ. The coefficients tend to zero. Consequently f plus this perturbation satisfies both majorants and agrees with f near the origin, at every jump neighborhood and for all large t (all Stirling tail terms retained), but has an off-axis zero at every sufficiently large prescribed height if the perturbation is allowed to depend on that height. It is not a single kernel with all those zeros. The perturbation changes slopes inside the support and need not preserve the Euler-domain zero-free property or exact dilation identities. Numerical substitution for one height is a diagnostic only; the general counterexample is analytic.

  The same falsifier can preserve any prescribed finite prefix b₀,…,b_N exactly. Write p_j=e^(−3t/2)L_j(2t) for 0≤j≤N. Before taking the two transforms, subtract from each modulated bump a combination of χp_j chosen to annihilate all ∫p_i(·). The coefficient matrix [∫χp_i p_j] is positive definite because the p_j have independent polynomial parts on every open subinterval where χ>0. The uncorrected moment vectors tend to zero by Riemann–Lebesgue, so the corrections tend to zero uniformly and in weighted L¹. The transform matrix thus still tends to diag(c/2,−c/2) in real and imaginary coordinates. The final linear combination still tends uniformly to zero and preserves the exact prefix. This is not a claim that the finite prefix plus the full factorial cell identity is insufficient: the perturbation violates that identity.

First priority after this cycle: develop a quantitative lower bound for the weighted triangular inverses from the exact signed dilation correlations, or prove an all-radii family of polynomial inverse certificates with an a priori cost estimate from those correlations. Exclude all-radius claims inferred from finite prefixes, Stirling alone, energy or generic Hardy contractivity. No stability producer on the whole disk is proved.

## 6. Prior art and novelty limits

Elaissaoui's Theorem 1.1 at m=0 and §2 use fractional parts, Laguerre polynomials and the coordinate q=(1−s)/s to expand ζ(s)−s/(s−1)=E(q). [3] This yields the exact reparametrization G(w)=2(1−qE(q))/(3+w), q=−(1+3w)/(3+w), so it is strong prior art for the analytic architecture and not just a keyword match. The factorial divisor identity is classical and discussed in Bombieri's account of Chebyshev. [4] The quoted formulas do not settle the present inverse stability. The sharper majorant, localized falsifier and weighted finite inverse procedure are results of this project cycle; no publication-level priority or comparison of proof lengths is claimed. The GAUSS and XI-SHIFT controls and the Alpöge learning track retain their own scopes.

## Sources

[1] https://dlmf.nist.gov/18.12
[2] https://dlmf.nist.gov/18.3
[3] https://arxiv.org/html/2011.09691v3
[4] https://www.claymath.org/wp-content/uploads/2022/05/riemann.pdf
[5] https://dlmf.nist.gov/5.11
[6] https://arxiv.org/pdf/math/0202166
[7] https://arxiv.org/pdf/1306.0856
