# Arithmetic Spectral Stability — Chapter 4 working proof

**Status:** independent consumer reductions; the prime-correlation inequality is OPEN. No use of Alpöge's (M), a theta lift, or an imported RH proof. This chapter is not claimed to be new in the literature. Reserve `Q_k` here for the nonnegative energy, not the signed prime sum called `Q_k` in `LAGUERRE_PRINGSHEIM.md`.

## 1. Fourier–Laguerre identity and the specified consumer

For x≥1 write R_n(x)=(x/n−1)_+, γ=Euler's constant, and

    P(x)=Σ Λ(n)R_n(x)−x log x+(1+γ)x,
    f_k(t)=1_(t≥0) P(e^t)e^(−3t/2) L_k^(−1)(2t),
    a_k(τ)=∫_R f_k(t)e^(−iτt)dt,     Q_k=∫_R |f_k(t)|²dt.

For fixed k, the Laguerre factor is polynomial and |P(e^t)|≪e^t(1+t)^2, so f_k∈L¹∩L². Plancherel with angular frequency gives ∫|a_k(τ)|²dτ=2πQ_k. The formal module uses the actual pointwise integral (not evaluation of an L² equivalence class); it identifies both transforms a.e. by testing against Schwartz functions and uses the Haar scaling τ=2πν. The L¹/L² hypotheses for the explicit prime signal are supplied analytically here.

The generating function is exp(−2tw/(1−w)) (DLMF 18.12.13). On |w|=r, the least real part of w/(1−w) is −r/(1+r), attained at −r. Cauchy's bound with r=1/5 gives |L_k^(−1)(2t)|≤5^k e^(t/3). For k≥1 split at T=12k. On [0,T], Cauchy–Schwarz bounds the integral by √(12k)√Q_k=√(12k/(2π))‖a_k‖₂. On [T,∞), use

    ∫_T^∞ (1+t)^2 e^(−t/6)dt = e^(−T/6)[6(1+T)^2+72(1+T)+432].

Thus the tail is O((1+k)^2(5/e²)^k); e²>1+2+2=5. For k=0, f_0∈L¹ suffices. Polynomial L² norms therefore imply polynomial |a_k(0)|. The existing Taylor germ of M∘s (s(w)=1/2+(1+w)/(1−w)) has those coefficients, so absolute polynomial growth gives radius ≥1 by a geometric comparison: **Pringsheim is not needed for this implication**. It remains relevant to the distinct *one-sided* track. The genuine Mellin pole at any right-half zero is not canceled by the correction terms or the change of variables, so radius ≥1 excludes it. The functional equation then gives RH.

Conversely RH implies |P(x)|≪√x. For a direct check use the classical Hadamard partial fractions (Re s>1):

    Z(s)/s = 1/(s−1) − log(2π)/s + Σ_(j≥1) 1/[2j(s+2j)] − Σ_ρ 1/[ρ(s−ρ)],

where Z=−ζ′/ζ and zeros are counted with multiplicity. Divide by s−1 and add the two Mellin corrections. Partial fractions and removability at s=1 leave precisely

    M(s) = log(2π)/s − Σ_(j≥1) 1/[2j(2j+1)(s+2j)] + Σ_ρ 1/[ρ(1−ρ)(s−ρ)].

The zero count N(T)≪T log T makes these residue weights absolutely summable. The sums are uniformly convergent near s=1 after subtracting their pole terms there, so cancellation of the simple pole is legitimate. Invert termwise in the Euler domain: the candidate from replacing (s−a)⁻¹ by x^a has absolutely convergent Mellin integral, by |x^ρ|≤x for x≥1. Uniqueness follows by Fourier injectivity on a fixed vertical line with Re s>1; both sides are continuous. Therefore

    P(x) = log(2π) − Σ_(j≥1) x^(−2j)/[2j(2j+1)] + Σ_ρ x^ρ/[ρ(1−ρ)].

On RH this is O(√x). It is only a reverse implication and does not feed into the forward consumer. For k≥1, L_k^(−1)=L_k^(0)−L_(k−1)^(0), with weighted norm squared 2; k=0 has norm squared 1. Hence Q_k≤C² for all k and Q_0≤C²/2 if |P(x)|≤C√x.

## 2. Minimized producer: no Laguerre order, no Fourier transform, no Volterra

Put B(t)=e^(−t/2)P(e^t) and E(δ)=∫_0^∞ |B(t)|²e^(−2δt)dt. For each integer j≥0 let

    W_j=∫_(2^j)^(2^(j+1)) |P(x)|² dx/x².

Then E(δ)<∞ for every δ>0 is equivalent to W_j=O_ε(2^(εj)) for every ε>0. To see the first implication, use W_j≤2^(2δ(j+1))E(δ) and take δ=ε/2. For the second, sum the cells with factor ≤2^(−2δj), choosing ε<2δ. The substantially stronger W_j=O((1+j)^B) implies E(δ)=O(δ^(−B−1)) as δ↓0; conversely a polynomial E-budget bounds each block polynomially by choosing δ=1/((j+1)log 2).

Direct consumer: M(1/2+z)=∫_0^∞ B(t)e^(−zt)dt on its initial Euler domain. On any compact subset of Re z>0 choose 0<δ<min Re z. Cauchy–Schwarz with e^(−(Re z−δ)t) and with t^m times this exponential gives absolute convergence and local holomorphy (including derivatives under the integral). Uniqueness of meromorphic continuation and the nonzero pole residue −mult(ρ)/(ρ(ρ−1)) exclude any zero Re ρ>1/2; reflect by the functional equation. In fact if such a pole has Re ρ=β, W_j cannot satisfy O(2^(ηj)) for any 0≤η<2β−1, by the same reasoning on Re s>(1+η)/2. This is an analytic implication, not a way to estimate W_j.

Connection back to Laguerre with no assumed pointwise bound: for r∈(0,1), take δ=(1−r)/(1+r). Cauchy's coefficient bound gives √Q_k≤r⁻ᵏ√E(δ). Conversely, if ∑ r^k√Q_k<∞, apply the triangle inequality to each finite sum Σ_(k≤K)(−r)^k f_k in L², then Fatou to the pointwise generating-function limit; this gives √E(δ)≤Σ r^k√Q_k. These inequalities imply equivalence of polynomial Q_k and polynomial E(δ) as δ↓0 (in one direction choose r=k/(k+1), k≥1; in the other bound the geometric sum with polynomial weights). Finiteness of all E(δ) already suffices and corresponds to limsup Q_k^(1/k)≤1. No boundary interchange at r=1; Q_0 causes no exception. The ambient transform makes the equivalence transparent; it contributes no arithmetic bound.

**Sharp endpoint control (conditional, not a producer).** The absolutely convergent formula in §1 gives under RH

    B(t) = Σ_ω [m_ω/(1/4+ω²)] e^(iωt) + O(e^(−t/2))       (t≥log 2),

where ω runs over distinct zero ordinates and m_ω denotes multiplicity. The coefficients are absolutely summable. Squaring the uniformly convergent series and using 2δ∫_0^∞exp(−2δt+i(ω−ν)t)dt = 2δ/(2δ−i(ω−ν)), bounded by 1, gives

    lim_(δ↓0) 2δ E(δ) = Σ_ω [m_ω/(1/4+ω²)]² > 0.

The remainder contributes o(1) to the normalized integral, and the sum is positive by existence of nontrivial zeros. Thus the budget E(δ)=O(1/δ) is RH-equivalent, but **E(0)<∞ would be false under RH itself**. Likewise one could aim for ∫_0^T |B|²dt=O(T), which is equivalent to E(δ)=O(1/δ) by splitting at T for one direction and integrating by parts for the other. An undamped global ℓ² sum over dyadic blocks is not a suitable producer.

## 3. Exact centered double sum (the proposed chapter's main obligation)

Set b_n=Λ(n)−1 for n≥2 and b_1=2γ−1. For N=2^j and S(x)=Σ b_n R_n(x), harmonic summation with n=floor x gives

    P(x)−S(x)=x(H_n−log x−γ)+(x−n)+2γ=O(1)   (x≥1).

The leading difference for the naive b_1=−1 would instead be 2γx+O(1). Thus replacing P by S in W_j changes the square-root norm by O(N^−1/2); the target exponent and all quantifiers are unchanged. The Gram kernel on a block is explicit. For L=max(N,m,n)≤2N, set

    K_N(m,n)=(2N−L)/(mn) − (1/m+1/n) log(2N/L) + 1/L−1/(2N),

and set K_N=0 otherwise. It is the integral over [L,2N] of (1/m−1/x)(1/n−1/x). Therefore the exact finite identity is

    G_N := Σ_(m,n≤2N) b_m b_n K_N(m,n) = ∫_N^(2N) S(x)^2 dx/x².

**Open Producer CORR:** ∀ε>0 ∃C_ε<∞ ∀j∈ℕ, G_(2^j)≤ C_ε 2^(εj). A transparent proof independent of already knowing RH is the completion gate. A bound by a fixed power of 1+j is a possible stronger gate, not required. This is one scale parameter and one explicit arithmetic quadratic form, not a family of highly oscillatory Laguerre tests. RH implies even G_N=O(1) by §1. The O(1) correction above must not be used by subtracting two separately uncontrolled order-N terms in G_N.

## 4. Independent producer attempts and adversarial checks

1. **Arithmetic Gram/operator:** K_N is symmetric PSD and has nonnegative entries. Neither fact bounds b^T K_N b from above at the critical scale. The positive diagonal alone is Ω(N), already from n=2 since b_2=log 2−1≠0 and K_N(2,2)/N→1/4. Taking absolute values before the off-diagonal cancellation fails. Even zero inverse-moment and positivity of the original weights do not give a small Gram direction (next control). By Abel summation and the classical PNT error ψ(u)−u=O(u exp(−c√log u)), P(x)=−x∫_x^∞(ψ(u)−u)u⁻²du: the constant ∫_1^∞(ψ(u)−u)u⁻²du=−1−γ follows from the Laurent expansion of Z(s)/s and dominated convergence at s=1. This gives G_N≪N exp(−c′√log N), not O_ε(N^ε) via this bound for fixed ε<1. **Required new fact:** quantitative suppression of the signed direction; rank, PSD or entrywise sieve upper bounds alone are not it.

2. **Additive correlations/sieve:** regroup the finite sum by h=n−m. This asks for one *weighted, centered aggregate* over h up to order N with historical terms also present. Qualitative fixed-shift main terms—even if available for every individually fixed h—do not suffice. Test with 0<c<1/2, ω>0, Z(s)=−ζ′(s)/ζ(s),

       d_n=Λ(n)n^(−c) cos(ω log n)−D·1_(n=2),
       D=2Σ_(n≥2)Λ(n)n^(−1−c)cos(ω log n),   Λ̃=Λ+εd.

   The series defining D is absolutely convergent. Take ε>0 sufficiently small, in particular ε<1, so Λ̃≥0, with precisely the same support. ∑ d_n/n=0, so no artificial linear correction is introduced. Termwise bounds using Λ(n)≤log n give ∑_(n≤X)|Λ̃(n)Λ̃(n+h)−Λ(n)Λ(n+h)|≪_h X^(1−c)(1+log X)^2=o(X) for each fixed h (including h=0). Ordinary PNT-quality bounds survive the perturbation. But the new Dirichlet series equals Z(s)+ε[½Z(s+c+iω)+½Z(s+c−iω)−D2^(−s)]. At ρ=1−c+iω the pole from one shifted term has residue ε/2; the other is regular because ζ has no zero at 1+2iω. The original residue is either 0 or a negative integer; it cannot cancel ε/2. The same ramp Mellin calculation with the same correction therefore gives a genuine right-half pole. **Falsifies the proposed inference from qualitative hypotheses**, even with exact support and inverse-moment centering. The perturbation deliberately does not preserve the exact Euler-product weights; it says nothing against genuinely uniform weighted estimates with a strong error or against CORR for the true Λ.

   **Short-interval test of the same model:** for x∈[X,2X], 1≤h≤X^θ and X≥3, |Σ_(x<n≤x+h)d_n|≪h X^(−c)log X, uniformly. The integrated square of this alteration is O(h² X^(1−2c)log² X). For any prescribed θ<1 choose θ/2<c<1/2; then the alteration is O(h X log² X), even o(h X) for fixed θ<2c. By the L² triangle inequality any hypothetical variance estimate O(h X log^B X), B≥0, limited to that range for the original weights survives the perturbation. Yet the same right-half pole remains. This identifies a missing absolute/cross-window constraint; restricted local variance plus qualitative correlation data alone do not rule out a slowly accumulating bias. It does not show such a variance estimate unconditionally for Λ, and it does not rule out a proof using exact Euler multiplicativity or genuinely global correlations.

3. **Signed smoothing/Landau:** a one-sided subexponential bound on the actual Taylor coefficients still gives the smaller *sign information* obligation of `LAGUERRE_PRINGSHEIM.md` §3. Independently, the same Landau mechanism applies to a one-sided bound on P(x) at every x with exponent 1/2+ε: compensate with a positive exponential in t, and use regularity on the real axis (pole at s=1 removed, no real ζ-zero in (0,1)). No quadratic estimate is needed for either implication. A one-sided pointwise bound does not transfer by a sign-changing Laguerre weight by order preservation. The two routes share the Mellin pole, not a producer. See Suzuki, *On variants of Chebyshev’s conjecture*, arXiv:2411.07436v3, for related Riesz/one-sided criteria; do not claim priority for this class of reductions.

4. **Gitterfreie Verstärkung/Alpöge comparison:** Rubinstein's shortened outline v1.5.7, Steps 5–14, uses inert-prime divisibility of CM theta derivatives, Gaussian/period normalization, rank near equality and product formula/Euler-system denominators, with m≈√x lifts. These are already in its ordinary ζ lane; simply removing the Dirichlet extension (Step 15) does not remove them. Step 15 handles general Dirichlet L-functions. Positivity or Cauchy–Binet cannot replace those quantitative inputs on its own. CORR avoids all of them at the consumer level, transferring the entire burden to an independent signed correlation mechanism. A short *reduction* is not a shorter proof.

## Sources and scope

- Fourier convention: Mathlib `Analysis/Fourier/FourierTransform.lean` (`fourier_real_eq_integral_exp_smul`) and `Analysis/Fourier/LpSpace.lean`. Laguerre generating function and normalization: https://dlmf.nist.gov/18.12.E13, https://dlmf.nist.gov/18.3, https://dlmf.nist.gov/18.9.
- Standard input for the reverse implication: Hadamard log-derivative partial fractions in *Sketch of the Riemann–von Mangoldt explicit formula*, §1, “In sum so far,” https://people.reed.edu/~jerry/361/lectures/rvm.pdf, plus the classical Riemann–von Mangoldt zero count. The kernel run here does not formalize this reverse implication or the endpoint asymptotic. Related distinct one-sided criteria: Suzuki arXiv:2411.07436v3.
- Compact benchmark (25 Nov 2026; about 76,000 lines by the repository, versus the 20 Nov archive): https://github.com/lsernau/grh-lean, source commit `72fead102f663d5c7a407964a13dc0cf9d977207`. Independent verification record: https://mrubinst.github.io/grh-lean-compact-check/ (794/794 compile and replay, multiple kernel checks). Human-readable outline: https://math.uwaterloo.ca/~mrubinst/alpoge_claude_grh/rh-outline.pdf (direct PDF: v1.5.7, 29 Nov, 49 pages, SHA-256 `b12aadc904568f7d8c15f68b5b9d1d4a944c411eb4cd947cf031b2088802ca14`; outline, not the full A/B/C proofs).
