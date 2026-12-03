# RH-ARITHMETIC-FREQUENCY-LOCALIZATION

Scope: real X≥2, integer N≥1, B>0, real |a_n|≤1 unless the genuine Möbius weights are specified. The arithmetic low-frequency producer and RH remain OPEN. This track does not transfer a bound to a shifted Mellin coefficient, ALP-05, or a full causal box budget.

## 1. Reduced frequencies and an unsigned envelope

On the common period lcm(1,…,N), the n-th centered sawtooth has nonzero coefficients −1/(2πih) at h/n, h nonzero. Its integration-by-parts coefficient calculation is given in LOCAL_ARITHMETIC_LARGE_SIEVE §3. Every reduced a/q, q≥1, a≠0, gcd(|a|,q)=1, is represented exactly by h=aℓ, n=qℓ. For a finite block I of denominators its coefficient is

    c_I(a/q) = −(2πia)⁻¹ Σ_{qℓ∈I} a_{qℓ}/ℓ.

For Möbius weights μ(qℓ)=μ(q)μ(ℓ) if gcd(q,ℓ)=1 and is zero otherwise, because qℓ then has a squared prime factor. This is also zero for all ℓ if q is not squarefree. For N/2<q≤N the inner sum is just μ(q); thus grouping coincident frequencies does not by itself address near-coincident different frequencies in that range.

Define H(a/q)=(2π|a|)⁻¹ Σ_{ℓ≤N/q}|a_{qℓ}|/ℓ. For one level of pairwise disjoint blocks the sum of their individual unsigned envelopes is ≤H. Hence Σ_I|c_I(a/q)|² ≤ H(a/q)². **It would be false with |c_{[1,N]}|² on the right**: take weights a_1=1/2, a_2=−1 at frequency 1, and singleton blocks. The actual signed coefficients cancel globally and both singletons have positive energy. This is why the envelope must precede the square; it is not an assumption of arithmetic orthogonality.

## 2. Fixed and moving high-frequency budget

Use the projection onto |a/q|≥B, deleting from each sawtooth a finite series |h/n|<B. For y>0, Σ_{|a|≥y,a≠0} a⁻² ≤ C/y: for y≤1 use the full convergent sum and for y>1 use the first term plus an integral. Dropping the coprimality restriction for this positive majorant yields

    Σ_{|ν|≥B} H(ν)² ≪ B⁻¹ Σ_{q≤N} (1+log(N/q))²/q ≪ B⁻¹ log³(2N).

For the last bound factor out (1+log N)² and use the harmonic sum; no optimization of log powers needed. The Gaussian Gram estimate in the preceding track applies to *any* subset of reduced frequencies, since cross multiplication still gives gap ≥N⁻². Apply first to simultaneous finite |ν| truncations. The high remainder converges in common-period L², hence also on the particular bounded integration interval; phase samples at integer jump points are immaterial. The fixed high-prefix bound is therefore (X+N²) times its squared coefficient mass. All constants are independent of B, X, N and the chosen weights.

Pad N to the next power of two by zero coefficients; keep N as the actual denominator upper bound for the spacing. The dyadic tree has L=1+ceil(log₂N) levels. Each prefix (including zero and the full prefix) has a decomposition into at most L canonical disjoint blocks. At almost every x simultaneously all block projections have their a.e. values, as there are finitely many blocks. Consequently

    max_{0≤m≤N}|Σ_{n≤m} a_n r_{n,B}^high(x)|² ≤ L Σ_{all blocks I}|P_B^high R_I(x)|².

Integrate. For each dyadic level, sum the Gaussian bound for its blocks and use Σ_I |c_I(ν)|² ≤ H(ν)² before summing ν. This proves an unweighted bound C (X+N²) B⁻¹ log⁵(2N) for the *maximum over all prefixes*. After division by X² and N=⌊2X⌋, the moving prefix ⌊x⌋ is bounded by the same weighted maximum. For B=e^(−√log X), exp(√log X)log⁵(2X)=O_ε(X^ε) follows after taking logarithms. This is an upper bound on the high component, not on its arithmetic complement.

The exact low residual of the dyadic Möbius problem is M(x)/2 + Σ_{n≤x} μ(n) r_{n,B}^low(x), plus the isolated divisor constant 1. The proof of the high estimate uses only bounded coefficients; it does not estimate this residual using the actual μ. The real-valued finite envelope and finite prefix Cauchy–Schwarz ingredients are kernel-checked in LEAN/ArithmeticFrequencyCore.lean; the rest of the Fourier and dyadic tree argument is analytical. The same inequalities for real block values suffice for the physical-space maximum, because the projections are symmetric in ±ν with real weights. The complex coefficient estimate is analytic via |c_I|.

## 3. Adversarial obstruction even with exactly zero mean

Take X a positive multiple of 16. Put +1 on 3X/4 < n ≤ 7X/8 and −1 on 7X/8 < n ≤ X, zero elsewhere. The cumulative mean term is zero throughout [X,2X]. For x∈[X,9X/8], all these n satisfy floor(x/n)=1. Pair n in the first block with n+X/8 in the second. Then 1/n−1/(n+X/8)≥1/(8X), because the two denominators are ≤X. Thus the raw signed sawtooth sum divided by x is at least (X/8)/(8X)=1/64 on an interval of measure X/8. Its weighted squared energy is Ω(X). At B=e^(−√log X) the high weighted norm is O_ε(X^ε) (rename ε after taking square roots); the triangle inequality forces the low weighted norm to be Ω(√X) for large X. Therefore an arbitrary-sign low-budget extension is false even when *the whole mean term vanishes*. No claim about the actual Möbius weights follows from these weights. The exact quotient structure was used, not lost, in the obstruction.

A different legitimate grouping for actual μ is μ(2m)=−μ(m) for odd m and zero for even m, giving Σ_{n≤x}μ(n)F(n)=Σ_{m odd,m≤x}μ(m)(F(m)−1_{2m≤x}F(2m)), with any F evaluated at the same x. The unpaired m>x/2 terms are still proportional in range to x. Pairing is an identity, not a cancellation estimate across the unpaired terms. The author-independent low-frequency bound remains missing; the obstruction excludes positional/zero-mean arguments alone.

## 4. Transfer to actual integrated Laguerre–Chebyshev–Hankel entries

Use the genuine factorial identity ψ(x)=Σ_{n≤x}μ(n)log(⌊x/n⌋!) and the exact centered expansion of the factorial in LOCAL_ARITHMETIC_LARGE_SIEVE §5. Its centered component is −Σ_{n≤x} μ(n)log(x/n)r_n(x). At a given dyadic block [X,2X], choose B fixed on that block and replace r_n by its high part only. With A(t,x)=Σ_{n≤t} μ(n)r_{n,B}^high(x), that component equals −∫₁ˣ A(t,x)dt/t by a finite interchange. Thus its absolute value is at most log(2X) times the prefix maximum, and its weighted L² norm is O(B^(-1/2)log^(7/2)(2X)). This argument controls signs across denominators before any magnitude bound. Leave all smooth factorial terms, the full factorial O(1/y) remainder for n of size x, and low-frequency terms in the residual. In particular no unjustified application of a small-denominator O(1/y) summation to all n is required.

For the actual integrated Laguerre kernel K_j(log x) the existing uniform bound is ≤2√x. Cauchy–Schwarz with dx/x gives |∫_I H_X(x)K_j(log x)dx/x²| ≤2√log(2) ||H_X/x||₂ for each measurable subblock I⊂[X,2X]. This is the actual signed integrated Chebyshev entry; an arbitrary Fourier weight is not substituted for K_j.

**Cutoff distinction:** B=e^(−√log X) meets the requested dyadic X^ε budget, but on log X≤A k² the above estimate only gives exp(O(k)), which does not suffice to excise a hypothetical arbitrary R^k with R>1 close to one. Choose instead B=1/log(2X) for the Hankel application. Then each block costs O(log⁴(2X)); the window log x≤A k² intersects O_A((k+1)²) blocks, for a total O_A((k+1)^10) per entry, uniform in Laguerre order. The high-frequency excision holds for this cutoff for all denominators, including the moving cutoff and portions of dyadic blocks. Given the earlier *hypothetical* exterior-mode leading term with fixed rank r and modulus R>1, subtracting this matrix changes the determinant by O((k+1)^10 R^((r−1)k)), by multilinearity. It cannot remove the leading term. A polynomial inverse-log cutoff leaves more in the low remainder than the originally suggested cutoff when X is large; no transfer for the smaller cutoff is claimed by this argument. None of this is an upper bound for the residual or a no-zero theorem.
