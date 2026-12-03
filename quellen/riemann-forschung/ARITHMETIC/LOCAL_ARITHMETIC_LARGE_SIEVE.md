# Small denominators in the genuine Chebyshev window; large-denominator obstruction

Tracks: RH-LOCAL-ARITHMETIC-LARGE-SIEVE, RH-DYADIC-ARITHMETIC-CORRELATION, RH-FACTORIAL-MOBIUS-DUALITY. Scope: X≥1, N a positive integer unless specified. Constants below are absolute except for the window parameter A. No RH, fitting, numerical-zero input or external RH apex is used in the partial estimates. The full dyadic and Chebyshev-window budgets remain open.

## 1. Independent finite Volterra bridge

Write g(u)=(1−u)1_{u≥0}, b(u)=exp(u)1_{u≥0} and D_a=Σ_{n≥1} a(n)δ_{log n}, all causal. The existing factorial proof identifies f=D_1*g and D_μ*f=g. What is added here is the integrated inverse h=D_μ*b, i.e. h(t)=exp(t)Σ_{n≤exp t} μ(n)/n. In each open cell (log n,log(n+1)), f′=−n and h′=h. The right branch minus the left branch at log n is respectively 1 and μ(n) for n≥2. The causal extension also has jumps 1 and μ(1) at zero. Point values are right-continuous. Local slopes and the new h branch jump are in `../LEAN/LocalArithmetic.lean`.

For v≥0, ∫_0^v (1−u)exp(v−u)du=v, since u·exp(v−u) is a primitive. For fixed t≥0, expand both shifts in ∫_0^t f(u)h(t−u)du. Only m,n≤exp t can occur, and simultaneously nonzero terms require log n≤u≤t−log m. Translation gives exactly

    (f*h)(t)=Σ_{mn≤exp t} μ(m)(t−log(mn))
             =Σ_{k≤exp t} (t−log k) Σ_{m|k} μ(m)=t.

The set of pairs with mn=exp t, when nonempty, contributes zero, so this also holds on each jump and at t=0. No continuation/interchange of infinite sums enters. `../LEAN/CausalVolterra.lean` proves the concrete convolution of the two defined kernels for all t≥0. It proves integrability on the common support, expands both original kernels into finite shifted sums, interchanges finite sums and integral, and groups positive products by their divisor fibers. It reuses the oriented pair integral from `LocalVolterra.lean` only when the interval is not reversed. Above the product cutoff the causal contribution is zero, not the oriented integral over a reversed interval. This does not formalize the Laguerre germ in the next paragraph.

The trivial bound |h(t)|≤exp(t)(1+t) justifies its Laplace integral on Re s>1 and all the moments u_k=∫_0^∞ h(t)e^(−3t/2)L_k(2t)dt. Also the shifted exponential terms are absolutely exchangeable there (∑|μ(n)|n^(−σ)<∞); hence H=Laplace(h)=1/[(s−1)ζ(s)]. On any Cauchy circle |w|=r<1/3, Re s(w)>1 uniformly; the same majorant justifies coefficient extraction under the integral. The ordinary Laguerre generating function then gives H(s(w))/(1−w)=Σu_k w^k as a germ. With F H=1/s² and G=F/(1−w),

    1/G=(3+w)²/4 · Σu_k w^k,
    d_k=(9/4)u_k+(3/2)u_{k−1}+(1/4)u_{k−2}, u_{−1}=u_{−2}=0.

Only a germ is used and no convergence of this inverse on the whole disk follows. As checks at k=0, H(3/2)=2/ζ(3/2), b_0=(2/9)ζ(3/2), and d_0=(9/4)u_0. The regularized product, rather than a subtraction of terms of size 3^k, is used throughout. The older Acb disk r=.99 remains a finite-radius regression; this track does not enlarge it. Earlier GAUSS, XI-SHIFT, Blaschke, polynomial and first-cell controls are carried with their original scopes, not treated as obeying the exact µ divisor law.

## 2. Dyadic energy consumer (conditional, not a producer)

Write S(x)=Σ_{n≤x}μ(n)/n for x≥1. For X=2^j the step identity ∫_X^{2X}|S|²dx=Σ_{m=X}^{2X−1}S(m)² follows by integrating each unit cell (endpoint values do not matter). If all dyadic energies are O_ε(2^(εj)) for each ε>0, then for any δ>0 choose ε=δ. The series Σ_j 2^(−2δj)E_j is finite and dominates ∫_1^∞ |S(x)|²x^(−2δ)dx. Setting x=e^t, this last expression is ∫_0^∞ |h(t)|²e^(−(1+2δ)t)dt. For σ>1/2+δ pair the square-integrable function h(t)e^(−(1/2+δ)t) with e^(−(σ−1/2−δ)t) by Cauchy–Schwarz. On a compact subset of Re s>1/2 choose δ below half the margin; the same argument with each t^m supplies local domination and holomorphy. `energy_pairing` in Lean proves the norm inequality used here, not the full dyadic summability/change of variables/identity-theorem chain. By the identity theorem, H(s)·((s−1)ζ(s))=1 after filling the pole at 1 on this half-plane, since the identity holds in the Euler domain. Thus no zeros there; reflection gives RH. The reverse, if needed, is classical from the RH-conditional M(x)=O_ε(x^(1/2+ε)) and partial summation to infinity (with Σ μ(n)/n=0); squaring merely replaces ε by 2ε. It is not used in any upper bound below.

One exact dyadic step, valid for all x≥1, is S(2x)=S(x)+Σ_{x<n≤2x}μ(n)/n. Thus E(2X)=2E(X)+4∫_X^{2X} S(x)Δ(x)dx+2∫_X^{2X}Δ(x)²dx with Δ=S(2x)−S(x). Omitting the signed cross term or using only Cauchy–Schwarz with independent upper bounds cannot yield small multiplicative amplification. Squaring already introduces the exact sign problem; no useful multiscale contraction is proved.

## 3. Local large sieve with an explicit constant and two independent routes

Set r_n(x)={x/n}−1/2 and R_{a,N}(x)=Σ_{n≤N}a_n r_n(x), with any real |a_n|≤1. For genuine R_N use a_n=μ(n). Put L=lcm(1,…,N). Truncate the Fourier series of R by the common actual frequency |ν|≤B on L-periodic Fourier modes, not by an independent harmonic cutoff for each n followed by an assumed equality of coefficient energy. The exact coefficient at reduced ν=a/q≠0, q>0, gcd(|a|,q)=1, is

    c_{a/q}=−(2πia)^(−1)Σ_{d≤N/q} a_{qd}/d.

Here the same ν comes from n=qd,h=ad. For genuine Möbius weights, the grouped numerator is identically zero for nonsquarefree q; for squarefree q it is μ(q)Σ_{d≤N/q,(d,q)=1} μ(d)/d. In particular for N/2<q≤N it is exactly μ(q), so coincident-frequency regrouping alone buys no cancellation on these reduced denominators. No unmatched frequencies remain. Distinct signed frequencies differ by at least N^−2 by cross multiplication; the set is infinite but discrete on ℝ. R is bounded/L² per period; its Fourier series uses the standard sawtooth coefficient −1/(2πih), obtained by integration by parts on (0,1). Parseval for the common period and CRT give

    Σ_ν |c_ν|² = (1/12)Σ_{m,n≤N} a_m a_n gcd(m,n)²/(mn)
                = (1/12)Σ_{d≤N} J₂(d) (Σ_{d|n,n≤N} a_n/n)² ≤ (5/12)N.

For the CRT proof of the correlation, write n=dp,m=dq with p and q coprime. Divide x by d; over 0≤x/d<pq write x/d=k+y, 0≤y<1. The residues k mod p, k mod q are independent uniform on their finite grids, so the product has conditional mean (y−1/2)²/(pq); integration gives 1/(12pq). Conversely the Fourier-coincidence condition h/n=k/m yields the same normalization, since h=pℓ,k=qℓ and Σ_{ℓ≠0}ℓ^−2=π²/3. J₂ can be defined by counting pairs of residues coprime jointly with d; separating common gcd proves Σ_{d|k}J₂(d)=k², and 0≤J₂(d)≤d². Bound the group sum by (1+log(N/d))/d. Monotonicity then gives Σ_{d≤N}(1+log(N/d))²≤∫_0^N(1+log(N/v))²dv=5N. The centered covariance is continuous-period covariance; discrete point sampling has a different mean.

Gaussian proof: W(x)=exp(−((x−3X/2)/X)²) is ≥e^−1/4 on [X,2X]. Its Fourier transform has absolute value X√π exp(−π²X²ν²), including the scaling in X; the shift contributes only a unit phase. In a finite truncated sum order the frequencies, use Δ=N^−2, and bound each absolute row by

    X√π · (1+2Σ_{j≥1} exp(−π²X²Δ² j²)) ≤ X√π+1/Δ.

This follows from the decreasing Gaussian integral on [0,∞). Symmetry of the absolute matrix and 2|c_i c_j|≤|c_i|²+|c_j|² bound the quadratic form by the row sum times Σ|c|². Convergence of the truncation in L² on one period implies convergence on the fixed finite window by covering it with finitely many periods, no weighted-global limit required. Consequently

    ∫_X^{2X}|R_{a,N}|²dx ≤ (5e^(1/4)/12)(X√π+N²)N.

Alternative proof: apply the uniform Montgomery–Vaughan Hilbert inequality with gap Δ independently to the two endpoint-modulated cross forms of the exact integral of a finite exponential sum. Each contributes ≤(2Δ)^−1 Σ|c|² after dividing by 2π; the diagonal is XΣ|c|². This gives the slightly smaller constant (5/12)(X+N²)N, with the same periodic limit. The Gaussian proof does not need this external inequality; the alternative uses its unweighted version, not a hypothesized improved weighted constant.

Dividing by x² gives the required O(N/X+N³/X²). The centered term is bounded for N≤X^(2/3). The uncentered sum over n≤N adds M(N)/2, whose weighted squared norm is M(N)²/(8X); |M(N)|≤N proves the uncentered estimate for N≤X^(1/2). Exponent ranges refer to these unconditional estimates, not impossibility of stronger estimates for genuine µ.

## 4. Exact high-denominator remainder and a sharp generic obstruction

For N≤X≤x≤2X, let M(y)=Σ_{n≤y}μ(n) and K=⌊x/(N+1)⌋. The signed high remainder is exactly

    U_N(x)=Σ_{N<n≤x} μ(n){x/n}
           = x(S(x)−S(N)) − Σ_{q=1}^K [M(x/q)−M(N)].

Indeed, for each n>N count q≤x/n, then exchange these finite sums. The exact q-class with floor(x/n)=q is max(N,x/(q+1))<n≤x/q. Equivalently a high term is the difference of the two S-endpoint values times x minus q times the difference of M-endpoint values, summed over these disjoint intervals; empty classes contribute zero. This also handles x=N, q=1, and integer endpoints without double counting. `../LEAN/LocalHyperbola.lean` checks the quotient-class boundary and the exact signed floor-sum reindexing on integer cells, for arbitrary additive weights. For real x≥1, the floor portion has the same values as at its integer part because d is a positive integer in each floor(x/d). Via the finite divisor identity Σ_{n≤x} μ(n)floor(x/n)=1, the whole dyadic signal is exactly xS(x)=1+R_N(x)+M(N)/2+U_N(x). Thus when N=floor(X^(2/3)), the open energy is precisely the weighted norm of the **combined** M(N)/2+U_N(x); cancellation between these pieces may matter. Using partial summation in n alone moves the unresolved bound to signed Mertens increments. For example total variation in n of {x/n} on [N,2X] is O(1+X/N) (monotone between jumps; the number of floor changes is ≤floor(2X/N)); the bound from just the largest M-increment pays that factor. It does not provide the required uniform square-root energy; a pointwise RH-strength input is not allowed as a substitute.

Even an optimally improved estimate based only on bounded coefficients and arithmetic locations cannot extend the generic centered exponent. In fact for N≤X and N²/X sufficiently large, group consecutive n∈[N/2,N] into full blocks of length D=floor(N²/(128X)). For n₀ the largest n in a block and all x∈[X,2X], 0≤x/n−x/n₀≤8XD/N²≤1/16. On the subset where {x/n₀}∈[1/8,1/4], all sawteeth are ≤−3/16. Its measure is ≥X/16, since any full period n₀ contributes n₀/8 and floor(X/n₀)≥X/(2n₀). Each block sum therefore has local squared norm ≫XD². Assign one independent sign per block, zero outside full blocks. The expected squared norm of their signed sum is the sum of the individual squared norms (mixed expectations zero), ≫XND≍N³. One deterministic sign choice attains it. With singleton blocks the same argument gives the diagonal lower bound ≫XN. Thus the generic inequality has the right order for N≤X up to constants; division by x² costs at most 4X² in the lower bound. For N=X^θ with θ>2/3, this obstructs an O(1) generic energy bound, not a µ-specific one. The weaker exact two-frequency obstruction n=X,m=X−1 gives local covariance 1/12+O(1/X) vs 1/[12X(X−1)] across their full common period. Neither counterexample changes the actual µ or proves that its correlations cannot be controlled.

## 5. Explicit transfer to the true sign-weighted Hankel integrals

Let ψ(x)=Σ_{m≤x}Λ(m), E(x)=ψ(x)−x. The identity μ*log=Λ gives the true ψ(x)=Σ_{n≤x}μ(n)log(⌊x/n⌋!). Verify the factorial count by summing log j over n j≤x, then regroup by the product. For y≥1 put r(y)={y}−1/2 and B(y)=∫_1^y r(v)dv; B is periodic, |B|≤1/8, since on [m,m+1] it is (z²−z)/2. Real partial summation for log j is exact, including integer y:

    log(⌊y⌋!) = y log y − y + C − r(y) log y + η(y),
    C=1+∫_1^∞ r(v)dv/v,   η(y)=−∫_y^∞ r(v)dv/v,   |η(y)|≤1/(4y).

To see this directly, start with floor(y)log y−∫_1^y floor(v)dv/v, insert floor(v)=v−1/2−r(v), and integrate by parts in the tail using the bounded B. No Stirling fit, tail neglected, or global analytic continuation is used. Alternatively Stirling with a computable O(1/y) remainder yields the same oscillatory coefficient; the exact error above does not need a value for C.

On [X,2X], fix N=floor(X^(2/3)). The exact signed decomposition is

    E(x)= B_N(x)+D_N(x),
    B_N(x)=−Σ_{n≤N} μ(n)r_n(x)log(x/n)+Σ_{n≤N} μ(n)η(x/n),
    D_N(x)=Σ_{n≤N} μ(n)((x/n)log(x/n)−x/n+C) − x
              +Σ_{N<n≤x} μ(n)log(⌊x/n⌋!).

Here B_N is the genuinely controlled contribution; D_N is the coupled open remainder, not the high sum in isolation. For the main signed sum Abel summation gives log(x/N)R_N(x)+∫_1^N R_{⌊v⌋}(x)dv/v. The sieve in §3 gives ||R_{⌊v⌋}/x||_{2,[X,2X]}≤C(√(v/X)+v^(3/2)/X). By Minkowski the integral term is **O(1)** at this N (integrate the two powers before replacing v by N); the log(x/N) endpoint costs O(log(2X)). The error term has magnitude O(N²/x) before division by x, yielding L² norm O(N²/X^(3/2)) after division, also bounded. Thus

    ||B_N(x)/x||_{2,[X,2X]} ≪ log(2X).

Keep this signed block contribution in the *actual* integrated Laguerre entry from HANKEL_CHEBYSHEV_LOCALIZATION §1: the kernel bound |K_j(log x)|≤2√x for all orders (Cauchy on the disk). With du=dx/x, for every measurable subset I of [X,2X],

    |∫_I B_N(x)/x · K_j(log x) dx/x|
      ≤ 2 (log 2)^(1/2) ||B_N(x)/x||_{2,[X,2X]} ≪ log(2X).

This pairs after the signed n-sum, not by summing absolute values across its oscillatory terms. It is the exact weight of the true unshifted integrated Laguerre kernel, uniform in j, including partial dyadic blocks. Patch the decomposition over dyadic blocks with their own N. The interval 2k log R<u≤Ak² intersects O_A((k+1)²) blocks and the sum of log(2X) is O_A((k+1)^4). The removed B_N matrix is therefore entrywise polynomial in k, including all fixed Hankel offsets. Under the existing hypothetical outer-mode argument, all original window entries are O(R^k); subtract B_N to leave entries O(R^k). Multilinearity then changes the determinant by O((k+1)^4 R^((r−1)k)) for fixed Hankel dimension r and fixed R>1, which cannot erase its leading nonzero R^(rk) term. The dominant term, **if** any exists, must be carried by D_N in this same window. This conclusion neither proves an upper window bound for D_N nor assumes existence of an exterior mode as an arithmetic hypothesis.

Independent test of limits: use a signed artificial sequence, not µ, to verify the divisor bridge fails if one coefficient is altered; block-sign lower bound from §4 falsifies extension of the sieve alone. Neither supplies or replaces the genuine arithmetic remainder. The older sign-changing e(u) model still falsifies a budget from an absolute PNT envelope without the exact arithmetic identity. For the causal box, the same Chebyshev error can be split pointwise as above in the displayed formula in `LAGUERRE_SIGNED_AVERAGES_AND_EXTERIOR.md` §1. This is not a bound for the full box; the far-tail term still needs D_N, and polynomial per-block entry bounds do not close `LAGUERRE-BOX-BUDGET`. `ALP-05` uses concrete number-field period pairings, valuation/denominator control and scale-uniformity; the Hankel statement above is an archimedean real-integral bound and produces no such minor. `FREQ-PRODUCER` concerns shifted log-prime coefficients, not the unshifted integrated Mellin coefficients controlled here; no uniform τ-transfer claimed.

## 6. Prior art, success criterion and remaining test

Elaissaoui, Thm. 1.1 at m=0 and §2, already ties a fractional-part Laguerre expansion to ζ(s); see the exact coordinate comparison in FACTORIAL_KERNEL_INVERSE_STABILITY §6. Báez-Duarte's Nyman–Beurling variants use an integrated Möbius fractional-part identity, not a license to transfer a complete period bound or finite approximation to the relevant weighted L² norm. The separated-frequency estimate is a classical method (Montgomery–Vaughan), not a claim of publication-level priority. The project-specific result here is the explicit excision of B_N from the actual Hankel window, not a global new zero-free region. The remaining producer must control the genuine signed D_N window entries/minors (or independently bound the combined M(N)/2+U_N in dyadic energy) uniformly over all required scales. An exact quotient decomposition, the conditional Laplace consumer and pointwise finite controls do not meet that success criterion. RH remains OPEN.

Reference anchors: Elaissaoui https://arxiv.org/html/2011.09691v3 ; Báez-Duarte https://arxiv.org/abs/math/0011254 ; Montgomery–Vaughan (1974) https://doi.org/10.1112/jlms/s2-8.1.73 and the uniform gap inequality reproduced in https://arxiv.org/html/2203.14950v1 §1 (1.2) ; NIST DLMF https://dlmf.nist.gov/18.12#E13 for Laguerre. Exact test script and runs are linked in `../CHECKPOINTS/LOCAL_ARITHMETIC_WORKSTATE.md`.
