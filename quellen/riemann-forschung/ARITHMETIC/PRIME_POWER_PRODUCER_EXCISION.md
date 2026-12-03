# Remove higher prime powers from the active RH producers

Unconditional sector estimates for the actual arithmetic weights. This is not a new RH equivalence or a bound on the remaining prime sector. All power sums count p prime and integer exponent k; there is no support at n=1. The proof uses no numerical fit or zero-height cutoff.

## PP-01. Exact logarithmic Möbius renewal, with the prime compensator kept signed

For x>0 put S(x)=Σ_{1≤n≤x}μ(n)/n (zero below 1). Let D(a)(n)=a(n)log n for n≥1, zero at 0. Dirichlet convolution has the product rule for D by log(dm)=log d+log m for positive factors. With 1 the constant-one arithmetic function at positive integers, μ*1=δ₁ and D(δ₁)=0. Thus Dμ = −μ*(D1)*μ = −μ*Λ, since (D1)*μ=Λ. Independently, the pinned Mathlib theorem `ArithmeticFunction.sum_moebius_mul_log_eq` says (Dμ)*1=−Λ; multiply by μ. `LEAN/PrimePowerRenewal.lean` implements the latter path, not an identification through analytic continuation.

Divide the n-th identity by n, sum n≤x, and regroup the finite divisor-pair sum by d. The left side is S(x)log x−∫₁ˣ S(u)du/u, since log(x/n)=∫ₙˣ du/u. Hence for real x≥1, including every integer endpoint,

    log x · S(x) = R(x) − W(x),
    R(x) := ∫₁ˣ S(x/t)dt/t − Σ_{p≤x} (log p)/p · S(x/p),
    W(x) := Σ_{p^k≤x, k≥2} (log p)/p^k · S(x/p^k).

The integral and prime term in R are not estimated apart. A second regrouping yields

    R(x) = Σ_{m≤x} μ(m)/m · [log(x/m) − Σ_{p≤x/m} (log p)/p].

Thus −Λ has not been replaced by a model with independent signs. This is an equation for the same h(log x)=xS(x) that occurs in the concrete Volterra theorem; it does not assert that analyticity of the convolution inverse follows from exact Fubini.

## PP-02. Strict delayed norm bound for the higher-power term

Write ||g||_X=(∫_[X,2X) |g(x)|² dx)^(1/2). On this interval extend each term using S(y)=0 for y<1, so only finitely many p^k≤2X appear; endpoint equalities do not affect the integral. The exact scaling with this measure is

    ||S(·/p^k)/p^k||_X = p^(−k/2) ||S||_(X/p^k).

Fix t≥0 and put A_t(T)=sup_{0<Y≤T} Y^(−t)||S||_Y. The supremum is finite for finite T since S vanishes below 1, and all p^k≥4 shift to X/4 or earlier. Minkowski gives the unconditional operator estimate

    X^(−t) ||W/log||_X ≤ A_t(X/4) · (1/log X) Σ_{p^k≤2X, k≥2} (log p)/p^(k(1/2+t))  (X>1).

At t=0 the squares contribute ½log X+O(1) to the numerator (Mertens' first estimate); k≥3 contributes an absolutely bounded constant since Σ_{n≥2}log n/n^(3/2)<∞ and the geometric ratio is at most 2^(−1/2). Hence the coefficient is 1/2+O(1/log X). For every fixed t>0 the whole numerator is O_t(1), including squares. The t=0 Mertens input is elementary: Σ_{d≤x}Λ(d) floor(x/d)=log(floor(x)!), the floor error is O(ψ(x))=O(x), and sum–integral comparison for log gives log(floor(x)!)=x log x−x+O(log(2x)). Higher powers in ΣΛ(d)/d have bounded total. For ψ(x)=O(x), each dyadic interval of primes (n,2n] has product dividing binom(2n,n)≤4^n, then sum the dyadic estimates for θ and add θ(x^(1/k)) for k≥2.

Choose X₀ such that the t=0 factor is ≤3/4 for x≥X₀; the factor is monotone decreasing in t. For X≥X₀,

    X^(−t) ||S||_X ≤ X^(−t) ||R/log||_X + (3/4) A_t(X/4).

Taking suprema up to T gives A_t(T)≤max(A_t(X₀), 4 sup_{X₀≤X≤T} X^(−t)||R/log||_X). You can use the all-real scale norm without loss of a factor in the delayed term; it is equivalent to dyadic starts by two-interval covering only when converting a final input/target, not at each recursion. This proves that the higher powers cannot force a multiplier exceeding 1 in this induction. It does NOT prove the subpower bound for R. The sharp generic test f(x)=x^(−1/2)1_(x≥1) attains limiting critical multiplier 1/2 for W/log: the pointwise ratio is [½log x+O(1)]/log x uniformly on x∈[X,2X]. In contrast the separately unsigned prime operator on the same f has normalized output of order 1/log x by PNT, giving ||·||_X of order √X/log X from an input with bounded block norm. Thus direct triangle on the prime term is not a contraction, and this counterexample is not claimed to be an actual Möbius sequence.

## PP-03. Higher powers meet the intended shifted Laguerre coefficient scale

Let Z(s)=−ζ′(s)/ζ(s), s(w)=3/2+2w/(1−w), and Q(s)=Σ_{p,k≥2}(log p)p^(−ks) in the Euler domain. Separate even and odd exponents, NOT only squares:

    Q(s)=Z(2s)+Σ_{p,k≥3 odd} (log p)p^(−ks).

The odd piece is bounded by an absolute convergent sum uniformly on Re s≥1/2; imaginary shifts do not change the estimate. Its Taylor coefficients after composition with s(w) ± iτ are O(1) by Cauchy and r↑1. For the even piece let z=2s(w)+2iτ. For any a with Re a≤1 put D=3+2iτ−a and q=(D−4)/D. Then |D|²−|D−4|²=8(1−Re a)≥0, and, for j≥1,

    [w^j]1/(z−a) = −4 q^(j−1)/D².

Use the normally convergent Hadamard expansion of ξ′/ξ and the digamma expansion in `FREQUENCY_SELECTIVE_SPECTRAL_STABILITY.md` §§3, 5–6, in Z=A−L with the original z variable. Every nontrivial zero has Re ρ≤1 without RH (Euler half-plane); the rational poles 0,1 and digamma poles a=−2m also satisfy this hypothesis. The constant compensators 1/ρ, π term and the constant part of the digamma affect j=0 only. The coefficient absolute sum from the zeros is at most

    4 Σ_ρ [ (3−Re ρ)^2 + (Im ρ−2τ)^2 ]^−1 = O(log(2+|τ|)).

The last step is the classical Riemann–von Mangoldt unit-height count with multiplicity: the j-th height shell around 2τ has O(log(2+|τ|+j)) zeros; sum with weight (1+j²)^−1. For digamma the bound Σ_{m≥0}(3+2m)^−2 is uniform. Extract on a fixed interior contour using normal convergence; no summation limit in k or τ was interchanged. The reflected shift has the same bound. Consequently the symmetrized higher-power contribution to the actual Q_j(τ) in the shifted identity c_j(τ)=d_j(τ)−Q_j(τ) is O(log(2+|τ|)), simultaneously at every j≥1. This is the intended `FREQ-PRODUCER` scale for that sector alone; primes p (exponent 1) remain outside this argument because s(w), unlike 2s(w), does not push ρ into Re input ≤1/2.

Independent bound without using zeros: on Re s=σ>1/2, Chebyshev and partial summation give Σ_p(log p)p^(−2σ)≤C·2σ/(2σ−1). Higher exponents ≥3 contribute a constant. On the circle |w|=j/(j+1) the minimum Re s(w) is 1/2+1/(2j+1); Cauchy yields O(j+1), uniformly in τ. This weaker but unconditional real-arithmetic estimate separately verifies subexponential excision and does not rely on the Hadamard normalization. The stronger coefficient estimate still uses known classical unit-height zero counting, not a new prime correlation theorem.

## PP-04. The same sector can be removed from actual Chebyshev windows

Let Θ(x)=Σ_{p≤x}log p−x and Δ(x)=ψ(x)−Σ_{p≤x}log p. Chebyshev gives Δ(x)=Σ_{k≥2}θ(x^(1/k))=O(√x), using θ≤Cx: k=2 contributes O(√x), k≥3 contributes O(x^(1/3)log(2x))=O(√x). This proves the following independent excisions:

- In the genuine signed integral −∫ e(u)K_j(u)du (`HANKEL_CHEBYSHEV_LOCALIZATION.md` §§1–2), replace ψ(e^u) by θ(e^u) in e. By |K_j(u)|≤2(e^(u/2)−1), the cost of Δ on any finite subinterval [a,b] is O(b−a), uniformly in all j (a≥0). Hence on the actual moving window of length O(k²), each entry changes by O(k²). With fixed determinant rank and the existing hypothetical bound O(R^k) on entries, multilinearity gives O(k²R^((r−1)k)); this does not change the exponential leading determinant term. Do not integrate the pointwise majorant to ∞; the earlier tail bounds are separate.
- The correctly centered ramp is P(x)=−x∫_x^∞(ψ(u)−u)du/u². Replacing ψ by θ in this formula changes P by O(√x), uniformly. This is not the operation 'drop powers from the raw factorial weights and leave the linear constant unchanged'. Thus these powers are within the error allowed by `C-BOUND`; no one-sided prime bound follows.
- On the causal box track e^(−t/2)P(e^t) changes by O(1). A fixed box difference of translates has bounded change as well; in the exponentially damped squared norm its cost is O(δ^−1) (δ>0), and comparison is done at the level of norms before squaring. This shows these powers alone do not obstruct the polynomial damped `LAGUERRE-BOX-BUDGET`; does not identify this convolution with R.

## PP-05. What actual arithmetical quantity is left?

The remaining weighted prime discrepancy in PP-01 is explicit. Put B(y)=log y−Σ_{p≤y}log p/p. Abel gives B(y)=−1−Θ(y)/y−∫₁ʸ Θ(u)du/u², with sign determined by θ(1)=0. By the classical PNT envelope in the local source files, B has limit b, and B(y)−b=−Θ(y)/y+∫_y^∞ Θ(u)du/u². The constant b·S(x) can be carried to the LHS, leaving (log x−b)S = Σ_{m≤x} μ(m)/m · (B(x/m)−b) − W. The prime-only ramp in PP-04 depends on the same Θ but the μ-dependent weights are different. Boundedness or PNT decay of B−b is not the needed joint scale-uniform cancellation: m of size x sees a fixed finite argument and cannot be treated by a large-argument estimate. No new ALP-05 admissible pairing, no estimate for the weighted prime shell, and no global RH composition.

## PP-06. A falsifier for universally favorable cross terms

Split R=A+B by m≤floor(sqrt X) and m>floor(sqrt X), without discarding signs. For x∈[n,n+1), the moving quotients floor(x/m) are exactly floor(n/m). Each band has the form u log x+v, hence each normalized band is monotone on a cell and its enclosure comes from the two one-sided ends of that same cell. The interval product encloses 2AB/log²x on the whole cell; summing the interval bounds encloses its integral. It is not the discrete sum substituted for the integral. The logarithm enclosure uses a 32-term positive atanh series after power-of-two range reduction, with tail at most 18/(8·65·3^65) for the reduced argument; all fixed-point operations round endpoints outwards.

With actual Möbius values, the twice-cross integral has strictly opposite signs on X=16 and X=32. See `EXPERIMENTS/prime_compensator_shells.py` and the producer checkpoint. Thus neither universal pointwise helpfulness nor universal nonpositivity of this **continuous shell-integrated** cross term holds for all dyadic starts. This does not exclude eventual negativity, a bound with positive error, or a more useful centering, and it does not certify one individually bounded band. The two-band cross term must remain signed. The small test is a sign falsifier, not proof of any asymptotic bound.

## PP-07. Remove within-block Möbius fluctuations from the actual prime compensator

For real X≥2 let c=ceil(sqrt X). Partition 1,…,floor(2X) into consecutive blocks: a block starting at m=a has length max(1,floor(a/c)), shortened at the right boundary if necessary. Let b_m be the mean of a_m=μ(m)/m on the block containing m (a static partition for the entire shell). Let R_b(x)=Σ_{m≤x} b_m B(x/m), with B from PP-05. Then unconditionally

    || (R−R_b)/log ||_X = O(1).

Indeed, define D_M=Σ_{m≤M}(a_m−b_m). Every complete block contributes zero. A singleton has zero residual; in a nonsingleton starting at a and of length H≤a/c, each |a_m−b_m|≤2/a. Thus |D_M|≤2/c for **every** cutoff M, including a partial final block. Write n=floor x and K_m=B(x/m). Discrete summation by parts gives

    R(x)−R_b(x) = D_n K_n + Σ_{m=1}^{n−1} D_m (K_m−K_(m+1)).

As a function of m, each of log(x/m) and Σ_{p≤x/m}log p/p is nonincreasing and nonnegative. Put V=log x+Σ_{p≤x}log p/p. The sum of adjacent absolute differences of K is at most V; also |K_n|≤V. The pointwise residual is at most 4V/c. Mertens' estimate makes V/log x bounded on x≥2. The length-X L² bound follows from sqrt X/c≤1. This is an upper bound for the true **error of discarding fine structure**, not for R_b. It used the whole moving prime staircase, not a local replacement by a complete-period average. The scale of blocks depends on m; using length sqrt X for all m is not covered. Genuinely signed block means and their weights remain; neither they nor the sharp Fourier low-frequency term are bounded here.

Provenance: Mathlib VonMangoldt.lean (pinned commit `2da3ab0a20dc0c66f56a557e37df39f7d36cb953`), lemmas `vonMangoldt_sum` and `sum_moebius_mul_log_eq`; elementary Chebyshev derivation above (also Sutherland 18.785 Lecture 16 Lemma 16.7); source formulas and classical Hadamard and Riemann–von Mangoldt inputs as in the two named live tracks. Exact finite controls use independent prime-power enumeration, integer factor valuations and symbolically checked rational pole coefficients; they do not prove the asymptotic statements by extrapolation.