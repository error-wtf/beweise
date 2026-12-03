# RH-ARITHMETIC-LAGUERRE-PRINGSHEIM

Scope: genuine J=ξ/2 and the corrected von-Mangoldt ramp P from `MELLIN_BRIDGE.md`. Success for the producer means a proof independent of RH of a fixed one-sided polynomial bound for **all** a_k (eventual is equivalent), or of the weaker criterion in §3.5. The identities, disk continuation consumer, finite numerical prefixes and the bounded exclusion in §5 are not that proof. No novelty or external RH claim.

## 1. Exact local arithmetic coefficients

Write s(w)=1/2+(1+w)/(1−w)=3/2+2w/(1−w), w(s)=(s−3/2)/(s+1/2). Re(s(w))−1/2=(1−|w|²)/|1−w|². Re(s(w))>1 becomes |w−1/3|<2/3. Both inverses, both domains and the center are kernel-checked in `LEAN/LaguerrePringsheimBridge.lean`. In particular |w|≤r<1/3 stays a positive distance inside the Euler domain; the Euler circle and the critical disk do not coincide.

For x≥0 let E_x(w)=exp(−xw/(1−w)). Expanding in j, then using [w^(k−j)](1−w)^(-j)=binom(k−1,j−1) gives L_0^(-1)(x)=1 and L_k^(-1)(x)=Σ_(j=1)^k binom(k−1,j−1)(−x)^j/j! for k≥1. This finite identity also follows from NIST DLMF 18.12.13 at α=−1. On |w|=r, Re(w/(1−w))≥−r/(1+r) (Cayley real part). Thus |E_(2t)(w)|≤exp(2rt/(1+r)). For n≥2 use Λ(n)≤log n and σ_r=3/2−2r/(1+r)>1; the absolute majorant for the prime expansion is Λ(n)n^(−σ_r). For the integral use |P(x)|≤K x(1+log x)^2, from Λ(n)≤log n, the harmonic sum bound, and the two explicit corrections. The majorant K x^(−σ_r)(1+log x)^2 is integrable. Cauchy's coefficient integral, Fubini, and these two majorants justify both exchanges on a fixed r<1/3, without any exchange on the critical boundary or any assumption of RH:

    c_k = [w^k] A(s(w)) − Σ_(n≥2) Λ(n)n^(−3/2) L_k^(-1)(2 log n),
    a_k = ∫_1^∞ P(x)x^(−5/2) L_k^(-1)(2 log x) dx.

Here H=logDeriv J∘s and a_k are the germ coefficients of M∘s, for M(s)=∫ P(x)x^(−s−1)dx initially on Re s>1. A(s)=1/s+1/(s−1)−log(π)/2+ψ(s/2)/2. Inputs: `JumpLog.expanded` and the live `LEAN/MellinFull.lean` (`RHResearch.correctedMellin`). `JumpMoment.derivative` and `JumpTransport.J_eq` identify this H with the genuine Volterra jump derivative and normalization; real coefficients follow by conjugation or by the real arithmetic formula. They give no coefficient bound on their own.

To compare, use ζ′/ζ=−s(s−1)M−s/(s−1)+(1+γ)s. The apparent archimedean pole cancels in L=B₀−s(s−1)M where B₀=1/s−1−log(π)/2+ψ(s/2)/2+(1+γ)s. Then s(s−1)=(3+w)(1+3w)/(4(1−w)^2)=3/4+4Σ_(j≥1)j w^j. With d_k=[w^k]B₀(s(w)):

    c_k = d_k − 3 a_k/4 − 4 Σ_(j=1)^k j a_(k−j).

M has the meromorphic continuation (B₀−L)/(s(s−1)) on Re s>1/2, not asserted as an integral there. At s=1 the apparent pole is removable: ζ(s)=1/(s−1)+γ+O(s−1) gives ζ′/ζ=−1/(s−1)+γ+O(s−1), hence B₀(1)=L(1). Shifted mock sources need not preserve this cancellation. At any J-zero ρ in the half-plane, ρ≠1, the residue of M at ρ is −mult(ρ)/(ρ(ρ−1))≠0. After composition, residues divide by s′(wρ)=2/(1−wρ)^2, which is nonzero. No analytic continuation of the Euler sum is assumed here.

## 2. Bounded archimedean coefficients and a stable inverse

The regular part U(w)=A(s(w))−1/(s(w)−1), and B₀(s(w)), both have uniformly bounded Taylor coefficients. For the only nonrational term use ψ(z)=−γ+Σ_(n≥0){1/(n+1)−1/(n+z)} (DLMF 5.7.6). For b=n+3/4, [w^k](−1/(n+s(w)/2))=b^(-2)(1−1/b)^(k−1) when k≥1, by expanding −(1−w)/(b−(b−1)w). Its absolute value is at most b^(-2) since b≥3/4. The correction at k=0 is a convergent difference. Termwise extraction at a small Cauchy circle is justified by locally uniform convergence of the difference, O(n^(-2)). The other terms use 1/s(w)=2(1−w)/(3+w), affine s(w) in w/(1−w), and constants.

Write Q_k=Σ_(n≥2)Λ(n)n^(−3/2)L_k^(-1)(2log n). The exact renormalization is

    Q_k − (8/3)(−3)^k = [w^k]U(w) − (2/3)1_(k=0) − c_k.

Indeed 1/(s(w)−1)=−2/3+(8/3)/(1+3w). Thus the signed arithmetic producer can be posed directly for Q_k after **explicit exponential subtraction**; an upper bound there is a lower bound for c_k and vice versa. A fixed finite truncation Q_k^(X) cannot do this: for fixed n, NIST DLMF 18.14.8 at α=0 and L_k^(-1)=L_k^(0)−L_(k−1)^(0) imply |L_k^(-1)(x)|≤2e^(x/2) uniformly in k (take L_(-1)^(0)=0). Hence Q_k^(X) is bounded in k for every finite X, whereas the pole term remains for that truncation. Equivalently H_X retains a simple pole at w=−1/3. Pointwise convergence at each fixed k cannot be interchanged with the large-k claim. This rules out the raw fixed-cutoff Gram argument.

Stable inverse (useful even for bounded c, not as an independent proof of it): if |d_k−c_k|≤K then a_k is bounded. Let h=B₀∘s−H and q=−1/3. Its bounded series has h(q)=0 from the genuine removable singularity. For the normalized division,

    [w^k](h/(1+3w))=(−3)^k Σ_(j=0)^k h_j q^j
                     =−Σ_(l≥1) h_(k+l) q^l,

whose absolute value is at most K/2; without the zero condition the forward recursion would have a spurious exponentially growing homogeneous solution. Since

    1/(s(w)(s(w)−1))=4/3 + 8/[3(1+3w)] − 8/(3+w),

we get |a_k|≤(20/3)K by the triangle inequality and the geometric convolution. In particular **RH implies uniform boundedness of both c_k and a_k**, using the RH→Re L>0 direction of Lagarias only for this reverse implication and taking the 2×2 coefficient minors below. No use of RH/product positivity in the forward exclusion.

## 3. Analytic consumer and exact scope

1. Let f=Σ u_k w^k with real coefficients and positive radius, and assume its germ extends holomorphically along [0,1), meaning a compatible analytic continuation through each point along that segment (not just independently assigned functions on the real axis). Suppose u_k≥−C(k+1)^A, or the reverse upper inequality. Negate f for the upper case. Add g=CΣ(k+1)^m w^k, m≥A integer. Then b_k≥0, and g is analytic on |w|<1. If radius R of f were <1, the radius of f+g would equal R by subtraction.
2. Pringsheim, in the form needed here: for b_k≥0 and R∈(0,∞), a holomorphic continuation through R is impossible. Otherwise choose ε>0 small enough that the continuation is holomorphic on |z−R|<3ε, x=R−ε>0. Its Taylor series at x converges at x+2ε and agrees locally with the old series. Its jth coefficient is B_j=Σ_(n≥j) b_n binom(n,j) x^(n−j)≥0 by differentiation strictly inside the old disk. Tonelli and the binomial theorem give Σ B_j(2ε)^j=Σ b_n(x+2ε)^n<∞, contradiction. See Flajolet–Sedgewick, Analytic Combinatorics, §IV.3, Theorem IV.6. `summable_of_recenter_budget` checks the finite-binomial-to-summability step in Lean; the derivation of the recentered Taylor budgets and the polynomial compensation are analytic here, not claimed kernel-checked.
3. For H or M∘s the positive real segment maps into s≥3/2, where the genuine germ remains holomorphic by the Euler-domain formulas. Thus either one-sided bound forces radius≥1. An interior pole would contradict the disk identity: multiply by the analytic denominator and use the identity theorem, rather than assigning a value at the pole. `rhOfDiskExtension` checks the H-germ-to-RH implication: transport by the inverse, multiply by J, use identity on the convex half-plane, then invoke the existing PoleLog consumer and Volterra reflection. `rhOfTaylorRadius` packages this for an actual formal Taylor germ and the hypothesis radius≥1. For an extension F of the M germ use B₀∘s−s(w)(s(w)−1)F(w). This latter analytic composition step from M is not yet a Lean declaration.
4. For T_N=(t_(i−j)), t_0=c_0, t_k=t_(-k)=c_k/2 for k>0, the positive-real representation on the disk yields T_N≽0 (Gram of circle monomials), and all T_N≽0 imply a positive representing measure by Herglotz; its Poisson integral is Re H with these coefficients. Equivalently for the RH-forward exclusion only, the minors on {0,k} give c_0≥0 and |c_k|≤2c_0, enough for a disk extension. Lagarias, Acta Arith. 89 (1999), Theorem 1.1 and (1.4)–(1.5), gives RH→Re L>0 on the right half-plane. This proves the equivalence; no finite prefix is a global Gram construction. In this application “weaker” means fewer pointwise constraints to prove, not genuinely weaker truth conditions: the disk, both individual one-sided polynomial targets and all Toeplitz PSD are all equivalent to RH.
5. A strictly milder **proof obligation** is a one-sided *subexponential* lower bound: limsup_k (-u_k)_+^(1/k)≤1 (or the upper analogue). Add the series of (-u_k)_+ itself; it has radius≥1 by Cauchy–Hadamard, and the same proof applies. This does not assume the growth of the other half. Conversely, if the radius is R<1 and the positive axis has no singularity before 1, each sign part has limsup^(1/k)=1/R: they are bounded by |u_k|; if either had larger radius, the other, nonnegative, would inherit radius R and regularity at R by subtraction. This sharpens the two countermodel tests below without having to manage their pole phases.

## 4. Independent producer attempts and falsification gates

A. Finite arithmetical reduction with a uniform small tail (available now). Put t=log x. For r=1/4 the Cauchy bound is |L_k^(-1)(2t)|≤4^k exp(2t/5). The actual integrand a_k in t has absolute value ≤K 4^k e^(−t/10)(1+t)^2. With T_k=20(k+1), integration by parts of the quadratic shows that the remainder after t=T_k is O((k+1)^2 (4/e²)^k), with one fixed constant. Same cutoff for Q_k: majorant ≤4^k Σ_(n>e^T) log(n)n^(−11/10), hence O((k+1)(4/e²)^k) by the integral test for T≥20. Consequently one can seek the bound on a finite quantity at each k with a rigorously uniform, even decaying tail, not infer any bound from fixed finite prefixes. This is a feasibility reduction only: e^(20(k+1)) grows quickly and the weighted finite part remains uncontrolled. It can be represented as a diagonal trace with signed entries; taking trace norm loses the cancellation. No numerical exhaustive computation at large k is proposed.

B. Orthogonality/Abel route. Write f(t)=e^(−t/2)P(e^t). Then a_k=∫ f(t)e^(−t)[L_k^(0)(2t)−L_(k−1)^(0)(2t)]dt. The normalized functions √2 e^(−t)L_j^(0)(2t) are orthonormal in ordinary L²(dt). If f∈L², Cauchy–Schwarz bounds the moments, but no such norm bound follows from orthogonality. Even replacing f∈L² by the weaker weighted budget ∫ |f(t)|²e^(−δt)dt=O(δ^(−B)) as δ↓0 would give polynomial coefficients: Cauchy–Schwarz in the Laplace integral at δ=Re s−1/2 gives |M(s)|≪δ^(−(B+1)/2) near the boundary and a uniform bound when δ is bounded below. On |w|=r, δ≥(1−r)/(1+r), then use Cauchy at r=1−1/(k+1) for k≥1. The budget has no proof here. A different signed Abel input is the primitive F(T)=∫_0^T f(t)dt. If F(T)=O((1+T)^B), integration by parts gives M(1/2+z)=z∫_0^∞ F(t)e^(−zt)dt for Re z>0 (initial agreement first on Re z>1/2), which also implies polynomial coefficients by the same circles. Unlike a pointwise upper bound on P, this demands signed cancellation in one explicit stronger smoothing; no assumption on |P| at each point. The exact x-accessible formula for X=e^T is

    F(T) = Σ_(n≤X) Λ(n)(2√X/n+2/√X−4/√n)
           −2√X log X+4(√X−1)+2(1+γ)(√X−1).

This is obtained by integrating the ramp against x^(−3/2); its bracket is zero at X=n. Proving a polynomial-in-log X bound for that expression is a separate candidate, not established by Abel's identity.

C. Toeplitz / Gram / Rayleigh. A positive Λ(n) weight does not make the atom a Gram matrix: E_(2t) has first coefficients 1,−2t, so its order-one Toeplitz block has Rayleigh eigenvalues 1±t and fails PSD for t>1. Multiplying it by the negative coefficient of the prime term gives a negative diagonal. The regularized aggregate is the relevant object; no sum-of-positive-atom proof. Full rank alone cannot control Rayleigh minima or trace: diag(1,−2^N) has rank two and determinant of modulus 2^N but an exponentially negative direction; p^(−N)I can preserve rank with unbounded p-adic loss. And for any finite cutoff N, 1+w^(N+1)/(1+4w²) gives identical Toeplitz data to the constant 1 through N, while it has conjugate interior poles and no positive-real pole. These controls reject merely symbolic finite Gram factorizations, entangled numerical prefixes, and unchecked rank/determinant transfer, not all possible arithmetic operators.

D. Theta/Stepanov-style dimension and (M). Read Rubinstein V2 II.4.3 (M), II.18–19, and III.11. The norm/divisibility bound applies to particular period data and translations under H0–H11 at a scale; H12 gives the input for every x of suitable full windows. It is not a bound for signed Laguerre tests. Even k=1 has a negative weight at every x>1. A pointwise upper bound alone cannot be integrated against this weight to give an upper bound without lower control. For k=2, sign changes at log x=1; this persists for higher degrees. For a general sign-changing test, a large negative function on a small subinterval where the weight is negative preserves an upper bound yet makes the integral arbitrarily large. This is a test of the invalid inference, not a prime-sum model of all hypotheses of (M). If the full V2 window inequality were supplied independently, the existing interval consumer already yields RH, then §2 implies bounded moments; that route goes through RH and is not a direct Laguerre producer. For a genuine direct transfer a source-bound family of vectors/minors must encode the exact regularized signed tests, with nonzero pairings, uniform denominator loss and a scale bound as k→∞. No such family was constructed. None of the GAUSS/XI-SHIFT controls fulfills the genuine Euler identity, so neither refutes the true RH-equivalent producer.

## 5. An unconditional all-order, but geometric, arithmetic bound

The existing arithmetical centered-grid proof (`CENTERED_GRID_REMAINDER.md`) excludes zeros of J for 1/2≤σ≤1 and |t|≤23/4; `JumpLog.expanded` excludes them for σ>1. For σ∈(1/2,1] and u=σ−1/2,

    |w(σ+it)|² = 1 − 4u/((1+u)^2+t²).

For fixed t the subtracted fraction is increasing on 0≤u≤1/2, since the derivative has numerator 4(1+t²−u²)>0. It is decreasing in t². Thus any possible pole from a right-half zero has |w|²≥( (1/2)^2+(23/4)^2 )/( (3/2)^2+(23/4)^2 )=533/565. Choose r_*=97/100 with r_*²<533/565. The functions H and M∘s, **with s=1 filled in**, are holomorphic on a neighborhood of the closed r_* disk. Cauchy now gives

    |a_k| + |c_k| ≤ C_*(100/97)^k  for every k,

where C_* is the sum of the two finite suprema on that circle; this argument proves existence, not an explicit evaluated C_*. For Q_k this controls the error after (8/3)(−3)^k with the same exponent. The rate now beats both countermodels below and is vastly smaller than the apparent factor 3 of the unregularized Euler coefficients. This bound is unconditional but derived from bounded-height exclusion; an exponent >1 cannot close Pringsheim. Any fixed-height upgrade alone leaves the same gap. This certificate is for the genuine J and P; it does not use a prior zero list or RH.

## 6. Obligatory negative controls

XI-SHIFT from the user: J̃(s)=J(s)(cosh(s−1/2)+cosh(1/4)). The factor splits into 2cosh((s−1/2+1/4)/2)cosh((s−1/2−1/4)/2); the zero at ρ=3/4+iπ is simple for the added factor. Since entire factors have nonnegative zero orders, multiplication cannot cancel a zero, even if J also vanishes there. The transformed log derivative has a genuine simple pole of residue m/s′(wρ) with m∈ℕ positive. |wρ|²=(π²+9/16)/(π²+25/16), |wρ|≈0.9552628125. The real positive ray is regular because the factor is positive for real s and J is nonzero on the Euler ray. Both signs of the coefficients therefore have exponential limsup at least 1/|wρ|≈1.0468323344, and both one-sided polynomial bounds fail. The same proof applies to the registered variant with multiplier cosh(4(s−1/2))+cosh(1), whose first pole has π/4 instead of π and is closer in w. Normalizing the multiplier by a nonzero constant changes no logarithmic derivative. Neither shift preserves JumpLog's exact arithmetic identity.

GAUSS: the registered even Gaussian mixture has J_G(s)=8√π exp(16(s−1/2)^2)(cosh(1)+cosh(4(s−1/2))). At s=3/4+iπ/4 it has a simple zero, and it has no zero on the real ray. Therefore the same two-sign growth result holds. The strictly positive real Hankel hierarchy is unaffected and cannot provide this exclusion. The radius bounds in both controls are strict relative to 97/100 even using π<22/7; see exact controls. We do not make a synthetic M from these H's without checking the extra s=1 cancellation.

## Sources and status

- NIST DLMF 18.12.13 (generating function), 18.14.8 (α=0 used before subtraction), 5.7.6 (digamma), 25.2.4 (ζ at 1): https://dlmf.nist.gov/18.12.E13, https://dlmf.nist.gov/18.14.E8, https://dlmf.nist.gov/5.7.E6, https://dlmf.nist.gov/25.2.E4.
- J. C. Lagarias, Acta Arith. 89 (1999), 217–234: https://matwbn.icm.edu.pl/ksiazki/aa/aa89/aa8932.pdf. Carathéodory–Toeplitz normalization: https://arxiv.org/html/math/0412161v2 §1 (their matrix is 2T_N). Pringsheim: https://ac.cs.princeton.edu/home/AC.pdf, §IV.3.
- V2 scope: pinned source `paper.txt` in the project source tree, lines 1938–1978 and III.11; `../EXTERNAL_RECONSTRUCTIONS/ALP05.md`. No claim as to priority, mathematical novelty or completed reconstruction of (M).
- Kernel: Möbius map; disk-extension-to-RH via existing modules; abstract finite recenter summability. Analytically derived: both Laguerre exchanges, convolution, pole transport for M, full Pringsheim argument, Toeplitz equivalence, stable division and limited producer controls. Still open: exact all-order one-sided subexponential or polynomial bound, formal Taylor/Fubini and complete full Pringsheim in Lean, independent arithmetic Gram/lattice construction.
