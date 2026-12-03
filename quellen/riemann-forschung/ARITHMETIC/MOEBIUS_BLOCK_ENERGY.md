# Low-frequency Möbius energy: exact block projection

Scope: integer X≥2, dyadic in the intended application; S(m)=Σ_{1≤n≤m}μ(n)/n. Define A(x)=S(⌊x⌋), E(X)=∫_[X,2X) |A(x)|² dx. The target E(X)=O_ε(X^ε) is not proved here. The original signed Hankel weight involves additional factors; no transfer of this projection to that producer is asserted.

## MBE-01 — Coarse means and signed cross terms

Partition the X integer cells m=X,…,2X−1 into consecutive blocks of length h≤L, including the last shorter block. Write a for a block's first cell and r_m=S(m), then b=Σ_(m=a)^(a+h−1)r_m/h. Its exact mean is

    b=S(a)+Σ_(j=1)^(h−1) (h−j) μ(a+j)/(h(a+j)).

Proof: S(a+i)=S(a)+Σ_(j=1)^i μ(a+j)/(a+j). In the sum over i=0,…,h−1 the j-th increment occurs h−j times. It includes a left level, not just Möbius increments internal to the cell. This is the unique least-squares constant on that block (an exact orthogonal projection, not a fit to data or a physics ansatz).

The exact energy identity is

    Σ_m r_m² = h b² + Σ_m (r_m−b)²,
    Σ_m (r_m−b)² = (1/(2h)) Σ_(m,n in block) (r_m−r_n)².

The first follows by expanding the square and using Σ_m(r_m−b)=0. For the second, expand the *ordered* double sum: it is 2hΣ_m r_m²−2(Σ_m r_m)². The residual is nonnegative; no sign or independence of increments is presumed. There is also a signed cross-term representation. Let d_j=μ(a+j)/(a+j), 1≤j<h. For i uniform on {0,…,h−1}, r_(a+i)=S(a)+Σ_j d_j 1_(i≥j). The covariance of two indicators, multiplied by h, equals min(j,k)(h−max(j,k))/h. Hence the residual is exactly Σ_(j,k) d_j d_k min(j,k)(h−max(j,k))/h. It is not justified to drop the off-diagonal terms: even h=3, d_1=d_2=1 gives residual 2, whereas the diagonal alone gives 4/3. Opposite ±1 increments give residual 2/3, so either sign of net cross-term is possible.

## MBE-02 — Unconditional bound at sub-dyadic resolution

Since each increment has magnitude at most 1/X, |r_m−r_n|≤|m−n|/X. Thus the residual per block is at most h(h²−1)/(12 X²), by the ordered-pair identity with r_m replaced by m. Equivalently, group by gap d>0: the sum of (h−d)d² for d=1,…,h−1 is h²(h²−1)/12, by the sums of squares and cubes (or induction). Therefore

    0 ≤ E(X)−Σ_B |B| b_B² ≤ (L²−1)/(12 X).

In particular with L=⌊√X⌋, the loss is <1/12, uniformly in X. This separates the signed short-distance correlations from the unknown coarse levels without a PNT estimate, a long-interval Möbius estimate or a statistical cancellation assumption. It applies to arbitrary increments satisfying the same bound, so it cannot itself produce an arithmetic bound for the mean. As a calibration of its scale, ramps with increments 1/X attain the upper bound when L divides X. Replacing the sum of the block means' squares by a *single* squared mean is false (two constant blocks with opposite signs in the abstract example; the full-block variance can be macroscopic). For a Lipschitz discrete counterexample, take r_(X+i)= (i−(X−1)/2)/X. The whole-block sum is zero but its energy is (X²−1)/(12X). A nonzero constant again has zero residual and energy proportional to X.

## MBE-03 — Which loss applies to the actual smoothed low term?

Use the tent from MOEBIUS_SMOOTHED_LOW_BOUNDARY.md §§2–3 with H=log(2X) for X≥4. For x∈[X,2X), x−H≥1 and x+H≤2⌊x⌋+1 because H≤X−1 and x<⌊x⌋+1. Divide the smoothed sum by x. The remainder relative to A(x) is (C_H(x)−1)/x with |C_H(x)|≤(H+1)/2, giving L²([X,2X),dx)-norm ≤(H+3)/(2√X). Let B(x)=b_B on each block. Orthogonality gives E−||B||²≤1/12 for L=⌊√X⌋; the triangle inequality gives

    | ||(φ_H*J_⌊x⌋)(x)/x||₂ − ||B||₂ | ≤ 1/√12 +(H+3)/(2√X).

This is an additive comparison of **norms**, not a claim that the squared norms differ by O(1); that would ignore the cross term with the tent remainder. The smoother uses the prefix frozen at the evaluation x, not a cutoff that moves inside the convolution integral. The requested subpolynomial energy bound for the tent-low term is equivalent to that for the coarse-level energy, in both directions. The mean is still signed and exact; bounding the short fluctuation does not bound it. LOCAL_ARITHMETIC_LARGE_SIEVE.md §1 already gives the implication of the full E(X) budget for RH; this step does not claim that implication as new.

## MBE-04 — Independent signed route and the remaining task

Summation by parts gives b=Σ_(n≤a+h−1) μ(n)w(n), with w(n)=1/n for n≤a and w(n)=(a+h−n)/(h n) for a<n<a+h. This also follows by interchanging the cell sum and summing the number of cells extending beyond n. In particular coarse projection does not remove a low offset coming from n≤a. The next arithmetic problem is a bound for the vector of these actual signed means (or a weaker estimate tailored to the actual Hankel weights). The present decomposition says which terms a producer must control; it does not compute that bound, nor is it a publication-priority claim.
