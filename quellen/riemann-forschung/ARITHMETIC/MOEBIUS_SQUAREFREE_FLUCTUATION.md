# Squarefree refinement of the Möbius block fluctuation

This unconditional refinement uses the actual support of μ, not just |μ|≤1. It sharpens the already bounded fine-scale energy, not the unknown coarse-level budget. Not a claim of priority in the literature.

## SBF-01 — Local weighted squarefree estimate

For a block a,…,a+h−1, set r_i=S(a+i), S(m)=Σ_{1≤n≤m}μ(n)/n, b=h⁻¹Σ_i r_i and d_j=μ(a+j)/(a+j) for 1≤j<h. The exact ordered pair identity in MOEBIUS_BLOCK_ENERGY.md gives V=Σ_i(r_i−b)²=h⁻¹Σ_{0≤i<k<h}(Σ_{i<j≤k} d_j)². Apply Cauchy–Schwarz to the consecutive increment sum:

    V ≤ (1/h) Σ_{i<k} (k−i) Σ_{i<j≤k} d_j²
      = (1/2) Σ_{j=1}^{h−1} j(h−j) μ(a+j)²/(a+j)².

For fixed j there are j(h−j) pairs with i<j≤k, and their average k−i is exactly h/2: i ranges over 0,…,j−1 and k over j,…,h−1 independently. The coefficient is zero for a zero-length increment list. Constant increments attain the Cauchy–Schwarz bound; dropping signed cross terms in the original variance would not be justified.

## SBF-02 — An asymptotic constant strictly smaller than 1/12

For integer X≥2, partition m=X,…,2X−1 into consecutive blocks of lengths h≤L. For fixed finite P of primes put Q=∏_{p∈P} p², g(n)=1 if no p² with p∈P divides n, otherwise 0, and ρ_P=∏_{p∈P}(1−p⁻²). Then μ(n)²≤g(n). By CRT, g is Q-periodic with exactly Qρ_P ones per period. From any starting integer, every partial sum of g−ρ_P over a consecutive segment has absolute value at most Q: full periods cancel, and the final remainder has fewer than Q terms.

The weight w_j=j(h−j), 0≤j≤h, is zero at both endpoints. Its total variation is at most h²/2 (unimodal, maximum ≤h²/4). Discrete summation by parts therefore gives

    Σ_{j=1}^{h−1} w_j g(a+j) ≤ ρ_P h(h²−1)/6 + Q h²/2.

Use a+j≥X in the preceding lemma and sum over blocks. With V_total the energy discarded by block projection,

    0 ≤ V_total ≤ ρ_P (L²−1)/(12 X) + Q L/(4 X).

In particular for L=⌊√X⌋ and X→∞, the second term tends to zero for each fixed P. Taking the infimum over increasingly many *fixed* primes after this limit yields

    limsup_(X→∞) V_total ≤ 1/(12 ζ(2)).

Here the product limit is the absolutely convergent Euler product for ζ(2). This order of quantifiers is essential: it is not legal to choose all primes growing arbitrarily with X while discarding the Q L/X error. No independence of adjacent squarefree indicators and no cancellation of the signs of μ is assumed. The estimate holds for every permitted partition, not just a special choice of grid origin.

## Falsification and limits

- The two arguments in SBF-01 and SBF-02 are separately falsifiable: counting interval pairs and testing square-residue density in shifted windows. `EXPERIMENTS/moebius_squarefree_controls.py` tests the pair coefficients and the inequalities using exact rationals and actual Möbius prefixes.
- At h=2 and a+1 divisible by 4, the actual variance is zero; if the sole increment is nonzero, the SBF-01 inequality is equality. For h=1 all fluctuation terms are zero. Generic signed ramps do not obey the squarefree factor; the SBF-02 estimate cannot be promoted to arbitrary coefficients.
- The center term Σ_B |B|b_B² still has no required subpower estimate. Neither a smaller constant here nor exact Fourier grouping removes that term. For the genuine signed Hankel window, no implication from this result alone has been shown.
