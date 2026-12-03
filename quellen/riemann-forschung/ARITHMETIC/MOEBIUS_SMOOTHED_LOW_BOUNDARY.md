# Low-frequency Möbius smoothing: exact one-sided boundary term

Status: unconditional exact cancellation for the genuine Möbius weights; a new way to isolate the remaining quantity, not a bound for it and not an RH criterion. The smoothed component is not asserted equal to the old sharp Fourier cutoff. No Chebyshev–Hankel transfer for this filter is claimed.

## 1. Independent route to the high maximal bound

Write e(v)=exp(2πiv). For a finite δ-separated set of real frequencies, use W(y)=sinc²(δ y/2), with sinc(z)=sin(πz)/(πz), sinc(0)=1. With the e(−νy) convention its Fourier transform is (2/δ)(1−2|ν|/δ)₊; this follows by convolving two Fourier-side indicators of [−δ/4,δ/4] or by Plancherel applied to their inverse transforms. W≥4/π² when |y|≤1/δ using sin(v)≥2v/π for 0≤v≤π/2. For every cell of length ≤2/δ, center W at its midpoint. Integrating a finite exponential sum squared against this translate is exactly diagonal: gaps ≥δ are outside [−δ/2,δ/2]. The cost per cell is (π²/2δ)Σ|cν|². Partition any interval of length X into at most Xδ/2+1 cells. This gives O((X+δ⁻¹)Σ|cν|²), without the Gaussian row-sum argument used in the original derivation. No endpoint convention affects the integral.

For frequencies a/q of denominators q≤N, δ=N⁻² works exactly by cross multiplication. Same-period L² convergence (period lcm(1,…,N)) passes to any finite physical interval; interval shift and length do not enter the constant. Tree decomposition of each prefix into ≤1+ceil(log₂N) blocks and the unsigned mass bound per level then give the same O((X+N²)B⁻¹ log⁵(2N)) for the sharp high-frequency maximal squared norm as in `ARITHMETIC_FREQUENCY_LOCALIZATION.md`. A bound using signed full-prefix coefficients at each level would still be false; cancellation between disjoint blocks is not available before the pointwise maximum. This checks the analytic Gram step by a different mechanism, not via a second model. The real finite level and prefix inequalities already have Lean proofs; the Fourier majorant and L² limit in this branch are not newly kernel-certified.

## 2. Positive triangular smoothing and the exact boundary

For real x≥2 write m=⌊x⌋. Freeze m for the full smoothing integral (do not replace it by ⌊y⌋ inside the integral). Define S_m=Σ_{n≤m}μ(n)/n, J_m(y)=Σ_{n≤m}μ(n){y/n}, and D_m(k)=Σ_{n|k,n≤m}μ(n), so for y≥1

    J_m(y)=y S_m−Σ_{k≤y} D_m(k).

For 1≤k≤m the complete divisor identity gives D_m(k)=1_{k=1}; for m<k≤2m+1 every proper divisor is ≤m and only k is omitted. Hence D_m(k)=−μ(k) throughout that latter range. In particular for 1≤y<2m+2,

    J_m(y)=y S_m−1+Σ_{m<k≤y} μ(k).

Choose H>0 with x−H≥1 and x+H≤2m+1. The symmetric tent φ_H(v)=H⁻¹(1−|v|/H)₊ is a probability density, first moment zero. Its Fourier multiplier is sinc²(Hν), since φ_H is the convolution of two normalized boxes of width H. For k>m (so k>x), integrating φ_H(v) on v≥k−x gives (1/2)(1−(k−x)/H)² on 0≤k−x≤H and zero further. Consequently

    (φ_H*J_m)(x) = x S_m − 1 + C_H(x),
    C_H(x) = (1/2) Σ_{x<k≤x+H} μ(k)(1−(k−x)/H)².

This absorbs the constant Fourier mode M(m)/2 together with the other low frequencies of the centered sawtooth sums. All interior divisor shells 2≤k≤m cancel with no estimate and no averaging of μ. The only correction is the genuinely signed **forward** short-window term C_H(x). This identity depends on true divisor convolution, not just vanishing total weights. At k=2m+2, the proper divisor m+1 need not be included: m=2, k=6 gives D_2(6)=0, whereas −μ(6)=−1. Thus extending the support formula without checking the next omitted divisor would be false.

Partial summation gives |C_H(x)|≤(1/2) sup_{0≤v≤H}|M(x+v)−M(x)|: the boundary weight decreases from 1/2 to zero. For the logarithmic window used below, even the elementary |C_H(x)|≤(H+1)/2 is enough to make this correction small after division by x. The real obstruction is the surviving affine term xS_m, not the size of this short correction in isolation. The identity does NOT control the smoothed component by the short-window term alone; dropping xS_m would be circular.

## 3. What the smooth cutoff costs

The complement has multiplier 1−sinc²(Hν) with zero constant mode. Its squared modulus is O(min((Hν)^4,1)). For each q and y=q/H, split the numerator sum at y. If y≥1, the near part is bounded by O(y⁻⁴ Σ_{1≤a≤y}a²)=O(1/y), the far part by O(1/y). If y≤1 the full convergent Σ a⁻² is O(1)≤O(1/y). Thus the high squared coefficient envelope for the smooth complement is O(H log³(2N)); the maximal and dyadic weighted squared bounds follow as before with H replacing B⁻¹. Taking H=log(2X) on sufficiently large dyadic cells gives the same logarithmic order as the earlier inverse-log sharp cutoff, but it does not bound the smooth low term. Spatial compact support is precisely what makes the signed forward correction explicit. For small x choose a window satisfying both endpoint inequalities separately.

## 4. Falsification and next step

`EXPERIMENTS/smoothed_low_controls.py` evaluates the convolution term-by-term by exact rational integration of piecewise quadratics, independently of the divisor identity; it checks integer and fractional centers and the first out-of-domain omitted proper divisor. Finite controls are not asymptotic evidence for the low bound. A useful next mechanism must control the surviving affine contribution without assuming a bound for S_m; improving this short correction alone cannot do it. No inference to RH is recorded.
