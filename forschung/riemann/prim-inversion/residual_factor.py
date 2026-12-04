"""Exact and numeric controls for ResidualFactor.lean / RH-01 / RH-02 (no proof claim, no fitting).
Local coefficient facts, the diagonal convolution, the global convolution over divisor sums
(S = {2,3} as in ENDPUNKT.md and S = {2,3,5,7} as in the new mandate), the residual bound
R_p <= 1 + 15 p^(-3/2), the diagonal/residual splitting of D(H), and the residual moment.
Standard library only; all coefficient identities are exact integers."""
import math
from fractions import Fraction

def primes_upto(n):
    s = bytearray([1]) * (n + 1); s[0:2] = b'\0\0'
    for i in range(2, int(n ** 0.5) + 1):
        if s[i]: s[i * i::i] = bytearray(len(s[i * i::i]))
    return [i for i in range(2, n + 1) if s[i]]

def c_loc(i, j):
    if i == 0 and j == 0: return 1
    return math.comb(i + j - 2, i - 1) if i >= 1 and j >= 1 else 0

def r_loc(i, j):
    return c_loc(i, j) - (c_loc(i - 1, j - 1) if i >= 1 and j >= 1 else 0)

def factorize(n):
    f = {}
    d = 2
    while d * d <= n:
        while n % d == 0: f[d] = f.get(d, 0) + 1; n //= d
        d += 1
    if n > 1: f[n] = f.get(n, 0) + 1
    return f

def global_coeffs(N, S):
    """c(u,v) and r(u,v) per ENDPUNKT: product over p not in S of local factors, only if the
    prime supports outside S coincide and are coprime to P = prod S."""
    P = 1
    for p in S: P *= p
    F = [factorize(n) for n in range(N + 1)]
    def ok(f):
        return all(p not in S for p in f)
    c = {}; r = {}
    for u in range(1, N + 1):
        fu = F[u]
        if not ok(fu): continue
        for v in range(1, N + 1):
            fv = F[v]
            if not ok(fv) or fu.keys() != fv.keys(): continue
            cu = 1; ru = 1
            for p in fu:
                i, j = fu[p], fv[p]
                cu *= c_loc(i, j); ru *= r_loc(i, j)
            c[(u, v)] = cu; r[(u, v)] = ru
    return c, r

def main():
    # 1. local facts (exact)
    N = 14
    assert all(r_loc(i, j) >= 0 for i in range(N) for j in range(N))
    assert r_loc(0, 0) == 1 and r_loc(1, 1) == 0 and r_loc(1, 2) == 1 and r_loc(2, 1) == 1 and r_loc(2, 2) == 1
    assert all(i + j >= 3 for i in range(N) for j in range(N) if (i, j) != (0, 0) and r_loc(i, j) != 0)
    assert all(c_loc(i, j) == sum(r_loc(i - k, j - k) for k in range(min(i, j) + 1)) for i in range(N) for j in range(N))
    print('LOCAL facts PASS: r>=0, r(0,0)=1, r(1,1)=0, degree>=3, c(i,j)=sum_k r(i-k,j-k) for i,j<%d' % N)
    print('R_p truncated (total degree<=5):', [(i, j, r_loc(i, j)) for i in range(5) for j in range(5) if r_loc(i, j) and i + j <= 5])
    # 2. global convolution c(u,v) = sum_{d | gcd(u,v)} r(u/d, v/d), exact, two initial classes
    for S in ((2, 3), (2, 3, 5, 7)):
        N = 160
        c, r = global_coeffs(N, S)
        bad = 0
        for (u, v), cu in c.items():
            g = math.gcd(u, v)
            tot = 0
            d = 1
            while d * d <= g:
                if g % d == 0:
                    tot += r.get((u // d, v // d), 0)
                    if d * d != g: tot += r.get((u // (g // d), v // (g // d)), 0)
                d += 1
            if tot != cu: bad += 1
        nz = sum(1 for x in r.values() if x != 0)
        print(f'GLOBAL convolution S={S}: pairs={len(c)} mismatches={bad} residual nonzero={nz}', 'PASS' if bad == 0 else 'FAIL')
    # 3. residual bound on the critical diagonal and summability of the excess
    PR = primes_upto(10 ** 6)
    mx = 0.0; s32 = 0.0; logR = 0.0; worst_p = None
    for p in PR:
        if p < 5: continue
        t = p ** -0.5
        R = 1 + t ** 3 * (2 - t) / (1 - 2 * t)
        ratio = (R - 1) / (p ** -1.5)
        if ratio > mx: mx, worst_p = ratio, p
        assert R <= 1 + 15 * p ** -1.5 + 1e-12, p
        s32 += p ** -1.5; logR += math.log(R)
    print(f'RESIDUAL bound R_p<=1+15p^-3/2 PASS for 5<=p<=1e6; max (R_p-1)/p^-3/2 = {mx:.3f} at p={worst_p}')
    print(f'SUM p^-3/2 (p<1e6) = {s32:.6f}  -> Pi R_p <= exp(15*{s32:.4f}) = {math.exp(15 * s32):.1f}  [crude];  actual Pi R_p (p<1e6) = {math.exp(logR):.6f}')
    # 4. diagonal/residual splitting of D(H): D(H) = sum_{d<=H} R(H/d)/d with R(Y)=sum_{u,v<=Y} r(u,v)/sqrt(uv)
    S = (2, 3); N = 1500
    c, r = global_coeffs(N, S)
    import array
    items = sorted(r.items())
    RY = [0.0] * (N + 1); acc = 0.0
    for Y in range(1, N + 1):   # R(Y) = sum_{u,v<=Y} r(u,v)/sqrt(uv), restricted to the box
        acc = sum(rv / math.sqrt(u * v) for (u, v), rv in items if u <= Y and v <= Y); RY[Y] = acc
    sqf6 = [False] * (N + 1)
    for d in range(1, N + 1):
        f = factorize(d)
        sqf6[d] = bool(all(e == 1 for e in f.values()) and d % 2 and d % 3)
    for H in (100, 300, 1000, 1500):
        Dh = sum(cu / math.sqrt(u * v) for (u, v), cu in c.items() if u <= H and v <= H)
        split = sum(RY[H // d] / d for d in range(1, H + 1) if sqf6[d] or d % 6 == 1 or d % 6 == 5)  # (d,P)=1, P=6
        split = sum(RY[H // d] / d for d in range(1, H + 1) if math.gcd(d, 6) == 1)
        diag_lower = sum(1 / d for d in range(1, H + 1) if sqf6[d])
        print(f'D({H}) direct={Dh:.4f}  split={split:.4f}  R(H)={RY[H]:.4f}  diag-lower~{diag_lower:.4f}  log H={math.log(H):.4f}')
    # 5. residual moment: log Pi_p R_p(p^-s,p^-s) growth for s = 1-sigma (sigma = 0.7 -> diverges, 0.65 -> ?), primes up to 1e6
    for S_, sigma in (((2, 3), 0.5), ((2, 3), 0.55), ((2, 3), 0.6), ((2, 3, 5, 7), 0.6), ((2, 3, 5, 7), 0.65), ((2, 3, 5, 7), 0.70)):
        s = 1 - sigma; tot1 = 0.0; tot2 = 0.0; pmin = max(S_) + 1
        p1 = next(q for q in PR if q > max(S_))
        local_ok = 2 * p1 ** -s < 1
        for p in PR:
            if p <= max(S_): continue
            x = p ** -s
            e = x ** 3 * (2 - x) / (1 - 2 * x) if 2 * x < 1 else float('inf')
            if p <= 10 ** 4: tot1 += e
            tot2 += e
        print(f'moment S={S_} sigma={sigma}: local convergence at p={p1}: {local_ok}; sum_{{p<=1e4}}(R_p-1)={tot1:.4f}  sum_{{p<=1e6}}={tot2:.4f}  growth x{tot2 / tot1 if tot1 else float("nan"):.3f}  (needs 2 p1^-s<1 and 3(1-sigma)>1)')
    # 6. power estimate on the box: sum_{uv>L} r/(uv) <= R_sigma * L^-sigma
    N = 400; sigma = 0.6; L = 50
    c, r = global_coeffs(N, S)
    Rsig = sum(rv / (u * v) ** (1 - sigma) for (u, v), rv in r.items())
    tail = sum(rv / (u * v) for (u, v), rv in r.items() if u * v > L)
    print(f'POWER estimate (box u,v<={N}): tail(uv>{L})={tail:.6f}  R_sigma*L^-sigma={Rsig * L ** -sigma:.6f}', 'PASS' if tail <= Rsig * L ** -sigma + 1e-12 else 'FAIL')

if __name__ == '__main__':
    main()
