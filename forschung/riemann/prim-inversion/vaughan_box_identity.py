"""Exact box/full identity for the Vaughan product kernel, and the Mellin transform of the moving box (RH line).

Part 1 (exact, rational arithmetic).  K_W(y) = sum_{c>=1} W(cy)/c with W supported in [1, beta], R >= beta, X > R, V = sqrt(R X):
    F(X) = sum_{a,b>=1} mu(a)mu(b)/(ab) K_W(ab/X) = sum_n (mu*mu*1)(n)/n W(n/X) = sum_n mu(n)/n W(n/X) =: T_W(X)
    B(X) = sum_{a,b<=V} mu(a)mu(b)/(ab) K_W(ab/X)   = -T_W(X)   for X > R, hence F(X) = -B(X) EXACTLY and F - B = 2 T_W.
  Proof: n = abc. F has inner weight sum_{abc=n} mu(a)mu(b) = mu(n). The region a>V,b>V needs n > V^2 = R X >= beta X (outside the
  support); the region a>V,b<=V (and symmetric) has weight sum_{a|n, a>V} mu(a) sum_{c|n/a} mu(n/(ac)) = mu(n)[n>V], and for X > R
  the support [X, beta X] lies above V = sqrt(R X). So F = B + 2 T_W.
  This is a property of the special kernel (Mellin K_W = zeta(1+z) Mellin W) -- NOT of a general test function K.
Part 2 (numerical, mpmath).  Moving box B_K(X) = sum_{a,b<=C sqrt X} mu(a)mu(b)/(ab) K(ab/X), Re z > 0:
    int_0^inf B_K(X) X^{-z-1} dX = sum_{a,b} mu(a)mu(b)/(ab)^{1+z} int_0^{C^2 min(a/b,b/a)} K(u) u^{z-1} du.
  Verified two ways: (i) the integration region [1/4, 400] in closed form on both sides (checks the substitution), (ii) the full
  formula against the truncated integral plus the closed-form tail (checks absolute convergence / Fubini for Re z > 0).
"""
import math
from fractions import Fraction as Fr
import mpmath as mp

mp.mp.dps = 15


def mobius(N):
    mu = [1] * (N + 1); mu[0] = 0
    for p in range(2, N + 1):
        if mu[p] == 1 and all(p % q for q in range(2, p)):
            for k in range(p, N + 1, p): mu[k] *= -1
            for k in range(p * p, N + 1, p * p): mu[k] = 0
    return mu


def Wpoly(y):                       # W on [1, 2]: W(1) = 1, W(2) = 0 (so the X <= R counterexample is visible)
    return (2 - y) * (y + 1)


def T_W(X, mu, R=Fr(2)):
    return sum(Fr(mu[n], n) * Wpoly(Fr(n) / X) for n in range(math.ceil(X), math.floor(2 * X) + 1) if X <= n <= 2 * X)


def F_KW(X, mu):
    total = Fr(0)
    for n in range(math.ceil(X), math.floor(2 * X) + 1):
        if not (X <= n <= 2 * X): continue
        w = Fr(0)
        for a in range(1, n + 1):
            if n % a: continue
            for b in range(1, n // a + 1):
                if (n // a) % b: continue
                w += mu[a] * mu[b]
        total += w * Wpoly(Fr(n) / X) / n
    return total


def B_KW(X, mu, R=Fr(2)):
    V2 = R * X
    total = Fr(0)
    a = 1
    while a * a <= V2:
        b = 1
        while b * b <= V2:
            ab = a * b
            lo, hi = X / ab, 2 * X / ab
            c = math.ceil(lo)
            while c <= hi:
                total += Fr(mu[a] * mu[b], ab * c) * Wpoly(Fr(ab * c) / X)
                c += 1
            b += 1
        a += 1
    return total


from fractions import Fraction as Fr
import mpmath as mp

mp.mp.dps = 15


def mobius(N):
    mu = [1] * (N + 1); mu[0] = 0
    for p in range(2, N + 1):
        if mu[p] == 1 and all(p % q for q in range(2, p)):
            for k in range(p, N + 1, p): mu[k] *= -1
            for k in range(p * p, N + 1, p * p): mu[k] = 0
    return mu


def Wpoly(y):                       # W on [1, 2]: W(1) = 1, W(2) = 0 (so the X <= R counterexample is visible)
    return (2 - y) * (y + 1)


def T_W(X, mu, R=Fr(2)):
    return sum(Fr(mu[n], n) * Wpoly(Fr(n) / X) for n in range(math.ceil(X), math.floor(2 * X) + 1) if X <= n <= 2 * X)


def F_KW(X, mu):
    total = Fr(0)
    for n in range(math.ceil(X), math.floor(2 * X) + 1):
        if not (X <= n <= 2 * X): continue
        w = Fr(0)
        for a in range(1, n + 1):
            if n % a: continue
            for b in range(1, n // a + 1):
                if (n // a) % b: continue
                w += mu[a] * mu[b]
        total += w * Wpoly(Fr(n) / X) / n
    return total


def B_KW(X, mu, R=Fr(2)):
    V2 = R * X
    total = Fr(0)
    a = 1
    while a * a <= V2:
        b = 1
        while b * b <= V2:
            ab = a * b
            lo, hi = X / ab, 2 * X / ab
            c = math.ceil(lo)
            while c <= hi:
                total += Fr(mu[a] * mu[b], ab * c) * Wpoly(Fr(ab * c) / X)
                c += 1
            b += 1
        a += 1
    return total


def box_kernel(K, X, mu, C, bound=10 ** 6):
    """sum_{a,b <= C sqrt X} mu(a)mu(b)/(ab) K(ab/X) for a general kernel K (list of rational values keyed by ab/X is not
    available, so K is given as a callable on Fractions); returns a float."""
    V = C * math.sqrt(X)
    total = 0.0
    for a in range(1, int(V) + 1):
        for b in range(1, int(V) + 1):
            total += mu[a] * mu[b] / (a * b) * K(Fraction(a * b) / X)
    return total


def part1():
    mu = mobius(60)
    print('== Part 1: exact identity for K_W(y) = sum_c W(cy)/c, W = (2-y)(y+1) on [1,2] (R = 2), rational arithmetic')
    ok = True
    for X in (Fr(5, 2), Fr(3), Fr(7, 2), Fr(4), Fr(6), Fr(10)):
        t, f, b = T_W(X, mu), F_KW(X, mu), B_KW(X, mu)
        good = (f == t) and (b == -t)
        ok &= good
        print(f'   X={X}:  T_W={float(t):+.6f}  F_KW={float(f):+.6f}  B_KW={float(b):+.6f}  F=T_W:{f == t}  B=-T_W:{b == -t}')
    print('   counterexample X = 1 <= R (V = sqrt 2 > X):', end=' ')
    t, b = T_W(Fr(1), mu), B_KW(Fr(1), mu)
    print(f'T_W={float(t):+.6f} B_KW={float(b):+.6f}  B=-T_W:{b == -t}   (identity needs X > R)')
    print('   general-kernel control: K(y) = W(y)/y^2 on [1,2] (no zeta(1+z) factor), X = 6, same box a,b <= sqrt(2X):')
    K = lambda y: float(Wpoly(y) / y ** 2) if 1 <= y <= 2 else 0.0
    X = 6
    fk = sum(mu[a] * mu[b] / (a * b) * K(Fr(a * b) / X) for a in range(1, 13) for b in range(1, 13))
    bk = sum(mu[a] * mu[b] / (a * b) * K(Fr(a * b) / X) for a in range(1, 4) for b in range(1, 4))
    print(f'      F_K={fk:+.6f}  B_K={bk:+.6f}  F_K+B_K={fk + bk:+.6f}  (nonzero: the identity is special to K_W)')
    ok &= (fk + bk) != 0
    print('PART1_EXACT_IDENTITY', 'PASS' if ok else 'FAIL')
    return ok


def part2():
    print('== Part 2: moving box Mellin formula, C = 2, K = W on [1,2], z = 1.0 + 0.7i (Re z > 0)', flush=True)
    z = mp.mpc(1.0, 0.7); C = 2; X0, X1 = mp.mpf(1) / 4, mp.mpf(400)
    mu = mobius(4000)
    def Wf(y):                                   # float version
        return (2 - y) * (y + 1) if 1 <= y <= 2 else 0.0
    A = lambda u: -(u ** (z + 2)) / (z + 2) + (u ** (z + 1)) / (z + 1) + 2 * u ** z / z        # antiderivative of W(u) u^{z-1}
    def B_K(X):
        V = C * math.sqrt(X); n = int(V + 1e-12); total = 0.0
        for a in range(1, n + 1):
            ma = mu[a]
            if not ma: continue
            for b in range(1, n + 1):
                mb = mu[b]
                if not mb: continue
                y = a * b / X
                if 1 <= y <= 2:
                    total += ma * mb / (a * b) * Wf(y)
        return total
    def breakpoints(Xmax, nmax):        # membership changes at X = (n/2)^2; kernel support edges at X = ab (jump, W(1) != 0) and ab/2
        pts = {mp.mpf(n * n) / 4 for n in range(1, 2 * nmax + 2)}
        pts |= {mp.mpf(a * b) for a in range(1, nmax + 1) for b in range(1, nmax + 1)}
        pts |= {mp.mpf(a * b) / 2 for a in range(1, nmax + 1) for b in range(1, nmax + 1)}
        return sorted(x for x in pts if X0 < x < Xmax)
    def integral(Xmax, nmax):
        total = mp.mpc(0); last = X0
        for x in breakpoints(Xmax, nmax) + [Xmax]:
            total += mp.quad(lambda X: B_K(float(X)) * X ** (-z - 1), [last, x]); last = x
        return total
    lhs = integral(X1, 40)
    print(f'   LHS  int_[1/4,400] B_K(X) X^(-z-1) dX (quadrature, pieces between all jump/kink points) = {mp.nstr(lhs, 12)}', flush=True)
    rhs = mp.mpc(0)
    n = 40
    for a in range(1, n + 1):
        for b in range(1, n + 1):
            xlo = max(X0, mp.mpf(a * a) / 4, mp.mpf(b * b) / 4, mp.mpf(a * b) / 2)
            xhi = min(X1, a * b)            # support 1 <= ab/X <= 2  <=>  ab/2 <= X <= ab
            if xlo >= xhi: continue
            rhs += mu[a] * mu[b] / (a * b) * (a * b) ** (-z) * (A(a * b / xlo) - A(a * b / xhi))   # int W(ab/X) X^{-z-1} dX in closed form
    print(f'   RHS  same region in closed form sum mu(a)mu(b)/(ab) (ab)^-z [A]     = {mp.nstr(rhs, 12)}   |LHS-RHS| = {mp.nstr(abs(lhs - rhs), 3)}', flush=True)
    step1 = abs(lhs - rhs) < 1e-8 * max(1, abs(lhs))
    # full formula on a smaller domain: X in [1/4, 25] plus closed-form tail, pairs a,b <= M
    X1b = mp.mpf(25); M = 1200
    lhs_b = integral(X1b, 10)
    tail = mp.mpc(0); rhs_full = mp.mpc(0)
    for a in range(1, M + 1):
        ma = mu[a]
        for b in range(1, M + 1):
            mb = mu[b]
            if not (ma and mb): continue
            t = 4 * (min(a, b) / max(a, b))
            if t > 1:
                rhs_full += ma * mb / (a * b) ** (1 + z) * (A(min(2, t)) - A(1))
            xlo = max(X1b, mp.mpf(a * a) / 4, mp.mpf(b * b) / 4, mp.mpf(a * b) / 2)
            xhi = a * b
            if xlo < xhi:
                tail += ma * mb / (a * b) * (a * b) ** (-z) * (A(a * b / xlo) - A(a * b / xhi))
    lhs_full = lhs_b + tail
    rel = abs(lhs_full - rhs_full) / abs(rhs_full)
    print(f'   full: LHS([1/4,25] quadrature + closed-form tail, a,b<={M}) = {mp.nstr(lhs_full, 12)}', flush=True)
    print(f'         RHS sum_{{a,b<={M}}} mu mu/(ab)^(1+z) int_0^{{4 min(a/b,b/a)}} K u^(z-1) du = {mp.nstr(rhs_full, 12)}', flush=True)
    print(f'         relative difference = {mp.nstr(rel, 3)}  (tail beyond X = 25 from pairs a,b <= {M}, ratio <= 4; it is ~1e-6 here)', flush=True)
    step2 = rel < 1e-5
    print('PART2_MOVING_BOX_MELLIN', 'PASS' if (step1 and step2) else 'FAIL', flush=True)
    return step1 and step2


if __name__ == '__main__':
    ok1 = part1()
    ok2 = part2()
    print('VAUGHAN_BOX_IDENTITY', 'PASS' if (ok1 and ok2) else 'FAIL')
    raise SystemExit(0 if (ok1 and ok2) else 1)
