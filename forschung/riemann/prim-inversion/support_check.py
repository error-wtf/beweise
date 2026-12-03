"""Numerical controls for SquarefreeSupport.lean (no proof claim): exact identities to 1e-11,
then the size of U(X)·√X·(log X)^A for a concrete window W = u²·φ''(u), supp φ ⊂ (1,R)
(φ'' differentiated symbolically with sympy; no difference quotients, no fitting anywhere)."""
import math, sys

R = 2.0
NMAX = 2_400_000

def mobius_sieve(n):
    mu = [1] * (n + 1); mu[0] = 0
    primes = []
    is_c = bytearray(n + 1)
    for i in range(2, n + 1):
        if not is_c[i]:
            primes.append(i); mu[i] = -1
        for p in primes:
            v = i * p
            if v > n: break
            is_c[v] = 1
            if i % p == 0:
                mu[v] = 0; break
            mu[v] = -mu[i]
    return mu

# Two C∞ windows on (1,R), W = u²·φ''(u) differentiated symbolically (sympy), evaluated as Python.
#  STEP: φ = a/(a+b) (smooth step 0→1): ∫W(u)du/u = -1, i.e. NO zero moment.
#  BUMP: φ = a·b (vanishes at both ends): ∫W(u)du/u = 0, the zero moment the README requires.
# No difference quotients, no fitting anywhere.
try:
    import sympy as sp
except ImportError:
    sp = None
_u = sp.symbols('u', real=True) if sp is not None else None
_W = {}
if sp is not None:
    _a = sp.exp(-1 / (_u - 1)); _b = sp.exp(-1 / (R - _u))
    for name, ph in (('STEP', _a / (_a + _b)), ('BUMP', _a * _b)):
        _W[name] = sp.lambdify(_u, _u ** 2 * sp.diff(ph, _u, 2), 'math')
WINDOW = 'BUMP'

def W(u):
    if u <= 1.0 or u >= R or sp is None: return 0.0
    return float(_W[WINDOW](u))

def K(y):
    # K(y) = Σ_m W(m y)/m, compact support: m y ∈ (1,R)
    total = 0.0
    m = max(1, int(math.floor(1.0 / y)))
    while m * y < R:
        total += W(m * y) / m
        m += 1
    return total

def main():
    mu = mobius_sieve(NMAX)
    # 1. μ² identity on every n ≤ 20000 (exact integers)
    bad = 0
    for n in range(1, 20001):
        s = sum(mu[d] for d in range(1, int(math.isqrt(n)) + 1) if d * d <= n and n % (d * d) == 0)
        if s != mu[n] * mu[n]: bad += 1
    print('SQUARE_DIVISOR_IDENTITY', 'PASS' if bad == 0 else 'FAIL', 'n=1..20000', 'mismatches', bad)
    # 2. reindex with cutoff N: Σ μ(n)² W(n/X)/n == Σ_d μ(d)/d² · Σ_{m: d²m ≤ N} W(d² m/X)/m
    for X in (50.0, 200.0, 1000.0):
        N = int(R * X)
        lhs = sum(mu[n] * mu[n] * W(n / X) / n for n in range(1, N + 1))
        rhs = sum(mu[d] * sum(W(d * d * m / X) / m for m in range(1, N // (d * d) + 1)) / (d * d)
                  for d in range(1, int(math.sqrt(N)) + 1))
        print('REINDEX_CUTOFF', f'X={X:.0f}', f'lhs={lhs:.15g}', f'rhs={rhs:.15g}', 'PASS' if abs(lhs - rhs) < 1e-11 * max(1, abs(lhs)) else 'FAIL')
    # 3. Abel identity with f(k) = K(k²/X)/k², M(k) = Σ_{i<k} μ(i)
    X = 1000.0; D = 1000
    f = [0.0] + [K(k * k / X) / (k * k) for k in range(1, D + 1)]
    lhs = sum(mu[k] * f[k] for k in range(D + 1))
    M = [0.0] * (D + 2)
    for k in range(D + 1): M[k + 1] = M[k] + mu[k]
    rhs = M[D + 1] * f[D] - sum(M[k + 1] * (f[k + 1] - f[k]) for k in range(D))
    print('ABEL_IDENTITY', f'lhs={lhs:.15g}', f'rhs={rhs:.15g}', 'PASS' if abs(lhs - rhs) < 1e-12 * max(1, abs(lhs)) else 'FAIL')
    # 4. trivial bound check: |Σ_{k≤D} μ k f k| ≤ F(D+1) + L·D(D+1)/(2Y) with F = max|f|, L/Y = max step
    F = max(abs(v) for v in f[1:D + 1]); Lstep = max(abs(f[k + 1] - f[k]) for k in range(D))
    bound = F * (D + 1) + Lstep * D * (D + 1) / 2
    print('TRIVIAL_BOUND', f'|sum|={abs(lhs):.6g}', f'bound={bound:.6g}', 'PASS' if abs(lhs) <= bound + 1e-12 else 'FAIL')
    # 5. Two controls for the squarefree support U(X) = Σ μ(n)² W(n/X)/n (sanity, not a proof):
    #    STEP window without zero moment must produce the main term (6/π²)·∫W(u)du/u = -6/π²;
    #    BUMP window with zero moment must have no such main term (size table).
    global WINDOW
    six_over_pi2 = 6 / (math.pi * math.pi)
    for name in ('STEP', 'BUMP'):
        WINDOW = name
        for X in (1e3, 1e4, 1e5, 6e5):
            N = int(R * X)
            U = sum(mu[n] * mu[n] * W(n / X) / n for n in range(1, N + 1))
            U2 = sum(mu[d] * K(d * d / X) / (d * d) for d in range(1, int(math.sqrt(N)) + 1))
            extra = f'U+6/pi^2={U + six_over_pi2:+.3e}' if name == 'STEP' else f'sqrtX*U*log2X={U*math.sqrt(X)*math.log(X)**2:+.3e}'
            print(f'SUPPORT {name} X={X:.0e} U={U:+.6e} {extra} reduced_form_diff={abs(U - U2):.1e}')

if __name__ == '__main__':
    main()
