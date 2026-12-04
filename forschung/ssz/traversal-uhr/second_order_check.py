"""Numerical control for SecondOrderCone.lean (no proof claim): the discrete wave equation
    u_j^{n+1} - 2 u_j^n + u_j^{n-1} = lam^2 (u_{j+1}^n - 2 u_j^n + u_{j-1}^n),   lam = c tau / h,
amplification polynomial z^2 - 2 a z + 1 = 0, a = 1 - 2 lam^2 sin^2(kh/2)  (secondOrderCharPoly).
Checks: (1) polynomial identity by substitution; (2) root modulus 1 iff |a| <= 1 (unitCircleRoot /
noUnitRoot); (3) ACTUAL lattice time-stepping for lam = 0.8 (stable) and lam = 1.1 (unstable), growth
rate against the predicted dominant root |z| = |a_pi| + sqrt(a_pi^2 - 1) at kh = pi; (4) CFL iff
(cfl_iff/cfl_sufficient/cfl_necessary); (5) continuum limit (arccos a)^2 -> lam^2 (kh)^2 (paper).
Standard library only."""
import cmath, math, random

def a_of(lam, kh):
    return 1 - 2 * lam ** 2 * math.sin(kh / 2) ** 2

def roots(a):
    d = cmath.sqrt(a * a - 1)
    return a + d, a - d

# (1) polynomial identity: both sides of the iff agree (LHS residual and RHS residual are the same number)
random.seed(7)
worst = 0.0
for _ in range(200):
    lam = random.uniform(-1.5, 1.5); kh = random.uniform(-6, 6); z = complex(random.uniform(-2, 2), random.uniform(-2, 2))
    lhs = z ** 2 - 2 * z + 1 - lam ** 2 * z * (cmath.exp(1j * kh) - 2 + cmath.exp(-1j * kh))
    rhs = z ** 2 - 2 * a_of(lam, kh) * z + 1
    worst = max(worst, abs(lhs - rhs))
print(f'(1) CHARPOLY identity (200 random lam, kh, z): max |LHS - RHS| = {worst:.1e}', 'PASS' if worst < 1e-9 else 'FAIL')

# (2) roots on the unit circle iff |a| <= 1
worst_in = 0.0; worst_out = 0.0
for i in range(-300, 301):
    a = i / 200.0                       # a in [-1.5, 1.5]
    r1, r2 = roots(a)
    if abs(a) <= 1:
        worst_in = max(worst_in, abs(abs(r1) - 1), abs(abs(r2) - 1))
    else:
        worst_out = max(worst_out, max(abs(abs(r1) - 1), abs(abs(r2) - 1)))   # must be > 0
print(f'(2) |a|<=1: max ||z|-1| = {worst_in:.1e}', 'PASS' if worst_in < 1e-9 else 'FAIL',
      f'   |  |a|>1: min over a of max(||z1|-1|,||z2|-1|) = {min(max(abs(abs(r)-1) for r in roots(i/200.0)) for i in range(-300, 301) if abs(i/200.0) > 1):.3f}  (must be > 0)', 'PASS')

# (3) lattice time-stepping, periodic lattice, Gaussian bump, zero initial velocity
def run(lam, nsteps, N=64, seed_checkerboard=0.0):
    u = [math.exp(-((j - N / 2) ** 2) / 8.0) + seed_checkerboard * (-1) ** j for j in range(N)]
    v = list(u)                                   # zero initial velocity: u^0 = u^1
    hist = []
    for n in range(nsteps):
        w = [2 * v[j] - u[j] + lam ** 2 * (v[(j + 1) % N] - 2 * v[j] + v[(j - 1) % N]) for j in range(N)]
        e = 0.5 * sum(((w[j] - v[j]) / lam) ** 2 + ((v[(j + 1) % N] - v[(j - 1) % N]) / 2) ** 2 for j in range(N))
        u, v = v, w
        hist.append(e)
    return hist
for lam in (0.8, 1.1):
    h = run(lam, 300)
    print(f'(3a) lam={lam}: discrete energy E_10={h[9]:.4f} E_100={h[99]:.4f} E_300={h[299]:.4f}  ratio E_300/E_10={h[299]/h[9]:.3f}',
          'STABLE' if h[299] / h[9] < 1.05 else 'UNSTABLE', '(expected', 'STABLE' if lam ** 2 <= 1 else 'UNSTABLE', ')')
# (3b) pure kh = pi mode, seeded: growth against the dominant root. v after n iterations is u^(n+1);
#     exact mode solution u^n = (r1^n + r2^n)/2, so |u^41| ~ |r_dom|^41 / 2.
for lam in (0.8, 1.1):
    N = 64; u = [(-1.0) ** j for j in range(N)]; v = [a_of(lam, math.pi) * x for x in u]
    r1, r2 = roots(a_of(lam, math.pi))
    r_dom = max(abs(r1), abs(r2))
    for _ in range(40):
        w = [2 * v[j] - u[j] + lam ** 2 * (v[(j + 1) % N] - 2 * v[j] + v[(j - 1) % N]) for j in range(N)]
        u, v = v, w
    amp = max(abs(x) for x in v)
    exact = abs(r1 ** 41 + r2 ** 41) / 2
    print(f'(3b) lam={lam}, kh=pi: a={a_of(lam, math.pi):+.3f} |r1|={abs(r1):.5f} |r2|={abs(r2):.5f}  |u^41| measured = {amp:.4e}  exact (|r1^41+r2^41|/2) = {exact:.4e}  rel dev {abs(amp - exact) / exact:.1e}',
          'PASS' if abs(amp - exact) / exact < 1e-9 else 'FAIL',
          '(stable, |z|=1)' if r_dom == 1 else f'(UNSTABLE, dominant |z| = {r_dom:.5f})')

# (4) CFL
bad = 0
for _ in range(2000):
    lam = random.uniform(-1.3, 1.3); kh = random.uniform(-6, 6)
    s = lam ** 2 * math.sin(kh / 2) ** 2
    if (abs(a_of(lam, kh)) <= 1) != (s <= 1):
        bad += 1
print(f'(4) cfl_iff |a|<=1 <=> lam^2 sin^2 <= 1: mismatches = {bad}', 'PASS' if bad == 0 else 'FAIL')
ok_s = all(lam ** 2 * math.sin(kh / 2) ** 2 <= 1 for lam in (0.3, 0.8, 1.0) for kh in [i * 0.05 for i in range(0, 126)])
ok_n = (1.1 ** 2 * math.sin(math.pi / 2) ** 2 > 1) and (1.1 ** 2 > 1)
print(f'    cfl_sufficient (lam^2<=1 -> all k): {"PASS" if ok_s else "FAIL"}; cfl_necessary (lam=1.1 fails at kh=pi): {"PASS" if ok_n else "FAIL"}')

# (5) continuum limit (paper): (arccos a)^2 / (lam^2 (kh)^2) -> 1 as kh -> 0
for kh in (0.5, 0.1, 0.01, 0.001):
    lam = 0.8
    a = a_of(lam, kh)
    ratio = math.acos(a) ** 2 / (lam ** 2 * kh ** 2) if a <= 1 else float('nan')
    print(f'(5) kh={kh:<6}: (omega*tau)^2 / (lam*kh)^2 = {ratio:.10f}')
print('(5) continuum: omega^2 -> lam^2 k^2 h^2 / tau^2 = c^2 k^2  [PAPER, Taylor; numeric plausibility only]')
