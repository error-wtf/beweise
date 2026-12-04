"""Numerical control for FirstOrderCone.lean (no proof claim): the two first-order lattice laws of N9,
formalized separately, plus their amplification identities and bounds.

Law D (diffusion, N9's object):  Xi(t+1) - Xi(t) = +sum_j c_j (Xi(x+d_j) - Xi(x)),  xi_D = 1 + sum c_j (e^{ik d_j} - 1)
    with c_j >= 0 and sum c_j <= 1:  |xi_D| <= 1;  |xi_D|^2 = A'^2 + B^2, A' = 1 - sum c_j (1 - cos k d_j), B = sum c_j sin k d_j.
Law A (anti-diffusion):           Xi(t+1) - Xi(t) = -sum_j c_j (Xi(x+d_j) - Xi(x)),  xi_A = 1 - sum c_j (e^{ik d_j} - 1)
    with c_j >= 0:  |xi_A| >= 1;  |xi_A|^2 = A^2 + B^2, A = 1 + sum c_j (1 - cos k d_j).
Standard library only."""
import cmath, math, random

def amplifier(c, d, k, sign):
    return 1 + sign * sum(cj * (cmath.exp(1j * k * dj) - 1) for cj, dj in zip(c, d))

def check_law(tag, c, d, ks, sign, bound):
    """bound: 'le' (|xi| <= 1 expected) or 'ge' (|xi| >= 1 expected); checks the sqNorm identity too."""
    worst = 0.0
    for k in ks:
        xi = amplifier(c, d, k, sign)
        A = 1 - sign * sum(cj * (1 - math.cos(k * dj)) for cj, dj in zip(c, d))   # law D (sign=+1): 1 - sum c(1-cos); law A (sign=-1): 1 + sum c(1-cos)
        B = sum(cj * math.sin(k * dj) for cj, dj in zip(c, d))
        worst = max(worst, abs(abs(xi) ** 2 - (A * A + B * B)))
        viol = (abs(xi) - 1.0) if bound == 'le' else (1.0 - abs(xi))
        worst = max(worst, max(0.0, viol))
    print(f'AMPLIFIER {tag}: max deviation {worst:.1e}', 'PASS' if worst < 1e-9 else 'FAIL')

random.seed(3)
ks = [0.0, 0.1, 0.7, 1.3, math.pi, 2.0 * math.pi, 5.5] + [random.uniform(-6, 6) for _ in range(40)]
# Law D (theorems need c_j >= 0 and sum c_j <= 1):
check_law('D symmetric two-site c=(0.5,0.5) d=(1,-1) sum=1', [0.5, 0.5], [1.0, -1.0], ks, +1, 'le')
check_law('D asymmetric c=(0.6,0.3) d=(1,2) sum=0.9', [0.6, 0.3], [1.0, 2.0], ks, +1, 'le')
w5 = [random.uniform(0, 1) for _ in range(5)]; w5 = [x / sum(w5) * 0.95 for x in w5]   # sum = 0.95
check_law('D random 5-site nonnegative sum=0.95', w5, [random.uniform(-2, 2) for _ in range(5)], ks, +1, 'le')
# Law D at the boundary sum c = 1: |xi| = 1 also at k = pi (xi_D = cos k = -1, standing mode, zero group velocity) -- the strict hypothesis sum c < 1 in diffusion_modulusOne excludes exactly this.
for k in (math.pi,):
    xi = amplifier([0.5, 0.5], [1.0, -1.0], k, +1)
    S = sum(cj * (1 - math.cos(k * dj)) for cj, dj in zip([0.5, 0.5], [1.0, -1.0]))
    print(f'D boundary sum=1, k=pi: xi = {xi.real:+.4f}, |xi| = {abs(xi):.6f}, sum c(1-cos) = {S:.4f}  (modulus one WITHOUT A\'=1: strict hypothesis necessary)', 'OK' if abs(abs(xi) - 1) < 1e-12 and S > 1 else 'UNEXPECTED')
# Law A (anti-diffusion): the former 'firstOrder*' theorems.
check_law('A symmetric two-site c=(1,1) d=(1,-1)', [1.0, 1.0], [1.0, -1.0], ks, -1, 'ge')
check_law('A asymmetric c=(1,0.5) d=(1,2)', [1.0, 0.5], [1.0, 2.0], ks, -1, 'ge')
check_law('A random 5-site nonnegative', [random.uniform(0, 1) for _ in range(5)], [random.uniform(-2, 2) for _ in range(5)], ks, -1, 'ge')
# Negative control for law D: sum c = 2 > 1 (explicit-Euler instability) must break |xi| <= 1.
worst = 0.0
for k in ks:
    xi = amplifier([1.0, 1.0], [1.0, -1.0], k, +1)
    worst = max(worst, abs(xi) - 1.0)
print('NEGATIVE_CONTROL law D with sum c = 2 (c=(1,1)): max(|xi|-1) =', f'{worst:+.3f}', '(bound |xi|<=1 must FAIL here)', 'OK' if worst > 1e-6 else 'UNEXPECTED')
# Negative control for law A: NEGATIVE weights (backward law) must break the bound |xi| >= 1: xi = cos k
worst = 0.0
for k in ks:
    xi = amplifier([-0.5, -0.5], [1.0, -1.0], k, -1)
    worst = min(worst, abs(xi) - 1.0)
print('NEGATIVE_CONTROL law A negative weights c=(-0.5,-0.5): min(|xi|-1) =', f'{worst:+.3f}', '(bound must FAIL here)', 'OK' if worst < -1e-6 else 'UNEXPECTED')
