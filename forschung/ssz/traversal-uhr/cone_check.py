"""Numerical control for FirstOrderCone.lean (no proof claim): the amplification identity
|xi|^2 = A^2 + B^2 and |xi| >= 1 for several nonnegative weight laws. Standard library only."""
import cmath, math, random

def check(name, c, d, ks):
    worst = 0.0
    for k in ks:
        xi = 1 - sum(cj * (cmath.exp(1j * k * dj) - 1) for cj, dj in zip(c, d))
        A = 1 + sum(cj * (1 - math.cos(k * dj)) for cj, dj in zip(c, d))
        B = sum(cj * math.sin(k * dj) for cj, dj in zip(c, d))
        worst = max(worst, abs(abs(xi) ** 2 - (A * A + B * B)), max(0.0, 1 - abs(xi)))
        if abs(abs(xi) - 1) < 1e-12 and (abs(A - 1) > 1e-12 or abs(B) > 1e-12):
            print('MODULUS_ONE_CHARACTERISATION', 'FAIL', name, k)
    print(f'AMPLIFIER {name}: max deviation {worst:.1e}', 'PASS' if worst < 1e-9 else 'FAIL')

random.seed(3)
ks = [0.0, 0.1, 0.7, 1.3, math.pi, 2.0 * math.pi, 5.5] + [random.uniform(-6, 6) for _ in range(40)]
check('symmetric two-site c=(1,1) d=(1,-1)', [1.0, 1.0], [1.0, -1.0], ks)
check('asymmetric c=(1,0.5) d=(1,2)', [1.0, 0.5], [1.0, 2.0], ks)
check('random 5-site nonnegative', [random.uniform(0, 1) for _ in range(5)], [random.uniform(-2, 2) for _ in range(5)], ks)
# negative control: NEGATIVE weights (the backward/anti-diffusive law) must break the bound: xi = cos k
worst = 0.0
for k in ks:
    xi = 1 - (-0.5 * (cmath.exp(1j * k) - 1)) - (-0.5 * (cmath.exp(-1j * k) - 1))
    worst = min(worst, abs(xi) - 1)
print('NEGATIVE_CONTROL negative weights c=(-0.5,-0.5): min(|xi|-1) =', f'{worst:+.3f}', '(bound must FAIL here)', 'OK' if worst < -1e-6 else 'UNEXPECTED')
