"""Stationäre Laufzeitkarte und inverse Zentralstreuung. Nur Python-Standardbibliothek."""
from math import cos, exp, fsum, hypot, isfinite, log, pi, sin, sqrt


def timing(p, m):
    """Liefert beta, D und eta. Gemeinsame Zeitskala fällt weg."""
    if not all(isfinite(x) and x > 0 for x in (p, m)):
        raise ValueError("Zwei positive, endliche Zeiten erforderlich")
    scale = max(p, m)
    a, b = p / scale, m / scale
    eta = (log(p) - log(m)) / 2
    return (a - b) / (a + b), 2 * (sqrt(p)/sqrt(scale)) * (sqrt(m)/sqrt(scale)) / (a+b), eta


def aberration(p, m, direction):
    """Passiver Boost. Form mit positiven Summanden für achsennahe Strahlen."""
    x, y, z = direction
    if not abs(hypot(x, y, z) - 1) < 1e-12 or abs(x) > 1:
        raise ValueError("Einheitsrichtung erforderlich")
    _, D, _ = timing(p, m)
    scale = max(p, m)
    a, b = p/scale, m/scale
    left, right = a*(1-x), b*(1+x)
    d = left + right
    if not d:
        raise ArithmeticError("Laufzeitverhältnis außerhalb des Zahlenbereichs")
    return (right-left)/d, D*(a+b)*y/d, D*(a+b)*z/d


def midpoint(f, end, n):
    if n < 1:
        raise ValueError("Mindestens eine Stützstelle erforderlich")
    step = end/n
    return step * fsum(f((i+0.5)*step) for i in range(n))


def bend(excess, b, n=512):
    """excess(rho) = F(rho)-1. Substitution rho=b/cos(t)."""
    if not b > 0:
        raise ValueError("b muss positiv sein")
    return 2*midpoint(lambda t: excess(b/cos(t)), pi/2, n)


def invert(alpha, rho, n=512, step=1e-4):
    """Rekonstruiert F-1 durch zentrale Differenz nach log(rho), mit vollständigem Fernfeld."""
    if not (rho > 0 and step > 0):
        raise ValueError("Positiver Radius und positiver Differenzschritt erforderlich")
    def integral(r):
        return midpoint(lambda t: alpha(r/cos(t))/cos(t), pi/2, n)
    return (integral(rho*exp(-step))-integral(rho*exp(step)))/(2*pi*step)


def impact_sq(cross_section, theta, anchor, b_anchor, n=2048):
    """Ein fallender Ast. Der Anker ist eine zusätzliche Messung."""
    if not (0 < theta <= anchor <= pi and b_anchor >= 0):
        raise ValueError("Erforderlich sind 0 < θ ≤ θ₀ ≤ π und b₀ ≥ 0")
    return b_anchor**2 + 2*midpoint(lambda x: sin(theta+x)*cross_section(theta+x),
                                   anchor-theta, n)


if __name__ == '__main__':
    print("Synthetische Daten, Radien in Einheiten von GM/c²")
    print("rho      F-1 gesetzt     F-1 invers    Betrag des Fehlers")
    def profile(r):
        return 2/r + (15/2 + 0.1)/r**2
    for radius in (15, 30, 60, 120):
        value = invert(lambda b: bend(profile, b, 256), radius, 256)
        print(f"{radius:3}   {profile(radius):14.9f} {value:14.9f}   {abs(value-profile(radius)):.3g}")
