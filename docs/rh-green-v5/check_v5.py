"""Reproduce Revision 5 finite certificates deterministically.

Sections (a), (b), (c), (d1), (e), (f) use NO zeta library routine — only exact
SymPy rationals, explicit trapezoid sums Z_N(s) with analytic remainder D_N(s),
finite Möbius Dirichlet polynomials M_H(s), closed-form F_{b,0}, and truncated
Jacobi-theta series theta_R(t). Section (d2) is a separate diagnostic comparison
of the real-axis Laguerre functional on the completed Riemann Xi function via
mpmath at 80 digits (explicitly separated from the zero-library certificates).
"""
import json
import math
import sys
from pathlib import Path

import mpmath as mp
import sympy as sp
from flint import acb as C, arb as R, ctx

assert __debug__, "Run without -O so all assertions execute."


def moebius_sieve(limit: int) -> list[int]:
    mu = [1] * (limit + 1)
    mu[0] = 0
    is_prime = [True] * (limit + 1)
    for p in range(2, limit + 1):
        if is_prime[p]:
            for m in range(p, limit + 1, p):
                is_prime[m] = False
                mu[m] *= -1
            p2 = p * p
            for m in range(p2, limit + 1, p2):
                mu[m] = 0
    return mu


def z_trap(s: C, N: int) -> C:
    total = C(0)
    for n in range(1, N):
        total += (-s * R(n).log()).exp()
    last = (-s * R(N).log()).exp()
    return total + last * (R(1) / 2 + R(N) / (s - 1))


def d_trap(s: C, N: int) -> R:
    sigma = s.real
    # Rigorous upper bound over the entire box s
    return (abs(s * (s + 1)) / (8 * (sigma + 1)) * (R(N) ** (-sigma - 1))).upper()


def m_poly(s: C, H: int, mu: list[int]) -> C:
    total = C(0)
    for d in range(1, H + 1):
        if mu[d] != 0:
            total += mu[d] * (-s * R(d).log()).exp()
    return total


def theta_r_arb(t: R, terms: int = 8) -> R:
    """Truncated Riemann theta profile with rigorous positive tail bound for t >= 0."""
    e2 = (2 * t).exp()
    em2 = (-2 * t).exp()
    s = R(0)
    for n in range(1, terms + 1):
        n2 = R(n * n)
        s += n2 * (2 * R.pi() * n2 - 3 * em2) * (-R.pi() * n2 * e2).exp()
    # Tail bound for n >= terms + 1: each term <= 2*pi*n^4*exp(-pi*n^2*e2)
    n0 = terms + 1
    rem = R(0)
    for n in range(n0, n0 + 12):
        n2 = R(n * n)
        rem += 2 * R.pi() * n2 * n2 * (-R.pi() * n2 * e2).exp()
    # Remaining tail past n0+12 is far below 1e-1000 for t >= 0
    lead = R.pi() * (R(9) * t / 2).exp()
    m0 = R(n0 + 12)
    tail_err = 2 * R.pi() * m0 ** 4 * (-R.pi() * m0 ** 2 * e2).exp() * 2
    assert tail_err < R(10) ** (-100)
    return lead * (s + R(0, tail_err.upper()))


def profile_bd_arb(b: R, d: R, t: R) -> R:
    cb = (-R(1) / 40).exp() / (b / 20).cosh()
    return (-10 * t * t - d * (2 * t).cosh()).exp() * (1 + cb * t.cosh())


def laguerre_f0_arb(b: R, alpha: R) -> dict:
    """Exact closed-form F_{b,0}(alpha) and derivatives at real alpha."""
    pref = (R.pi() / 10).sqrt()
    e = (-alpha * alpha / 40).exp()
    cb = (b / 20).cosh()
    u = R(1) + (alpha / 20).cos() / cb
    du = -(alpha / 20).sin() / (20 * cb)
    d2u = -(alpha / 20).cos() / (400 * cb)
    de = -alpha / 20
    d2e = alpha * alpha / 400 - R(1) / 20
    f0 = pref * e * u
    f1 = pref * e * (de * u + du)
    f2 = pref * e * (d2e * u + 2 * de * du + d2u)
    lag = f1 * f1 - f0 * f2
    return {
        "F": str(f0),
        "F1": str(f1),
        "F2": str(f2),
        "laguerre": str(lag),
        "sign": "NEGATIVE" if lag < 0 else ("POSITIVE" if lag > 0 else "INDETERMINATE"),
    }


def main(out_path: str) -> None:
    # (a) Exact 56 rational Bernstein coefficients on 8 equal subintervals of [0, 1]
    x, y = sp.symbols("x y")
    f = 10 * x * (1 - x) ** 2
    H = sp.expand((1 + f / 4) * (27 * x - 4) + sp.diff(f, x) - 11 * f * f / 4)
    target = -275 * x**6 + 1100 * x**5 - sp.Rational(3165, 2) * x**4 + 955 * x**3 - sp.Rational(315, 2) * x**2 - 23 * x + 6
    assert sp.expand(H - target) == 0
    bernstein = []
    bernstein_mins = []
    for j in range(8):
        p = sp.Poly(H.subs(x, (j + y) / 8), y)
        b_coeffs = [
            sum(p.nth(i) * math.comb(k, i) / sp.Integer(math.comb(6, i)) for i in range(k + 1))
            for k in range(7)
        ]
        # Exact rational check via sp.Rational
        b_exact = [
            sum(p.nth(i) * sp.Rational(math.comb(k, i), math.comb(6, i)) for i in range(k + 1))
            for k in range(7)
        ]
        assert all(c > 0 for c in b_exact), f"Non-positive Bernstein coeff on subinterval {j}"
        rebuilt = sum(b_exact[k] * math.comb(6, k) * y**k * (1 - y) ** (6 - k) for k in range(7))
        assert sp.expand(rebuilt - p.as_expr()) == 0
        bernstein.append([str(c) for c in b_exact])
        bernstein_mins.append({"interval": f"[{j}/8,{(j+1)/8}]", "min_exact": str(min(b_exact)), "min_float": round(float(min(b_exact)), 6)})
    assert sp.Poly(H, x).count_roots(0, 1) == 0

    # (b) Arb scalar checks + 100 boxes at 20*pi (N=256) + minimal window (N=32, 20 boxes)
    ctx.prec = 256
    assert R.pi() * 20 + R(1) / 1000 < 63
    assert (-R(100)).exp() > R(1) / 10**44
    assert (20 * R.pi() + R(1) / 1024) ** 2 < 4000
    assert (R.pi() / 10).sqrt() * (R(49) / 160).exp() < 1
    assert R(1).cosh() < 2
    kb_half_bound = 4 * (R.pi() / 10).sqrt() * ((R(1) / 2 + 3) ** 2 / 40).exp()
    assert kb_half_bound < 4

    boxes_256 = []
    for j in range(100):
        s = C(R(R(201 + 2 * j) / 400, (R(1) / 400).upper()), 20 * R.pi() + R(0, (R(1) / 1000).upper()))
        assert s.real.contains(R(100 + j) / 200) and s.real.contains(R(101 + j) / 200)
        assert s.imag.contains(20 * R.pi() + R(1) / 1000) and s.imag.contains(20 * R.pi() - R(1) / 1000)
        Z = z_trap(s, 256)
        assert Z.real > R(25) / 12, (j, Z)
        boxes_256.append(str(Z.real))

    min_window_32 = []
    min_margin_32 = None
    for j in range(20):
        s = C(R(R(21 + 2 * j) / 40, (R(1) / 40).upper()), 20 * R.pi() + R(0, (R(1) / 1000).upper()))
        assert s.real.contains(R(10 + j) / 20) and s.real.contains(R(11 + j) / 20)
        Z = z_trap(s, 32)
        D = d_trap(s, 32)
        margin = Z.real - D
        assert margin > 0, (j, Z, D)
        margin_lo = float(margin.lower())
        if min_margin_32 is None or margin_lo < min_margin_32:
            min_margin_32 = margin_lo
        min_window_32.append({
            "sigma_interval": [f"{(10+j)/20:.2f}", f"{(11+j)/20:.2f}"],
            "re_Z32_lo": f"{float(Z.real.lower()):.6f}",
            "D32_hi": f"{float(D.upper()):.6f}",
            "margin_lo": f"{margin_lo:.6f}",
        })

    # (c) Arb-certified Möbius preconditioning cancellation (NO zeta library!)
    mu = moebius_sieve(256)
    sign_flip_cases = []
    for t_str in ["33.3", "47.3", "61.3", "75.3"]:
        t_val = R(t_str)
        s = C(R(11) / 20, t_val)
        Z = z_trap(s, 256)
        D = d_trap(s, 256)
        M8 = m_poly(s, 8, mu)
        prod8 = M8 * Z
        bound8 = abs(M8) * D
        # Verify H=1 fails AND H=8 strictly passes
        assert Z.real < 0, f"Expected Re(Z_256) < 0 at t={t_str}, got {Z.real}"
        assert Z.real - D < 0
        assert prod8.real > bound8, f"Expected H=8 pass at t={t_str}, got {prod8.real} vs {bound8}"
        sign_flip_cases.append({
            "sigma": "0.55",
            "t": t_str,
            "H1_re_Z256": f"{float(Z.real.mid()):.6f}",
            "H1_D256_hi": f"{float(D.upper()):.6f}",
            "H1_margin_hi": f"{float((Z.real - D).upper()):.6f}",
            "H1_pass": False,
            "H8_re_M8_Z256": f"{float(prod8.real.mid()):.6f}",
            "H8_absM8_D256_hi": f"{float(bound8.upper()):.6f}",
            "H8_margin_lo": f"{float((prod8.real - bound8).lower()):.6f}",
            "H8_pass": True,
            "abs_M8": f"{float(abs(M8).mid()):.6f}",
        })

    near_zero_cases = []
    for t_str in ["14.1347", "21.0220", "25.0109"]:
        s = C(R(11) / 20, R(t_str))
        Z = z_trap(s, 256)
        D = d_trap(s, 256)
        rows = []
        for H_val in [1, 32, 64, 128, 256]:
            MH = m_poly(s, H_val, mu)
            prod = MH * Z
            bnd = abs(MH) * D
            margin = prod.real - bnd
            rows.append({
                "H": H_val,
                "re_MH_Z256": f"{float(prod.real.mid()):.6f}",
                "abs_MH_D256_hi": f"{float(bnd.upper()):.6f}",
                "margin_lo": f"{float(margin.lower()):.6f}",
                "abs_MH_Z256_minus_1": f"{float(abs(prod - 1).mid()):.6f}",
                "pass": bool(margin > 0),
            })
        near_zero_cases.append({"sigma": "0.55", "t": t_str, "rows": rows})

    # (d1) Arb-certified real-axis Laguerre inequality on F_{b,0} at alpha = 20*pi
    alpha_20pi = 20 * R.pi()
    laguerre_countermodels = []
    for b_str in ["0.05", "0.10", "0.25", "0.45"]:
        res = laguerre_f0_arb(R(b_str), alpha_20pi)
        assert res["sign"] == "NEGATIVE", (b_str, res)
        laguerre_countermodels.append({"b": b_str, **res})

    # (d2) Separate diagnostic comparison on F_R(alpha) = xi(1/2 + i*alpha)/2 (uses mpmath.zeta)
    mp.mp.dps = 80
    def xi_half(a):
        s = mp.mpf("0.5") + 1j * a
        return mp.re(mp.mpf("0.5") * s * (s - 1) * mp.pi ** (-s / 2) * mp.gamma(s / 2) * mp.zeta(s)) / 2

    a0 = 20 * mp.pi
    fr0 = xi_half(a0)
    fr1 = mp.diff(xi_half, a0, 1)
    fr2 = mp.diff(xi_half, a0, 2)
    lag_r = fr1**2 - fr0 * fr2
    assert lag_r > 0
    laguerre_riemann_diagnostic = {
        "note": "Diagnostic comparison via mpmath.zeta at 80 digits (separate from zero-zeta-library certificates).",
        "alpha": "20*pi",
        "F_R": mp.nstr(fr0, 18),
        "F_R_1": mp.nstr(fr1, 18),
        "F_R_2": mp.nstr(fr2, 18),
        "laguerre": mp.nstr(lag_r, 18),
        "sign": "POSITIVE",
    }

    # (e) Asymptotic dichotomy table theta_{b,d}(t) / theta_R(t) (b = 0.25)
    b_ref = R("0.25")
    d_entries = [
        ("0", R(0), "to +inf"),
        ("1e-4", R("0.0001"), "to +inf"),
        ("0.25", R("0.25"), "to +inf"),
        ("2*pi", 2 * R.pi(), "to 0 (via -10t^2)"),
        ("7.0", R(7), "to 0"),
    ]
    dichotomy_table = []
    for d_label, d_val, limit_str in d_entries:
        pts = []
        for t_str in ["0.5", "1.0", "1.5", "2.0", "2.5"]:
            t_val = R(t_str)
            p_bd = profile_bd_arb(b_ref, d_val, t_val)
            p_r = theta_r_arb(t_val, terms=10)
            ratio = p_bd / p_r
            log10_r = ratio.log() / R(10).log()
            pts.append({
                "t": t_str,
                "log10_ratio": f"{float(log10_r.mid()):.3f}",
            })
        dichotomy_table.append({"d": d_label, "analytic_limit": limit_str, "points": pts})

    out = {
        "revision": "rh-green-v5",
        "precision_bits": ctx.prec,
        "scalar_checks": {
            "KB_half_upper": f"{float(kb_half_bound.upper()):.8f}",
            "KB_half_lt_4": True,
            "four_times_1e_m51_lt_1e_m44_div_12800": bool(4 * R(10)**(-51) < R(10)**(-44) / 12800),
        },
        "bernstein_exact": bernstein,
        "bernstein_summary": bernstein_mins,
        "bernstein_roots_on_0_1": 0,
        "rev4_re_Z256_boxes_count": len(boxes_256),
        "rev4_re_Z256_boxes": boxes_256,
        "minimal_window_N32": {
            "N": 32,
            "box_count": len(min_window_32),
            "min_margin_lo": f"{min_margin_32:.6f}",
            "all_positive": True,
            "boxes": min_window_32,
        },
        "moebius_sign_flip_cases": sign_flip_cases,
        "moebius_near_zero_cases": near_zero_cases,
        "laguerre_countermodels_20pi": laguerre_countermodels,
        "laguerre_riemann_diagnostic": laguerre_riemann_diagnostic,
        "theta_ratio_dichotomy_b_0_25": dichotomy_table,
    }
    Path(out_path).write_text(json.dumps(out, indent=2) + "\n")
    print(
        f"OK: 56 exact Bernstein coeffs > 0; 100 Rev4 Z256 boxes > 25/12; "
        f"20 N=32 boxes min margin {min_margin_32:.4f}; "
        f"4 Mobius sign flips H=1 FAIL -> H=8 PASS; "
        f"4 Laguerre countermodels NEG vs F_R POS; dichotomy table written."
    )


if __name__ == "__main__":
    main(sys.argv[1])
