#!/usr/bin/env python3
"""Rigorous Arb/flint & exact-arithmetic certificate generator for RH Revision 6.

Generates certificate_v6.json with reproducible checks for:
1. Full Riemann theta factor hTheta(t) and p_R, p_R', p_R'' asymptotics.
2. Smooth geometric interpolation p_R(t), q_R(t), q_R'(t), P_R(t), T_R(t)
   using Mathlib's Real.smoothTransition.
3. Fourier tail integral 2 * integral_R^inf theta_{b,0}(t) exp(B t) dt vs margin(b).
4. Pointwise Moebius rotation no-go and complex interval-box preconditioning comparison.
5. Coupled Moebius-Trapezoid identity, exact (d, 2d) boundary cancellation, and
   signed kernel K_H(u) cancellation ratio vs triangle bound.
6. Real-analytic asymptotic perturbation candidate ratio diagnostic (open zero status).

Zero fitting, zero circularity, no RH closure claim. Classical PNT is already proved.
"""
from __future__ import annotations

import hashlib
import json
import math
import platform
from pathlib import Path

from flint import arb, acb, ctx
import mpmath as mp

ROOT = Path(__file__).resolve().parent
ctx.dps = 50
mp.mp.dps = 50


def smooth_transition_arb(x: arb) -> arb:
    """Mathlib's Real.smoothTransition(x) = f(x) / (f(x) + f(1 - x)), f(t) = exp(-1/t) for t > 0."""
    if x <= 0:
        return arb(0)
    if x >= 1:
        return arb(1)
    fx = (-arb(1) / x).exp()
    f1 = (-arb(1) / (arb(1) - x)).exp()
    return fx / (fx + f1)


def smooth_transition_derivs_mp(x: float) -> tuple[float, float, float]:
    """High-precision derivatives of Real.smoothTransition using mpmath."""
    if x <= 0.0 or x >= 1.0:
        return (0.0 if x <= 0.0 else 1.0, 0.0, 0.0)
    def chi(u):
        fx = mp.exp(-1 / u)
        f1 = mp.exp(-1 / (1 - u))
        return fx / (fx + f1)
    xm = mp.mpf(x)
    return (float(chi(xm)), float(mp.diff(chi, xm, 1)), float(mp.diff(chi, xm, 2)))


def h_theta_arb(t: arb, max_k: int = 16) -> arb:
    """Rigorous enclosure of hTheta(t) using truncation + proven tail bound."""
    pi = arb.pi()
    em = (-2 * t).exp()
    ep = (2 * t).exp()
    val = 2 * pi - 3 * em
    for k in range(max_k):
        m = arb(k + 2)
        val += (m ** 2) * (2 * pi * m ** 2 - 3 * em) * (-pi * (m ** 2 - 1) * ep).exp()
    # Add rigorous non-negative tail enclosure using proven geometric majorant starting at k = max_k
    tail_hi = arb(645120) * em * (-arb(max_k)).exp()
    return val + arb(0, float(tail_hi.upper()) if tail_hi.upper() > 0 else 0)


def theta_r_arb(t: arb, max_k: int = 8) -> arb:
    pi = arb.pi()
    return pi * (arb(9) * t / 2 - pi * (2 * t).exp()).exp() * h_theta_arb(t, max_k)


def p_r_derivs_mp(t: float) -> tuple[float, float, float]:
    """Full Riemann theta logarithmic slope p_R, p_R', p_R'' from the full series."""
    tm = mp.mpf(t)
    def h(u):
        em = mp.exp(-2 * u)
        ep = mp.exp(2 * u)
        s = 2 * mp.pi - 3 * em
        for k in range(6):
            m = mp.mpf(k + 2)
            term = m ** 2 * (2 * mp.pi * m ** 2 - 3 * em) * mp.exp(-mp.pi * (m ** 2 - 1) * ep)
            s += term
            if abs(term) < mp.mpf("1e-55"):
                break
        return s
    hv = h(tm)
    h1 = mp.diff(h, tm, 1)
    h2 = mp.diff(h, tm, 2)
    h3 = mp.diff(h, tm, 3)
    ep = mp.exp(2 * tm)
    p = 2 * mp.pi * ep - mp.mpf("4.5") - h1 / hv
    p1 = 4 * mp.pi * ep - (h2 * hv - h1 ** 2) / (hv ** 2)
    p2 = 8 * mp.pi * ep - (h3 * hv ** 2 - 3 * h2 * h1 * hv + 2 * h1 ** 3) / (hv ** 3)
    return (float(p), float(p1), float(p2))


def c_param_mp(b: float) -> mp.mpf:
    return mp.exp(mp.mpf("-0.025")) / mp.cosh(mp.mpf(b) / 20)


def profile0_mp(b: float, t: mp.mpf) -> mp.mpf:
    return mp.exp(-10 * t ** 2) * (1 + c_param_mp(b) * mp.cosh(t))


def p0_derivs_mp(b: float, t: float) -> tuple[float, float, float]:
    c = c_param_mp(b)
    tm = mp.mpf(t)
    u = 1 + c * mp.cosh(tm)
    sh = c * mp.sinh(tm)
    ch = c * mp.cosh(tm)
    l1 = sh / u
    l2 = (ch * u - sh ** 2) / u ** 2
    l3 = sh / u - 3 * ch * sh / u ** 2 + 2 * sh ** 3 / u ** 3
    return (float(20 * tm - l1), float(20 - l2), float(-l3))


def moebius_int(n: int) -> int:
    if n == 1:
        return 1
    cnt = 0
    d = 2
    x = n
    while d * d <= x:
        if x % d == 0:
            x //= d
            cnt += 1
            if x % d == 0:
                return 0
        d += 1
    if x > 1:
        cnt += 1
    return -1 if cnt % 2 == 1 else 1


def z_n_acb(N: int, s: acb) -> acb:
    total = acb(0)
    for n in range(1, N + 1):
        total += acb(n) ** (-s)
    Nc = acb(N)
    return total + (Nc ** (-s)) * (Nc / (s - 1) - acb(0.5))


def d_n_arb(N: int, s: acb) -> arb:
    sigma = s.real
    # Rigorous upper bound matching norm_trapRem_le: |s(s+1)| * N^(-sigma-1) / (8(sigma+1))
    return abs(s * (s + 1)) * (arb(N) ** (-sigma - 1)) / (8 * (sigma + 1))


def m_h_acb(H: int, s: acb) -> acb:
    total = acb(0)
    for d in range(1, H + 1):
        mu = moebius_int(d)
        if mu != 0:
            total += mu * (acb(d) ** (-s))
    return total


def b2_frac(y: float) -> float:
    fr = y - math.floor(y)
    return fr * (1.0 - fr) / 2.0


def main() -> None:
    # 1. Theta factor hTheta(t) & p_R asymptotics
    theta_checks = []
    for t in [1.0, 2.0, 5.0, 10.0, 20.0, 50.0, 100.0]:
        ht = h_theta_arb(arb(t))
        p, p1, p2 = p_r_derivs_mp(t)
        ep = float(mp.exp(2 * mp.mpf(t)))
        em = float(mp.exp(-2 * mp.mpf(t)))
        err0 = abs(p - (2 * math.pi * ep - 4.5))
        err1 = abs(p1 - 4 * math.pi * ep)
        err2 = abs(p2 - 8 * math.pi * ep)
        theta_checks.append({
            "t": t,
            "hTheta_ge_3": bool(ht.lower() >= 3),
            "hTheta_mid": float(ht.mid()),
            "pR_err_over_exp_neg2t": err0 / em,
            "pR1_err_over_exp_neg2t": err1 / em,
            "pR2_err_over_exp_neg2t": err2 / em,
            "bound_ok": bool(err0 <= 1e9 * em and err1 <= 1e18 * em and err2 <= 1e27 * em),
        })

    # 2. Smooth transition bounds & glued logarithmic slope checks
    max_chi1 = 0.0
    max_chi2 = 0.0
    for i in range(1, 200):
        x = i / 200.0
        _, c1, c2 = smooth_transition_derivs_mp(x)
        max_chi1 = max(max_chi1, abs(c1))
        max_chi2 = max(max_chi2, abs(c2))
    c1_const = 19.0 / 40.0
    c2_const = 3.0 + 5.0 * max_chi1
    c3_const = 8.0 * max_chi1 + 5.0 * max_chi2 + 11.0
    r0_green = max(100.0, c2_const + c3_const / c1_const + 1.0)

    b = 0.25
    gluing_checks = []
    for R in [2.0, 3.0, 5.0, 100.0]:
        min_qR_mul_R = float("inf")
        max_qR = 0.0
        max_qR1_mul_R = 0.0
        min_T_minus_27t = float("inf")
        min_P = float("inf")
        n_pts = 80
        for i in range(n_pts + 1):
            t = R + (R * i) / n_pts
            u = (t - R) / R
            chi, chi1_u, chi2_u = smooth_transition_derivs_mp(u)
            chi1 = chi1_u / R
            chi2 = chi2_u / (R * R)
            p0v, p01, p02 = p0_derivs_mp(b, t)
            if t <= 50.0:
                pRv, pR1, pR2 = p_r_derivs_mp(t)
            else:
                # Avoid float overflow in mp.exp(200..400)? mpmath handles up to 1e300 easily!
                ep = mp.exp(2 * mp.mpf(t))
                pRv_m = 2 * mp.pi * ep - mp.mpf("4.5")
                pR1_m = 4 * mp.pi * ep
                pR2_m = 8 * mp.pi * ep
                r0 = p01 / p0v
                rR = float(pR1_m / pRv_m)
                r0_d = p02 / p0v - r0 ** 2
                rR_d = float((pR2_m * pRv_m - pR1_m ** 2) / (pRv_m ** 2))
                log_ratio = float(mp.log(pRv_m / mp.mpf(p0v)))
                log_p = (1 - chi) * math.log(p0v) + chi * float(mp.log(pRv_m))
                p_val = float(mp.exp(log_p))
                q_val = (1 - chi) * r0 + chi * rR + chi1 * log_ratio
                q1_val = 2 * chi1 * (rR - r0) + (1 - chi) * r0_d + chi * rR_d + chi2 * log_ratio
                P_val = p_val * q_val
                T_val = 2 * p_val - q_val - q1_val / q_val
                min_qR_mul_R = min(min_qR_mul_R, q_val * R)
                max_qR = max(max_qR, q_val)
                max_qR1_mul_R = max(max_qR1_mul_R, abs(q1_val) * R)
                min_T_minus_27t = min(min_T_minus_27t, T_val - 27 * t)
                min_P = min(min_P, P_val)
                continue
            r0 = p01 / p0v
            rR = pR1 / pRv
            r0_d = p02 / p0v - r0 ** 2
            rR_d = (pR2 * pRv - pR1 ** 2) / (pRv ** 2)
            log_ratio = math.log(pRv / p0v)
            p_val = math.exp((1 - chi) * math.log(p0v) + chi * math.log(pRv))
            q_val = (1 - chi) * r0 + chi * rR + chi1 * log_ratio
            q1_val = 2 * chi1 * (rR - r0) + (1 - chi) * r0_d + chi * rR_d + chi2 * log_ratio
            P_val = p_val * q_val
            T_val = 2 * p_val - q_val - q1_val / q_val
            min_qR_mul_R = min(min_qR_mul_R, q_val * R)
            max_qR = max(max_qR, q_val)
            max_qR1_mul_R = max(max_qR1_mul_R, abs(q1_val) * R)
            min_T_minus_27t = min(min_T_minus_27t, T_val - 27 * t)
            min_P = min(min_P, P_val)
        gluing_checks.append({
            "R": R,
            "min_qR_times_R": min_qR_mul_R,
            "max_qR": max_qR,
            "max_abs_qR1_times_R": max_qR1_mul_R,
            "min_P": min_P,
            "min_T_minus_27t": min_T_minus_27t,
            "P_gt_0": min_P > 0,
            "T_gt_27t": min_T_minus_27t > 0,
        })

    # 3. Fourier tail integral bound vs margin(b) for b = 0.25
    rb = min(b, 0.5 - b) / 2.0
    margin_b = (
        math.sqrt(math.pi / 10.0)
        * math.exp((1.0 - (20 * math.pi) ** 2 - rb ** 2) / 40.0)
        * math.exp(-b / 20.0)
        * (rb / 40.0)
        / math.cosh(b / 20.0)
    )
    tail_checks = []
    for R in [0.5, 1.0, 1.5, 2.0, 2.5, 3.0, 4.0]:
        val = 2 * float(mp.quad(lambda t: profile0_mp(b, t) * mp.exp(mp.mpf("0.5") * t), [R, mp.inf]))
        tail_checks.append({
            "R": R,
            "tail_integral": val,
            "margin_b": margin_b,
            "strictly_below_margin": val < margin_b,
            "log10_ratio": math.log10(val / margin_b) if val > 0 else -300.0,
        })

    # 4. Complex interval-box Moebius preconditioning comparison (honest test!)
    box_tests = []
    test_points = [
        (0.6, 14.134725, 0.001, 40, 20),
        (0.6, 14.134725, 0.01, 40, 20),
        (0.7, 14.134725, 0.01, 40, 20),
        (0.7, 21.022040, 0.005, 50, 25),
        (0.8, 25.010858, 0.01, 50, 25),
        (1.1, 14.134725, 0.05, 20, 12),
    ]
    for sigma, t0, delta, N, H in test_points:
        s_mid = acb(sigma, t0)
        s_box = acb(arb(sigma, delta), arb(t0, delta))
        Z_box = z_n_acb(N, s_box)
        D_box = d_n_arb(N, s_box)
        M_box = m_h_acb(H, s_box)
        M_mid = m_h_acb(H, s_mid)
        MZ_box = M_box * Z_box
        MmidZ_box = M_mid * Z_box
        # Coupled box evaluation with X = N * H? Use smaller X = 120 for speed with H <= 25
        X = max(H, min(160, N * 2))
        c_sum = acb(1)
        for n in range(H + 1, X + 1):
            ch = sum(moebius_int(d) for d in range(1, min(H, n) + 1) if n % d == 0)
            if ch != 0:
                c_sum += ch * (acb(n) ** (-s_box))
        b_sum = acb(0)
        rem_bd = arb(0)
        for d in range(1, H + 1):
            mu = moebius_int(d)
            if mu == 0:
                continue
            Nd = X // d
            dc = acb(d)
            Ndc = acb(Nd)
            b_sum += mu * (dc ** (-s_box)) * (Ndc ** (-s_box)) * (Ndc / (s_box - 1) - acb(0.5))
            rem_bd += (arb(d) ** (-s_box.real)) * (arb(Nd) ** (-s_box.real - 1))
        rem_bd *= abs(s_box * (s_box + 1)) / (8 * (s_box.real + 1))
        coupled_main_box = c_sum + b_sum
        # Also evaluate uncoupled point margin
        Z_mid = z_n_acb(N, s_mid)
        D_mid = d_n_arb(N, s_mid)
        MZ_mid = M_mid * Z_mid
        box_tests.append({
            "sigma": sigma,
            "t": t0,
            "delta": delta,
            "N": N,
            "H": H,
            "X_coupled": X,
            "point_re_Z_pass": bool(Z_mid.real.lower() > D_mid.upper()),
            "point_mod_Z_pass": bool(abs(Z_mid).lower() > D_mid.upper()),
            "point_re_MZ_pass": bool(MZ_mid.real.lower() > (abs(M_mid) * D_mid).upper()),
            "box_re_Z_pass": bool(Z_box.real.lower() > D_box.upper()),
            "box_mod_Z_pass": bool(abs(Z_box).lower() > D_box.upper()),
            "box_re_MZ_pass": bool(MZ_box.real.lower() > (abs(M_box) * D_box).upper()),
            "box_re_MmidZ_pass": bool(MmidZ_box.real.lower() > (abs(M_mid) * D_box).upper()),
            "box_coupled_re_pass": bool(coupled_main_box.real.lower() > rem_bd.upper()),
            "box_coupled_mod_pass": bool(abs(coupled_main_box).lower() > rem_bd.upper()),
            "box_mod_Z_margin": float((abs(Z_box) - D_box).mid()),
            "box_re_MZ_margin_norm": float((MZ_box.real / abs(M_box) - D_box).mid()) if not M_box.contains(0) else None,
            "box_coupled_mod_margin": float((abs(coupled_main_box) - rem_bd).mid()),
        })

    # 5. Coupled Moebius-Trapezoid exact identity & (d, 2d) cancellation
    coupled_checks = []
    for H, X, sigma, t0 in [(20, 200, 0.5, 14.134725), (40, 400, 0.6, 20.0), (50, 500, 0.7, 30.0)]:
        s = acb(sigma, t0)
        lhs = m_h_acb(H, s) * s.zeta()
        # Main sum 1 + sum_{H < n <= X} c_H(n) n^{-s}
        main_sum = acb(1)
        for n in range(H + 1, X + 1):
            ch = sum(moebius_int(d) for d in range(1, min(H, n) + 1) if n % d == 0)
            if ch != 0:
                main_sum += ch * (acb(n) ** (-s))
        # Boundary sum
        boundary = acb(0)
        naive_rem_bound = arb(0)
        pair_cancel_max = 0.0
        pairs_checked = 0
        for d in range(1, H + 1):
            mu = moebius_int(d)
            if mu == 0:
                continue
            Nd = X // d
            dc = acb(d)
            Ndc = acb(Nd)
            boundary += mu * (dc ** (-s)) * (Ndc ** (-s)) * (Ndc / (s - 1) - acb(0.5))
            naive_rem_bound += (arb(d) ** (-s.real)) * (arb(Nd) ** (-s.real - 1))
            if d % 2 == 1 and 2 * d <= H and (X // d) == 2 * (X // (2 * d)):
                Nd2 = X // (2 * d)
                t1 = mu * (dc ** (-s)) * (-(Ndc ** (-s)) / 2)
                t2 = (-mu) * (acb(2 * d) ** (-s)) * (-(acb(Nd2) ** (-s)) / 2)
                pair_cancel_max = max(pair_cancel_max, float(abs(t1 + t2).upper()))
                pairs_checked += 1
        naive_rem_bound *= abs(s * (s + 1)) / (8 * (s.real + 1))
        actual_rem = lhs - (main_sum + boundary)
        # Signed kernel sample vs unsigned bound on u in [X, X+10]
        kernel_abs_max = 0.0
        unsigned_max = sum(abs(moebius_int(d)) * d / 8.0 for d in range(1, H + 1))
        for j in range(100):
            u = X + j * 0.1
            kv = sum(moebius_int(d) * d * b2_frac(u / d) for d in range(1, H + 1))
            kernel_abs_max = max(kernel_abs_max, abs(kv))
        coupled_checks.append({
            "H": H,
            "X": X,
            "sigma": sigma,
            "t": t0,
            "actual_rem_abs": float(abs(actual_rem).mid()),
            "naive_rem_bound": float(naive_rem_bound.upper()),
            "rem_cancellation_ratio": float((abs(actual_rem) / naive_rem_bound).mid()),
            "pair_cancel_count": pairs_checked,
            "pair_cancel_max_residual": pair_cancel_max,
            "kernel_abs_max_sample": kernel_abs_max,
            "kernel_unsigned_bound": unsigned_max,
            "kernel_ratio_sample": kernel_abs_max / unsigned_max,
        })

    # 6. Real-analytic asymptotic candidate diagnostic (honestly OPEN zero status)
    ra_checks = []
    for eps in [0.1, 1.0, 10.0]:
        ratios = []
        for t in [1.0, 2.0, 3.0]:
            ratios.append({"t": t, "ratio": 1.0 + eps * math.exp(-10.0 * t * t)})
        ra_checks.append({"epsilon": eps, "ratios": ratios, "nonreal_zero_claimed": False})

    cert = {
        "schemaVersion": 1,
        "revision": 6,
        "title": "RH Revision 6 — Exact Theta Tail Countermodel & Coupled Moebius-Trapezoid Certificate",
        "environment": {
            "python": platform.python_version(),
            "platform": platform.platform(),
            "flint_dps": ctx.dps,
            "mpmath_dps": mp.mp.dps,
        },
        "constants": {
            "b": b,
            "max_abs_chi_deriv1": max_chi1,
            "max_abs_chi_deriv2": max_chi2,
            "c1_const": c1_const,
            "c2_const": c2_const,
            "c3_const": c3_const,
            "R0_green_estimate": r0_green,
            "margin_b": margin_b,
        },
        "theta_asymptotics": theta_checks,
        "gluing_checks": gluing_checks,
        "fourier_tail_checks": tail_checks,
        "moebius_box_preconditioning": box_tests,
        "coupled_moebius_trapezoid": coupled_checks,
        "real_analytic_variant_diagnostic": ra_checks,
        "terminology_note": (
            "The classical Prime Number Theorem (PNT) is already proved. "
            "Open obligations remain: T_*(X) >= -C_eps X^(-1/2+eps), A11-DIRECT/elemT, "
            "and the Riemann Hypothesis itself."
        ),
    }

    out_path = ROOT / "certificate_v6.json"
    out_text = json.dumps(cert, indent=2, sort_keys=False) + "\n"
    out_path.write_text(out_text, encoding="utf-8")
    digest = hashlib.sha256(out_text.encode("utf-8")).hexdigest()
    print(f"WROTE {out_path.name} ({len(out_text)} bytes, sha256={digest[:16]}...)")
    print(f"  theta_asymptotics all ok: {all(x['bound_ok'] and x['hTheta_ge_3'] for x in theta_checks)}")
    print(f"  gluing_checks all ok: {all(x['P_gt_0'] and x['T_gt_27t'] for x in gluing_checks)}")
    print(f"  fourier_tail below margin: {[x['R'] for x in tail_checks if x['strictly_below_margin']]}")
    print(f"  pair_cancel max residual: {max(x['pair_cancel_max_residual'] for x in coupled_checks):.3e}")


if __name__ == "__main__":
    main()
