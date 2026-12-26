#!/usr/bin/env python3
"""Exact int/Fraction + 50-dps verification & hard gates for Revision 11 (B3):
1. Characteristic-p Frobenius series S_N(X) = sum_{j=0}^N X^{p^{2j}} mod p:
   - Binomial divisibility p | C(p, k) for 0 < k < p
   - S_N - S_N^{p^2} == X - X^{p^{2N+2}} (mod p) for p in {3, 5, 7, 13}
   - Odd couplings in S_N^p * S_N: distinct exponents p^{2j+1} + p^{2k} with coeff 1 (mod p)
2. Legendre factorial valuation:
   - (p - 1) * v_p(n!) == n - s_p(n) for p in {3, 5, 7, 13}, n in [0, 200]
   - Exact Fraction: n/(p-1) - v_p(n!) == s_p(n)/(p-1) >= 0
   - v_p((p+1)!) == 1 and (-1 + 1/(p-1)) + v_p((p+1)!) == 1/(p-1)
3. Exact localAsk / forcedPart prime-power identity:
   - 2 * sum_p forcedPart(p) * log p == sum_sigma sum_n Lambda(n)*(1 - chi_d(n))*(w(sigma)/n - w(act n sigma))_+
   - Tested for d = 9239 (both invertible shift and non-invertible multiplication action on Z/16Z)
     and ramified toy prime d_toy = 5 (nonzero ramified p = d contribution)
   - Exact two-level formula forcedPart_twoLevel_eq checked for both actions
4. Exact finite abelian Fourier identities on G = Z/16Z for all shifts g in [0, 15]:
   - CT(g) == (1/|G|) * sum_k |hat(1_T)(k)|^2 * (1 - Re theta_k(g))
   - CT(g) == (2/|G|) * sum_k |hat(1_T)(k)|^2 * sin^2(arg(theta_k(g))/2)
   - Every Fourier term >= 0 and trivial character k = 0 term == 0

Hard pass/fail gates: ANY violation exits nonzero; CERT_B3_OK is printed ONLY after all gates pass.
NOTE: Exact/numeric checks are regression/illustration checks, NOT formal proofs.
"""
import argparse
import hashlib
import json
import math
import sys
from fractions import Fraction
from pathlib import Path
import mpmath as mp

mp.mp.dps = 50
TOL = mp.mpf("1e-45")


def require(cond: bool, msg: str) -> None:
    if not cond:
        print(f"GATE_FAIL: {msg}", file=sys.stderr)
        sys.exit(1)


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    d = 2
    while d * d <= n:
        if n % d == 0:
            return False
        d += 1
    return True


def v_p_fact(p: int, n: int) -> int:
    s = 0
    m = n
    while m >= p:
        m //= p
        s += m
    return s


def sum_digits(p: int, n: int) -> int:
    s = 0
    while n > 0:
        s += n % p
        n //= p
    return s


def legendre(a: int, p: int) -> int:
    r = pow(a % p, (p - 1) // 2, p)
    if r == 0:
        return 0
    return 1 if r == 1 else -1


def prime_power_info(n: int):
    if n < 2:
        return None
    d = 2
    while d * d <= n:
        if n % d == 0:
            e = 0
            m = n
            while m % d == 0:
                m //= d
                e += 1
            return (d, e) if m == 1 else None
        d += 1
    return (n, 1)


def local_ask(d: int, p: int, act, w, y: float, sigma: int) -> mp.mpf:
    chi_p = legendre(p, d)
    if chi_p == 1:
        return mp.mpf(0)
    pre = mp.mpf(1 - chi_p) / 2
    w_min = min(w.values())
    s = mp.mpf(0)
    e = 1
    while True:
        pe = p ** e
        if mp.mpf(y) / pe <= w_min:
            break
        if (e % 2 == 1) or (p == d):
            diff = mp.mpf(y) / pe - w[act(pe, sigma)]
            if diff > 0:
                s += diff
        e += 1
    return pre * s


def forced_part(d: int, p: int, act, w, phi) -> mp.mpf:
    return sum((local_ask(d, p, act, w, w[sigma], sigma) for sigma in phi), mp.mpf(0))


def check_prime_power_identity(d: int, act, w, phi, label: str):
    w_max = max(w.values())
    w_min = min(w.values())
    n_max = int(w_max / w_min) + 2
    primes = [p for p in range(2, n_max + 1) if is_prime(p)]
    lhs = mp.mpf(0)
    ram_nonzero = False
    for p in primes:
        fp = forced_part(d, p, act, w, phi)
        if p == d and fp > 0:
            ram_nonzero = True
        lhs += 2 * fp * mp.log(p)
    rhs = mp.mpf(0)
    for sigma in phi:
        for n in range(2, n_max + 1):
            info = prime_power_info(n)
            if info is None:
                continue
            p, e = info
            chi_n = pow(legendre(p, d), e)
            diff = w[sigma] / mp.mpf(n) - w[act(n, sigma)]
            if diff > 0:
                rhs += mp.log(p) * mp.mpf(1 - chi_n) * diff
    err = abs(lhs - rhs)
    require(err < TOL, f"{label}: prime-power identity mismatch err={err}")
    return lhs, rhs, err, ram_nonzero


def check_two_level(d: int, act, T: set, u: int, v: int, phi, label: str):
    w = {s: (mp.mpf(u) if s in T else mp.mpf(v)) for s in phi}
    n_max = u // v + 2
    primes = [p for p in range(2, n_max + 1) if is_prime(p)]
    max_err = mp.mpf(0)
    for p in primes:
        lhs = forced_part(d, p, act, w, phi)
        chi_p = legendre(p, d)
        s = mp.mpf(0)
        e = 1
        while True:
            pe = p ** e
            if mp.mpf(u) / pe <= v:
                break
            if (e % 2 == 1) or (p == d):
                ct = sum(1 for sig in T if act(pe, sig) not in T)
                s += (mp.mpf(u) / pe - mp.mpf(v)) * ct
            e += 1
        rhs = (mp.mpf(1 - chi_p) / 2) * s
        err = abs(lhs - rhs)
        if err > max_err:
            max_err = err
    require(max_err < TOL, f"{label}: two-level formula mismatch max_err={max_err}")
    return max_err


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--out", type=Path, default=Path(__file__).parent / "certificate_b3.json")
    ap.add_argument("--expected-sha256", type=str, default=None)
    args = ap.parse_args()

    # 1. Frobenius formal parameter & odd couplings mod p
    frob_primes = [3, 5, 7, 13]
    frob_summary = {}
    for p in frob_primes:
        require(is_prime(p), f"Not prime: {p}")
        for k in range(1, p):
            require(math.comb(p, k) % p == 0, f"{p} does not divide C({p},{k})")
        N = 2 if p <= 7 else 1
        # S_N = sum_{j=0}^N X^{p^{2j}} (sparse dict exp -> coeff mod p)
        S = {p ** (2 * j): 1 for j in range(N + 1)}
        # S_N^{p^2} mod p
        S_p2 = {e * (p * p): c % p for e, c in S.items()}
        diff = {}
        for e, c in S.items():
            diff[e] = (diff.get(e, 0) + c) % p
        for e, c in S_p2.items():
            diff[e] = (diff.get(e, 0) - c) % p
        diff = {e: c for e, c in diff.items() if c != 0}
        expected_diff = {1: 1, p ** (2 * N + 2): p - 1}
        require(diff == expected_diff, f"p={p}: S_N - S_N^{{p^2}} mismatch: {diff} != {expected_diff}")

        # Odd couplings in S_N^p * S_N
        S_p = {e * p: c % p for e, c in S.items()}
        prod = {}
        for e1, c1 in S_p.items():
            for e2, c2 in S.items():
                e = e1 + e2
                prod[e] = (prod.get(e, 0) + c1 * c2) % p
        expected_count = (N + 1) * (N + 1)
        require(len(prod) == expected_count, f"p={p}: coupling exponent collision: {len(prod)} != {expected_count}")
        for e, c in prod.items():
            require(c == 1, f"p={p}: coupling coeff at {e} is {c}, expected 1")
        for j in range(N + 1):
            for k in range(j + 1):
                ratio_exp = 2 * (j - k) + 1
                require(ratio_exp % 2 == 1 and p ** (2 * j + 1) == (p ** ratio_exp) * (p ** (2 * k)),
                        f"p={p}: odd ratio failed for j={j}, k={k}")
        frob_summary[str(p)] = {"N": N, "telescopingExact": True, "oddCouplingsCount": expected_count}

    # 2. Legendre factorial valuation & exponential normal-form degree-(p+1) check
    leg_checks = 0
    deg_p1_summary = {}
    for p in frob_primes:
        for n in range(0, 201):
            vp = v_p_fact(p, n)
            sp = sum_digits(p, n)
            require((p - 1) * vp == n - sp, f"Legendre failed for p={p}, n={n}")
            val = Fraction(n, p - 1) - Fraction(vp, 1)
            require(val == Fraction(sp, p - 1) and val >= 0, f"exp(kappa pi) val failed for p={p}, n={n}")
            leg_checks += 1
        vp_p1 = v_p_fact(p, p + 1)
        require(vp_p1 == 1, f"v_{p}(({p}+1)!) = {vp_p1} != 1")
        val_p1 = Fraction(-1, 1) + Fraction(1, p - 1) + Fraction(vp_p1, 1)
        require(val_p1 == Fraction(1, p - 1), f"deg p+1 valuation mismatch at p={p}")
        deg_p1_summary[str(p)] = str(val_p1)

    # 3. Exact localAsk / forcedPart prime-power identity & two-level formula
    M = 16
    phi = list(range(M))
    T = {0, 1, 3, 7, 8, 12}
    u, v = 45, 1
    w_two = {s: (mp.mpf(u) if s in T else mp.mpf(v)) for s in phi}
    w_nonunif = {s: mp.mpf(1 + (s % 5) + (19 if s in T else 0)) for s in phi}
    act_inv = lambda n, s: (-n + s) % M
    act_noninv = lambda n, s: (n * s) % M

    d = 9239
    require(is_prime(d) and d % 18480 == 9239, "d must be prime and == 9239 mod 18480")
    lhs_inv, rhs_inv, err_inv, _ = check_prime_power_identity(d, act_inv, w_nonunif, phi, "d=9239 inv")
    lhs_ni, rhs_ni, err_ni, _ = check_prime_power_identity(d, act_noninv, w_nonunif, phi, "d=9239 noninv")
    two_err_inv = check_two_level(d, act_inv, T, u, v, phi, "d=9239 two-level inv")
    two_err_ni = check_two_level(d, act_noninv, T, u, v, phi, "d=9239 two-level noninv")

    # Ramified toy prime d_toy = 5 (actively tests p = d nonzero branch)
    d_toy = 5
    require(is_prime(d_toy), "d_toy must be prime")
    lhs_ram, rhs_ram, err_ram, ram_nz = check_prime_power_identity(
        d_toy, act_inv, w_two, phi, "d_toy=5 ramified"
    )
    require(ram_nz, "Expected nonzero ramified contribution at p = d_toy = 5")
    two_err_ram = check_two_level(d_toy, act_inv, T, u, v, phi, "d_toy=5 two-level")

    # 4. Exact finite abelian Fourier identities on G = Z/16Z
    fourier_max_err = mp.mpf(0)
    sin_max_err = mp.mpf(0)
    min_term = mp.mpf("inf")
    triv_max = mp.mpf(0)
    two_pi_over_M = 2 * mp.pi / M
    hat_sq = []
    for k in range(M):
        s_val = sum((mp.expj(-two_pi_over_M * k * sig) for sig in T), mp.mpc(0))
        hat_sq.append(abs(s_val) ** 2)

    for g in range(M):
        ct_exact = mp.mpf(sum(1 for sig in T if (g + sig) % M not in T))
        sum_cos = mp.mpf(0)
        sum_sin = mp.mpf(0)
        for k in range(M):
            theta_g = mp.expj(two_pi_over_M * k * g)
            term_cos = hat_sq[k] * (1 - theta_g.real)
            arg_g = mp.arg(theta_g)
            term_sin = hat_sq[k] * (2 * mp.sin(arg_g / 2) ** 2)
            if term_cos < min_term:
                min_term = term_cos
            if k == 0 and abs(term_cos) > triv_max:
                triv_max = abs(term_cos)
            sum_cos += term_cos
            sum_sin += term_sin
        err_cos = abs(ct_exact - sum_cos / M)
        err_sin = abs(ct_exact - sum_sin / M)
        if err_cos > fourier_max_err:
            fourier_max_err = err_cos
        if err_sin > sin_max_err:
            sin_max_err = err_sin

    require(min_term >= -TOL, f"Negative Fourier summand: {min_term}")
    require(triv_max == 0, f"Trivial character term nonzero: {triv_max}")
    require(fourier_max_err < TOL, f"CT_eq_fourier error too large: {fourier_max_err}")
    require(sin_max_err < TOL, f"CT_eq_fourier_sin_sq error too large: {sin_max_err}")

    out = {
        "schemaVersion": 1,
        "revision": "11-B3",
        "dps": 50,
        "note": "Exact int/Fraction + 50-dps regression checks only; NOT formal proofs.",
        "frobeniusSeries": frob_summary,
        "legendreChecksCount": leg_checks,
        "degPAddOneValuation": deg_p1_summary,
        "primePowerIdentity": {
            "d": d,
            "G_order": M,
            "invValue": mp.nstr(lhs_inv, 20),
            "invErr": mp.nstr(err_inv, 6),
            "noninvValue": mp.nstr(lhs_ni, 20),
            "noninvErr": mp.nstr(err_ni, 6),
            "twoLevelInvErr": mp.nstr(two_err_inv, 6),
            "twoLevelNoninvErr": mp.nstr(two_err_ni, 6),
            "ramifiedToyD": d_toy,
            "ramifiedToyNonzero": ram_nz,
            "ramifiedToyErr": mp.nstr(err_ram, 6),
            "ramifiedTwoLevelErr": mp.nstr(two_err_ram, 6),
        },
        "torusFourier": {
            "G_order": M,
            "T": sorted(T),
            "shiftsChecked": M,
            "minSummand": mp.nstr(min_term, 6),
            "trivialCharacterTerm": mp.nstr(triv_max, 6),
            "maxErrCos": mp.nstr(fourier_max_err, 6),
            "maxErrSinSq": mp.nstr(sin_max_err, 6),
            "symmetricAutocorrelationOnly": True,
        },
        "allGatesPassed": True,
        "scopeWarning": "Covers Frobenius parameter, normal-form exponential factor E(X), localAsk identity, and symmetric torus autocorrelation; does NOT prove own CM-theta test forms, full jet cancellation, HeightLe (6 B0 - dirCost), or RH.",
    }

    txt = json.dumps(out, indent=2) + "\n"
    h = hashlib.sha256(txt.encode()).hexdigest()
    if args.expected_sha256 is not None:
        require(h == args.expected_sha256,
                f"certificate sha256 mismatch: got {h}, expected {args.expected_sha256}")
    args.out.write_text(txt)
    print(f"CERT_B3_OK sha256={h}")


if __name__ == "__main__":
    main()
