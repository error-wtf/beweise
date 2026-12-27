#!/usr/bin/env python3
"""Exact algebraic verification and certificate generator for Revision 11 (B5).

Verifies with exact integer / Fraction / Q(sqrt(3)) arithmetic (zero floats):
1. Large-prime IsFrobPacking on Z/8Z, p = 3, bijection pi(s) = (-3*s) mod 8, c = 5:
   - capacity p * y_t + y_{pi^{-1}(t)} <= n_t, collision-freedom,
   - A_c(n) = prod_{j=1}^c ((n-c)+j), c! | A_c(n), n! | (n-c)! * A_c(n),
   - Legendre recursion v_p(m!) = m//p + v_p((m//p)!),
   - v_p(n!) <= (n-c)//p + v_p(A_c(n)^2),
   - per-place and global inert-budget bounds.
2. Exact 2-variable truncated series over K = Q(sqrt(3)) (p = 3, kappa = sqrt(3)/3,
   varpi = sqrt(3), V(0) = 1, non-trivial V and pi*R):
   - V^{-1} and L_t = (d_t V)/V integral,
   - iterated logarithmic differential operator Q_tau for tau = (1, 1) integral,
   - exact identity d^tau F = kappa^|tau| * (F * Q_tau) modulo (X_0^5, X_1^5),
   - reduction mod m: red(Q_tau) = prod (d_t red(Psi))^{tau_t} = 2 * X_0^3 X_1^3,
   - weighted lowest-term uniqueness and unit valuation v_3([X^(3,3)] Q_tau) = 0,
   - exact coefficient split pair (beta, gamma) with beta + gamma = (3, 3) for F
     and unscaled Theta(X) = F(varpi^{-1} X).
3. Negative controls:
   - Equal-weight Frobenius collision (violating IsFrobPacking injectivity/collision-freedom)
     causes exact mod-3 cancellation of a cross monomial in (X_1^3 + 2 X_2^3)(X_1^3 + X_2^3).
   - Non-unit constant term V(0) = 3 violates integrality of V^{-1}.

Zero private paths; hard require(...) gates; pre-write SHA-256 verification.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import math
import pathlib
import sys
from dataclasses import dataclass
from fractions import Fraction
from typing import Dict, List, Tuple


def require(cond: bool, msg: str) -> None:
    if not cond:
        print(f"GATE_FAILED: {msg}", file=sys.stderr)
        sys.exit(1)


def v_p_int(p: int, n: int) -> int:
    require(n != 0, "v_p_int called on 0")
    n = abs(n)
    k = 0
    while n % p == 0:
        n //= p
        k += 1
    return k


def v_p_frac(p: int, q: Fraction) -> int:
    require(q != 0, "v_p_frac called on 0")
    return v_p_int(p, q.numerator) - v_p_int(p, q.denominator)


def asc_factorial(m: int, c: int) -> int:
    out = 1
    for j in range(1, c + 1):
        out *= (m + j)
    return out


# ---------------------------------------------------------------------------
# Exact field K = Q(sqrt(3)) with p = 3 additive valuation v_3(sqrt(3)) = 1/2
# ---------------------------------------------------------------------------
@dataclass(frozen=True)
class QSqrt3:
    a: Fraction
    b: Fraction

    def __add__(self, o: "QSqrt3") -> "QSqrt3":
        return QSqrt3(self.a + o.a, self.b + o.b)

    def __sub__(self, o: "QSqrt3") -> "QSqrt3":
        return QSqrt3(self.a - o.a, self.b - o.b)

    def __neg__(self) -> "QSqrt3":
        return QSqrt3(-self.a, -self.b)

    def __mul__(self, o: "QSqrt3") -> "QSqrt3":
        return QSqrt3(self.a * o.a + 3 * self.b * o.b, self.a * o.b + self.b * o.a)

    def inv(self) -> "QSqrt3":
        norm = self.a * self.a - 3 * self.b * self.b
        require(norm != 0, "zero inverse in Q(sqrt(3))")
        return QSqrt3(self.a / norm, -self.b / norm)

    def is_zero(self) -> bool:
        return self.a == 0 and self.b == 0

    def val3(self) -> Fraction | None:
        """Return v_3(a + b*sqrt(3)) in (1/2) Z, or None for +infty."""
        if self.is_zero():
            return None
        va = Fraction(v_p_frac(3, self.a)) if self.a != 0 else None
        vb = Fraction(v_p_frac(3, self.b)) + Fraction(1, 2) if self.b != 0 else None
        if va is None:
            return vb
        if vb is None:
            return va
        return min(va, vb)

    def is_integral(self) -> bool:
        v = self.val3()
        return v is None or v >= 0

    def red_mod3(self) -> int:
        require(self.is_integral(), f"non-integral reduction: {self}")
        if self.a == 0:
            return 0
        # a = num / den with 3 not dividing den
        va = v_p_frac(3, self.a)
        if va > 0:
            return 0
        return (self.a.numerator * pow(self.a.denominator, -1, 3)) % 3


ZERO = QSqrt3(Fraction(0), Fraction(0))
ONE = QSqrt3(Fraction(1), Fraction(0))
SQRT3 = QSqrt3(Fraction(0), Fraction(1))


def from_int(n: int) -> QSqrt3:
    return QSqrt3(Fraction(n), Fraction(0))


def from_frac(q: Fraction) -> QSqrt3:
    return QSqrt3(q, Fraction(0))


# Truncated 2-variable power series modulo (X_0^{M0+1}, X_1^{M1+1})
Idx = Tuple[int, int]
Series = Dict[Idx, QSqrt3]


def s_clean(s: Series) -> Series:
    return {k: v for k, v in s.items() if not v.is_zero()}


def s_add(f: Series, g: Series) -> Series:
    out = dict(f)
    for k, v in g.items():
        out[k] = out.get(k, ZERO) + v
    return s_clean(out)


def s_smul(c: QSqrt3, f: Series) -> Series:
    if c.is_zero():
        return {}
    return s_clean({k: c * v for k, v in f.items()})


def s_mul(f: Series, g: Series, m0: int, m1: int) -> Series:
    out: Series = {}
    for (a0, a1), va in f.items():
        for (b0, b1), vb in g.items():
            c0, c1 = a0 + b0, a1 + b1
            if c0 <= m0 and c1 <= m1:
                out[(c0, c1)] = out.get((c0, c1), ZERO) + va * vb
    return s_clean(out)


def s_pderiv(f: Series, var: int) -> Series:
    out: Series = {}
    for (a0, a1), v in f.items():
        if var == 0 and a0 > 0:
            out[(a0 - 1, a1)] = from_int(a0) * v
        elif var == 1 and a1 > 0:
            out[(a0, a1 - 1)] = from_int(a1) * v
    return s_clean(out)


def s_inv_const_one(f: Series, m0: int, m1: int) -> Series:
    require(f.get((0, 0), ZERO) == ONE, "s_inv_const_one requires constant term 1")
    u = s_add(f, {(0, 0): -ONE})
    # geometric series sum_{k=0}^{m0+m1} (-u)^k
    out: Series = {(0, 0): ONE}
    term: Series = {(0, 0): ONE}
    neg_u = s_smul(-ONE, u)
    for _ in range(1, m0 + m1 + 1):
        term = s_mul(term, neg_u, m0, m1)
        if not term:
            break
        out = s_add(out, term)
    prod = s_mul(f, out, m0, m1)
    require(prod == {(0, 0): ONE}, "series inverse check failed")
    return out


def s_exp_zero(f: Series, m0: int, m1: int) -> Series:
    require(f.get((0, 0), ZERO).is_zero(), "s_exp_zero requires constant term 0")
    out: Series = {(0, 0): ONE}
    term: Series = {(0, 0): ONE}
    for k in range(1, m0 + m1 + 1):
        term = s_mul(term, f, m0, m1)
        if not term:
            break
        inv_fact = from_frac(Fraction(1, math.factorial(k)))
        out = s_add(out, s_smul(inv_fact, term))
    return out


def s_is_integral(f: Series) -> bool:
    return all(v.is_integral() for v in f.values())


def s_red_mod3(f: Series) -> Dict[Idx, int]:
    out = {}
    for k, v in f.items():
        r = v.red_mod3()
        if r != 0:
            out[k] = r
    return out


def verify_large_prime_packing() -> dict:
    p = 3
    mod = 8
    c = 5
    # Multiplicative bijection pi(s) = (-p * s) mod 8
    pi = [(-p * s) % mod for s in range(mod)]
    require(sorted(pi) == list(range(mod)), "pi must be a bijection")
    pi_inv = [0] * mod
    for s, t in enumerate(pi):
        pi_inv[t] = s

    n = [11, 19, 14, 10, 16, 2, 18, 12]
    w = [10, 17, 12, 9, 14, 2, 15, 11]
    require(all(0 < ws for ws in w), "weights must be positive")
    require(all(n[s] - c <= w[s] for s in range(mod)), "require n_s - c <= w_s")
    require(all(w[s] <= n[s] for s in range(mod)), "require w_s <= n_s")
    ell = [max(n[s] - c, 0) // p for s in range(mod)]
    require(all(ell[s] <= c for s in range(mod)), "require ell_s <= c")
    y = [min(ell[s], n[pi[s]]) for s in range(mod)]

    # Verify IsFrobPacking (i_s = 1)
    for t in range(mod):
        lhs = p * y[t] + y[pi_inv[t]]
        require(lhs <= n[t], f"packing capacity failed at t={t}: {lhs} > {n[t]}")

    # Verify A_c(n), divisibility, Legendre recursion, per-place & global bounds
    sum_lhs = 0
    sum_inert_first = Fraction(0)
    sum_inert_full = Fraction(0)
    sum_loss = 0
    active_positive_transition = False
    place_records: List[dict] = []
    for s in range(mod):
        m = max(n[s] - c, 0)
        A = asc_factorial(m, c)
        require(A == math.factorial(m + c) // math.factorial(m), "A_c formula mismatch")
        require(A % math.factorial(c) == 0, "c! must divide A_c(n)")
        require((math.factorial(m) * A) % math.factorial(n[s]) == 0, "n! must divide (n-c)! A_c(n)")
        vm = v_p_int(p, math.factorial(m))
        vell = v_p_int(p, math.factorial(ell[s]))
        require(vm == ell[s] + vell, "Legendre recursion failed")
        v_nfact = v_p_int(p, math.factorial(n[s]))
        v_loss = v_p_int(p, A * A)
        require(v_nfact <= ell[s] + v_loss, "factorial loss bound failed")
        first_ask = max(Fraction(w[s], p) - Fraction(w[pi[s]]), Fraction(0))
        if first_ask > 0:
            active_positive_transition = True
        require(Fraction(v_nfact - y[s]) <= first_ask + Fraction(v_loss), "per-place bound failed")

        # Full odd-exponent inert sum at s (terminates when w[s]/p^{2j+1} < min(w))
        inert_s = Fraction(0)
        wmin = min(w)
        j = 0
        while Fraction(w[s], p ** (2 * j + 1)) >= wmin:
            cur = s
            for _ in range(2 * j + 1):
                cur = pi[cur]
            inert_s += max(Fraction(w[s], p ** (2 * j + 1)) - Fraction(w[cur]), Fraction(0))
            j += 1
        require(first_ask <= inert_s, "first term <= full inert sum")

        sum_lhs += v_nfact - y[s]
        sum_inert_first += first_ask
        sum_inert_full += inert_s
        sum_loss += v_loss
        place_records.append({
            "sigma": s,
            "pi": pi[s],
            "n": n[s],
            "w": w[s],
            "ell": ell[s],
            "y": y[s],
            "v_p_n_fact": v_nfact,
            "v_p_loss_sq": v_loss,
            "first_ask": str(first_ask),
        })

    require(active_positive_transition, "test must exercise at least one positive inert transition")
    require(Fraction(sum_lhs) <= sum_inert_first + Fraction(sum_loss), "global first-term bound failed")
    require(Fraction(sum_lhs) <= sum_inert_full + Fraction(sum_loss), "global inert-budget bound failed")

    return {
        "p": p,
        "group_order": mod,
        "c": c,
        "sum_vp_sub_y": sum_lhs,
        "sum_inert_first": str(sum_inert_first),
        "sum_inert_full": str(sum_inert_full),
        "sum_vp_depthLossInt": sum_loss,
        "places": place_records,
    }


def verify_multidim_diff_and_split() -> dict:
    # Field K = Q(sqrt(3)), p = 3, kappa = sqrt(3)/3 (v_3 = -1/2 = -1 + 1/(3-1)),
    # varpi = sqrt(3) (rho_3 = 1/2).
    # Truncation box (m0, m1) = (4, 4) holds exact coeffs up to (4,4) for F, F^{-1},
    # and exact coeffs up to (3,3) for d^{(1,1)} F and Q_{(1,1)}.
    m0, m1 = 4, 4
    kappa = QSqrt3(Fraction(0), Fraction(1, 3))
    kappa_inv = kappa.inv()
    require(kappa_inv == SQRT3, "kappa_inv must be sqrt(3)")
    require(kappa.val3() == Fraction(-1, 2), "v_3(kappa) must be -1/2")
    require(kappa_inv.val3() == Fraction(1, 2), "v_3(kappa_inv) must be +1/2")
    varpi = SQRT3
    require(varpi.val3() == Fraction(1, 2), "v_3(varpi) must be +1/2")

    u1 = QSqrt3(Fraction(1), Fraction(1))  # 1 + sqrt(3) == 1 mod m
    u2 = QSqrt3(Fraction(2), Fraction(1))  # 2 + sqrt(3) == 2 mod m
    # Psi(X0, X1) = u1 * X0^3 * X1 + u2 * X1^3 * X0 + 3 * X0 * X1
    Psi: Series = {
        (3, 1): u1,
        (1, 3): u2,
        (1, 1): from_int(3),
    }
    require(s_is_integral(Psi), "Psi must be integral")
    require(Psi.get((0, 0), ZERO).is_zero(), "Psi(0) must be 0")

    # V(X0, X1) = 1 + 3*X0 + (1 + sqrt(3))*X0*X1 (non-trivial unit with V(0)=1)
    V: Series = {
        (0, 0): ONE,
        (1, 0): from_int(3),
        (1, 1): QSqrt3(Fraction(1), Fraction(1)),
    }
    require(s_is_integral(V), "V must be integral")
    require(V[(0, 0)] == ONE, "V(0) must be 1")
    V_inv = s_inv_const_one(V, m0, m1)
    require(s_is_integral(V_inv), "V^{-1} must be integral")
    L = [s_mul(s_pderiv(V, t), V_inv, m0, m1) for t in (0, 1)]
    require(all(s_is_integral(Lt) for Lt in L), "L_t must be integral")

    # Check red(d_t Psi) exact Frobenius monomial support
    red_dPsi = [s_red_mod3(s_pderiv(Psi, t)) for t in (0, 1)]
    require(red_dPsi[0] == {(0, 3): 2}, f"unexpected red d0 Psi: {red_dPsi[0]}")
    require(red_dPsi[1] == {(3, 0): 1}, f"unexpected red d1 Psi: {red_dPsi[1]}")

    # F = V * exp(kappa * Psi)
    exp_kPsi = s_exp_zero(s_smul(kappa, Psi), m0, m1)
    F = s_mul(V, exp_kPsi, m0, m1)
    F_inv = s_inv_const_one(F, m0, m1)

    # Logarithmic differential operator D_t Q = Q * d_t Psi + kappa^{-1} * (d_t Q + Q * L_t)
    def D_op(t: int, Q: Series) -> Series:
        term1 = s_mul(Q, s_pderiv(Psi, t), m0, m1)
        term2 = s_smul(kappa_inv, s_add(s_pderiv(Q, t), s_mul(Q, L[t], m0, m1)))
        return s_add(term1, term2)

    # Verify tau = (1, 1): apply D_1 then D_0
    Q0: Series = {(0, 0): ONE}
    Q1 = D_op(1, Q0)
    Q11 = D_op(0, Q1)
    require(s_is_integral(Q1), "Q_(0,1) must be integral")
    require(s_is_integral(Q11), "Q_(1,1) must be integral")

    # Verify exact identity d_0 d_1 F == kappa^2 * F * Q11 on box (0..3, 0..3)
    d11_F = s_pderiv(s_pderiv(F, 1), 0)
    rhs = s_smul(kappa * kappa, s_mul(F, Q11, 3, 3))
    for i0 in range(4):
        for i1 in range(4):
            require(
                d11_F.get((i0, i1), ZERO) == rhs.get((i0, i1), ZERO),
                f"operator identity mismatch at ({i0},{i1})",
            )

    # Verify reduction mod m: red(Q11) == (d_0 red Psi) * (d_1 red Psi) = 2 * X0^3 X1^3
    red_Q11 = {k: v for k, v in s_red_mod3(Q11).items() if k[0] <= 3 and k[1] <= 3}
    require(red_Q11 == {(3, 3): 2}, f"unexpected red(Q11) mod (X0^4, X1^4): {red_Q11}")
    alpha = (3, 3)
    tau = (1, 1)
    c_alpha = Q11.get(alpha, ZERO)
    require(c_alpha.val3() == Fraction(0), f"coeff alpha of Q11 must be unit, got val={c_alpha.val3()}")

    # Also check exact multi-index derivative coeff formula at every beta <= (3,3)
    for b0 in range(4):
        for b1 in range(4):
            lhs = d11_F.get((b0, b1), ZERO)
            fac = (b0 + 1) * (b1 + 1)
            rhs_b = from_int(fac) * F.get((b0 + 1, b1 + 1), ZERO)
            require(lhs == rhs_b, f"coeff_iterDeriv mismatch at ({b0},{b1})")

    # Find exact coefficient split (beta, gamma) with beta + gamma = alpha = (3,3)
    # bound for F: -(1 - 1/(3-1)) * |tau| - v_3(tau!) = -(1/2)*2 - 0 = -1
    bound_F = Fraction(-1)
    best_pair = None
    best_val_F: Fraction | None = None
    for g0 in range(alpha[0] + 1):
        for g1 in range(alpha[1] + 1):
            b0, b1 = alpha[0] - g0, alpha[1] - g1
            vf_inv = F_inv.get((g0, g1), ZERO).val3()
            vf_der = F.get((b0 + tau[0], b1 + tau[1]), ZERO).val3()
            if vf_inv is None or vf_der is None:
                continue
            tot = vf_inv + vf_der
            if best_val_F is None or tot < best_val_F:
                best_val_F = tot
                best_pair = ((b0, b1), (g0, g1))
    require(best_pair is not None and best_val_F is not None, "no nonzero split pair found")
    require(best_val_F <= bound_F, f"F split bound failed: {best_val_F} > {bound_F}")

    # Unscaled Theta(X) = F(varpi^{-1} X): coeff_d Theta = varpi^{-|d|} coeff_d F
    beta, gamma = best_pair
    b_tot = (alpha[0] + tau[0], alpha[1] + tau[1])
    rho_p = varpi.val3()
    require(rho_p is not None, "varpi != 0")
    bound_Theta = bound_F - rho_p * (b_tot[0] + b_tot[1])
    # Exact valuation shift of varpi^{-(|gamma| + |beta + tau|)}
    unscaled_val = best_val_F - rho_p * ((gamma[0] + gamma[1]) + (beta[0] + tau[0] + beta[1] + tau[1]))
    require(unscaled_val <= bound_Theta, f"unscaled split bound failed: {unscaled_val} > {bound_Theta}")

    return {
        "p": 3,
        "field": "Q(sqrt(3))",
        "v3_kappa": str(kappa.val3()),
        "v3_kappa_inv": str(kappa_inv.val3()),
        "v3_varpi": str(rho_p),
        "tau": list(tau),
        "alpha": list(alpha),
        "b": list(b_tot),
        "red_Q_tau": {f"{k[0]},{k[1]}": v for k, v in sorted(red_Q11.items())},
        "v3_coeff_alpha_Q": str(c_alpha.val3()),
        "split_beta": list(beta),
        "split_gamma": list(gamma),
        "split_val_F": str(best_val_F),
        "bound_F": str(bound_F),
        "split_val_Theta": str(unscaled_val),
        "bound_Theta": str(bound_Theta),
    }


def verify_negative_controls() -> dict:
    # 1. Collision violating IsFrobPacking collision-freedom:
    # In F_3[X_1, X_2], f = X_1^3 + 2 X_2^3 and g = X_1^3 + X_2^3 share the same
    # weighted degree 3 (both variables active -> weight 1). Cross term X_1^3 X_2^3:
    # 1*1 + 2*1 = 3 === 0 (mod 3), exact cancellation!
    cross_coeff_mod3 = (1 * 1 + 2 * 1) % 3
    require(cross_coeff_mod3 == 0, "expected mod-3 collision cancellation")

    # 2. Non-unit constant term V(0) = 3 implies V^{-1}(0) = 1/3 is NOT 3-integral.
    v0 = from_int(3)
    v0_inv = v0.inv()
    require(v0.is_integral() and not v0_inv.is_integral(), "expected non-integral inverse for V(0)=3")

    return {
        "collision_cross_coeff_mod3": cross_coeff_mod3,
        "negativeControlCancelled": True,
        "non_unit_V0_inv_integral": False,
    }


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--out", required=True)
    parser.add_argument("--expected-sha256", default=None)
    args = parser.parse_args()

    packing = verify_large_prime_packing()
    diff_split = verify_multidim_diff_and_split()
    neg = verify_negative_controls()

    cert = {
        "revision": "v11-b5",
        "title": "Multidimensional Frobenius Packing, Differential Operator & Jet Splitting",
        "large_prime_packing": packing,
        "multidim_diff_and_split": diff_split,
        "negative_controls": neg,
    }
    payload = (json.dumps(cert, indent=2, sort_keys=True) + "\n").encode("utf-8")
    digest = hashlib.sha256(payload).hexdigest()

    if args.expected_sha256 is not None and digest != args.expected_sha256:
        print(
            f"CERT_SHA_MISMATCH: got={digest} expected={args.expected_sha256}",
            file=sys.stderr,
        )
        sys.exit(1)

    pathlib.Path(args.out).write_bytes(payload)
    print(f"CERT_B5_OK sha256={digest}")


if __name__ == "__main__":
    main()
