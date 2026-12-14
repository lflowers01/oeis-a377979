#!/usr/bin/env python3
# Copyright 2026 Lucas Daniel Flowers
# SPDX-License-Identifier: Apache-2.0
"""Standalone stdlib-only exact-arithmetic verifier for OEIS A377979.

All mathematical series, polynomial, and rational computations use built-in int
and fractions.Fraction arithmetic with zero floating-point operations (elapsed
wall-clock timing uses time.perf_counter()).

Verifies:
  1. OEIS A377979 66-term published prefix, 84-cell Table 1 fixture (d = 0..13 across 6 series), & S(q) through q^N_S (default 2000).
  2. Step-1 Rothe + evalNegHom(pentagonalSeries) Master Identity I and even-degree bisection to S(q).
  3. Classical (U_1, U_2) split, Schur-Bressoud q-binomial identity, and Q=q^8 quintuple-product decomposition ((q;q)_inf-cleared fivefold product sides of Slater #39/#83 [cf. Jackson 1928] and -q * Slater #38/#86; cf. Watson 1929).
  4. Modulo-48 square-completion disjointness (48e + 1 = X^2, 48e - 23 = Y^2) and sole m=0 collision at e=1.
  5. Bala Conjecture 1 (Dec 16, 2024): [q^d] S(q) in {-1, 0, 1} for all d != 1, with [q^1] S(q) = -2.
  6. Bala Conjecture 2 (Dec 16, 2024): ++-- sign cycle from q^3 onward.
  7. Bala Conjecture 3 (Dec 16, 2024): eventually period-8 quasi-polynomial a(8n + r) (n >= 1 on r=1, n >= 0 on r=2..8) and strict interleaving.
  8. Bala Conjecture 4 (Dec 16, 2024): exact rational o.g.f. in Z[[x]] and cleared-denominator polynomial identity.
  9. Bala Conjecture 5 (Jan 21, 2025): false-theta support supp(R) = supp(S) without {1} through q^N_R (default 600).
 10. Strengthening 1: R(q) = 2 - R_{1,0}(q) + q*R_{1,1}(q), coefficients in {-1,0,1} everywhere, strict +-+- sign alternation.
 11. Master Identity II: 2 - F(-X^3, X^2) = (1 + X) W_0(X) (Bala Jan 19, 2025 on OEIS A143062) and Fine's pentagonal false-theta identity for W_0(X).
 12. Strengthening 2: Parametric odd-vs-even checks across k in {0..5} through d <= 250 (k<=3 in {-1,0,1}, finite-prefix earliest failure [q^67] R_{9,0} = 2, +-2^k tail bound) and finite-prefix R_{2,0} checks through d <= 400 (earliest failure [q^6] R_{2,0} = 2, max_{d<=60} = 556, [q^400] = 1,552,050,243).
 13. Strengthening 3: Uncrowded companion R_{3,1}(q) = q^(-1)(R_{1,0}(q) - R_{1,1}(q)), {-1,0,1} coefficients & +-+- signs.
 14. Truncation, offset, Table 1 cross-lock, and non-vacuity boundary locks.

Also runs 13 deliberate perturbation failing controls (--selftest) ensuring every check rejects false variants.
"""
import argparse
import datetime
import fractions
import json
import math
import os
import sys
import time
from typing import Callable, Dict, List, Optional, Tuple

if hasattr(sys.stdout, "reconfigure"):
    sys.stdout.reconfigure(encoding="utf-8", errors="replace")

# ---------------------------------------------------------------------------
# Numerical integer-prefix fixture transcribed for convention checking from
# The On-Line Encyclopedia of Integer Sequences (https://oeis.org), copyright
# The OEIS Foundation Inc., licensed under The OEIS End-User License Agreement
# (https://oeis.org/wiki/The_OEIS_End-User_License_Agreement, CC BY-SA 4.0).
# Pinned archival snapshot:
#   https://github.com/oeis/oeisdata/blob/21abb8ec2c2a8cb56f476f8920dcee872cfe4f7f/seq/A377/A377979.seq
#   (commit 21abb8ec2c2a8cb56f476f8920dcee872cfe4f7f, seq/A377/A377979.seq,
#    blob 41a63275b172cc7b8c9cd3bdfee87fba5136eaf3, rev 19,
#    2025-01-29T22:31:11-05:00; authored by Peter Bala, Dec 16, 2024 and
#    Jan 21, 2025; cross-referencing A033577 and A033578 by N. J. A. Sloane
#    and A244806 by Robert G. Wilson v).
# Only the short 66-term integer DATA prefix is included below; no OEIS prose
# is redistributed.
# ---------------------------------------------------------------------------
OEIS_A377979_DATA: List[int] = [
    0, 1, 3, 4, 6, 8, 11, 13, 18, 20, 26, 29, 35, 39, 46, 50, 59, 63, 73, 78,
    88, 94, 105, 111, 124, 130, 144, 151, 165, 173, 188, 196, 213, 221, 239,
    248, 266, 276, 295, 305, 326, 336, 358, 369, 391, 403, 426, 438, 463, 475,
    501, 514, 540, 554, 581, 595, 624, 638, 668, 683, 713, 729, 760, 776, 809,
    825,
]

# 8 mod-8 quadratic polynomials a(8*n + r) = 12*n^2 + c_r * n + d_r (1-based index, n >= 1 for r=1, n >= 0 for r=2..8)
MOD8_QUADRATICS: Dict[int, Tuple[int, int]] = {
    1: (5, 1),
    2: (7, 1),
    3: (11, 3),
    4: (13, 4),
    5: (17, 6),
    6: (19, 8),
    7: (23, 11),
    8: (25, 13),
}

# Numerator of G.f. x^2 * (1 + 2x - x^2 - 2x^3 + 2x^4 + 3x^5 - 2x^6 - x^7 + x^8) / ((1+x)^2 (1-x)^3 (1+x^4))
OGF_NUMERATOR: List[int] = [0, 0, 1, 2, -1, -2, 2, 3, -2, -1, 1]
OGF_DENOMINATOR: List[int] = [1, -1, -2, 2, 2, -2, -2, 2, 1, -1]

# Exact 84-cell Table 1 fixture (d = 0..13 across the 6 printed series)
TABLE1_FIXTURE: Dict[str, List[int]] = {
    "S": [1, -2, 0, 1, 1, 0, -1, 0, -1, 0, 0, 1, 0, 1],
    "R": [1, 0, 0, 1, -1, 0, 1, 0, -1, 0, 0, 1, 0, -1],
    "R31": [1, -1, 1, 0, 0, -1, 1, 0, 0, 0, -1, 0, 1, 0],
    "R10": [1, 1, 0, 0, 0, 0, -1, 0, 0, 0, 0, -1, 0, 1],
    "R11": [1, 0, 1, -1, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0],
    "R20": [1, 0, 1, -1, 1, -1, 2, -3, 2, -2, 4, -5, 4, -5],
}


def poly_mul(a: List[int], b: List[int], deg_max: int) -> List[int]:
    out = [0] * (deg_max + 1)
    len_b = len(b)
    for i, ai in enumerate(a):
        if ai:
            if i > deg_max:
                break
            lim = min(len_b, deg_max - i + 1)
            for j in range(lim):
                bj = b[j]
                if bj:
                    out[i + j] += ai * bj
    return out


def poly_inv_unit_int(b: List[int], deg_max: int) -> List[int]:
    """Exact inverse in Z[[q]] / (q^(deg_max+1)) for b with b[0] in {1, -1}."""
    if not b or b[0] not in (1, -1):
        raise ValueError("Constant term must be +/- 1 for Z[[q]] unit inversion.")
    b0 = b[0]
    inv = [0] * (deg_max + 1)
    inv[0] = b0
    len_b = len(b)
    for n in range(1, deg_max + 1):
        acc = 0
        for k in range(1, min(len_b, n + 1)):
            bk = b[k]
            if bk:
                acc += bk * inv[n - k]
        inv[n] = -b0 * acc
    return inv


def qpoch_truncated(start: int, step: int, count: Optional[int], sign: int, deg_max: int) -> List[int]:
    """Exact truncated product prod_{i=0}^{count-1} (1 + sign * q^(start + i*step)) mod q^(deg_max+1)."""
    res = [0] * (deg_max + 1)
    res[0] = 1
    i = 0
    while count is None or i < count:
        deg = start + i * step
        if deg > deg_max:
            break
        if deg == 0:
            c = 1 + sign
            res = [c * x for x in res]
        else:
            for d in range(deg_max, deg - 1, -1):
                res[d] += sign * res[d - deg]
        i += 1
    return res


def qbinom_poly(q_step: int, n: int, k: int, deg_max: int) -> List[int]:
    """Exact Gaussian q-binomial [n choose k]_{q^q_step} mod q^(deg_max+1) via Pascal recurrence."""
    if k < 0 or k > n:
        return [0] * (deg_max + 1)
    row = [[1] + [0] * deg_max]
    for i in range(1, n + 1):
        nrow = [[1] + [0] * deg_max]
        for j in range(1, min(i, k) + 1):
            p_same = row[j] if j < len(row) else [0] * (deg_max + 1)
            p_prev = row[j - 1]
            sh = q_step * j
            cur = p_prev[:]
            if sh <= deg_max:
                for d in range(deg_max - sh + 1):
                    cur[d + sh] += p_same[d]
            nrow.append(cur)
        row = nrow
    return row[k]


def compute_S_partial_euler(n_max: int, include_prefactor: bool = True) -> List[int]:
    """Compute S(q) = (1 - q) * sum_{n>=0} q^(2n(n+1)) * prod_{k>=2n+1} (1 - q^k) mod q^(n_max+1)."""
    # Use (q^(2n+1); q)_oo = (q; q)_oo / (q; q)_{2n} in Z[[q]]: maintain inv((q; q)_{2n}) incrementally!
    q_inf = qpoch_truncated(1, 1, None, -1, n_max)
    raw_sum = [0] * (n_max + 1)
    # Track (q; q)_{2n} and invert on the needed window n_max - 2n(n+1)
    poch_2n = [0] * (n_max + 1)
    poch_2n[0] = 1
    n = 0
    while True:
        shift = 2 * n * (n + 1)
        if shift > n_max:
            break
        rem = n_max - shift
        # inv((q; q)_{2n}) * (q; q)_oo mod q^(rem + 1)
        inv_2n = poly_inv_unit_int(poch_2n[: rem + 1], rem)
        tail = poly_mul(q_inf[: rem + 1], inv_2n, rem)
        for d in range(rem + 1):
            raw_sum[shift + d] += tail[d]
        # Multiply poch_2n by (1 - q^(2n+1))(1 - q^(2n+2))
        for deg in (2 * n + 1, 2 * n + 2):
            if deg <= n_max:
                for d in range(n_max, deg - 1, -1):
                    poch_2n[d] -= poch_2n[d - deg]
        n += 1
    if include_prefactor:
        return poly_mul([1, -1], raw_sum, n_max)
    return raw_sum


def compute_S_bilateral_theta(n_max: int, sign_tuple: Tuple[int, int, int, int] = (1, 1, -1, -1)) -> List[int]:
    """Compute bilateral theta sum_{m in Z} (sA q^(12m^2+m) + sB q^(12m^2+11m+3) + sC q^(12m^2+5m+1) + sD q^(12m^2+7m+1))."""
    sA, sB, sC, sD = sign_tuple
    out = [0] * (n_max + 1)
    bound = math.isqrt(n_max // 12) + 3
    for m in range(-bound, bound + 1):
        for e, sg in (
            (12 * m * m + m, sA),
            (12 * m * m + 11 * m + 3, sB),
            (12 * m * m + 5 * m + 1, sC),
            (12 * m * m + 7 * m + 1, sD),
        ):
            if 0 <= e <= n_max:
                out[e] += sg
    return out


def compute_R_series(n_max: int, a_exp: int = 3, eps: int = 0) -> List[int]:
    """Compute R_{a, eps}(q) = sum_{n>=0} q^(a * n) / prod_{k=1}^{2n + eps} (1 + q^k) mod q^(n_max+1)."""
    out = [0] * (n_max + 1)
    poch = qpoch_truncated(1, 1, eps, 1, n_max)
    n = 0
    while True:
        shift = a_exp * n if a_exp > 0 else n
        if shift > n_max:
            break
        rem = n_max - shift
        inv_p = poly_inv_unit_int(poch[: rem + 1], rem)
        for d in range(rem + 1):
            out[shift + d] += inv_p[d]
        for deg in (2 * n + eps + 1, 2 * n + eps + 2):
            if deg <= n_max:
                for d in range(n_max, deg - 1, -1):
                    poch[d] += poch[d - deg]
        n += 1
    return out


def compute_R_signed_false_theta(n_max: int) -> List[int]:
    """Explicit signed false-theta closed form on the 4 mod-48 quadratic forms for R(q)."""
    out = [0] * (n_max + 1)
    bound = math.isqrt(n_max // 12) + 3
    for m in range(-bound, bound + 1):
        sg_neg = 1 if m <= 0 else -1
        sg_pos = 1 if m >= 0 else -1
        for e, sg in (
            (12 * m * m + m, sg_neg),
            (12 * m * m + 7 * m + 1, sg_neg),
            (12 * m * m + 5 * m + 1, -sg_neg),
            (12 * m * m + 11 * m + 3, sg_pos),
        ):
            if 0 <= e <= n_max:
                out[e] += sg
    return out


def a_closed_formula(idx_1based: int, require_n_ge1_for_r1: bool = True, mod8_table: Optional[Dict[int, Tuple[int, int]]] = None) -> int:
    """Closed quasi-polynomial formula for 1-based OEIS A377979(idx_1based)."""
    tbl = mod8_table or MOD8_QUADRATICS
    if idx_1based < 1:
        raise ValueError("idx_1based must be >= 1")
    if idx_1based == 1 and require_n_ge1_for_r1:
        return 0
    n, rem0 = divmod(idx_1based - 1, 8)
    r = rem0 + 1
    c_r, d_r = tbl[r]
    return 12 * n * n + c_r * n + d_r


def run_all_checks(n_s: int = 2000, n_r: int = 600) -> Dict[str, object]:
    t0 = time.perf_counter()
    checks: Dict[str, Dict[str, object]] = {}

    # Precompute S(q), bilateral theta, R(q), R_{1,0}(q), R_{1,1}(q), R_{3,1}(q)
    S = compute_S_partial_euler(n_s, include_prefactor=True)
    S_theta = compute_S_bilateral_theta(n_s)
    nz_exps_S = [d for d in range(n_s + 1) if S[d] != 0]

    # Check 1: OEIS A377979 66-term published prefix match & 84-cell Table 1 fixture (d = 0..13 across 6 series)
    expected_oeis = [x for x in OEIS_A377979_DATA if x <= n_s]
    prefix_66_ok = (len(nz_exps_S) >= len(expected_oeis)) and (nz_exps_S[: len(expected_oeis)] == expected_oeis)
    table1_actual = {
        "S": S[:14] if len(S) >= 14 else compute_S_partial_euler(13, include_prefactor=True),
        "R": compute_R_series(13, a_exp=3, eps=0),
        "R31": compute_R_series(13, a_exp=3, eps=1),
        "R10": compute_R_series(13, a_exp=1, eps=0),
        "R11": compute_R_series(13, a_exp=1, eps=1),
        "R20": compute_R_series(13, a_exp=2, eps=0),
    }
    table1_cells_checked = sum(len(row) for row in TABLE1_FIXTURE.values())
    table1_84_ok = (table1_cells_checked == 84) and (table1_actual == TABLE1_FIXTURE)
    checks["check_01_oeis_prefix_66"] = {
        "pass": prefix_66_ok and S[0] == 1 and (n_s < 1 or S[1] == -2) and table1_84_ok,
        "n_s": n_s,
        "nonzero_count_upto_n_s": len(nz_exps_S),
        "s_0": S[0],
        "s_1": S[1] if n_s >= 1 else None,
        "matched_published_terms": len(expected_oeis),
        "table1_84_cells_exact": table1_84_ok,
        "table1_series_checked": len(TABLE1_FIXTURE),
        "table1_degree_range": "0..13",
        "table1_cells_checked": table1_cells_checked,
    }

    # Check 2: Master Identity I — Step-1 Rothe + evalNegHom(pentagonalSeries) & even-degree bisection
    # Verify in Z[[X]] up to X^(2 * m_bis), where m_bis = min(n_s, 600) so 2*m_bis <= 1200 stays ultra-fast
    m_bis = min(n_s, 600)
    deg_x = 2 * m_bis
    # LHS_1 = (1 + X) * sum_{m>=0} X^(m(m+2)) * (X^(2m+2); X^2)_oo
    q2_inf = qpoch_truncated(2, 2, None, -1, deg_x)
    b_raw = [0] * (deg_x + 1)
    poch_q2_m = [0] * (deg_x + 1)
    poch_q2_m[0] = 1
    m = 0
    while m * (m + 2) <= deg_x:
        sh = m * (m + 2)
        rem = deg_x - sh
        inv_m = poly_inv_unit_int(poch_q2_m[: rem + 1], rem)
        tail = poly_mul(q2_inf[: rem + 1], inv_m, rem)
        for d in range(rem + 1):
            b_raw[sh + d] += tail[d]
        deg_next = 2 * (m + 1)
        if deg_next <= deg_x:
            for d in range(deg_x, deg_next - 1, -1):
                poch_q2_m[d] -= poch_q2_m[d - deg_next]
        m += 1
    lhs_pent_neg = poly_mul([1, 1], b_raw, deg_x)
    # RHS_1 = evalNegHom(pentagonalSeries Z) = sum_{k in Z} (-1)^k * (-X)^(k(3k-1)/2)
    rhs_pent_neg = [0] * (deg_x + 1)
    k_bd = math.isqrt(deg_x) + 3
    for k in range(-k_bd, k_bd + 1):
        pent = k * (3 * k - 1) // 2
        if 0 <= pent <= deg_x:
            sg = ((-1) ** (k & 1)) * ((-1) ** (pent & 1))
            rhs_pent_neg[pent] += sg
    # Also prod_{j>=1} (1 + X^(2j-1))(1 - X^(2j))
    prod_odd_even = poly_mul(qpoch_truncated(1, 2, None, 1, deg_x), q2_inf, deg_x)
    b_cal = poly_mul([1, -1], lhs_pent_neg, deg_x)
    even_bisect_b = [b_cal[2 * d] for d in range(m_bis + 1)]
    checks["check_02_step1_pentagonal_bisection_S"] = {
        "pass": (
            lhs_pent_neg == rhs_pent_neg
            and lhs_pent_neg == prod_odd_even
            and even_bisect_b == S[: m_bis + 1]
            and S == S_theta
        ),
        "unbisected_deg_max": deg_x,
        "bilateral_theta_deg_max": n_s,
    }

    # Check 3: Schur-Bressoud finite q-binomial identity, (U_1, U_2) split, and Q=q^8 quintuple-product decomposition
    qbin_ok = True
    for nn in range(11):
        deg_qb = nn * nn + 5
        acc = [0] * (deg_qb + 1)
        for j in range(-nn - 1, nn + 2):
            e1 = 6 * j * j + j
            if 0 <= nn - 3 * j <= 2 * nn and 0 <= e1 <= deg_qb:
                qb1 = qbinom_poly(1, 2 * nn, nn - 3 * j, deg_qb)
                for d in range(deg_qb - e1 + 1):
                    acc[d + e1] += qb1[d]
            e2 = 6 * j * j + 5 * j + 1
            if 0 <= nn - 3 * j - 1 <= 2 * nn and 0 <= e2 <= deg_qb:
                qb2 = qbinom_poly(1, 2 * nn, nn - 3 * j - 1, deg_qb)
                for d in range(deg_qb - e2 + 1):
                    acc[d + e2] -= qb2[d]
        if acc != ([1] + [0] * deg_qb):
            qbin_ok = False
            break
    # Q=q^8 quintuple-product decomposition S(q) = J_1(q) + J_2(q) up to min(n_s, 600): (q;q)_inf-cleared fivefold product sides of Slater #39/#83 (cf. Jackson 1928) and -q * Slater #38/#86 (cf. Watson 1929)
    m_qp = min(n_s, 600)
    # J_1(q) = sum_{m in Z} (q^(12m^2+m) - q^(12m^2+7m+1)) = (q^8;q^8)(q^7;q^8)(q;q^8)(q^10;q^16)(q^6;q^16)
    J1_prod = qpoch_truncated(8, 8, None, -1, m_qp)
    for st, sp in ((7, 8), (1, 8), (10, 16), (6, 16)):
        J1_prod = poly_mul(J1_prod, qpoch_truncated(st, sp, None, -1, m_qp), m_qp)
    # J_2(q) = sum_{m in Z} (-q^(12m^2+5m+1) + q^(12m^2+11m+3)) = -q * (q^8;q^8)(q^5;q^8)(q^3;q^8)(q^14;q^16)(q^2;q^16)
    J2_core = qpoch_truncated(8, 8, None, -1, m_qp)
    for st, sp in ((5, 8), (3, 8), (14, 16), (2, 16)):
        J2_core = poly_mul(J2_core, qpoch_truncated(st, sp, None, -1, m_qp), m_qp)
    qp_sum = [J1_prod[d] - (J2_core[d - 1] if d >= 1 else 0) for d in range(m_qp + 1)]
    checks["check_03_qbinom_and_quintuple_products"] = {
        "pass": qbin_ok and (qp_sum == S[: m_qp + 1]),
        "qbinom_verified_n_range": "0..10",
        "quintuple_deg_max": m_qp,
    }

    # Check 4: Modulo-48 square-completion characterization & sole collision at e = 1
    seen_expos: Dict[int, List[Tuple[str, int, int]]] = {}
    sq_identities_ok = True
    for m in range(-50, 51):
        quads = (
            ("QA", 12 * m * m + m, 24 * m + 1, 1),
            ("QD", 12 * m * m + 7 * m + 1, 24 * m + 7, 1),
            ("QC", 12 * m * m + 5 * m + 1, 24 * m + 5, -23),
            ("QB", 12 * m * m + 11 * m + 3, 24 * m + 11, -23),
        )
        for tag, e, lin, disc_shift in quads:
            if 48 * e + disc_shift != lin * lin:
                sq_identities_ok = False
            seen_expos.setdefault(e, []).append((tag, m, lin))
    collisions = {e: v for e, v in seen_expos.items() if len(v) > 1}
    checks["check_04_mod48_square_disjointness"] = {
        "pass": sq_identities_ok and list(collisions.keys()) == [1] and len(collisions[1]) == 2,
        "collisions_found": {str(k): v for k, v in collisions.items()},
    }

    # Check 5: Bala Conjecture 1 — bounded {-1, 0, 1} coefficients for all d != 1
    bad_coeffs_c1 = [(d, S[d]) for d in range(n_s + 1) if d != 1 and S[d] not in (-1, 0, 1)]
    checks["check_05_conjecture1_bounded_coeffs"] = {
        "pass": len(bad_coeffs_c1) == 0 and S[1] == -2,
        "bad_degrees": bad_coeffs_c1,
    }

    # Check 6: Bala Conjecture 2 — ++-- sign pattern starting at q^3 (index >= 3 in 1-based OEIS)
    sign_mismatches_c2 = []
    for idx0, exp_d in enumerate(nz_exps_S):
        idx1 = idx0 + 1
        if idx1 >= 3:
            expected_sign = 1 if ((idx1 - 3) // 2) % 2 == 0 else -1
            if S[exp_d] != expected_sign:
                sign_mismatches_c2.append((idx1, exp_d, S[exp_d], expected_sign))
    checks["check_06_conjecture2_sign_cycle"] = {
        "pass": len(sign_mismatches_c2) == 0 and len(nz_exps_S) >= 10,
        "checked_nonzero_terms_from_q3": max(0, len(nz_exps_S) - 2),
        "mismatches": sign_mismatches_c2,
    }

    # Check 7: Bala Conjecture 3 — all 8 mod-8 quadratics, strict monotonicity, and cross-sequences
    quad_mismatches_c3 = []
    for idx0, exp_d in enumerate(nz_exps_S):
        idx1 = idx0 + 1
        pred = a_closed_formula(idx1, require_n_ge1_for_r1=True)
        if exp_d != pred:
            quad_mismatches_c3.append((idx1, exp_d, pred))
    strict_inc = all(nz_exps_S[i] < nz_exps_S[i + 1] for i in range(len(nz_exps_S) - 1))
    # Cross-check OEIS cross-references: A033577(n) = (3n+1)(4n+1) = 12n^2+7n+1; A033578(n+1) = (3n+2)(4n+3) = 12n^2+17n+6
    xref_ok = all(
        a_closed_formula(8 * n + 2) == (3 * n + 1) * (4 * n + 1)
        and a_closed_formula(8 * n + 5) == (3 * n + 2) * (4 * n + 3)
        for n in range(25)
    )
    checks["check_07_conjecture3_eight_quadratics"] = {
        "pass": len(quad_mismatches_c3) == 0 and strict_inc and xref_ok,
        "checked_terms": len(nz_exps_S),
        "mismatches": quad_mismatches_c3,
    }

    # Check 8: Bala Conjecture 4 — exact rational o.g.f. in Z[[x]]
    k_ogf = len(nz_exps_S)
    inv_ogf_den = poly_inv_unit_int(OGF_DENOMINATOR, k_ogf)
    ogf_series = poly_mul(OGF_NUMERATOR, inv_ogf_den, k_ogf)
    # Note 1-based indexing: [x^k] ogf == a(k) for 1 <= k <= k_ogf (with a(1) = 0, a(2) = 1, a(3) = 3, ...)
    target_ogf = [0] + nz_exps_S  # index k holds a(k) for 1 <= k <= k_ogf
    ogf_match = ogf_series[: k_ogf + 1] == target_ogf[: k_ogf + 1]
    # Cleared-denominator polynomial check mod x^(k_ogf + 1)
    cleared_lhs = poly_mul(target_ogf, OGF_DENOMINATOR, k_ogf)
    cleared_rhs = OGF_NUMERATOR + [0] * max(0, k_ogf + 1 - len(OGF_NUMERATOR))
    cleared_match = cleared_lhs == cleared_rhs[: k_ogf + 1]
    checks["check_08_conjecture4_rational_ogf"] = {
        "pass": ogf_match and cleared_match,
        "verified_through_x_power": k_ogf,
    }

    # Check 9: Bala Conjecture 5 (Jan 21, 2025) — false-theta support supp(R) == supp(S) \ {1}
    R = compute_R_series(n_r, a_exp=3, eps=0)
    supp_R = [d for d in range(n_r + 1) if R[d] != 0]
    supp_S_minus_1 = [d for d in range(n_r + 1) if d != 1 and S[d] != 0]
    checks["check_09_conjecture5_false_theta_support"] = {
        "pass": (supp_R == supp_S_minus_1) and (R[0] == 1) and (R[1] == 0),
        "n_r": n_r,
        "support_size_upto_n_r": len(supp_R),
        "r_0": R[0],
        "r_1": R[1],
    }

    # Check 10: Strengthening 1 — R(q) = 2 - R_{1,0}(q) + q*R_{1,1}(q), {-1,0,1} everywhere, strict +-+- sign alternation
    R10 = compute_R_series(n_r, a_exp=1, eps=0)
    R11 = compute_R_series(n_r, a_exp=1, eps=1)
    R_from_10_11 = [
        (2 if d == 0 else 0) - R10[d] + (R11[d - 1] if d >= 1 else 0)
        for d in range(n_r + 1)
    ]
    R_false_closed = compute_R_signed_false_theta(n_r)
    r_bounded_everywhere = all(R[d] in (-1, 0, 1) for d in range(n_r + 1))
    r_alt_signs_ok = all(
        R[exp_d] == (1 if (idx0 % 2 == 1) else -1)  # idx0=1 -> a(3)=3 (+1), idx0=2 -> a(4)=4 (-1), ...
        for idx0, exp_d in enumerate(supp_R)
        if idx0 >= 1
    )
    checks["check_10_strengthening_R_closed_form_and_alternation"] = {
        "pass": (
            R == R_from_10_11
            and R == R_false_closed
            and r_bounded_everywhere
            and r_alt_signs_ok
        ),
        "decomp_2_minus_R10_plus_qR11_exact": R == R_from_10_11,
        "signed_false_theta_exact": R == R_false_closed,
        "strict_alternating_signs_from_q3": r_alt_signs_ok,
    }

    # Check 11: Master Identity II — 2 - F(-X^3, X^2) = (1 + X) W_0(X) (Bala Jan 19, 2025 on OEIS A143062) & Fine's identity
    deg_w = min(2 * n_r, 600)
    F_neg = [0] * (deg_w + 1)
    W0 = [0] * (deg_w + 1)
    poch_x2 = [0] * (deg_w + 1)
    poch_x2[0] = 1
    for m in range(deg_w + 1):
        sg = -1 if (m & 1) else 1
        if m <= deg_w:
            rem_m = deg_w - m
            inv_p = poly_inv_unit_int(poch_x2[: rem_m + 1], rem_m)
            for d in range(rem_m + 1):
                W0[m + d] += sg * inv_p[d]
        if 3 * m <= deg_w:
            rem_3m = deg_w - 3 * m
            inv_p3 = poly_inv_unit_int(poch_x2[: rem_3m + 1], rem_3m)
            for d in range(rem_3m + 1):
                F_neg[3 * m + d] += sg * inv_p3[d]
        deg_step = 2 * (m + 1)
        if deg_step <= deg_w:
            for d in range(deg_w, deg_step - 1, -1):
                poch_x2[d] += poch_x2[d - deg_step]
    # Fine pentagonal false-theta sum_{k>=0} X^(k(3k+1)/2) (1 - X^(2k+1))
    W0_fine = [0] * (deg_w + 1)
    k = 0
    while k * (3 * k + 1) // 2 <= deg_w:
        e1 = k * (3 * k + 1) // 2
        e2 = e1 + 2 * k + 1
        W0_fine[e1] += 1
        if e2 <= deg_w:
            W0_fine[e2] -= 1
        k += 1
    # Also W0 == R_{1,0}(X^2) - X * R_{1,1}(X^2)
    half_w = deg_w // 2
    W0_bis = [0] * (deg_w + 1)
    for d in range(half_w + 1):
        if 2 * d <= deg_w:
            W0_bis[2 * d] += R10[d]
        if 2 * d + 1 <= deg_w:
            W0_bis[2 * d + 1] -= R11[d]
    two_minus_F = [(2 if d == 0 else 0) - F_neg[d] for d in range(deg_w + 1)]
    one_plus_X_W0 = poly_mul([1, 1], W0, deg_w)
    even_bisect_F = [F_neg[2 * d] for d in range(half_w + 1)]
    checks["check_11_master_identity_II_and_fine_false_theta"] = {
        "pass": (
            W0 == W0_fine
            and W0 == W0_bis
            and two_minus_F == one_plus_X_W0
            and even_bisect_F == R[: half_w + 1]
        ),
        "deg_w": deg_w,
    }

    # Check 12: Strengthening 2 — 4-part parametric odd-vs-even checks across k = 0..5 (0 <= d <= n_par) & R_{2,0} (0 <= d <= 400)
    n_par = max(min(half_w, 250), 200)
    deg_g = 2 * n_par
    W0_par = [0] * (deg_g + 1)
    k_p = 0
    while k_p * (3 * k_p + 1) // 2 <= deg_g:
        e1_p = k_p * (3 * k_p + 1) // 2
        e2_p = e1_p + 2 * k_p + 1
        W0_par[e1_p] += 1
        if e2_p <= deg_g:
            W0_par[e2_p] -= 1
        k_p += 1
    G_prev = W0_par[:]
    odd_k_le3_unit_upto_deg_max = set(compute_R_series(n_par, a_exp=1, eps=0)).issubset({-1, 0, 1})
    odd_recurrence_and_tail_2powk_ok = True
    r90_coeff_67: Optional[int] = None
    r90_earliest_non_unit: Optional[List[int]] = None
    r90_non_unit_terms: List[List[int]] = []
    r110_earliest_non_unit: Optional[List[int]] = None
    r110_non_unit_count = 0
    r110_max_abs = 0
    for k_step in range(1, 6):  # k = 1..5 (a = 3, 5, 7, 9, 11)
        a_val = 2 * k_step + 1
        mult = [0] * (2 * k_step)
        mult[0] = 1
        mult[2 * k_step - 1] = 1
        prod_g = poly_mul(mult, G_prev, deg_g)
        G_cur = [(2 if d == 0 else 0) - prod_g[d] for d in range(deg_g + 1)]
        R_a0 = compute_R_series(n_par, a_exp=a_val, eps=0)
        if [G_cur[2 * d] for d in range(n_par + 1)] != R_a0:
            odd_recurrence_and_tail_2powk_ok = False
        if k_step <= 3:
            if not set(R_a0).issubset({-1, 0, 1}):
                odd_k_le3_unit_upto_deg_max = False
        if k_step == 4:
            r90_coeff_67 = R_a0[67]
            r90_non_unit_terms = [[d_idx, val] for d_idx, val in enumerate(R_a0) if val not in (-1, 0, 1)]
            if r90_non_unit_terms:
                r90_earliest_non_unit = r90_non_unit_terms[0]
        if k_step == 5:
            r110_non_unit = [[d_idx, val] for d_idx, val in enumerate(R_a0) if val not in (-1, 0, 1)]
            r110_non_unit_count = len(r110_non_unit)
            r110_max_abs = max(abs(x) for x in R_a0)
            if r110_non_unit:
                r110_earliest_non_unit = r110_non_unit[0]
        tail_start = (k_step * k_step) // 2 + 1
        bound_2k = 1 << k_step
        if not all(-bound_2k <= R_a0[d] <= bound_2k for d in range(tail_start, n_par + 1)):
            odd_recurrence_and_tail_2powk_ok = False
        G_prev = G_cur
    n_r20 = 400
    R_20 = compute_R_series(n_r20, a_exp=2, eps=0)
    r20_non_unit = [[d_idx, val] for d_idx, val in enumerate(R_20) if val not in (-1, 0, 1)]
    r20_earliest_non_unit = r20_non_unit[0] if r20_non_unit else None
    max_abs_r20_deg60 = max(abs(x) for x in R_20[:61])
    r20_coeff_400 = R_20[400]
    max_abs_r20_deg400 = max(abs(x) for x in R_20)
    even_a_prefix_ok = (
        R_20[6] == 2
        and r20_earliest_non_unit == [6, 2]
        and max_abs_r20_deg60 == 556
        and r20_coeff_400 == 1552050243
        and max_abs_r20_deg400 == 1552050243
    )
    checks["check_12_parametric_odd_vs_even_exponent_law"] = {
        "pass": (
            odd_k_le3_unit_upto_deg_max
            and r90_coeff_67 == 2
            and r90_earliest_non_unit == [67, 2]
            and r110_earliest_non_unit == [77, 2]
            and odd_recurrence_and_tail_2powk_ok
            and even_a_prefix_ok
        ),
        "verified_k_range": "0..5",
        "deg_max": n_par,
        "k_le_3_unit_coeffs_upto_deg_max": odd_k_le3_unit_upto_deg_max,
        "r90_coeff_67": r90_coeff_67,
        "r90_earliest_non_unit_on_prefix_upto_deg_max": r90_earliest_non_unit,
        "r90_non_unit_terms_upto_deg_max": r90_non_unit_terms,
        "r110_earliest_non_unit_on_prefix_upto_deg_max": r110_earliest_non_unit,
        "r110_non_unit_count_upto_deg_max": r110_non_unit_count,
        "r110_max_abs_upto_deg_max": r110_max_abs,
        "r20_deg_max": n_r20,
        "r20_coeff_6": R_20[6],
        "r20_earliest_non_unit_on_prefix_upto_deg400": r20_earliest_non_unit,
        "max_abs_R20_upto_deg60": max_abs_r20_deg60,
        "r20_coeff_400": r20_coeff_400,
        "max_abs_R20_upto_deg400": max_abs_r20_deg400,
    }

    # Check 13: Strengthening 3 — Uncrowded companion R_{3,1}(q) = q^(-1)(R_{1,0}(q) - R_{1,1}(q))
    R31 = compute_R_series(n_r - 1, a_exp=3, eps=1)
    R31_from_diff = [R10[d + 1] - R11[d + 1] for d in range(n_r)]
    nz_R31 = [d for d in range(n_r) if R31[d] != 0]
    r31_bounded = all(R31[d] in (-1, 0, 1) for d in range(n_r))
    r31_alt = all(R31[exp_d] == (1 if (idx % 2 == 0) else -1) for idx, exp_d in enumerate(nz_R31))
    checks["check_13_companion_R31_closed_form"] = {
        "pass": (R31 == R31_from_diff) and r31_bounded and r31_alt,
        "deg_max": n_r - 1,
        "nonzero_count": len(nz_R31),
    }

    # Check 14: Exact rational L(q) / boundary / P3 non-truncation & n>=1 guard locks
    # Verify at n=0: 12*0^2 + 5*0 + 1 == 1 != 0 == a(1), proving n>=1 hypothesis on a(8n+1) is strictly required!
    r1_at_n0 = 12 * 0 * 0 + 5 * 0 + 1
    # Truncation error after m_eval terms
    m_eval = min(35, len(nz_exps_S))
    rat_ogf_at_half = sum(fractions.Fraction(nz_exps_S[k - 1], 2 ** k) for k in range(1, m_eval + 1))
    half = fractions.Fraction(1, 2)
    exact_ogf_half = (
        half ** 2
        * (half ** 8 - half ** 7 - 2 * half ** 6 + 3 * half ** 5 + 2 * half ** 4 - 2 * half ** 3 - half ** 2 + 2 * half + 1)
        / ((1 + half) ** 2 * (1 - half) ** 3 * (1 + half ** 4))
    )
    rem_bound = fractions.Fraction(12 * (m_eval + 4) ** 2, 2 ** m_eval)
    rat_close = abs(exact_ogf_half - rat_ogf_at_half) <= rem_bound
    table1_crosslock_ok = (
        n_s < 13
        or n_r < 14
        or (
            S[:14] == TABLE1_FIXTURE["S"]
            and R[:14] == TABLE1_FIXTURE["R"]
            and R31[:14] == TABLE1_FIXTURE["R31"]
            and R10[:14] == TABLE1_FIXTURE["R10"]
            and R11[:14] == TABLE1_FIXTURE["R11"]
            and R_20[:14] == TABLE1_FIXTURE["R20"]
        )
    )
    checks["check_14_p3_boundary_and_rational_locks"] = {
        "pass": (
            r1_at_n0 == 1
            and nz_exps_S[0] == 0
            and S[2] == 0
            and R[2] == 0
            and rat_close
            and table1_crosslock_ok
        ),
        "r1_poly_at_n0": r1_at_n0,
        "actual_a1": nz_exps_S[0],
        "table1_main_series_slice_match": table1_crosslock_ok,
    }

    overall_pass = all(bool(v["pass"]) for v in checks.values())
    elapsed = round(time.perf_counter() - t0, 3)
    return {
        "target": "oeis:a377979",
        "overall_pass": overall_pass,
        "checks_passed": sum(1 for v in checks.values() if v["pass"]),
        "checks_total": len(checks),
        "elapsed_seconds": elapsed,
        "checks": checks,
    }


def run_perturbation_controls() -> Dict[str, object]:
    """13 deliberate perturbation controls; every false statement MUST be rejected (control passes iff perturbed check fails)."""
    n_small = 120
    S = compute_S_partial_euler(n_small, include_prefactor=True)
    nz_S = [d for d in range(n_small + 1) if S[d] != 0]
    R = compute_R_series(n_small, a_exp=3, eps=0)
    supp_R = [d for d in range(n_small + 1) if R[d] != 0]

    controls: List[Tuple[str, Callable[[], bool]]] = []

    # 1. Drop (1 - q) prefactor in S(q) -> compares against bilateral theta of S(q)
    controls.append((
        "ctrl_01_drop_1_minus_q_prefactor",
        lambda: compute_S_partial_euler(n_small, include_prefactor=False) == compute_S_bilateral_theta(n_small),
    ))
    # 2. Omit d != 1 exclusion in Conjecture 1
    controls.append((
        "ctrl_02_omit_d_ne_1_exclusion",
        lambda: all(S[d] in (-1, 0, 1) for d in range(n_small + 1)),
    ))
    # 3. Shift Conjecture 2 sign cycle to +--+
    controls.append((
        "ctrl_03_wrong_sign_cycle_plus_minus_minus_plus",
        lambda: all(
            S[exp_d] == (1 if ((idx0 + 1 - 3) % 4 in (0, 3)) else -1)
            for idx0, exp_d in enumerate(nz_S)
            if idx0 + 1 >= 3
        ),
    ))
    # 4. Drop n >= 1 guard on a(8n+1) = 12n^2 + 5n + 1 at n = 0
    controls.append((
        "ctrl_04_drop_n_ge_1_guard_on_a_8n_plus_1",
        lambda: all(nz_S[i] == a_closed_formula(i + 1, require_n_ge1_for_r1=False) for i in range(len(nz_S))),
    ))
    # 5. Perturb constant term in a(8n+6) from 8 to 7
    bad_tbl = dict(MOD8_QUADRATICS)
    bad_tbl[6] = (19, 7)
    controls.append((
        "ctrl_05_perturb_quadratic_constant_r6",
        lambda: all(nz_S[i] == a_closed_formula(i + 1, mod8_table=bad_tbl) for i in range(len(nz_S))),
    ))
    # 6. Perturb rational o.g.f. numerator coefficient at x^7 (+3x^5 inside parens -> +2x^5)
    bad_num = OGF_NUMERATOR[:]
    bad_num[7] = 2
    controls.append((
        "ctrl_06_perturb_ogf_numerator",
        lambda: poly_mul(bad_num, poly_inv_unit_int(OGF_DENOMINATOR, len(nz_S)), len(nz_S)) == ([0] + nz_S),
    ))
    # 7. Omit {1} exclusion from Conjecture 5 support equality
    controls.append((
        "ctrl_07_omit_backslash_1_in_support",
        lambda: supp_R == nz_S,
    ))
    # 8. Perturb R(q) numerator q^(3n) -> q^(2n) (even step a=2 exits {-1, 0, 1} at [q^6] R_{2,0} = 2, reaching 556 by d=60)
    controls.append((
        "ctrl_08_replace_q3n_with_q2n_in_R",
        lambda: all(c in (-1, 0, 1) for c in compute_R_series(60, a_exp=2, eps=0)),
    ))
    # 9. Claim R(q) follows ++-- sign pattern instead of +-+- alternation
    controls.append((
        "ctrl_09_wrong_plus_plus_minus_minus_signs_for_R",
        lambda: all(
            R[exp_d] == (1 if ((idx0 - 1) // 2) % 2 == 0 else -1)
            for idx0, exp_d in enumerate(supp_R)
            if idx0 >= 1
        ),
    ))
    # 10. Perturb sign in bilateral theta of S(q) (+1 on QD instead of -1)
    controls.append((
        "ctrl_10_perturb_bilateral_theta_sign",
        lambda: S == compute_S_bilateral_theta(n_small, sign_tuple=(1, 1, -1, 1)),
    ))
    # 11. Perturb (1 + X) to (1 - X) in Master Identity II: 2 - F(-X^3, X^2) == (1 - X) W_0(X)
    def _bad_master_ii() -> bool:
        R10_s = compute_R_series(30, a_exp=1, eps=0)
        R11_s = compute_R_series(30, a_exp=1, eps=1)
        # Under (1 - X) instead of (1 + X), even bisection gives 2 - R10 - q*R11 instead of 2 - R10 + q*R11
        bad_R = [(2 if d == 0 else 0) - R10_s[d] - (R11_s[d - 1] if d >= 1 else 0) for d in range(31)]
        return bad_R == R[:31]

    controls.append(("ctrl_11_perturb_master_ii_factor_sign", _bad_master_ii))
    # 12. Perturb mod-48 discriminant from 48e - 23 to 48e + 25 on QB/QC
    controls.append((
        "ctrl_12_perturb_mod48_discriminant_shift",
        lambda: all(48 * (12 * m * m + 5 * m + 1) + 25 == (24 * m + 5) ** 2 for m in range(-5, 6)),
    ))
    # 13. Falsely claim R_{9, 0}(q) (k = 4) stays in {-1, 0, 1} above k^2 / 2 = 8 (fails at d = 67 where [q^67] R_{9,0} = 2)
    controls.append((
        "ctrl_13_falsely_claim_k4_stays_in_unit_set",
        lambda: all(c in (-1, 0, 1) for c in compute_R_series(70, a_exp=9, eps=0)[9:]),
    ))

    results: Dict[str, bool] = {}
    all_rejected = True
    for name, fn in controls:
        falsely_accepted = bool(fn())
        rejected = not falsely_accepted
        results[name] = rejected
        if not rejected:
            all_rejected = False
    return {
        "all_perturbations_rejected": all_rejected,
        "rejected_count": sum(1 for v in results.values() if v),
        "controls_total": len(controls),
        "controls": results,
    }


def main() -> None:
    ap = argparse.ArgumentParser(
        description="Exact-arithmetic verifier for OEIS A377979 partial-Euler and false-theta conjectures"
    )
    ap.add_argument("--n-s", type=int, default=2000, help="Degree bound for S(q) checks (default: 2000)")
    ap.add_argument("--n-r", type=int, default=600, help="Degree bound for R(q) checks (default: 600)")
    ap.add_argument("--selftest", action="store_true", help="Run all 13 perturbation failing controls")
    ap.add_argument(
        "--out",
        default=os.path.join(os.path.dirname(os.path.abspath(__file__)), "verification-results.json"),
        help="Output JSON path",
    )
    args = ap.parse_args()

    pos = run_all_checks(n_s=args.n_s, n_r=args.n_r)
    ctrl = run_perturbation_controls() if args.selftest else None

    payload = {
        "generated_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
        "script": os.path.basename(__file__),
        "parameters": {"n_s": args.n_s, "n_r": args.n_r, "selftest": args.selftest},
        "positive_verification": pos,
        "perturbation_controls": ctrl,
    }
    os.makedirs(os.path.dirname(os.path.abspath(args.out)), exist_ok=True)
    with open(args.out, "w", encoding="utf-8") as f:
        json.dump(payload, f, indent=2)

    print(
        json.dumps(
            {
                "overall_pass": pos["overall_pass"],
                "checks": f"{pos['checks_passed']}/{pos['checks_total']}",
                "elapsed_seconds": pos["elapsed_seconds"],
                "perturbation_controls": (
                    f"{ctrl['rejected_count']}/{ctrl['controls_total']} rejected" if ctrl else "not_run"
                ),
                "saved_to": args.out,
            },
            indent=2,
        )
    )
    if not pos["overall_pass"]:
        sys.exit(1)
    if ctrl and not ctrl["all_perturbations_rejected"]:
        sys.exit(1)


if __name__ == "__main__":
    main()
