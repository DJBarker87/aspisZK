#!/usr/bin/env python3
"""Exact-rational OOD, list-binding, and composed per-query audit for Aspis V2.

Uses fractions.Fraction for every probability; binary64 log2 is used only for
display (rounded to 6 decimal places). Covers both the implemented F5H-A2T
column count (COLS = 30) and the 36-column parameter count from earlier width-24
projections.

Run: python3 docs/v2-128/ood_bound.py
"""

from fractions import Fraction as F
from math import comb, isqrt, log2
import json

P = 2**31 - 1
H = 2**256
N = 2**24
N0 = 4 * N  # 67,108,864 circle points
D0 = 1024   # exact numerator degree bound for the 1,024-dim circle code
D1 = 255    # degree bound after the first 4-to-1 fold
QCOUNT = 17
MULT = 5
OOD_MAX_ATTEMPTS = 16
TRIALS = 160


def ceildiv(a: int, b: int) -> int:
    return (a + b - 1) // b


def bits(x: F) -> str:
    if x == 0:
        return "inf"
    return f"{log2(x.denominator) - log2(x.numerator):.6f}"


def johnson_stage(n: int, d: int, nominal: int, m: int) -> tuple[int, int, int]:
    """Compute agreement threshold T, Johnson list bound L, and GS list bound ell."""
    t = 1 + isqrt(n * nominal * (2 * m + 1) ** 2 // (4 * m * m))
    ell = (m * t - 1) // d
    assert (ell + 1) * m * t - d * ell * (ell + 1) // 2 > n * m * (m + 1) // 2
    assert t * t > n * d
    # Exact Johnson Cauchy-Schwarz bound: L * (t^2 - n*d) <= n * (t - d).
    list_cap = n * (t - d) // (t * t - n * d)
    # Verify sharpness: (list_cap + 1) violates Cauchy-Schwarz.
    assert (list_cap + 1) * (t * t - n * d) > n * (t - d)
    return t, list_cap, ell


def exact_sampler_params() -> dict[str, F]:
    """Exact rational atoms for ordinary_sample_f, gamma_sample_f, and OOD redraw."""
    p5 = P**5
    a5 = F(ceildiv(H, p5), H)
    a5_nz = F(ceildiv(H, p5 - 1), H)
    q5, r5 = divmod(H, p5)
    # M = F_p corresponds to remainders 0..P-1 mod P^5.
    rej_preimages = P * (q5 + 1) if r5 >= P else r5 * (q5 + 1) + (P - r5) * q5
    p_rej = F(rej_preimages, H)
    # Conditional max atom per accepted t in F \ M:
    # sum_{c=0}^{15} p_rej^c * a5 = a5 * (1 - p_rej^16) / (1 - p_rej) < a5 / (1 - p_rej).
    a5_ood = a5 / (1 - p_rej)
    p_exh_one = p_rej**OOD_MAX_ATTEMPTS
    p_exh_three = 3 * p_exh_one
    # Pairwise distinctness rejection across 3 draws: z1=z0 (<= a5_ood) or z2 in {z0,z1} (<= 2*a5_ood).
    p_eq_three = 3 * a5_ood
    return {
        "a5": a5,
        "a5_nz": a5_nz,
        "p_rej": p_rej,
        "a5_ood": a5_ood,
        "p_exh_one": p_exh_one,
        "p_exh_three": p_exh_three,
        "p_eq_three": p_eq_three,
    }


def correlated_agreement_screens(c_cols: int, m: int, a5: F, a5_nz: F) -> dict[str, F]:
    """Proved Johnson-regime correlated-agreement bounds over F = F_{p^5}."""
    deg_gamma = c_cols - 1
    deg_fold = 3
    rho0 = F(D0, N0)       # 2^-16
    rho1 = F(256, N)       # 2^-16
    sqrt_rho0_inv = 2**8   # 1 / sqrt(2^-16) = 256
    ell = F(2 * m + 1, 2) * sqrt_rho0_inv

    # BCH+25 / Aspis R1 FactorBudgets form: D * ell * ((2/3)*ell^4*rho + 1) * n / |F|
    bch_gamma = deg_gamma * ell * (F(2, 3) * (ell**4) * rho0 + 1) * N0 * a5_nz
    bch_alpha0 = deg_fold * ell * (F(2, 3) * (ell**4) * rho1 + 1) * N * a5
    bch_alpha1 = deg_fold * ell * (F(2, 3) * (ell**4) * rho1 + 1) * (N // 4) * a5

    # BCIKS 2020 Thm 1.6 / 6.2 parameterized curve form: D * (m+1/2)^7 / (3*rho^(3/2)) * n / |F|
    mh7 = F(2 * m + 1, 2) ** 7
    rho_m32 = sqrt_rho0_inv**3
    bciks_gamma = deg_gamma * mh7 * rho_m32 * N0 * a5_nz / 3
    bciks_alpha0 = deg_fold * mh7 * rho_m32 * N * a5 / 3
    bciks_alpha1 = deg_fold * mh7 * rho_m32 * (N // 4) * a5 / 3

    # Unique-decoding-style toy reference D * n / |F| (not proved at Johnson bound)
    bare_gamma = deg_gamma * N0 * a5_nz
    bare_alpha0 = deg_fold * N * a5
    return {
        "bch25_gamma": bch_gamma,
        "bch25_alpha0": bch_alpha0,
        "bch25_alpha1": bch_alpha1,
        "bciks_gamma": bciks_gamma,
        "bciks_alpha0": bciks_alpha0,
        "bciks_alpha1": bciks_alpha1,
        "bare_D_n_gamma": bare_gamma,
        "bare_D_n_alpha0": bare_alpha0,
    }


def analyze_cols(c_cols: int, sp: dict[str, F], l0: int, l1: int, support: int) -> dict:
    a5 = sp["a5"]
    a5_nz = sp["a5_nz"]
    a5_ood = sp["a5_ood"]
    p_exh_three = sp["p_exh_three"]

    # Deterministic JointList separation check: C(L0+1, 2) * (C - 1) < P < P^5 - 1.
    sep_bad = comb(l0 + 1, 2) * (c_cols - 1)
    assert sep_bad < P < P**5 - 1

    eps_ood = D0 * a5_ood  # single-point root probability for one nonzero codeword diff
    query1 = F(comb(support, QCOUNT), comb(N, QCOUNT))
    query2 = 2 * query1
    query2_18 = 2 * F(comb(support, 18), comb(N, 18))

    # OOD terms
    ood_terms = {
        "exhaustion_1draw": sp["p_exh_one"],
        "exhaustion_3draws": p_exh_three,
        "equal_points_3draws": sp["p_eq_three"],
        "pairwise_1draw_joint": comb(l0, 2) * eps_ood,
        "pairwise_1draw_percol": c_cols * comb(l0, 2) * eps_ood,
        "pairwise_2draw_joint": comb(l0, 2) * (eps_ood**2),
        "pairwise_2draw_percol": c_cols * comb(l0, 2) * (eps_ood**2),
        "pairwise_2of3_percol": 3 * c_cols * comb(l0, 2) * (eps_ood**2),
        "pairwise_3draw_joint": comb(l0, 2) * (eps_ood**3),
        "pairwise_3draw_percol": c_cols * comb(l0, 2) * (eps_ood**3),
        "linear_1draw_joint": l0 * eps_ood,
        "linear_1draw_percol": c_cols * l0 * eps_ood,
        "linear_2draw_union_percol": 2 * c_cols * l0 * eps_ood,
        "linear_3draw_union_joint": 3 * l0 * eps_ood,
        "linear_3draw_union_percol": 3 * c_cols * l0 * eps_ood,
        "linear_4draw_union_percol": 4 * c_cols * l0 * eps_ood,
        "linear_3draw_simul_same_joint": l0 * (eps_ood**3),
        "linear_3draw_simul_same_percol": c_cols * l0 * (eps_ood**3),
        "linear_3draw_simul_any_joint": (l0 * eps_ood) ** 3,
        "linear_3draw_simul_any_percol": c_cols * ((l0 * eps_ood) ** 3),
    }

    # JointFunctionalBinding bad sets over Lambda(W) with |Lambda(W)| <= L0 (proved given t in Lambda(W)).
    # 7 functional families: F1..F4 (row 27) + F5..F7 (z0, z1, z2); kappa has degree 7.
    func_terms = {
        "gamma_func_joint": l0 * 7 * (c_cols - 1) * a5_nz,
        "kappa_func_joint": l0 * 7 * a5,
        "round0_comp_joint": l0 * 6 * a5,
        "round1_comp_joint": l0 * 6 * a5,
    }

    # Local polynomial / protocol terms (F5H-A2T)
    theta_deg = 32 if c_cols == 30 else 30  # F5H uses 33 lanes (deg 32)
    local_terms = {
        "query_two_supports_17": query2,
        "query_two_supports_18": query2_18,
        "sumcheck_10_rounds_sum": 270 * a5,
        "sumcheck_1_round_max": 27 * a5,
        "payment_theta": theta_deg * a5,
        "zerocheck_z": 10 * a5,
        "semantic_mu_deg4": 4 * a5,
        "semantic_eta": a5,
        "opening_gamma_local": (c_cols - 1) * a5_nz,
        "opening_kappa_local": 7 * a5,
        "opening_two_folds_local": 12 * a5,
        "residual_rho_one_check": 16 * a5,
        "residual_rho_two_checks": 32 * a5,
        "final_claim_lambda": a5,
        "final_six_rounds": 12 * a5,
        "dual_copy_linear_all133": l0 * ((3192 + 532) * a5) ** 2,
        "dual_copy_quad_all133": (l0**2) * ((3192 + 532) * a5) ** 2,
        "poseidon24_d10_generic_scale": F(1, P**5),
        "decoder_bank_160": (
            F(c_cols * 1025 * l0 + 5 * 256 * l1, 2**TRIALS)
            + F(16 * (1025 * l0 + 256 * l1) * TRIALS, 2**496)
        ),
    }

    # Base non-OOD sum (excluding CA, hash collisions, and decoder bank)
    base_local_sum = (
        query2
        + local_terms["sumcheck_10_rounds_sum"]
        + local_terms["payment_theta"]
        + local_terms["zerocheck_z"]
        + local_terms["semantic_mu_deg4"]
        + local_terms["semantic_eta"]
        + local_terms["opening_gamma_local"]
        + local_terms["opening_kappa_local"]
        + local_terms["opening_two_folds_local"]
        + local_terms["residual_rho_two_checks"]
        + local_terms["final_claim_lambda"]
        + local_terms["final_six_rounds"]
        + local_terms["dual_copy_linear_all133"]
        + p_exh_three
    )
    base_func_sum = (
        query2
        + local_terms["sumcheck_10_rounds_sum"]
        + local_terms["payment_theta"]
        + local_terms["zerocheck_z"]
        + local_terms["semantic_mu_deg4"]
        + local_terms["semantic_eta"]
        + func_terms["gamma_func_joint"]
        + func_terms["kappa_func_joint"]
        + func_terms["round0_comp_joint"]
        + func_terms["round1_comp_joint"]
        + local_terms["residual_rho_two_checks"]
        + local_terms["final_claim_lambda"]
        + local_terms["final_six_rounds"]
        + local_terms["dual_copy_linear_all133"]
        + p_exh_three
    )
    bank = local_terms["decoder_bank_160"]

    # Row-wise max (per-query C in Q*C + k*V) vs full composed sum (V or loose (Q+k)*sum)
    non_ood_row_max = max(
        query2,
        local_terms["sumcheck_1_round_max"],
        local_terms["payment_theta"],
        func_terms["gamma_func_joint"],
        func_terms["kappa_func_joint"],
        func_terms["round0_comp_joint"],
        local_terms["residual_rho_two_checks"],
        local_terms["dual_copy_linear_all133"],
    )

    composed = {}
    for key in [
        "pairwise_3draw_joint",
        "pairwise_3draw_percol",
        "linear_3draw_simul_same_percol",
        "linear_3draw_simul_any_percol",
        "linear_1draw_joint",
        "linear_1draw_percol",
        "linear_3draw_union_joint",
        "linear_3draw_union_percol",
        "linear_4draw_union_percol",
        "pairwise_1draw_joint",
        "pairwise_1draw_percol",
    ]:
        x = ood_terms[key]
        composed[key] = {
            "ood_bits": bits(x),
            "per_query_max_bits": bits(max(non_ood_row_max, x)),
            "composed_local_sum_bits": bits(base_local_sum + x),
            "composed_func_sum_bits": bits(base_func_sum + x),
            "composed_func_plus_bank_bits": bits(base_func_sum + bank + x),
        }

    # Adaptive sequential attack expected-query cost in the per-column list model (no joint binding):
    # Step 1: hit 1-draw collision at z0 -> 1 / (C * C(L0,2) * eps_ood) queries
    # Step 2: fix colliding pair, grind r28 over other columns to hit z1 -> 1 / eps_ood queries
    # Step 3: grind r29 over other columns to hit z2 -> 1 / eps_ood queries
    atk_pairwise_percol_queries = 1 / ood_terms["pairwise_1draw_percol"] + 2 / eps_ood
    atk_linear_any_percol_queries = 1 / ood_terms["linear_1draw_percol"] + 2 / ood_terms["linear_1draw_joint"]
    atk_linear_same_percol_queries = 1 / ood_terms["linear_1draw_percol"] + 2 / eps_ood

    ca = correlated_agreement_screens(c_cols, MULT, a5, a5_nz)

    return {
        "cols": c_cols,
        "joint_list_separation_bad_Z": sep_bad,
        "ood_bits": {k: bits(v) for k, v in ood_terms.items()},
        "func_binding_bits": {k: bits(v) for k, v in func_terms.items()},
        "local_bits": {k: bits(v) for k, v in local_terms.items()},
        "base_non_ood_local_sum_bits": bits(base_local_sum),
        "base_non_ood_func_sum_bits": bits(base_func_sum),
        "base_non_ood_func_plus_bank_bits": bits(base_func_sum + bank),
        "composed": composed,
        "sequential_percol_attack_log2_queries": {
            "pairwise_3pt": f"{log2(atk_pairwise_percol_queries.numerator) - log2(atk_pairwise_percol_queries.denominator):.6f}",
            "linear_3pt_same": f"{log2(atk_linear_same_percol_queries.numerator) - log2(atk_linear_same_percol_queries.denominator):.6f}",
            "linear_3pt_any": f"{log2(atk_linear_any_percol_queries.numerator) - log2(atk_linear_any_percol_queries.denominator):.6f}",
        },
        "correlated_agreement_bits": {k: bits(v) for k, v in ca.items()},
    }


def multiplicity_sweep(sp: dict[str, F]) -> list[dict]:
    a5, a5_nz, a5_ood = sp["a5"], sp["a5_nz"], sp["a5_ood"]
    rows = []
    for m in range(1, 6):
        t0, l0, ell0 = johnson_stage(N0, D0, 1024, m)
        t1, l1, ell1 = johnson_stage(N, D1, 256, m)
        supp = max(ceildiv(t0, 4), t1) - 1
        q17 = 2 * F(comb(supp, 17), comb(N, 17))
        q18 = 2 * F(comb(supp, 18), comb(N, 18))
        u30 = 3 * 30 * l0 * D0 * a5_ood
        u36 = 3 * 36 * l0 * D0 * a5_ood
        ca30 = correlated_agreement_screens(30, m, a5, a5_nz)
        rows.append(
            {
                "m": m,
                "T0": t0,
                "L0": l0,
                "ell0_GS": ell0,
                "T1": t1,
                "L1": l1,
                "support": supp,
                "query2_17_bits": bits(q17),
                "query2_18_bits": bits(q18),
                "ood_3union_30_bits": bits(u30),
                "ood_3union_36_bits": bits(u36),
                "bch25_gamma_30_bits": bits(ca30["bch25_gamma"]),
                "bch25_alpha0_bits": bits(ca30["bch25_alpha0"]),
            }
        )
    return rows


def main() -> None:
    sp = exact_sampler_params()
    t0, l0, ell0 = johnson_stage(N0, D0, 1024, MULT)
    t1, l1, ell1 = johnson_stage(N, D1, 256, MULT)
    support = max(ceildiv(t0, 4), t1) - 1
    assert (t0, l0, t1, l1, support) == (288359, 1336, 72090, 1311, 72089)

    report = {
        "parameters": {
            "p": P,
            "field_order": P**5,
            "field_bits": f"{5 * log2(P):.6f}",
            "N": N,
            "N0": N0,
            "d0": D0,
            "d1": D1,
            "m": MULT,
            "T0": t0,
            "L0": l0,
            "ell0_GS": ell0,
            "T1": t1,
            "L1": l1,
            "ell1_GS": ell1,
            "support": support,
            "queries": QCOUNT,
            "ood_max_attempts": OOD_MAX_ATTEMPTS,
            "a5_bits": bits(sp["a5"]),
            "a5_nz_bits": bits(sp["a5_nz"]),
            "p_rej_bits": bits(sp["p_rej"]),
            "a5_ood_bits": bits(sp["a5_ood"]),
        },
        "C30_F5H_A2T": analyze_cols(30, sp, l0, l1, support),
        "C36_projected": analyze_cols(36, sp, l0, l1, support),
        "multiplicity_sweep": multiplicity_sweep(sp),
        "status": "Target not yet established",
    }
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
