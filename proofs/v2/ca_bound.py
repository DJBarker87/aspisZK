#!/usr/bin/env python3
"""Exact-rational correlated-agreement, hybrid-field G, and alternative-route audit for Aspis V2.

Uses fractions.Fraction for every probability; binary64 log2 is used only for
display (rounded to 6 decimal places). Verifies irreducibility of X^5 - X - 6
over M31 and Y^2 + 1 over F = M31[X]/(X^5 - X - 6), computes exact published
Johnson-regime CA bounds (BCIKS20 Thm 1.5/1.6 with n^2/|K|, BCH+25 / ECCC
2025/169 linear-in-n, Haböck 2025/2110 mutual CA, and Gao et al. 2025/870
applicability), evaluates the composed per-query total for the hybrid (F, G)
design with simultaneous OOD reordering, and evaluates Alternatives 4(a)-(c).

Run: python3 docs/v2-128/ca_bound.py
"""

from fractions import Fraction as Frac
from math import comb, isqrt, log2
import json

P = 2**31 - 1
H = 2**256
N = 2**24          # number of 4-point fibres (domain size N0 = 4*N = 2^26)
N0 = 4 * N         # 67,108,864 initial circle points
N1 = N             # 16,777,216 first-folded line points
N2 = N // 4        # 4,194,304 second-folded line points
K0 = 1024          # message dimension of C0 (degree bound D0 = 1024 on circle numerator)
D0 = 1024
D1 = 255
D2 = 63
QCOUNT = 17
MULT = 5
OOD_MAX_ATTEMPTS = 16
TRIALS = 160


def ceildiv(a: int, b: int) -> int:
    return (a + b - 1) // b


def bits(x: Frac) -> str:
    if x == 0:
        return "inf"
    return f"{log2(x.denominator) - log2(x.numerator):.6f}"


def bits_f(x: Frac) -> float:
    return log2(x.denominator) - log2(x.numerator)


# ---------------------------------------------------------------------------
# Polynomial arithmetic over M31 to verify irreducibility of X^5 - X - 6 and
# Y^2 + 1 over F = M31[X]/(X^5 - X - 6)
# ---------------------------------------------------------------------------

def poly_trim(a: list[int]) -> list[int]:
    a = [c % P for c in a]
    while a and a[-1] == 0:
        a.pop()
    return a


def poly_mul(a: list[int], b: list[int]) -> list[int]:
    if not a or not b:
        return []
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i + j] = (out[i + j] + x * y) % P
    return poly_trim(out)


def poly_mod(a: list[int], m: list[int]) -> list[int]:
    a = poly_trim(a)
    m = poly_trim(m)
    inv_lc = pow(m[-1], P - 2, P)
    dm = len(m) - 1
    while len(a) - 1 >= dm:
        factor = (a[-1] * inv_lc) % P
        shift = len(a) - 1 - dm
        for i in range(dm + 1):
            a[shift + i] = (a[shift + i] - factor * m[i]) % P
        a = poly_trim(a)
    return a


def poly_gcd(a: list[int], b: list[int]) -> list[int]:
    a, b = poly_trim(a), poly_trim(b)
    while b:
        a, b = b, poly_mod(a, b)
    if a:
        inv_lc = pow(a[-1], P - 2, P)
        a = [(c * inv_lc) % P for c in a]
    return a


def poly_powmod(base: list[int], exp: int, mod: list[int]) -> list[int]:
    res = [1]
    b = poly_mod(base, mod)
    e = exp
    while e > 0:
        if e & 1:
            res = poly_mod(poly_mul(res, b), mod)
        b = poly_mod(poly_mul(b, b), mod)
        e >>= 1
    return res


def verify_irreducibility() -> dict:
    # 1. Verify f(X) = X^5 - X - 6 is irreducible over M31:
    #    gcd(X^(p^k) - X, f) == 1 for k = 1, 2 (degree 5 has no factors of deg 1 or 2).
    f_mod = [(-6) % P, (-1) % P, 0, 0, 0, 1]
    xp = poly_powmod([0, 1], P, f_mod)
    xp_minus_x = poly_trim([xp[i] - (1 if i == 1 else 0) for i in range(max(len(xp), 2))])
    g1 = poly_gcd(xp_minus_x, f_mod)
    assert g1 == [1], f"X^5 - X - 6 has a linear factor: {g1}"

    xp2 = poly_powmod(xp, P, f_mod)
    xp2_minus_x = poly_trim([xp2[i] - (1 if i == 1 else 0) for i in range(max(len(xp2), 2))])
    g2 = poly_gcd(xp2_minus_x, f_mod)
    assert g2 == [1], f"X^5 - X - 6 has a quadratic factor: {g2}"

    # Verify X^(p^5) == X mod f_mod
    xp3 = poly_powmod(xp2, P, f_mod)
    xp4 = poly_powmod(xp3, P, f_mod)
    xp5 = poly_powmod(xp4, P, f_mod)
    assert xp5 == [0, 1], f"Frobenius order check failed: {xp5}"

    # 2. Verify Y^2 + 1 is irreducible over F = F_{p^5}:
    #    -1 is a non-square in F iff (-1)^((p^5 - 1)/2) == -1 mod p.
    assert P % 4 == 3
    p5 = P**5
    exp_half = (p5 - 1) // 2
    assert exp_half % 2 == 1
    euler_val = pow(P - 1, exp_half, P)
    assert euler_val == P - 1

    # Also check Frobenius on Y in F[Y]/(Y^2 + 1): Y^(p^5) = (Y^2)^((p^5-1)/2) * Y = (-1)^odd * Y = -Y != Y.
    # Because Y^(p^5) = -Y != Y, Y does not lie in F = F_{p^5}, so Y^2 + 1 has no root in F.
    # And Y^(p^10) = (-Y)^(p^5) = -(-Y) = Y, confirming |G| = p^10.
    return {
        "p": P,
        "p_mod_4": P % 4,
        "f_poly": "X^5 - X - 6",
        "f_irreducible_over_M31": True,
        "g_poly": "Y^2 + 1 (r = -1)",
        "half_order_p5_is_odd": True,
        "euler_criterion_neg1_in_F": "-1 (non-square)",
        "g_irreducible_over_F": True,
        "F_order": p5,
        "F_bits": f"{5 * log2(P):.6f}",
        "G_order": p5 * p5,
        "G_bits": f"{10 * log2(P):.6f}",
    }


def johnson_stage(n: int, d: int, nominal: int, m: int) -> tuple[int, int, int]:
    """Compute agreement threshold T, Johnson Cauchy-Schwarz list cap L, and GS list bound ell."""
    t = 1 + isqrt(n * nominal * (2 * m + 1) ** 2 // (4 * m * m))
    ell = (m * t - 1) // d
    assert (ell + 1) * m * t - d * ell * (ell + 1) // 2 > n * m * (m + 1) // 2
    assert t * t > n * d
    list_cap = n * (t - d) // (t * t - n * d)
    assert (list_cap + 1) * (t * t - n * d) > n * (t - d)
    return t, list_cap, ell


def exact_sampler_params() -> dict[str, Frac]:
    """Exact rational atoms for F and G samplers."""
    p5 = P**5
    p10 = p5 * p5
    a5 = Frac(ceildiv(H, p5), H)
    a5_nz = Frac(ceildiv(H, p5 - 1), H)
    q5, r5 = divmod(H, p5)
    rej_preimages = P * (q5 + 1) if r5 >= P else r5 * (q5 + 1) + (P - r5) * q5
    p_rej = Frac(rej_preimages, H)
    a5_ood = a5 / (1 - p_rej)
    p_exh_one = p_rej**OOD_MAX_ATTEMPTS
    p_exh_three = 3 * p_exh_one
    p_eq_three = 3 * a5_ood

    # Two independent 256-bit SHA-256 blocks for G = F + Y*F:
    # x0 = ordinary_sample_f(block0), x1 = ordinary_sample_f(block1) -> exact max atom a5^2.
    # For nonzero gamma in (F \ {0}) x F subset G \ {0}: x0 = gamma_sample_f(block0),
    # x1 = ordinary_sample_f(block1) -> exact max atom a5_nz * a5, zero abort probability.
    a10 = a5 * a5
    a10_nz = a5_nz * a5
    # Reference ideal 512-bit reduction mod p^10:
    a10_mod = Frac(ceildiv(H * H, p10), H * H)
    return {
        "a5": a5,
        "a5_nz": a5_nz,
        "p_rej": p_rej,
        "a5_ood": a5_ood,
        "p_exh_one": p_exh_one,
        "p_exh_three": p_exh_three,
        "p_eq_three": p_eq_three,
        "a10": a10,
        "a10_nz": a10_nz,
        "a10_mod": a10_mod,
    }


def ca_bounds_for_field(
    c_cols: int,
    m: int,
    a_full: Frac,
    a_nz: Frac,
    l0: int,
    l1: int,
    n0: int = N0,
    d0: int = D0,
) -> dict[str, Frac]:
    """Exact published Johnson-regime correlated-agreement bounds for gamma, alpha0, alpha1.

    Includes:
    - BCIKS20 Thm 1.5 (parameterized curves, n^2 form) and Thm 1.6 (affine spaces, n^2 form);
    - OOD.md's erroneous linear-n BCIKS row for explicit correction comparison;
    - BCH+25 / ECCC 2025/169 (linear-in-n, both curve and affine, plus exact GS integer ell);
    - Haböck 2025/2110 mutual CA (BCH+25/AspisWide bad-response-strategy form + conservative
      L0*BCIKS20 and ell*BCIKS20 n^2 envelopes).
    """
    n1 = n0 // 4
    n2 = n0 // 16
    rho = Frac(d0, n0)  # nominal rate 2^-16 at n0=2^26, d0=1024
    # Exact sqrt(1/rho) when n0/d0 is a power of 4:
    inv_rho_int = n0 // d0
    sqrt_inv_rho = isqrt(inv_rho_int)
    assert sqrt_inv_rho * sqrt_inv_rho == inv_rho_int, "n0/d0 must be a perfect square"

    deg_gamma = c_cols - 1
    deg_fold = 3

    mh = Frac(2 * m + 1, 2)
    mh7 = mh**7
    rho_m32 = Frac(sqrt_inv_rho**3, 1)
    ell_cont = mh * sqrt_inv_rho  # (m + 1/2) / sqrt(rho)

    # Exact integer GS list bounds at each stage
    t0, _, ell0_gs = johnson_stage(n0, d0, d0, m)
    t1, _, ell1_gs = johnson_stage(n1, d0 // 4 - 1, d0 // 4, m)
    t2, _, ell2_gs = johnson_stage(n2, d0 // 16 - 1, d0 // 16, m)

    # 1. BCIKS (2020) exact published n^2 forms:
    #    Thm 1.5 (curves, degree D): D * (m + 1/2)^7 / (3 * rho^(3/2)) * n^2 * a
    #    Thm 1.6 (affine spaces, independent coeffs): (m + 1/2)^7 / (3 * rho^(3/2)) * n^2 * a
    bciks15_gamma_pow = deg_gamma * mh7 * rho_m32 * (n0 * n0) * a_nz / 3
    bciks16_gamma_aff = mh7 * rho_m32 * (n0 * n0) * a_full / 3
    bciks15_alpha0 = deg_fold * mh7 * rho_m32 * (n1 * n1) * a_full / 3
    bciks15_alpha1 = deg_fold * mh7 * rho_m32 * (n2 * n2) * a_full / 3

    # OOD.md erroneous linear-n BCIKS row (retained only to document the exact error)
    ood_err_bciks_gamma = deg_gamma * mh7 * rho_m32 * n0 * a_nz / 3
    ood_err_bciks_alpha0 = deg_fold * mh7 * rho_m32 * n1 * a_full / 3
    ood_err_bciks_alpha1 = deg_fold * mh7 * rho_m32 * n2 * a_full / 3

    # 2. BCH+25 / ECCC 2025/169 (ePrint 2025/2055) & AspisWide Lean formalization (linear in n):
    #    Curve:  D * ell * ((2/3) * ell^4 * rho + 1) * n * a
    #    Affine:     ell * ((2/3) * ell^4 * rho + 1) * n * a
    bch_factor = ell_cont * (Frac(2, 3) * (ell_cont**4) * rho + 1)
    bch25_gamma_pow = deg_gamma * bch_factor * n0 * a_nz
    bch25_gamma_aff = bch_factor * n0 * a_full
    bch25_alpha0 = deg_fold * bch_factor * n1 * a_full
    bch25_alpha1 = deg_fold * bch_factor * n2 * a_full

    # Using exact integer GS ell at each stage (strictly tighter than continuous (m+1/2)/sqrt(rho))
    bch_f0_gs = ell0_gs * (Frac(2, 3) * (ell0_gs**4) * rho + 1)
    bch_f1_gs = ell1_gs * (Frac(2, 3) * (ell1_gs**4) * Frac(d0 // 4 - 1, n1) + 1)
    bch_f2_gs = ell2_gs * (Frac(2, 3) * (ell2_gs**4) * Frac(d0 // 16 - 1, n2) + 1)
    bch25_gs_gamma_pow = deg_gamma * bch_f0_gs * n0 * a_nz
    bch25_gs_gamma_aff = bch_f0_gs * n0 * a_full
    bch25_gs_alpha0 = deg_fold * bch_f1_gs * n1 * a_full
    bch25_gs_alpha1 = deg_fold * bch_f2_gs * n2 * a_full

    # 3. Haböck (2025, ePrint 2025/2110) Mutual CA up to Johnson:
    #    (i)  BCH+25 / AspisWide global branch-sum form is already mutual/strong CA
    #         (bad-response strategy bound = bch25_* above).
    #    (ii) Conservative n^2 MCA envelope multiplying BCIKS20 Thm 1.5/1.6 by Johnson list cap L0/L1.
    hab25_mca_n2_gamma_pow = l0 * bciks15_gamma_pow
    hab25_mca_n2_gamma_aff = l0 * bciks16_gamma_aff
    hab25_mca_n2_alpha0 = l1 * bciks15_alpha0
    hab25_mca_n2_alpha1 = l1 * bciks15_alpha1

    # 4. Toy unproved linear references (for Task 4c comparison only):
    bare_Dn_gamma_pow = deg_gamma * n0 * a_nz
    bare_n_gamma_aff = n0 * a_full
    bare_n2_gamma_aff = (n0 * n0) * a_full

    return {
        "bciks15_n2_gamma_pow": bciks15_gamma_pow,
        "bciks16_n2_gamma_aff": bciks16_gamma_aff,
        "bciks15_n2_alpha0": bciks15_alpha0,
        "bciks15_n2_alpha1": bciks15_alpha1,
        "ood_err_bciks_n1_gamma_pow": ood_err_bciks_gamma,
        "ood_err_bciks_n1_alpha0": ood_err_bciks_alpha0,
        "ood_err_bciks_n1_alpha1": ood_err_bciks_alpha1,
        "bch25_gamma_pow": bch25_gamma_pow,
        "bch25_gamma_aff": bch25_gamma_aff,
        "bch25_alpha0": bch25_alpha0,
        "bch25_alpha1": bch25_alpha1,
        "bch25_gs_gamma_pow": bch25_gs_gamma_pow,
        "bch25_gs_gamma_aff": bch25_gs_gamma_aff,
        "bch25_gs_alpha0": bch25_gs_alpha0,
        "bch25_gs_alpha1": bch25_gs_alpha1,
        "hab25_mca_n2_gamma_pow": hab25_mca_n2_gamma_pow,
        "hab25_mca_n2_gamma_aff": hab25_mca_n2_gamma_aff,
        "hab25_mca_n2_alpha0": hab25_mca_n2_alpha0,
        "hab25_mca_n2_alpha1": hab25_mca_n2_alpha1,
        "bare_Dn_gamma_pow": bare_Dn_gamma_pow,
        "bare_n_gamma_aff": bare_n_gamma_aff,
        "bare_n2_gamma_aff": bare_n2_gamma_aff,
    }


def composed_hybrid_audit(
    c_cols: int,
    sp: dict[str, Frac],
    l0: int,
    l1: int,
    support: int,
    independent_gamma: bool,
) -> dict:
    """Composed per-query soundness total for Hybrid (F, G) + simultaneous OOD reordering."""
    a5, a5_ood = sp["a5"], sp["a5_ood"]
    a10, a10_nz = sp["a10"], sp["a10_nz"]

    ca_g = ca_bounds_for_field(c_cols, MULT, a10, a10_nz, l0, l1)

    query2 = 2 * Frac(comb(support, QCOUNT), comb(N, QCOUNT))
    eps_ood = D0 * a5_ood

    # Simultaneous 3-point OOD (reordered from OOD.md §7)
    ood_simul_joint_pair = comb(l0, 2) * (eps_ood**3)
    ood_simul_percol_pair = c_cols * comb(l0, 2) * (eps_ood**3)
    ood_simul_any_linear = c_cols * ((l0 * eps_ood) ** 3)

    # JointFunctionalBinding in hybrid (F, G):
    # - gamma in G (deg C-1 for powers, deg 1 for independent coeffs), 7 functional families
    # - kappa in F (deg 7 polynomial over G evaluated in F subset G -> <= 7 roots in F)
    # - round0, round1 in G (deg 6 polynomial over G evaluated at alpha0, alpha1 in G)
    gamma_deg = 1 if independent_gamma else (c_cols - 1)
    gamma_atom = a10 if independent_gamma else a10_nz
    func_gamma_g = l0 * 7 * gamma_deg * gamma_atom
    func_kappa_f = l0 * 7 * a5
    func_round0_g = l0 * 6 * a10
    func_round1_g = l0 * 6 * a10

    theta_deg = 32 if c_cols == 30 else 30
    # All non-CA row terms (excluding SHA-256 & Poseidon2-24 birthday terms and decoder bank)
    fixed_terms = {
        "query_two_supports_17": query2,
        "sumcheck_10_rounds_sum": 270 * a5,
        "sumcheck_1_round_max": 27 * a5,
        "payment_theta": theta_deg * a5,
        "zerocheck_z": 10 * a5,
        "semantic_mu_deg4": 4 * a5,
        "semantic_eta": a5,
        "dual_copy_linear_all133": l0 * ((3192 + 532) * a5) ** 2,
        "dual_copy_quad_all133": (l0**2) * ((3192 + 532) * a5) ** 2,
        "ood_simul_3pt_joint_pair": ood_simul_joint_pair,
        "ood_simul_3pt_percol_pair": ood_simul_percol_pair,
        "ood_simul_3pt_any_linear": ood_simul_any_linear,
        "ood_exhaustion_3draws": sp["p_exh_three"],
        "func_gamma_G": func_gamma_g,
        "func_kappa_F": func_kappa_f,
        "func_round0_G": func_round0_g,
        "func_round1_G": func_round1_g,
        "residual_rho_two_checks_F": 32 * a5,
        "final_claim_lambda_F": a5,
        "final_six_rounds_F": 12 * a5,
        "decoder_bank_160": (
            Frac(c_cols * 1025 * l0 + 5 * 256 * l1, 2**TRIALS)
            + Frac(16 * (1025 * l0 + 256 * l1) * TRIALS, 2**496)
        ),
    }

    non_ca_sum = (
        query2
        + fixed_terms["sumcheck_10_rounds_sum"]
        + fixed_terms["payment_theta"]
        + fixed_terms["zerocheck_z"]
        + fixed_terms["semantic_mu_deg4"]
        + fixed_terms["semantic_eta"]
        + fixed_terms["dual_copy_linear_all133"]
        + ood_simul_joint_pair
        + sp["p_exh_three"]
        + func_gamma_g
        + func_kappa_f
        + func_round0_g
        + func_round1_g
        + fixed_terms["residual_rho_two_checks_F"]
        + fixed_terms["final_claim_lambda_F"]
        + fixed_terms["final_six_rounds_F"]
    )
    bank = fixed_terms["decoder_bank_160"]

    # Three CA regimes over G:
    # (1) BCH+25 / ECCC 2025/169 / Hab25 linear-in-n
    # (2) BCIKS20 Thm 1.5/1.6 exact n^2
    # (3) Conservative L0-inflated n^2 MCA envelope
    ca_bch = (
        (ca_g["bch25_gamma_aff"] if independent_gamma else ca_g["bch25_gamma_pow"])
        + ca_g["bch25_alpha0"]
        + ca_g["bch25_alpha1"]
    )
    ca_bciks = (
        (ca_g["bciks16_n2_gamma_aff"] if independent_gamma else ca_g["bciks15_n2_gamma_pow"])
        + ca_g["bciks15_n2_alpha0"]
        + ca_g["bciks15_n2_alpha1"]
    )
    ca_hab_n2 = (
        (ca_g["hab25_mca_n2_gamma_aff"] if independent_gamma else ca_g["hab25_mca_n2_gamma_pow"])
        + ca_g["hab25_mca_n2_alpha0"]
        + ca_g["hab25_mca_n2_alpha1"]
    )

    # Row-wise max C_row (for Q*C_row + k*V)
    row_max_bch = max(
        query2,
        fixed_terms["sumcheck_1_round_max"],
        fixed_terms["payment_theta"],
        func_kappa_f,
        fixed_terms["residual_rho_two_checks_F"],
        ca_g["bch25_gamma_aff"] if independent_gamma else ca_g["bch25_gamma_pow"],
        ca_g["bch25_alpha0"],
        ca_g["bch25_alpha1"],
    )
    row_max_bciks = max(
        row_max_bch,
        ca_g["bciks16_n2_gamma_aff"] if independent_gamma else ca_g["bciks15_n2_gamma_pow"],
        ca_g["bciks15_n2_alpha0"],
        ca_g["bciks15_n2_alpha1"],
    )

    return {
        "cols": c_cols,
        "batching_mode": "independent_affine" if independent_gamma else "powers_of_gamma",
        "ca_terms_bits": {k: bits(v) for k, v in ca_g.items()},
        "fixed_terms_bits": {k: bits(v) for k, v in fixed_terms.items()},
        "ca_total_bch25_bits": bits(ca_bch),
        "ca_total_bciks20_n2_bits": bits(ca_bciks),
        "ca_total_hab25_n2_mca_bits": bits(ca_hab_n2),
        "per_query_row_max_bch25_bits": bits(row_max_bch),
        "per_query_row_max_bciks20_n2_bits": bits(row_max_bciks),
        "composed_sum_bch25_bits": bits(non_ca_sum + ca_bch),
        "composed_sum_bciks20_n2_bits": bits(non_ca_sum + ca_bciks),
        "composed_sum_hab25_n2_mca_bits": bits(non_ca_sum + ca_hab_n2),
        "composed_sum_bch25_plus_bank_bits": bits(non_ca_sum + ca_bch + bank),
        "composed_sum_bciks20_n2_plus_bank_bits": bits(non_ca_sum + ca_bciks + bank),
    }


def alt4b_domain_sweep(sp: dict[str, Frac], c_cols: int = 30) -> dict:
    """Alternative 4(b): Exhaustive sweep of blowup B = 2^b (n0 = 1024 * B) and m = 1..5 over F."""
    a5, a5_nz = sp["a5"], sp["a5_nz"]
    deg_gamma = c_cols - 1

    # 1. Analytical impossibility under BCIKS20 n^2 over F for K0 = 1024:
    #    For any B >= 1, m >= 3:
    #    eps_BCIKS_affine = (m + 1/2)^7 / 3 * B^(7/2) * K0^2 * a5
    #    Even at B = 1, m = 3 (smallest valid m in BCIKS20), check bits < 128:
    bciks_b1_m3_aff = (Frac(7, 2) ** 7) * (K0**2) * a5 / 3
    assert bits_f(bciks_b1_m3_aff) < 128.0

    # Check even m = 1 (outside BCIKS m >= 3 hypothesis) at B = 2 (smallest non-trivial blowup):
    # At B = 2 (rho = 1/2), Johnson agreement threshold alpha = sqrt(1/2)*(1 + 1/(2m)) > 1 for m = 1!
    bciks_b2_m3_aff = (Frac(7, 2) ** 7) * (2**3) * isqrt(2)  # exact bound below via rational square
    # Use exact rational bound at B = 4 (rho = 1/4, sqrt(1/rho) = 2), m = 3:
    bciks_b4_m3_aff = (Frac(7, 2) ** 7) * (2**3) * ((4 * K0) ** 2) * a5 / 3
    assert bits_f(bciks_b4_m3_aff) < 128.0

    # 2. Sweep all even powers b = 2, 4, ..., 16 (so sqrt(1/rho) = 2^(b/2) is exact integer)
    #    and odd b via rational upper/lower sqrt, for m = 1..5:
    rows = []
    for b in range(1, 17):
        B = 1 << b
        n0 = K0 * B
        n_fibres = n0 // 4
        if n_fibres < 64:
            continue
        rho = Frac(1, B)
        # Rational lower bound on 1/sqrt(rho) = sqrt(B) to get exact lower bound on eps (upper bound on bits)
        # For exactness: use floor(sqrt(B * 2^40)) / 2^20
        inv_sqrt_rho = Frac(isqrt(B * (1 << 40)), 1 << 20)
        for m in range(1, 6):
            # Agreement fraction alpha = sqrt(rho) * (1 + 1/(2m))
            # Check non-trivial Johnson regime: alpha < 1
            if (2 * m + 1) ** 2 >= 4 * m * m * B:
                continue
            t0 = 1 + isqrt(n0 * K0 * (2 * m + 1) ** 2 // (4 * m * m))
            supp = ceildiv(t0, 4) - 1
            if supp >= n_fibres:
                continue
            # Minimum queries q for 2 * C(supp, q) / C(n_fibres, q) < 2^-128
            # Compute iteratively
            q_min = 0
            num = 1
            den = 1
            while q_min < 200 and 2 * num * (1 << 128) >= den:
                if supp - q_min <= 0:
                    q_min = 999
                    break
                num *= supp - q_min
                den *= n_fibres - q_min
                q_min += 1

            mh = Frac(2 * m + 1, 2)
            # BCIKS20 n^2 (affine D=1 and curve D=29)
            bciks_aff = (mh**7) * (inv_sqrt_rho**3) * (n0 * n0) * a5 / 3
            bciks_pow = deg_gamma * (mh**7) * (inv_sqrt_rho**3) * (n0 * n0) * a5_nz / 3
            # BCH+25 linear-in-n (affine D=1 and curve D=29)
            ell = mh * inv_sqrt_rho
            bch_f = ell * (Frac(2, 3) * (ell**4) * rho + 1)
            bch_aff = bch_f * n0 * a5
            bch_pow = deg_gamma * bch_f * n0 * a5_nz

            if bits_f(bch_aff) >= 120.0 or b in (2, 3, 4, 5, 6, 8, 12, 16):
                rows.append(
                    {
                        "b": b,
                        "B": B,
                        "n0": n0,
                        "m": m,
                        "q_min_128": q_min,
                        "bciks16_n2_aff_bits": bits(bciks_aff),
                        "bciks15_n2_pow_bits": bits(bciks_pow),
                        "bch25_aff_bits": bits(bch_aff),
                        "bch25_pow_bits": bits(bch_pow),
                        "bciks_passes_128": bits_f(bciks_aff) > 128.0 and m >= 3,
                        "bch25_aff_passes_128": bits_f(bch_aff) > 128.0,
                        "bch25_pow_passes_128": bits_f(bch_pow) > 128.0,
                    }
                )

    any_bciks_m3 = any(r["bciks_passes_128"] for r in rows)
    assert not any_bciks_m3, "Unexpected BCIKS20 n^2 pass over F!"
    feasible_bch_aff = [r for r in rows if r["bch25_aff_passes_128"]]
    feasible_bch_pow = [r for r in rows if r["bch25_pow_passes_128"]]
    min_q_bch_aff = min((r["q_min_128"] for r in feasible_bch_aff), default=None)
    min_q_bch_pow = min((r["q_min_128"] for r in feasible_bch_pow), default=None)

    # Unique decoding reference at delta = (1 - rho)/2: query hit <= (1 + rho)/2 -> ~1 bit/query -> 130 queries
    ud_q_min = 130
    return {
        "bciks_b1_m3_aff_bits": bits(bciks_b1_m3_aff),
        "bciks_b4_m3_aff_bits": bits(bciks_b4_m3_aff),
        "bciks_n2_possible_over_F": False,
        "bch25_aff_feasible_count": len(feasible_bch_aff),
        "bch25_pow_feasible_count": len(feasible_bch_pow),
        "bch25_aff_min_queries_for_128": min_q_bch_aff,
        "bch25_pow_min_queries_for_128": min_q_bch_pow,
        "unique_decoding_min_queries_for_128": ud_q_min,
        "bch25_feasible_rows": feasible_bch_aff,
        "sample_rows": [r for r in rows if r["m"] in (1, 3, 5) and r["b"] in (2, 3, 4, 5, 6, 8, 12, 16)],
    }


def alt4c_conjecture_routes(sp: dict[str, Frac], c_cols: int = 30) -> dict:
    """Alternative 4(c): Named conjecture routes over F (bits only, no adoption)."""
    a5, a5_nz = sp["a5"], sp["a5_nz"]
    deg_gamma = c_cols - 1

    # Route C1: BCIKS Conjecture 8.4 (up-to-capacity, refuted in general by Crites-Stewart ePrint 2025/2046)
    #   Stated error form: O(n^2 / (eta^2 * |F|)) or even O(n^2 / |F|) at fixed domain n0 = 2^26:
    c1_n2_n26 = (N0 * N0) * a5  # 103.000 bits -> FAILS 128 even without eta or D!
    #   Even shrinking domain to capacity regime (rho = 2^-8 -> n0 = 2^18, 17 queries give 17*8 - 1 = 135 bits):
    n0_cap = K0 * 256  # 2^18
    c1_n2_n18_aff = (n0_cap * n0_cap) * a5  # 155 - 36 = 119.000 bits -> STILL FAILS 128!
    c1_n2_n18_pow = deg_gamma * (n0_cap * n0_cap) * a5_nz  # 114.142 bits -> FAILS!

    # Route C2: Linear-in-n capacity conjecture (O(D * n / (eta * |F|))) at n0 = 2^18 (rho = 2^-8, eta = 2^-9):
    #   (Not proved, and up-to-capacity CA is refuted over structured domains by ePrint 2025/2046;
    #    ECCC 2025/169 also proves Omega(n^1.99) lower bound at/beyond Johnson for some RS codes.)
    eta_inv_cap = 512  # eta = 2^-9 so 1 - rho - eta = 1 - 3*2^-9 -> 17 queries: 17*(9 - log2(3)) = 126.05 -> use rho=2^-9 (n0=2^19)
    n0_cap9 = K0 * 512  # 2^19, rho = 2^-9, eta = 2^-10 -> agreement <= 3 * 2^-10 = 2^-8.415 -> 17 queries = 142.05 bits
    c2_lin_n19_aff = 1024 * n0_cap9 * a5       # n / (eta * |F|) = 2^29 / p^5 = 126.000 bits (FAILS!)
    c2_lin_n19_bare_aff = n0_cap9 * a5         # n / |F| = 136.000 bits (ignoring 1/eta)
    c2_lin_n19_bare_pow = deg_gamma * n0_cap9 * a5_nz  # D*n/|F| = 131.142 bits (ignoring 1/eta)

    # Route C3: Optimistic Johnson-regime linear conjecture at current n0 = 2^26 (0 bytes, 0 CU):
    #   Assumes eps <= c * D * n0 / |F| (powers) or c * n0 / |F| (affine) at Johnson radius m = 5.
    c3_pow_c1 = deg_gamma * N0 * a5_nz         # 124.142 bits -> FAILS 128 even with constant c = 1!
    c3_aff_c1 = N0 * a5                        # 129.000 bits -> passes ONLY if c < 2 (and affine D = 1)!
    c3_aff_L0 = 1336 * N0 * a5                 # 118.616 bits -> FAILS if even one factor of L0 appears!

    # Route C4: Gao-Cai-Xu-Kan ePrint 2025/870 (proved ONLY for randomly punctured / folded RS codes):
    #   If misapplied to deterministic circle code with proved Johnson list-decoding p = 1 - sqrt(rho):
    #   output radius delta <= 1 - sqrt(1 - p) = 1 - rho^(1/4) = 15/16 -> 17 queries give only:
    q17_rho14 = 2 * Frac(comb(N // 16, 17), comb(N, 17))  # 67.000 bits!
    #   And even if misapplied with L = 1 and t = 30 at n0 = 2^26 over F:
    gcxk_t30_L1 = 30 * N0 * a5  # 124.093 bits -> FAILS 128!

    return {
        "C1_bciks_conj84_n2_at_n26_aff_bits": bits(c1_n2_n26),
        "C1_bciks_conj84_n2_at_n18_aff_bits": bits(c1_n2_n18_aff),
        "C1_bciks_conj84_n2_at_n18_pow_bits": bits(c1_n2_n18_pow),
        "C2_cap_linear_with_eta_n19_aff_bits": bits(c2_lin_n19_aff),
        "C2_cap_linear_no_eta_n19_aff_bits": bits(c2_lin_n19_bare_aff),
        "C2_cap_linear_no_eta_n19_pow_bits": bits(c2_lin_n19_bare_pow),
        "C3_johnson_linear_c1_n26_pow_bits": bits(c3_pow_c1),
        "C3_johnson_linear_c1_n26_aff_bits": bits(c3_aff_c1),
        "C3_johnson_linear_L0_n26_aff_bits": bits(c3_aff_L0),
        "C4_eprint2025_870_johnson_p_17q_bits": bits(q17_rho14),
        "C4_eprint2025_870_t30_L1_n26_F_bits": bits(gcxk_t30_L1),
    }


def main() -> None:
    irred = verify_irreducibility()
    sp = exact_sampler_params()
    t0, l0, ell0 = johnson_stage(N0, D0, K0, MULT)
    t1, l1, ell1 = johnson_stage(N1, D1, 256, MULT)
    t2, l2, ell2 = johnson_stage(N2, D2, 64, MULT)
    support = max(ceildiv(t0, 4), t1) - 1
    assert (t0, l0, t1, l1, support) == (288359, 1336, 72090, 1311, 72089)

    ca_f_30 = ca_bounds_for_field(30, MULT, sp["a5"], sp["a5_nz"], l0, l1)
    ca_f_36 = ca_bounds_for_field(36, MULT, sp["a5"], sp["a5_nz"], l0, l1)
    ca_g_30 = ca_bounds_for_field(30, MULT, sp["a10"], sp["a10_nz"], l0, l1)
    ca_g_36 = ca_bounds_for_field(36, MULT, sp["a10"], sp["a10_nz"], l0, l1)

    # Also check Alternative 4(a) at m = 1..5 for alpha0, alpha1 in F
    alt4a_m_sweep = []
    for m in range(1, 6):
        tm0, lm0, _ = johnson_stage(N0, D0, K0, m)
        tm1, lm1, _ = johnson_stage(N1, D1, 256, m)
        sup_m = max(ceildiv(tm0, 4), tm1) - 1
        q17_m = 2 * Frac(comb(sup_m, 17), comb(N, 17))
        ca_m = ca_bounds_for_field(30, m, sp["a5"], sp["a5_nz"], lm0, lm1)
        alt4a_m_sweep.append(
            {
                "m": m,
                "query2_17_bits": bits(q17_m),
                "alpha0_bciks15_n2_F_bits": bits(ca_m["bciks15_n2_alpha0"]),
                "alpha1_bciks15_n2_F_bits": bits(ca_m["bciks15_n2_alpha1"]),
                "alpha0_bch25_F_bits": bits(ca_m["bch25_alpha0"]),
                "alpha1_bch25_F_bits": bits(ca_m["bch25_alpha1"]),
            }
        )

    # Exact proof-size audit (bytes)
    proof_deltas = {
        "simultaneous_ood_headers": -10,
        "inactive_G_vs_F": +20,
        "round0_G_vs_F": +120,
        "round1_G_vs_F": +120,
        "final_message_G_vs_F": +1280,
        "folded_leaves_17q_G_vs_F": +1360,
        "certificate_6rounds_G_vs_F": +240,
        "hybrid_G_only_delta": +3140,
        "hybrid_G_plus_simul_ood_delta": +3130,
        "F5H_A4T_base_bytes": 73458,
        "F5H_A4T_hybrid_G_simul_ood_bytes": 73458 + 3130,
        "F5H_A2T_base_bytes": 57842,
        "F5H_A2T_hybrid_G_simul_ood_bytes": 57842 + 3130,
        "F5H_A8T_base_bytes": 98146 - 240,
        "F5H_A8T_hybrid_G_simul_ood_bytes": 98146 - 240 + 3130,
    }

    report = {
        "irreducibility": irred,
        "parameters": {
            "N0": N0,
            "N1": N1,
            "N2": N2,
            "K0": K0,
            "D0": D0,
            "D1": D1,
            "D2": D2,
            "m": MULT,
            "T0": t0,
            "L0": l0,
            "ell0_GS": ell0,
            "T1": t1,
            "L1": l1,
            "ell1_GS": ell1,
            "T2": t2,
            "L2": l2,
            "ell2_GS": ell2,
            "support": support,
            "a5_bits": bits(sp["a5"]),
            "a5_nz_bits": bits(sp["a5_nz"]),
            "a5_ood_bits": bits(sp["a5_ood"]),
            "a10_bits": bits(sp["a10"]),
            "a10_nz_bits": bits(sp["a10_nz"]),
            "a10_mod_bits": bits(sp["a10_mod"]),
        },
        "CA_in_F_C30_bits": {k: bits(v) for k, v in ca_f_30.items()},
        "CA_in_F_C36_bits": {k: bits(v) for k, v in ca_f_36.items()},
        "CA_in_G_C30_bits": {k: bits(v) for k, v in ca_g_30.items()},
        "CA_in_G_C36_bits": {k: bits(v) for k, v in ca_g_36.items()},
        "composed_C30_powers": composed_hybrid_audit(30, sp, l0, l1, support, False),
        "composed_C30_affine": composed_hybrid_audit(30, sp, l0, l1, support, True),
        "composed_C36_powers": composed_hybrid_audit(36, sp, l0, l1, support, False),
        "composed_C36_affine": composed_hybrid_audit(36, sp, l0, l1, support, True),
        "proof_size_deltas": proof_deltas,
        "alt4a_gamma_G_alpha_F": alt4a_m_sweep,
        "alt4b_domain_sweep_over_F": alt4b_domain_sweep(sp, 30),
        "alt4c_conjecture_routes_over_F": alt4c_conjecture_routes(sp, 30),
        "status": "Target not yet established",
    }
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
