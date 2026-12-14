#!/usr/bin/env python3
"""Exact-rational smaller-domain security, proof-size, and CU screening for Aspis V2.

Evaluates leaf domains N = 2^b for b in {18, 19, 20, 21, 22, 23, 24} on the
current binary + G-aff + simultaneous 3-point OOD design (COLS = 30, K0 = 1024,
rate rho = 1024 / (4N) = 2^(8 - b), m = 5).

Reuses the exact rational formulas from ca_bound.py, ood_bound.py, and
security128.py. Every probability is computed with fractions.Fraction; binary64
log2 is used only for display.

Run: python3 docs/v2-128/domain2_bound.py
"""

from fractions import Fraction as Frac
from math import comb, isqrt, log2
import json
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import ca_bound

P = ca_bound.P
H = ca_bound.H
K0 = 1024
D0 = 1024
D1 = 255
D2 = 63
COLS = 30
TRIALS = 160


def ceildiv(a: int, b: int) -> int:
    return (a + b - 1) // b


def bits(x: Frac) -> str:
    if x == 0:
        return "inf"
    return f"{log2(x.denominator) - log2(x.numerator):.6f}"


def bits_f(x: Frac) -> float:
    return log2(x.denominator) - log2(x.numerator)


def inv_sqrt_rho_upper(inv_rho: int) -> Frac:
    """Exact rational upper bound on sqrt(inv_rho) (exact when inv_rho is a square)."""
    s = isqrt(inv_rho)
    if s * s == inv_rho:
        return Frac(s, 1)
    # 60-bit fractional precision: ceil(sqrt(inv_rho * 2^120)) / 2^60
    scale = 1 << 60
    scaled = inv_rho * scale * scale
    r = isqrt(scaled)
    if r * r < scaled:
        r += 1
    assert r * r >= scaled
    return Frac(r, scale)


def exact_binary_merkle_worst_case(levels: int, q: int, active_bits: int) -> tuple[int, int]:
    """Exact worst-case (siblings, parents) for q distinct leaves in a binary tree."""
    sibs = 2 - q
    parents = 0
    for k in range(1, levels):
        nk = min(q, 1 << max(0, active_bits - k))
        sibs += nk
        parents += nk
    parents += 1
    return sibs, parents


def exact_proof_bytes_binary_gaff(b: int, q: int) -> tuple[int, tuple[int, int, int], int]:
    """Exact wire length in bytes for binary F5H-A2T + G-aff + simultaneous OOD.

    Anchored to f5w24_format.rs (verified 60,972 bytes at b = 24, q = 17):
      - HEADER (16) + SEMANTIC (8,024) + OOD (1,800) + INACTIVE (40) + ROUND0 (240)
        + FOLDED_ROOT (32) + ROUND1 (240) + FINAL (2,560) + CERTIFICATE (480) = 13,432 B.
      - Per query opening: C1 leaf (512 B) + C2 leaf (160 B) + G folded leaf (160 B)
        + 3 salts (96 B) + geometry inverse hint (20 B) = 948 B.
      - Sibling digests: 32 * (SLOT_NODES[0] + SLOT_NODES[1] + SLOT_NODES[2]).
    """
    sc, pc = exact_binary_merkle_worst_case(b, q, b)
    sf, pf = exact_binary_merkle_worst_case(b, q, b - 2)
    fixed_bytes = 16 + 8024 + 1800 + 40 + 240 + 32 + 240 + 2560 + 480  # 13,432 B
    per_query_bytes = 512 + 160 + 160 + 96 + 20  # 948 B
    total_bytes = fixed_bytes + q * per_query_bytes + 32 * (2 * sc + sf)
    return total_bytes, (sc, sc, sf), 2 * pc + pf


def analyze_domain(b: int, m: int = 5, c_cols: int = COLS) -> dict:
    sp = ca_bound.exact_sampler_params()
    a5, a5_ood = sp["a5"], sp["a5_ood"]
    a10, a10_nz = sp["a10"], sp["a10_nz"]

    N = 1 << b
    n0 = 4 * N
    n1 = N
    n2 = N // 4
    inv_rho = n0 // D0
    rho = Frac(D0, n0)
    sqrt_inv_rho = inv_sqrt_rho_upper(inv_rho)

    t0, l0, ell0 = ca_bound.johnson_stage(n0, D0, K0, m)
    t1, l1, ell1 = ca_bound.johnson_stage(n1, D1, 256, m)
    t2, l2, ell2 = ca_bound.johnson_stage(n2, D2, 64, m)
    support = max(ceildiv(t0, 4), t1) - 1

    # Check JointList separation condition: C(L0+1, 2) * (C - 1) < P < P^5 - 1
    sep_bad = comb(l0 + 1, 2) * (c_cols - 1)
    assert sep_bad < P < P**5 - 1

    # CA terms over G with independent affine column coefficients (D=1 for gamma, D=3 for alpha0/1)
    mh = Frac(2 * m + 1, 2)
    mh7 = mh**7
    rho_m32 = sqrt_inv_rho**3
    ell_cont = mh * sqrt_inv_rho

    bciks_gamma_aff = mh7 * rho_m32 * (n0 * n0) * a10 / 3
    bciks_alpha0 = 3 * mh7 * rho_m32 * (n1 * n1) * a10 / 3
    bciks_alpha1 = 3 * mh7 * rho_m32 * (n2 * n2) * a10 / 3
    ca_bciks_total = bciks_gamma_aff + bciks_alpha0 + bciks_alpha1

    bch_factor = ell_cont * (Frac(2, 3) * (ell_cont**4) * rho + 1)
    bch_gamma_aff = bch_factor * n0 * a10
    bch_alpha0 = 3 * bch_factor * n1 * a10
    bch_alpha1 = 3 * bch_factor * n2 * a10
    ca_bch_total = bch_gamma_aff + bch_alpha0 + bch_alpha1

    hab_gamma_aff = l0 * bciks_gamma_aff
    hab_alpha0 = l1 * bciks_alpha0
    hab_alpha1 = l1 * bciks_alpha1
    ca_hab_total = hab_gamma_aff + hab_alpha0 + hab_alpha1

    # Simultaneous 3-point OOD
    eps_ood = D0 * a5_ood
    ood_simul_joint_pair = comb(l0, 2) * (eps_ood**3)
    ood_simul_percol_pair = c_cols * comb(l0, 2) * (eps_ood**3)
    ood_simul_any_linear = c_cols * ((l0 * eps_ood) ** 3)

    # JointFunctionalBinding in Hybrid (F, G) with G-aff (gamma_deg = 1)
    func_gamma_g = l0 * 7 * 1 * a10
    func_kappa_f = l0 * 7 * a5
    func_round0_g = l0 * 6 * a10
    func_round1_g = l0 * 6 * a10

    # Non-query terms (matching ca_bound.py composed_hybrid_audit exactly)
    theta_deg = 32
    sumcheck_10 = 270 * a5
    payment_theta = theta_deg * a5
    zerocheck_z = 10 * a5
    semantic_mu = 4 * a5
    semantic_eta = a5
    dual_copy_linear = l0 * ((3192 + 532) * a5) ** 2
    dual_copy_quad = (l0**2) * ((3192 + 532) * a5) ** 2
    ood_exh = sp["p_exh_three"]
    final_lambda = a5
    final_six = 12 * a5
    bank = (
        Frac(c_cols * 1025 * l0 + 5 * 256 * l1, 2**TRIALS)
        + Frac(16 * (1025 * l0 + 256 * l1) * TRIALS, 2**496)
    )

    def eval_q(q: int) -> dict:
        query2 = 2 * Frac(comb(support, q), comb(N, q))
        # residual_rho checks two degree-(q-1) polynomials in F -> 2 * (q - 1) * a5
        residual_rho = 2 * (q - 1) * a5
        # query_scan_exhaustion (64 draws, fail to get q distinct -> >= 64-(q-1) repeats)
        reps = 64 - (q - 1)
        query_scan_exh = Frac(comb(64, reps) * ((q - 1) ** reps), N**reps)
        non_ca_sum = (
            query2
            + sumcheck_10
            + payment_theta
            + zerocheck_z
            + semantic_mu
            + semantic_eta
            + dual_copy_linear
            + ood_simul_joint_pair
            + ood_exh
            + func_gamma_g
            + func_kappa_f
            + func_round0_g
            + func_round1_g
            + residual_rho
            + final_lambda
            + final_six
        )
        tot_bciks = non_ca_sum + ca_bciks_total
        tot_bch = non_ca_sum + ca_bch_total
        tot_hab = non_ca_sum + ca_hab_total
        tot_bciks_bank = tot_bciks + bank
        tot_bch_bank = tot_bch + bank
        return {
            "q": q,
            "query2": query2,
            "residual_rho": residual_rho,
            "query_scan_exh": query_scan_exh,
            "non_ca_sum": non_ca_sum,
            "tot_bciks": tot_bciks,
            "tot_bch": tot_bch,
            "tot_hab": tot_hab,
            "tot_bciks_bank": tot_bciks_bank,
            "tot_bch_bank": tot_bch_bank,
        }

    # Find smallest q with composed_sum_bciks20_n2 > 128 bits (strictly < 2^-128)
    # and also check whether composed_sum_bciks20_n2_plus_bank > 128 bits
    q_min = 1
    while True:
        ev = eval_q(q_min)
        if ev["tot_bciks"] * (1 << 128) < 1:
            break
        q_min += 1

    ev_min = eval_q(q_min)
    ev_prev = eval_q(q_min - 1) if q_min > 1 else None
    bank_also_gt128 = ev_min["tot_bciks_bank"] * (1 << 128) < 1
    q_min_with_bank = q_min
    if not bank_also_gt128:
        while True:
            q_min_with_bank += 1
            if eval_q(q_min_with_bank)["tot_bciks_bank"] * (1 << 128) < 1:
                break

    proof_bytes, slot_nodes, worst_parents = exact_proof_bytes_binary_gaff(b, q_min)

    # Calibrated CU estimate anchored to BINCU.md opt7 (b=24, q=17, peak 1,208,979 CU):
    # From BINCU.md opt7 profile (SPL-withdrawal-fee37):
    # - joint_base_g: 182,528 CU for 17 queries -> ~10,737 CU/query
    # - line_sums_and_cubic_g: 56,864 CU for 17 queries -> ~3,345 CU/query
    # - query_weight_mle_pairs_f5: 21,005 CU for 17 queries -> ~1,236 CU/query
    # - query geometry + projected_f5: 5,883 + 8,740 = 14,623 CU -> ~860 CU/query
    # - leaf hashes (3 leaves/query: 546 B, 194 B, 194 B -> 358 + 182 + 182 = 722 CU syscall + overhead ~1,000 CU)
    # - canonical scan: +~160 CU/query for extra folded leaf + C1/C2 leaves
    # - binary Merkle parents (opt4+opt7 lockstep C1/C2 + folded): ~168 CU/parent (184,095 - 17*1000) / 955 ≈ 175 CU/parent
    # Wait: let's compute exact per-query and per-parent deltas from BINCU.md opt7 profile!
    # At b=24, q=17: worst_parents = 1,030 (fixture 955), query-linear sections total:
    #   joint_base_g (182,528) + line_sums (56,864) + query_weight_mle (21,005)
    #   + query_geom (5,883) + projected (8,740) + leaf_sha (~20,000) + scan_q (~8,000)
    #   = ~303,020 CU / 17 ≈ 17,825 CU/query!
    # WHOA! Good thing we checked BINCU.md's section profile instead of using the old F-only 2,900 CU/query!
    # With G-aff, joint_base_g is 182,528 CU and line_sums_and_cubic_g is 56,864 CU!
    # So each extra query in G-aff costs ~17,800 CU (not 2,900 CU)!!
    cu_per_query_est = 17825
    cu_per_parent_est = 170
    est_cu_opt7 = 1208979 + (q_min - 17) * cu_per_query_est + (worst_parents - 1030) * cu_per_parent_est

    # Single-threaded Apple M3 Chrome estimate (anchored to SPEED.md 41.02 s at b=24, ~1.2 s serial + ~39.8 s linear in N):
    # Note: G-aff adds ~1.5 s native (~3-4 s wasm 1t) to folded commitment at b=24 -> ~44.5 s at b=24 -> ~1.2 + 43.3 * 2^(b-24)
    est_m3_1t_s = 1.2 + 43.3 * (N / (1 << 24))

    return {
        "b": b,
        "N": N,
        "n0": n0,
        "blowup_bits": b + 2 - 10,
        "m": m,
        "T0": t0,
        "L0": l0,
        "ell0_GS": ell0,
        "T1": t1,
        "L1": l1,
        "T2": t2,
        "L2": l2,
        "support": support,
        "q_min": q_min,
        "q_min_with_bank": q_min_with_bank,
        "bank_also_gt128": bank_also_gt128,
        "prev_q_composed_bits": bits(ev_prev["tot_bciks"]) if ev_prev else None,
        "terms_bits": {
            "query_two_supports": bits(ev_min["query2"]),
            "ca_bciks20_n2_total": bits(ca_bciks_total),
            "ca_bciks16_gamma_aff": bits(bciks_gamma_aff),
            "ca_bciks15_alpha0": bits(bciks_alpha0),
            "ca_bciks15_alpha1": bits(bciks_alpha1),
            "ca_bch25_total": bits(ca_bch_total),
            "ca_hab25_n2_mca_total": bits(ca_hab_total),
            "ood_simul_3pt_joint_pair": bits(ood_simul_joint_pair),
            "ood_simul_3pt_percol_pair": bits(ood_simul_percol_pair),
            "ood_simul_3pt_any_linear": bits(ood_simul_any_linear),
            "ood_exhaustion_3draws": bits(ood_exh),
            "func_gamma_G": bits(func_gamma_g),
            "func_kappa_F": bits(func_kappa_f),
            "func_round0_G": bits(func_round0_g),
            "func_round1_G": bits(func_round1_g),
            "sumcheck_10_rounds_sum": bits(sumcheck_10),
            "payment_theta": bits(payment_theta),
            "zerocheck_z": bits(zerocheck_z),
            "semantic_mu_deg4": bits(semantic_mu),
            "semantic_eta": bits(semantic_eta),
            "dual_copy_linear_all133": bits(dual_copy_linear),
            "dual_copy_quad_all133": bits(dual_copy_quad),
            "residual_rho_two_checks_F": bits(ev_min["residual_rho"]),
            "query_scan_exhaustion_64": bits(ev_min["query_scan_exh"]),
            "final_claim_lambda_F": bits(final_lambda),
            "final_six_rounds_F": bits(final_six),
            "decoder_bank_160": bits(bank),
        },
        "composed_sum_bciks20_n2_bits": bits(ev_min["tot_bciks"]),
        "composed_sum_bch25_bits": bits(ev_min["tot_bch"]),
        "composed_sum_hab25_n2_mca_bits": bits(ev_min["tot_hab"]),
        "composed_sum_bciks20_n2_plus_bank_bits": bits(ev_min["tot_bciks_bank"]),
        "proof_bytes_exact": proof_bytes,
        "slot_nodes": list(slot_nodes),
        "worst_parents": worst_parents,
        "est_cu_opt7": round(est_cu_opt7),
        "est_headroom_1299999": round(1299999 - est_cu_opt7),
        "est_m3_1t_chrome_s": round(est_m3_1t_s, 2),
    }


def main() -> None:
    # Sanity check against BINCU.md and CA.md at b=24, q=17, m=5
    b24 = analyze_domain(24, m=5)
    assert b24["q_min"] == 17, b24["q_min"]
    assert b24["L0"] == 1336 and b24["L1"] == 1311
    assert b24["proof_bytes_exact"] == 60972, b24["proof_bytes_exact"]
    assert b24["slot_nodes"] == [338, 338, 306], b24["slot_nodes"]
    assert b24["worst_parents"] == 1030, b24["worst_parents"]
    assert b24["composed_sum_bciks20_n2_bits"] == "132.662707", b24["composed_sum_bciks20_n2_bits"]
    assert b24["composed_sum_bciks20_n2_plus_bank_bits"] == "132.338277", b24["composed_sum_bciks20_n2_plus_bank_bits"]

    results_m5 = [analyze_domain(b, m=5) for b in [18, 19, 20, 21, 22, 23, 24]]

    print("=== EXACT RATIONAL SECURITY & CALIBRATED CU SCREEN (m = 5, COLS = 30, Binary + G-aff + Simul OOD) ===")
    hdr = f"{'b':>2} {'rho':>6} {'L0':>5} {'q':>3} {'q-1 tot':>9} {'query2':>9} {'CA_BCIKS':>9} {'OOD_3pt':>9} {'func_k':>8} {'composed':>9} {'+bank':>9} | {'bytes':>6} {'par':>4} {'est_CU':>9} {'headrm':>8} {'M3_1t':>6}"
    print(hdr)
    for r in results_m5:
        t = r["terms_bits"]
        print(
            f"{r['b']:2d} 2^-{r['blowup_bits']:<3d} {r['L0']:5d} {r['q_min']:3d} "
            f"{r['prev_q_composed_bits']:>9} {t['query_two_supports']:>9} {t['ca_bciks20_n2_total']:>9} "
            f"{t['ood_simul_3pt_joint_pair']:>9} {t['func_kappa_F']:>8} "
            f"{r['composed_sum_bciks20_n2_bits']:>9} {r['composed_sum_bciks20_n2_plus_bank_bits']:>9} | "
            f"{r['proof_bytes_exact']:6d} {r['worst_parents']:4d} {r['est_cu_opt7']:9d} {r['est_headroom_1299999']:+8d} {r['est_m3_1t_chrome_s']:5.1f}s"
        )

    print("\n=== MULTIPLICITY SENSITIVITY CHECK (m = 5, 6, 8, 10, 15, 20) ===")
    for b in [18, 19, 20, 21, 22]:
        parts = []
        for m in [5, 6, 8, 10, 15, 20]:
            r = analyze_domain(b, m=m)
            parts.append(f"m={m}:q={r['q_min']}(L0={r['L0']},tot={r['composed_sum_bciks20_n2_bits'][:6]},estCU={r['est_cu_opt7']})")
        print(f"b={b}: " + " | ".join(parts))

    out_path = Path(__file__).resolve().parent / "domain2-evidence"
    out_path.mkdir(parents=True, exist_ok=True)
    (out_path / "domain2-bounds.json").write_text(
        json.dumps({"m5_sweep": results_m5, "status": "Target not yet established"}, indent=2) + "\n"
    )


if __name__ == "__main__":
    main()
