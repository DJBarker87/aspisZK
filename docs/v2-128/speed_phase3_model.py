#!/usr/bin/env python3
"""Phase 3 protocol-level lever analysis for Aspis V2 (exact rational security + proof size + calibrated CU/time).

Uses the exact rational formulas from `ood_bound.py` and `ARITY.md`, combined with
the measured Phase 1 profiles in `speed-evidence/p1_*.json`.
"""
from fractions import Fraction as F
from math import comb, isqrt, log2
import json
from pathlib import Path

P = 2**31 - 1
H = 2**256
D0 = 1024
D1 = 255
COLS = 30

p5 = P**5
a5 = F((H + p5 - 1) // p5, H)
a5_nz = F((H + (p5 - 1) - 1) // (p5 - 1), H)


def bits(x: F) -> float:
    return log2(x.denominator) - log2(x.numerator)


def johnson_stage(n: int, d: int, nominal: int, m: int) -> tuple[int, int, int]:
    t = 1 + isqrt(n * nominal * (2 * m + 1) ** 2 // (4 * m * m))
    ell = (m * t - 1) // d
    assert t * t > n * d
    list_cap = n * (t - d) // (t * t - n * d)
    return t, list_cap, ell


def exact_slot_nodes(arity: int, levels: int, q: int, active_bits: int) -> tuple[int, int]:
    """Exact worst-case (siblings, parents) across q distinct leaves inside 2^active_bits."""
    b = int(log2(arity))
    assert arity == (1 << b) and levels * b >= active_bits
    sibs = arity - q
    parents = 1  # root parent at top level
    # Wait: parents = sum_{k=1}^{levels} n_k where n_k = min(q, 2^max(0, active_bits - k*b))
    parents = 0
    for k in range(1, levels):
        nk = min(q, 1 << max(0, active_bits - k * b))
        sibs += (arity - 1) * nk
        parents += nk
    parents += 1  # top level (k = levels, n_levels = 1)
    return sibs, parents


def ca_bits(n0: int, c_cols: int, m: int) -> dict[str, float]:
    n1 = n0 // 4
    rho = F(D0, n0)
    # 1 / sqrt(rho) exact when log2(n0/D0) is even, else rational upper bound via float->Fraction
    inv_rho = n0 // D0
    # Use exact rational upper bound on 1/sqrt(rho) via isqrt ceil
    s = isqrt(inv_rho)
    sqrt_inv = F(s if s * s == inv_rho else s + 1)
    # Actually compute exact floating point for odd log2(inv_rho) to avoid rounding bias
    sqrt_inv_f = (inv_rho) ** 0.5
    ell_f = (m + 0.5) * sqrt_inv_f
    deg_gamma = c_cols - 1
    deg_fold = 3
    a5_f = float(a5)
    a5_nz_f = float(a5_nz)
    bch_gamma = deg_gamma * ell_f * ((2.0 / 3.0) * (ell_f**4) * float(rho) + 1.0) * n0 * a5_nz_f
    bch_a0 = deg_fold * ell_f * ((2.0 / 3.0) * (ell_f**4) * float(rho) + 1.0) * n1 * a5_f
    bciks_gamma = deg_gamma * ((m + 0.5) ** 7) * (inv_rho**1.5) * n0 * a5_nz_f / 3.0
    bare_gamma = deg_gamma * n0 * a5_nz_f
    return {
        "bch25_gamma": -log2(bch_gamma),
        "bch25_alpha0": -log2(bch_a0),
        "bciks_gamma": -log2(bciks_gamma),
        "bare_gamma": -log2(bare_gamma),
    }


def main() -> None:
    # Verify exact match with ARITY.md baseline at b=24, q=17
    s_c1_2, p_c1_2 = exact_slot_nodes(2, 24, 17, 24)
    s_f_2, p_f_2 = exact_slot_nodes(2, 24, 17, 22)
    assert (s_c1_2, s_f_2) == (338, 306), (s_c1_2, s_f_2)
    assert 2 * p_c1_2 + p_f_2 == 1030, 2 * p_c1_2 + p_f_2
    s_c1_4, p_c1_4 = exact_slot_nodes(4, 12, 17, 24)
    s_f_4, p_f_4 = exact_slot_nodes(4, 12, 17, 22)
    assert (s_c1_4, s_f_4) == (506, 458), (s_c1_4, s_f_4)
    assert 2 * p_c1_4 + p_f_4 == 506, 2 * p_c1_4 + p_f_4

    # Calibrated on-chain CU model (anchored to ARITY.md measured peaks):
    # F5H-A2T baseline (b=24, q=17): 57,842 B, 1,241,977 CU, 1,030 worst-case parents (1,006 fixture)
    # F5H-A4T baseline (b=24, q=17): 73,458 B, 1,164,782 CU, 506 worst-case parents (488 fixture)
    # Marginal CU per extra binary parent (~66 B SHA-256 syscall + loop): ~155 CU
    # Marginal CU per extra 4-ary parent (~130 B SHA-256 syscall + loop): ~205 CU
    # Marginal CU per extra query (3 leaf hashes: 546+194+114 B + opening arithmetic/gamma batching):
    # From CHUNKS.md / DOMAIN.md / QUINTIC.md: ~2,900 CU per query for leaf hashing + opening arithmetic.
    BIN_PARENT_CU = 155
    Q4_PARENT_CU = 205
    QUERY_OPEN_CU = 2900
    OPENING_BYTES_PER_QUERY = 512 + 160 + 80 + 96  # 848 B

    print("=== LEVER 2: SMALLER DOMAIN / LOWER BLOWUP (m=5, target two-support query > 128 bits, and >= 132 bits) ===")
    print(f"{'log2N':>5} {'blowup':>7} {'q(>128)':>7} {'qbits':>7} {'BCH_g':>6} {'BCIKS_g':>7} | {'A2T_B':>7} {'A2T_dB':>7} {'A2T_par':>7} {'A2T_CU_est':>10} | {'A4T_B':>7} {'A4T_dB':>7} {'A4T_par':>7} {'A4T_CU_est':>10} | {'Com_x':>5}")
    rows = []
    for b in [24, 23, 22, 21, 20]:
        N = 1 << b
        n0 = 4 * N
        blowup = n0 // D0
        t0, l0, _ = johnson_stage(n0, D0, D0, 5)
        t1, l1, _ = johnson_stage(N, D1, D1 + 1, 5)
        support = t1 - 1
        # Find minimum q with two-support query bits > 128.0 (and >= 131.0 for margin)
        q_min = 1
        while True:
            err = F(2 * comb(support, q_min), comb(N, q_min))
            if bits(err) > 130.0:
                break
            q_min += 1
        qbits = bits(F(2 * comb(support, q_min), comb(N, q_min)))
        ca = ca_bits(n0, COLS, 5)

        # Binary (always exact levels = b)
        sc2, pc2 = exact_slot_nodes(2, b, q_min, b)
        sf2, pf2 = exact_slot_nodes(2, b, q_min, b - 2)
        tot_s2 = 2 * sc2 + sf2
        tot_p2 = 2 * pc2 + pf2
        base_s2 = 2 * 338 + 306
        base_p2 = 1030
        a2t_bytes = 57842 + (q_min - 17) * OPENING_BYTES_PER_QUERY + (tot_s2 - base_s2) * 32
        a2t_cu = 1241977 + (q_min - 17) * QUERY_OPEN_CU + (tot_p2 - base_p2) * BIN_PARENT_CU

        # 4-ary (even b uses b/2 levels; odd b uses (b-1)/2 4-ary + 1 binary top level, approximate here with None or mixed)
        if b % 2 == 0:
            sc4, pc4 = exact_slot_nodes(4, b // 2, q_min, b)
            sf4, pf4 = exact_slot_nodes(4, b // 2, q_min, b - 2)
            tot_s4 = 2 * sc4 + sf4
            tot_p4 = 2 * pc4 + pf4
            base_s4 = 2 * 506 + 458
            base_p4 = 506
            a4t_bytes = 73458 + (q_min - 17) * OPENING_BYTES_PER_QUERY + (tot_s4 - base_s4) * 32
            a4t_cu = 1164782 + (q_min - 17) * QUERY_OPEN_CU + (tot_p4 - base_p4) * Q4_PARENT_CU
            a4_str = f"{a4t_bytes:7d} {a4t_bytes-73458:+7d} {tot_p4:7d} {a4t_cu:10d}"
        else:
            a4t_bytes = None
            tot_p4 = None
            a4t_cu = None
            a4_str = f"{'mixed':>7} {'-':>7} {'-':>7} {'-':>10}"

        com_speedup = 1 << (24 - b)
        print(f"{b:5d} 2^{int(log2(blowup)):<5d} {q_min:7d} {qbits:7.2f} {ca['bch25_gamma']:6.2f} {ca['bciks_gamma']:7.2f} | {a2t_bytes:7d} {a2t_bytes-57842:+7d} {tot_p2:7d} {a2t_cu:10d} | {a4_str} | {com_speedup:4d}x")
        rows.append(dict(
            log2_n=b, blowup_bits=int(log2(blowup)), q=q_min, query_bits=round(qbits, 3),
            support=support, l0=l0, bch25_gamma=round(ca["bch25_gamma"], 3),
            bch25_alpha0=round(ca["bch25_alpha0"], 3), bciks_gamma=round(ca["bciks_gamma"], 3),
            bare_gamma=round(ca["bare_gamma"], 3),
            a2t_bytes=a2t_bytes, a2t_parents=tot_p2, a2t_cu_est=a2t_cu,
            a4t_bytes=a4t_bytes, a4t_parents=tot_p4, a4t_cu_est=a4t_cu,
            commit_work_factor=com_speedup,
        ))

    print("\n=== LEVER 3: FEWER COMMITTED COLUMNS (C1 base M31 columns) ===")
    for base_cols in [27, 24, 20, 17]:
        tot_cols = base_cols + 3  # + H1, H2, D
        c1_pt_bytes = base_cols * 4 + 20
        c1_leaf_bytes = 4 * c1_pt_bytes
        c1_hashed = 2 + c1_leaf_bytes + 32
        c1_blocks = (c1_hashed + 9 + 63) // 64
        c1_m31_cols = base_cols + 5
        d_cols = 27 - base_cols
        d_proof_bytes = -d_cols * (17 * 16 + 4 * 20 + 3 * 20)  # 17 openings * 4 pts * 4 B + 4 claims * 20 B + 3 OOD * 20 B
        d_comp = (9 - c1_blocks) * (1 << 24)
        print(f"COLS={tot_cols:2d} (base={base_cols:2d}): C1 leaf={c1_leaf_bytes:3d} B ({c1_blocks} SHA blks, dComp={-d_comp:+,}), C1 M31 LDE cols={c1_m31_cols:2d}/32, dProof={d_proof_bytes:+d} B")

    Path("docs/v2-128/speed-evidence/phase3_model.json").write_text(json.dumps(rows, indent=2) + "\n")


if __name__ == "__main__":
    main()
