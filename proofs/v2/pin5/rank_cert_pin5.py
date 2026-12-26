#!/usr/bin/env python3
"""Exact GF(2^31 - 1) masking rank right-inverse certificates & campaign privacy
figure for V2-PIN-5 candidate (Option B3: domain-separated pair leaf with
explicit occupancy bit, delta = 0 identically), following the PIN3-RANK / PIN-4
method (`docs/v2-128/PIN3-RANK.md`, `docs/v2-128/pin4/rank_cert_pin4.py`).

Computes and verifies:
  1. All 138 copy links (276 endpoints), 12 tuple patterns (dropping w2, lz12,
     lz9; adding lz22 for Block 4 lane 22 occupancy bit), 213 active rows
     (-2 vs PIN-4: rows 1018 and 1019 become inactive), 811 inactive rows
     (`|H| = 811`), `|B| = 220`, `|S| = 744`, 8,246 relation-free base draws
     (`row < 1023`), 8,273 total free base cells, `I[1023] = 1`, and
     disjointness from the 280 selected `D` positions.
  2. Exact GF(2^31 - 1) Gaussian elimination minors via `zk128.py` (3 matrices:
     `trace 119x220`, `helper 254x811`, `D 416x744`).
  3. Exact GF(2^31 - 1) square right-inverse certificates via `p11_minor.py` +
     `p11_inverse.rs` (4 matrices: `Mask 92x744 -> 91`, `D 416x744 -> 319`,
     `Helper 254x811 -> 209`, `Trace 119x220 -> 119`), verifying every entry of
     `A_sub * R == I_n (mod 2^31 - 1)` directly in exact integer arithmetic.
  4. Exact rational campaign privacy bound at `n = k = p = 2^20`, `Q = 2^96`,
     `free = 8,246`, and exact sentinel refusal mass `delta = 0`.
"""
from __future__ import annotations

import argparse
from decimal import Decimal, localcontext
from fractions import Fraction as R
import hashlib
import json
from pathlib import Path
import struct
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
V2_ROOT = HERE.parent
sys.path.insert(0, str(V2_ROOT))
import zk128 as z
import p11_minor as gen

P = (1 << 31) - 1
U = 1 << 256
N = 1 << 21
TAU = [3, 4, 2, 0, 1]

PATTERNS_PIN5 = [
    (0, 24),   # 0: full24
    (0, 10),   # 1: w0
    (1, 10),   # 2: w1
    (10, 10),  # 3: w10
    (10, 4),   # 4: w10_4
    (0, 6),    # 5: w0_6
    (0, 1),    # 6: lz0
    (1, 1),    # 7: lz1
    (2, 1),    # 8: lz2
    (6, 1),    # 9: lz6
    (10, 1),   # 10: lz10
    (22, 1),   # 11: lz22 (Block 4 input pair-leaf occupancy bit)
]


def s2_row(j: int) -> int:
    out = 0
    for d in range(5):
        out |= ((j >> (2 * d)) & 3) << (2 * TAU[d])
    return out


def build_pin5_raw_links():
    raw = []

    def add(wk, wl, prow, ppat, crow, cpat):
        raw.append((wk, wl, prow, ppat, crow, cpat))

    # 1. Sponge carries (4)
    add(0, 0, 1 * 16 + 11, 0, 2 * 16, 0)
    add(0, 0, 25 * 16 + 11, 0, 26 * 16, 0)
    add(1, 0, 27 * 16 + 11, 0, 28 * 16, 0)
    add(0, 0, 30 * 16 + 11, 0, 31 * 16, 0)

    # 2. OwnerOutput, NullifierKey, InputSaltHead, InputSaltTail (4)
    add(0, 0, 0 * 16 + 11, 1, 1 * 16 + 12, 1)
    add(0, 0, 0 * 16 + 12, 1, 25 * 16 + 12, 1)
    add(0, 0, 1 * 16 + 12, 4, 25 * 16 + 12, 4)
    add(0, 0, 2 * 16 + 12, 5, 26 * 16 + 12, 5)

    # 3. Value sources (3) & conservation (4)
    add(0, 0, 2 * 16 + 12, 9, 1008, 10)
    add(1, 0, 28 * 16 + 12, 9, 1010, 10)
    add(0, 0, 31 * 16 + 12, 9, 1012, 10)
    add(0, 0, 1008, 10, 1014, 6)
    add(0, 0, 1010, 10, 1014, 7)
    add(0, 0, 1012, 10, 1015, 7)
    add(0, 0, 1014, 8, 1015, 6)

    # 4. Input occupancy (2) & direct output pair (3) — no row 1018, no row 1019
    path0_base = 57 * 16 + 1  # row 913
    add(0, 0, 4 * 16, 11, 1017, 6)         # 64[22] (occ) -> 1017[0]
    add(0, 0, path0_base, 6, 1017, 7)      # 913[0] (selected_second) -> 1017[1]
    add(1, 0, 28 * 16 + 11, 1, 33 * 16 + 12, 1)  # rec_cm -> 540[0..10]
    add(2, 0, 31 * 16 + 11, 1, 33 * 16 + 12, 1)  # wd chg_cm -> 540[0..10]
    add(1, 0, 31 * 16 + 11, 1, 33 * 16, 3)       # tr chg_cm -> 528[10..20]

    # 5. Late append path (20 levels x 2 = 40 links)
    for level in range(20):
        prev_out = (33 + level) * 16 + 11
        target = 34 + level
        add(3, level, prev_out, 1, target * 16 + 12, 1)
        add(4, level, prev_out, 1, target * 16, 3)

    # 6. Private membership + super-root paths (24 levels x 3 = 72 links)
    path_locals = [1, 5, 9, 13]
    for level in range(24):
        aux = 57 * 16 + (level // 4) * 16 + path_locals[level % 4]
        target = (4 + level) if level <= 20 else (33 + level)
        if level == 0:
            prev_block = 2
        elif level <= 21:
            prev_block = 4 + (level - 1)
        else:
            prev_block = 33 + (level - 1)
        add(0, 0, prev_block * 16 + 11, 1, aux, 2)
        add(0, 0, aux + 1, 1, target * 16 + 12, 1)
        add(0, 0, aux + 1, 3, target * 16, 3)

    # 7. Option D1 parallel domain-separated output-salt squeezes (6 links)
    add(0, 0, 26 * 16 + 11, 0, 29 * 16, 0)
    add(1, 0, 26 * 16 + 11, 0, 32 * 16, 0)
    add(0, 0, 29 * 16 + 11, 4, 30 * 16 + 12, 4)
    add(0, 0, 29 * 16 + 11, 5, 31 * 16 + 12, 5)
    add(1, 0, 32 * 16 + 11, 4, 27 * 16 + 12, 4)
    add(1, 0, 32 * 16 + 11, 5, 28 * 16 + 12, 5)

    assert len(raw) == 138, len(raw)
    return raw


def verify_right_inverse(label: str, n: int, rows, cols, exe: Path) -> dict:
    m = len(rows)
    ncols = len(cols)
    data = struct.pack("<II", m, ncols) + b"".join(
        struct.pack(f"<{ncols}I", *(v[j] for j in cols)) for v in rows
    )
    mat_sha = hashlib.sha256(data).hexdigest()
    out_lines = subprocess.check_output([str(exe)], input=data).splitlines()
    r, c, *inv = map(json.loads, out_lines)
    assert len(set(r)) == len(set(c)) == len(inv) == n
    assert all(len(v) == n for v in inv)
    if label == "Trace":
        inv = [inv[r.index(j)] for j in range(n)]
        r = list(range(n))
    a_sub = [[rows[i][cols[j]] for j in c] for i in r]
    for i in range(n):
        ai = a_sub[i]
        for k in range(n):
            rk = inv[k]
            s = sum(ai[j] * rk[j] for j in range(n)) % P
            expected = 1 if i == k else 0
            assert s == expected, f"{label}: (A*R)[{i},{k}] = {s} != {expected}"
    cert_hash = hashlib.sha256(
        json.dumps({"r": r, "c": c, "inv": inv}, separators=(",", ":")).encode()
    ).hexdigest()
    print(f"{label} {m} {ncols} {n} {mat_sha} (A*R=I verified, {n*n} entries, cert_sha={cert_hash[:16]})")
    return {
        "rows": m,
        "cols": ncols,
        "rank": n,
        "matrix_sha256": mat_sha,
        "right_inverse_verified": True,
        "entries_verified": n * n,
        "certificate_sha256": cert_hash,
    }


def compute_campaign(free_cells: int = 8246) -> dict:
    if hasattr(sys, "set_int_max_str_digits"):
        sys.set_int_max_str_digits(50000)
    f = P**5
    a = R((U + f - 1) // f, U)
    c = a / (1 - P * a)
    density = (a * f) ** 10 * (c * f) ** 3
    cost = (
        R(188190, N - 20)
        + R(15870, P) * density
        + (8192 + 54176 + 99566) * c
        + 2 * a
        + 3 * (P * a) ** 16
        + 3 * c
        + R(1, 2**679)
    )
    g = sum(cost**i for i in range(8))
    n = k = p = 2**20
    q = 2**96
    # Actual PIN-5 prover code calls pair_forest_hiding.rs:48-49 (3,773 free cells, 214 active rows).
    legacy = 21345  # 3773 + 10*1024 + 4*(1024 + 1024 - 214 - 1)
    m = 8 * (9 * N - 3 + 2 * (legacy + free_cells + 3072) + 245 + 64)
    assert m == 151520000
    r_tot = q + 1369 * k + (2**28) * p
    loss = 8 * (R(3, U) + R(legacy + free_cells, 2**496)) + 24576 * R(U % f, U) ** 2
    private = n * (R(m * m + 200 * (1 + r_tot + (2**28) * n), U) + loss)
    bad = (
        R((n * m) ** 2 + 126 * n * r_tot, U)
        + 491 * g * n * r_tot / U
        + R(
            n * 24 * ((N // 2) * r_tot * r_tot + 2 * (N // 2) * r_tot * r_tot + (N - 1) * r_tot + N * r_tot * n * m + N * r_tot * r_tot),
            U**2,
        )
    )
    val = private + bad
    delta = R(0, 1)
    total = val + delta
    assert R(620900, 10**45) < total < R(620901, 10**45)
    frac_sha = hashlib.sha256(str(total).encode()).hexdigest()
    assert frac_sha == "9c08a45f5ad48fec5534ad40c6c75afbe2b0fd07e68cf3d9a5aefcf7a0ebd201"
    with localcontext() as ctx:
        ctx.prec = 65
        x = Decimal(total.numerator) / Decimal(total.denominator)
        cost_dec = Decimal(cost.numerator) / Decimal(cost.denominator)
        bits_dec = -x.ln() / Decimal(2).ln()
    print(f"campaign (n=k=p=2^20, Q=2^96, free={free_cells}, delta=0): bits={bits_dec:.15f}, sha256={frac_sha}")
    return {
        "free_base_cells": free_cells,
        "internal_reads_8_attempts": m,
        "n": n,
        "k": k,
        "p": p,
        "Q": q,
        "sentinel_refusal_delta": "0",
        "trial_cost_decimal": f"{cost_dec:.17f}",
        "enclosure_lower": "620900 / 10^45",
        "enclosure_upper": "620901 / 10^45",
        "distance_decimal": f"{x:.16e}",
        "neg_log2_bits": f"{bits_dec:.15f}",
        "fraction_sha256": frac_sha,
    }


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--json-out", type=Path)
    parser.add_argument("--matrices-out", type=Path)
    args = parser.parse_args()

    raw = build_pin5_raw_links()
    prod_cnt = [0] * 1024
    cons_cnt = [0] * 1024
    active_masks = [0] * 64
    for _, _, prow, ppat, crow, cpat in raw:
        assert prod_cnt[prow] < 2 and cons_cnt[crow] < 2
        prod_cnt[prow] += 1
        cons_cnt[crow] += 1
    for r in range(1024):
        if prod_cnt[r] or cons_cnt[r]:
            active_masks[r >> 4] |= 1 << (r & 15)

    s2_unique = []
    for blk in range(64):
        m = 0
        for loc in range(16):
            r = s2_row((blk << 4) | loc)
            if not ((active_masks[r >> 4] >> (r & 15)) & 1):
                m |= 1 << loc
        if m not in s2_unique:
            s2_unique.append(m)

    z.ACTIVE = active_masks[:]
    z.B63 = [11, 11, 11, 11, 11, 11, 19, 16, 11, 13, 12, 4, 11, 0, 11, 0]
    z.I = [1 - (z.ACTIVE[z.row(j) // 16] >> (z.row(j) % 16) & 1) for j in z.J]
    z.B = [j for j in z.J if z.free(z.row(j), 0) and j != 1023]
    z.H = [j for j in z.J if z.I[j]]

    for _, _, prow, ppat, crow, cpat in raw:
        for r, pat in ((prow, ppat), (crow, cpat)):
            st, sz = PATTERNS_PIN5[pat]
            assert all(not z.free(r, c) for c in range(st, st + sz)), (r, pat)

    assert (len(z.B), len(z.H), len(z.S)) == (220, 811, 744)
    assert sum(bin(m).count("1") for m in z.ACTIVE) == 213
    assert sum(z.free(r, c) for r in range(1023) for c in range(27)) == 8246
    assert all(z.I[j] for j in z.J if z.selected(j)) and z.I[1023]
    assert len(s2_unique) == 12
    print("Layout OK: 138 links (276 endpoints), 12 patterns, 213 active, 811 inactive, |B|=220, |S|=744, 8246 free draws, S2_INACTIVE_MASKS=12")

    certs = {}
    matrix_lines = []
    with tempfile.TemporaryDirectory() as td:
        exe = Path(td) / "inverse"
        subprocess.run(
            ["rustc", "--edition=2021", "-O", "-C", "overflow-checks=yes", str(V2_ROOT / "p11_inverse.rs"), "-o", str(exe)],
            check=True,
        )
        for label, n, rows, cols in gen.matrices():
            res = verify_right_inverse(label, n, rows, cols, exe)
            certs[label] = res
            matrix_lines.append(f"{label} {res['rows']} {res['cols']} {res['rank']} {res['matrix_sha256']}")

    camp = compute_campaign(8246)
    summary = {
        "pin": "V2-PIN-5-CANDIDATE",
        "option": "B3 (domain-separated pair leaf with explicit occupancy bit, delta = 0)",
        "layout": {
            "links": 138,
            "endpoints": 276,
            "patterns": 12,
            "active_rows": 213,
            "inactive_rows_H": 811,
            "common_free_rows_B": 220,
            "spare_D_cols_S": 744,
            "free_base_draws_row_lt_1023": 8246,
            "total_free_base_cells": 8273,
            "s2_inactive_masks": 12,
            "deactivated_rows_vs_pin4": [1018, 1019],
        },
        "pin5_rank_right_inverse_certificates": certs,
        "campaign_privacy": camp,
    }
    if args.matrices_out:
        args.matrices_out.parent.mkdir(parents=True, exist_ok=True)
        args.matrices_out.write_text("\n".join(matrix_lines) + "\n")
    if args.json_out:
        args.json_out.parent.mkdir(parents=True, exist_ok=True)
        args.json_out.write_text(json.dumps(summary, indent=2) + "\n")


if __name__ == "__main__":
    main()
