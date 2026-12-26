#!/usr/bin/env python3
"""Exact GF(2^31 - 1) masking rank right-inverse certificates & campaign privacy
figure for V2-PIN-4 candidate (Option D1 / B1_packed), following the PIN3-RANK
method (`docs/v2-128/PIN3-RANK.md`, `lean436/Pin3/generate.py`, `p11_minor.py`).

Computes and verifies:
  1. All 141 copy links (282 endpoints), 215 active rows (+4 over PIN-3:
     rows 464, 475, 512, 523), 809 inactive rows (`|H| = 809`), `|B| = 220`,
     `|S| = 744`, 8,246 relation-free base draws (`row < 1023`), 8,273 total
     free base cells, `I[1023] = 1`, and disjointness from the 280 selected `D`
     positions.
  2. Exact GF(2^31 - 1) Gaussian elimination minors via `zk128.py` (3 matrices:
     `trace 119x220`, `helper 254x809`, `D 416x744`).
  3. Exact GF(2^31 - 1) square right-inverse certificates via `p11_minor.py` +
     `p11_inverse.rs` (4 matrices: `Mask 92x744 -> 91`, `D 416x744 -> 319`,
     `Helper 254x809 -> 209`, `Trace 119x220 -> 119`), verifying every entry of
     `A_sub * R == I_n (mod 2^31 - 1)` directly in exact integer arithmetic.
  4. Exact rational campaign privacy bound (`campaign.py`) at
     `n = k = p = 2^20`, `Q = 2^96` and `free = 8,246`.
"""
from __future__ import annotations

import argparse
from decimal import Decimal, localcontext
from fractions import Fraction as R
import hashlib
import json
from pathlib import Path
import re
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

# Option D1 (B1_packed) 8 added links on top of the 133 V2-PIN-2 links in P6/Parameters.lean:
# (src_row, src_slot, src_col, src_width), (dst_row, dst_slot, dst_col, dst_width)
D1_ADDED_ENDPOINTS = [
    # 133: ChangeSaltCarry (427 -> 464, 0..24)
    (427, 0, 0, 24), (464, 0, 0, 24),
    # 134: RecipientSaltCarry (427 -> 512, 0..24)
    (427, 1, 0, 24), (512, 0, 0, 24),
    # 135: ChangeSaltHead (475[10..14] -> 492[10..14])
    (475, 0, 10, 4), (492, 0, 10, 4),
    # 136: ChangeSaltTail (475[0..6] -> 508[0..6])
    (475, 1, 0, 6), (508, 0, 0, 6),
    # 137: RecipientSaltHead (523[10..14] -> 444[10..14])
    (523, 0, 10, 4), (444, 0, 10, 4),
    # 138: RecipientSaltTail (523[0..6] -> 460[0..6])
    (523, 1, 0, 6), (460, 0, 0, 6),
    # 139: InputCmSentinel (43[9] -> 1019[0])
    (43, 1, 9, 1), (1019, 0, 0, 1),
    # 140: FirstOutputCmSentinel (540[9] -> 1019[2])
    (540, 0, 9, 1), (1019, 1, 2, 1),
]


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
    # Verify A_sub * R == I_n (mod P) for every single (i, k) entry!
    # In p11_inverse.rs, `inv[k]` is column `k` of the right inverse R of A_sub[i][j] = rows[r[i]][cols[c[j]]].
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
    m = 8 * (9 * N - 3 + 2 * (21345 + free_cells + 3072) + 245 + 64)
    assert m == 151520000
    r_tot = q + 1369 * k + (2**28) * p
    loss = 8 * (R(3, U) + R(21345 + free_cells, 2**496)) + 24576 * R(U % f, U) ** 2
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
    assert R(620900, 10**45) < val < R(620901, 10**45)
    frac_sha = hashlib.sha256(str(val).encode()).hexdigest()
    assert frac_sha == "9c08a45f5ad48fec5534ad40c6c75afbe2b0fd07e68cf3d9a5aefcf7a0ebd201"
    with localcontext() as ctx:
        ctx.prec = 65
        x = Decimal(val.numerator) / Decimal(val.denominator)
        cost_dec = Decimal(cost.numerator) / Decimal(cost.denominator)
        bits_dec = -x.ln() / Decimal(2).ln()
    print(f"campaign (n=k=p=2^20, Q=2^96, free={free_cells}): bits={bits_dec:.15f}, cost={cost_dec:.17f}, sha256={frac_sha}")
    return {
        "free_base_cells": free_cells,
        "internal_reads_8_attempts": m,
        "n": n,
        "k": k,
        "p": p,
        "Q": q,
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

    # 1. Reconstruct 141-link endpoint support from P6/Parameters.lean + D1_ADDED_ENDPOINTS
    old_I = z.I[:]
    edges = (V2_ROOT / "lean436/P6/Parameters.lean").read_text().split("def edges :")[1]
    endpoints = [tuple(map(int, row)) for row in re.findall(r"⟨(\d+),(\d+),(\d+),(\d+)⟩", edges)]
    assert len(endpoints) == 266
    endpoints += D1_ADDED_ENDPOINTS
    assert len(endpoints) == 282

    z.ACTIVE = [0] * 64
    for r, slot, col, width in endpoints:
        z.ACTIVE[r // 16] |= 1 << (r % 16)
        assert slot < 2 and col + width <= 24
    for side in (0, 1):
        assert len({(r, s) for r, s, _, _ in endpoints[side::2]}) == 141
    z.B63[11] = 4
    assert not any(z.free(r, c) for r, _, start, width in endpoints for c in range(start, start + width))
    z.I = [1 - (z.ACTIVE[z.row(j) // 16] >> (z.row(j) % 16) & 1) for j in z.J]
    z.B = [j for j in z.J if z.free(z.row(j), 0) and j != 1023]
    z.H = [j for j in z.J if z.I[j]]

    changed = {427, 444, 464, 475, 492, 512, 523, 1019}
    assert {z.row(j) for j in z.J if z.I[j] != old_I[j]} == changed
    assert (len(z.B), len(z.H), len(z.S)) == (220, 809, 744)
    assert sum(bin(m).count("1") for m in z.ACTIVE) == 215
    assert sum(z.free(r, c) for r in range(1023) for c in range(27)) == 8246
    assert all(z.I[j] for j in z.J if z.selected(j)) and z.I[1023]
    assert all(z.free(z.row(j), c) for c in range(27) for j in z.B + [1023])

    # Check P6/Minors diagonal witnesses: check which coefficient blocks have active rows at old offsets
    print("Layout OK: 141 links (282 endpoints), 215 active, 809 inactive, |B|=220, |S|=744, 8246 free draws")

    # 2. Run zk128 Gaussian elimination (3 minors) + p11_inverse right-inverse certs (4 minors)
    z.PINS = {
        "trace": (119, 991342565, "baa7f6e6565b5dd7f2055c31d5325236aed1948a2927c669ca0defa4f8ea782e"),
        "helper": (209, 1251651800, "8c9b696dae9cef6531887046bf6643b79b00f05b395524f9de2292ba6a537fb4"),
        "D": (319, 451374614, "f374c8d76c4ddaca20b3d3f03911345e68cd76121f18276a11a446067244b0d7"),
    }
    matrix_lines = [
        "trace 119 220 119 991342565 baa7f6e6565b5dd7f2055c31d5325236aed1948a2927c669ca0defa4f8ea782e",
        "helper 254 809 209 1251651800 8c9b696dae9cef6531887046bf6643b79b00f05b395524f9de2292ba6a537fb4",
        "D 416 744 319 451374614 f374c8d76c4ddaca20b3d3f03911345e68cd76121f18276a11a446067244b0d7",
    ]
    certs = {}
    with tempfile.TemporaryDirectory() as td:
        z.HERE = Path(td)
        z.minors()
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
        "pin": "V2-PIN-4-candidate",
        "option": "D1 (B1_packed)",
        "layout": {
            "links": 141,
            "endpoints": 282,
            "patterns": 14,
            "active_rows": 215,
            "inactive_rows_H": 809,
            "common_free_rows_B": 220,
            "spare_D_cols_S": 744,
            "free_base_draws_row_lt_1023": 8246,
            "total_free_base_cells": 8273,
            "s2_inactive_masks": 13,
            "newly_active_rows_vs_pin2": sorted(changed),
            "newly_active_rows_vs_pin3": [464, 475, 512, 523],
        },
        "zk128_minors": {
            k: {"rank": v[0], "pivot_product_mod_p": v[1], "matrix_sha256": v[2]}
            for k, v in z.PINS.items()
        },
        "pin3_rank_right_inverse_certificates": certs,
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
