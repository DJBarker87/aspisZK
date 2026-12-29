#!/usr/bin/env python3
"""Generate and verify the four exact GF(2^31 - 1) right-inverse rank certificates
for the split-nullifier-key layout (V2-PIN-8 / NKSPLIT).

Computes and checks:
  1. Exact 139-link NKSPLIT schedule (138 B3 links + link 138: 59[0..9] -> 0[10..19]),
     215 active rows, 809 inactive rows (|H| = 809), |B| = 220, |S| = 744,
     8,246 relation-free base draws (row < 1023), D balance row 960, I[1023] = 1,
     and disjointness from all 280 selected D positions.
  2. Exact SHA-256 digests of the four NKSPLIT matrices (trace, mask, helper, D)
     matching docs/v2-128/nksplit/receipt.json.
  3. Exact GF(2^31 - 1) square right-inverse certificates via the optimized Rust
     eliminator (docs/v2-128/p11_inverse.rs), verified in exact Python integer
     arithmetic (A_sub * R = I_n mod p).
  4. Packed-convolution Lean 4 certificate modules (nkmodel/certs/{Mask,Trace,Helper,D}.lean)
     using <= 8-row bands with `decide +kernel` and importing `Rank5.Product`,
     plus the JSON receipt `nk_rank_certificates.json`.
"""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import struct
import subprocess
import sys

HERE = Path(__file__).resolve().parent
V2_ROOT = HERE.parent
sys.path.insert(0, str(V2_ROOT))
sys.path.insert(0, str(V2_ROOT / "nksplit"))

import zk128 as z
import p11_minor as gen
from overlay import schedule as nk_schedule
from pin5 import zk128_pin5 as pin5_rank

P = (1 << 31) - 1

EXPECTED_RAW_SHA = {
    "Trace": "baa7f6e6565b5dd7f2055c31d5325236aed1948a2927c669ca0defa4f8ea782e",
    "Mask": "b9ce397d63fb75056a6193a2943b85c3d7e2d43501c85987c75c2a69cb22a66b",
    "Helper": "3e75e3c75d07653084e0b3e9c1b5e447e3f0f2c6ec894201d6eff6cce0c565da",
    "D": "d6b79c24f87707eb01838cc13edd8cf1dd2e92022dc1c1c27d3cacefc56834d1",
}


def setup_nk_layout():
    sc = nk_schedule()
    links = sc["links"]
    assert len(links) == 139, len(links)
    active = [0] * 64
    for i, (tag, _, _, r, _, _, t, _, _) in enumerate(links):
        assert tag == 0x44000000 + i
        for row_idx in (r, t):
            active[row_idx // 16] |= 1 << (row_idx % 16)
    assert active == sc["active_masks"]
    assert sum(bin(m).count("1") for m in active) == 215

    # Configure both zk128 (used by p11_minor) and pin5_rank (used for raw matrix hashes).
    z.ACTIVE = active
    z.B63[11] = 4
    z.I = [1 - ((z.ACTIVE[z.row(j) // 16] >> (z.row(j) % 16)) & 1) for j in z.J]
    z.B = [j for j in z.J if z.free(z.row(j), 0) and j != 1023]
    z.H = [j for j in z.J if z.I[j]]

    pin5_rank.ACTIVE = list(active)
    pin5_rank.I = list(z.I)
    pin5_rank.H = list(z.H)
    pin5_rank.B = list(z.B)

    assert (len(z.B), len(z.H), len(z.S)) == (220, 809, 744)
    assert sum(z.free(r, c) for r in range(1023) for c in range(27)) == 8246
    assert all(z.I[j] for j in z.J if z.selected(j)) and z.I[1023] == 1
    assert z.row(next(j for j in z.S if z.I[j])) == 960
    return sc


def hash_matrix(rows, cols) -> str:
    data = struct.pack("<II", len(rows), len(cols)) + b"".join(
        struct.pack(f"<{len(cols)}I", *(v[j] for j in cols)) for v in rows
    )
    return hashlib.sha256(data).hexdigest()


def verify_raw_receipt_digests():
    """Verify the four raw NKSPLIT matrices hash to the exact digests in nksplit/receipt.json."""
    nodes = [pin5_rank.basis(101 + i, 8) for i in range(21)]
    leaves = [[v[j // 4] if j % 4 == s else 0 for j in pin5_rank.J] for v in nodes for s in range(4)]
    raw = [pin5_rank.I, *pin5_rank.weights(0)]
    indiv = raw + leaves
    # Raw trace matrix (zk128_pin5 formula)
    raw_trace = [r for i in range(5) for r in pin5_rank.weights(i)] + leaves
    tr_rows = [[(r[j] - pin5_rank.I[j] * r[-1]) % P for j in pin5_rank.J] for r in raw_trace]
    # Helper (254 x 809)
    h_rows = indiv + [
        [x % P for x, _ in v]
        for v in pin5_rank.fold_rows(raw, nodes, (23, 0), (31, 0))
    ]
    # D (416 x 744)
    d_rows = indiv + [
        [x[k] % P for x in v]
        for v in pin5_rank.fold_rows(raw, nodes, (23, 11), (31, 13))
        for k in (0, 1)
    ]
    actual = {
        "Trace": hash_matrix(tr_rows, pin5_rank.B),
        "Mask": hash_matrix(indiv, pin5_rank.S),
        "Helper": hash_matrix(h_rows, pin5_rank.H),
        "D": hash_matrix(d_rows, pin5_rank.S),
    }
    for k, exp in EXPECTED_RAW_SHA.items():
        assert actual[k] == exp, f"{k} raw matrix SHA mismatch: {actual[k]} != {exp}"
    return actual


def verify_and_certify(name: str, n: int, rows, cols, exe: Path):
    m, ncols = len(rows), len(cols)
    data = struct.pack("<II", m, ncols) + b"".join(
        struct.pack(f"<{ncols}I", *(v[j] for j in cols)) for v in rows
    )
    mat_sha = hashlib.sha256(data).hexdigest()
    out_lines = subprocess.check_output([str(exe)], input=data).splitlines()
    r, c, *inv = map(json.loads, out_lines)
    assert len(set(r)) == len(set(c)) == len(inv) == n
    assert all(len(v) == n for v in inv)
    if name == "Trace":
        inv = [inv[r.index(j)] for j in range(n)]
        r = list(range(n))

    # Exact GF(2^31 - 1) verification: A_sub * R == I_n (mod P)
    sub = [[rows[i][cols[j]] for j in c] for i in r]
    for i in range(n):
        row_i = sub[i]
        for k in range(n):
            acc = 0
            col_k = inv[k]
            for j in range(n):
                acc += row_i[j] * col_k[j]
            assert acc % P == (1 if i == k else 0), f"{name} inverse failed at ({i},{k})"

    # Emit packed-convolution Lean certificate (<= 8 rows per band, Rank5.Product)
    a = [gen.pack([rows[i][cols[j]] for j in c]) for i in r]
    b = [gen.pack(v[::-1]) for v in inv]

    def table(tname, values):
        return f"def {tname} : Table := fun i => ([\n  " + ",\n  ".join(values) + "] : List ℕ).getD i 0\n"

    ns = "V2Model.NK.Certs." + name
    lines = [
        "import Rank5.Product",
        "",
        f"namespace {ns}",
        "open V2.ZK5.Packed",
        "set_option maxRecDepth 4096",
        f"def rows : List ℕ := {r}",
        f"def columns : List ℕ := {c}",
        table("lhs", a),
        table("rhs", b),
    ]
    for i in range(0, n, 8):
        width = min(8, n - i)
        lines.append(f"theorem slice{i} : band {n} lhs rhs {i} {width} = true := by decide +kernel")
        if i:
            prev = "slice0" if i == 8 else f"first{i}"
            lines.append(
                f"theorem first{i + width} : band {n} lhs rhs 0 {i + width} = true :=\n"
                f"  plus {n} lhs rhs {i} {width} {prev} slice{i}"
            )
    lines += [
        f"theorem validProduct : valid {n} lhs rhs = true := endBand {n} lhs rhs first{n}",
        f"theorem identity : matrix {n} lhs * inverseTable {n} rhs = 1 :=",
        f"  product {n} lhs rhs (by decide) (by decide) validProduct",
        f"theorem nonzero : (matrix {n} lhs).det ≠ 0 :=",
        f"  certified {n} lhs rhs (by decide) (by decide) validProduct",
        "#print axioms identity",
        "#print axioms nonzero",
        f"end {ns}",
        "",
    ]
    source = "\n".join(lines)
    assert "sorry" not in source and "axiom " not in source and "norm_num" not in source and "simp" not in source
    meta = {
        "rows": m,
        "cols": ncols,
        "rank": n,
        "p11_matrix_sha256": mat_sha,
        "raw_matrix_sha256": EXPECTED_RAW_SHA[name],
        "selected_rows": r,
        "selected_cols": c,
        "lean_sha256": hashlib.sha256(source.encode()).hexdigest(),
    }
    return source, meta


def main():
    cli = argparse.ArgumentParser()
    cli.add_argument("exe", type=Path, help="Path to compiled optimized p11_inverse binary")
    cli.add_argument("dest", type=Path, help="Directory for generated Lean cert files")
    cli.add_argument("--receipt", type=Path, default=HERE / "nk_rank_certificates.json")
    cli.add_argument("--check", action="store_true")
    args = cli.parse_args()

    setup_nk_layout()
    raw_hashes = verify_raw_receipt_digests()

    args.dest.mkdir(parents=True, exist_ok=True)
    certs_meta = {}
    for item in gen.matrices():
        name, n, rows, cols = item
        source, meta = verify_and_certify(name, n, rows, cols, args.exe.resolve())
        out = args.dest / f"{name}.lean"
        if args.check:
            assert out.read_text() == source, f"Certificate mismatch for {name}"
        else:
            out.write_text(source)
        certs_meta[name] = meta
        print(f"{name:6s} {meta['rows']:3d}x{meta['cols']:3d} rank={n:3d} "
              f"raw_sha={raw_hashes[name][:16]} lean_sha={meta['lean_sha256'][:16]}")

    receipt = {
        "layout": "V2-PIN-8 / NKSPLIT",
        "links": 139,
        "active_rows": 215,
        "inactive_rows": 809,
        "common_free_rows": 220,
        "spare_D_cols": 744,
        "free_base_draws": 8246,
        "D_balance_row": 960,
        "active_masks": z.ACTIVE,
        "certificates": certs_meta,
    }
    receipt_text = json.dumps(receipt, indent=2) + "\n"
    if args.check:
        assert args.receipt.read_text() == receipt_text, "Receipt mismatch"
    else:
        args.receipt.write_text(receipt_text)
    print("Receipt:", hashlib.sha256(receipt_text.encode()).hexdigest())


if __name__ == "__main__":
    main()
