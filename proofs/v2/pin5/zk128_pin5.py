#!/usr/bin/env python3
"""Exact finite-field masking rank & privacy accounting for V2-PIN-5-CANDIDATE (Option B3).

Extends `docs/v2-128/pin4/zk128_pin4.py` to the V2-PIN-5 Option B3
(domain-separated pair leaf with explicit occupancy bit, delta = 0) schedule:
- 138 copy links (276 endpoints), 12 tuple patterns (drops w2, lz12, lz9; adds lz22);
- 213 active rows (-2 vs PIN-4: rows 1018 and 1019 become inactive), 811 inactive rows (`|H| = 811`);
- `S2_INACTIVE_MASKS = 12` (down from 13);
- preserves `B63_FREE` (`8,246` relation-free base draws at `row < 1023`, `8,273` total free
  base cells including row 1023, `|B| = 220`, `|S| = 744`), with `delta = 0` identically;
- exact GF(2^31 - 1) minors computed via an optimised Rust Gaussian eliminator:
    trace:  119 x 220 -> rank 119 (byte-identical to PIN-3/PIN-4)
    helper: 254 x 811 -> rank 209
    D:      416 x 744 -> rank 319
"""
import argparse
import ast
import hashlib
import json
import re
import struct
import subprocess
import tempfile
from fractions import Fraction as Rat
from math import comb, log2
from pathlib import Path

P = 2**31 - 1
F = P**5
U = 2**256
N, QRY = 2**21, 21
HERE = Path(__file__).resolve().parent

# V2-PIN-5 Option B3 ACTIVE_ROW_MASKS_24:
# -2 active rows vs V2-PIN-4: rows 1018 and 1019 become inactive (blk 63 mask 3797 -> 725).
ACTIVE = (
    [6144, 6144, 6145, 0]
    + [6145] * 21
    + [6144, 6145, 6144, 6145, 2049, 6144, 6145, 2049]
    + [6145] * 20
    + [4097, 6145, 6145, 4097]
    + [26214] * 6
    + [725]
)
# Block 63 free column thresholds (`B63_FREE[11] = 4` for sentinel row 1019, unchanged from PIN-3).
B63 = [11, 11, 11, 11, 11, 11, 19, 16, 11, 13, 12, 4, 11, 0, 11, 0]
J = range(1024)


def row(j):
    return sum(((j >> (2 * d)) & 3) << (2 * t) for d, t in enumerate([3, 4, 2, 0, 1]))


def free(r, col):
    b, i = divmod(r, 16)
    if col >= 24:
        return b >= 57 or i not in range(2, 6)
    if b < 57:
        return i >= 13
    if b < 63:
        return col >= [0, 11, 20, 0][i % 4]
    return col >= B63[i]


def selected(j):
    return (64 <= j < 320 or j >= 960) and j % 16 < 14


I = [1 - (ACTIVE[row(j) // 16] >> (row(j) % 16) & 1) for j in J]
S = [j for j in J if not selected(j)]
H = [j for j in J if I[j]]
B = [j for j in J if free(row(j), 0) and j != 1023]


def layout():
    assert len(ACTIVE) == 64 and sorted(map(row, J)) == list(J)
    assert len(S) == 744 and len(H) == 811 and len(B) == 220 and I[1023]
    assert sum(bin(m).count("1") for m in ACTIVE) == 213
    assert all(I[j] for j in J if selected(j))
    assert all(free(row(j), c) for c in range(27) for j in B + [1023])
    draws = sum(free(r, c) for r in range(1023) for c in range(27))
    total_free = sum(free(r, c) for r in range(1024) for c in range(27))
    assert draws == 8246 and total_free == 8273
    bal_row = row(next(j for j in S if I[j]))
    print("base common, base draws (r<1023), total free base cells, D balance row:",
          len(B), draws, total_free, bal_row)
    return draws


ELIM = r"""
use std::io::{self, Read};
const P: u64 = (1 << 31) - 1;
fn pow(mut a: u64, mut n: u64) -> u64 {
    let mut x = 1;
    while n > 0 {
        if n & 1 == 1 { x = x * a % P; }
        a = a * a % P;
        n >>= 1;
    }
    x
}
fn main() {
    let mut bytes = Vec::new();
    io::stdin().read_to_end(&mut bytes).unwrap();
    let mut words = bytes.chunks_exact(4).map(|w| u32::from_le_bytes(w.try_into().unwrap()) as u64);
    let m = words.next().unwrap() as usize;
    let n = words.next().unwrap() as usize;
    let mut a: Vec<_> = words.collect();
    assert!(a.len() == m*n && a.iter().all(|&x| x < P));
    let mut r = 0;
    let mut product = 1;
    for j in 0..n {
        let Some(i) = (r..m).find(|&i| a[i*n+j] != 0) else {continue};
        for k in 0..n { a.swap(i*n+k, r*n+k); }
        let pivot = a[r*n+j];
        product = product * pivot % P;
        let inv = pow(pivot, P-2);
        let (head, rest) = a.split_at_mut((r+1)*n);
        let top = &mut head[r*n..];
        for x in &mut top[j..] { *x = *x * inv % P; }
        for row in rest.chunks_exact_mut(n) {
            let f = row[j];
            if f == 0 { continue; }
            for k in j..n { row[k] = (row[k] + (P-f)*top[k]) % P; }
        }
        r += 1;
    }
    println!("{r} {product}");
}
"""


def basis(x, bits):
    v = [1]
    for _ in range(bits):
        v += [u * x % P for u in v]
        x = (2 * x * x - 1) % P
    return v


def weights(i):
    x = [17 + 37 * i + k * k for k in range(10)]
    succ, carry = x.copy(), 1
    for k in reversed(range(10)):
        succ[k] = (x[k] + carry - 2 * x[k] * carry) % P
        carry = carry * x[k] % P
    flip = x.copy()
    for k in (6, 7):
        flip[k] = 1 - x[k]
    for point in (x, succ, flip):
        v = [1]
        for t in reversed(point):
            v = [z * (1 - t) % P for z in v] + [z * t % P for z in v]
        yield [v[row(j)] for j in J]
    mask = [0] * 1024
    for k, t in enumerate(x):
        start = (64 if k < 8 else 704) + 32 * k
        for h in range(28):
            mask[start + h + 2 * (h // 14)] = pow(t, h, P)
    assert all(bool(mask[j]) == selected(j) for j in J)
    yield mask
    for t in range(7 + 3 * i, 10 + 3 * i):
        inv = pow(t * t + 1, -1, P)
        a, b = (1 - t * t) * inv % P, 2 * t * inv % P
        yield [z for v in basis(a, 9) for z in (v, v * b % P)]


def mul(x, y):
    a, b = x
    c, d = y
    return (a * c - b * d) % P, (a * d + b * c) % P


def powers(x):
    return [(1, 0), x, mul(x, x), mul(mul(x, x), x)]


def fold_rows(raw, nodes, alpha, beta):
    a, b = powers(alpha), powers(beta)
    for block in range(64):
        v = [(0, 0)] * 1024
        for s in range(16):
            v[16 * block + s] = mul(a[s % 4], b[s // 4])
        yield v
    for node in nodes:
        for s in range(4):
            v = [(0, 0)] * 1024
            for k in range(64):
                for t in range(4):
                    v[16 * k + 4 * s + t] = mul(a[t], (node[4 * k], 0))
            yield v
    w = [sum(pow(43, k, P) * r[j] for k, r in enumerate(raw)) % P for j in J]
    dual = [
        tuple(sum(w[4 * i + t] * a[-t % 4][h] for t in range(4)) % P for h in range(2))
        for i in range(256)
    ]
    for r in range(7):
        v, u = [(0, 0)] * 1024, [(0, 0)] * 1024
        for j in J:
            i, t = divmod(j, 4)
            if 0 <= r - t < 4:
                v[j] = (w[4 * i + (t - r) % 4], 0)
            if 0 <= r - i % 4 < 4:
                u[j] = mul(a[t], dual[4 * (i // 4) + (i - r) % 4])
        yield v
        yield u


PINS = {
    "trace": (119, 991342565, "baa7f6e6565b5dd7f2055c31d5325236aed1948a2927c669ca0defa4f8ea782e"),
    "helper": (209, 1251651800, "34c8026f9e7270399557b11d7f2b1246ca281892d389c0dc7b68001a30483155"),
    "D": (319, 451374614, "9e51b18af05a5548c134cb4d47eba9977e53489137462055e7575b235eba3810"),
}


def minors():
    out = {}
    with tempfile.TemporaryDirectory() as d:
        exe = Path(d) / "rank"
        subprocess.run(
            ["rustc", "--edition=2021", "-O", "-C", "overflow-checks=yes", "-o", str(exe), "-"],
            input=ELIM.encode(),
            check=True,
        )

        def check(label, rows, cols):
            buf = bytearray(struct.pack("<II", len(rows), len(cols)))
            pack = struct.Struct("<%dI" % len(cols)).pack
            for r in rows:
                buf.extend(pack(*(r[j] for j in cols)))
            result = subprocess.check_output([str(exe)], input=buf)
            rk, prod = map(int, result.split())
            sha = hashlib.sha256(buf).hexdigest()
            data = (rk, prod, sha)
            assert rk == PINS[label][0], (label, rk, PINS[label][0])
            if PINS[label][2] != "TBD":
                assert data == PINS[label], (label, data)
            print(label, len(rows), len(cols), rk, prod, sha)
            out[label] = {
                "rows": len(rows),
                "cols": len(cols),
                "rank": rk,
                "pivot_product_mod_p": prod,
                "matrix_sha256": sha,
            }

        nodes = [basis(101 + i, 8) for i in range(QRY)]
        leaves = [[node[j // 4] if j % 4 == s else 0 for j in J] for node in nodes for s in range(4)]
        trace = [r for i in range(5) for r in weights(i)] + leaves
        check("trace", [[(r[j] - I[j] * r[-1]) % P for j in J] for r in trace], B)
        raw = [I, *weights(0)]
        indiv = raw + leaves
        real = list(fold_rows(raw, nodes, (23, 0), (31, 0)))
        check("helper", indiv + [[x for x, _ in r] for r in real], H)
        both = list(fold_rows(raw, nodes, (23, 11), (31, 13)))
        check("D", indiv + [[x[h] for x in r] for r in both for h in (0, 1)], S)
    return out


a = Rat((U + F - 1) // F, U)
c = a / (1 - P * a)


def rank_bound():
    indiv = 8 + 4 * QRY
    folded = 64 + 4 * QRY + 14
    links = 2 * QRY
    hmax = indiv + folded - links - 3
    dmax = indiv + 2 * folded - 7 - 2 * links - 5
    joint = 3 * indiv + 2 * folded - 2 * links - 6
    assert (hmax, dmax, joint) == (209, 320, 510)
    assert (PINS["helper"][0], PINS["D"][0]) == (hmax, dmax - 1)
    assert 2 * hmax + indiv - 1 == joint - 1
    assert PINS["trace"][0] == 7 * 5 + 4 * QRY
    wdeg = 10 + 55 + 10 + 27 + 3 * 1024
    fdeg = 3 * 1024 + 55 + 7 + 6
    trace = 5 * wdeg
    helper = wdeg + 64 * 6 + 4 * QRY * 3 + 14 * fdeg
    mask = wdeg + 128 * 6 + 8 * QRY * 3 + 21 * fdeg
    line = (4 + 8 + 12) * QRY * 255
    assert (trace, helper, mask, line) == (15870, 47770, 70386, 128520)
    trace_loss = Rat(trace, P) * (F * a) ** 10 * (F * c) ** 3
    loss = Rat(line, N - QRY + 1) + trace_loss + (helper + mask) * c + 2 * a
    redraw = 3 * (P * a) ** 16 + 3 * c
    scan = comb(64, 44) * Rat(20, N) ** 44
    assert (loss + redraw) ** 8 < Rat(1992, 10**13) and scan < Rat(1, 2**679)
    return loss + redraw, scan


def source_checks(root: Path):
    probe = root / "crates/aspis-r1-cost-probe/src"
    stmt = root / "crates/aspis-statement/src/pool_v1"
    copy = (stmt / "f5w24_copy.rs").read_text()
    weights_src = (probe / "f5w24_weights.rs").read_text()

    def array(text, name):
        return ast.literal_eval(re.search(r"const " + name + r": .*? = (\[.*?\]);", text, re.S)[1])

    assert array(copy, "ACTIVE_ROW_MASKS_24") == ACTIVE
    assert array((stmt / "f5w24_trace.rs").read_text(), "B63_FREE") == B63
    groups = array(weights_src, "S2_INACTIVE_GROUPS")
    masks = array(weights_src, "S2_INACTIVE_MASKS")
    assert len(masks) == 12, f"expected 12 S2_INACTIVE_MASKS, got {len(masks)}"
    assert [masks[groups[j // 16]] >> (j % 16) & 1 for j in J] == I
    patterns = [(0, 24), (0, 10), (1, 10), (10, 10), (10, 4), (0, 6)]
    patterns += [(k, 1) for k in [0, 1, 2, 6, 10, 22]]
    endpoints = re.findall(r"[pc]_row: (\d+), [pc]_slot: \d+, [pc]_pat: (\d+)", copy)
    assert len(endpoints) == 276, f"expected 276 endpoints (138 links), got {len(endpoints)}"
    for r, pat in endpoints:
        start, size = patterns[int(pat)]
        assert all(not free(int(r), c0) for c0 in range(start, start + size)), (r, pat, start, size)
    assert {int(r) for r, _ in endpoints} == {row(j) for j in J if not I[j]}
    print("source_checks OK: 138 links (276 endpoints), 12 patterns, 213 active rows, 811 inactive rows, S2_INACTIVE_MASKS=12, B63_FREE preserved")
    return {"links": 138, "endpoints": len(endpoints), "patterns": len(patterns), "s2_inactive_masks": len(masks)}


def wire():
    sem = 32 + 28 * 5 + 32 + 20 + 10 * 27 * 20 + 120 * 20
    proofs = 16 + sem + 90 * 20 + 40 + 2 * 240 + 32 + 64 * 40
    leaf = 4 * (27 * 4 + 20) + 4 * 2 * 20 + 4 * 40 + 3 * 32
    parents = [sum(min(QRY, 2**i) for i in range(h)) + 21 - h for h in (21, 21, 19)]
    slots = [x + 1 - QRY for x in parents]
    assert slots == [347, 347, 307] and leaf == 928 and sem == 8024
    proofs += QRY * leaf + 32 * sum(slots) + 6 * 80 + QRY * 20
    calls = 1 + 27 * 3 + 50 + 1 + 60 + 3 + 8 + 17 + 3 + 7 * 3
    assert proofs == 65372 and calls == 245
    return calls


def bits(x):
    return log2(x.denominator) - log2(x.numerator)


def privacy(draws, retry, scan):
    assert draws == 8246 and U % F >= P
    live = 1023 + 2 * (len(H) - 1)
    rem = U % F
    bias = Rat(rem * (F - rem), F * U)
    assert U % P and live == 2643
    # pair_forest_hiding.rs:48-49 asserts 3,773 free cells and 214 active rows at runtime.
    legacy = 3773 + 10 * 1024 + 4 * (1024 + 1024 - 214 - 1)
    assert legacy == 21345
    cap = 2**28
    calls = 8 * (9 * N - 3 + 2 * legacy + 2 * draws + 2 * 3072 + wire() + 64)
    assert calls == 151520000 < cap
    tail = 8 * (Rat(3, U) + Rat(legacy + draws, 2**496))
    redraw_tail = 8 * 3072 * Rat(rem, U) ** 2
    rank = 8 * 272 * a

    def oracle(q):
        return Rat(cap * cap + 2 * cap * (q + 1), U)

    q_table = {}
    for q in (0, 2**64, 2**96, 2**112, 2**120, 2**128):
        common = rank + tail + oracle(q)
        q_table[str(q)] = {
            "oracle_bits": round(bits(min(1, oracle(q))), 6),
            "fresh_seed_bits": round(bits(min(1, common + live * bias)), 6),
            "exact_sampler_bits": round(bits(min(1, common + redraw_tail)), 6),
        }
    assert rank + tail + oracle(2**96) + redraw_tail < Rat(1, 2**128)
    print(f"privacy OK: draws={draws}, total_free=8273, |B|={len(B)}, active=213, |H|={len(H)}, live={live}, calls={calls}, Q=2^96 exact_bits={q_table[str(2**96)]['exact_sampler_bits']:.6f}")
    return {
        "active_rows": 213,
        "inactive_rows_H": len(H),
        "common_free_rows_B": len(B),
        "relation_free_base_draws_row_lt_1023": draws,
        "total_free_base_cells": 8273,
        "live_field_samples": live,
        "hash_calls": calls,
        "proof_bytes": 65372,
        "sd_bits_by_Q": q_table,
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--minors", action="store_true")
    parser.add_argument("--source", type=Path)
    parser.add_argument("--json-out", type=Path)
    args = parser.parse_args()
    summary = {}
    if args.source:
        summary["source_checks"] = source_checks(args.source)
    draws = layout()
    retry, scan = rank_bound()
    summary["privacy"] = privacy(draws, retry, scan)
    if args.minors:
        summary["minors"] = minors()
    if args.json_out:
        args.json_out.parent.mkdir(parents=True, exist_ok=True)
        args.json_out.write_text(json.dumps(summary, indent=2) + "\n")
