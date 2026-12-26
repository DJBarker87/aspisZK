#!/usr/bin/env python3
"""Proof size and soundness accounting for a two-input spend (feasibility study).

Proof size: exact byte layout arithmetic, anchored to f5w24_format.rs (65,372 bytes at 2^21
fibres, 21 queries, 10 semantic rounds, 64-element final message, 6 final rounds).
Soundness: the exact-rational accounting of domain2_bound.py, evaluated with the message
dimension k0 doubled and the round/link counts of the two-input AIR. domain2_bound.py is read
as text and its dimension constants are substituted, so every other charge stays the
pinned derivation.

usage: python3 twoin_layout.py        (run from docs/v2-128/twoin; reads ../domain2_bound.py)
"""
import json, re, sys
from fractions import Fraction as Frac
from math import log2
from pathlib import Path

HERE = Path(__file__).resolve().parent
DOM = HERE.parent


def worst_case_merkle(levels, q, active_bits):
    sibs, parents = 2 - q, 0
    for k in range(1, levels):
        nk = min(q, 1 << max(0, active_bits - k))
        sibs += nk
        parents += nk
    return sibs, parents + 1


def proof_bytes(b, q, k0, sem_rounds, final_msg, cert_rounds):
    sem = 32 + (sem_rounds + 18) * 5 + 32 + 20 + sem_rounds * 540 + 2400   # headers = rows 0..sem_rounds+17
    fixed = 16 + sem + 1800 + 40 + 240 + 32 + 240 + final_msg * 40 + cert_rounds * 80
    sc, pc = worst_case_merkle(b, q, b)
    sf, pf = worst_case_merkle(b, q, b - 2)
    return dict(total=fixed + q * 948 + 32 * (2 * sc + sf), semantic=sem, fixed=fixed, openings=q * 948,
                nodes=32 * (2 * sc + sf), slots=[sc, sc, sf], parents=2 * pc + pf)


def bound_module(k0, sem_rounds, links, final_rounds):
    src = (DOM / "domain2_bound.py").read_text()
    sub = [
        ("K0 = 1024", "K0 = %d" % k0), ("D0 = 1024", "D0 = %d" % k0), ("D1 = 255", "D1 = %d" % (k0 // 4 - 1)),
        ("D2 = 63", "D2 = %d" % (k0 // 16 - 1)),
        ("ca_bound.johnson_stage(n1, D1, 256, m)", "ca_bound.johnson_stage(n1, D1, %d, m)" % (k0 // 4)),
        ("ca_bound.johnson_stage(n2, D2, 64, m)", "ca_bound.johnson_stage(n2, D2, %d, m)" % (k0 // 16)),
        ("sumcheck_10 = 270 * a5", "sumcheck_10 = %d * a5" % (27 * sem_rounds)),
        ("zerocheck_z = 10 * a5", "zerocheck_z = %d * a5" % sem_rounds),
        ("(3192 + 532)", "(%d + %d)" % (24 * links, 4 * links)),
        ("final_six = 12 * a5", "final_six = %d * a5" % (2 * final_rounds)),
    ]
    for a, b in sub:
        assert src.count(a) >= 1, a
        src = src.replace(a, b)
    ns = {"__name__": "domain2_bound_patched", "__file__": str(DOM / "domain2_bound.py")}
    sys.path.insert(0, str(DOM))
    exec(compile(src, "domain2_bound_patched", "exec"), ns)
    return ns


def bits(x):
    return log2(x.denominator) - log2(x.numerator)


def main():
    out = {}
    base = proof_bytes(21, 21, 1024, 10, 64, 6)
    assert base["total"] == 65372 and base["slots"] == [347, 347, 307] and base["parents"] == 1061, base
    two = proof_bytes(22, 21, 2048, 11, 128, 7)
    out["proof"] = dict(pinned=base, twoin=two)
    print("proof bytes: pinned %d (slots %s, %d parents); two-input %d (slots %s, %d parents), +%d bytes"
          % (base["total"], base["slots"], base["parents"], two["total"], two["slots"], two["parents"], two["total"] - base["total"]))
    print("  semantic section %d -> %d, final message %d -> %d, nodes %d -> %d"
          % (base["semantic"], two["semantic"], 64 * 40, 128 * 40, base["nodes"], two["nodes"]))

    # soundness: pinned reproduces the recorded 132.623824 / 132.504577 at b = 21, q = 21
    m0 = bound_module(1024, 10, 133, 6)
    a = m0["analyze_domain"](21)
    assert a["composed_sum_bciks20_n2_bits"] == "132.623824", a["composed_sum_bciks20_n2_bits"]
    assert a["composed_sum_bciks20_n2_plus_bank_bits"] == "132.504577"
    rows = {"pinned (b=21, k0=1024, q=21)": a}
    k0s = {"pinned (b=21, k0=1024, q=21)": 1024}
    m1 = bound_module(2048, 11, 221, 7)
    for b in (21, 22, 23):
        rows["two-input (b=%d, k0=2048)" % b] = m1["analyze_domain"](b)
        k0s["two-input (b=%d, k0=2048)" % b] = 2048
    print("\nsoundness (exact rational; smallest q with composed sum below 2^-128):")
    print("%-34s %3s %6s %5s %10s %10s %11s %10s" % ("configuration", "q", "rho", "L0", "q-1 total", "composed", "+160 bank", "query term"))
    for k, r in rows.items():
        t = r["terms_bits"]
        print("%-34s %3d 2^-%-3d %5d %10s %10s %11s %10s" % (k, r["q_min"], r["b"] + 2 - (k0s[k].bit_length() - 1), r["L0"], r["prev_q_composed_bits"],
              r["composed_sum_bciks20_n2_bits"], r["composed_sum_bciks20_n2_plus_bank_bits"], t["query_two_supports"]))
    keep = ("q_min", "L0", "blowup_bits", "composed_sum_bciks20_n2_bits", "composed_sum_bciks20_n2_plus_bank_bits",
            "prev_q_composed_bits", "terms_bits")
    out["soundness"] = {k: dict({x: r[x] for x in keep}, rate_bits=r["b"] + 2 - (k0s[k].bit_length() - 1)) for k, r in rows.items()}
    t0, t1 = rows["pinned (b=21, k0=1024, q=21)"]["terms_bits"], rows["two-input (b=22, k0=2048)"]["terms_bits"]
    print("\nterms that depend on the AIR (bits): pinned -> two-input (b=22)")
    for key in ("sumcheck_10_rounds_sum", "zerocheck_z", "dual_copy_linear_all133", "final_six_rounds_F", "ca_bciks20_n2_total",
                "func_kappa_F", "ood_simul_3pt_joint_pair", "query_two_supports"):
        print("  %-28s %10s -> %10s" % (key, t0[key], t1[key]))
    (HERE / "results").mkdir(exist_ok=True)
    (HERE / "results" / "layout.json").write_text(json.dumps(out, indent=2) + "\n")


if __name__ == "__main__":
    main()
