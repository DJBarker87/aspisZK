#!/usr/bin/env python3
"""Compute-unit accounting for a two-input spend, anchored to the pinned V2-PIN-6 measurements.

Every row is labelled M (measured here on the SBF v3 benchmark program, results/bench.txt),
P (read from the pinned phase profile or the pinned worst-case search), or E (estimated, with
the range used). The model adds the changes to the pinned worst case; it is not a measured
transaction.
"""
import json, re
from pathlib import Path

HERE = Path(__file__).resolve().parent
MARK = None


def bench():
    cu = {}
    lines = (HERE / "results" / "bench.txt").read_text().splitlines()
    tag, prev = None, None
    for ln in lines:
        m = re.match(r"Program log: (\S+)", ln)
        if m:
            tag = m.group(1)
        m = re.match(r"Program consumption: (\d+) units remaining", ln)
        if m and tag:
            cur = int(m.group(1))
            if prev is not None:
                cu[tag] = prev - cur
            prev = cur
    empty = cu["S1-end"]            # one empty bracket (log syscall, message and the call overhead)
    return {k: v - empty for k, v in cu.items() if k != "S1-end"}, empty


def main():
    m, empty = bench()
    meas = dict(
        sel_pinned=m["S2-selectors"], sel_twoin=m["S3-selectors"],
        copy_pinned=m["S2-evaluate"], copy_twoin=m["S3-evaluate"],
        fmsg64=m["S4-final-message"], eq6=m["S4-equality"], fmsg128=m["S5-final-message"], eq7=m["S5-equality"],
    )
    print("empty bracket %d CU; measured sections (CU, bracket cost removed):" % empty)
    for k, v in meas.items():
        print("  %-12s %8d" % (k, v))
    PER_ROUND = 77_455 / 10         # P: semantic rows 17..26, ten Horner rounds and 30 SHA-256 (phase profile)
    PER_PARENT = 175                # P: binary Merkle sections, about 175 CU per parent hash (profile, DOMAIN2.md)
    d_parents = 1124 - 1061         # exact worst case, twoin_layout.py
    rows = [  # (label, kind, low, central, high)
        ("Selector tensor, 128 blocks and 11 coordinates", "M", meas["sel_twoin"] - meas["sel_pinned"], meas["sel_twoin"] - meas["sel_pinned"], meas["sel_twoin"] - meas["sel_pinned"]),
        ("Dual LogUp copy check, 221 links (measured on the regenerated schedule)", "M", meas["copy_twoin"] - meas["copy_pinned"], meas["copy_twoin"] - meas["copy_pinned"], meas["copy_twoin"] - meas["copy_pinned"]),
        ("Final message evaluation, 128 entries", "M", meas["fmsg128"] - meas["fmsg64"], meas["fmsg128"] - meas["fmsg64"], meas["fmsg128"] - meas["fmsg64"]),
        ("Final equality tables, 7 variables", "M", meas["eq7"] - meas["eq6"], meas["eq7"] - meas["eq6"], meas["eq7"] - meas["eq6"]),
        ("Eleventh semantic Horner round and transcript", "P", round(PER_ROUND * 0.97), round(PER_ROUND + 300), round(PER_ROUND * 1.1)),
        ("Seventh final sumcheck round", "P", 1700, 1930, 2200),
        ("Final opening weights (PointWeightsF5W24::at_table_g), one more variable and 128-entry sums", "E", 3000, 5000, 8000),
        ("Query weight MLE, one more variable per query", "E", 3000, 5000, 8000),
        ("Merkle trees, %d more parent hashes (22 levels)" % d_parents, "P", round(PER_PARENT * d_parents * 0.9), PER_PARENT * d_parents, round(PER_PARENT * d_parents * 1.1)),
        ("Semantic constraint packing: second value range and sum row, second nullifier binding, dummy gate", "E", 2000, 4000, 8000),
        ("Poseidon block-selector sum over 84 rather than 57 blocks, equality product at 11 coordinates", "E", 400, 900, 1500),
        ("Statement slices (second nullifier, 40 B), canonical scan of the larger proof, initial SHA-256", "E", 2000, 3200, 4500),
        ("Pool: second nullifier marker (seed and address hashes, uniqueness check, create CPI, write, return-data binding)", "E", 3000, 5000, 8500),
        ("Pool: second marker on the prefunded path (worst case only: one transfer, allocate and assign)", "P", 0, 2946, 2946),
    ]
    lo = sum(r[2] for r in rows); ce = sum(r[3] for r in rows); hi = sum(r[4] for r in rows)
    print("\n%-100s %s %8s %8s %8s" % ("change relative to the pinned verifier and Pool", "k", "low", "central", "high"))
    for r in rows:
        print("%-100s %s %8d %8d %8d" % r)
    print("%-100s   %8d %8d %8d" % ("total added", lo, ce, hi))
    base_peak, base_matrix = 1_280_107, 1_268_670          # P: worst-case search and eight-payment matrix peak (V2-PIN-6)
    cap = 1_299_999
    out = dict(measured=meas, empty_bracket=empty, rows=[dict(label=r[0], kind=r[1], low=r[2], central=r[3], high=r[4]) for r in rows],
               added=dict(low=lo, central=ce, high=hi),
               worst_case=dict(pinned=base_peak, low=base_peak + lo, central=base_peak + ce, high=base_peak + hi),
               matrix_peak=dict(pinned=base_matrix, low=base_matrix + lo, central=base_matrix + ce, high=base_matrix + hi),
               cap=cap)
    print("\nworst case: pinned %d -> %d / %d / %d (low/central/high); over the %d cap by %d / %d / %d"
          % (base_peak, base_peak + lo, base_peak + ce, base_peak + hi, cap, base_peak + lo - cap, base_peak + ce - cap, base_peak + hi - cap))
    print("matrix peak: pinned %d -> %d / %d / %d" % (base_matrix, base_matrix + lo, base_matrix + ce, base_matrix + hi))
    print("saving needed to reach the cap from the central worst case: %d CU (%.1f%%)" % (base_peak + ce - cap, 100 * (base_peak + ce - cap) / (base_peak + ce)))
    (HERE / "results" / "cu_model.json").write_text(json.dumps(out, indent=2) + "\n")


if __name__ == "__main__":
    main()
