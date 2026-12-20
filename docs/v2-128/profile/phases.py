#!/usr/bin/env python3
"""Parse LiteSVM ASQ2 phase-counter traces (`0x42494e43` markers) into adjacent
raw and marker-overhead-corrected (net) CU tables.

Usage:
  python3 docs/v2-128/profile/phases.py [measurements.txt]
"""
from pathlib import Path
import re
import sys

# Ordered (start_id, end_id, label, region) spans matching overlay_profile.py.
SPANS = [
    (101, 102, "Pool Stage 1: ASQ2 decode, master/ckpt/lane auth, fee/hints", "pool"),
    (102, 103, "Pool Stage 2: layout, carrier, custody plan, B1 marker prep", "pool"),
    (103, 104, "Pool Stage 3a: verifier selection, loader and policy checks", "pool"),
    (104, 1,   "Cross-program invocation entry (Pool -> Verifier)", "cpi"),
    (10,  11,  "Verifier: ASQ24 decode, master/registry/ckpt PDAs", "verifier"),
    (11,  12,  "Verifier: lane/afterstate decode and statement slices", "verifier"),
    (15,  16,  "Verifier: parse_shape_f5 and canonical_scan_f5", "verifier"),
    (20,  21,  "Verifier: public statement serialisation and initial SHA-256", "verifier"),
    (21,  22,  "Verifier: semantic transcript rows 0..16", "verifier"),
    (22,  23,  "Verifier: semantic rows 17..26 (10 Horner rounds + 30 SHA-256)", "verifier"),
    (23,  24,  "Verifier: row 27 terminal claims decode (120 F elements)", "verifier"),
    (24,  25,  "Verifier: terminal setup and Selectors24", "verifier"),
    (25,  26,  "Verifier: Poseidon2 width-24 AIR", "verifier"),
    (26,  27,  "Verifier: semantic constraint packing", "verifier"),
    (27,  28,  "Verifier: dual LogUp copy check", "verifier"),
    (28,  29,  "Verifier: theta Horner, equality product, mu weighting, mask", "verifier"),
    (30,  31,  "Verifier: simultaneous 3-point OOD sampler", "verifier"),
    (31,  32,  "Verifier: G-aff column coefficients (58 SHA-256)", "verifier"),
    (32,  33,  "Verifier: opening transcript (kappa, alpha0/1, queries, rho)", "verifier"),
    (33,  34,  "Verifier: commuted G claim batching", "verifier"),
    (40,  41,  "Verifier: query geometry and 5 inverse hint checks", "verifier"),
    (41,  42,  "Verifier: query batch weights and fold projections", "verifier"),
    (42,  43,  "Verifier: first-fold aggregation (joint_base_g)", "verifier"),
    (43,  44,  "Verifier: second-fold line sums and cubic", "verifier"),
    (44,  45,  "Verifier: two G relation fold rounds", "verifier"),
    (45,  50,  "Verifier: final sumcheck 6 rounds", "verifier"),
    (50,  51,  "Verifier: final equality tables", "verifier"),
    (51,  52,  "Verifier: final message evaluation", "verifier"),
    (52,  53,  "Verifier: final opening weights (PointWeightsF5W24::at_table_g)", "verifier"),
    (53,  54,  "Verifier: query weight MLE", "verifier"),
    (54,  55,  "Verifier: final residual check", "verifier"),
    (60,  62,  "Verifier: binary Merkle trees C1 and C2 (21 leaves each)", "verifier"),
    (62,  63,  "Verifier: binary Merkle folded tree (21 leaves)", "verifier"),
    (89,  90,  "Verifier: return data encoding (encode_result_w24)", "verifier"),
    (90,  91,  "Verifier: Solana set_return_data_v1 syscall", "verifier"),
    (91,  105, "Cross-program invocation exit (Verifier -> Pool)", "cpi"),
    (105, 106, "Pool Stage 4: verify_return_data_w24 (binding + seq checks)", "pool"),
    (106, 107, "Pool Stage 5: settle_custody_w24 (SOL/SPL transfers + deltas)", "pool"),
    (107, 108, "Pool Stage 6: write_terminal_state_w24 + set_return_data", "pool"),
]

MARK_RE = re.compile(r"Program log: 0x42494e43, 0x([0-9a-fA-F]+), 0x0, 0x0, 0x0")
CONS_RE = re.compile(r"Program consumption: (\d+) units remaining")


def parse_file(path: Path):
    lines = path.read_text().splitlines()
    baselines = {}
    traces = {}
    i = 0
    while i < len(lines):
        head = lines[i].split()
        if len(head) >= 3 and head[0] in ("baseline", "observed"):
            mode, case, total = head[0], head[1], int(head[2])
            i += 1
            marks = []
            while i < len(lines):
                line = lines[i]
                i += 1
                if line.startswith("END_CASE"):
                    break
                m = MARK_RE.search(line)
                if m:
                    mid = int(m.group(1), 16)
                    if i < len(lines):
                        c = CONS_RE.search(lines[i])
                        if c:
                            marks.append((mid, int(c.group(1))))
                            i += 1
            if mode == "baseline":
                baselines[case] = total
            else:
                traces[case] = (total, marks)
        else:
            i += 1
    return baselines, traces


def analyze_case(marks):
    by_id = {}
    for mid, rem in marks:
        by_id.setdefault(mid, []).append(rem)
    def first(mid):
        vals = by_id.get(mid)
        if not vals:
            raise ValueError(f"missing marker {mid}")
        return vals[0]
    pool_overhead = first(100) - first(101)
    ver_overhead = first(1) - first(2)
    rows = []
    for a, b, label, region in SPANS:
        raw = first(a) - first(b)
        ov = pool_overhead if region == "pool" else (ver_overhead if region == "verifier" else 0)
        # Note: marker pair (101->102) includes the exit of 101 and entry of 102 (~1 mark cost)
        net = raw - ov
        rows.append((label, raw, net, region))
    return pool_overhead, ver_overhead, rows


def main():
    path = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).with_name("measurements.txt")
    baselines, traces = parse_file(path)
    cases = list(traces.keys())
    if not cases:
        sys.exit(f"no observed traces found in {path}")
    print(f"Parsed {len(cases)} observed cases and {len(baselines)} baselines from {path.name}\n")

    parsed = {}
    for case in cases:
        total, marks = traces[case]
        pool_ov, ver_ov, rows = analyze_case(marks)
        parsed[case] = (total, pool_ov, ver_ov, rows)

    # Print markdown table for the cases side by side (net CU per span).
    header = "| Phase | " + " | ".join(f"{c} (raw / net)" for c in cases) + " |"
    sep = "|---|" + "|".join("---:" for _ in cases) + "|"
    print(header)
    print(sep)
    for idx in range(len(SPANS)):
        label = SPANS[idx][2]
        vals = []
        for c in cases:
            _, _, _, rows = parsed[c]
            vals.append(f"{rows[idx][1]:,} / {rows[idx][2]:,}")
        print(f"| {label} | " + " | ".join(vals) + " |")

    def sum_row(name, pred):
        vals = []
        for c in cases:
            _, _, _, rows = parsed[c]
            raw_s = sum(r[1] for r in rows if pred(r))
            net_s = sum(r[2] for r in rows if pred(r))
            vals.append(f"{raw_s:,} / {net_s:,}")
        print(f"| **{name}** | " + " | ".join(vals) + " |")

    sum_row("Pool subtotal (Stages 1-6)", lambda r: r[3] == "pool")
    sum_row("Verifier subtotal (instrumented spans)", lambda r: r[3] == "verifier")
    sum_row("CPI boundary subtotal", lambda r: r[3] == "cpi")
    print(
        "| **Marker overhead (pool / verifier)** | "
        + " | ".join(f"{parsed[c][1]:,} / {parsed[c][2]:,}" for c in cases)
        + " |"
    )
    print(
        "| **Total with phase counters (observed)** | "
        + " | ".join(f"{parsed[c][0]:,}" for c in cases)
        + " |"
    )
    if baselines:
        print(
            "| **Total without phase counters (pinned V2-PIN-2)** | "
            + " | ".join(f"{baselines.get(c, 0):,}" for c in cases)
            + " |"
        )


if __name__ == "__main__":
    main()
