#!/usr/bin/env python3
"""Run one #print axioms audit per unique headline module across REPLAY7PRE lanes.

Each module runs in its own capped systemd scope:
  MemoryHigh=6G, MemoryMax=8G, MemorySwapMax=0, -j1 -M7000 -DElab.async=false
with at most 3 concurrent workers.
"""

from __future__ import annotations

import argparse
import concurrent.futures as cf
import csv
import os
import pathlib
import re
import subprocess
import sys
from collections import defaultdict

COUPLING_LANE_GROUPS = {
    "coupling": "coupling",
    "coupling3": "coupling3",
    "coupling4": "coupling5",
    "coupling5": "coupling5",
    "arith": "arith-cone",
    "clientproof8": "cp9-cone",
    "clientproof9": "cp9-cone",
}
FORBIDDEN = {"sorryAx", "Lean.ofReduceBool", "Lean.trustCompiler"}


def build_lean_path(lib_dirs: list[pathlib.Path], aeneas_lean: pathlib.Path) -> str:
    parts = [str(d) for d in lib_dirs] + [str(aeneas_lean / ".lake/build/lib/lean")]
    for pkg in sorted((aeneas_lean / ".lake/packages").iterdir()):
        p = pkg / ".lake/build/lib/lean"
        if p.is_dir():
            parts.append(str(p))
    return ":".join(parts)


def load_allow_map(allow_tsv: pathlib.Path) -> dict[str, set[str]]:
    raw: dict[str, set[str]] = defaultdict(set)
    for r in csv.DictReader(allow_tsv.open(), delimiter="\t"):
        raw[r["profile"]].add(r["axiom"])
    return {
        "standard": set(raw["standard"]),
        "verifier_pure": raw["standard"] | raw["verifier_pure"],
        "verifier_host": raw["standard"] | raw["verifier_pure"] | raw["verifier_host"],
        "verifier_adapter_host": (
            raw["standard"] | raw["verifier_pure"]
            | raw["verifier_host"] | raw["verifier_adapter_host"]
        ),
        "prover_host": raw["standard"] | raw["prover_host"],
        "pool_host": raw["standard"] | raw["pool_host"],
        "joint_prover_verifier": (
            raw["standard"] | raw["verifier_pure"]
            | raw["verifier_host"] | raw["prover_host"]
        ),
        "joint_pool_verifier_pure": raw["standard"] | raw["verifier_pure"] | raw["pool_host"],
        "joint_pool_verifier_host": (
            raw["standard"] | raw["verifier_pure"]
            | raw["verifier_host"] | raw["pool_host"]
        ),
        "joint_pool_verifier_adapter": (
            raw["standard"] | raw["verifier_pure"]
            | raw["verifier_host"] | raw["verifier_adapter_host"] | raw["pool_host"]
        ),
        "joint_all": (
            raw["standard"] | raw["verifier_pure"]
            | raw["verifier_host"] | raw["verifier_adapter_host"]
            | raw["prover_host"] | raw["pool_host"]
        ),
        "joint_all_client": (
            raw["standard"] | raw["verifier_pure"]
            | raw["verifier_host"] | raw["verifier_adapter_host"]
            | raw["prover_host"] | raw["pool_host"] | raw["client_wallet"]
        ),
    }


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("replay_dir", type=pathlib.Path, help="docs/v2-128/replay (HEADLINES.tsv, ALLOWLIST.tsv)")
    ap.add_argument("out", type=pathlib.Path, help="output axioms.tsv")
    ap.add_argument("--audit-dir", type=pathlib.Path, required=True)
    ap.add_argument("--lane", action="append", required=True,
                    help="NAME=lib1:lib2 ; lib directories searched before the pinned Aeneas packages")
    ap.add_argument("-j", "--jobs", type=int, default=2)
    ap.add_argument("--mem-high", default="6G")
    ap.add_argument("--mem-max", default="8G")
    ap.add_argument("--only-lane", action="append", default=[])
    args = ap.parse_args()

    lean_bin = pathlib.Path(os.environ["LEAN_BIN_DIR"]) / "lean"
    aeneas_lean = pathlib.Path(os.environ["AENEAS_LEAN"])
    lanes = {}
    for spec in args.lane:
        name, libs = spec.split("=", 1)
        lanes[name] = [pathlib.Path(p) for p in libs.split(":") if p]

    headlines = list(csv.DictReader((args.replay_dir / "HEADLINES.tsv").open(), delimiter="\t"))
    allow_map = load_allow_map(args.replay_dir / "ALLOWLIST.tsv")
    allow_map["lane-audit"] = allow_map["joint_all"]

    tasks = defaultdict(list)
    for r in headlines:
        lane = COUPLING_LANE_GROUPS.get(r["group"], "main")
        if args.only_lane and lane not in args.only_lane:
            continue
        tasks[(lane, r["module"])].append(r)

    audit_dir = args.audit_dir
    audit_dir.mkdir(parents=True, exist_ok=True)

    def audit_one(key):
        lane, mod = key
        items = tasks[key]
        rel = mod.replace(".", "/") + ".olean"
        if lane not in lanes or not any((d / rel).is_file() for d in lanes[lane]):
            return lane, mod, -2, 0.0, 0, 0, ""
        lp = build_lean_path(lanes[lane], aeneas_lean)
        lines = [f"import {mod}", ""]
        for r in items:
            lines.append(f"#print axioms {r['declaration']}")
        af = audit_dir / f"{lane}__{mod}.lean"
        of = audit_dir / f"{lane}__{mod}.out"
        tf = audit_dir / f"{lane}__{mod}.time"
        af.write_text("\n".join(lines) + "\n")
        cmd = [
            "systemd-run", "--user", "--scope", "-q",
            "-p", f"MemoryHigh={args.mem_high}", "-p", f"MemoryMax={args.mem_max}", "-p", "MemorySwapMax=0",
            "/usr/bin/time", "-q", "-o", str(tf), "-f", "%x\t%e\t%M\t%W",
            "env", f"LEAN_PATH={lp}", str(lean_bin),
            "-j1", "-M7000", "-DElab.async=false", str(af),
        ]
        with of.open("w") as fh:
            res = subprocess.run(cmd, stdout=fh, stderr=subprocess.STDOUT)
        wall, rss, swaps = 0.0, 0, 0
        if tf.is_file():
            tl = tf.read_text().strip().splitlines()
            if tl:
                parts = tl[-1].split("\t")
                if len(parts) == 4:
                    wall, rss, swaps = float(parts[1]), int(parts[2]), int(parts[3])
        return lane, mod, res.returncode, wall, rss, swaps, of.read_text(errors="replace")

    results = {}
    with cf.ThreadPoolExecutor(max_workers=args.jobs) as pool:
        for lane, mod, rc, wall, rss, swaps, text in pool.map(audit_one, sorted(tasks)):
            results[(lane, mod)] = (rc, wall, rss, swaps, text)

    out_rows, passed, failed, skipped, max_rss, total_swaps = [], 0, 0, 0, 0, 0
    for lane, mod in sorted(tasks):
        rc, wall, rss, swaps, text = results[(lane, mod)]
        max_rss = max(max_rss, rss)
        total_swaps += swaps
        items = tasks[(lane, mod)]
        if rc == -2:
            for r in items:
                skipped += 1
                out_rows.append([lane, r["group"], r["module"], r["declaration"], r["axiom_profile"], "SKIPPED_NO_OLEAN", 0, ""])
            continue
        reported = {}
        for name, ax_str in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", text, re.S):
            reported[name] = {a.strip() for a in re.sub(r"\s+", " ", ax_str).split(",") if a.strip()}
        for name in re.findall(r"'([^']+)' does not depend on any axioms", text):
            reported[name] = set()
        for r in items:
            decl, prof = r["declaration"], r["axiom_profile"]
            if rc != 0:
                failed += 1
                out_rows.append([lane, r["group"], r["module"], decl, prof, f"FAIL_MOD_EXIT_{rc}", 0, ""])
                continue
            if decl not in reported:
                failed += 1
                out_rows.append([lane, r["group"], r["module"], decl, prof, "MISSING", 0, ""])
                continue
            deps = reported[decl]
            bad_forb = deps & FORBIDDEN
            bad_extra = deps - allow_map[prof]
            if bad_forb or bad_extra:
                failed += 1
                st = f"FAIL:{','.join(sorted(bad_forb | bad_extra))}"
            else:
                passed += 1
                st = "PASS"
            out_rows.append([lane, r["group"], r["module"], decl, prof, st, len(deps), ",".join(sorted(deps))])

    with args.out.open("w", newline="") as fh:
        w = csv.writer(fh, delimiter="\t", lineterminator="\n")
        w.writerow(["lane", "group", "module", "declaration", "axiom_profile", "status", "axiom_count", "axioms"])
        w.writerows(out_rows)
    print(f"AXIOMS AUDIT: pass={passed} fail={failed} skipped={skipped} total={len(out_rows)} max_rss_KiB={max_rss} swaps={total_swaps}")
    return 0 if failed == 0 and skipped == 0 else 1


if __name__ == "__main__":
    raise SystemExit(main())
