"""Collect portable timing receipts without paths, hostnames or compiler logs."""
import argparse
from pathlib import Path

parser = argparse.ArgumentParser()
parser.add_argument("workspace", type=Path)
parser.add_argument("target", type=Path)
parser.add_argument("withdrawal_revision")
parser.add_argument("lean_revision")
args = parser.parse_args()
rows = ["revision\tstep\ttarget\texit\twall_s\tpeak_rss_kib\tswaps"]

def collect(subdir, revision, targets):
    for name in targets.split():
        data = (args.workspace / subdir / (name + ".time")).read_text().strip()
        code, wall, rss, swaps = data.split("\t")
        if code != "0" or swaps != "0" or float(wall) < 0 or int(rss) >= 8 * 1024 * 1024:
            raise ValueError((name, data))
        rows.append(f"{revision}\t{subdir}\t{name}\t{data}")

collect("first", "7c52699e4c4", "charon")
collect("first", "7c52699e4c4", "aeneas")
collect("first", "494779e9bae", "inventory")
collect("replay", "494779e9bae", "versions charon inventory aeneas")
collect("parity", "494779e9bae", "tests build reference ranges")
collect("differential", args.withdrawal_revision,
        "build-folded witness-folded build-candidate witness-candidate")
collect("compiled", "494779e9bae", "TypesExternal Types FunsExternal Funs")
collect("compiled", args.lean_revision, "Smoke Joint")
args.target.write_text("\n".join(rows) + "\n")
