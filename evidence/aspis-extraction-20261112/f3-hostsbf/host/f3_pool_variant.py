#!/usr/bin/env python3
"""Lane F3: a Pool ELF variant against the unmodified head Pool, from one f3_pool_sbf run whose "deployed" slot is the
head Pool (6302e355) and whose third slot (written "frozen" by the harness) is the variant.

Per scenario: the record counts of the run's instrumented ELF; head and variant at the raised limit (error, compute)
and at 1,400,000 (error); whether the variant decides exactly as the head (transaction error, Pool end line, calls)
and, when both succeed, leaves every instruction account byte-identical (lamports, owner, data length, data SHA-256).

usage: f3_pool_variant.py <runs.json> <variant label> <out.tsv>   (exit 1 if any decision or state differs)
"""
import json
import sys

runs_path, label, out = sys.argv[1:4]
d = json.load(open(runs_path))
rows = ["scenario\tids\tF3N_instrumented\tF3P_instrumented\thead_error\thead_cu\thead_at_1400000\t%s_error\t%s_cu\t%s_at_1400000\tsame_decision\tsame_post_state" % (label, label, label)]
bad = 0
for r in d["runs"]:
    dep, var = r["deployed"], r["frozen"]
    d14, v14 = r["deployed_at_1400000"], r["frozen_at_1400000"]
    same_decision = dep["error"] == var["error"] and dep["pool_end"] == var["pool_end"] and dep["cpis"] == var["cpis"]
    same_post = dep["post"] == var["post"]
    if not (same_decision and same_post):
        bad += 1
    rc = r["records"] or {}
    rows.append("\t".join(str(x) for x in [r["name"], "Aspis" if r["name"].startswith("aspis") else "PIN2", rc.get("F3N", 0), rc.get("F3P", 0), dep["error"] or "ok", dep["transaction_cu"], d14["error"] or "ok", var["error"] or "ok", var["transaction_cu"], v14["error"] or "ok", same_decision, same_post]))
open(out, "w").write("\n".join(rows) + "\n")
print("\n".join(rows))
print("variant ELF", d["frozen_pool_elf_sha256"], "head ELF", d["deployed_pool_elf_sha256"], "instrumented", d["f3_pool_elf_sha256"])
print("differing scenarios:", bad)
sys.exit(1 if bad else 0)
