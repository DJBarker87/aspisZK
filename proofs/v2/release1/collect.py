#!/usr/bin/env python3
"""Collects the evidence of one replay: per-module receipts, totals, failures and the axioms union.

usage: collect.py WORK
Writes WORK/result/{runs-release1.tsv, totals.tsv, failures.txt, axioms-union.tsv, summary.txt} and exits
non-zero when a module failed, a forbidden axiom or an 'uses sorry' warning occurs, or an audit table
differs from the committed one."""
import csv, os, re, sys
from collections import defaultdict
from pathlib import Path

work = Path(sys.argv[1]).resolve()
v2 = Path(os.environ["V2"]).resolve()
res = work / "result"
res.mkdir(exist_ok=True)

rows, failures = [], []
seen = set()
for t in sorted(work.rglob("*.time")):
    rel = t.relative_to(work)
    parts = rel.parts
    if "logs" not in parts:
        continue
    i = parts.index("logs")
    pkg = "/".join(parts[:i])
    if (pkg, str(t)) in seen:
        continue
    seen.add((pkg, str(t)))
    cols = t.read_text().strip().split("\t")
    if len(cols) != 6:
        failures.append(f"{rel}: unreadable receipt {cols!r}")
        continue
    mod, rc, wall, rss, swap, sha = cols
    rows.append((pkg, mod, int(rc), float(wall), int(rss), int(swap), sha))
    log = t.with_suffix(".log")
    text = log.read_text(errors="ignore") if log.is_file() else ""
    if rc != "0":
        failures.append(f"{pkg}/{mod}: exit {rc}")
    if not log.is_file():
        failures.append(f"{pkg}/{mod}: no log")
    for pat in (r"declaration uses 'sorry'", r"declaration uses `sorry`", r": error:"):
        if re.search(pat, text):
            failures.append(f"{pkg}/{mod}: log matches {pat}")

with open(res / "runs-release1.tsv", "w") as f:
    f.write("package\tmodule\texit\twall_s\tpeak_rss_kib\tswap\tsource_sha256\n")
    for r in rows:
        f.write("\t".join(str(x) for x in r) + "\n")

per = defaultdict(lambda: [0, 0.0, 0, 0, 0])
for pkg, mod, rc, wall, rss, swap, sha in rows:
    p = per[pkg]
    p[0] += 1
    p[1] += wall
    p[2] = max(p[2], rss)
    p[3] += swap
    p[4] += rc != 0
with open(res / "totals.tsv", "w") as f:
    f.write("package\tmodules\tsum_wall_s\tmax_peak_rss_kib\tswaps\tnonzero_exit\n")
    for pkg in sorted(per):
        m, w, r, s, z = per[pkg]
        f.write(f"{pkg}\t{m}\t{w:.1f}\t{r}\t{s}\t{z}\n")
tot_mod = sum(p[0] for p in per.values())
tot_wall = sum(p[1] for p in per.values())
max_rss = max(p[2] for p in per.values()) if per else 0
tot_swap = sum(p[3] for p in per.values())

# expected PIN-5 base module count
base_mods = (work / "pin5_base/modules.txt").read_text().split()
base_done = {m for pkg, m, rc, *_ in rows if pkg == "pin5_base" and rc == 0}
if set(base_mods) != base_done:
    failures.append(f"pin5_base: {len(set(base_mods) - base_done)} modules without a successful receipt")


def table(path):
    out = {}
    with open(path) as f:
        for i, line in enumerate(f):
            if i == 0 and line.startswith("theorem"):
                continue
            n, _, a = line.rstrip("\n").partition("\t")
            out[n] = tuple(sorted(x.strip() for x in a.split(",") if x.strip()))
    return out


FORBIDDEN = {"sorryAx", "Lean.ofReduceBool", "Lean.trustCompiler"}
tables = [("run/axioms.tsv", "audit10 (AuditClientTen and the client chain)"),
          ("run/axioms-unify10.tsv", "AuditUnify10, AuditFresh10"),
          ("run/fix11/axioms-audit11.tsv", "AuditComplete11"),
          ("run/keys12/axioms-keys.tsv", "keysproof (key release)")]
ref = table(v2 / "auditfix/axioms-pin6.tsv")
new_rows, lines = {}, []
for rel, label in tables:
    p = work / rel
    if not p.is_file():
        failures.append(f"missing audit table {rel}")
        continue
    a = table(p)
    new_rows.update(a)
    bad = [n for n, v in a.items() if FORBIDDEN & set(v)]
    if bad:
        failures.append(f"forbidden axiom in {bad}")
    lines.append(f"{label}: {len(a)} declarations, names per declaration {sorted(set(len(v) for v in a.values()))}")
# the reference is auditfix/axioms-pin6.tsv: every row must be reproduced with the same axiom set
for n, v in ref.items():
    if n not in new_rows:
        failures.append(f"auditfix row not produced: {n}")
    elif new_rows[n] != v:
        failures.append(f"axiom set of {n} differs from auditfix/axioms-pin6.tsv: {sorted(set(new_rows[n]) ^ set(v))[:6]}")
union_ref = set().union(*ref.values())
union_new_ref = set().union(*(new_rows[n] for n in ref if n in new_rows)) if new_rows else set()
union_all = set().union(*new_rows.values()) if new_rows else set()
with open(res / "axioms-union.tsv", "w") as f:
    for ax in sorted(union_all):
        f.write(ax + "\n")
baseline = {l.strip() for l in (v2 / 'release1/results/axioms-union.tsv').read_text().split() if l.strip()}
if union_all - baseline:
    failures.append(f"axiom names outside the RELEASE1 baseline (89): {sorted(union_all - baseline)}")
lines.append(f"RELEASE1 baseline union {len(baseline)} names; PIN-6 union {len(union_all)}; not in baseline {len(union_all - baseline)}; dropped {len(baseline - union_all)}")
if union_new_ref != union_ref:
    failures.append(f"union over the auditfix rows differs: {sorted(union_new_ref ^ union_ref)[:10]}")
lines.append(f"auditfix reference: {len(ref)} rows reproduced {sum(n in new_rows and new_rows[n]==v for n,v in ref.items())}; union over them {len(union_new_ref)} names (reference {len(union_ref)}); union over all {len(new_rows)} audited declarations {len(union_all)} names")
extra = sorted(set(new_rows) - set(ref))
lines.append(f"audited declarations not in auditfix/axioms-pin6.tsv: {len(extra)}")

# documented V2-PIN-6 sizes (69/85/86/26/19; PIN-5: 74/88/89/26/19) where the headline still exists under the same name
doc = {"V2.Funds11.v2_theoremA5_pin5": 69, "V2.Funds11.v2_theoremB6_pin5": 69,
       "V2.Funds12.v2_theoremA5_pin5": 69, "V2.Funds12.v2_theoremA5_pin5_call": 69,
       "V2.Funds12.v2_theoremB6_pin5": 69, "V2.Funds12.v2_theoremB6_pin5_level": 69,
       "V2.Compose.v2_composed_security_pin5": 85,
       "V2.ClientProof.RealWallet10.v2_composed_security_real_wallet": 86,
       "V2.ClientProof.RealWallet10.real_wallet_privacy10": 26,
       "V2.ClientProof.SatisfierSpend10.v2_composed_security_real_wallet_serial": 86,
       "V2.ClientProof.SatisfierSpend10.spend_security": 86,
       "V2.ClientProof.SpendLinked10.link_record": 69,
       "V2.ClientProof.SpendLinked10.spend_security_linked": 86,
       "V2.ClientProof.RealWallet9.v2_composed_security_real_wallet": 86,
       "V2.ClientProof.RealWallet9.real_wallet_privacy_with_discrepancy": 26,
       "V2.Coupling.Fifteen.Arith.discrepancy_eq_zero": 19,
       "V2.Complete.fresh_driver_noPublication_bound": 19}
for n, k in doc.items():
    if n in new_rows and len(new_rows[n]) != k:
        failures.append(f"UNIFY10 headline {n}: {len(new_rows[n])} names, documented {k}")
lines.append(f"V2-PIN-6 documented sizes 69/85/86/26/19: {sum(n in new_rows for n in doc)} of {len(doc)} headlines present, mismatches reported above")

# forbidden axioms anywhere in the module logs (printed axiom lists)
hits = 0
for lg in work.rglob("*.log"):
    if "logs" not in lg.parts:
        continue
    try:
        text = lg.read_text(errors="ignore")
    except OSError:
        continue
    if re.search(r"sorryAx|Lean\.ofReduceBool|Lean\.trustCompiler", text):
        hits += 1
        failures.append(f"forbidden axiom name in {lg.relative_to(work)}")

steps = work / "steps.tsv"
step_text = steps.read_text() if steps.is_file() else ""
(res / "failures.txt").write_text("\n".join(failures) + ("\n" if failures else ""))
summary = [
    f"modules compiled (receipts): {tot_mod}",
    f"sum of per-module wall seconds: {tot_wall:.0f}",
    f"max per-module peak RSS (KiB): {max_rss}",
    f"swaps: {tot_swap}",
    f"failures: {len(failures)}",
    *lines,
    f"union of axioms over all audit tables: {len(union_all)} names",
    "steps:", step_text,
]
(res / "summary.txt").write_text("\n".join(summary) + "\n")
print("\n".join(summary))
sys.exit(1 if failures else 0)
