#!/usr/bin/env python3
"""Phase 1 of the clean pin3 replay: the part of a provisional selection that the privacy repair cannot touch.

usage: phase1_selection.py <SELECTION.provisional.tsv> <redo plan.json> <repo> <out.tsv>
Removes every module of the redo plan's rerun set and every transitive dependant. The remaining rows are compiled
from source in the clean directory first. Phase 2 (extend_replay_pin3.py) adds the rest, and re-checks that every
module already compiled has the same source hash in the final selection and that all its dependencies do too.
"""
import csv, collections, json, pathlib, re, sys
sys.path.insert(0, str(pathlib.Path(__file__).parent))
from stage_replay_pin3 import IMPORT_RE, git_cat_batch, strip_comments

sel, plan, repo, out = sys.argv[1:5]
lines = [l for l in pathlib.Path(sel).read_text().splitlines() if not l.startswith("#")]
rows = list(csv.DictReader(lines, delimiter="\t"))
blobs = git_cat_batch(repo, [f"{r['commit']}:{r['path']}" for r in rows])
names = {r["module"] for r in rows}
rev = collections.defaultdict(list)
for r in rows:
    text = strip_comments(blobs[f"{r['commit']}:{r['path']}"].decode("utf-8", errors="replace"))
    for d in set(IMPORT_RE.findall(text)):
        if d in names:
            rev[d].append(r["module"])
rerun = set(json.loads(pathlib.Path(plan).read_text())["rebuild_order"])
# fund modules of the rerun set have their own repaired sources in the selection
cut = {r["module"] for r in rows if r["module"] in rerun and not r["lane"].startswith("fund")}
q = collections.deque(cut)
while q:
    for y in rev[q.popleft()]:
        if y not in cut:
            cut.add(y); q.append(y)
keep = [r for r in rows if r["module"] not in cut]
with open(out, "w", newline="") as f:
    f.write("# PROVISIONAL PHASE 1 of the clean replay: modules outside the privacy repair and its dependants\n")
    w = csv.DictWriter(f, fieldnames=list(rows[0]), delimiter="\t", lineterminator="\n"); w.writeheader(); w.writerows(keep)
print(f"selection {len(rows)} | held back {len(cut)} | phase 1 {len(keep)}")
print("by lane, held back:", collections.Counter(r["lane"] for r in rows if r["module"] in cut).most_common(8))
