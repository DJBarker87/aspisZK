"""Verify generated Lean sources and export the focused build receipts in import order."""
from hashlib import sha256
from pathlib import Path
import re
import sys
from graphlib import TopologicalSorter

if len(sys.argv) != 5:
    sys.exit("Usage: receipts.py PRIVATE_SRC LOG_DIR REVISION OUTPUT_DIR")
src, logs, revision, out = Path(sys.argv[1]), Path(sys.argv[2]), sys.argv[3], Path(sys.argv[4])
if not re.fullmatch('[a-f0-9]{40}', revision):
    sys.exit("Supply a full git revision")
modules = {f"{p.parent.name}.{p.stem}": p for p in sorted(src.glob("*/*.lean"))
           if p.parent.name in ("AspisV2Pool", "funds2", "funds3", "funds4", "funds5")}
graph = TopologicalSorter()
for name, path in modules.items():
    imports = re.findall(r"^(?:public )?import ((?:AspisV2Pool|funds[2-5])\.[\w.]+)",
                         path.read_text(), re.MULTILINE)
    graph.add(name, *imports)
stats = ["target\texit_status\twall_sec\tpeak_rss_kib\tswaps\tsource_sha256\trevision"]
audit = []
for name in graph.static_order():
    lines = (logs / f"{name}.log").read_text().splitlines()
    tag, target, status, seconds, rss, swaps, digest = lines[-1].split("\t")
    if (tag, target, status, swaps) != ("STATS", name, "0", "0"):
        sys.exit(f"Failed target {name}")
    if digest != sha256(modules[name].read_bytes()).hexdigest():
        sys.exit(f"Source mismatch in {name}")
    stats.append("\t".join([target, status, seconds, rss, swaps, digest, revision]))
    body = [line for line in lines[:-1] if not line.startswith('Running as unit:')]
    if any(re.search(r"warning:|error:|sorryAx|/|@", line) for line in body):
        sys.exit(f"Inspect diagnostics for {name}")
    if name.startswith("funds5.") and not any("axioms" in line for line in body):
        sys.exit(f"No audit in {name}")
    if body:
        audit.extend([f"=== {name} ===", *body])
out.mkdir(exist_ok=True, parents=True)
(out / "runs.tsv").write_text("\n".join(stats) + "\n")
(out / "axioms.txt").write_text("\n".join(audit) + "\n")
