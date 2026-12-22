"""Recreate the source closure for the read-only verifier cache, without objects."""
from graphlib import TopologicalSorter
from pathlib import Path
import hashlib
import re
import sys

refine = Path(sys.argv[1])
base = Path(sys.argv[2])
out = Path(sys.argv[3])
out.mkdir()
src = out / "src"
src.mkdir()
for folder in ("AspisV2", "AspisV2Prover"):
    (src / folder).mkdir()
    (src / folder / "Funs.lean").write_bytes((base / folder / "Funs.lean").read_bytes())

# These are the three source shims used for the PIN-5 refinement replay.
shims = {"OnlineRoots": "RecordedRoots", "OnlineSlices": "SuppliedRequest",
         "OnlineReports": "ExactOpenings"}
manifest = Path(__file__).with_name("refine9.sha256")
rows = [line.split() for line in manifest.read_text().splitlines()]
names = {f[:-5].replace("/", ".") for _, f in rows}
graph = TopologicalSorter()
for digest, rel in rows:
    name = rel[:-5].replace("/", ".")
    if name in shims:
        data = f"import {shims[name]}\n".encode()
    else:
        origin = base if name == "fwd8.TraceFromClean" else refine
        data = (origin / rel).read_bytes()
    if hashlib.sha256(data).hexdigest() != digest:
        raise ValueError(rel)
    file = src / rel
    file.parent.mkdir(exist_ok=True, parents=True)
    file.write_bytes(data)
    imports = re.findall(r"^(?:public )?import ([\w.]+)", data.decode(), re.M)
    graph.add(name, *(m for m in imports if m in names))
order = [m.replace(".", "/") for m in graph.static_order()]
(out / "order").write_text("\n".join(order) + "\n")
