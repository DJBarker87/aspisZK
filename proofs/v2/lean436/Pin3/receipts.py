"""Audit single-file compiler receipts from the generated working directory."""
from pathlib import Path
import hashlib
import re
import subprocess
import sys


def demand(condition, description):
    if not condition:
        raise ValueError(description)


revision = sys.argv[1]
demand(re.fullmatch("[0-9a-f]{40}", revision), revision)
manifest = Path("sources.sha256")
subprocess.run(["sha256sum", "--quiet", "-c", manifest], check=True)
runs = ["target\texit\twall_s\tpeak_rss_kib\tswaps\tsha256\trevision"]
axioms = ["target\tdeclaration\taxioms"]
allowed = {"propext", "Classical.choice", "Quot.sound"}
seen = {}
for source in manifest.read_text().splitlines():
    sha, file = source.split()
    target = Path(file).relative_to("src")
    name = str(target.with_suffix("")).replace("/", ".")
    obj = Path("lib") / target.with_suffix(".olean")
    t = obj.stat().st_mtime_ns
    text = Path(file).read_text()
    for dep in re.findall(r"^import ([.\w]+)", text, re.M):
        if not dep.startswith("Mathlib."):
            demand(dep in seen and seen[dep] <= t, (name,dep))
    seen[name] = t
    base = Path("logs") / name
    demand(Path(str(base)+".ok").read_text().strip() == sha, name)
    line = Path(str(base)+".time").read_text().strip()
    module, status, elapsed, rss, swap, digest = line.split()
    demand(module == str(target) and digest == sha and status == swap == "0", line)
    demand(float(elapsed) > 0 and 0 < int(rss) < 8*1024**2, line)
    runs.append(line+"\t"+revision)
    log = Path(str(base)+".log").read_text()
    demand(not re.search(r"sorryAx|uses .sorry.|: error", log), name)
    count = 0
    for match in re.finditer(r"^'([^']+(?:'[^ ]*)?)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$", log, re.M):
        decl, deps = match.groups()
        demand(not deps or set(deps.split(", ")) <= allowed, match.group())
        count += 1
        axioms.append(f"{target}\t{decl}\t{deps or 'none'}")
    demand(count == log.count("depends on axioms:") + log.count("does not depend on any axioms"), name)
    demand(count or name in {"Compat.PMFUniform","Priv.P9.Projection"}, name)
for decl in ("V2.ZK.uniformOfFintype_apply", "V2.ZK.Concrete.Dependence.secondZero",
             "V2.ZK.Pin3.failure", "V2.ZK.Pin3.exactCampaign", "V2.ZK.Pin3.surviving"):
    demand(any(line.split("\t")[1] == decl for line in axioms), decl)
Path("runs.tsv").write_text("\n".join(runs)+"\n")
Path("axioms.tsv").write_text("\n".join(axioms)+"\n")
print(len(runs)-1, "files,", len(axioms)-1, "axiom reports, manifest SHA-256",
      hashlib.sha256(manifest.read_bytes()).hexdigest())
