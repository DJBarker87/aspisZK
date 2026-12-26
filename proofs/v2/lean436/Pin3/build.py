"""Run from the generated tree, passing the path of lean436/Priv/check_priv.sh."""
import concurrent.futures as cf
from pathlib import Path
import os
import re
import subprocess
import sys

subprocess.run(["sha256sum", "--quiet", "-c", "sources.sha256"], check=True)
if any(Path("lib").rglob("*.olean")) or any(Path("logs").glob("*.ok")):
    sys.exit("Choose an empty object and log directory for the single-file replay")
# Every project module in the closure is built here.
os.environ.pop("LEAN436_LIB", None)
Path("lakefile.toml").write_text('name = "priv436"\n')
deps = {}
for line in Path("sources.sha256").read_text().splitlines():
    _, path = line.split()
    name = path[4:-5]
    deps[name] = [d.replace(".","/") for d in re.findall(r"^import ([.\w]+)", Path(path).read_text(), re.M)]
for name, imports in deps.items():
    for dep in imports:
        if dep not in deps and not dep.startswith("Mathlib/"):
            sys.exit(f"Missing source {dep} for {name}")
pending = dict.fromkeys(deps)
done = set()
bad = set()
active = {}
def run(name):
    return subprocess.call(["bash",sys.argv[1],name])
with cf.ThreadPoolExecutor(max_workers=3) as pool:
    while pending or active:
        for name in list(pending):
            if len(active) == 3:
                break
            if all(d not in deps or d in done for d in deps[name]):
                active[pool.submit(run,name)] = name
                del pending[name]
        if not active:
            break
        for task in cf.wait(active,return_when=cf.FIRST_COMPLETED).done:
            (bad if task.result() else done).add(active.pop(task))
print("passed",len(done),"failed",sorted(bad),"pending",len(pending))
sys.exit(bool(bad or pending))
