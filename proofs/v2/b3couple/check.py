"""Check changed targets and their dependants, one scope per file.

Use a fresh build directory for a different Lean toolchain or dependency cache.
Pass a final target such as Couple/Order to stop after that file.
"""
import argparse
from hashlib import sha256
from pathlib import Path
import re
import subprocess

cli = argparse.ArgumentParser(description=__doc__)
cli.add_argument("target", nargs="?")
cli.add_argument("--audit", action="store_true", help="Require existing results for every target")
args = cli.parse_args()
rows = [line.split() for line in Path("sources.sha256").read_text().splitlines()]
if args.target and args.target not in [path[4:-5] for _, path in rows]:
    cli.error("Unknown target")
seen = set()
for sha, path in rows:
    key = path[4:-5]
    name = key.replace("/", ".")
    src = Path(path).read_bytes()
    if sha256(src).hexdigest() != sha or name in seen:
        raise ValueError(path)
    imports = set(re.findall(r"^import (Couple\.[\w.]+)", src.decode(), re.M))
    if not imports <= seen:
        raise ValueError((name, imports - seen))
    log = Path("logs", name + ".log")
    stamp = Path("logs", name + ".ok")
    inputs = sha + "".join(Path("logs", m + ".ok").read_text() for m in sorted(imports))
    digest = sha256(inputs.encode()).hexdigest()
    current = (stamp.exists() and stamp.read_text() == digest and
               Path("lib", key + ".olean").exists() and log.exists())
    if not current:
        if args.audit:
            raise ValueError("Missing or stale result for " + name)
        stamp.parent.mkdir(exist_ok=True)
        stamp.write_text("pending")
        subprocess.run(["bash", "one.sh", key], check=True)
        stamp.write_text(digest)
    seen.add(name)
    if key == args.target:
        break
print(len(seen), "targets current")
