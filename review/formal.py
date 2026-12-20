"""Inspect selected imports, or run Lean with an explicit local base library."""
import csv
import graphlib
import hashlib
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

sys.path.insert(0, "build/proofs/frozen-pin/replay")
from stage_replay_pin3 import EXTRA_FLAGS, IMPORT_RE, LIB_ROOTS, strip_comments


def graph(rows, roots):
    deps = {}
    todo = list(roots)
    while todo:
        name = todo.pop()
        if name in deps:
            continue
        text = Path(rows[name]["source_path"]).read_text()
        imports = set(IMPORT_RE.findall(strip_comments(text)))
        unknown = {m for m in imports - rows.keys() if m.split(".")[0] not in LIB_ROOTS}
        if unknown:
            sys.exit(f"FAIL unresolved imports in {name}: {unknown}")
        deps[name] = imports & rows.keys()
        todo.extend(deps[name])
    return list(graphlib.TopologicalSorter(deps).static_order())


def run(selection, targets, args):
    selections = selection if isinstance(selection, (list, tuple)) else [selection]
    rows = {}
    for sel in selections:
        with sel.open() as f:
            for r in csv.DictReader(f, delimiter="\t"):
                if r["module"] in rows:
                    sys.exit(f"FAIL duplicate module across selections: {r['module']}")
                rows[r["module"]] = r
    order = graph(rows, rows if args.rebuild else targets)
    print(f"PASS import scan of {len(order):,} project modules, including {', '.join(targets)}", flush=True)
    if args.sources:
        return
    base = os.environ.get("ASPIS_BASE_PATH")
    if not base or not all(Path(p).is_absolute() and Path(p).is_dir() for p in base.split(":")):
        sys.exit("Set ASPIS_BASE_PATH to the absolute Lean library directories in review/README.md")
    root = (args.rebuild or args.cached).resolve()
    lean = shutil.which("lean")
    if not lean or "version 4.36.0-rc2" not in subprocess.check_output([lean, "--version"], text=True):
        sys.exit("Use the Lean version in build/base/PINS.tsv")
    env = dict(os.environ, LEAN_PATH=f"{root}:{base}")
    if not shutil.which("systemd-run"):
        sys.exit("Use a Linux build host with user scopes")
    command = ["systemd-run", "--user", "--scope", "--quiet", "-p", "MemoryHigh=6G",
               "-p", "MemoryMax=8G", "-p", "MemorySwapMax=0", "timeout", "600",
               "/usr/bin/time", "-v", lean, "-j1", "-M7000", "-DElab.async=false"]
    if args.rebuild:
        if root.exists() or shutil.disk_usage(root.parent).free < 80 * 2**30:
            sys.exit("Choose a new directory with at least 80 GiB free")
        root.mkdir()
        with (root / "replay.log").open("w") as log:
            print(subprocess.check_output(["git", "rev-parse", "HEAD"], text=True), file=log)
            for i, module in enumerate(order):
                name = module.replace(".", "/")
                source = root / (name + ".lean")
                source.parent.mkdir(exist_ok=True, parents=True)
                shutil.copyfile(rows[module]["source_path"], source)
                if hashlib.sha256(source.read_bytes()).hexdigest() != rows[module]["sha256"]:
                    sys.exit(f"Source changed for {module}")
                print(i + 1, module, rows[module]["sha256"], file=log, flush=True)
                subprocess.run(command + EXTRA_FLAGS.get(module, []) +
                               [f"--root={root}", "-o", str(source.with_suffix(".olean")), str(source)],
                               stdout=log, stderr=subprocess.STDOUT, env=env, check=True)
        print("PASS fresh project compilation against existing base libraries")
    else:
        print("Using existing objects. Source provenance depends on the supplied cache.")
    with tempfile.TemporaryDirectory() as tmp:
        for mod, names in targets.items():
            if not (root / (mod.replace(".", "/") + ".olean")).is_file():
                sys.exit("Missing object for " + mod)
            audit = Path(tmp) / "Audit.lean"
            audit.write_text(f"import {mod}\n" + "".join(
                f"#check @{name}\n#print axioms {name}\n" for name in names))
            result = subprocess.run(command + [str(audit)], env=env, text=True,
                                    stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            print(result.stdout, flush=True)
            if result.returncode or "sorryAx" in result.stdout:
                sys.exit("FAIL Lean audit for " + mod)
