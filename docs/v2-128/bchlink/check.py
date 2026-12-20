"""Run inside a fresh build directory on the Linux build host."""
import csv
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

here = Path(__file__).resolve().parent
v2 = here.parent
work = Path.cwd()
aeneas = Path(os.environ["AENEAS_LEAN"]).resolve()
forward = Path(os.environ["FORWARD"]).resolve()
cost = Path(os.environ["COST"]).resolve()
cost2 = Path(os.environ["COST2"]).resolve()
os.environ["PATH"] = os.environ["LEAN_BIN_DIR"] + ":" + os.environ["PATH"]
src, lib, logs = (work / p for p in ("src", "lib", "logs"))
for folder in (src, lib, logs):
    folder.mkdir(exist_ok=True)


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def revision(folder):
    return subprocess.check_output(["git", "-C", folder, "rev-parse", "HEAD"], text=True).strip()


require(revision(aeneas) == "0d21a9ec7bbbb110110cacc14464a47fd71c8705", "Aeneas revision")
packages = aeneas / ".lake/packages"
require(revision(packages / "mathlib") == "9d581dfff2e41de989072ea63abf3daf69311520", "Mathlib revision")
require(sha(aeneas / ".lake/build/lib/lean/Aeneas.olean") ==
        "1847435c5582d59ef9c0b26977f454e2902e610ed359e6a5bce2361e2c6dd608", "Aeneas object")
for name, digest in [
    ("Funs", "d43f85478bf9f5113279e685e4131e36f02e221edf18d4c9af527fb8538deff1"),
    ("FunsExternal", "85c5228cd0f162fb8d6776dfd987ba3da97436faf6a0a536e7dfa7dce01f2633"),
]:
    require(sha(forward / f"src/AspisV2/{name}.lean") == digest, name)
caches = {"FORWARD": forward, "COST": cost, "COST2": cost2}
with (here / "cache.tsv").open() as handle:
    for row in csv.DictReader(handle, delimiter="\t"):
        root = caches[row["workspace"]]
        rel = Path(row["target"])
        require(sha(root / "src" / rel) == row["source_sha256"], f"changed source {rel}")
        obj = (root / "lib" / rel).with_suffix(".olean")
        require(sha(obj) == row["olean_sha256"], f"changed cache {rel}")
        for base in (forward, cost, cost2):
            if (base / "lib" / rel.with_suffix(".olean")).exists():
                require(base == root, f"shadowed cache {rel}")
                break

scope = ["systemd-run", "--user", "--scope", "-q", "-p", "MemoryHigh=6G",
         "-p", "MemoryMax=8G", "-p", "MemorySwapMax=0"]
version = subprocess.check_output(scope + ["lean", "--version"], text=True)
require("b35cb10cf2ced51a2fd1880cfdbf75c71ab7a35a" in version, version)
(work / "lakefile.toml").write_text('name = "bchlink"\n')
paths = [lib, forward / "lib", cost / "lib", cost2 / "lib", aeneas / ".lake/build/lib/lean"]
paths.extend(p / ".lake/build/lib/lean" for p in sorted(packages.iterdir()))
os.environ["LEAN_PATH"] = os.pathsep.join(map(str, paths))
roots = [here / "vendor", here, v2 / "lean-arklib", v2 / "refine"]
seen = set()


def build(target):
    if target in seen:
        return
    seen.add(target)
    rel = Path(target.replace(".", "/") + ".lean")
    prefix = rel.parts[0]
    if prefix not in ("ArkLib", "CompPoly", "BCH", "BCHLink", "rev"):
        return
    source = next(p / rel for p in roots if (p / rel).is_file())
    text = re.sub(r"/-.*?-/|--[^\n]*", "", source.read_text(), flags=re.S)
    for dep in re.findall(r"^(?:(?:public|meta|private) +)*import\s+([\w.]+)", text, re.M):
        build(dep)
    dest = src / rel
    obj = (lib / rel).with_suffix(".olean")
    dest.parent.mkdir(parents=True, exist_ok=True)
    obj.parent.mkdir(parents=True, exist_ok=True)
    run = logs / (target + ".tsv")
    log = logs / (target + ".log")
    if obj.exists():
        require(dest.is_file() and sha(source) == sha(dest), f"changed input {rel}")
        row = run.read_text().strip().split("\t")
        require(row[:2] == [str(rel), "0"] and row[-1] == sha(dest) and log.exists(),
                f"invalid receipt {rel}")
        return
    shutil.copyfile(source, dest)
    flags = ["-DautoImplicit=false"] if prefix == "ArkLib" else []
    cmd = scope + ["/usr/bin/time", "-q", "-o", run, "-f",
                   f"{rel}\t%x\t%e\t%M\t%W\t{sha(dest)}",
                   "lake", "env", "lean", "-j1", "-M7000", "-DElab.async=false",
                   *flags, "-R", "src", "-o", obj, dest.relative_to(work)]
    with log.open("w") as out:
        result = subprocess.run(cmd, stdout=out, stderr=subprocess.STDOUT)
    print(run.read_text().strip(), flush=True)
    require(result.returncode == 0 and not re.search(r"sorryAx|uses .sorry.|: error", log.read_text()),
            log.read_text())


targets = sys.argv[1:] or ["BCHLink.Audit"]
for target in targets:
    build(target)

if "BCHLink.Audit" in targets:
    statements = work / "statements"
    rows = ["original\tbch_sha256\tremaining_type_sha256"]
    used_files = sorted(statements.glob("*.used"))
    require(len(used_files) == 36, "incomplete audit")
    for used in used_files:
        before, after = used.with_suffix(".before"), used.with_suffix(".after")
        subprocess.run(["diff", "-u", statements / "BCH.proved", used], check=True)
        subprocess.run(["diff", "-u", before, after], check=True)
        rows.append(f"{used.stem}\t{sha(used)}\t{sha(after)}")
    (work / "statements.tsv").write_text("\n".join(rows) + "\n")
    runs = ["target\texit\twall_s\tpeak_rss_KiB\tswaps\tsource_sha256"]
    axioms = ["target\tdeclaration\taxioms"]
    standard = {"propext", "Classical.choice", "Quot.sound"}
    external = {"solana_hash.Hash", "solana_sha256_hasher.hashv", "solana_hash.Hash.to_bytes",
                "alloc.collections.TryReserveError", "alloc.vec.Vec.try_reserve_exact"}
    for receipt in sorted(logs.glob("*.tsv")):
        row = receipt.read_text().strip()
        path, status, _, _, swaps, digest = row.split("\t")
        require(status == "0" and swaps == "0" and sha(src / path) == digest, path)
        runs.append(row)
        text = receipt.with_suffix(".log").read_text()
        require("sorryAx" not in text, path)
        for name, values in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", text):
            deps = {a.strip() for a in values.split(",")}
            allowed = standard.copy()
            if path.startswith("rev/") or (name.startswith("V2.Refine.Fwd8.") and
                                             "failure_bound" in name):
                allowed.update(external)
            require(deps <= allowed, f"unexpected axioms for {name}: {deps - allowed}")
            axioms.append(f"{path}\t{name}\t{','.join(sorted(deps))}")
    require(len(runs) == 202, "incomplete build")
    names = {row.split("\t")[1] for row in axioms}
    require(all(f.stem + "_proved" in names for f in used_files), "missing axiom report")
    require({"V2.Sound.bch25_theorem_4_6_proved", "V2.Sound.Geom.v2_proximity",
             "V2.Sound.Geom.v2_node_bounds"} <= names, "missing proximity audit")
    (work / "runs.tsv").write_text("\n".join(runs) + "\n")
    (work / "axioms.tsv").write_text("\n".join(axioms) + "\n")
