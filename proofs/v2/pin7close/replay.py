"""Rebuild the frozen main selection from its staged sources and the PIN-7 delta."""
import argparse
import csv
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import time
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
from graphlib import TopologicalSorter

if not __debug__:
    sys.exit("Assertions required")
v = Path(__file__).resolve().parents[1]
ap = argparse.ArgumentParser()
ap.add_argument("main", type=Path, help="root of staged main sources")
ap.add_argument("browser", type=Path, help="closeout/stage.py output src")
ap.add_argument("joint", type=Path, help="pin21/joint.py output src")
ap.add_argument("out", type=Path)
ap.add_argument("--focus", action="store_true")
ap.add_argument("--resume", action="store_true")
ap.add_argument("--check", action="store_true")
ap.add_argument("--workers", type=int, choices=(1,2,3), default=2)
args = ap.parse_args()
out = args.out.resolve()
start = time.monotonic()


def rows(path):
    with path.open() as f:
        return list(csv.DictReader(f, delimiter="\t"))


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def rel(m):
    return m.replace(".", "/")


def checked(src, digest):
    assert sha(src) == digest, src
    return src


def inputs():
    orig = rows(v / "release1/results-pin6/runs-release1.tsv")
    assert len(orig) == 2788
    overlay = out / "overlay"
    if not args.resume:
        out.mkdir(parents=True)
        with (out / "overlay.sha256").open("w") as f:
            subprocess.run([sys.executable, "-B", v / "pin21/cone.py",
                            args.main / "run/main_cone10/src", args.joint, overlay],
                           stdout=f, check=True)
    assert (out / "overlay.sha256").read_bytes() == (v / "pin21/cone-output.sha256").read_bytes()
    for line in (v / "pin21/cone-output.sha256").read_text().splitlines():
        digest, path = line.split()
        checked(overlay / path, digest)
    for row in orig:
        p, m = row["package"], row["module"].replace("/", ".")
        path = rel(m) + ".lean"
        f = checked(args.main / p / "src" / path, row["source_sha256"])
        # The standalone base has its own external definitions.
        if p == "pin5_base" and m in {"AspisV2.Types", "AspisV2.Funs"}:
            f = overlay / path
        if p in {"run/ext10", "run/main_cone10"} and (overlay / path).is_file():
            f = overlay / path
        if p == "run/main_cone10" and m == "compose6.RegistryAuth":
            # PIN-7 wraps registry decoding in Result.map_err before checking
            # the stored-bump address, so expose Result.map_err in the first simp.
            text = f.read_text()
            old = "    try_branch_ok, br7, dr7, pRegistryProved, br8, dr8, pEntryProved, Aeneas.Std.uncurry,"
            assert text.count(old) == 1
            f = out / "RegistryAuth.lean"
            f.write_text(text.replace(old, "    core.result.Result.map_err, " + old.lstrip()))
        yield p, m, f
    for r in rows(v / "closeout/SELECTION.tsv"):
        m = r["module"]
        yield "closeout", m, checked(args.browser / (rel(m) + ".lean"), r["source_sha256"])
    for group in ("jointwit", "closeout7"):
        for f in sorted((overlay / group).glob("*.lean")):
            # The prover already exports Seeds7. Give the wallet module a
            # distinct name even when both are imported transitively.
            if group == "closeout7" and f.stem == "Compare7":
                text = f.read_text()
                assert text.count("import Seeds7\n") == 1
                f = out / "Compare7.lean"
                f.write_text(text.replace("import Seeds7\n", "import WalletSeeds7\n"))
            yield group, "WalletSeeds7" if f.stem == "Seeds7" else f.stem, f
    yield "pin21", "Vault7", overlay / "Vault7.lean"


sources = {}
packages = {}
for p, m, src in inputs():
    node = (p == "pin5_base", m)
    assert node not in sources, node
    sources[node] = src
    packages[node] = p
assert len(sources) == 2829
# Resolve duplicate names in the standalone base and joint translation separately.
deps = {}
for (base, m), src in sources.items():
    names = re.findall(r"^(?:public\s+)?import\s+([\w.']+)", src.read_text(), re.M)
    deps[base, m] = {(base, n) if (base, n) in sources else (True, n)
                     for n in names if (base, n) in sources or (True, n) in sources}
order = list(TopologicalSorter(deps).static_order())
selected = set()
if args.focus:
    for n in reversed(order):
        if n in selected or packages[n] in {"jointwit", "closeout7"}:
            selected.add(n)
            selected.update(deps[n])
else:
    selected.update(order)
print("selected", len(selected), "of", len(order), flush=True)

# Lean resolves a dotted name under the first directory for its namespace.
# Keep each split namespace in one package, with separate base and joint roots.
def package(n):
    base, m = n
    if base:
        return out / "pin5_base"
    if "." in m:
        return out / "namespaces" / m.split(".")[0]
    return out / packages[n]


roots = sorted({package(n) for n in selected})
for root in roots:
    for d in (root, root / "lib", root / "logs", root / "src"):
        assert not d.is_symlink()
        d.mkdir(parents=True, exist_ok=True)
    (root / "lakefile.toml").write_text('name = "closure"\n')
    if not args.resume and root.name in ("fwd8", "iff", "main_cone10", "b3replay", "pin5_base"):
        shutil.copytree(v / "b3replay/chain-fixtures", root / "b3replay/chain-fixtures")
digests = {}
done = set()
with (out / "selection.tsv").open("w") as table:
    for n in order:
        if n not in selected:
            continue
        p, m = packages[n], n[1]
        root = package(n)
        path = rel(m)
        src = root / "src" / (path + ".lean")
        src.parent.mkdir(exist_ok=True, parents=True)
        shutil.copyfile(sources[n], src)
        for binfile in sources[n].parent.glob("*.bin"):
            shutil.copyfile(binfile, src.parent / binfile.name)
        digests[n] = sha(src)
        print(p, m, digests[n], root.relative_to(out), sep="\t", file=table)
        receipt = root / "logs" / (path + ".time")
        obj = root / "lib" / (path + ".olean")
        for f in (receipt, obj):
            assert not f.is_symlink() and not f.parent.is_symlink()
            f.parent.mkdir(exist_ok=True, parents=True)
        if args.resume and receipt.exists() and obj.exists() and deps[n] <= done:
            cols = receipt.read_text().split()
            if len(cols) == 6 and cols[:2] == [m, "0"] and cols[-1] == digests[n]:
                done.add(n)
if args.check:
    sys.exit(0)
aeneas = Path(os.environ["AENEAS_LEAN"])
tail = [Path(os.environ["BCHLINK_LIB"]), aeneas / ".lake/build/lib/lean",
        *sorted(aeneas.glob(".lake/packages/*/.lake/build/lib/lean"))]
base_lib = out / "pin5_base/lib"
imports = [r / "lib" for r in roots if r / "lib" != base_lib]
scope = ["systemd-run", "--user", "--scope", "-q", "-p", "MemoryHigh=6G",
         "-p", "MemoryMax=8G", "-p", "MemorySwapMax=0"]


def compile_one(n):
    base, m = n
    root = package(n)
    path = rel(m)
    lp = ([] if base else imports) + [base_lib] + tail
    log = root / "logs" / (path + ".log")
    with log.open("wb") as f:
        result = subprocess.run(scope + ["/usr/bin/time", "-o", "logs/" + path + ".time",
            "-f", m + "\t%x\t%e\t%M\t%W\t" + digests[n], "env",
            "LEAN_PATH=" + ":".join(map(str, lp)), "lake", "env", "lean", "-j1", "-M7000",
            "-DElab.async=false", "-R", "src", "-o", "lib/" + path + ".olean",
            "src/" + path + ".lean"], cwd=root, stdout=f, stderr=subprocess.STDOUT)
    text = log.read_text(errors="replace")
    if result.returncode or re.search(r"sorryAx|uses 'sorry'|: error:|Lean.ofReduceBool|Lean.trustCompiler", text):
        print("FAIL", packages[n], m, result.returncode, text[:1600], flush=True)
        return False
    return True


pending = selected - done
running = {}
failed = set()
priority = {}
for n in reversed(order):
    priority[n] = max(priority.get(n, 0), int(n[1] == "funds11.OrderedHistory") * 10000)
    for d in deps[n]:
        priority[d] = max(priority.get(d, 0), priority[n] + 1)
with ThreadPoolExecutor(args.workers) as pool:
    while pending or running:
        ready = sorted((n for n in pending if deps[n] <= done), key=lambda n: (-priority[n], n))
        for n in ready[:args.workers-len(running)]:
            pending.remove(n)
            running[pool.submit(compile_one, n)] = n
        if not running:
            break
        completed, _ = wait(running, timeout=600, return_when=FIRST_COMPLETED)
        if not completed:
            sys.exit("Review required after ten minutes without a completed file")
        for f in completed:
            n = running.pop(f)
            if f.result():
                done.add(n)
                print(len(done), round(time.monotonic()-start, 2), packages[n], n[1], flush=True)
            else:
                failed.add(n)
print("completed", len(done), "failed", sorted(failed), "blocked", len(pending), flush=True)
sys.exit(int(done != selected))
