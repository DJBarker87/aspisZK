"""Check source identities and retain the focused Lean receipts."""
from hashlib import sha256
from pathlib import Path
import os
import re

if not __debug__:
    raise RuntimeError("Run with assertions enabled")
here = Path(__file__).resolve().parent
v2 = here.parent
main, attempt, prior = (Path(os.environ[k]).resolve() for k in ("MAIN", "ATTEMPT", "PRIOR"))
current = Path.cwd()
assert len({main, attempt, prior, current}) == 4


def digest(src):
    return sha256(src.read_bytes()).hexdigest()


def hashes(file):
    return {line.split()[0]: line.split()[-1] for line in file.read_text().splitlines()[1:]}


pinned = {}
for manifest in ["port5b", "prover-refine5"]:
    for line in (v2 / manifest / "compiled.sha256").read_text().splitlines():
        expected, name = line.split()
        pinned[name] = expected
        assert digest(main / "src" / name) == expected, name

# Some overlay objects were built directly in MAIN. Contracts7 was updated
# since the first coupling receipts. Use its current checked-in source.
attempts = hashes(v2 / "coupling/runs.tsv")
attempts["Contracts7"] = digest(v2 / "prover7/Contracts7.lean")
for name, expected in attempts.items():
    root = attempt if (attempt / "lib" / (name + ".olean")).is_file() else main
    if root == main:
        expected = pinned.get(name + ".lean", expected)
    assert (root / "lib" / (name + ".olean")).stat().st_size
    assert digest(root / "src" / (name + ".lean")) == expected, name
for name in ["Frames", "Attempt", "Pointwise"]:
    assert (attempt / "lib" / (name + ".olean")).stat().st_size

base = hashes(v2 / "coupling8/runs.tsv")
base["Source8"] = base.pop("ComposeCoupled")
local = {f.stem for f in here.glob("*.lean")}
staged = set("Cut9 Words9 Encode8 Calls8 Schedule8 Events8".split())
recorded = hashes(here / "runs.tsv") if (here / "runs.tsv").exists() else {}
runs = ["target\texit\twall_s\tpeak_rss_kib\tswaps\tsource_sha256"]
reports = ["target\tdeclaration\tdependencies"]
for root, names in [(prior, set(base)), (current, local | staged)]:
    assert not (root / "lib").is_symlink()
    assert names == {p.stem for p in (root / "lib").glob("*.olean")}
    assert names == {p.stem for p in (root / "logs").glob("*.time")}
    for name in sorted(names):
        target = ("prior/" if root == prior else "") + name
        obj, src = root / "lib" / (name + ".olean"), root / "src" / (name + ".lean")
        assert obj.is_file() and not obj.is_symlink() and obj.stat().st_size
        row = (root / "logs" / (name + ".time")).read_text().strip()
        tag, code, wall, rss, swap, key = row.split("\t")
        assert (tag, code, swap, key) == (name, "0", "0", digest(src)), name
        assert float(wall) > 0 and 0 < int(rss) < 8 * 1024**2
        if root == prior:
            assert key == base[name], name
        elif name in local:
            assert key == digest(here / src.name), name
        if recorded:
            assert key == recorded[target], target
        runs.append(target + row[len(name):])
        log = (root / "logs" / (name + ".log")).read_text()
        assert not re.search(r"sorryAx|uses .sorry.|: error|ofReduceBool|trustCompiler", log), name
        rows = re.findall(r"^'([^\n]+?)' depends on axioms: \[([^\]]*)\]", log, re.M)
        assert rows or name == "Checkpoints6", name
        if root == current:
            assert len(rows) == len(re.findall(r"^#print axioms ", src.read_text(), re.M)), name
        for decl, deps in rows:
            reports.append(f"{target}\t{decl}\t{' '.join(deps.split())}")
if recorded:
    assert len(recorded) == len(runs) - 1
for name, lines in (("runs", runs), ("axioms", reports)):
    output = ("\n".join(lines) + "\n").encode()
    if name == "axioms" and (here / "axioms.tsv").exists():
        assert output == (here / "axioms.tsv").read_bytes()
    Path(name + ".tsv").write_bytes(output)
    print(name, len(lines) - 1, sha256(output).hexdigest())
