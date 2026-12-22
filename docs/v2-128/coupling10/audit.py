"""Check source identities and retain the focused Lean receipts."""
from hashlib import sha256
from pathlib import Path
import re
from tempfile import TemporaryDirectory
import subprocess
import sys

if not __debug__:
    raise RuntimeError("Run with assertions enabled")
here = Path(__file__).resolve().parent
v2 = here.parent


def digest(src):
    return sha256(src.read_bytes()).hexdigest()


def hashes(file):
    return {line.split()[0]: line.split()[-1] for line in file.read_text().splitlines()[1:]}


base = hashes(v2 / "coupling9/runs.tsv")
expected = {p.stem: digest(p) for p in here.glob("*.lean")}
with TemporaryDirectory(dir=".") as d:
    (Path(d) / "src").mkdir()
    subprocess.run([sys.executable, "-B", here / "stage.py"], cwd=d, check=True)
    expected["Bits10"] = digest(Path(d) / "src/Bits10.lean")
recorded = hashes(here / "runs.tsv") if (here / "runs.tsv").exists() else {}
runs = ["target\texit\twall_s\tpeak_rss_kib\tswaps\tsource_sha256"]
reports = ["target\tdeclaration\tdependencies"]
for root in map(Path, ("prior", "nine", "work")):
    assert root.is_dir() and not root.is_symlink()
    for sub in ("src", "lib", "logs"):
        assert (root / sub).is_dir() and not (root / sub).is_symlink()
    names = {p.stem for p in (root / "lib").glob("*.olean")}
    if root.name == "work":
        assert names == set(expected)
    assert names == {p.stem for p in (root / "logs").glob("*.time")}
    for name in sorted(names):
        target = root.name + "/" + name
        obj, src = root / "lib" / (name + ".olean"), root / "src" / (name + ".lean")
        assert obj.is_file() and not obj.is_symlink() and obj.stat().st_size
        row = (root / "logs" / (name + ".time")).read_text().strip()
        tag, code, wall, rss, swap, key = row.split("\t")
        assert (tag, code, swap, key) == (name, "0", "0", digest(src)), name
        assert float(wall) > 0 and 0 < int(rss) < 8 * 1024**2
        if root.name == "work":
            assert key == expected[name], target
        else:
            ref = target if root.name == "prior" else ("ComposeCoupled" if name == "Composition9" else name)
            assert key == base[ref], target
        if recorded:
            assert key == recorded[target], target
        runs.append(target + row[len(name):])
        log = (root / "logs" / (name + ".log")).read_text()
        assert not re.search(r"sorryAx|uses .sorry.|: error|ofReduceBool|trustCompiler", log), name
        rows = re.findall(r"^'([^\n]+?)' depends on axioms: \[([^\]]*)\]", log, re.M)
        assert rows, name
        if root.name == "work":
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
