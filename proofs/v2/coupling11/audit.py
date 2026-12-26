"""Check source identities, focused runs and axiom dependencies."""
from hashlib import sha256
from pathlib import Path
import re

if not __debug__:
    raise RuntimeError("Run with assertions enabled")
here = Path(__file__).resolve().parent
recorded = here / "runs.tsv"
expected = {row.split()[0]:row.split()[-1] for row in
            recorded.read_text().splitlines()[1:]} if recorded.exists() else {}
runs = ["target\texit\twall_s\tpeak_rss_kib\tswaps\tsource_sha256"]
reports = ["target\tdeclaration\tdependencies"]
for root in map(Path, ("build/prior", "build/nine", "build/work", "eleven")):
    for p in (root, root / "src", root / "logs", root / "lib"):
        assert p.is_dir() and not p.is_symlink()
    names = {p.stem for p in (root / "lib").glob("*.olean")}
    assert names == {p.stem for p in (root / "logs").glob("*.time")}
    if root.name == "eleven":
        assert names == {p.stem for p in (root / "src").glob("*.lean")}
    for name in sorted(names):
        target = root.name + "/" + name
        obj, src = root / "lib" / (name + ".olean"), root / "src" / (name + ".lean")
        assert obj.is_file() and not obj.is_symlink() and obj.stat().st_size
        row = (root / "logs" / (name + ".time")).read_text().strip()
        tag, code, wall, rss, swap, key = row.split("\t")
        assert (tag, code, swap, key) == (name, "0", "0", sha256(src.read_bytes()).hexdigest()), target
        assert float(wall) > 0 and 0 < int(rss) < 8 * 1024**2
        if expected:
            assert expected[target] == key, target
        runs.append(target + row[len(name):])
        log = (root / "logs" / (name + ".log")).read_text()
        assert not re.search(r"sorryAx|uses .sorry.|: error|ofReduceBool|trustCompiler", log), target
        rows = re.findall(r"^'([^\n]+?)' depends on axioms: \[([^\]]*)\]", log, re.M)
        assert rows and len(rows) == len(re.findall(r"^#print axioms ", src.read_text(), re.M)), target
        for decl, deps in rows:
            reports.append(f"{target}\t{decl}\t{' '.join(deps.split())}")
if expected:
    assert len(expected) == len(runs) - 1
for name, lines in (("runs", runs), ("axioms", reports)):
    output = ("\n".join(lines) + "\n").encode()
    if name == "axioms" and (here / "axioms.tsv").exists():
        assert output == (here / "axioms.tsv").read_bytes()
    Path(name + ".tsv").write_bytes(output)
    print(name, len(lines) - 1, sha256(output).hexdigest())
