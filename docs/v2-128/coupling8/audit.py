"""Verify the staged sources, successful target receipts and axiom reports."""
import hashlib
import re
from pathlib import Path

here = Path(__file__).resolve().parent
targets = {p.stem for p in Path("lib").glob("*.olean")}
local = {p.stem for p in here.glob("*.lean")}
prior = {line.split()[0]: line.split()[-1]
         for line in (here.parent / "coupling7/runs.tsv").read_text().splitlines()[1:]}
prior["Source7"] = prior.pop("ComposeCoupled")
pinned = {Path(f).stem: h for h, f in (line.split() for line in
          (here.parent / "prover-refine5/compiled.sha256").read_text().splitlines())}
imports = set("Checkpoints6 CopyHelperRefine5 ErrorSurface5 AttemptRefine5 Prover4Base "
              "PublicBytesRefine MerkleTreeRefine CircleOrderAndSimd FastDomainRefine".split())
generated = set("Loop8 Both8 Weights8 Basis8 Hints8 Claims8 Codec8".split())
assert targets == local | prior.keys() | imports | generated
recorded = here / "runs.tsv"
expected = {line.split()[0]: line.split()[-1] for line in
            recorded.read_text().splitlines()[1:]} if recorded.exists() else {}
if expected:
    assert targets == expected.keys()
assert targets == {p.stem for p in Path("logs").glob("*.time")}
assert not Path("lib").is_symlink()
runs = ["target\texit\twall_s\tpeak_rss_kib\tswaps\tsource_sha256"]
reports = ["target\tdeclaration\tdependencies"]
for name in sorted(targets):
    src = Path("src", name + ".lean")
    obj = Path("lib", name + ".olean")
    assert obj.is_file() and not obj.is_symlink() and obj.stat().st_size
    if name in local:
        assert src.read_bytes() == (here / src.name).read_bytes()
    row = Path("logs", name + ".time").read_text().strip()
    tag, code, wall, rss, swap, digest = row.split("\t")
    assert (tag, code, swap) == (name, "0", "0")
    assert digest == hashlib.sha256(src.read_bytes()).hexdigest()
    assert float(wall) > 0 and 0 < int(rss) < 8 * 1024**2
    if name in prior:
        assert digest == prior[name], name
    if name in imports:
        assert digest == pinned[name], name
    if expected:
        assert digest == expected[name], name
    runs.append(row)
    log = Path("logs", name + ".log").read_text()
    assert not re.search(r"sorryAx|uses .sorry.|: error|ofReduceBool|trustCompiler", log)
    rows = re.findall(r"^'([^\n]+?)' depends on axioms: \[([^\]]*)\]", log, re.M)
    # The unmodified Checkpoints6 definitions are audited by CheckAudit8.
    assert rows or name == "Checkpoints6", name
    if name in local:
        count = len(re.findall(r"^#print axioms ", src.read_text(), re.M))
        assert count == len(rows), name
    for decl, deps in rows:
        reports.append(f"{name}\t{decl}\t{' '.join(deps.split())}")
for name, lines in (("runs", runs), ("axioms", reports)):
    data = ("\n".join(lines) + "\n").encode()
    Path(name + ".tsv").write_bytes(data)
    print(name, len(lines) - 1, hashlib.sha256(data).hexdigest())
