"""Check the source hash, resource receipt and printed assumptions of each target."""
from hashlib import sha256
from pathlib import Path
import re
from deps import chunks, closure, prior

base = {"propext", "Classical.choice", "Quot.sound"}
pinned = next(set(r.split("\t")[2].split(",")) for r in Path("prior.tsv").read_text().splitlines()
              if "\tV2.Prover12.real_issuance\t" in r)
hashes = {"Segment14", "Compression13", "Tail14"} | set(chunks)
required = set(closure("Withdrawal14", "Tail14"))
assert hashes | set(prior) <= required
assert sum(int(r.split()[1]) for r in Path("chunks.tsv").read_text().splitlines()) == 22222
runs = ["module\texit\twall_s\trss_kib\tswap\tsource_sha256"]
reports = ["module\tdeclaration\taxioms"]
stopped = [runs[0]]
done = set()


def qualify(name):
    return "alloc.vec." + name if name.startswith("Vec.") else name


for f in sorted(Path("logs").rglob("*.time")):
    if not f.stat().st_size:
        continue
    row = f.read_text().splitlines()[-1]
    name, status, wall, rss, swap, sha = row.split()
    if name not in required:
        continue
    if status != "0":
        if int(status) >= 124:
            stopped.append(row)
        continue
    src = Path("src", name + ".lean").read_bytes()
    assert name not in done and sha256(src).hexdigest() == sha == chunks.get(name, prior.get(name, sha)), name
    assert f == Path("logs", name + "." + sha + ".time")
    assert int(rss) > 0 and int(swap) == 0 and 0 < float(wall) <= int(f.with_suffix(".limit").read_text()), name
    log = f.with_suffix(".log").read_text()
    assert not re.search("sorryAx|uses .sorry.|: error|Lean.ofReduceBool|Lean.trustCompiler", log)
    done.add(name)
    runs.append(row)
    if name in prior:
        continue
    results = re.findall(r"'([^'\n]+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", log)
    assert len(results) == src.count(b"#print axioms"), (name, len(results))
    if not results:
        assert name in {"Digests14", "Early14", "Mix14"}, name
    for decl, deps in results:
        axes = sorted(x.strip() for x in deps.split(",") if x.strip())
        allowed = base if name in hashes or name.startswith("Digest14_") else pinned
        extra = set(map(qualify, axes)) - allowed
        assert not extra, (decl, extra)
        reports.append("\t".join([name, decl, ",".join(axes) or "[]"]))

assert not required - done, required - done
for f, lines in [("runs14.tsv", runs), ("axioms14.tsv", reports), ("stopped14.tsv", stopped)]:
    Path(f).write_text("\n".join(lines) + "\n")
    print(f, len(lines)-1)
