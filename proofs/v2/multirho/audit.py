"""Validate the single-file receipts and every explicit declaration in the audit."""
import csv
import hashlib
import re
from pathlib import Path

src = Path("src")
standard = {"propext", "Classical.choice", "Quot.sound"}
externs = {
    "Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter",
    "core.array.iter.IntoIter",
    "core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next",
}
names = set()
with Path("runs.tsv").open() as stream:
    rows = list(csv.DictReader(stream, delimiter="\t"))
assert len(rows) == 13
for row in rows:
    file = src / Path(row["target"]).name
    assert hashlib.sha256(file.read_bytes()).hexdigest() == row["sha256"]
    assert row["exit"] == row["swaps"] == "0"
    assert 0 < int(row["peak_rss_KiB"]) < 8 * 2**20
    assert float(row["wall_s"]) > 0
    text = file.read_text()
    assert not re.search(r"\b(sorry|admit|axiom|native_decide)\b", text)
    names.update(re.findall(r"^(?:theorem|def|structure|abbrev) (\w+)", text, re.M))

log = Path("logs/AuditMultiRho.log").read_text()
entries = {}
pattern = r"'V2\.MultiRho\.(\w+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)"
for name, raw in re.findall(pattern, log):
    deps = {word.strip() for word in raw.split(",") if word.strip()}
    assert deps <= standard | externs, (name, deps)
    entries[name] = deps
assert names == entries.keys(), names ^ entries.keys()
with Path("axioms.tsv").open("w") as stream:
    print("declaration", "standard", "imported_externs", sep="\t", file=stream)
    for name, deps in sorted(entries.items()):
        print("V2.MultiRho." + name, ",".join(sorted(deps & standard)),
              ",".join(sorted(deps & externs)) or "-", sep="\t", file=stream)
print(len(entries), "declarations,", sum(bool(d & externs) for d in entries.values()), "using externs")
