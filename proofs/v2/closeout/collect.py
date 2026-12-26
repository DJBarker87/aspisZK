"""Collect the single-file checks and the Driver audit from REDO6."""
import hashlib
import re
import sys
from pathlib import Path

if not __debug__:
    raise SystemExit("Run without Python optimisation")

work, replay, out = map(Path, sys.argv[1:])
out.mkdir(exist_ok=True)
modules = """Bounds Retry6 AspisV2Wrap4/TypesExternal AspisV2Wrap4/Types
AspisV2Wrap4/FunsExternal AspisV2Wrap4/Funs Wrap4Predicate Wrap4Step4
Rel2RelBrowserV4 Wrap4Audit Wrap4Witness Wrap4WitnessAudit Browser6 Redirect6 Pool6""".split()
rows = ["module\texit\twall_s\tpeak_rss_kib\tswap\tsource_sha256"]
audit = {}
for m in ["Driver"] + modules:
    root = replay / "run/join10" if m == "Driver" else work
    source = (root / "src" / (m + ".lean")).read_bytes()
    stem = root / "logs" / Path(m).name
    log = stem.with_suffix(".log").read_text()
    if m != "Driver":
        row = stem.with_suffix(".time").read_text().strip().split("\t")
        assert len(row) == 6 and row[:2] == [m, "0"] and row[4] == "0", row
        assert row[5] == hashlib.sha256(source).hexdigest(), m
        row[0] = m.replace("/", ".")
        rows.append("\t".join(row))
    else:
        assert hashlib.sha256(source).hexdigest() == "97e395c1cc85b499db4f1be3c256bda519aae2431445e07a577c0b29920e205a"
    assert not re.search(r"sorryAx|uses .sorry.|Lean.ofReduceBool|Lean.trustCompiler|: error[:(]", log), m
    names = re.findall(r"^#print axioms (\S+)", source.decode(), re.M)
    outputs = re.findall(r"^'([^']+)' depends on axioms: \[([^\]]*)\]", log, re.M)
    assert len(names) == len(outputs), (m, len(names), len(outputs))
    for short, (name, raw) in zip(names, outputs):
        assert name == short or name.endswith("." + short), (short, name)
        axioms = sorted(item.strip() for item in raw.split(","))
        assert name not in audit, name
        audit[name] = (m, ", ".join(axioms))
(out / "SELECTION.tsv").write_text("\n".join(rows) + "\n")
(out / "HEADLINES.tsv").write_text("audit_module\ttheorem\taxioms\n" + "".join(
    f"{m}\t{name}\t{ax}\n" for name, (m, ax) in sorted(audit.items())))
