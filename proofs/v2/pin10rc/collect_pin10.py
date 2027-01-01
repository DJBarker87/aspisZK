#!/usr/bin/env python3
"""Collect clean V2-PIN-10 replay receipts and verify all headline #print axioms against the 86-name baseline."""

from __future__ import annotations

import argparse
import csv
from hashlib import sha256
import os
from pathlib import Path
import re
import subprocess
import sys

if not __debug__:
    raise SystemExit("Enable Python assertions")

HERE = Path(__file__).resolve().parent
V2_DIR = HERE.parent


def parse_ax(values: str) -> frozenset[str]:
    return frozenset(a.strip() for a in values.split(",") if a.strip())


def load_table(path: Path) -> dict[str, frozenset[str]]:
    data: dict[str, frozenset[str]] = {}
    for row in csv.reader(path.open(), delimiter="\t"):
        if row[0] != "theorem":
            name, values = row[0], row[1]
            assert name not in data, name
            data[name] = parse_ax(values)
    return data


def extract_prints(log: Path) -> list[tuple[str, frozenset[str]]]:
    s = log.read_text(errors="replace")
    assert not re.search(r"sorryAx|uses 'sorry'|: error:|Lean\.ofReduceBool|Lean\.trustCompiler", s), log
    return [
        (name, parse_ax(ax))
        for name, ax in re.findall(
            r"^'([^'\n]+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",
            s,
            re.M,
        )
    ]


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("work", type=Path)
    ap.add_argument("--revision", required=True)
    args = ap.parse_args()
    work = args.work.resolve()
    assert re.fullmatch(r"[a-f0-9]{40}", args.revision)

    baseline = load_table(V2_DIR / "auditfix/axioms-pin6.tsv")
    allowed = frozenset().union(*baseline.values())
    assert len(allowed) == 86 and len(baseline) == 49

    # Note: axioms-pin9.tsv has columns theorem, axiom_count, axioms
    pin9_map: dict[str, frozenset[str]] = {}
    for row in csv.reader((V2_DIR / "replay/axioms-pin9.tsv").open(), delimiter="\t"):
        if row[0] != "theorem":
            pin9_map[row[0]] = parse_ax(row[2])

    selection = list(csv.reader((work / "selection.tsv").open(), delimiter="\t"))
    assert len({(p, m) for p, m, *_ in selection}) == len(selection)

    observed: dict[str, frozenset[str]] = {}
    receipts: list[list[str]] = []

    def collect_one(p: str, m: str, digest: str, root: Path) -> None:
        name = m.replace(".", "/")
        src = root / "src" / (name + ".lean")
        assert sha256(src.read_bytes()).hexdigest() == digest, (p, m)
        record = (root / "logs" / (name + ".time")).read_text().strip().split("\t")
        assert len(record) == 6 and record[0] == m and record[-1] == digest, record
        assert record[1] == record[4] == "0" and float(record[2]) > 0, record
        assert 0 < int(record[3]) < 8 * 1024**2, record
        assert (root / "lib" / (name + ".olean")).is_file(), (p, m)
        receipts.append([p, *record])
        entries = extract_prints(root / "logs" / (name + ".log"))
        is_audit = (
            p == "audit"
            or m in {"AuditClientTen", "AuditComplete11", "AuditUnify10", "AuditFresh10"}
            or p == "run/keys12"
        )
        if p == "audit":
            expected_count = len(re.findall(r"^#print axioms ", src.read_text(), re.M))
            assert len(entries) == expected_count, (m, len(entries), expected_count)
        for t, names in entries:
            if is_audit:
                assert names <= allowed, (t, sorted(names - allowed))
                if t in observed:
                    assert observed[t] == names, (t, observed[t] ^ names)
                else:
                    observed[t] = names

    for p, m, digest, directory in selection:
        collect_one(p, m, digest, work / directory)

    aeneas = Path(os.environ["AENEAS_LEAN"])
    bchlink = Path(os.environ["BCHLINK_LIB"])
    libs = [work / d / "lib" for d in sorted({r[3] for r in selection} - {"pin5_base"})]
    tail = [
        work / "pin5_base/lib",
        bchlink,
        aeneas / ".lake/build/lib/lean",
        *sorted(aeneas.glob(".lake/packages/*/.lake/build/lib/lean")),
    ]

    audit_files = [
        *sorted((V2_DIR / "pin7close/audit").glob("*.lean")),
        HERE / "AuditSolmath10.lean",
        HERE / "AuditPin10.lean",
    ]
    for src in audit_files:
        m = src.stem
        digest = sha256(src.read_bytes()).hexdigest()
        root = work / "audit" / m
        for d in ("src", "lib", "logs"):
            (root / d).mkdir(parents=True, exist_ok=True)
        (root / "lakefile.toml").write_text('name = "audit"\n')
        (root / "src" / src.name).write_bytes(src.read_bytes())
        lp = ([] if m == "AuditBase" else libs) + tail
        with (root / "logs" / (m + ".log")).open("wb") as log:
            subprocess.run(
                [
                    "systemd-run", "--user", "--scope", "-q",
                    "-p", "MemoryHigh=7G", "-p", "MemoryMax=8G", "-p", "MemorySwapMax=0",
                    "/usr/bin/time", "-o", f"logs/{m}.time",
                    "-f", m + "\t%x\t%e\t%M\t%W\t" + digest,
                    "env", "LEAN_PATH=" + ":".join(map(str, lp)),
                    "timeout", "900",
                    "lake", "env", "lean", "-j1", "-M7000",
                    "-DElab.async=false", "-R", "src",
                    "-o", f"lib/{m}.olean", f"src/{m}.lean",
                ],
                stdout=log,
                stderr=subprocess.STDOUT,
                cwd=root,
                check=True,
            )
        collect_one("audit", m, digest, root)

    all_used = frozenset().union(*observed.values())
    assert all_used <= allowed, sorted(all_used - allowed)

    # Compare every shared declaration against V2-PIN-9 axiom table
    diffs: list[str] = []
    for t, names in sorted(observed.items()):
        if t in pin9_map and pin9_map[t] != names:
            added = sorted(names - pin9_map[t])
            removed = sorted(pin9_map[t] - names)
            diffs.append(f"{t}\t+{added}\t-{removed}")

    ev = work / "evidence"
    ev.mkdir(exist_ok=True)
    with (ev / "runs-pin10.tsv").open("w") as fh:
        print("package\tmodule\texit\twall_s\tpeak_rss_kib\tswap\tsource_sha256", file=fh)
        for row in sorted(receipts):
            print(*row, sep="\t", file=fh)

    with (ev / "axioms-pin10.tsv").open("w") as fh:
        print("theorem\taxiom_count\taxioms", file=fh)
        for t, names in sorted(observed.items()):
            print(t, len(names), ", ".join(sorted(names)), sep="\t", file=fh)

    with (ev / "axioms-pin10-vs-pin9-diff.tsv").open("w") as fh:
        print("theorem\tadded_vs_pin9\tremoved_vs_pin9", file=fh)
        for line in diffs:
            print(line, file=fh)

    total_wall = sum(float(r[3]) for r in receipts)
    peak_row = max(receipts, key=lambda r: int(r[4]))
    max_swap = max(int(r[5]) for r in receipts)
    summary = (
        f"revision={args.revision}\n"
        f"modules_total={len(selection)}\n"
        f"audit_modules={len(audit_files)}\n"
        f"receipts_total={len(receipts)}\n"
        f"passed={len(receipts)}\n"
        f"failed=0\n"
        f"summed_wall_s={total_wall:.2f}\n"
        f"peak_rss_kib={peak_row[4]} ({peak_row[0]}:{peak_row[1]})\n"
        f"max_swap={max_swap}\n"
        f"audited_declarations={len(observed)}\n"
        f"baseline_axioms_used={len(all_used)}/{len(allowed)}\n"
        f"extra_axioms=0\n"
        f"pin9_shared_diffs={len(diffs)}\n"
        f"sorryAx=0\n"
        f"ofReduceBool=0\n"
        f"trustCompiler=0\n"
    )
    (ev / "SUMMARY-pin10.txt").write_text(summary)
    print(summary, end="")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
