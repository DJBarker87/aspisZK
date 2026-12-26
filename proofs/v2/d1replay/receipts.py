"""Collect checked build-host compile stats and axiom audits for d1replay."""

from __future__ import annotations

import argparse
import hashlib
import re
from decimal import Decimal
from pathlib import Path

HERE = Path(__file__).resolve().parent
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}

TARGETS = [
    "Geometry", "Bytes", "Field", "LastWeight", "Terminal",
    "ReplayCore", "DecodeCore", "RecordCore", "TerminalEval", "Public",
    "TProof", "TFramesA", "TFramesB", "TOpenData0", "TOpenData1",
    "WProof", "WFramesA", "WFramesB", "WOpenData0", "WOpenData1",
    "TransData", "Merkle0", "Merkle1", "Merkle2", "Merkle3", "Trace",
    "TRecord", "WRecord", "RouteAll", "TCoins", "WCoins",
    "TGeom", "WGeom",
    "TMerkle", "TArea", "TOpen0", "TOpen1", "TOpen2", "TSemantic", "TFinal", "TAccept",
    "WMerkle", "WArea", "WOpen0", "WOpen1", "WOpen2", "WSemantic", "WFinal", "WAccept",
    "LinkedReplay",
]

REQUIRED_AUDITS = [
    ("d1replay.TAccept", "V2Model.D1Replay.tAccepts"),
    ("d1replay.WAccept", "V2Model.D1Replay.wAccepts"),
    ("d1replay.LinkedReplay", "V2Model.D1Replay.acceptedPair"),
    ("d1replay.LinkedReplay", "V2Model.D1Replay.linkedChainFacts"),
    ("d1replay.LinkedReplay", "V2Model.D1Replay.mkWitness"),
    ("d1replay.LinkedReplay", "V2Model.D1Replay.secureD1Linked"),
]


def summarise(logdir: Path, revision: str, strict_hash: bool = False) -> None:
    checks = ["module\texit\twall_seconds\tpeak_rss_KiB\tswaps\tsha256\tlocal_match\taudits"]
    audits = ["module\tdeclaration\taxioms"]
    wall, rss, swaps = Decimal(0), 0, 0
    for name in TARGETS:
        mod = f"d1replay.{name}"
        log_path = logdir / f"{mod}.log"
        log = log_path.read_text()
        stats = re.findall(r"^STATS\t(.*)$", log, re.M)
        if len(stats) != 1 or "sorryAx" in log or "error:" in log:
            raise ValueError(f"Bad log for {mod}")
        s_name, status, sec, peak, count, digest = stats[0].split("\t")
        if (s_name, status) != (mod, "0"):
            raise ValueError(f"Failed target {stats[0]}")
        local_sha = hashlib.sha256((HERE / f"{name}.lean").read_bytes()).hexdigest()
        match = "yes" if digest == local_sha else "no"
        if strict_hash and match != "yes":
            raise ValueError(f"Hash mismatch for {mod}: log={digest} local={local_sha}")
        wall += Decimal(sec)
        rss = max(rss, int(peak))
        swaps += int(count)
        found = re.findall(
            r"^'([^'\n]*(?:'[^'\n]*)*)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$",
            log,
            re.M,
        )
        if len(found) != log.count("depends on axioms:") + log.count("does not depend on any axioms"):
            raise ValueError(f"Incomplete axiom parse in {mod}")
        for decl, names in found:
            vals = [s.strip() for s in names.split(",") if s.strip()]
            if set(vals) - ALLOWED:
                raise ValueError(f"Disallowed axioms in {mod}.{decl}: {vals}")
            audits.append("\t".join((mod, decl, ",".join(vals) or "none")))
        checks.append("\t".join((mod, status, sec, peak, count, digest, match, str(len(found)))))

    audit_set = {(row.split("\t")[0], row.split("\t")[1]) for row in audits[1:]}
    for req in REQUIRED_AUDITS:
        if req not in audit_set:
            raise ValueError(f"Missing required audit: {req}")

    (HERE / "checks.tsv").write_text("\n".join(checks) + "\n")
    (HERE / "axioms.tsv").write_text("\n".join(audits) + "\n")
    summary = "\n".join([
        f"source {revision}",
        f"targets {len(checks) - 1}",
        f"audits {len(audits) - 1}",
        f"sum_wall_seconds {wall}",
        f"peak_rss_KiB {rss}",
        f"swaps {swaps}",
        f"sha256 {hashlib.sha256((HERE / 'checks.tsv').read_bytes()).hexdigest()}  checks.tsv",
        f"sha256 {hashlib.sha256((HERE / 'axioms.tsv').read_bytes()).hexdigest()}  axioms.tsv",
    ]) + "\n"
    (HERE / "results.txt").write_text(summary)
    print(summary, end="")


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("logs", type=Path)
    ap.add_argument("revision")
    ap.add_argument("--strict-hash", action="store_true")
    args = ap.parse_args()
    summarise(args.logs, args.revision, args.strict_hash)
