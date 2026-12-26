"""Check single-file receipts against the fifth-pass workspace and new sources."""
import csv
from hashlib import sha256
from pathlib import Path
import sys

import evidence

targets = """
ParentTrace ParentSteps ParentSweep ParentLevel ParentLevels ParentTraversal
ParentAgreement LeafState LeafTransition LeafInvariant LeafParents ExactReports
ExactOpenings HostOpenings ClockExcerpt OriginalProducer ProducerKeys FrameProducer
ClockState AdvanceClock ClockRows RecordedParse HostRecorded InternalSum
InternalCoefficients InternalLane InternalTail InternalLinear InternalRound DotPush
DotBound DotLoop ShortDot InternalConstants InternalWeights DoubleRound
AuxiliaryPack QuadRound DensePush DenseFour ResidualModel ResidualStep
ResidualLoop PoseidonPayment ScriptProducer ProbeRead RequestPrefix ProbePrefix
DrawWindow OpeningWindow HostWindow RootRecord RootFrame RecordedRoots
""".split()


def check_reused(root, here):
    reused = set()
    for table in ("runs.tsv", "std4-runs.tsv", "integrated-runs.tsv"):
        with (here / table).open() as f:
            for row in csv.DictReader(f, delimiter="\t"):
                name = row["target"][:-5]
                if table == "runs.tsv" and name not in evidence.targets[:7]:
                    continue
                digest = sha256((root / "src" / row["target"]).read_bytes()).hexdigest()
                if row["exit"] != "0" or digest != row["source_sha256"]:
                    raise ValueError(name)
                reused.add(name)
    return reused


if __name__ == "__main__":
    root = Path(sys.argv[1])
    here = Path(__file__).parent
    reused = check_reused(root, here)
    if len(targets) != len(set(targets)) or reused.intersection(targets):
        raise ValueError("Repeated target")
    for name in targets:
        src = name + ".lean"
        if (root / "src" / src).read_bytes() != (here / src).read_bytes():
            raise ValueError(src)
    evidence.external = {n for n in evidence.external if n.startswith("solana_")} | {
        "alloc.collections.TryReserveError", "alloc.vec.Vec.try_reserve_exact"}
    evidence.collect(root, targets, "acceptance", reused)
