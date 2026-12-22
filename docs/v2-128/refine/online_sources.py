"""Assemble additional proof modules over P10.Sequential in an isolated source tree."""
from pathlib import Path
import re
import sys

# The complete P10 imports already include the wire format, clock and reader.
# Use proof bodies from the existing passes. Leave the excerpt modules intact.
groups = [
    ("OnlineFrames", "AcceptedLog WeightRun Encode TreeSuffix", "RoundFrames ClaimsWords ClaimsBytes OrdinaryPosition RoundPositions FinalPositions"),
    ("OnlineWindows", "OnlineFrames", "PrepFrames ShortPosition RowSegments CoinRows StopRows"),
    ("OnlineSchedule", "OnlineWindows", "JoinedRows ScriptSlots ParseRows"),
    ("OnlineOrigins", "OnlineSchedule P10.Sequential", "OriginalProducer ProducerKeys FrameProducer"),
    ("OnlineRecord", "OnlineOrigins", "ClockState AdvanceClock ClockRows RecordedParse"),
    ("OnlineRoots", "OnlineRecord", "RootRecord RootFrame RecordedRoots"),
    ("OnlineLine", "OnlineFrames PoseidonArithmetic", "DenseFinish LineHalf LineCubic"),
    ("OnlineCanonical", "OnlineLine PrepHorner", "HornerReads ColumnsRun BatchCanonical PreparedCanonical"),
    ("OnlinePublic", "OnlineCanonical OnlineSchedule", "PublicLength PublicKey InitialRequest PrepPublic"),
    ("OnlineSlices", "OnlinePublic", "PublicSlices SliceWrites SliceInitial SuppliedRequest"),
    ("OnlineLeaves", "TreeSuffix Unroll", "LeafRuns SingleLeafStep PairLeafStep LeafPrefixRun ParentSuffix TreeRequests"),
    ("OnlineParents", "OnlineLeaves", "ParentTrace ParentSteps ParentSweep ParentLevel ParentLevels ParentTraversal ParentAgreement"),
    ("OnlineReports", "OnlineParents", "LeafState LeafTransition LeafInvariant LeafParents ExactReports ExactOpenings"),
]


def module(name, imports, sources):
    out = ["import " + dep for dep in imports.split()]
    for source in sources.split():
        body = Path(__file__).with_name(source + ".lean").read_text()
        if source == "PrepPublic":
            body = body[:body.index("def Parsed")] + "#print axioms prepared_public\nend\nend V2.Refine\n"
        if source == "SuppliedRequest":
            body = body[:body.index("theorem supplied_request")] + "#print axioms prepared_supplied\nend\nend V2.Refine\n"
        if source == "ParseRows":
            marker = "end V2.Sound.RO.Exchange"
            if marker in body:
                body = body[body.index("namespace V2.Refine", body.index(marker)):]
            else:
                body = body[body.rindex("namespace V2.Refine"):]
        else:
            body = body[body.index("namespace V2.Refine"):]
        body = re.sub(r"(?<![.\w])pieces\b", "Sequential.pieces", body)
        body = re.sub(r"(?<=[,\[])step(?=[,\]])", "Sequential.step", body)
        out.extend(["", "-- " + source + ".lean", body.rstrip()])
    return "\n".join(out) + "\n"


if __name__ == "__main__":
    dest = Path(sys.argv[1])
    dest.mkdir(parents=True, exist_ok=True)
    for group in groups:
        (dest / (group[0] + ".lean")).write_text(module(*group))
