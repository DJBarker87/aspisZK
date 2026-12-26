"""Validate focused runs separately from the unchanged pass-two receipts."""
from pathlib import Path
import sys
import evidence

history = """History HistoryLoop Erase Branches BranchBind RowCase Replay
RecordedCalls TraceRules""".split() + [f"Observe{i}" for i in range(1,49)] + [
    "Trailing", "VerifierHistory"]
extra = {"alloc.collections.TryReserveError", "alloc.vec.Vec.try_reserve_exact",
         "alloc.vec.Vec.as_slice", "core.mem.drop", "core.array.Array.map",
         "core.slice.Slice.as_chunks", "core.option.Option.Insts.CoreCmpPartialEqOption.eq"}

if __name__ == '__main__':
    root = Path(sys.argv[1])
    evidence.external.update(extra)
    evidence.collect(root, history, 'history', set(evidence.targets))
