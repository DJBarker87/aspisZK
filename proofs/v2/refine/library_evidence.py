"""Check the separate run with five implemented standard library operations."""
from pathlib import Path
import sys
import evidence
from history_evidence import history, extra

reused = set(evidence.targets[:7])
library = ["AspisV2/FunsExternal", "AspisV2/Funs"] + """
Base Fast Inverse Five Fits Product Multiply Sums Word
Basis Decode Pair Encode Tables Frobenius Norm QuinticInverse Hash
Nodes Parent Sibling Path CheckedNodes Header Transcript Reader Frontier
Double DoubleRead Drive Sweep Iteration Level Swap Traversal Routes
PaddingWord Padding PaddingPair Order Top Root Verdict PairVerdict SingleVerdict
LeafBytes Carry SamplerRows SampleMod SampleRead Ordinary Reduction Square CircleDraw
Retry RetryLoop Outside Draws Counters Absorb27 Simul
LibraryLaws LibraryUse""".split()
library += [name for name in history if name != "Trailing"]
library += """TaggedShape TaggedParse TaggedFrame TaggedHash TagCalls RowTail RowRead
RowOffset BadWord FieldRead WideScan WideGuard TailWords RowAgreement TaggedStep
ExactChunks DecodeBody DecodeLoop DecodeData Reserve DecodeSlice DecodeVerdict
LastRecord LibraryAudit PackedGuard PackedRead PackedLoops PartialChunks ChunkWords
ScanParts ScanCanonical ScanOffsets OpeningArea OpeningScan ProofScan HeaderShape
ParseShape WireFormat VerifierFormat FreshAnswers ScanAudit
PrepBuild PrepDot PrepMultiply DecicScalars PrepHorner KeySwap KeyInsert KeyPasses
KeyPacking KeyRows FoldedRows Leaves OpeningRead FreshLeaves DuplicateLeaves
BufferSpan BufferWalk BufferPrefix BufferReady PreparationAudit
Query Scan Boundary Words Blocks Queries Line Packed LineScan
Missing Layer LevelData LevelLog Layers Merge OpeningLog ThreeTrees
Binding Enforced SlotLayout SlotFinish OpeningReports MergeSuccess MergedOpenings OpeningAudit""".split()

if __name__ == '__main__':
    root = Path(sys.argv[1])
    from check_histories import check
    check(root / 'src')
    evidence.external.update(extra)
    evidence.external = {dep for dep in evidence.external
                         if not dep.startswith(('core.option.', 'Slice.Insts.'))}
    evidence.collect(root, library, 'library', reused)
