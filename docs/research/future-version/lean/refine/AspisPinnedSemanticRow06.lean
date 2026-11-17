import AspisPinnedSegmentReads
import AspisHonestCompactRows
import AspisHonestEncodingCanonical
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option autoImplicit false
noncomputable section
namespace AspisRefine.Pinned
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft OraclePortFrozenOrder
open PinnedCertificates
attribute [local instance] Classical.propDecidable
open HonestCompactRows
def sem06Physical : Bytes := []
theorem sem06Physical_length : sem06Physical.length = 0 := by
  simp only [sem06Physical, List.length_append, List.length_nil]
theorem sem06Physical_read : slice proofBytes 115 0 = sem06Physical := by
  rfl
theorem sem06HeaderPart0 : slice proofBytes 110 5 = octets [0,0,0,0,0] := by
  rw [← slice_slice proofBytes 48 1024 62 5 (by omega), segmentRead002]
  simp only [slice, segment002, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem sem06Header_read : slice proofBytes 110 5 = header 6 := by
  rw [sem06HeaderPart0]
  all_goals rfl
def sem06Logical : Bytes := header 6 ++ sem06Physical
#print axioms sem06Physical_read
end AspisRefine.Pinned
