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
def sem07Physical : Bytes := []
theorem sem07Physical_length : sem07Physical.length = 0 := by
  simp only [sem07Physical, List.length_append, List.length_nil]
theorem sem07Physical_read : slice proofBytes 120 0 = sem07Physical := by
  rfl
theorem sem07HeaderPart0 : slice proofBytes 115 5 = octets [0,0,0,0,0] := by
  rw [← slice_slice proofBytes 48 1024 67 5 (by omega), segmentRead002]
  simp only [slice, segment002, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem sem07Header_read : slice proofBytes 115 5 = header 7 := by
  rw [sem07HeaderPart0]
  all_goals rfl
def sem07Logical : Bytes := header 7 ++ sem07Physical
#print axioms sem07Physical_read
end AspisRefine.Pinned
