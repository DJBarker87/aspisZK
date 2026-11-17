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
def sem09Physical : Bytes := []
theorem sem09Physical_length : sem09Physical.length = 0 := by
  simp only [sem09Physical, List.length_append, List.length_nil]
theorem sem09Physical_read : slice proofBytes 130 0 = sem09Physical := by
  rfl
theorem sem09HeaderPart0 : slice proofBytes 125 5 = octets [0,0,0,0,0] := by
  rw [← slice_slice proofBytes 48 1024 77 5 (by omega), segmentRead002]
  simp only [slice, segment002, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem sem09Header_read : slice proofBytes 125 5 = header 9 := by
  rw [sem09HeaderPart0]
  all_goals rfl
def sem09Logical : Bytes := header 9 ++ sem09Physical
#print axioms sem09Physical_read
end AspisRefine.Pinned
