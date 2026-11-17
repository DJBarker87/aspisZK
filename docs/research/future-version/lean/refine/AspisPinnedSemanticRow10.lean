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
def sem10Physical : Bytes := []
theorem sem10Physical_length : sem10Physical.length = 0 := by
  simp only [sem10Physical, List.length_append, List.length_nil]
theorem sem10Physical_read : slice proofBytes 135 0 = sem10Physical := by
  rfl
theorem sem10HeaderPart0 : slice proofBytes 130 5 = octets [0,0,0,0,0] := by
  rw [← slice_slice proofBytes 48 1024 82 5 (by omega), segmentRead002]
  simp only [slice, segment002, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem sem10Header_read : slice proofBytes 130 5 = header 10 := by
  rw [sem10HeaderPart0]
  all_goals rfl
def sem10Logical : Bytes := header 10 ++ sem10Physical
#print axioms sem10Physical_read
end AspisRefine.Pinned
