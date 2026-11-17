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
def sem02Part00 : Bytes := octets [107,89,76,24,186,198,156,47,16,46,181,8,77,176,232,40,219,76,189,70,83,165,33,238,179,38,15,94,46,254,199,112]
theorem sem02Part00_length : sem02Part00.length = 32 := by rfl
theorem sem02Part00Part0 : slice proofBytes 63 32 = octets [107,89,76,24,186,198,156,47,16,46,181,8,77,176,232,40,219,76,189,70,83,165,33,238,179,38,15,94,46,254,199,112] := by
  rw [← slice_slice proofBytes 48 1024 15 32 (by omega), segmentRead002]
  simp only [slice, segment002, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem sem02Part00_read : slice proofBytes 63 32 = sem02Part00 := by
  rw [sem02Part00Part0]
  all_goals rfl
def sem02Physical : Bytes := sem02Part00 ++ []
theorem sem02Physical_length : sem02Physical.length = 32 := by
  simp only [sem02Physical, List.length_append, List.length_nil, sem02Part00_length]
attribute [local irreducible] sem02Part00
theorem sem02Physical_read : slice proofBytes 63 32 = sem02Physical := by
  rw [sem02Part00_read]
  simp only [sem02Physical, List.append_nil, List.append_assoc]
theorem sem02HeaderPart0 : slice proofBytes 58 5 = octets [1,32,0,0,0] := by
  rw [← slice_slice proofBytes 48 1024 10 5 (by omega), segmentRead002]
  simp only [slice, segment002, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem sem02Header_read : slice proofBytes 58 5 = header 2 := by
  rw [sem02HeaderPart0]
  all_goals rfl
def sem02Logical : Bytes := header 2 ++ sem02Physical
#print axioms sem02Physical_read
end AspisRefine.Pinned
