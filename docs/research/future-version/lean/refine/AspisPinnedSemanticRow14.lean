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
def sem14Part00 : Bytes := ([1782571314,573997052,373209414,628468459] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem sem14Part00_canonical : canonical sem14Part00 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem sem14Part00_length : sem14Part00.length = 16 := by
  simp only [sem14Part00, List.flatMap_cons, List.flatMap_nil, List.length_append, ExactLeafFieldCodec.encodeM31_length, List.length_nil]
theorem sem14Part00Part0 : slice proofBytes 155 16 = octets [50,225,63,106,252,127,54,34,70,185,62,22,235,170,117,37] := by
  rw [← slice_slice proofBytes 48 1024 107 16 (by omega), segmentRead002]
  simp only [slice, segment002, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem sem14Part00_read : slice proofBytes 155 16 = sem14Part00 := by
  rw [sem14Part00Part0]
  all_goals rfl
def sem14Physical : Bytes := sem14Part00 ++ []
theorem sem14Physical_length : sem14Physical.length = 16 := by
  simp only [sem14Physical, List.length_append, List.length_nil, sem14Part00_length]
theorem sem14Physical_canonical : canonical sem14Physical := by
  unfold sem14Physical
  apply HonestEncodingCanonical.append _ _ sem14Part00_canonical
  simp [canonical]
attribute [local irreducible] sem14Part00
theorem sem14Physical_read : slice proofBytes 155 16 = sem14Physical := by
  rw [sem14Part00_read]
  simp only [sem14Physical, List.append_nil, List.append_assoc]
theorem sem14HeaderPart0 : slice proofBytes 150 5 = octets [3,32,0,0,0] := by
  rw [← slice_slice proofBytes 48 1024 102 5 (by omega), segmentRead002]
  simp only [slice, segment002, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem sem14Header_read : slice proofBytes 150 5 = header 14 := by
  rw [sem14HeaderPart0]
  all_goals rfl
def sem14Logical : Bytes := header 14 ++ expand 1 sem14Physical
#print axioms sem14Physical_read
end AspisRefine.Pinned
