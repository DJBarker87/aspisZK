import AspisPinnedSemanticParse
import AspisPinnedMergedCertificates
import AspisPinnedRecordedAnswers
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
open HonestCompactRows OraclePortBatchDraft
attribute [local irreducible] semanticRows proofBytes SemanticRecordCodec.decodeState
theorem committed0Part0 : slice proofBytes 16 32 = octets [185,210,125,129,181,153,51,10,82,104,65,66,196,66,172,239,11,5,207,47,21,237,156,189,233,99,239,96,253,195,250,251] := by
  rw [← slice_slice proofBytes 16 32 0 32 (by omega), segmentRead001]
  simp only [slice, segment001, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem committed0_read : slice proofBytes 16 32 = octets [185,210,125,129,181,153,51,10,82,104,65,66,196,66,172,239,11,5,207,47,21,237,156,189,233,99,239,96,253,195,250,251] := by
  rw [committed0Part0]
  all_goals rfl
theorem committed0_root : committedRoot pinnedParsed 0 = reply0464 := by
  change (SemanticRecordCodec.decodeState (slice proofBytes 16 32)).getD (fun _ => 0) = _
  rw [committed0_read, decode_word _ (by rfl)]
  rfl
theorem committed2Part0 : slice proofBytes 7751 32 = octets [187,93,190,244,79,27,222,234,110,47,124,152,176,53,211,3,235,169,162,94,170,24,181,178,45,75,243,251,163,229,24,194] := by
  rw [← slice_slice proofBytes 7216 1024 535 32 (by omega), segmentRead009]
  simp only [slice, segment009, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem committed2_read : slice proofBytes 7751 32 = octets [187,93,190,244,79,27,222,234,110,47,124,152,176,53,211,3,235,169,162,94,170,24,181,178,45,75,243,251,163,229,24,194] := by
  rw [committed2Part0]
  all_goals rfl
theorem committed2_root : committedRoot pinnedParsed 2 = reply1080 := by
  change (SemanticRecordCodec.decodeState (slice proofBytes 7751 32)).getD (fun _ => 0) = _
  rw [committed2_read, decode_word _ (by rfl)]
  rfl
theorem committed1_root : committedRoot pinnedParsed 1 = reply0793 := by
  change (SemanticRecordCodec.decodeState ((pinnedParsed.semantic[2]?.getD []).drop 5)).getD (fun _ => 0) = _
  rw [pinned_semantic_rows]
  change (SemanticRecordCodec.decodeState (sem02Logical.drop 5)).getD (fun _ => 0) = _
  have drop : sem02Logical.drop 5 = sem02Physical := by
    rw [sem02Logical, ← header_length 2, List.drop_left]
  rw [drop, decode_word _ sem02Physical_length]
  rfl
#print axioms committed0_root
#print axioms committed1_root
#print axioms committed2_root
end AspisRefine.Pinned
