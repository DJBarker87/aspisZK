import AspisPinnedSegmentReads
import AspisPinnedTree1Data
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
theorem leaf1_16PayloadPart0 : slice proofBytes 23847 128 = octets [178,244,55,32,223,4,10,92,222,88,211,99,232,179,217,83,128,89,37,96,64,54,223,28,195,18,43,44,138,34,42,114,24,82,76,1,117,197,56,114,52,195,251,49,161,188,123,9,40,73,90,14,62,253,47,9,251,123,241,10,46,47,226,68,225,96,117,51,128,193,145,20,201,239,255,120,146,198,190,8,225,78,23,72,101,77,195,77,244,78,65,122,153,182,145,65,144,234,191,52,193,249,219,43,224,39,64,56,154,240,97,124,246,225,235,34,97,158,187,76,49,80,37,92,161,167,172,100] := by
  rw [← slice_slice proofBytes 23111 1024 736 128 (by omega), segmentRead027]
  simp only [slice, segment027, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem leaf1_16Payload : slice proofBytes 23847 128 = octets [178,244,55,32,223,4,10,92,222,88,211,99,232,179,217,83,128,89,37,96,64,54,223,28,195,18,43,44,138,34,42,114,24,82,76,1,117,197,56,114,52,195,251,49,161,188,123,9,40,73,90,14,62,253,47,9,251,123,241,10,46,47,226,68,225,96,117,51,128,193,145,20,201,239,255,120,146,198,190,8,225,78,23,72,101,77,195,77,244,78,65,122,153,182,145,65,144,234,191,52,193,249,219,43,224,39,64,56,154,240,97,124,246,225,235,34,97,158,187,76,49,80,37,92,161,167,172,100] := by
  rw [leaf1_16PayloadPart0]
  all_goals apply eq_from_slices 2 64 _ _ (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega) (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega)
  all_goals intro i hi
  all_goals interval_cases i
  all_goals simp only [slice, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem leaf1_16SaltPart0 : slice proofBytes 24007 32 = octets [60,111,185,6,242,134,206,158,233,14,231,212,51,207,161,215,255,136,70,226,8,148,100,97,238,14,41,159,148,6,62,98] := by
  rw [← slice_slice proofBytes 23111 1024 896 32 (by omega), segmentRead027]
  simp only [slice, segment027, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem leaf1_16Salt : slice proofBytes 24007 32 = octets [60,111,185,6,242,134,206,158,233,14,231,212,51,207,161,215,255,136,70,226,8,148,100,97,238,14,41,159,148,6,62,98] := by
  rw [leaf1_16SaltPart0]
  all_goals apply eq_from_slices 2 64 _ _ (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega) (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega)
  all_goals intro i hi
  all_goals interval_cases i
  all_goals simp only [slice, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem tree1Leaf16_address : leaf pinnedParsed 1 16 = request0485 := by
  change BinMerkle32Leaf.leafInput 241 (slice (slice proofBytes 23367 832) 480 128) (slice (slice proofBytes 23367 832) 640 32) = _
  rw [slice_slice proofBytes 23367 832 480 128 (by omega), slice_slice proofBytes 23367 832 640 32 (by omega), leaf1_16Payload, leaf1_16Salt]
  unfold BinMerkle32Leaf.leafInput request0485
  all_goals apply eq_from_slices 4 64 _ _ (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega) (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega)
  all_goals intro i hi
  all_goals interval_cases i
  all_goals simp only [slice, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
#print axioms tree1Leaf16_address
theorem leaf1_9PayloadPart0 : slice proofBytes 18023 128 = octets [159,16,122,32,127,177,32,47,98,39,176,8,25,223,113,8,12,165,95,34,88,79,108,125,76,91,152,80,194,229,195,69,92,126,85,7,146,136,10,30,129,57,89,81,35,10,177,83,176,206,154,118,223,84,20,78,86,54,198,28,221,147,213,104,77,200,254,88,238,178,215,117,89,236,203,86,70,16,84,116,193,115,81,125,207,1,206,76,28,148,8,79,123,45,234,117,185,183,18,59,216,24,175,81,196,147,245,101,73,168,233,4,112,67,134,104,50,224,230,16,84,90,50,29,222,163,211,19] := by
  rw [← slice_slice proofBytes 17456 919 567 128 (by omega), segmentRead019]
  simp only [slice, segment019, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem leaf1_9Payload : slice proofBytes 18023 128 = octets [159,16,122,32,127,177,32,47,98,39,176,8,25,223,113,8,12,165,95,34,88,79,108,125,76,91,152,80,194,229,195,69,92,126,85,7,146,136,10,30,129,57,89,81,35,10,177,83,176,206,154,118,223,84,20,78,86,54,198,28,221,147,213,104,77,200,254,88,238,178,215,117,89,236,203,86,70,16,84,116,193,115,81,125,207,1,206,76,28,148,8,79,123,45,234,117,185,183,18,59,216,24,175,81,196,147,245,101,73,168,233,4,112,67,134,104,50,224,230,16,84,90,50,29,222,163,211,19] := by
  rw [leaf1_9PayloadPart0]
  all_goals apply eq_from_slices 2 64 _ _ (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega) (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega)
  all_goals intro i hi
  all_goals interval_cases i
  all_goals simp only [slice, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem leaf1_9SaltPart0 : slice proofBytes 18183 32 = octets [196,36,52,76,7,214,40,38,67,157,216,144,138,248,223,48,27,66,225,6,228,40,169,24,175,119,75,0,108,249,13,37] := by
  rw [← slice_slice proofBytes 17456 919 727 32 (by omega), segmentRead019]
  simp only [slice, segment019, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem leaf1_9Salt : slice proofBytes 18183 32 = octets [196,36,52,76,7,214,40,38,67,157,216,144,138,248,223,48,27,66,225,6,228,40,169,24,175,119,75,0,108,249,13,37] := by
  rw [leaf1_9SaltPart0]
  all_goals apply eq_from_slices 2 64 _ _ (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega) (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega)
  all_goals intro i hi
  all_goals interval_cases i
  all_goals simp only [slice, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem tree1Leaf09_address : leaf pinnedParsed 1 9 = request0486 := by
  change BinMerkle32Leaf.leafInput 241 (slice (slice proofBytes 17543 832) 480 128) (slice (slice proofBytes 17543 832) 640 32) = _
  rw [slice_slice proofBytes 17543 832 480 128 (by omega), slice_slice proofBytes 17543 832 640 32 (by omega), leaf1_9Payload, leaf1_9Salt]
  unfold BinMerkle32Leaf.leafInput request0486
  all_goals apply eq_from_slices 4 64 _ _ (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega) (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega)
  all_goals intro i hi
  all_goals interval_cases i
  all_goals simp only [slice, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
#print axioms tree1Leaf09_address
end AspisRefine.Pinned
