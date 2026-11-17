import AspisPinnedSegmentReads
import AspisPinnedTree2Data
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
theorem leaf2_16PayloadPart0 : slice proofBytes 24039 96 = octets [134,184,91,101,70,154,173,80,9,252,161,51,104,75,16,44,40,66,118,86,132,75,165,53,108,74,239,105,14,81,63,13,37,117,31,16,87,60,78,67,205,3,26,108,72,98,0,0,220,235,128,98,31,86,172,15,242,38,105,15,228,126,250,17,211,199,74,67,150,55,78,2,246,93,225,37,81,61,100,80,24,14,155,2,58,233,195,75,169,125,246,81,251,236,238,32] := by
  rw [← slice_slice proofBytes 23111 1024 928 96 (by omega), segmentRead027]
  simp only [slice, segment027, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem leaf2_16PayloadPart1 : slice proofBytes 24135 32 = octets [228,142,47,30,229,176,26,123,67,2,151,44,108,205,244,9,79,49,11,80,162,109,76,55,225,166,143,92,238,218,81,121] := by
  rw [← slice_slice proofBytes 24135 1024 0 32 (by omega), segmentRead028]
  simp only [slice, segment028, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem leaf2_16Payload : slice proofBytes 24039 128 = octets [134,184,91,101,70,154,173,80,9,252,161,51,104,75,16,44,40,66,118,86,132,75,165,53,108,74,239,105,14,81,63,13,37,117,31,16,87,60,78,67,205,3,26,108,72,98,0,0,220,235,128,98,31,86,172,15,242,38,105,15,228,126,250,17,211,199,74,67,150,55,78,2,246,93,225,37,81,61,100,80,24,14,155,2,58,233,195,75,169,125,246,81,251,236,238,32,228,142,47,30,229,176,26,123,67,2,151,44,108,205,244,9,79,49,11,80,162,109,76,55,225,166,143,92,238,218,81,121] := by
  rw [slice_join proofBytes 24039 96 32]
  rw [leaf2_16PayloadPart0, leaf2_16PayloadPart1]
  all_goals apply eq_from_slices 2 64 _ _ (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega) (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega)
  all_goals intro i hi
  all_goals interval_cases i
  all_goals simp only [slice, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem leaf2_16SaltPart0 : slice proofBytes 24167 32 = octets [97,58,254,24,56,53,55,215,211,42,255,63,227,235,212,87,152,53,205,10,93,248,228,213,242,71,166,208,249,41,30,193] := by
  rw [← slice_slice proofBytes 24135 1024 32 32 (by omega), segmentRead028]
  simp only [slice, segment028, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem leaf2_16Salt : slice proofBytes 24167 32 = octets [97,58,254,24,56,53,55,215,211,42,255,63,227,235,212,87,152,53,205,10,93,248,228,213,242,71,166,208,249,41,30,193] := by
  rw [leaf2_16SaltPart0]
  all_goals apply eq_from_slices 2 64 _ _ (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega) (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega)
  all_goals intro i hi
  all_goals interval_cases i
  all_goals simp only [slice, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem tree2Leaf16_address : leaf pinnedParsed 2 16 = request0814 := by
  change BinMerkle32Leaf.leafInput 114 (slice (slice proofBytes 23367 832) 672 128) (slice (slice proofBytes 23367 832) 800 32) = _
  rw [slice_slice proofBytes 23367 832 672 128 (by omega), slice_slice proofBytes 23367 832 800 32 (by omega), leaf2_16Payload, leaf2_16Salt]
  unfold BinMerkle32Leaf.leafInput request0814
  all_goals apply eq_from_slices 4 64 _ _ (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega) (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega)
  all_goals intro i hi
  all_goals interval_cases i
  all_goals simp only [slice, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
#print axioms tree2Leaf16_address
theorem leaf2_9PayloadPart0 : slice proofBytes 18215 128 = octets [225,209,77,3,84,207,233,97,239,73,1,52,85,201,218,108,137,27,108,86,152,214,230,58,85,37,161,112,38,96,210,75,248,244,250,94,20,221,55,34,223,118,56,113,69,190,215,98,48,106,79,75,138,209,53,60,38,176,253,105,237,198,62,33,41,7,194,77,116,157,179,61,174,60,71,70,27,130,218,110,140,93,14,2,177,19,160,38,194,118,110,12,146,125,144,100,238,255,218,33,97,161,230,31,127,99,93,84,57,154,126,3,163,100,203,127,41,224,112,0,20,203,170,24,0,218,183,65] := by
  rw [← slice_slice proofBytes 17456 919 759 128 (by omega), segmentRead019]
  simp only [slice, segment019, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem leaf2_9Payload : slice proofBytes 18215 128 = octets [225,209,77,3,84,207,233,97,239,73,1,52,85,201,218,108,137,27,108,86,152,214,230,58,85,37,161,112,38,96,210,75,248,244,250,94,20,221,55,34,223,118,56,113,69,190,215,98,48,106,79,75,138,209,53,60,38,176,253,105,237,198,62,33,41,7,194,77,116,157,179,61,174,60,71,70,27,130,218,110,140,93,14,2,177,19,160,38,194,118,110,12,146,125,144,100,238,255,218,33,97,161,230,31,127,99,93,84,57,154,126,3,163,100,203,127,41,224,112,0,20,203,170,24,0,218,183,65] := by
  rw [leaf2_9PayloadPart0]
  all_goals apply eq_from_slices 2 64 _ _ (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega) (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega)
  all_goals intro i hi
  all_goals interval_cases i
  all_goals simp only [slice, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem leaf2_9SaltPart0 : slice proofBytes 18343 32 = octets [191,179,49,136,28,84,248,72,47,215,134,92,50,244,191,158,25,117,144,26,77,217,203,157,83,252,168,221,19,202,62,115] := by
  rw [← slice_slice proofBytes 17456 919 887 32 (by omega), segmentRead019]
  simp only [slice, segment019, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem leaf2_9Salt : slice proofBytes 18343 32 = octets [191,179,49,136,28,84,248,72,47,215,134,92,50,244,191,158,25,117,144,26,77,217,203,157,83,252,168,221,19,202,62,115] := by
  rw [leaf2_9SaltPart0]
  all_goals apply eq_from_slices 2 64 _ _ (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega) (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega)
  all_goals intro i hi
  all_goals interval_cases i
  all_goals simp only [slice, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem tree2Leaf09_address : leaf pinnedParsed 2 9 = request0815 := by
  change BinMerkle32Leaf.leafInput 114 (slice (slice proofBytes 17543 832) 672 128) (slice (slice proofBytes 17543 832) 800 32) = _
  rw [slice_slice proofBytes 17543 832 672 128 (by omega), slice_slice proofBytes 17543 832 800 32 (by omega), leaf2_9Payload, leaf2_9Salt]
  unfold BinMerkle32Leaf.leafInput request0815
  all_goals apply eq_from_slices 4 64 _ _ (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega) (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega)
  all_goals intro i hi
  all_goals interval_cases i
  all_goals simp only [slice, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
#print axioms tree2Leaf09_address
end AspisRefine.Pinned
