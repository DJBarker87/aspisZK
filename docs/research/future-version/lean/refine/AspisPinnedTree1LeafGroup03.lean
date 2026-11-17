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
theorem leaf1_21PayloadPart0 : slice proofBytes 28007 128 = octets [88,206,211,46,96,226,33,113,44,67,182,22,106,11,68,120,190,87,16,50,35,94,132,101,246,113,91,57,102,54,235,119,240,238,243,39,181,203,248,19,78,229,207,77,249,158,204,96,197,94,114,53,32,155,48,121,63,48,187,29,158,99,14,115,85,205,234,125,149,37,243,27,29,14,158,115,82,126,197,33,136,216,113,127,13,34,208,92,85,94,174,84,133,239,94,1,197,151,89,37,180,221,72,11,61,109,42,41,142,254,0,18,52,244,22,78,147,165,37,11,227,175,141,39,220,72,232,39] := by
  rw [← slice_slice proofBytes 27207 1024 800 128 (by omega), segmentRead031]
  simp only [slice, segment031, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem leaf1_21Payload : slice proofBytes 28007 128 = octets [88,206,211,46,96,226,33,113,44,67,182,22,106,11,68,120,190,87,16,50,35,94,132,101,246,113,91,57,102,54,235,119,240,238,243,39,181,203,248,19,78,229,207,77,249,158,204,96,197,94,114,53,32,155,48,121,63,48,187,29,158,99,14,115,85,205,234,125,149,37,243,27,29,14,158,115,82,126,197,33,136,216,113,127,13,34,208,92,85,94,174,84,133,239,94,1,197,151,89,37,180,221,72,11,61,109,42,41,142,254,0,18,52,244,22,78,147,165,37,11,227,175,141,39,220,72,232,39] := by
  rw [leaf1_21PayloadPart0]
  all_goals apply eq_from_slices 2 64 _ _ (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega) (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega)
  all_goals intro i hi
  all_goals interval_cases i
  all_goals simp only [slice, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem leaf1_21SaltPart0 : slice proofBytes 28167 32 = octets [28,100,241,210,186,4,229,90,141,232,100,58,100,156,24,248,216,234,33,138,253,160,194,156,41,11,77,232,167,66,181,221] := by
  rw [← slice_slice proofBytes 27207 1024 960 32 (by omega), segmentRead031]
  simp only [slice, segment031, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem leaf1_21Salt : slice proofBytes 28167 32 = octets [28,100,241,210,186,4,229,90,141,232,100,58,100,156,24,248,216,234,33,138,253,160,194,156,41,11,77,232,167,66,181,221] := by
  rw [leaf1_21SaltPart0]
  all_goals apply eq_from_slices 2 64 _ _ (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega) (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega)
  all_goals intro i hi
  all_goals interval_cases i
  all_goals simp only [slice, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem tree1Leaf21_address : leaf pinnedParsed 1 21 = request0477 := by
  change BinMerkle32Leaf.leafInput 241 (slice (slice proofBytes 27527 832) 480 128) (slice (slice proofBytes 27527 832) 640 32) = _
  rw [slice_slice proofBytes 27527 832 480 128 (by omega), slice_slice proofBytes 27527 832 640 32 (by omega), leaf1_21Payload, leaf1_21Salt]
  unfold BinMerkle32Leaf.leafInput request0477
  all_goals apply eq_from_slices 4 64 _ _ (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega) (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega)
  all_goals intro i hi
  all_goals interval_cases i
  all_goals simp only [slice, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
#print axioms tree1Leaf21_address
theorem leaf1_6PayloadPart0 : slice proofBytes 15527 128 = octets [70,245,237,84,126,148,178,22,17,227,124,78,115,66,117,12,224,36,65,123,247,119,193,50,49,37,216,107,187,216,131,91,123,197,123,6,239,29,37,117,234,196,65,27,134,222,45,73,87,250,240,62,176,48,27,112,96,7,113,7,246,129,61,84,232,142,227,14,14,182,119,47,155,90,240,76,253,115,152,49,251,193,199,95,246,52,196,98,143,76,240,125,146,231,199,92,203,71,103,85,97,175,218,57,192,97,249,39,29,100,167,52,128,53,69,87,162,171,221,22,7,140,245,126,219,26,236,4] := by
  rw [← slice_slice proofBytes 15408 1024 119 128 (by omega), segmentRead017]
  simp only [slice, segment017, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem leaf1_6Payload : slice proofBytes 15527 128 = octets [70,245,237,84,126,148,178,22,17,227,124,78,115,66,117,12,224,36,65,123,247,119,193,50,49,37,216,107,187,216,131,91,123,197,123,6,239,29,37,117,234,196,65,27,134,222,45,73,87,250,240,62,176,48,27,112,96,7,113,7,246,129,61,84,232,142,227,14,14,182,119,47,155,90,240,76,253,115,152,49,251,193,199,95,246,52,196,98,143,76,240,125,146,231,199,92,203,71,103,85,97,175,218,57,192,97,249,39,29,100,167,52,128,53,69,87,162,171,221,22,7,140,245,126,219,26,236,4] := by
  rw [leaf1_6PayloadPart0]
  all_goals apply eq_from_slices 2 64 _ _ (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega) (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega)
  all_goals intro i hi
  all_goals interval_cases i
  all_goals simp only [slice, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem leaf1_6SaltPart0 : slice proofBytes 15687 32 = octets [134,203,242,131,235,129,116,173,221,131,62,6,176,250,81,109,53,142,168,148,97,187,57,34,74,193,27,59,128,241,124,6] := by
  rw [← slice_slice proofBytes 15408 1024 279 32 (by omega), segmentRead017]
  simp only [slice, segment017, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem leaf1_6Salt : slice proofBytes 15687 32 = octets [134,203,242,131,235,129,116,173,221,131,62,6,176,250,81,109,53,142,168,148,97,187,57,34,74,193,27,59,128,241,124,6] := by
  rw [leaf1_6SaltPart0]
  all_goals apply eq_from_slices 2 64 _ _ (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega) (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega)
  all_goals intro i hi
  all_goals interval_cases i
  all_goals simp only [slice, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem tree1Leaf06_address : leaf pinnedParsed 1 6 = request0478 := by
  change BinMerkle32Leaf.leafInput 241 (slice (slice proofBytes 15047 832) 480 128) (slice (slice proofBytes 15047 832) 640 32) = _
  rw [slice_slice proofBytes 15047 832 480 128 (by omega), slice_slice proofBytes 15047 832 640 32 (by omega), leaf1_6Payload, leaf1_6Salt]
  unfold BinMerkle32Leaf.leafInput request0478
  all_goals apply eq_from_slices 4 64 _ _ (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega) (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega)
  all_goals intro i hi
  all_goals interval_cases i
  all_goals simp only [slice, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
#print axioms tree1Leaf06_address
theorem leaf1_7PayloadPart0 : slice proofBytes 16359 73 = octets [46,107,194,65,232,130,92,99,6,181,55,6,63,186,46,87,68,148,246,57,151,161,1,88,130,156,213,97,4,157,250,38,75,207,236,119,181,61,94,69,223,80,103,109,154,55,117,85,226,180,87,79,209,109,219,60,200,146,176,45,150,123,79,100,222,167,93,23,237,156,60,18,43] := by
  rw [← slice_slice proofBytes 15408 1024 951 73 (by omega), segmentRead017]
  simp only [slice, segment017, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem leaf1_7PayloadPart1 : slice proofBytes 16432 55 = octets [184,193,44,187,48,234,38,75,223,242,28,143,107,129,119,119,77,117,127,54,48,145,93,80,59,88,10,112,64,214,18,5,52,7,46,103,196,75,55,50,253,214,70,126,112,120,117,212,85,241,80,219,182,14,100] := by
  rw [← slice_slice proofBytes 16432 1024 0 55 (by omega), segmentRead018]
  simp only [slice, segment018, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem leaf1_7Payload : slice proofBytes 16359 128 = octets [46,107,194,65,232,130,92,99,6,181,55,6,63,186,46,87,68,148,246,57,151,161,1,88,130,156,213,97,4,157,250,38,75,207,236,119,181,61,94,69,223,80,103,109,154,55,117,85,226,180,87,79,209,109,219,60,200,146,176,45,150,123,79,100,222,167,93,23,237,156,60,18,43,184,193,44,187,48,234,38,75,223,242,28,143,107,129,119,119,77,117,127,54,48,145,93,80,59,88,10,112,64,214,18,5,52,7,46,103,196,75,55,50,253,214,70,126,112,120,117,212,85,241,80,219,182,14,100] := by
  rw [slice_join proofBytes 16359 73 55]
  rw [leaf1_7PayloadPart0, leaf1_7PayloadPart1]
  all_goals apply eq_from_slices 2 64 _ _ (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega) (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega)
  all_goals intro i hi
  all_goals interval_cases i
  all_goals simp only [slice, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem leaf1_7SaltPart0 : slice proofBytes 16519 32 = octets [146,179,25,189,153,184,126,97,210,228,85,251,0,238,243,31,67,173,25,195,127,202,9,234,142,60,126,240,242,123,240,209] := by
  rw [← slice_slice proofBytes 16432 1024 87 32 (by omega), segmentRead018]
  simp only [slice, segment018, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem leaf1_7Salt : slice proofBytes 16519 32 = octets [146,179,25,189,153,184,126,97,210,228,85,251,0,238,243,31,67,173,25,195,127,202,9,234,142,60,126,240,242,123,240,209] := by
  rw [leaf1_7SaltPart0]
  all_goals apply eq_from_slices 2 64 _ _ (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega) (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega)
  all_goals intro i hi
  all_goals interval_cases i
  all_goals simp only [slice, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem tree1Leaf07_address : leaf pinnedParsed 1 7 = request0479 := by
  change BinMerkle32Leaf.leafInput 241 (slice (slice proofBytes 15879 832) 480 128) (slice (slice proofBytes 15879 832) 640 32) = _
  rw [slice_slice proofBytes 15879 832 480 128 (by omega), slice_slice proofBytes 15879 832 640 32 (by omega), leaf1_7Payload, leaf1_7Salt]
  unfold BinMerkle32Leaf.leafInput request0479
  all_goals apply eq_from_slices 4 64 _ _ (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega) (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega)
  all_goals intro i hi
  all_goals interval_cases i
  all_goals simp only [slice, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
#print axioms tree1Leaf07_address
theorem leaf1_4PayloadPart0 : slice proofBytes 13863 128 = octets [51,224,120,17,40,41,75,19,205,247,172,42,233,238,221,89,128,137,106,83,121,78,213,106,111,13,152,31,135,255,112,51,222,28,85,59,255,97,19,120,138,124,59,42,31,154,110,122,23,244,6,64,88,144,11,18,35,20,80,76,50,109,4,105,88,27,59,70,98,108,210,80,27,136,18,21,15,141,243,22,114,210,193,114,37,208,168,27,245,199,59,34,15,51,154,107,14,42,21,46,133,124,72,69,78,29,110,17,182,60,37,83,234,14,71,76,145,59,17,124,196,169,16,15,192,226,178,67] := by
  rw [← slice_slice proofBytes 13360 1024 503 128 (by omega), segmentRead015]
  simp only [slice, segment015, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem leaf1_4Payload : slice proofBytes 13863 128 = octets [51,224,120,17,40,41,75,19,205,247,172,42,233,238,221,89,128,137,106,83,121,78,213,106,111,13,152,31,135,255,112,51,222,28,85,59,255,97,19,120,138,124,59,42,31,154,110,122,23,244,6,64,88,144,11,18,35,20,80,76,50,109,4,105,88,27,59,70,98,108,210,80,27,136,18,21,15,141,243,22,114,210,193,114,37,208,168,27,245,199,59,34,15,51,154,107,14,42,21,46,133,124,72,69,78,29,110,17,182,60,37,83,234,14,71,76,145,59,17,124,196,169,16,15,192,226,178,67] := by
  rw [leaf1_4PayloadPart0]
  all_goals apply eq_from_slices 2 64 _ _ (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega) (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega)
  all_goals intro i hi
  all_goals interval_cases i
  all_goals simp only [slice, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem leaf1_4SaltPart0 : slice proofBytes 14023 32 = octets [16,49,186,235,201,66,50,136,75,148,179,113,198,228,46,130,170,110,89,194,214,5,50,21,253,18,69,215,224,91,79,196] := by
  rw [← slice_slice proofBytes 13360 1024 663 32 (by omega), segmentRead015]
  simp only [slice, segment015, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem leaf1_4Salt : slice proofBytes 14023 32 = octets [16,49,186,235,201,66,50,136,75,148,179,113,198,228,46,130,170,110,89,194,214,5,50,21,253,18,69,215,224,91,79,196] := by
  rw [leaf1_4SaltPart0]
  all_goals apply eq_from_slices 2 64 _ _ (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega) (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega)
  all_goals intro i hi
  all_goals interval_cases i
  all_goals simp only [slice, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem tree1Leaf04_address : leaf pinnedParsed 1 4 = request0480 := by
  change BinMerkle32Leaf.leafInput 241 (slice (slice proofBytes 13383 832) 480 128) (slice (slice proofBytes 13383 832) 640 32) = _
  rw [slice_slice proofBytes 13383 832 480 128 (by omega), slice_slice proofBytes 13383 832 640 32 (by omega), leaf1_4Payload, leaf1_4Salt]
  unfold BinMerkle32Leaf.leafInput request0480
  all_goals apply eq_from_slices 4 64 _ _ (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega) (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega)
  all_goals intro i hi
  all_goals interval_cases i
  all_goals simp only [slice, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
#print axioms tree1Leaf04_address
end AspisRefine.Pinned
