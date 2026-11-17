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
theorem leaf1_11PayloadPart0 : slice proofBytes 19687 128 = octets [185,40,101,75,243,248,64,126,24,60,139,111,245,102,105,39,24,54,30,17,216,204,130,51,26,246,189,42,46,244,0,113,182,201,250,15,119,13,84,28,212,22,162,33,103,242,102,85,167,118,165,65,90,158,115,80,160,114,219,110,2,219,76,58,216,149,238,14,240,194,127,74,19,165,179,122,127,149,100,67,81,38,109,92,210,169,137,47,54,31,51,43,244,36,213,95,251,160,249,11,127,69,185,78,43,20,131,64,238,186,29,26,122,67,152,85,224,58,144,62,81,26,241,86,176,189,104,90] := by
  rw [← slice_slice proofBytes 19015 1024 672 128 (by omega), segmentRead023]
  simp only [slice, segment023, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem leaf1_11Payload : slice proofBytes 19687 128 = octets [185,40,101,75,243,248,64,126,24,60,139,111,245,102,105,39,24,54,30,17,216,204,130,51,26,246,189,42,46,244,0,113,182,201,250,15,119,13,84,28,212,22,162,33,103,242,102,85,167,118,165,65,90,158,115,80,160,114,219,110,2,219,76,58,216,149,238,14,240,194,127,74,19,165,179,122,127,149,100,67,81,38,109,92,210,169,137,47,54,31,51,43,244,36,213,95,251,160,249,11,127,69,185,78,43,20,131,64,238,186,29,26,122,67,152,85,224,58,144,62,81,26,241,86,176,189,104,90] := by
  rw [leaf1_11PayloadPart0]
  all_goals apply eq_from_slices 2 64 _ _ (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega) (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega)
  all_goals intro i hi
  all_goals interval_cases i
  all_goals simp only [slice, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem leaf1_11SaltPart0 : slice proofBytes 19847 32 = octets [17,62,56,151,224,21,146,35,59,89,249,52,155,245,1,99,91,182,32,157,169,91,56,103,75,143,46,160,203,84,210,212] := by
  rw [← slice_slice proofBytes 19015 1024 832 32 (by omega), segmentRead023]
  simp only [slice, segment023, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem leaf1_11Salt : slice proofBytes 19847 32 = octets [17,62,56,151,224,21,146,35,59,89,249,52,155,245,1,99,91,182,32,157,169,91,56,103,75,143,46,160,203,84,210,212] := by
  rw [leaf1_11SaltPart0]
  all_goals apply eq_from_slices 2 64 _ _ (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega) (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega)
  all_goals intro i hi
  all_goals interval_cases i
  all_goals simp only [slice, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem tree1Leaf11_address : leaf pinnedParsed 1 11 = request0473 := by
  change BinMerkle32Leaf.leafInput 241 (slice (slice proofBytes 19207 832) 480 128) (slice (slice proofBytes 19207 832) 640 32) = _
  rw [slice_slice proofBytes 19207 832 480 128 (by omega), slice_slice proofBytes 19207 832 640 32 (by omega), leaf1_11Payload, leaf1_11Salt]
  unfold BinMerkle32Leaf.leafInput request0473
  all_goals apply eq_from_slices 4 64 _ _ (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega) (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega)
  all_goals intro i hi
  all_goals interval_cases i
  all_goals simp only [slice, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
#print axioms tree1Leaf11_address
theorem leaf1_1PayloadPart0 : slice proofBytes 11367 128 = octets [227,44,233,94,58,144,50,90,14,246,19,39,148,36,0,45,39,54,203,48,152,215,198,97,254,64,59,37,116,92,241,43,255,75,24,40,40,217,185,83,15,204,214,120,55,134,147,35,251,95,181,115,84,29,155,106,45,224,27,46,249,147,25,0,83,28,244,108,148,198,222,0,2,139,243,65,204,109,112,107,239,27,176,71,246,73,214,2,27,233,184,122,3,15,203,122,184,210,250,22,238,20,150,7,109,134,85,90,35,74,123,56,156,63,26,10,213,204,189,39,109,138,254,118,255,165,69,69] := by
  rw [← slice_slice proofBytes 11312 1024 55 128 (by omega), segmentRead013]
  simp only [slice, segment013, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem leaf1_1Payload : slice proofBytes 11367 128 = octets [227,44,233,94,58,144,50,90,14,246,19,39,148,36,0,45,39,54,203,48,152,215,198,97,254,64,59,37,116,92,241,43,255,75,24,40,40,217,185,83,15,204,214,120,55,134,147,35,251,95,181,115,84,29,155,106,45,224,27,46,249,147,25,0,83,28,244,108,148,198,222,0,2,139,243,65,204,109,112,107,239,27,176,71,246,73,214,2,27,233,184,122,3,15,203,122,184,210,250,22,238,20,150,7,109,134,85,90,35,74,123,56,156,63,26,10,213,204,189,39,109,138,254,118,255,165,69,69] := by
  rw [leaf1_1PayloadPart0]
  all_goals apply eq_from_slices 2 64 _ _ (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega) (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega)
  all_goals intro i hi
  all_goals interval_cases i
  all_goals simp only [slice, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem leaf1_1SaltPart0 : slice proofBytes 11527 32 = octets [50,104,233,94,16,39,112,16,58,241,252,183,133,213,160,227,196,110,172,238,243,184,25,121,106,8,108,80,63,186,96,252] := by
  rw [← slice_slice proofBytes 11312 1024 215 32 (by omega), segmentRead013]
  simp only [slice, segment013, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem leaf1_1Salt : slice proofBytes 11527 32 = octets [50,104,233,94,16,39,112,16,58,241,252,183,133,213,160,227,196,110,172,238,243,184,25,121,106,8,108,80,63,186,96,252] := by
  rw [leaf1_1SaltPart0]
  all_goals apply eq_from_slices 2 64 _ _ (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega) (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega)
  all_goals intro i hi
  all_goals interval_cases i
  all_goals simp only [slice, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem tree1Leaf01_address : leaf pinnedParsed 1 1 = request0474 := by
  change BinMerkle32Leaf.leafInput 241 (slice (slice proofBytes 10887 832) 480 128) (slice (slice proofBytes 10887 832) 640 32) = _
  rw [slice_slice proofBytes 10887 832 480 128 (by omega), slice_slice proofBytes 10887 832 640 32 (by omega), leaf1_1Payload, leaf1_1Salt]
  unfold BinMerkle32Leaf.leafInput request0474
  all_goals apply eq_from_slices 4 64 _ _ (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega) (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega)
  all_goals intro i hi
  all_goals interval_cases i
  all_goals simp only [slice, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
#print axioms tree1Leaf01_address
theorem leaf1_19PayloadPart0 : slice proofBytes 26343 128 = octets [190,29,7,61,120,60,122,91,141,7,40,47,200,241,70,52,100,163,22,86,114,29,83,44,35,70,92,65,208,211,19,27,197,20,249,81,230,44,15,122,96,125,171,105,197,143,109,120,172,194,32,97,51,177,247,82,107,115,189,112,84,56,39,77,107,67,170,112,248,50,110,125,223,58,202,117,137,143,175,14,138,86,1,6,215,129,43,92,43,66,252,106,45,31,65,123,220,52,146,94,63,253,90,27,82,102,82,17,9,121,247,51,229,158,61,105,174,133,108,65,225,197,134,15,115,79,22,120] := by
  rw [← slice_slice proofBytes 26183 1024 160 128 (by omega), segmentRead030]
  simp only [slice, segment030, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem leaf1_19Payload : slice proofBytes 26343 128 = octets [190,29,7,61,120,60,122,91,141,7,40,47,200,241,70,52,100,163,22,86,114,29,83,44,35,70,92,65,208,211,19,27,197,20,249,81,230,44,15,122,96,125,171,105,197,143,109,120,172,194,32,97,51,177,247,82,107,115,189,112,84,56,39,77,107,67,170,112,248,50,110,125,223,58,202,117,137,143,175,14,138,86,1,6,215,129,43,92,43,66,252,106,45,31,65,123,220,52,146,94,63,253,90,27,82,102,82,17,9,121,247,51,229,158,61,105,174,133,108,65,225,197,134,15,115,79,22,120] := by
  rw [leaf1_19PayloadPart0]
  all_goals apply eq_from_slices 2 64 _ _ (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega) (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega)
  all_goals intro i hi
  all_goals interval_cases i
  all_goals simp only [slice, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem leaf1_19SaltPart0 : slice proofBytes 26503 32 = octets [202,211,44,246,216,241,232,232,147,228,100,146,10,238,109,164,229,10,8,69,134,211,167,48,73,95,12,108,55,48,4,3] := by
  rw [← slice_slice proofBytes 26183 1024 320 32 (by omega), segmentRead030]
  simp only [slice, segment030, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem leaf1_19Salt : slice proofBytes 26503 32 = octets [202,211,44,246,216,241,232,232,147,228,100,146,10,238,109,164,229,10,8,69,134,211,167,48,73,95,12,108,55,48,4,3] := by
  rw [leaf1_19SaltPart0]
  all_goals apply eq_from_slices 2 64 _ _ (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega) (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega)
  all_goals intro i hi
  all_goals interval_cases i
  all_goals simp only [slice, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem tree1Leaf19_address : leaf pinnedParsed 1 19 = request0475 := by
  change BinMerkle32Leaf.leafInput 241 (slice (slice proofBytes 25863 832) 480 128) (slice (slice proofBytes 25863 832) 640 32) = _
  rw [slice_slice proofBytes 25863 832 480 128 (by omega), slice_slice proofBytes 25863 832 640 32 (by omega), leaf1_19Payload, leaf1_19Salt]
  unfold BinMerkle32Leaf.leafInput request0475
  all_goals apply eq_from_slices 4 64 _ _ (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega) (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega)
  all_goals intro i hi
  all_goals interval_cases i
  all_goals simp only [slice, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
#print axioms tree1Leaf19_address
theorem leaf1_15PayloadPart0 : slice proofBytes 23015 96 = octets [77,6,225,124,115,208,184,10,225,95,106,53,67,171,41,0,35,104,31,77,237,118,117,8,82,236,7,13,3,194,55,67,243,81,80,24,52,130,184,33,163,103,45,97,8,128,232,36,182,177,185,59,0,43,105,93,85,173,71,94,86,206,66,26,66,66,11,49,89,115,99,60,205,13,178,114,11,233,34,35,1,34,84,114,232,112,160,29,207,211,120,34,65,230,121,97] := by
  rw [← slice_slice proofBytes 22087 1024 928 96 (by omega), segmentRead026]
  simp only [slice, segment026, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem leaf1_15PayloadPart1 : slice proofBytes 23111 32 = octets [55,250,252,64,218,132,205,22,96,17,145,46,216,45,24,85,26,139,56,108,156,141,147,64,246,42,148,53,152,6,143,20] := by
  rw [← slice_slice proofBytes 23111 1024 0 32 (by omega), segmentRead027]
  simp only [slice, segment027, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem leaf1_15Payload : slice proofBytes 23015 128 = octets [77,6,225,124,115,208,184,10,225,95,106,53,67,171,41,0,35,104,31,77,237,118,117,8,82,236,7,13,3,194,55,67,243,81,80,24,52,130,184,33,163,103,45,97,8,128,232,36,182,177,185,59,0,43,105,93,85,173,71,94,86,206,66,26,66,66,11,49,89,115,99,60,205,13,178,114,11,233,34,35,1,34,84,114,232,112,160,29,207,211,120,34,65,230,121,97,55,250,252,64,218,132,205,22,96,17,145,46,216,45,24,85,26,139,56,108,156,141,147,64,246,42,148,53,152,6,143,20] := by
  rw [slice_join proofBytes 23015 96 32]
  rw [leaf1_15PayloadPart0, leaf1_15PayloadPart1]
  all_goals apply eq_from_slices 2 64 _ _ (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega) (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega)
  all_goals intro i hi
  all_goals interval_cases i
  all_goals simp only [slice, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem leaf1_15SaltPart0 : slice proofBytes 23175 32 = octets [173,61,215,8,5,181,109,57,5,120,204,198,5,3,200,207,233,165,17,220,212,119,87,187,166,190,252,216,155,126,5,11] := by
  rw [← slice_slice proofBytes 23111 1024 64 32 (by omega), segmentRead027]
  simp only [slice, segment027, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem leaf1_15Salt : slice proofBytes 23175 32 = octets [173,61,215,8,5,181,109,57,5,120,204,198,5,3,200,207,233,165,17,220,212,119,87,187,166,190,252,216,155,126,5,11] := by
  rw [leaf1_15SaltPart0]
  all_goals apply eq_from_slices 2 64 _ _ (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega) (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega)
  all_goals intro i hi
  all_goals interval_cases i
  all_goals simp only [slice, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem tree1Leaf15_address : leaf pinnedParsed 1 15 = request0476 := by
  change BinMerkle32Leaf.leafInput 241 (slice (slice proofBytes 22535 832) 480 128) (slice (slice proofBytes 22535 832) 640 32) = _
  rw [slice_slice proofBytes 22535 832 480 128 (by omega), slice_slice proofBytes 22535 832 640 32 (by omega), leaf1_15Payload, leaf1_15Salt]
  unfold BinMerkle32Leaf.leafInput request0476
  all_goals apply eq_from_slices 4 64 _ _ (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega) (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega)
  all_goals intro i hi
  all_goals interval_cases i
  all_goals simp only [slice, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
#print axioms tree1Leaf15_address
end AspisRefine.Pinned
