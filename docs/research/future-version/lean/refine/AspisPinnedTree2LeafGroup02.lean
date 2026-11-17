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
theorem leaf2_11PayloadPart0 : slice proofBytes 19879 128 = octets [216,112,111,113,195,164,114,118,131,176,145,49,103,62,50,72,77,129,35,12,143,61,201,40,0,97,15,91,0,70,28,42,245,5,8,85,212,206,152,86,143,100,104,87,42,26,49,79,84,144,205,36,251,120,221,86,180,165,229,7,128,2,89,82,67,230,4,74,25,97,69,120,130,169,108,54,216,233,152,37,189,112,255,57,63,37,63,38,174,72,132,55,178,49,190,21,243,154,91,27,144,100,109,117,149,193,43,20,58,25,68,13,254,178,213,65,238,126,18,7,118,54,229,9,66,21,163,81] := by
  rw [← slice_slice proofBytes 19015 1024 864 128 (by omega), segmentRead023]
  simp only [slice, segment023, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem leaf2_11Payload : slice proofBytes 19879 128 = octets [216,112,111,113,195,164,114,118,131,176,145,49,103,62,50,72,77,129,35,12,143,61,201,40,0,97,15,91,0,70,28,42,245,5,8,85,212,206,152,86,143,100,104,87,42,26,49,79,84,144,205,36,251,120,221,86,180,165,229,7,128,2,89,82,67,230,4,74,25,97,69,120,130,169,108,54,216,233,152,37,189,112,255,57,63,37,63,38,174,72,132,55,178,49,190,21,243,154,91,27,144,100,109,117,149,193,43,20,58,25,68,13,254,178,213,65,238,126,18,7,118,54,229,9,66,21,163,81] := by
  rw [leaf2_11PayloadPart0]
  all_goals apply eq_from_slices 2 64 _ _ (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega) (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega)
  all_goals intro i hi
  all_goals interval_cases i
  all_goals simp only [slice, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem leaf2_11SaltPart0 : slice proofBytes 20007 32 = octets [43,7,154,55,142,11,1,188,180,123,49,225,103,227,166,98,113,130,110,61,169,95,73,108,97,21,153,250,56,129,205,167] := by
  rw [← slice_slice proofBytes 19015 1024 992 32 (by omega), segmentRead023]
  simp only [slice, segment023, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem leaf2_11Salt : slice proofBytes 20007 32 = octets [43,7,154,55,142,11,1,188,180,123,49,225,103,227,166,98,113,130,110,61,169,95,73,108,97,21,153,250,56,129,205,167] := by
  rw [leaf2_11SaltPart0]
  all_goals apply eq_from_slices 2 64 _ _ (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega) (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega)
  all_goals intro i hi
  all_goals interval_cases i
  all_goals simp only [slice, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem tree2Leaf11_address : leaf pinnedParsed 2 11 = request0802 := by
  change BinMerkle32Leaf.leafInput 114 (slice (slice proofBytes 19207 832) 672 128) (slice (slice proofBytes 19207 832) 800 32) = _
  rw [slice_slice proofBytes 19207 832 672 128 (by omega), slice_slice proofBytes 19207 832 800 32 (by omega), leaf2_11Payload, leaf2_11Salt]
  unfold BinMerkle32Leaf.leafInput request0802
  all_goals apply eq_from_slices 4 64 _ _ (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega) (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega)
  all_goals intro i hi
  all_goals interval_cases i
  all_goals simp only [slice, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
#print axioms tree2Leaf11_address
theorem leaf2_1PayloadPart0 : slice proofBytes 11559 128 = octets [61,35,95,121,39,228,149,20,135,84,110,86,227,10,1,85,221,39,47,19,182,156,101,64,17,14,37,11,113,61,6,2,241,135,223,48,83,81,159,110,165,100,126,8,107,100,192,112,167,142,153,12,157,67,54,52,209,138,48,107,51,184,178,43,66,119,46,68,50,184,100,34,180,252,145,72,86,6,165,95,216,172,49,84,71,241,179,122,122,245,16,5,203,45,149,121,192,24,1,107,18,109,64,108,103,226,109,87,185,189,208,93,151,1,96,92,137,132,80,106,247,57,244,121,117,57,5,72] := by
  rw [← slice_slice proofBytes 11312 1024 247 128 (by omega), segmentRead013]
  simp only [slice, segment013, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem leaf2_1Payload : slice proofBytes 11559 128 = octets [61,35,95,121,39,228,149,20,135,84,110,86,227,10,1,85,221,39,47,19,182,156,101,64,17,14,37,11,113,61,6,2,241,135,223,48,83,81,159,110,165,100,126,8,107,100,192,112,167,142,153,12,157,67,54,52,209,138,48,107,51,184,178,43,66,119,46,68,50,184,100,34,180,252,145,72,86,6,165,95,216,172,49,84,71,241,179,122,122,245,16,5,203,45,149,121,192,24,1,107,18,109,64,108,103,226,109,87,185,189,208,93,151,1,96,92,137,132,80,106,247,57,244,121,117,57,5,72] := by
  rw [leaf2_1PayloadPart0]
  all_goals apply eq_from_slices 2 64 _ _ (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega) (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega)
  all_goals intro i hi
  all_goals interval_cases i
  all_goals simp only [slice, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem leaf2_1SaltPart0 : slice proofBytes 11687 32 = octets [28,183,125,9,233,21,201,122,87,214,58,102,31,53,109,48,50,58,79,9,25,165,70,143,179,1,85,45,136,86,195,95] := by
  rw [← slice_slice proofBytes 11312 1024 375 32 (by omega), segmentRead013]
  simp only [slice, segment013, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem leaf2_1Salt : slice proofBytes 11687 32 = octets [28,183,125,9,233,21,201,122,87,214,58,102,31,53,109,48,50,58,79,9,25,165,70,143,179,1,85,45,136,86,195,95] := by
  rw [leaf2_1SaltPart0]
  all_goals apply eq_from_slices 2 64 _ _ (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega) (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega)
  all_goals intro i hi
  all_goals interval_cases i
  all_goals simp only [slice, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem tree2Leaf01_address : leaf pinnedParsed 2 1 = request0803 := by
  change BinMerkle32Leaf.leafInput 114 (slice (slice proofBytes 10887 832) 672 128) (slice (slice proofBytes 10887 832) 800 32) = _
  rw [slice_slice proofBytes 10887 832 672 128 (by omega), slice_slice proofBytes 10887 832 800 32 (by omega), leaf2_1Payload, leaf2_1Salt]
  unfold BinMerkle32Leaf.leafInput request0803
  all_goals apply eq_from_slices 4 64 _ _ (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega) (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega)
  all_goals intro i hi
  all_goals interval_cases i
  all_goals simp only [slice, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
#print axioms tree2Leaf01_address
theorem leaf2_19PayloadPart0 : slice proofBytes 26535 128 = octets [245,175,183,123,195,101,225,68,231,73,75,64,178,132,101,83,172,44,185,1,246,213,214,16,66,229,108,56,29,17,157,40,239,12,224,105,25,27,122,77,114,95,92,43,151,221,212,31,242,155,106,49,26,18,225,117,9,113,43,48,251,43,170,46,220,147,118,79,96,18,198,87,155,77,124,21,40,222,39,112,240,70,49,127,10,2,102,78,96,110,127,0,1,43,40,35,117,25,22,120,29,156,18,42,99,106,206,35,66,88,53,125,63,231,237,32,246,44,30,17,62,40,88,39,87,248,182,24] := by
  rw [← slice_slice proofBytes 26183 1024 352 128 (by omega), segmentRead030]
  simp only [slice, segment030, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem leaf2_19Payload : slice proofBytes 26535 128 = octets [245,175,183,123,195,101,225,68,231,73,75,64,178,132,101,83,172,44,185,1,246,213,214,16,66,229,108,56,29,17,157,40,239,12,224,105,25,27,122,77,114,95,92,43,151,221,212,31,242,155,106,49,26,18,225,117,9,113,43,48,251,43,170,46,220,147,118,79,96,18,198,87,155,77,124,21,40,222,39,112,240,70,49,127,10,2,102,78,96,110,127,0,1,43,40,35,117,25,22,120,29,156,18,42,99,106,206,35,66,88,53,125,63,231,237,32,246,44,30,17,62,40,88,39,87,248,182,24] := by
  rw [leaf2_19PayloadPart0]
  all_goals apply eq_from_slices 2 64 _ _ (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega) (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega)
  all_goals intro i hi
  all_goals interval_cases i
  all_goals simp only [slice, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem leaf2_19SaltPart0 : slice proofBytes 26663 32 = octets [38,78,28,180,21,104,87,75,134,73,136,212,5,15,25,32,209,95,2,76,222,222,110,185,202,233,118,159,208,23,165,40] := by
  rw [← slice_slice proofBytes 26183 1024 480 32 (by omega), segmentRead030]
  simp only [slice, segment030, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem leaf2_19Salt : slice proofBytes 26663 32 = octets [38,78,28,180,21,104,87,75,134,73,136,212,5,15,25,32,209,95,2,76,222,222,110,185,202,233,118,159,208,23,165,40] := by
  rw [leaf2_19SaltPart0]
  all_goals apply eq_from_slices 2 64 _ _ (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega) (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega)
  all_goals intro i hi
  all_goals interval_cases i
  all_goals simp only [slice, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem tree2Leaf19_address : leaf pinnedParsed 2 19 = request0804 := by
  change BinMerkle32Leaf.leafInput 114 (slice (slice proofBytes 25863 832) 672 128) (slice (slice proofBytes 25863 832) 800 32) = _
  rw [slice_slice proofBytes 25863 832 672 128 (by omega), slice_slice proofBytes 25863 832 800 32 (by omega), leaf2_19Payload, leaf2_19Salt]
  unfold BinMerkle32Leaf.leafInput request0804
  all_goals apply eq_from_slices 4 64 _ _ (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega) (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega)
  all_goals intro i hi
  all_goals interval_cases i
  all_goals simp only [slice, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
#print axioms tree2Leaf19_address
theorem leaf2_15PayloadPart0 : slice proofBytes 23207 128 = octets [23,196,24,86,254,89,51,91,19,62,120,55,221,211,255,113,135,180,116,60,204,24,216,33,23,164,161,77,116,136,255,9,161,5,237,21,32,231,133,94,176,217,154,123,209,147,189,89,169,128,80,8,43,32,227,5,234,51,83,50,82,162,139,116,250,87,55,47,112,198,239,28,130,4,238,37,46,160,154,48,60,31,209,82,252,223,202,83,158,0,5,56,39,6,238,104,108,58,153,108,197,120,176,14,47,172,105,110,193,55,198,96,223,49,94,125,145,122,208,17,222,101,125,23,223,48,201,25] := by
  rw [← slice_slice proofBytes 23111 1024 96 128 (by omega), segmentRead027]
  simp only [slice, segment027, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem leaf2_15Payload : slice proofBytes 23207 128 = octets [23,196,24,86,254,89,51,91,19,62,120,55,221,211,255,113,135,180,116,60,204,24,216,33,23,164,161,77,116,136,255,9,161,5,237,21,32,231,133,94,176,217,154,123,209,147,189,89,169,128,80,8,43,32,227,5,234,51,83,50,82,162,139,116,250,87,55,47,112,198,239,28,130,4,238,37,46,160,154,48,60,31,209,82,252,223,202,83,158,0,5,56,39,6,238,104,108,58,153,108,197,120,176,14,47,172,105,110,193,55,198,96,223,49,94,125,145,122,208,17,222,101,125,23,223,48,201,25] := by
  rw [leaf2_15PayloadPart0]
  all_goals apply eq_from_slices 2 64 _ _ (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega) (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega)
  all_goals intro i hi
  all_goals interval_cases i
  all_goals simp only [slice, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem leaf2_15SaltPart0 : slice proofBytes 23335 32 = octets [134,0,223,105,55,129,63,139,151,7,225,35,11,65,22,82,163,234,49,57,233,114,156,140,216,86,139,167,81,245,35,225] := by
  rw [← slice_slice proofBytes 23111 1024 224 32 (by omega), segmentRead027]
  simp only [slice, segment027, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem leaf2_15Salt : slice proofBytes 23335 32 = octets [134,0,223,105,55,129,63,139,151,7,225,35,11,65,22,82,163,234,49,57,233,114,156,140,216,86,139,167,81,245,35,225] := by
  rw [leaf2_15SaltPart0]
  all_goals apply eq_from_slices 2 64 _ _ (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega) (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega)
  all_goals intro i hi
  all_goals interval_cases i
  all_goals simp only [slice, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem tree2Leaf15_address : leaf pinnedParsed 2 15 = request0805 := by
  change BinMerkle32Leaf.leafInput 114 (slice (slice proofBytes 22535 832) 672 128) (slice (slice proofBytes 22535 832) 800 32) = _
  rw [slice_slice proofBytes 22535 832 672 128 (by omega), slice_slice proofBytes 22535 832 800 32 (by omega), leaf2_15Payload, leaf2_15Salt]
  unfold BinMerkle32Leaf.leafInput request0805
  all_goals apply eq_from_slices 4 64 _ _ (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega) (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega)
  all_goals intro i hi
  all_goals interval_cases i
  all_goals simp only [slice, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
#print axioms tree2Leaf15_address
end AspisRefine.Pinned
