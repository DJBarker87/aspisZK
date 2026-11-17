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
theorem leaf2_14PayloadPart0 : slice proofBytes 22375 128 = octets [119,82,163,50,109,107,127,27,103,175,244,100,18,189,144,111,140,86,24,77,210,154,172,16,12,64,63,16,87,106,34,64,19,171,227,32,84,31,5,18,77,109,141,15,233,73,188,55,142,150,153,8,168,219,162,21,218,215,9,98,225,21,2,126,53,33,193,29,153,147,62,93,234,11,2,0,202,93,177,84,114,181,41,50,96,93,175,72,109,197,94,21,22,129,30,55,174,182,104,89,150,127,119,93,174,70,80,50,156,195,146,89,74,161,45,78,174,207,79,73,83,246,150,107,159,71,43,58] := by
  rw [← slice_slice proofBytes 22087 1024 288 128 (by omega), segmentRead026]
  simp only [slice, segment026, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem leaf2_14Payload : slice proofBytes 22375 128 = octets [119,82,163,50,109,107,127,27,103,175,244,100,18,189,144,111,140,86,24,77,210,154,172,16,12,64,63,16,87,106,34,64,19,171,227,32,84,31,5,18,77,109,141,15,233,73,188,55,142,150,153,8,168,219,162,21,218,215,9,98,225,21,2,126,53,33,193,29,153,147,62,93,234,11,2,0,202,93,177,84,114,181,41,50,96,93,175,72,109,197,94,21,22,129,30,55,174,182,104,89,150,127,119,93,174,70,80,50,156,195,146,89,74,161,45,78,174,207,79,73,83,246,150,107,159,71,43,58] := by
  rw [leaf2_14PayloadPart0]
  all_goals apply eq_from_slices 2 64 _ _ (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega) (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega)
  all_goals intro i hi
  all_goals interval_cases i
  all_goals simp only [slice, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem leaf2_14SaltPart0 : slice proofBytes 22503 32 = octets [9,26,125,94,111,237,89,95,94,218,50,117,148,199,208,111,233,75,60,240,66,218,107,220,3,4,194,84,222,185,3,210] := by
  rw [← slice_slice proofBytes 22087 1024 416 32 (by omega), segmentRead026]
  simp only [slice, segment026, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem leaf2_14Salt : slice proofBytes 22503 32 = octets [9,26,125,94,111,237,89,95,94,218,50,117,148,199,208,111,233,75,60,240,66,218,107,220,3,4,194,84,222,185,3,210] := by
  rw [leaf2_14SaltPart0]
  all_goals apply eq_from_slices 2 64 _ _ (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega) (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega)
  all_goals intro i hi
  all_goals interval_cases i
  all_goals simp only [slice, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem tree2Leaf14_address : leaf pinnedParsed 2 14 = request0810 := by
  change BinMerkle32Leaf.leafInput 114 (slice (slice proofBytes 21703 832) 672 128) (slice (slice proofBytes 21703 832) 800 32) = _
  rw [slice_slice proofBytes 21703 832 672 128 (by omega), slice_slice proofBytes 21703 832 800 32 (by omega), leaf2_14Payload, leaf2_14Salt]
  unfold BinMerkle32Leaf.leafInput request0810
  all_goals apply eq_from_slices 4 64 _ _ (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega) (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega)
  all_goals intro i hi
  all_goals interval_cases i
  all_goals simp only [slice, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
#print axioms tree2Leaf14_address
theorem leaf2_13PayloadPart0 : slice proofBytes 21543 128 = octets [87,222,160,81,238,145,172,82,29,181,146,0,129,191,219,38,193,235,158,20,221,182,237,98,160,214,108,116,116,21,185,25,110,232,132,25,153,178,132,103,177,46,79,28,50,82,42,83,25,154,94,117,79,242,110,102,130,237,81,28,127,146,1,26,15,197,49,9,188,33,211,113,179,226,120,125,147,21,38,52,45,206,51,119,49,23,108,43,199,21,146,6,213,252,17,84,213,68,70,19,214,220,177,93,115,101,157,78,122,141,164,80,127,30,108,78,68,30,244,105,8,57,24,27,214,126,68,28] := by
  rw [← slice_slice proofBytes 21063 1024 480 128 (by omega), segmentRead025]
  simp only [slice, segment025, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem leaf2_13Payload : slice proofBytes 21543 128 = octets [87,222,160,81,238,145,172,82,29,181,146,0,129,191,219,38,193,235,158,20,221,182,237,98,160,214,108,116,116,21,185,25,110,232,132,25,153,178,132,103,177,46,79,28,50,82,42,83,25,154,94,117,79,242,110,102,130,237,81,28,127,146,1,26,15,197,49,9,188,33,211,113,179,226,120,125,147,21,38,52,45,206,51,119,49,23,108,43,199,21,146,6,213,252,17,84,213,68,70,19,214,220,177,93,115,101,157,78,122,141,164,80,127,30,108,78,68,30,244,105,8,57,24,27,214,126,68,28] := by
  rw [leaf2_13PayloadPart0]
  all_goals apply eq_from_slices 2 64 _ _ (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega) (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega)
  all_goals intro i hi
  all_goals interval_cases i
  all_goals simp only [slice, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem leaf2_13SaltPart0 : slice proofBytes 21671 32 = octets [41,179,151,38,233,188,178,176,129,142,199,154,28,137,132,79,126,169,210,15,243,65,49,213,55,136,35,209,20,8,116,200] := by
  rw [← slice_slice proofBytes 21063 1024 608 32 (by omega), segmentRead025]
  simp only [slice, segment025, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem leaf2_13Salt : slice proofBytes 21671 32 = octets [41,179,151,38,233,188,178,176,129,142,199,154,28,137,132,79,126,169,210,15,243,65,49,213,55,136,35,209,20,8,116,200] := by
  rw [leaf2_13SaltPart0]
  all_goals apply eq_from_slices 2 64 _ _ (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega) (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega)
  all_goals intro i hi
  all_goals interval_cases i
  all_goals simp only [slice, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem tree2Leaf13_address : leaf pinnedParsed 2 13 = request0811 := by
  change BinMerkle32Leaf.leafInput 114 (slice (slice proofBytes 20871 832) 672 128) (slice (slice proofBytes 20871 832) 800 32) = _
  rw [slice_slice proofBytes 20871 832 672 128 (by omega), slice_slice proofBytes 20871 832 800 32 (by omega), leaf2_13Payload, leaf2_13Salt]
  unfold BinMerkle32Leaf.leafInput request0811
  all_goals apply eq_from_slices 4 64 _ _ (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega) (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega)
  all_goals intro i hi
  all_goals interval_cases i
  all_goals simp only [slice, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
#print axioms tree2Leaf13_address
theorem leaf2_12PayloadPart0 : slice proofBytes 20711 128 = octets [232,76,186,37,8,162,134,116,101,208,65,25,154,98,18,77,68,61,142,8,131,22,135,90,214,50,45,52,221,111,127,68,202,109,204,14,171,114,114,71,221,73,32,69,253,166,248,100,119,68,251,72,129,115,67,121,16,161,189,66,43,121,148,40,61,64,230,17,8,253,201,10,34,80,26,6,4,161,114,27,162,112,213,49,27,163,71,102,45,84,18,9,201,44,110,47,89,169,241,89,24,77,191,60,143,140,205,15,73,200,117,109,136,109,34,25,29,242,179,54,109,142,75,48,48,7,166,13] := by
  rw [← slice_slice proofBytes 20039 1024 672 128 (by omega), segmentRead024]
  simp only [slice, segment024, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem leaf2_12Payload : slice proofBytes 20711 128 = octets [232,76,186,37,8,162,134,116,101,208,65,25,154,98,18,77,68,61,142,8,131,22,135,90,214,50,45,52,221,111,127,68,202,109,204,14,171,114,114,71,221,73,32,69,253,166,248,100,119,68,251,72,129,115,67,121,16,161,189,66,43,121,148,40,61,64,230,17,8,253,201,10,34,80,26,6,4,161,114,27,162,112,213,49,27,163,71,102,45,84,18,9,201,44,110,47,89,169,241,89,24,77,191,60,143,140,205,15,73,200,117,109,136,109,34,25,29,242,179,54,109,142,75,48,48,7,166,13] := by
  rw [leaf2_12PayloadPart0]
  all_goals apply eq_from_slices 2 64 _ _ (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega) (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega)
  all_goals intro i hi
  all_goals interval_cases i
  all_goals simp only [slice, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem leaf2_12SaltPart0 : slice proofBytes 20839 32 = octets [57,175,181,195,179,115,28,57,241,191,24,239,127,228,49,151,25,173,56,203,223,79,252,34,201,43,95,194,75,102,250,242] := by
  rw [← slice_slice proofBytes 20039 1024 800 32 (by omega), segmentRead024]
  simp only [slice, segment024, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem leaf2_12Salt : slice proofBytes 20839 32 = octets [57,175,181,195,179,115,28,57,241,191,24,239,127,228,49,151,25,173,56,203,223,79,252,34,201,43,95,194,75,102,250,242] := by
  rw [leaf2_12SaltPart0]
  all_goals apply eq_from_slices 2 64 _ _ (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega) (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega)
  all_goals intro i hi
  all_goals interval_cases i
  all_goals simp only [slice, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem tree2Leaf12_address : leaf pinnedParsed 2 12 = request0812 := by
  change BinMerkle32Leaf.leafInput 114 (slice (slice proofBytes 20039 832) 672 128) (slice (slice proofBytes 20039 832) 800 32) = _
  rw [slice_slice proofBytes 20039 832 672 128 (by omega), slice_slice proofBytes 20039 832 800 32 (by omega), leaf2_12Payload, leaf2_12Salt]
  unfold BinMerkle32Leaf.leafInput request0812
  all_goals apply eq_from_slices 4 64 _ _ (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega) (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega)
  all_goals intro i hi
  all_goals interval_cases i
  all_goals simp only [slice, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
#print axioms tree2Leaf12_address
theorem leaf2_8PayloadPart0 : slice proofBytes 17383 73 = octets [116,179,160,29,202,136,192,75,5,99,11,89,11,202,22,123,99,61,49,115,39,219,241,122,54,161,2,21,151,171,24,61,107,251,219,26,13,97,190,124,247,120,191,99,177,174,198,55,149,235,201,124,139,127,56,122,43,114,176,91,58,67,230,61,13,57,157,30,179,221,243,21,136] := by
  rw [← slice_slice proofBytes 16432 1024 951 73 (by omega), segmentRead018]
  simp only [slice, segment018, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem leaf2_8PayloadPart1 : slice proofBytes 17456 55 = octets [104,19,57,128,114,205,39,254,57,116,117,109,167,247,45,129,153,77,120,62,99,130,33,36,172,123,45,48,217,104,85,231,212,121,44,80,106,66,1,38,42,194,48,148,188,229,91,12,23,135,103,33,154,150,108] := by
  rw [← slice_slice proofBytes 17456 919 0 55 (by omega), segmentRead019]
  simp only [slice, segment019, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem leaf2_8Payload : slice proofBytes 17383 128 = octets [116,179,160,29,202,136,192,75,5,99,11,89,11,202,22,123,99,61,49,115,39,219,241,122,54,161,2,21,151,171,24,61,107,251,219,26,13,97,190,124,247,120,191,99,177,174,198,55,149,235,201,124,139,127,56,122,43,114,176,91,58,67,230,61,13,57,157,30,179,221,243,21,136,104,19,57,128,114,205,39,254,57,116,117,109,167,247,45,129,153,77,120,62,99,130,33,36,172,123,45,48,217,104,85,231,212,121,44,80,106,66,1,38,42,194,48,148,188,229,91,12,23,135,103,33,154,150,108] := by
  rw [slice_join proofBytes 17383 73 55]
  rw [leaf2_8PayloadPart0, leaf2_8PayloadPart1]
  all_goals apply eq_from_slices 2 64 _ _ (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega) (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega)
  all_goals intro i hi
  all_goals interval_cases i
  all_goals simp only [slice, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem leaf2_8SaltPart0 : slice proofBytes 17511 32 = octets [69,156,166,87,177,141,253,112,227,206,102,154,229,186,163,11,56,56,220,98,58,19,122,5,15,47,164,48,237,201,55,54] := by
  rw [← slice_slice proofBytes 17456 919 55 32 (by omega), segmentRead019]
  simp only [slice, segment019, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem leaf2_8Salt : slice proofBytes 17511 32 = octets [69,156,166,87,177,141,253,112,227,206,102,154,229,186,163,11,56,56,220,98,58,19,122,5,15,47,164,48,237,201,55,54] := by
  rw [leaf2_8SaltPart0]
  all_goals apply eq_from_slices 2 64 _ _ (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega) (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega)
  all_goals intro i hi
  all_goals interval_cases i
  all_goals simp only [slice, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem tree2Leaf08_address : leaf pinnedParsed 2 8 = request0813 := by
  change BinMerkle32Leaf.leafInput 114 (slice (slice proofBytes 16711 832) 672 128) (slice (slice proofBytes 16711 832) 800 32) = _
  rw [slice_slice proofBytes 16711 832 672 128 (by omega), slice_slice proofBytes 16711 832 800 32 (by omega), leaf2_8Payload, leaf2_8Salt]
  unfold BinMerkle32Leaf.leafInput request0813
  all_goals apply eq_from_slices 4 64 _ _ (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega) (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega)
  all_goals intro i hi
  all_goals interval_cases i
  all_goals simp only [slice, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
#print axioms tree2Leaf08_address
end AspisRefine.Pinned
