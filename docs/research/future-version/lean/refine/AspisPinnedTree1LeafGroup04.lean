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
theorem leaf1_14PayloadPart0 : slice proofBytes 22183 128 = octets [37,28,200,3,108,168,33,68,96,145,200,4,253,134,253,70,28,238,146,108,145,151,85,9,6,95,34,27,154,116,20,78,50,125,215,7,78,162,139,11,25,65,49,93,230,214,144,33,140,138,229,114,89,133,213,9,197,186,143,50,17,67,2,45,63,50,92,69,88,98,208,89,198,201,242,33,157,3,65,10,242,0,194,19,36,54,122,68,179,164,204,42,143,79,43,83,222,82,203,101,120,124,142,74,183,29,186,3,207,167,170,56,21,3,184,93,71,22,169,119,57,217,11,52,40,240,34,96] := by
  rw [← slice_slice proofBytes 22087 1024 96 128 (by omega), segmentRead026]
  simp only [slice, segment026, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem leaf1_14Payload : slice proofBytes 22183 128 = octets [37,28,200,3,108,168,33,68,96,145,200,4,253,134,253,70,28,238,146,108,145,151,85,9,6,95,34,27,154,116,20,78,50,125,215,7,78,162,139,11,25,65,49,93,230,214,144,33,140,138,229,114,89,133,213,9,197,186,143,50,17,67,2,45,63,50,92,69,88,98,208,89,198,201,242,33,157,3,65,10,242,0,194,19,36,54,122,68,179,164,204,42,143,79,43,83,222,82,203,101,120,124,142,74,183,29,186,3,207,167,170,56,21,3,184,93,71,22,169,119,57,217,11,52,40,240,34,96] := by
  rw [leaf1_14PayloadPart0]
  all_goals apply eq_from_slices 2 64 _ _ (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega) (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega)
  all_goals intro i hi
  all_goals interval_cases i
  all_goals simp only [slice, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem leaf1_14SaltPart0 : slice proofBytes 22343 32 = octets [224,246,157,132,70,25,110,21,89,162,97,95,125,236,40,235,154,250,91,98,32,208,52,170,108,212,7,62,81,90,229,181] := by
  rw [← slice_slice proofBytes 22087 1024 256 32 (by omega), segmentRead026]
  simp only [slice, segment026, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem leaf1_14Salt : slice proofBytes 22343 32 = octets [224,246,157,132,70,25,110,21,89,162,97,95,125,236,40,235,154,250,91,98,32,208,52,170,108,212,7,62,81,90,229,181] := by
  rw [leaf1_14SaltPart0]
  all_goals apply eq_from_slices 2 64 _ _ (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega) (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega)
  all_goals intro i hi
  all_goals interval_cases i
  all_goals simp only [slice, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem tree1Leaf14_address : leaf pinnedParsed 1 14 = request0481 := by
  change BinMerkle32Leaf.leafInput 241 (slice (slice proofBytes 21703 832) 480 128) (slice (slice proofBytes 21703 832) 640 32) = _
  rw [slice_slice proofBytes 21703 832 480 128 (by omega), slice_slice proofBytes 21703 832 640 32 (by omega), leaf1_14Payload, leaf1_14Salt]
  unfold BinMerkle32Leaf.leafInput request0481
  all_goals apply eq_from_slices 4 64 _ _ (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega) (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega)
  all_goals intro i hi
  all_goals interval_cases i
  all_goals simp only [slice, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
#print axioms tree1Leaf14_address
theorem leaf1_13PayloadPart0 : slice proofBytes 21351 128 = octets [192,87,62,107,64,0,118,114,25,104,77,47,149,255,228,59,212,183,129,110,252,116,180,36,139,63,92,66,232,224,183,83,106,208,165,77,113,33,78,81,58,159,133,87,17,86,3,59,191,207,210,35,6,255,62,50,119,96,235,99,187,159,232,22,101,93,60,47,241,102,186,60,230,241,54,42,126,41,123,125,104,234,154,51,79,86,199,23,72,132,127,92,96,252,240,38,238,66,210,49,222,155,127,22,11,148,64,24,119,12,81,101,97,143,133,26,55,146,224,50,54,58,206,98,117,4,129,8] := by
  rw [← slice_slice proofBytes 21063 1024 288 128 (by omega), segmentRead025]
  simp only [slice, segment025, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem leaf1_13Payload : slice proofBytes 21351 128 = octets [192,87,62,107,64,0,118,114,25,104,77,47,149,255,228,59,212,183,129,110,252,116,180,36,139,63,92,66,232,224,183,83,106,208,165,77,113,33,78,81,58,159,133,87,17,86,3,59,191,207,210,35,6,255,62,50,119,96,235,99,187,159,232,22,101,93,60,47,241,102,186,60,230,241,54,42,126,41,123,125,104,234,154,51,79,86,199,23,72,132,127,92,96,252,240,38,238,66,210,49,222,155,127,22,11,148,64,24,119,12,81,101,97,143,133,26,55,146,224,50,54,58,206,98,117,4,129,8] := by
  rw [leaf1_13PayloadPart0]
  all_goals apply eq_from_slices 2 64 _ _ (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega) (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega)
  all_goals intro i hi
  all_goals interval_cases i
  all_goals simp only [slice, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem leaf1_13SaltPart0 : slice proofBytes 21511 32 = octets [185,14,18,29,97,220,113,253,169,219,182,168,155,133,173,87,83,83,226,162,59,184,227,229,153,184,160,50,27,34,81,111] := by
  rw [← slice_slice proofBytes 21063 1024 448 32 (by omega), segmentRead025]
  simp only [slice, segment025, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem leaf1_13Salt : slice proofBytes 21511 32 = octets [185,14,18,29,97,220,113,253,169,219,182,168,155,133,173,87,83,83,226,162,59,184,227,229,153,184,160,50,27,34,81,111] := by
  rw [leaf1_13SaltPart0]
  all_goals apply eq_from_slices 2 64 _ _ (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega) (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega)
  all_goals intro i hi
  all_goals interval_cases i
  all_goals simp only [slice, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem tree1Leaf13_address : leaf pinnedParsed 1 13 = request0482 := by
  change BinMerkle32Leaf.leafInput 241 (slice (slice proofBytes 20871 832) 480 128) (slice (slice proofBytes 20871 832) 640 32) = _
  rw [slice_slice proofBytes 20871 832 480 128 (by omega), slice_slice proofBytes 20871 832 640 32 (by omega), leaf1_13Payload, leaf1_13Salt]
  unfold BinMerkle32Leaf.leafInput request0482
  all_goals apply eq_from_slices 4 64 _ _ (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega) (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega)
  all_goals intro i hi
  all_goals interval_cases i
  all_goals simp only [slice, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
#print axioms tree1Leaf13_address
theorem leaf1_12PayloadPart0 : slice proofBytes 20519 128 = octets [232,123,135,81,40,174,96,10,241,57,67,79,92,212,21,49,72,27,213,74,26,36,91,63,217,202,10,69,38,217,147,74,221,36,227,116,224,185,153,35,30,2,82,113,86,3,240,118,98,104,6,65,10,4,19,87,98,49,7,23,217,47,206,3,228,112,118,94,11,107,99,16,176,63,65,81,67,46,183,35,22,27,134,41,51,21,146,81,9,14,52,86,18,36,12,77,186,2,8,127,235,180,172,125,45,233,40,92,121,254,0,43,199,215,169,77,160,230,95,119,161,73,223,77,195,31,144,117] := by
  rw [← slice_slice proofBytes 20039 1024 480 128 (by omega), segmentRead024]
  simp only [slice, segment024, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem leaf1_12Payload : slice proofBytes 20519 128 = octets [232,123,135,81,40,174,96,10,241,57,67,79,92,212,21,49,72,27,213,74,26,36,91,63,217,202,10,69,38,217,147,74,221,36,227,116,224,185,153,35,30,2,82,113,86,3,240,118,98,104,6,65,10,4,19,87,98,49,7,23,217,47,206,3,228,112,118,94,11,107,99,16,176,63,65,81,67,46,183,35,22,27,134,41,51,21,146,81,9,14,52,86,18,36,12,77,186,2,8,127,235,180,172,125,45,233,40,92,121,254,0,43,199,215,169,77,160,230,95,119,161,73,223,77,195,31,144,117] := by
  rw [leaf1_12PayloadPart0]
  all_goals apply eq_from_slices 2 64 _ _ (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega) (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega)
  all_goals intro i hi
  all_goals interval_cases i
  all_goals simp only [slice, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem leaf1_12SaltPart0 : slice proofBytes 20679 32 = octets [245,177,115,183,7,9,142,240,151,119,240,161,92,186,47,166,11,102,241,165,151,10,113,26,254,190,13,197,82,178,5,153] := by
  rw [← slice_slice proofBytes 20039 1024 640 32 (by omega), segmentRead024]
  simp only [slice, segment024, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem leaf1_12Salt : slice proofBytes 20679 32 = octets [245,177,115,183,7,9,142,240,151,119,240,161,92,186,47,166,11,102,241,165,151,10,113,26,254,190,13,197,82,178,5,153] := by
  rw [leaf1_12SaltPart0]
  all_goals apply eq_from_slices 2 64 _ _ (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega) (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega)
  all_goals intro i hi
  all_goals interval_cases i
  all_goals simp only [slice, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem tree1Leaf12_address : leaf pinnedParsed 1 12 = request0483 := by
  change BinMerkle32Leaf.leafInput 241 (slice (slice proofBytes 20039 832) 480 128) (slice (slice proofBytes 20039 832) 640 32) = _
  rw [slice_slice proofBytes 20039 832 480 128 (by omega), slice_slice proofBytes 20039 832 640 32 (by omega), leaf1_12Payload, leaf1_12Salt]
  unfold BinMerkle32Leaf.leafInput request0483
  all_goals apply eq_from_slices 4 64 _ _ (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega) (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega)
  all_goals intro i hi
  all_goals interval_cases i
  all_goals simp only [slice, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
#print axioms tree1Leaf12_address
theorem leaf1_8PayloadPart0 : slice proofBytes 17191 128 = octets [17,218,77,53,91,240,44,100,135,126,198,15,20,51,18,116,0,213,66,109,152,131,36,3,10,236,82,111,191,210,151,28,137,84,13,80,89,50,128,53,89,136,42,80,161,30,156,20,170,121,141,108,60,246,114,111,177,79,44,57,23,117,127,20,134,44,71,113,200,31,226,30,19,163,38,75,55,84,213,6,164,203,75,28,53,84,190,89,178,98,207,65,94,68,0,14,155,110,165,5,169,38,254,87,241,233,1,98,215,32,215,26,25,4,115,8,188,89,37,71,195,153,187,21,118,63,102,66] := by
  rw [← slice_slice proofBytes 16432 1024 759 128 (by omega), segmentRead018]
  simp only [slice, segment018, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem leaf1_8Payload : slice proofBytes 17191 128 = octets [17,218,77,53,91,240,44,100,135,126,198,15,20,51,18,116,0,213,66,109,152,131,36,3,10,236,82,111,191,210,151,28,137,84,13,80,89,50,128,53,89,136,42,80,161,30,156,20,170,121,141,108,60,246,114,111,177,79,44,57,23,117,127,20,134,44,71,113,200,31,226,30,19,163,38,75,55,84,213,6,164,203,75,28,53,84,190,89,178,98,207,65,94,68,0,14,155,110,165,5,169,38,254,87,241,233,1,98,215,32,215,26,25,4,115,8,188,89,37,71,195,153,187,21,118,63,102,66] := by
  rw [leaf1_8PayloadPart0]
  all_goals apply eq_from_slices 2 64 _ _ (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega) (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega)
  all_goals intro i hi
  all_goals interval_cases i
  all_goals simp only [slice, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem leaf1_8SaltPart0 : slice proofBytes 17351 32 = octets [121,7,86,203,232,18,161,101,170,64,233,187,153,118,156,175,128,102,209,30,130,254,134,213,251,105,66,254,60,121,190,149] := by
  rw [← slice_slice proofBytes 16432 1024 919 32 (by omega), segmentRead018]
  simp only [slice, segment018, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem leaf1_8Salt : slice proofBytes 17351 32 = octets [121,7,86,203,232,18,161,101,170,64,233,187,153,118,156,175,128,102,209,30,130,254,134,213,251,105,66,254,60,121,190,149] := by
  rw [leaf1_8SaltPart0]
  all_goals apply eq_from_slices 2 64 _ _ (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega) (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega)
  all_goals intro i hi
  all_goals interval_cases i
  all_goals simp only [slice, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem tree1Leaf08_address : leaf pinnedParsed 1 8 = request0484 := by
  change BinMerkle32Leaf.leafInput 241 (slice (slice proofBytes 16711 832) 480 128) (slice (slice proofBytes 16711 832) 640 32) = _
  rw [slice_slice proofBytes 16711 832 480 128 (by omega), slice_slice proofBytes 16711 832 640 32 (by omega), leaf1_8Payload, leaf1_8Salt]
  unfold BinMerkle32Leaf.leafInput request0484
  all_goals apply eq_from_slices 4 64 _ _ (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega) (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega)
  all_goals intro i hi
  all_goals interval_cases i
  all_goals simp only [slice, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
#print axioms tree1Leaf08_address
end AspisRefine.Pinned
