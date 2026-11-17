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
theorem leaf2_17PayloadPart0 : slice proofBytes 24871 128 = octets [184,30,166,36,126,209,54,16,2,94,103,120,27,241,201,88,237,82,240,116,132,29,22,14,252,21,227,35,240,240,48,91,180,186,38,124,186,140,222,50,145,104,159,42,83,226,238,48,139,187,245,3,204,171,225,14,118,31,154,8,250,17,112,17,251,87,154,71,58,27,69,73,229,105,78,14,4,82,150,111,145,248,19,95,84,48,107,25,237,156,224,64,0,33,204,118,159,49,32,108,161,34,151,106,111,118,40,90,92,134,165,105,95,190,4,68,246,96,176,110,239,53,84,49,88,5,121,67] := by
  rw [← slice_slice proofBytes 24135 1024 736 128 (by omega), segmentRead028]
  simp only [slice, segment028, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem leaf2_17Payload : slice proofBytes 24871 128 = octets [184,30,166,36,126,209,54,16,2,94,103,120,27,241,201,88,237,82,240,116,132,29,22,14,252,21,227,35,240,240,48,91,180,186,38,124,186,140,222,50,145,104,159,42,83,226,238,48,139,187,245,3,204,171,225,14,118,31,154,8,250,17,112,17,251,87,154,71,58,27,69,73,229,105,78,14,4,82,150,111,145,248,19,95,84,48,107,25,237,156,224,64,0,33,204,118,159,49,32,108,161,34,151,106,111,118,40,90,92,134,165,105,95,190,4,68,246,96,176,110,239,53,84,49,88,5,121,67] := by
  rw [leaf2_17PayloadPart0]
  all_goals apply eq_from_slices 2 64 _ _ (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega) (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega)
  all_goals intro i hi
  all_goals interval_cases i
  all_goals simp only [slice, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem leaf2_17SaltPart0 : slice proofBytes 24999 32 = octets [160,27,180,173,252,182,119,187,254,30,196,213,105,79,83,34,35,45,101,172,123,24,209,58,5,80,149,10,127,198,191,96] := by
  rw [← slice_slice proofBytes 24135 1024 864 32 (by omega), segmentRead028]
  simp only [slice, segment028, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem leaf2_17Salt : slice proofBytes 24999 32 = octets [160,27,180,173,252,182,119,187,254,30,196,213,105,79,83,34,35,45,101,172,123,24,209,58,5,80,149,10,127,198,191,96] := by
  rw [leaf2_17SaltPart0]
  all_goals apply eq_from_slices 2 64 _ _ (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega) (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega)
  all_goals intro i hi
  all_goals interval_cases i
  all_goals simp only [slice, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem tree2Leaf17_address : leaf pinnedParsed 2 17 = request0798 := by
  change BinMerkle32Leaf.leafInput 114 (slice (slice proofBytes 24199 832) 672 128) (slice (slice proofBytes 24199 832) 800 32) = _
  rw [slice_slice proofBytes 24199 832 672 128 (by omega), slice_slice proofBytes 24199 832 800 32 (by omega), leaf2_17Payload, leaf2_17Salt]
  unfold BinMerkle32Leaf.leafInput request0798
  all_goals apply eq_from_slices 4 64 _ _ (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega) (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega)
  all_goals intro i hi
  all_goals interval_cases i
  all_goals simp only [slice, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
#print axioms tree2Leaf17_address
theorem leaf2_20PayloadPart0 : slice proofBytes 27367 128 = octets [111,254,29,112,92,54,188,61,58,247,177,3,8,75,197,30,105,41,167,61,160,30,117,125,231,91,192,10,238,185,65,12,215,207,100,77,15,245,150,82,137,6,67,47,77,114,8,24,73,59,123,55,119,179,25,115,134,78,223,68,246,113,70,110,168,202,22,48,128,117,254,45,137,132,135,98,60,83,113,39,30,245,50,110,177,129,134,69,222,161,14,61,208,138,110,53,250,102,228,122,51,238,68,2,69,94,29,39,190,13,185,76,47,79,225,52,109,215,94,85,249,203,43,74,53,30,116,24] := by
  rw [← slice_slice proofBytes 27207 1024 160 128 (by omega), segmentRead031]
  simp only [slice, segment031, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem leaf2_20Payload : slice proofBytes 27367 128 = octets [111,254,29,112,92,54,188,61,58,247,177,3,8,75,197,30,105,41,167,61,160,30,117,125,231,91,192,10,238,185,65,12,215,207,100,77,15,245,150,82,137,6,67,47,77,114,8,24,73,59,123,55,119,179,25,115,134,78,223,68,246,113,70,110,168,202,22,48,128,117,254,45,137,132,135,98,60,83,113,39,30,245,50,110,177,129,134,69,222,161,14,61,208,138,110,53,250,102,228,122,51,238,68,2,69,94,29,39,190,13,185,76,47,79,225,52,109,215,94,85,249,203,43,74,53,30,116,24] := by
  rw [leaf2_20PayloadPart0]
  all_goals apply eq_from_slices 2 64 _ _ (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega) (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega)
  all_goals intro i hi
  all_goals interval_cases i
  all_goals simp only [slice, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem leaf2_20SaltPart0 : slice proofBytes 27495 32 = octets [121,161,158,145,49,111,111,66,20,191,44,184,206,147,231,106,107,15,102,80,188,187,121,44,199,93,179,197,115,145,152,251] := by
  rw [← slice_slice proofBytes 27207 1024 288 32 (by omega), segmentRead031]
  simp only [slice, segment031, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem leaf2_20Salt : slice proofBytes 27495 32 = octets [121,161,158,145,49,111,111,66,20,191,44,184,206,147,231,106,107,15,102,80,188,187,121,44,199,93,179,197,115,145,152,251] := by
  rw [leaf2_20SaltPart0]
  all_goals apply eq_from_slices 2 64 _ _ (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega) (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega)
  all_goals intro i hi
  all_goals interval_cases i
  all_goals simp only [slice, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem tree2Leaf20_address : leaf pinnedParsed 2 20 = request0799 := by
  change BinMerkle32Leaf.leafInput 114 (slice (slice proofBytes 26695 832) 672 128) (slice (slice proofBytes 26695 832) 800 32) = _
  rw [slice_slice proofBytes 26695 832 672 128 (by omega), slice_slice proofBytes 26695 832 800 32 (by omega), leaf2_20Payload, leaf2_20Salt]
  unfold BinMerkle32Leaf.leafInput request0799
  all_goals apply eq_from_slices 4 64 _ _ (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega) (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega)
  all_goals intro i hi
  all_goals interval_cases i
  all_goals simp only [slice, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
#print axioms tree2Leaf20_address
theorem leaf2_5PayloadPart0 : slice proofBytes 14887 128 = octets [221,67,160,100,72,92,128,32,39,37,181,69,155,24,152,120,6,10,189,42,139,82,169,104,75,253,203,62,76,231,136,3,94,111,84,66,120,223,119,118,244,37,37,64,242,89,216,26,143,49,157,63,245,183,178,111,227,78,111,71,82,105,191,41,192,215,119,30,1,32,57,66,54,173,173,118,169,119,246,52,227,63,78,15,3,45,75,12,218,15,16,114,65,20,80,23,201,95,27,99,98,118,218,122,219,192,92,46,137,220,145,43,59,171,250,56,213,9,164,115,24,136,192,81,129,41,12,46] := by
  rw [← slice_slice proofBytes 14384 1024 503 128 (by omega), segmentRead016]
  simp only [slice, segment016, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem leaf2_5Payload : slice proofBytes 14887 128 = octets [221,67,160,100,72,92,128,32,39,37,181,69,155,24,152,120,6,10,189,42,139,82,169,104,75,253,203,62,76,231,136,3,94,111,84,66,120,223,119,118,244,37,37,64,242,89,216,26,143,49,157,63,245,183,178,111,227,78,111,71,82,105,191,41,192,215,119,30,1,32,57,66,54,173,173,118,169,119,246,52,227,63,78,15,3,45,75,12,218,15,16,114,65,20,80,23,201,95,27,99,98,118,218,122,219,192,92,46,137,220,145,43,59,171,250,56,213,9,164,115,24,136,192,81,129,41,12,46] := by
  rw [leaf2_5PayloadPart0]
  all_goals apply eq_from_slices 2 64 _ _ (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega) (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega)
  all_goals intro i hi
  all_goals interval_cases i
  all_goals simp only [slice, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem leaf2_5SaltPart0 : slice proofBytes 15015 32 = octets [209,174,21,216,126,47,118,219,5,19,88,52,40,78,156,198,29,65,11,163,191,57,178,66,240,195,210,192,116,50,129,40] := by
  rw [← slice_slice proofBytes 14384 1024 631 32 (by omega), segmentRead016]
  simp only [slice, segment016, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem leaf2_5Salt : slice proofBytes 15015 32 = octets [209,174,21,216,126,47,118,219,5,19,88,52,40,78,156,198,29,65,11,163,191,57,178,66,240,195,210,192,116,50,129,40] := by
  rw [leaf2_5SaltPart0]
  all_goals apply eq_from_slices 2 64 _ _ (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega) (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega)
  all_goals intro i hi
  all_goals interval_cases i
  all_goals simp only [slice, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem tree2Leaf05_address : leaf pinnedParsed 2 5 = request0800 := by
  change BinMerkle32Leaf.leafInput 114 (slice (slice proofBytes 14215 832) 672 128) (slice (slice proofBytes 14215 832) 800 32) = _
  rw [slice_slice proofBytes 14215 832 672 128 (by omega), slice_slice proofBytes 14215 832 800 32 (by omega), leaf2_5Payload, leaf2_5Salt]
  unfold BinMerkle32Leaf.leafInput request0800
  all_goals apply eq_from_slices 4 64 _ _ (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega) (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega)
  all_goals intro i hi
  all_goals interval_cases i
  all_goals simp only [slice, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
#print axioms tree2Leaf05_address
theorem leaf2_18PayloadPart0 : slice proofBytes 25703 128 = octets [135,251,34,91,67,163,83,16,49,33,86,10,216,140,192,98,225,35,55,54,54,86,109,120,251,219,65,89,118,249,65,4,31,247,153,38,88,65,96,13,155,210,173,103,26,91,181,21,87,160,86,66,183,111,112,91,11,65,251,111,158,18,115,106,241,161,189,55,245,8,236,37,161,149,47,124,157,180,117,113,125,8,127,29,99,112,216,65,73,17,218,30,138,132,17,122,126,245,235,108,126,186,77,30,70,68,219,27,28,52,220,45,78,16,42,75,55,209,100,58,47,67,69,110,215,133,19,50] := by
  rw [← slice_slice proofBytes 25159 1024 544 128 (by omega), segmentRead029]
  simp only [slice, segment029, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem leaf2_18Payload : slice proofBytes 25703 128 = octets [135,251,34,91,67,163,83,16,49,33,86,10,216,140,192,98,225,35,55,54,54,86,109,120,251,219,65,89,118,249,65,4,31,247,153,38,88,65,96,13,155,210,173,103,26,91,181,21,87,160,86,66,183,111,112,91,11,65,251,111,158,18,115,106,241,161,189,55,245,8,236,37,161,149,47,124,157,180,117,113,125,8,127,29,99,112,216,65,73,17,218,30,138,132,17,122,126,245,235,108,126,186,77,30,70,68,219,27,28,52,220,45,78,16,42,75,55,209,100,58,47,67,69,110,215,133,19,50] := by
  rw [leaf2_18PayloadPart0]
  all_goals apply eq_from_slices 2 64 _ _ (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega) (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega)
  all_goals intro i hi
  all_goals interval_cases i
  all_goals simp only [slice, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem leaf2_18SaltPart0 : slice proofBytes 25831 32 = octets [237,16,46,52,248,96,65,238,112,205,166,111,36,94,19,54,193,1,66,103,255,193,59,208,22,129,203,47,198,205,120,116] := by
  rw [← slice_slice proofBytes 25159 1024 672 32 (by omega), segmentRead029]
  simp only [slice, segment029, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem leaf2_18Salt : slice proofBytes 25831 32 = octets [237,16,46,52,248,96,65,238,112,205,166,111,36,94,19,54,193,1,66,103,255,193,59,208,22,129,203,47,198,205,120,116] := by
  rw [leaf2_18SaltPart0]
  all_goals apply eq_from_slices 2 64 _ _ (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega) (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega)
  all_goals intro i hi
  all_goals interval_cases i
  all_goals simp only [slice, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem tree2Leaf18_address : leaf pinnedParsed 2 18 = request0801 := by
  change BinMerkle32Leaf.leafInput 114 (slice (slice proofBytes 25031 832) 672 128) (slice (slice proofBytes 25031 832) 800 32) = _
  rw [slice_slice proofBytes 25031 832 672 128 (by omega), slice_slice proofBytes 25031 832 800 32 (by omega), leaf2_18Payload, leaf2_18Salt]
  unfold BinMerkle32Leaf.leafInput request0801
  all_goals apply eq_from_slices 4 64 _ _ (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega) (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega)
  all_goals intro i hi
  all_goals interval_cases i
  all_goals simp only [slice, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
#print axioms tree2Leaf18_address
end AspisRefine.Pinned
