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
theorem leaf2_10PayloadPart0 : slice proofBytes 19047 128 = octets [93,238,31,7,32,234,145,19,208,141,254,52,198,212,85,68,106,72,107,100,3,98,157,47,156,239,78,57,199,63,236,78,165,191,95,8,118,134,88,115,6,164,126,38,35,154,90,124,212,243,68,46,7,198,132,47,88,220,155,48,120,73,214,79,43,27,2,75,163,3,245,60,100,177,91,55,201,29,203,13,105,150,167,99,145,18,67,64,233,116,68,55,205,127,109,74,148,235,103,72,193,63,252,62,129,80,15,78,113,251,31,59,192,84,55,46,118,81,182,48,31,79,117,32,6,112,56,1] := by
  rw [← slice_slice proofBytes 19015 1024 32 128 (by omega), segmentRead023]
  simp only [slice, segment023, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem leaf2_10Payload : slice proofBytes 19047 128 = octets [93,238,31,7,32,234,145,19,208,141,254,52,198,212,85,68,106,72,107,100,3,98,157,47,156,239,78,57,199,63,236,78,165,191,95,8,118,134,88,115,6,164,126,38,35,154,90,124,212,243,68,46,7,198,132,47,88,220,155,48,120,73,214,79,43,27,2,75,163,3,245,60,100,177,91,55,201,29,203,13,105,150,167,99,145,18,67,64,233,116,68,55,205,127,109,74,148,235,103,72,193,63,252,62,129,80,15,78,113,251,31,59,192,84,55,46,118,81,182,48,31,79,117,32,6,112,56,1] := by
  rw [leaf2_10PayloadPart0]
  all_goals apply eq_from_slices 2 64 _ _ (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega) (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega)
  all_goals intro i hi
  all_goals interval_cases i
  all_goals simp only [slice, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem leaf2_10SaltPart0 : slice proofBytes 19175 32 = octets [202,227,99,69,71,135,181,216,209,225,12,5,230,133,121,179,253,59,91,53,110,238,175,55,87,156,68,113,220,188,72,37] := by
  rw [← slice_slice proofBytes 19015 1024 160 32 (by omega), segmentRead023]
  simp only [slice, segment023, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem leaf2_10Salt : slice proofBytes 19175 32 = octets [202,227,99,69,71,135,181,216,209,225,12,5,230,133,121,179,253,59,91,53,110,238,175,55,87,156,68,113,220,188,72,37] := by
  rw [leaf2_10SaltPart0]
  all_goals apply eq_from_slices 2 64 _ _ (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega) (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega)
  all_goals intro i hi
  all_goals interval_cases i
  all_goals simp only [slice, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem tree2Leaf10_address : leaf pinnedParsed 2 10 = request0794 := by
  change BinMerkle32Leaf.leafInput 114 (slice (slice proofBytes 18375 832) 672 128) (slice (slice proofBytes 18375 832) 800 32) = _
  rw [slice_slice proofBytes 18375 832 672 128 (by omega), slice_slice proofBytes 18375 832 800 32 (by omega), leaf2_10Payload, leaf2_10Salt]
  unfold BinMerkle32Leaf.leafInput request0794
  all_goals apply eq_from_slices 4 64 _ _ (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega) (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega)
  all_goals intro i hi
  all_goals interval_cases i
  all_goals simp only [slice, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
#print axioms tree2Leaf10_address
theorem leaf2_2PayloadPart0 : slice proofBytes 12391 128 = octets [243,233,122,106,31,58,162,6,182,230,124,25,182,93,89,97,187,113,75,115,199,178,228,18,245,6,84,27,91,204,36,12,72,70,6,49,41,37,136,58,140,18,89,109,11,32,69,46,185,196,113,99,36,213,83,37,232,56,122,48,118,176,127,85,100,250,62,122,99,68,30,93,238,189,49,97,250,71,174,55,187,10,186,118,238,121,0,107,13,106,118,35,193,76,203,67,50,90,78,121,157,169,83,0,7,70,143,33,226,200,13,46,206,229,45,73,81,216,59,84,75,40,194,92,135,0,248,120] := by
  rw [← slice_slice proofBytes 12336 1024 55 128 (by omega), segmentRead014]
  simp only [slice, segment014, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem leaf2_2Payload : slice proofBytes 12391 128 = octets [243,233,122,106,31,58,162,6,182,230,124,25,182,93,89,97,187,113,75,115,199,178,228,18,245,6,84,27,91,204,36,12,72,70,6,49,41,37,136,58,140,18,89,109,11,32,69,46,185,196,113,99,36,213,83,37,232,56,122,48,118,176,127,85,100,250,62,122,99,68,30,93,238,189,49,97,250,71,174,55,187,10,186,118,238,121,0,107,13,106,118,35,193,76,203,67,50,90,78,121,157,169,83,0,7,70,143,33,226,200,13,46,206,229,45,73,81,216,59,84,75,40,194,92,135,0,248,120] := by
  rw [leaf2_2PayloadPart0]
  all_goals apply eq_from_slices 2 64 _ _ (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega) (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega)
  all_goals intro i hi
  all_goals interval_cases i
  all_goals simp only [slice, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem leaf2_2SaltPart0 : slice proofBytes 12519 32 = octets [65,74,71,249,235,81,4,46,224,204,212,236,52,217,177,142,94,161,214,65,234,3,9,130,207,155,122,158,112,175,33,208] := by
  rw [← slice_slice proofBytes 12336 1024 183 32 (by omega), segmentRead014]
  simp only [slice, segment014, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem leaf2_2Salt : slice proofBytes 12519 32 = octets [65,74,71,249,235,81,4,46,224,204,212,236,52,217,177,142,94,161,214,65,234,3,9,130,207,155,122,158,112,175,33,208] := by
  rw [leaf2_2SaltPart0]
  all_goals apply eq_from_slices 2 64 _ _ (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega) (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega)
  all_goals intro i hi
  all_goals interval_cases i
  all_goals simp only [slice, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem tree2Leaf02_address : leaf pinnedParsed 2 2 = request0795 := by
  change BinMerkle32Leaf.leafInput 114 (slice (slice proofBytes 11719 832) 672 128) (slice (slice proofBytes 11719 832) 800 32) = _
  rw [slice_slice proofBytes 11719 832 672 128 (by omega), slice_slice proofBytes 11719 832 800 32 (by omega), leaf2_2Payload, leaf2_2Salt]
  unfold BinMerkle32Leaf.leafInput request0795
  all_goals apply eq_from_slices 4 64 _ _ (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega) (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega)
  all_goals intro i hi
  all_goals interval_cases i
  all_goals simp only [slice, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
#print axioms tree2Leaf02_address
theorem leaf2_3PayloadPart0 : slice proofBytes 13223 128 = octets [107,40,23,31,254,226,69,114,255,123,161,65,137,15,15,84,53,29,43,33,96,108,88,93,181,202,160,119,35,220,189,30,123,153,65,73,249,58,52,86,132,77,29,50,203,79,142,122,244,214,14,17,124,89,163,7,197,108,103,6,79,122,63,7,110,25,241,74,251,145,153,39,89,12,33,122,153,5,218,5,234,132,77,51,37,224,217,47,28,156,172,19,122,107,198,87,74,225,255,48,127,152,96,77,106,115,147,57,71,81,127,58,247,194,139,93,39,194,42,121,248,73,46,35,4,225,99,41] := by
  rw [← slice_slice proofBytes 12336 1024 887 128 (by omega), segmentRead014]
  simp only [slice, segment014, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem leaf2_3Payload : slice proofBytes 13223 128 = octets [107,40,23,31,254,226,69,114,255,123,161,65,137,15,15,84,53,29,43,33,96,108,88,93,181,202,160,119,35,220,189,30,123,153,65,73,249,58,52,86,132,77,29,50,203,79,142,122,244,214,14,17,124,89,163,7,197,108,103,6,79,122,63,7,110,25,241,74,251,145,153,39,89,12,33,122,153,5,218,5,234,132,77,51,37,224,217,47,28,156,172,19,122,107,198,87,74,225,255,48,127,152,96,77,106,115,147,57,71,81,127,58,247,194,139,93,39,194,42,121,248,73,46,35,4,225,99,41] := by
  rw [leaf2_3PayloadPart0]
  all_goals apply eq_from_slices 2 64 _ _ (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega) (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega)
  all_goals intro i hi
  all_goals interval_cases i
  all_goals simp only [slice, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem leaf2_3SaltPart0 : slice proofBytes 13351 9 = octets [214,162,244,80,88,53,239,36,108] := by
  rw [← slice_slice proofBytes 12336 1024 1015 9 (by omega), segmentRead014]
  simp only [slice, segment014, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem leaf2_3SaltPart1 : slice proofBytes 13360 23 = octets [157,161,67,149,36,132,133,199,12,185,143,38,185,89,129,237,234,189,247,210,165,148,172] := by
  rw [← slice_slice proofBytes 13360 1024 0 23 (by omega), segmentRead015]
  simp only [slice, segment015, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem leaf2_3Salt : slice proofBytes 13351 32 = octets [214,162,244,80,88,53,239,36,108,157,161,67,149,36,132,133,199,12,185,143,38,185,89,129,237,234,189,247,210,165,148,172] := by
  rw [slice_join proofBytes 13351 9 23]
  rw [leaf2_3SaltPart0, leaf2_3SaltPart1]
  all_goals apply eq_from_slices 2 64 _ _ (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega) (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega)
  all_goals intro i hi
  all_goals interval_cases i
  all_goals simp only [slice, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem tree2Leaf03_address : leaf pinnedParsed 2 3 = request0796 := by
  change BinMerkle32Leaf.leafInput 114 (slice (slice proofBytes 12551 832) 672 128) (slice (slice proofBytes 12551 832) 800 32) = _
  rw [slice_slice proofBytes 12551 832 672 128 (by omega), slice_slice proofBytes 12551 832 800 32 (by omega), leaf2_3Payload, leaf2_3Salt]
  unfold BinMerkle32Leaf.leafInput request0796
  all_goals apply eq_from_slices 4 64 _ _ (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega) (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega)
  all_goals intro i hi
  all_goals interval_cases i
  all_goals simp only [slice, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
#print axioms tree2Leaf03_address
theorem leaf2_0PayloadPart0 : slice proofBytes 10727 128 = octets [131,2,131,97,200,74,202,44,201,165,177,7,113,172,138,42,18,111,161,108,38,201,117,87,12,129,17,88,169,216,161,50,228,215,238,48,102,79,65,62,51,218,73,8,220,187,73,37,192,160,85,36,247,92,7,107,26,19,10,40,164,2,217,49,30,212,71,110,21,146,162,113,158,96,48,114,49,195,76,12,140,232,236,90,11,251,69,67,255,93,229,126,90,50,16,35,68,21,161,123,77,206,97,125,188,43,55,102,66,187,72,39,58,58,242,57,62,54,94,53,126,191,97,60,152,15,57,115] := by
  rw [← slice_slice proofBytes 10288 1024 439 128 (by omega), segmentRead012]
  simp only [slice, segment012, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem leaf2_0Payload : slice proofBytes 10727 128 = octets [131,2,131,97,200,74,202,44,201,165,177,7,113,172,138,42,18,111,161,108,38,201,117,87,12,129,17,88,169,216,161,50,228,215,238,48,102,79,65,62,51,218,73,8,220,187,73,37,192,160,85,36,247,92,7,107,26,19,10,40,164,2,217,49,30,212,71,110,21,146,162,113,158,96,48,114,49,195,76,12,140,232,236,90,11,251,69,67,255,93,229,126,90,50,16,35,68,21,161,123,77,206,97,125,188,43,55,102,66,187,72,39,58,58,242,57,62,54,94,53,126,191,97,60,152,15,57,115] := by
  rw [leaf2_0PayloadPart0]
  all_goals apply eq_from_slices 2 64 _ _ (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega) (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega)
  all_goals intro i hi
  all_goals interval_cases i
  all_goals simp only [slice, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem leaf2_0SaltPart0 : slice proofBytes 10855 32 = octets [178,121,120,7,233,89,238,38,176,122,130,50,162,78,72,225,185,121,217,187,131,34,75,39,64,165,159,239,255,11,119,144] := by
  rw [← slice_slice proofBytes 10288 1024 567 32 (by omega), segmentRead012]
  simp only [slice, segment012, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem leaf2_0Salt : slice proofBytes 10855 32 = octets [178,121,120,7,233,89,238,38,176,122,130,50,162,78,72,225,185,121,217,187,131,34,75,39,64,165,159,239,255,11,119,144] := by
  rw [leaf2_0SaltPart0]
  all_goals apply eq_from_slices 2 64 _ _ (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega) (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega)
  all_goals intro i hi
  all_goals interval_cases i
  all_goals simp only [slice, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem tree2Leaf00_address : leaf pinnedParsed 2 0 = request0797 := by
  change BinMerkle32Leaf.leafInput 114 (slice (slice proofBytes 10055 832) 672 128) (slice (slice proofBytes 10055 832) 800 32) = _
  rw [slice_slice proofBytes 10055 832 672 128 (by omega), slice_slice proofBytes 10055 832 800 32 (by omega), leaf2_0Payload, leaf2_0Salt]
  unfold BinMerkle32Leaf.leafInput request0797
  all_goals apply eq_from_slices 4 64 _ _ (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega) (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega)
  all_goals intro i hi
  all_goals interval_cases i
  all_goals simp only [slice, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
#print axioms tree2Leaf00_address
end AspisRefine.Pinned
