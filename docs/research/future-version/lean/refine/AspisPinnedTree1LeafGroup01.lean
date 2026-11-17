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
theorem leaf1_17PayloadPart0 : slice proofBytes 24679 128 = octets [169,90,115,37,66,235,54,73,228,253,78,46,29,223,107,3,252,0,104,103,15,182,144,90,121,138,220,63,14,206,83,116,89,32,248,126,167,174,13,4,173,74,221,82,96,107,212,120,34,84,144,61,71,43,216,62,228,145,49,97,8,29,241,122,231,124,132,23,148,221,160,70,132,76,144,1,238,226,160,6,68,44,4,11,44,164,196,13,86,42,226,96,23,33,50,55,69,176,93,67,29,8,119,79,17,226,202,116,213,67,19,52,52,199,62,30,133,60,224,45,220,209,36,69,43,112,246,48] := by
  rw [← slice_slice proofBytes 24135 1024 544 128 (by omega), segmentRead028]
  simp only [slice, segment028, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem leaf1_17Payload : slice proofBytes 24679 128 = octets [169,90,115,37,66,235,54,73,228,253,78,46,29,223,107,3,252,0,104,103,15,182,144,90,121,138,220,63,14,206,83,116,89,32,248,126,167,174,13,4,173,74,221,82,96,107,212,120,34,84,144,61,71,43,216,62,228,145,49,97,8,29,241,122,231,124,132,23,148,221,160,70,132,76,144,1,238,226,160,6,68,44,4,11,44,164,196,13,86,42,226,96,23,33,50,55,69,176,93,67,29,8,119,79,17,226,202,116,213,67,19,52,52,199,62,30,133,60,224,45,220,209,36,69,43,112,246,48] := by
  rw [leaf1_17PayloadPart0]
  all_goals apply eq_from_slices 2 64 _ _ (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega) (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega)
  all_goals intro i hi
  all_goals interval_cases i
  all_goals simp only [slice, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem leaf1_17SaltPart0 : slice proofBytes 24839 32 = octets [234,80,176,48,188,25,209,193,246,221,85,101,138,11,77,164,105,220,138,82,203,10,65,155,65,126,221,76,74,55,184,29] := by
  rw [← slice_slice proofBytes 24135 1024 704 32 (by omega), segmentRead028]
  simp only [slice, segment028, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem leaf1_17Salt : slice proofBytes 24839 32 = octets [234,80,176,48,188,25,209,193,246,221,85,101,138,11,77,164,105,220,138,82,203,10,65,155,65,126,221,76,74,55,184,29] := by
  rw [leaf1_17SaltPart0]
  all_goals apply eq_from_slices 2 64 _ _ (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega) (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega)
  all_goals intro i hi
  all_goals interval_cases i
  all_goals simp only [slice, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem tree1Leaf17_address : leaf pinnedParsed 1 17 = request0469 := by
  change BinMerkle32Leaf.leafInput 241 (slice (slice proofBytes 24199 832) 480 128) (slice (slice proofBytes 24199 832) 640 32) = _
  rw [slice_slice proofBytes 24199 832 480 128 (by omega), slice_slice proofBytes 24199 832 640 32 (by omega), leaf1_17Payload, leaf1_17Salt]
  unfold BinMerkle32Leaf.leafInput request0469
  all_goals apply eq_from_slices 4 64 _ _ (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega) (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega)
  all_goals intro i hi
  all_goals interval_cases i
  all_goals simp only [slice, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
#print axioms tree1Leaf17_address
theorem leaf1_20PayloadPart0 : slice proofBytes 27175 32 = octets [84,206,119,61,254,137,136,97,75,178,207,101,252,19,56,22,19,81,146,70,80,140,149,41,250,207,149,60,163,68,240,45] := by
  rw [← slice_slice proofBytes 26183 1024 992 32 (by omega), segmentRead030]
  simp only [slice, segment030, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem leaf1_20PayloadPart1 : slice proofBytes 27207 96 = octets [93,21,59,49,76,41,129,63,39,227,167,69,126,247,72,82,253,236,215,105,189,31,81,91,188,211,226,24,180,151,42,71,152,82,156,95,139,205,163,36,115,140,3,95,155,167,128,83,38,34,132,26,69,26,37,122,234,9,238,111,197,206,135,53,147,45,250,101,205,233,123,42,235,92,56,106,254,37,57,122,19,152,12,108,38,50,135,7,143,195,81,60,170,133,62,94] := by
  rw [← slice_slice proofBytes 27207 1024 0 96 (by omega), segmentRead031]
  simp only [slice, segment031, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem leaf1_20Payload : slice proofBytes 27175 128 = octets [84,206,119,61,254,137,136,97,75,178,207,101,252,19,56,22,19,81,146,70,80,140,149,41,250,207,149,60,163,68,240,45,93,21,59,49,76,41,129,63,39,227,167,69,126,247,72,82,253,236,215,105,189,31,81,91,188,211,226,24,180,151,42,71,152,82,156,95,139,205,163,36,115,140,3,95,155,167,128,83,38,34,132,26,69,26,37,122,234,9,238,111,197,206,135,53,147,45,250,101,205,233,123,42,235,92,56,106,254,37,57,122,19,152,12,108,38,50,135,7,143,195,81,60,170,133,62,94] := by
  rw [slice_join proofBytes 27175 32 96]
  rw [leaf1_20PayloadPart0, leaf1_20PayloadPart1]
  all_goals apply eq_from_slices 2 64 _ _ (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega) (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega)
  all_goals intro i hi
  all_goals interval_cases i
  all_goals simp only [slice, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem leaf1_20SaltPart0 : slice proofBytes 27335 32 = octets [147,78,130,187,75,49,226,53,49,188,4,228,96,7,34,240,42,172,82,208,212,110,109,222,47,151,253,98,116,121,105,85] := by
  rw [← slice_slice proofBytes 27207 1024 128 32 (by omega), segmentRead031]
  simp only [slice, segment031, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem leaf1_20Salt : slice proofBytes 27335 32 = octets [147,78,130,187,75,49,226,53,49,188,4,228,96,7,34,240,42,172,82,208,212,110,109,222,47,151,253,98,116,121,105,85] := by
  rw [leaf1_20SaltPart0]
  all_goals apply eq_from_slices 2 64 _ _ (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega) (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega)
  all_goals intro i hi
  all_goals interval_cases i
  all_goals simp only [slice, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem tree1Leaf20_address : leaf pinnedParsed 1 20 = request0470 := by
  change BinMerkle32Leaf.leafInput 241 (slice (slice proofBytes 26695 832) 480 128) (slice (slice proofBytes 26695 832) 640 32) = _
  rw [slice_slice proofBytes 26695 832 480 128 (by omega), slice_slice proofBytes 26695 832 640 32 (by omega), leaf1_20Payload, leaf1_20Salt]
  unfold BinMerkle32Leaf.leafInput request0470
  all_goals apply eq_from_slices 4 64 _ _ (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega) (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega)
  all_goals intro i hi
  all_goals interval_cases i
  all_goals simp only [slice, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
#print axioms tree1Leaf20_address
theorem leaf1_5PayloadPart0 : slice proofBytes 14695 128 = octets [160,210,190,92,58,40,148,91,39,40,175,2,131,20,200,126,127,133,219,20,151,109,188,115,129,37,217,41,70,6,165,87,160,248,51,72,88,92,74,14,57,213,6,77,208,135,168,6,121,162,36,97,185,153,173,25,31,59,98,84,98,218,72,102,250,217,19,36,54,97,172,125,34,30,72,83,116,139,190,40,126,97,65,56,238,160,171,60,23,200,97,82,31,30,171,113,75,189,99,61,89,102,230,124,129,61,144,110,207,252,58,104,255,15,85,66,12,95,44,61,147,234,139,43,12,81,110,60] := by
  rw [← slice_slice proofBytes 14384 1024 311 128 (by omega), segmentRead016]
  simp only [slice, segment016, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem leaf1_5Payload : slice proofBytes 14695 128 = octets [160,210,190,92,58,40,148,91,39,40,175,2,131,20,200,126,127,133,219,20,151,109,188,115,129,37,217,41,70,6,165,87,160,248,51,72,88,92,74,14,57,213,6,77,208,135,168,6,121,162,36,97,185,153,173,25,31,59,98,84,98,218,72,102,250,217,19,36,54,97,172,125,34,30,72,83,116,139,190,40,126,97,65,56,238,160,171,60,23,200,97,82,31,30,171,113,75,189,99,61,89,102,230,124,129,61,144,110,207,252,58,104,255,15,85,66,12,95,44,61,147,234,139,43,12,81,110,60] := by
  rw [leaf1_5PayloadPart0]
  all_goals apply eq_from_slices 2 64 _ _ (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega) (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega)
  all_goals intro i hi
  all_goals interval_cases i
  all_goals simp only [slice, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem leaf1_5SaltPart0 : slice proofBytes 14855 32 = octets [157,147,3,253,58,22,165,194,41,104,254,183,74,108,24,243,181,124,241,154,46,133,204,42,37,165,169,155,50,68,5,249] := by
  rw [← slice_slice proofBytes 14384 1024 471 32 (by omega), segmentRead016]
  simp only [slice, segment016, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem leaf1_5Salt : slice proofBytes 14855 32 = octets [157,147,3,253,58,22,165,194,41,104,254,183,74,108,24,243,181,124,241,154,46,133,204,42,37,165,169,155,50,68,5,249] := by
  rw [leaf1_5SaltPart0]
  all_goals apply eq_from_slices 2 64 _ _ (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega) (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega)
  all_goals intro i hi
  all_goals interval_cases i
  all_goals simp only [slice, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem tree1Leaf05_address : leaf pinnedParsed 1 5 = request0471 := by
  change BinMerkle32Leaf.leafInput 241 (slice (slice proofBytes 14215 832) 480 128) (slice (slice proofBytes 14215 832) 640 32) = _
  rw [slice_slice proofBytes 14215 832 480 128 (by omega), slice_slice proofBytes 14215 832 640 32 (by omega), leaf1_5Payload, leaf1_5Salt]
  unfold BinMerkle32Leaf.leafInput request0471
  all_goals apply eq_from_slices 4 64 _ _ (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega) (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega)
  all_goals intro i hi
  all_goals interval_cases i
  all_goals simp only [slice, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
#print axioms tree1Leaf05_address
theorem leaf1_18PayloadPart0 : slice proofBytes 25511 128 = octets [252,212,1,31,34,53,32,96,92,141,82,85,148,134,33,46,114,112,47,84,132,228,155,62,64,106,30,104,70,110,203,87,222,67,174,63,91,138,146,111,245,114,70,83,51,99,154,25,104,179,15,105,161,47,132,80,6,150,95,1,96,96,41,29,180,76,1,100,254,234,36,38,151,42,119,34,141,41,218,82,131,144,17,71,165,213,171,57,3,167,208,6,172,183,158,15,226,29,18,80,200,88,151,85,76,157,156,86,248,143,73,65,214,139,220,96,150,187,125,93,145,106,67,49,105,18,165,63] := by
  rw [← slice_slice proofBytes 25159 1024 352 128 (by omega), segmentRead029]
  simp only [slice, segment029, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem leaf1_18Payload : slice proofBytes 25511 128 = octets [252,212,1,31,34,53,32,96,92,141,82,85,148,134,33,46,114,112,47,84,132,228,155,62,64,106,30,104,70,110,203,87,222,67,174,63,91,138,146,111,245,114,70,83,51,99,154,25,104,179,15,105,161,47,132,80,6,150,95,1,96,96,41,29,180,76,1,100,254,234,36,38,151,42,119,34,141,41,218,82,131,144,17,71,165,213,171,57,3,167,208,6,172,183,158,15,226,29,18,80,200,88,151,85,76,157,156,86,248,143,73,65,214,139,220,96,150,187,125,93,145,106,67,49,105,18,165,63] := by
  rw [leaf1_18PayloadPart0]
  all_goals apply eq_from_slices 2 64 _ _ (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega) (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega)
  all_goals intro i hi
  all_goals interval_cases i
  all_goals simp only [slice, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem leaf1_18SaltPart0 : slice proofBytes 25671 32 = octets [219,164,120,254,171,96,187,140,120,251,132,245,29,107,118,202,61,20,7,5,185,8,162,18,11,167,84,97,95,8,119,183] := by
  rw [← slice_slice proofBytes 25159 1024 512 32 (by omega), segmentRead029]
  simp only [slice, segment029, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem leaf1_18Salt : slice proofBytes 25671 32 = octets [219,164,120,254,171,96,187,140,120,251,132,245,29,107,118,202,61,20,7,5,185,8,162,18,11,167,84,97,95,8,119,183] := by
  rw [leaf1_18SaltPart0]
  all_goals apply eq_from_slices 2 64 _ _ (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega) (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega)
  all_goals intro i hi
  all_goals interval_cases i
  all_goals simp only [slice, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem tree1Leaf18_address : leaf pinnedParsed 1 18 = request0472 := by
  change BinMerkle32Leaf.leafInput 241 (slice (slice proofBytes 25031 832) 480 128) (slice (slice proofBytes 25031 832) 640 32) = _
  rw [slice_slice proofBytes 25031 832 480 128 (by omega), slice_slice proofBytes 25031 832 640 32 (by omega), leaf1_18Payload, leaf1_18Salt]
  unfold BinMerkle32Leaf.leafInput request0472
  all_goals apply eq_from_slices 4 64 _ _ (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega) (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega)
  all_goals intro i hi
  all_goals interval_cases i
  all_goals simp only [slice, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
#print axioms tree1Leaf18_address
end AspisRefine.Pinned
