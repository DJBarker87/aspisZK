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
theorem leaf2_21PayloadPart0 : slice proofBytes 28199 32 = octets [41,174,242,100,179,18,75,80,107,205,148,112,198,86,116,80,94,184,21,83,200,179,156,77,240,107,254,34,51,70,140,4] := by
  rw [← slice_slice proofBytes 27207 1024 992 32 (by omega), segmentRead031]
  simp only [slice, segment031, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem leaf2_21PayloadPart1 : slice proofBytes 28231 96 = octets [214,62,185,30,56,243,23,125,63,148,63,122,23,166,134,90,134,180,231,5,95,69,76,36,30,154,102,98,150,158,110,16,233,68,1,23,74,0,168,106,52,44,60,21,144,138,233,105,28,100,179,71,235,30,241,31,182,236,184,19,139,40,250,109,53,192,31,3,105,50,38,16,149,56,140,1,45,242,19,33,129,134,187,63,7,137,161,85,163,239,56,64,48,18,253,87] := by
  rw [← slice_slice proofBytes 28231 128 0 96 (by omega), segmentRead032]
  simp only [slice, segment032, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem leaf2_21Payload : slice proofBytes 28199 128 = octets [41,174,242,100,179,18,75,80,107,205,148,112,198,86,116,80,94,184,21,83,200,179,156,77,240,107,254,34,51,70,140,4,214,62,185,30,56,243,23,125,63,148,63,122,23,166,134,90,134,180,231,5,95,69,76,36,30,154,102,98,150,158,110,16,233,68,1,23,74,0,168,106,52,44,60,21,144,138,233,105,28,100,179,71,235,30,241,31,182,236,184,19,139,40,250,109,53,192,31,3,105,50,38,16,149,56,140,1,45,242,19,33,129,134,187,63,7,137,161,85,163,239,56,64,48,18,253,87] := by
  rw [slice_join proofBytes 28199 32 96]
  rw [leaf2_21PayloadPart0, leaf2_21PayloadPart1]
  all_goals apply eq_from_slices 2 64 _ _ (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega) (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega)
  all_goals intro i hi
  all_goals interval_cases i
  all_goals simp only [slice, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem leaf2_21SaltPart0 : slice proofBytes 28327 32 = octets [89,41,132,137,1,210,216,185,244,206,158,28,21,229,245,64,195,87,53,121,131,68,7,53,154,140,4,98,54,219,65,93] := by
  rw [← slice_slice proofBytes 28231 128 96 32 (by omega), segmentRead032]
  simp only [slice, segment032, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem leaf2_21Salt : slice proofBytes 28327 32 = octets [89,41,132,137,1,210,216,185,244,206,158,28,21,229,245,64,195,87,53,121,131,68,7,53,154,140,4,98,54,219,65,93] := by
  rw [leaf2_21SaltPart0]
  all_goals apply eq_from_slices 2 64 _ _ (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega) (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega)
  all_goals intro i hi
  all_goals interval_cases i
  all_goals simp only [slice, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem tree2Leaf21_address : leaf pinnedParsed 2 21 = request0806 := by
  change BinMerkle32Leaf.leafInput 114 (slice (slice proofBytes 27527 832) 672 128) (slice (slice proofBytes 27527 832) 800 32) = _
  rw [slice_slice proofBytes 27527 832 672 128 (by omega), slice_slice proofBytes 27527 832 800 32 (by omega), leaf2_21Payload, leaf2_21Salt]
  unfold BinMerkle32Leaf.leafInput request0806
  all_goals apply eq_from_slices 4 64 _ _ (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega) (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega)
  all_goals intro i hi
  all_goals interval_cases i
  all_goals simp only [slice, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
#print axioms tree2Leaf21_address
theorem leaf2_6PayloadPart0 : slice proofBytes 15719 128 = octets [250,168,208,69,37,136,105,57,165,167,17,56,200,62,0,4,40,7,239,123,126,182,200,107,175,91,196,97,164,108,170,82,233,195,215,103,163,218,60,102,87,173,153,62,242,68,10,16,73,8,31,8,224,105,101,55,47,153,234,93,107,84,214,97,9,167,252,104,19,178,214,45,88,245,54,119,46,206,150,73,170,92,212,101,88,163,119,10,176,239,7,28,147,30,171,100,12,192,246,122,46,129,159,43,225,156,165,111,132,247,47,29,74,159,229,109,71,187,2,102,26,113,164,93,108,44,186,119] := by
  rw [← slice_slice proofBytes 15408 1024 311 128 (by omega), segmentRead017]
  simp only [slice, segment017, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem leaf2_6Payload : slice proofBytes 15719 128 = octets [250,168,208,69,37,136,105,57,165,167,17,56,200,62,0,4,40,7,239,123,126,182,200,107,175,91,196,97,164,108,170,82,233,195,215,103,163,218,60,102,87,173,153,62,242,68,10,16,73,8,31,8,224,105,101,55,47,153,234,93,107,84,214,97,9,167,252,104,19,178,214,45,88,245,54,119,46,206,150,73,170,92,212,101,88,163,119,10,176,239,7,28,147,30,171,100,12,192,246,122,46,129,159,43,225,156,165,111,132,247,47,29,74,159,229,109,71,187,2,102,26,113,164,93,108,44,186,119] := by
  rw [leaf2_6PayloadPart0]
  all_goals apply eq_from_slices 2 64 _ _ (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega) (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega)
  all_goals intro i hi
  all_goals interval_cases i
  all_goals simp only [slice, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem leaf2_6SaltPart0 : slice proofBytes 15847 32 = octets [245,218,18,99,195,184,214,223,12,25,181,180,91,165,228,150,188,23,85,171,219,252,157,254,165,238,203,186,24,51,72,248] := by
  rw [← slice_slice proofBytes 15408 1024 439 32 (by omega), segmentRead017]
  simp only [slice, segment017, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem leaf2_6Salt : slice proofBytes 15847 32 = octets [245,218,18,99,195,184,214,223,12,25,181,180,91,165,228,150,188,23,85,171,219,252,157,254,165,238,203,186,24,51,72,248] := by
  rw [leaf2_6SaltPart0]
  all_goals apply eq_from_slices 2 64 _ _ (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega) (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega)
  all_goals intro i hi
  all_goals interval_cases i
  all_goals simp only [slice, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem tree2Leaf06_address : leaf pinnedParsed 2 6 = request0807 := by
  change BinMerkle32Leaf.leafInput 114 (slice (slice proofBytes 15047 832) 672 128) (slice (slice proofBytes 15047 832) 800 32) = _
  rw [slice_slice proofBytes 15047 832 672 128 (by omega), slice_slice proofBytes 15047 832 800 32 (by omega), leaf2_6Payload, leaf2_6Salt]
  unfold BinMerkle32Leaf.leafInput request0807
  all_goals apply eq_from_slices 4 64 _ _ (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega) (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega)
  all_goals intro i hi
  all_goals interval_cases i
  all_goals simp only [slice, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
#print axioms tree2Leaf06_address
theorem leaf2_7PayloadPart0 : slice proofBytes 16551 128 = octets [148,89,128,3,245,120,109,8,116,12,124,118,62,81,227,1,194,123,69,80,100,48,197,3,99,248,159,119,155,98,255,23,190,239,195,122,34,11,178,6,227,62,166,3,80,107,142,73,88,95,244,107,170,187,175,90,155,201,99,80,247,220,162,84,182,162,246,89,221,141,160,106,181,193,249,65,60,163,233,38,250,194,216,25,57,70,227,84,92,82,127,112,240,163,6,104,147,188,211,13,12,62,88,95,31,193,242,101,143,172,38,57,71,216,42,114,121,245,57,2,24,206,111,85,239,118,179,115] := by
  rw [← slice_slice proofBytes 16432 1024 119 128 (by omega), segmentRead018]
  simp only [slice, segment018, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem leaf2_7Payload : slice proofBytes 16551 128 = octets [148,89,128,3,245,120,109,8,116,12,124,118,62,81,227,1,194,123,69,80,100,48,197,3,99,248,159,119,155,98,255,23,190,239,195,122,34,11,178,6,227,62,166,3,80,107,142,73,88,95,244,107,170,187,175,90,155,201,99,80,247,220,162,84,182,162,246,89,221,141,160,106,181,193,249,65,60,163,233,38,250,194,216,25,57,70,227,84,92,82,127,112,240,163,6,104,147,188,211,13,12,62,88,95,31,193,242,101,143,172,38,57,71,216,42,114,121,245,57,2,24,206,111,85,239,118,179,115] := by
  rw [leaf2_7PayloadPart0]
  all_goals apply eq_from_slices 2 64 _ _ (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega) (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega)
  all_goals intro i hi
  all_goals interval_cases i
  all_goals simp only [slice, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem leaf2_7SaltPart0 : slice proofBytes 16679 32 = octets [134,118,127,108,201,180,95,138,14,79,180,237,93,225,61,230,201,66,214,245,14,231,110,251,64,101,162,62,86,166,235,87] := by
  rw [← slice_slice proofBytes 16432 1024 247 32 (by omega), segmentRead018]
  simp only [slice, segment018, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem leaf2_7Salt : slice proofBytes 16679 32 = octets [134,118,127,108,201,180,95,138,14,79,180,237,93,225,61,230,201,66,214,245,14,231,110,251,64,101,162,62,86,166,235,87] := by
  rw [leaf2_7SaltPart0]
  all_goals apply eq_from_slices 2 64 _ _ (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega) (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega)
  all_goals intro i hi
  all_goals interval_cases i
  all_goals simp only [slice, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem tree2Leaf07_address : leaf pinnedParsed 2 7 = request0808 := by
  change BinMerkle32Leaf.leafInput 114 (slice (slice proofBytes 15879 832) 672 128) (slice (slice proofBytes 15879 832) 800 32) = _
  rw [slice_slice proofBytes 15879 832 672 128 (by omega), slice_slice proofBytes 15879 832 800 32 (by omega), leaf2_7Payload, leaf2_7Salt]
  unfold BinMerkle32Leaf.leafInput request0808
  all_goals apply eq_from_slices 4 64 _ _ (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega) (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega)
  all_goals intro i hi
  all_goals interval_cases i
  all_goals simp only [slice, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
#print axioms tree2Leaf07_address
theorem leaf2_4PayloadPart0 : slice proofBytes 14055 128 = octets [40,16,209,125,163,46,92,127,132,68,67,77,110,108,121,96,122,227,164,61,135,138,3,37,69,252,245,67,72,90,33,34,156,74,135,72,109,28,47,95,253,128,255,104,246,227,96,122,26,204,198,121,137,197,116,123,28,103,7,100,156,242,5,65,249,157,196,89,115,36,33,98,98,155,161,66,182,62,229,10,150,123,6,99,242,31,183,112,21,2,85,14,197,23,168,21,121,176,166,47,117,209,115,83,153,96,212,68,168,106,137,36,35,40,129,6,121,19,166,67,186,158,202,39,170,53,100,77] := by
  rw [← slice_slice proofBytes 13360 1024 695 128 (by omega), segmentRead015]
  simp only [slice, segment015, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem leaf2_4Payload : slice proofBytes 14055 128 = octets [40,16,209,125,163,46,92,127,132,68,67,77,110,108,121,96,122,227,164,61,135,138,3,37,69,252,245,67,72,90,33,34,156,74,135,72,109,28,47,95,253,128,255,104,246,227,96,122,26,204,198,121,137,197,116,123,28,103,7,100,156,242,5,65,249,157,196,89,115,36,33,98,98,155,161,66,182,62,229,10,150,123,6,99,242,31,183,112,21,2,85,14,197,23,168,21,121,176,166,47,117,209,115,83,153,96,212,68,168,106,137,36,35,40,129,6,121,19,166,67,186,158,202,39,170,53,100,77] := by
  rw [leaf2_4PayloadPart0]
  all_goals apply eq_from_slices 2 64 _ _ (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega) (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega)
  all_goals intro i hi
  all_goals interval_cases i
  all_goals simp only [slice, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem leaf2_4SaltPart0 : slice proofBytes 14183 32 = octets [223,185,101,39,26,221,188,120,83,139,31,142,7,170,200,127,238,39,170,105,134,218,2,110,16,50,238,185,182,65,117,121] := by
  rw [← slice_slice proofBytes 13360 1024 823 32 (by omega), segmentRead015]
  simp only [slice, segment015, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem leaf2_4Salt : slice proofBytes 14183 32 = octets [223,185,101,39,26,221,188,120,83,139,31,142,7,170,200,127,238,39,170,105,134,218,2,110,16,50,238,185,182,65,117,121] := by
  rw [leaf2_4SaltPart0]
  all_goals apply eq_from_slices 2 64 _ _ (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega) (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega)
  all_goals intro i hi
  all_goals interval_cases i
  all_goals simp only [slice, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem tree2Leaf04_address : leaf pinnedParsed 2 4 = request0809 := by
  change BinMerkle32Leaf.leafInput 114 (slice (slice proofBytes 13383 832) 672 128) (slice (slice proofBytes 13383 832) 800 32) = _
  rw [slice_slice proofBytes 13383 832 672 128 (by omega), slice_slice proofBytes 13383 832 800 32 (by omega), leaf2_4Payload, leaf2_4Salt]
  unfold BinMerkle32Leaf.leafInput request0809
  all_goals apply eq_from_slices 4 64 _ _ (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega) (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega)
  all_goals intro i hi
  all_goals interval_cases i
  all_goals simp only [slice, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
#print axioms tree2Leaf04_address
end AspisRefine.Pinned
