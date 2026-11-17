import AspisPinnedSegmentReads
import AspisPinnedTree0Data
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
theorem leaf0_16PayloadPart0 : slice proofBytes 23367 128 = octets [254,250,221,22,146,239,160,69,213,144,114,99,17,64,210,102,184,147,243,121,134,33,204,96,185,74,171,15,143,3,85,40,144,51,188,74,190,108,248,84,28,229,211,6,200,78,103,62,63,218,19,105,220,189,159,123,202,34,112,57,223,20,226,91,31,208,194,40,70,91,89,56,201,102,147,103,49,148,254,60,237,232,226,105,3,237,84,87,71,186,186,85,185,2,214,3,91,147,117,27,250,238,38,96,109,115,168,34,185,212,106,22,62,72,12,21,172,172,224,42,51,119,211,6,124,54,62,20] := by
  rw [← slice_slice proofBytes 23111 1024 256 128 (by omega), segmentRead027]
  simp only [slice, segment027, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem leaf0_16PayloadPart1 : slice proofBytes 23495 128 = octets [244,88,177,39,107,254,172,40,66,246,209,119,109,68,148,55,206,235,126,9,0,247,134,118,194,9,85,112,163,47,66,94,24,44,211,96,10,251,238,40,140,78,178,38,250,82,118,75,162,72,212,103,210,144,177,48,22,250,73,90,121,69,145,106,39,232,154,30,56,122,39,97,109,197,94,51,35,237,82,118,214,230,176,126,168,3,207,106,230,177,148,40,63,120,186,95,206,0,172,70,58,128,222,48,181,85,99,85,104,80,141,78,244,130,38,28,181,127,167,91,209,62,190,118,193,38,61,19] := by
  rw [← slice_slice proofBytes 23111 1024 384 128 (by omega), segmentRead027]
  simp only [slice, segment027, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem leaf0_16PayloadPart2 : slice proofBytes 23623 128 = octets [38,245,182,12,71,80,219,118,45,209,155,28,46,79,104,31,48,119,138,95,109,126,98,71,179,6,192,56,161,27,38,108,100,144,212,103,78,254,146,48,63,254,84,36,37,187,109,34,52,154,241,53,2,253,62,11,223,0,197,65,178,19,27,82,106,119,35,54,241,60,201,118,64,139,143,54,49,8,191,94,114,51,134,42,111,79,131,82,14,228,202,98,28,50,182,10,87,135,153,51,162,129,80,21,69,118,57,69,181,196,14,15,66,39,125,68,26,134,195,8,220,53,156,82,76,83,227,61] := by
  rw [← slice_slice proofBytes 23111 1024 512 128 (by omega), segmentRead027]
  simp only [slice, segment027, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem leaf0_16PayloadPart3 : slice proofBytes 23751 96 = octets [54,59,88,32,39,147,60,7,20,242,109,22,166,141,127,81,223,232,253,30,148,160,73,10,81,187,162,0,141,112,253,121,141,75,132,99,140,103,47,108,137,30,244,38,119,107,47,93,95,194,247,40,56,89,171,66,83,46,4,56,82,103,35,72,173,124,242,83,196,93,175,108,177,94,137,57,215,206,33,118,19,100,95,59,207,96,19,58,240,115,197,122,191,255,29,38] := by
  rw [← slice_slice proofBytes 23111 1024 640 96 (by omega), segmentRead027]
  simp only [slice, segment027, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem leaf0_16Payload : slice proofBytes 23367 480 = (octets [254,250,221,22,146,239,160,69,213,144,114,99,17,64,210,102,184,147,243,121,134,33,204,96,185,74,171,15,143,3,85,40,144,51,188,74,190,108,248,84,28,229,211,6,200,78,103,62,63,218,19,105,220,189,159,123,202,34,112,57,223,20,226,91,31,208,194,40,70,91,89,56,201,102,147,103,49,148,254,60,237,232,226,105,3,237,84,87,71,186,186,85,185,2,214,3,91,147,117,27,250,238,38,96,109,115,168,34,185,212,106,22,62,72,12,21,172,172,224,42,51,119,211,6,124,54,62,20] ++ octets [244,88,177,39,107,254,172,40,66,246,209,119,109,68,148,55,206,235,126,9,0,247,134,118,194,9,85,112,163,47,66,94,24,44,211,96,10,251,238,40,140,78,178,38,250,82,118,75,162,72,212,103,210,144,177,48,22,250,73,90,121,69,145,106,39,232,154,30,56,122,39,97,109,197,94,51,35,237,82,118,214,230,176,126,168,3,207,106,230,177,148,40,63,120,186,95,206,0,172,70,58,128,222,48,181,85,99,85,104,80,141,78,244,130,38,28,181,127,167,91,209,62,190,118,193,38,61,19] ++ octets [38,245,182,12,71,80,219,118,45,209,155,28,46,79,104,31,48,119,138,95,109,126,98,71,179,6,192,56,161,27,38,108,100,144,212,103,78,254,146,48,63,254,84,36,37,187,109,34,52,154,241,53,2,253,62,11,223,0,197,65,178,19,27,82,106,119,35,54,241,60,201,118,64,139,143,54,49,8,191,94,114,51,134,42,111,79,131,82,14,228,202,98,28,50,182,10,87,135,153,51,162,129,80,21,69,118,57,69,181,196,14,15,66,39,125,68,26,134,195,8,220,53,156,82,76,83,227,61] ++ octets [54,59,88,32,39,147,60,7,20,242,109,22,166,141,127,81,223,232,253,30,148,160,73,10,81,187,162,0,141,112,253,121,141,75,132,99,140,103,47,108,137,30,244,38,119,107,47,93,95,194,247,40,56,89,171,66,83,46,4,56,82,103,35,72,173,124,242,83,196,93,175,108,177,94,137,57,215,206,33,118,19,100,95,59,207,96,19,58,240,115,197,122,191,255,29,38]) := by
  rw [slice_join proofBytes 23367 128 352]
  rw [slice_join proofBytes 23495 128 224]
  rw [slice_join proofBytes 23623 128 96]
  rw [leaf0_16PayloadPart0, leaf0_16PayloadPart1, leaf0_16PayloadPart2, leaf0_16PayloadPart3]
  all_goals apply eq_from_slices 8 64 _ _ (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega) (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega)
  all_goals intro i hi
  all_goals interval_cases i
  all_goals simp only [slice, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem leaf0_16SaltPart0 : slice proofBytes 23975 32 = octets [87,79,9,9,48,251,190,94,182,206,76,2,218,146,205,32,210,96,62,138,36,172,149,52,87,99,30,252,249,238,51,169] := by
  rw [← slice_slice proofBytes 23111 1024 864 32 (by omega), segmentRead027]
  simp only [slice, segment027, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem leaf0_16Salt : slice proofBytes 23975 32 = octets [87,79,9,9,48,251,190,94,182,206,76,2,218,146,205,32,210,96,62,138,36,172,149,52,87,99,30,252,249,238,51,169] := by
  rw [leaf0_16SaltPart0]
  all_goals apply eq_from_slices 2 64 _ _ (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega) (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega)
  all_goals intro i hi
  all_goals interval_cases i
  all_goals simp only [slice, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem tree0Leaf16_address : leaf pinnedParsed 0 16 = request0156 := by
  change BinMerkle32Leaf.leafInput 113 ((slice proofBytes 23367 832).take 480) (slice (slice proofBytes 23367 832) 608 32) = _
  have packed : (slice proofBytes 23367 832).take 480 = slice proofBytes 23367 480 := by simp only [slice, List.take_take]; rfl
  rw [packed, slice_slice proofBytes 23367 832 608 32 (by omega), leaf0_16Payload, leaf0_16Salt]
  unfold BinMerkle32Leaf.leafInput request0156
  all_goals apply eq_from_slices 10 64 _ _ (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega) (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega)
  all_goals intro i hi
  all_goals interval_cases i
  all_goals simp only [slice, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
#print axioms tree0Leaf16_address
theorem leaf0_9PayloadPart0 : slice proofBytes 17543 128 = octets [60,209,219,101,196,119,240,63,84,65,143,36,187,123,246,105,237,236,40,53,209,49,234,0,234,62,91,1,26,11,195,80,46,163,7,116,228,105,27,98,64,46,248,28,68,168,93,23,177,252,195,78,38,168,172,35,152,123,103,35,91,255,14,94,252,232,158,108,105,77,230,124,46,234,139,75,160,135,51,87,42,167,100,91,244,94,116,100,191,244,65,120,105,17,188,48,83,174,161,41,120,23,142,12,83,128,88,49,143,210,69,57,83,227,147,69,139,124,23,15,74,92,11,16,236,3,231,56] := by
  rw [← slice_slice proofBytes 17456 919 87 128 (by omega), segmentRead019]
  simp only [slice, segment019, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem leaf0_9PayloadPart1 : slice proofBytes 17671 128 = octets [133,91,92,20,144,65,178,60,118,58,197,110,148,39,251,87,5,36,56,68,210,166,14,47,46,21,54,47,53,48,152,55,30,177,88,65,219,249,66,21,9,131,184,105,121,102,7,5,16,30,212,126,25,168,219,57,27,28,201,82,83,48,84,69,0,193,250,40,108,161,29,3,240,242,237,78,231,61,134,77,30,105,84,1,117,212,18,18,67,26,134,13,42,64,28,89,30,63,41,62,91,42,216,106,155,214,43,20,150,194,117,88,10,144,100,100,181,83,100,9,158,56,1,39,143,95,30,125] := by
  rw [← slice_slice proofBytes 17456 919 215 128 (by omega), segmentRead019]
  simp only [slice, segment019, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem leaf0_9PayloadPart2 : slice proofBytes 17799 128 = octets [122,31,96,85,244,119,187,74,240,192,73,82,212,69,219,85,29,208,10,13,59,187,243,94,228,3,112,113,82,46,17,51,100,158,111,94,21,234,185,2,32,93,136,47,250,38,211,24,238,192,5,62,38,223,253,36,243,218,79,123,100,56,95,5,28,235,125,7,19,52,249,89,48,41,207,113,241,194,252,2,251,45,192,92,88,132,126,59,167,200,238,126,58,15,243,125,196,216,51,50,98,24,6,85,111,102,193,24,254,172,49,89,78,10,12,62,3,50,243,84,215,77,202,88,248,86,126,72] := by
  rw [← slice_slice proofBytes 17456 919 343 128 (by omega), segmentRead019]
  simp only [slice, segment019, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem leaf0_9PayloadPart3 : slice proofBytes 17927 96 = octets [157,153,240,34,17,122,10,26,135,31,22,81,216,146,240,37,197,80,238,108,84,110,59,122,144,67,209,95,234,131,166,37,19,80,95,105,201,0,161,75,231,204,157,49,165,147,234,74,70,238,254,76,215,117,231,34,198,34,150,10,169,98,41,100,190,162,108,53,227,242,188,93,37,194,154,124,122,166,111,91,175,70,111,67,163,4,240,117,44,203,167,14,226,187,76,76] := by
  rw [← slice_slice proofBytes 17456 919 471 96 (by omega), segmentRead019]
  simp only [slice, segment019, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem leaf0_9Payload : slice proofBytes 17543 480 = (octets [60,209,219,101,196,119,240,63,84,65,143,36,187,123,246,105,237,236,40,53,209,49,234,0,234,62,91,1,26,11,195,80,46,163,7,116,228,105,27,98,64,46,248,28,68,168,93,23,177,252,195,78,38,168,172,35,152,123,103,35,91,255,14,94,252,232,158,108,105,77,230,124,46,234,139,75,160,135,51,87,42,167,100,91,244,94,116,100,191,244,65,120,105,17,188,48,83,174,161,41,120,23,142,12,83,128,88,49,143,210,69,57,83,227,147,69,139,124,23,15,74,92,11,16,236,3,231,56] ++ octets [133,91,92,20,144,65,178,60,118,58,197,110,148,39,251,87,5,36,56,68,210,166,14,47,46,21,54,47,53,48,152,55,30,177,88,65,219,249,66,21,9,131,184,105,121,102,7,5,16,30,212,126,25,168,219,57,27,28,201,82,83,48,84,69,0,193,250,40,108,161,29,3,240,242,237,78,231,61,134,77,30,105,84,1,117,212,18,18,67,26,134,13,42,64,28,89,30,63,41,62,91,42,216,106,155,214,43,20,150,194,117,88,10,144,100,100,181,83,100,9,158,56,1,39,143,95,30,125] ++ octets [122,31,96,85,244,119,187,74,240,192,73,82,212,69,219,85,29,208,10,13,59,187,243,94,228,3,112,113,82,46,17,51,100,158,111,94,21,234,185,2,32,93,136,47,250,38,211,24,238,192,5,62,38,223,253,36,243,218,79,123,100,56,95,5,28,235,125,7,19,52,249,89,48,41,207,113,241,194,252,2,251,45,192,92,88,132,126,59,167,200,238,126,58,15,243,125,196,216,51,50,98,24,6,85,111,102,193,24,254,172,49,89,78,10,12,62,3,50,243,84,215,77,202,88,248,86,126,72] ++ octets [157,153,240,34,17,122,10,26,135,31,22,81,216,146,240,37,197,80,238,108,84,110,59,122,144,67,209,95,234,131,166,37,19,80,95,105,201,0,161,75,231,204,157,49,165,147,234,74,70,238,254,76,215,117,231,34,198,34,150,10,169,98,41,100,190,162,108,53,227,242,188,93,37,194,154,124,122,166,111,91,175,70,111,67,163,4,240,117,44,203,167,14,226,187,76,76]) := by
  rw [slice_join proofBytes 17543 128 352]
  rw [slice_join proofBytes 17671 128 224]
  rw [slice_join proofBytes 17799 128 96]
  rw [leaf0_9PayloadPart0, leaf0_9PayloadPart1, leaf0_9PayloadPart2, leaf0_9PayloadPart3]
  all_goals apply eq_from_slices 8 64 _ _ (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega) (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega)
  all_goals intro i hi
  all_goals interval_cases i
  all_goals simp only [slice, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem leaf0_9SaltPart0 : slice proofBytes 18151 32 = octets [126,131,198,32,118,87,229,43,173,114,91,170,248,244,177,123,177,73,240,88,80,119,95,139,78,42,170,178,132,10,158,2] := by
  rw [← slice_slice proofBytes 17456 919 695 32 (by omega), segmentRead019]
  simp only [slice, segment019, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem leaf0_9Salt : slice proofBytes 18151 32 = octets [126,131,198,32,118,87,229,43,173,114,91,170,248,244,177,123,177,73,240,88,80,119,95,139,78,42,170,178,132,10,158,2] := by
  rw [leaf0_9SaltPart0]
  all_goals apply eq_from_slices 2 64 _ _ (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega) (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega)
  all_goals intro i hi
  all_goals interval_cases i
  all_goals simp only [slice, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem tree0Leaf09_address : leaf pinnedParsed 0 9 = request0157 := by
  change BinMerkle32Leaf.leafInput 113 ((slice proofBytes 17543 832).take 480) (slice (slice proofBytes 17543 832) 608 32) = _
  have packed : (slice proofBytes 17543 832).take 480 = slice proofBytes 17543 480 := by simp only [slice, List.take_take]; rfl
  rw [packed, slice_slice proofBytes 17543 832 608 32 (by omega), leaf0_9Payload, leaf0_9Salt]
  unfold BinMerkle32Leaf.leafInput request0157
  all_goals apply eq_from_slices 10 64 _ _ (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega) (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega)
  all_goals intro i hi
  all_goals interval_cases i
  all_goals simp only [slice, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
#print axioms tree0Leaf09_address
end AspisRefine.Pinned
