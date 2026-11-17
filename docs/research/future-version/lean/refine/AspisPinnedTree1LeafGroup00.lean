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
theorem leaf1_10PayloadPart0 : slice proofBytes 18855 128 = octets [88,92,166,71,236,176,106,117,40,196,236,33,67,157,64,33,91,58,49,18,116,163,151,126,41,64,176,2,194,75,164,5,210,190,86,54,182,190,234,71,245,245,245,36,250,91,218,110,244,54,119,23,89,42,145,26,123,116,24,96,248,225,250,54,127,80,212,110,149,157,171,65,185,14,231,34,6,21,35,51,58,245,247,61,21,85,237,19,207,193,226,113,54,65,129,125,247,107,91,122,32,241,109,59,184,79,163,17,31,133,15,43,208,117,243,30,74,4,238,89,246,31,185,114,230,104,82,88] := by
  rw [← slice_slice proofBytes 18855 128 0 128 (by omega), segmentRead021]
  simp only [slice, segment021, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem leaf1_10Payload : slice proofBytes 18855 128 = octets [88,92,166,71,236,176,106,117,40,196,236,33,67,157,64,33,91,58,49,18,116,163,151,126,41,64,176,2,194,75,164,5,210,190,86,54,182,190,234,71,245,245,245,36,250,91,218,110,244,54,119,23,89,42,145,26,123,116,24,96,248,225,250,54,127,80,212,110,149,157,171,65,185,14,231,34,6,21,35,51,58,245,247,61,21,85,237,19,207,193,226,113,54,65,129,125,247,107,91,122,32,241,109,59,184,79,163,17,31,133,15,43,208,117,243,30,74,4,238,89,246,31,185,114,230,104,82,88] := by
  rw [leaf1_10PayloadPart0]
  all_goals apply eq_from_slices 2 64 _ _ (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega) (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega)
  all_goals intro i hi
  all_goals interval_cases i
  all_goals simp only [slice, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem leaf1_10SaltPart0 : slice proofBytes 19015 32 = octets [51,214,115,0,152,56,11,166,229,160,208,148,76,187,133,186,119,35,136,121,189,165,65,90,156,179,19,102,60,134,71,223] := by
  rw [← slice_slice proofBytes 19015 1024 0 32 (by omega), segmentRead023]
  simp only [slice, segment023, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem leaf1_10Salt : slice proofBytes 19015 32 = octets [51,214,115,0,152,56,11,166,229,160,208,148,76,187,133,186,119,35,136,121,189,165,65,90,156,179,19,102,60,134,71,223] := by
  rw [leaf1_10SaltPart0]
  all_goals apply eq_from_slices 2 64 _ _ (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega) (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega)
  all_goals intro i hi
  all_goals interval_cases i
  all_goals simp only [slice, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem tree1Leaf10_address : leaf pinnedParsed 1 10 = request0465 := by
  change BinMerkle32Leaf.leafInput 241 (slice (slice proofBytes 18375 832) 480 128) (slice (slice proofBytes 18375 832) 640 32) = _
  rw [slice_slice proofBytes 18375 832 480 128 (by omega), slice_slice proofBytes 18375 832 640 32 (by omega), leaf1_10Payload, leaf1_10Salt]
  unfold BinMerkle32Leaf.leafInput request0465
  all_goals apply eq_from_slices 4 64 _ _ (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega) (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega)
  all_goals intro i hi
  all_goals interval_cases i
  all_goals simp only [slice, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
#print axioms tree1Leaf10_address
theorem leaf1_2PayloadPart0 : slice proofBytes 12199 128 = octets [162,81,140,48,59,15,16,18,11,160,41,34,57,180,167,80,196,34,200,76,80,108,221,38,23,232,174,77,28,10,227,109,194,154,223,68,60,247,157,67,56,51,114,0,64,120,211,6,55,69,141,0,4,245,156,50,6,194,123,57,223,181,64,76,9,190,137,64,213,192,177,33,152,150,129,32,113,38,101,82,22,120,174,26,70,1,6,45,112,12,228,39,159,138,242,10,227,175,23,100,253,55,7,39,116,164,182,47,182,130,195,62,246,147,49,40,123,122,132,33,44,182,146,101,91,78,47,43] := by
  rw [← slice_slice proofBytes 11312 1024 887 128 (by omega), segmentRead013]
  simp only [slice, segment013, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem leaf1_2Payload : slice proofBytes 12199 128 = octets [162,81,140,48,59,15,16,18,11,160,41,34,57,180,167,80,196,34,200,76,80,108,221,38,23,232,174,77,28,10,227,109,194,154,223,68,60,247,157,67,56,51,114,0,64,120,211,6,55,69,141,0,4,245,156,50,6,194,123,57,223,181,64,76,9,190,137,64,213,192,177,33,152,150,129,32,113,38,101,82,22,120,174,26,70,1,6,45,112,12,228,39,159,138,242,10,227,175,23,100,253,55,7,39,116,164,182,47,182,130,195,62,246,147,49,40,123,122,132,33,44,182,146,101,91,78,47,43] := by
  rw [leaf1_2PayloadPart0]
  all_goals apply eq_from_slices 2 64 _ _ (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega) (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega)
  all_goals intro i hi
  all_goals interval_cases i
  all_goals simp only [slice, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem leaf1_2SaltPart0 : slice proofBytes 12359 32 = octets [102,219,121,203,7,254,28,217,64,83,179,55,249,237,134,150,189,246,175,84,31,188,194,41,205,203,68,86,229,105,153,225] := by
  rw [← slice_slice proofBytes 12336 1024 23 32 (by omega), segmentRead014]
  simp only [slice, segment014, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem leaf1_2Salt : slice proofBytes 12359 32 = octets [102,219,121,203,7,254,28,217,64,83,179,55,249,237,134,150,189,246,175,84,31,188,194,41,205,203,68,86,229,105,153,225] := by
  rw [leaf1_2SaltPart0]
  all_goals apply eq_from_slices 2 64 _ _ (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega) (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega)
  all_goals intro i hi
  all_goals interval_cases i
  all_goals simp only [slice, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem tree1Leaf02_address : leaf pinnedParsed 1 2 = request0466 := by
  change BinMerkle32Leaf.leafInput 241 (slice (slice proofBytes 11719 832) 480 128) (slice (slice proofBytes 11719 832) 640 32) = _
  rw [slice_slice proofBytes 11719 832 480 128 (by omega), slice_slice proofBytes 11719 832 640 32 (by omega), leaf1_2Payload, leaf1_2Salt]
  unfold BinMerkle32Leaf.leafInput request0466
  all_goals apply eq_from_slices 4 64 _ _ (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega) (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega)
  all_goals intro i hi
  all_goals interval_cases i
  all_goals simp only [slice, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
#print axioms tree1Leaf02_address
theorem leaf1_3PayloadPart0 : slice proofBytes 13031 128 = octets [174,124,175,15,248,211,45,75,120,181,149,66,66,237,119,64,163,188,41,18,28,161,67,18,72,78,168,0,7,64,92,54,146,2,50,26,22,27,130,72,220,23,138,32,232,171,253,126,57,52,134,20,114,195,143,117,199,108,247,38,127,126,194,4,232,38,71,101,1,215,225,126,208,227,189,63,55,76,104,66,71,27,76,91,104,122,163,117,60,25,149,93,71,60,24,32,10,36,56,89,242,89,109,34,215,159,225,95,5,205,49,75,77,82,151,121,25,143,252,6,229,209,169,118,239,26,100,9] := by
  rw [← slice_slice proofBytes 12336 1024 695 128 (by omega), segmentRead014]
  simp only [slice, segment014, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem leaf1_3Payload : slice proofBytes 13031 128 = octets [174,124,175,15,248,211,45,75,120,181,149,66,66,237,119,64,163,188,41,18,28,161,67,18,72,78,168,0,7,64,92,54,146,2,50,26,22,27,130,72,220,23,138,32,232,171,253,126,57,52,134,20,114,195,143,117,199,108,247,38,127,126,194,4,232,38,71,101,1,215,225,126,208,227,189,63,55,76,104,66,71,27,76,91,104,122,163,117,60,25,149,93,71,60,24,32,10,36,56,89,242,89,109,34,215,159,225,95,5,205,49,75,77,82,151,121,25,143,252,6,229,209,169,118,239,26,100,9] := by
  rw [leaf1_3PayloadPart0]
  all_goals apply eq_from_slices 2 64 _ _ (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega) (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega)
  all_goals intro i hi
  all_goals interval_cases i
  all_goals simp only [slice, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem leaf1_3SaltPart0 : slice proofBytes 13191 32 = octets [160,251,60,173,34,5,103,214,29,39,66,145,55,3,150,62,155,199,151,185,169,72,43,23,11,35,172,165,219,217,241,12] := by
  rw [← slice_slice proofBytes 12336 1024 855 32 (by omega), segmentRead014]
  simp only [slice, segment014, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem leaf1_3Salt : slice proofBytes 13191 32 = octets [160,251,60,173,34,5,103,214,29,39,66,145,55,3,150,62,155,199,151,185,169,72,43,23,11,35,172,165,219,217,241,12] := by
  rw [leaf1_3SaltPart0]
  all_goals apply eq_from_slices 2 64 _ _ (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega) (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega)
  all_goals intro i hi
  all_goals interval_cases i
  all_goals simp only [slice, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem tree1Leaf03_address : leaf pinnedParsed 1 3 = request0467 := by
  change BinMerkle32Leaf.leafInput 241 (slice (slice proofBytes 12551 832) 480 128) (slice (slice proofBytes 12551 832) 640 32) = _
  rw [slice_slice proofBytes 12551 832 480 128 (by omega), slice_slice proofBytes 12551 832 640 32 (by omega), leaf1_3Payload, leaf1_3Salt]
  unfold BinMerkle32Leaf.leafInput request0467
  all_goals apply eq_from_slices 4 64 _ _ (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega) (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega)
  all_goals intro i hi
  all_goals interval_cases i
  all_goals simp only [slice, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
#print axioms tree1Leaf03_address
theorem leaf1_0PayloadPart0 : slice proofBytes 10535 128 = octets [113,130,53,112,154,215,151,105,62,241,17,54,68,105,20,16,157,255,84,114,101,52,82,123,168,165,42,0,165,215,86,19,195,79,64,55,189,223,30,109,49,83,245,37,114,236,254,6,251,142,100,74,70,154,80,17,255,41,4,6,202,251,26,22,0,196,99,19,111,180,171,120,176,66,88,42,195,107,125,14,23,39,206,66,62,101,235,65,97,223,28,82,103,72,246,61,222,148,14,109,9,63,79,83,212,23,211,34,146,5,103,106,56,113,56,32,53,230,146,54,126,47,61,1,120,179,124,20] := by
  rw [← slice_slice proofBytes 10288 1024 247 128 (by omega), segmentRead012]
  simp only [slice, segment012, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem leaf1_0Payload : slice proofBytes 10535 128 = octets [113,130,53,112,154,215,151,105,62,241,17,54,68,105,20,16,157,255,84,114,101,52,82,123,168,165,42,0,165,215,86,19,195,79,64,55,189,223,30,109,49,83,245,37,114,236,254,6,251,142,100,74,70,154,80,17,255,41,4,6,202,251,26,22,0,196,99,19,111,180,171,120,176,66,88,42,195,107,125,14,23,39,206,66,62,101,235,65,97,223,28,82,103,72,246,61,222,148,14,109,9,63,79,83,212,23,211,34,146,5,103,106,56,113,56,32,53,230,146,54,126,47,61,1,120,179,124,20] := by
  rw [leaf1_0PayloadPart0]
  all_goals apply eq_from_slices 2 64 _ _ (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega) (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega)
  all_goals intro i hi
  all_goals interval_cases i
  all_goals simp only [slice, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem leaf1_0SaltPart0 : slice proofBytes 10695 32 = octets [27,52,224,125,224,240,102,100,45,217,232,176,106,51,254,184,104,5,100,37,124,191,148,174,134,164,147,206,45,83,133,204] := by
  rw [← slice_slice proofBytes 10288 1024 407 32 (by omega), segmentRead012]
  simp only [slice, segment012, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem leaf1_0Salt : slice proofBytes 10695 32 = octets [27,52,224,125,224,240,102,100,45,217,232,176,106,51,254,184,104,5,100,37,124,191,148,174,134,164,147,206,45,83,133,204] := by
  rw [leaf1_0SaltPart0]
  all_goals apply eq_from_slices 2 64 _ _ (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega) (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega)
  all_goals intro i hi
  all_goals interval_cases i
  all_goals simp only [slice, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem tree1Leaf00_address : leaf pinnedParsed 1 0 = request0468 := by
  change BinMerkle32Leaf.leafInput 241 (slice (slice proofBytes 10055 832) 480 128) (slice (slice proofBytes 10055 832) 640 32) = _
  rw [slice_slice proofBytes 10055 832 480 128 (by omega), slice_slice proofBytes 10055 832 640 32 (by omega), leaf1_0Payload, leaf1_0Salt]
  unfold BinMerkle32Leaf.leafInput request0468
  all_goals apply eq_from_slices 4 64 _ _ (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega) (by simp only [List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega)
  all_goals intro i hi
  all_goals interval_cases i
  all_goals simp only [slice, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
#print axioms tree1Leaf00_address
end AspisRefine.Pinned
