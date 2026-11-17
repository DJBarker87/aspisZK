import AspisPinnedArithmeticGammaSum5
import AspisPinnedSegmentReads
import AspisPinnedLowCodecCertificates
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open AspisR1 OraclePortCompactDraft
open AspisRefine.Pinned AspisRefine.PinnedCertificates
def GammaSum5Low : Fin 29 → SemanticCoefficientCodec.LowWide := fun i => ⟨GammaSum5Coefficients i,by fin_cases i <;> rfl⟩
theorem GammaSum5Coefficient00 : GammaSum5Coefficients ⟨0,by omega⟩ = (word 797669835 931271933 1234990052 755932336 0 0 0 0) := by rfl
theorem GammaSum5Read00Part0 : slice proofBytes 7031 16 = AspisRefine.Pinned.octets [203,121,139,47,253,20,130,55,228,115,156,73,176,156,14,45] := by
  rw [← slice_slice proofBytes 6192 1024 839 16 (by omega), segmentRead008]
  simp only [slice, segment008, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem GammaSum5Word00 : slice proofBytes 7031 16 = AspisRefine.Pinned.octets [203,121,139,47,253,20,130,55,228,115,156,73,176,156,14,45] := by
  rw [GammaSum5Read00Part0]
  all_goals rfl
theorem GammaSum5Coefficient01 : GammaSum5Coefficients ⟨1,by omega⟩ = (word 2143683934 817430201 305632447 1662142216 0 0 0 0) := by rfl
theorem GammaSum5Read01Part0 : slice proofBytes 7047 16 = AspisRefine.Pinned.octets [94,5,198,127,185,254,184,48,191,148,55,18,8,71,18,99] := by
  rw [← slice_slice proofBytes 6192 1024 855 16 (by omega), segmentRead008]
  simp only [slice, segment008, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem GammaSum5Word01 : slice proofBytes 7047 16 = AspisRefine.Pinned.octets [94,5,198,127,185,254,184,48,191,148,55,18,8,71,18,99] := by
  rw [GammaSum5Read01Part0]
  all_goals rfl
theorem GammaSum5Coefficient02 : GammaSum5Coefficients ⟨2,by omega⟩ = (word 345784037 1271305806 447348416 977551500 0 0 0 0) := by rfl
theorem GammaSum5Read02Part0 : slice proofBytes 7063 16 = AspisRefine.Pinned.octets [229,62,156,20,78,150,198,75,192,254,169,26,140,64,68,58] := by
  rw [← slice_slice proofBytes 6192 1024 871 16 (by omega), segmentRead008]
  simp only [slice, segment008, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem GammaSum5Word02 : slice proofBytes 7063 16 = AspisRefine.Pinned.octets [229,62,156,20,78,150,198,75,192,254,169,26,140,64,68,58] := by
  rw [GammaSum5Read02Part0]
  all_goals rfl
theorem GammaSum5Coefficient03 : GammaSum5Coefficients ⟨3,by omega⟩ = (word 321774532 721310360 692689332 1822674707 0 0 0 0) := by rfl
theorem GammaSum5Read03Part0 : slice proofBytes 7079 16 = AspisRefine.Pinned.octets [196,227,45,19,152,82,254,42,180,153,73,41,19,207,163,108] := by
  rw [← slice_slice proofBytes 6192 1024 887 16 (by omega), segmentRead008]
  simp only [slice, segment008, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem GammaSum5Word03 : slice proofBytes 7079 16 = AspisRefine.Pinned.octets [196,227,45,19,152,82,254,42,180,153,73,41,19,207,163,108] := by
  rw [GammaSum5Read03Part0]
  all_goals rfl
theorem GammaSum5Coefficient04 : GammaSum5Coefficients ⟨4,by omega⟩ = (word 1566336360 1592401659 1835973893 582521947 0 0 0 0) := by rfl
theorem GammaSum5Read04Part0 : slice proofBytes 7095 16 = AspisRefine.Pinned.octets [104,101,92,93,251,30,234,94,5,189,110,109,91,148,184,34] := by
  rw [← slice_slice proofBytes 6192 1024 903 16 (by omega), segmentRead008]
  simp only [slice, segment008, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem GammaSum5Word04 : slice proofBytes 7095 16 = AspisRefine.Pinned.octets [104,101,92,93,251,30,234,94,5,189,110,109,91,148,184,34] := by
  rw [GammaSum5Read04Part0]
  all_goals rfl
theorem GammaSum5Coefficient05 : GammaSum5Coefficients ⟨5,by omega⟩ = (word 264704530 1923025951 110700665 1837580861 0 0 0 0) := by rfl
theorem GammaSum5Read05Part0 : slice proofBytes 7111 16 = AspisRefine.Pinned.octets [18,18,199,15,31,12,159,114,121,40,153,6,61,66,135,109] := by
  rw [← slice_slice proofBytes 6192 1024 919 16 (by omega), segmentRead008]
  simp only [slice, segment008, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem GammaSum5Word05 : slice proofBytes 7111 16 = AspisRefine.Pinned.octets [18,18,199,15,31,12,159,114,121,40,153,6,61,66,135,109] := by
  rw [GammaSum5Read05Part0]
  all_goals rfl
theorem GammaSum5Coefficient06 : GammaSum5Coefficients ⟨6,by omega⟩ = (word 44134458 594984749 300830662 1293603641 0 0 0 0) := by rfl
theorem GammaSum5Read06Part0 : slice proofBytes 7127 16 = AspisRefine.Pinned.octets [58,112,161,2,45,191,118,35,198,79,238,17,57,211,26,77] := by
  rw [← slice_slice proofBytes 6192 1024 935 16 (by omega), segmentRead008]
  simp only [slice, segment008, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem GammaSum5Word06 : slice proofBytes 7127 16 = AspisRefine.Pinned.octets [58,112,161,2,45,191,118,35,198,79,238,17,57,211,26,77] := by
  rw [GammaSum5Read06Part0]
  all_goals rfl
theorem GammaSum5Coefficient07 : GammaSum5Coefficients ⟨7,by omega⟩ = (word 912695549 16078263 751897838 1814425837 0 0 0 0) := by rfl
theorem GammaSum5Read07Part0 : slice proofBytes 7143 16 = AspisRefine.Pinned.octets [253,160,102,54,183,85,245,0,238,12,209,44,237,240,37,108] := by
  rw [← slice_slice proofBytes 6192 1024 951 16 (by omega), segmentRead008]
  simp only [slice, segment008, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem GammaSum5Word07 : slice proofBytes 7143 16 = AspisRefine.Pinned.octets [253,160,102,54,183,85,245,0,238,12,209,44,237,240,37,108] := by
  rw [GammaSum5Read07Part0]
  all_goals rfl
theorem GammaSum5Coefficient08 : GammaSum5Coefficients ⟨8,by omega⟩ = (word 1752026894 1041355934 463957350 1193220575 0 0 0 0) := by rfl
theorem GammaSum5Read08Part0 : slice proofBytes 7159 16 = AspisRefine.Pinned.octets [14,207,109,104,158,212,17,62,102,109,167,27,223,25,31,71] := by
  rw [← slice_slice proofBytes 6192 1024 967 16 (by omega), segmentRead008]
  simp only [slice, segment008, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem GammaSum5Word08 : slice proofBytes 7159 16 = AspisRefine.Pinned.octets [14,207,109,104,158,212,17,62,102,109,167,27,223,25,31,71] := by
  rw [GammaSum5Read08Part0]
  all_goals rfl
theorem GammaSum5Coefficient09 : GammaSum5Coefficients ⟨9,by omega⟩ = (word 772391453 1665570187 527564611 1661740977 0 0 0 0) := by rfl
theorem GammaSum5Read09Part0 : slice proofBytes 7175 16 = AspisRefine.Pinned.octets [29,194,9,46,139,149,70,99,67,255,113,31,177,39,12,99] := by
  rw [← slice_slice proofBytes 6192 1024 983 16 (by omega), segmentRead008]
  simp only [slice, segment008, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem GammaSum5Word09 : slice proofBytes 7175 16 = AspisRefine.Pinned.octets [29,194,9,46,139,149,70,99,67,255,113,31,177,39,12,99] := by
  rw [GammaSum5Read09Part0]
  all_goals rfl
theorem GammaSum5Coefficient10 : GammaSum5Coefficients ⟨10,by omega⟩ = (word 1583230232 1957407946 885196807 2039685312 0 0 0 0) := by rfl
theorem GammaSum5Read10Part0 : slice proofBytes 7191 16 = AspisRefine.Pinned.octets [24,45,94,94,202,172,171,116,7,8,195,52,192,32,147,121] := by
  rw [← slice_slice proofBytes 6192 1024 999 16 (by omega), segmentRead008]
  simp only [slice, segment008, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem GammaSum5Word10 : slice proofBytes 7191 16 = AspisRefine.Pinned.octets [24,45,94,94,202,172,171,116,7,8,195,52,192,32,147,121] := by
  rw [GammaSum5Read10Part0]
  all_goals rfl
theorem GammaSum5Coefficient11 : GammaSum5Coefficients ⟨11,by omega⟩ = (word 906011678 184765833 1840635746 216728971 0 0 0 0) := by rfl
theorem GammaSum5Read11Part0 : slice proofBytes 7207 9 = AspisRefine.Pinned.octets [30,164,0,54,137,77,3,11,98] := by
  rw [← slice_slice proofBytes 6192 1024 1015 9 (by omega), segmentRead008]
  simp only [slice, segment008, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem GammaSum5Read11Part1 : slice proofBytes 7216 7 = AspisRefine.Pinned.octets [223,181,109,139,5,235,12] := by
  rw [← slice_slice proofBytes 7216 1024 0 7 (by omega), segmentRead009]
  simp only [slice, segment009, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem GammaSum5Word11 : slice proofBytes 7207 16 = AspisRefine.Pinned.octets [30,164,0,54,137,77,3,11,98,223,181,109,139,5,235,12] := by
  rw [slice_join proofBytes 7207 9 7]
  rw [GammaSum5Read11Part0, GammaSum5Read11Part1]
  all_goals rfl
theorem GammaSum5Coefficient12 : GammaSum5Coefficients ⟨12,by omega⟩ = (word 895430680 1919994007 2118213631 2033230046 0 0 0 0) := by rfl
theorem GammaSum5Read12Part0 : slice proofBytes 7223 16 = AspisRefine.Pinned.octets [24,48,95,53,151,200,112,114,255,95,65,126,222,160,48,121] := by
  rw [← slice_slice proofBytes 7216 1024 7 16 (by omega), segmentRead009]
  simp only [slice, segment009, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem GammaSum5Word12 : slice proofBytes 7223 16 = AspisRefine.Pinned.octets [24,48,95,53,151,200,112,114,255,95,65,126,222,160,48,121] := by
  rw [GammaSum5Read12Part0]
  all_goals rfl
theorem GammaSum5Coefficient13 : GammaSum5Coefficients ⟨13,by omega⟩ = (word 1068137105 2095817449 700695408 594078597 0 0 0 0) := by rfl
theorem GammaSum5Read13Part0 : slice proofBytes 7239 16 = AspisRefine.Pinned.octets [145,122,170,63,233,162,235,124,112,195,195,41,133,235,104,35] := by
  rw [← slice_slice proofBytes 7216 1024 23 16 (by omega), segmentRead009]
  simp only [slice, segment009, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem GammaSum5Word13 : slice proofBytes 7239 16 = AspisRefine.Pinned.octets [145,122,170,63,233,162,235,124,112,195,195,41,133,235,104,35] := by
  rw [GammaSum5Read13Part0]
  all_goals rfl
theorem GammaSum5Coefficient14 : GammaSum5Coefficients ⟨14,by omega⟩ = (word 813832111 452931629 659073467 133729115 0 0 0 0) := by rfl
theorem GammaSum5Read14Part0 : slice proofBytes 7255 16 = AspisRefine.Pinned.octets [175,23,130,48,45,48,255,26,187,169,72,39,91,139,248,7] := by
  rw [← slice_slice proofBytes 7216 1024 39 16 (by omega), segmentRead009]
  simp only [slice, segment009, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem GammaSum5Word14 : slice proofBytes 7255 16 = AspisRefine.Pinned.octets [175,23,130,48,45,48,255,26,187,169,72,39,91,139,248,7] := by
  rw [GammaSum5Read14Part0]
  all_goals rfl
theorem GammaSum5Coefficient15 : GammaSum5Coefficients ⟨15,by omega⟩ = (word 592931972 633044954 1638072710 2102867045 0 0 0 0) := by rfl
theorem GammaSum5Read15Part0 : slice proofBytes 7271 16 = AspisRefine.Pinned.octets [132,108,87,35,218,127,187,37,134,1,163,97,101,52,87,125] := by
  rw [← slice_slice proofBytes 7216 1024 55 16 (by omega), segmentRead009]
  simp only [slice, segment009, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem GammaSum5Word15 : slice proofBytes 7271 16 = AspisRefine.Pinned.octets [132,108,87,35,218,127,187,37,134,1,163,97,101,52,87,125] := by
  rw [GammaSum5Read15Part0]
  all_goals rfl
theorem GammaSum5Coefficient16 : GammaSum5Coefficients ⟨16,by omega⟩ = (word 527651286 1983340296 14218774 640072713 0 0 0 0) := by rfl
theorem GammaSum5Read16Part0 : slice proofBytes 7287 16 = AspisRefine.Pinned.octets [214,81,115,31,8,95,55,118,22,246,216,0,9,188,38,38] := by
  rw [← slice_slice proofBytes 7216 1024 71 16 (by omega), segmentRead009]
  simp only [slice, segment009, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem GammaSum5Word16 : slice proofBytes 7287 16 = AspisRefine.Pinned.octets [214,81,115,31,8,95,55,118,22,246,216,0,9,188,38,38] := by
  rw [GammaSum5Read16Part0]
  all_goals rfl
theorem GammaSum5Coefficient17 : GammaSum5Coefficients ⟨17,by omega⟩ = (word 154359523 305159382 416109652 1773313312 0 0 0 0) := by rfl
theorem GammaSum5Read17Part0 : slice proofBytes 7303 16 = AspisRefine.Pinned.octets [227,86,51,9,214,92,48,18,84,84,205,24,32,157,178,105] := by
  rw [← slice_slice proofBytes 7216 1024 87 16 (by omega), segmentRead009]
  simp only [slice, segment009, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem GammaSum5Word17 : slice proofBytes 7303 16 = AspisRefine.Pinned.octets [227,86,51,9,214,92,48,18,84,84,205,24,32,157,178,105] := by
  rw [GammaSum5Read17Part0]
  all_goals rfl
theorem GammaSum5Coefficient18 : GammaSum5Coefficients ⟨18,by omega⟩ = (word 997641662 553594499 198982653 1844123306 0 0 0 0) := by rfl
theorem GammaSum5Read18Part0 : slice proofBytes 7319 16 = AspisRefine.Pinned.octets [190,205,118,59,131,46,255,32,253,59,220,11,170,22,235,109] := by
  rw [← slice_slice proofBytes 7216 1024 103 16 (by omega), segmentRead009]
  simp only [slice, segment009, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem GammaSum5Word18 : slice proofBytes 7319 16 = AspisRefine.Pinned.octets [190,205,118,59,131,46,255,32,253,59,220,11,170,22,235,109] := by
  rw [GammaSum5Read18Part0]
  all_goals rfl
theorem GammaSum5Coefficient19 : GammaSum5Coefficients ⟨19,by omega⟩ = (word 2137029494 358182080 104653341 1183237444 0 0 0 0) := by rfl
theorem GammaSum5Read19Part0 : slice proofBytes 7335 16 = AspisRefine.Pinned.octets [118,123,96,127,192,108,89,21,29,226,60,6,68,197,134,70] := by
  rw [← slice_slice proofBytes 7216 1024 119 16 (by omega), segmentRead009]
  simp only [slice, segment009, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem GammaSum5Word19 : slice proofBytes 7335 16 = AspisRefine.Pinned.octets [118,123,96,127,192,108,89,21,29,226,60,6,68,197,134,70] := by
  rw [GammaSum5Read19Part0]
  all_goals rfl
theorem GammaSum5Coefficient20 : GammaSum5Coefficients ⟨20,by omega⟩ = (word 1057118239 2060482957 1119729577 552510492 0 0 0 0) := by rfl
theorem GammaSum5Read20Part0 : slice proofBytes 7351 16 = AspisRefine.Pinned.octets [31,88,2,63,141,121,208,122,169,183,189,66,28,164,238,32] := by
  rw [← slice_slice proofBytes 7216 1024 135 16 (by omega), segmentRead009]
  simp only [slice, segment009, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem GammaSum5Word20 : slice proofBytes 7351 16 = AspisRefine.Pinned.octets [31,88,2,63,141,121,208,122,169,183,189,66,28,164,238,32] := by
  rw [GammaSum5Read20Part0]
  all_goals rfl
theorem GammaSum5Coefficient21 : GammaSum5Coefficients ⟨21,by omega⟩ = (word 440259422 566522884 460558582 949759036 0 0 0 0) := by rfl
theorem GammaSum5Read21Part0 : slice proofBytes 7367 16 = AspisRefine.Pinned.octets [94,211,61,26,4,116,196,33,246,144,115,27,60,44,156,56] := by
  rw [← slice_slice proofBytes 7216 1024 151 16 (by omega), segmentRead009]
  simp only [slice, segment009, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem GammaSum5Word21 : slice proofBytes 7367 16 = AspisRefine.Pinned.octets [94,211,61,26,4,116,196,33,246,144,115,27,60,44,156,56] := by
  rw [GammaSum5Read21Part0]
  all_goals rfl
theorem GammaSum5Coefficient22 : GammaSum5Coefficients ⟨22,by omega⟩ = (word 1443508029 8334044 989460553 90282356 0 0 0 0) := by rfl
theorem GammaSum5Read22Part0 : slice proofBytes 7383 16 = AspisRefine.Pinned.octets [61,47,10,86,220,42,127,0,73,248,249,58,116,153,97,5] := by
  rw [← slice_slice proofBytes 7216 1024 167 16 (by omega), segmentRead009]
  simp only [slice, segment009, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem GammaSum5Word22 : slice proofBytes 7383 16 = AspisRefine.Pinned.octets [61,47,10,86,220,42,127,0,73,248,249,58,116,153,97,5] := by
  rw [GammaSum5Read22Part0]
  all_goals rfl
theorem GammaSum5Coefficient23 : GammaSum5Coefficients ⟨23,by omega⟩ = (word 1897640985 493305720 251786983 916309699 0 0 0 0) := by rfl
theorem GammaSum5Read23Part0 : slice proofBytes 7399 16 = AspisRefine.Pinned.octets [25,180,27,113,120,63,103,29,231,246,1,15,195,198,157,54] := by
  rw [← slice_slice proofBytes 7216 1024 183 16 (by omega), segmentRead009]
  simp only [slice, segment009, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem GammaSum5Word23 : slice proofBytes 7399 16 = AspisRefine.Pinned.octets [25,180,27,113,120,63,103,29,231,246,1,15,195,198,157,54] := by
  rw [GammaSum5Read23Part0]
  all_goals rfl
theorem GammaSum5Coefficient24 : GammaSum5Coefficients ⟨24,by omega⟩ = (word 1213239393 1505703457 1063846031 1618535452 0 0 0 0) := by rfl
theorem GammaSum5Read24Part0 : slice proofBytes 7415 16 = AspisRefine.Pinned.octets [97,144,80,72,33,54,191,89,143,0,105,63,28,228,120,96] := by
  rw [← slice_slice proofBytes 7216 1024 199 16 (by omega), segmentRead009]
  simp only [slice, segment009, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem GammaSum5Word24 : slice proofBytes 7415 16 = AspisRefine.Pinned.octets [97,144,80,72,33,54,191,89,143,0,105,63,28,228,120,96] := by
  rw [GammaSum5Read24Part0]
  all_goals rfl
theorem GammaSum5Coefficient25 : GammaSum5Coefficients ⟨25,by omega⟩ = (word 2106023101 349573435 1557605479 6294401 0 0 0 0) := by rfl
theorem GammaSum5Read25Part0 : slice proofBytes 7431 16 = AspisRefine.Pinned.octets [189,92,135,125,59,17,214,20,103,44,215,92,129,11,96,0] := by
  rw [← slice_slice proofBytes 7216 1024 215 16 (by omega), segmentRead009]
  simp only [slice, segment009, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem GammaSum5Word25 : slice proofBytes 7431 16 = AspisRefine.Pinned.octets [189,92,135,125,59,17,214,20,103,44,215,92,129,11,96,0] := by
  rw [GammaSum5Read25Part0]
  all_goals rfl
theorem GammaSum5Coefficient26 : GammaSum5Coefficients ⟨26,by omega⟩ = (word 807092149 624629416 229618533 685348035 0 0 0 0) := by rfl
theorem GammaSum5Read26Part0 : slice proofBytes 7447 16 = AspisRefine.Pinned.octets [181,63,27,48,168,22,59,37,101,179,175,13,195,148,217,40] := by
  rw [← slice_slice proofBytes 7216 1024 231 16 (by omega), segmentRead009]
  simp only [slice, segment009, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem GammaSum5Word26 : slice proofBytes 7447 16 = AspisRefine.Pinned.octets [181,63,27,48,168,22,59,37,101,179,175,13,195,148,217,40] := by
  rw [GammaSum5Read26Part0]
  all_goals rfl
theorem GammaSum5Coefficient27 : GammaSum5Coefficients ⟨27,by omega⟩ = (word 463770809 1526673140 926086555 1550619624 0 0 0 0) := by rfl
theorem GammaSum5Read27Part0 : slice proofBytes 7463 16 = AspisRefine.Pinned.octets [185,148,164,27,244,46,255,90,155,245,50,55,232,147,108,92] := by
  rw [← slice_slice proofBytes 7216 1024 247 16 (by omega), segmentRead009]
  simp only [slice, segment009, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem GammaSum5Word27 : slice proofBytes 7463 16 = AspisRefine.Pinned.octets [185,148,164,27,244,46,255,90,155,245,50,55,232,147,108,92] := by
  rw [GammaSum5Read27Part0]
  all_goals rfl
theorem GammaSum5Coefficient28 : GammaSum5Coefficients ⟨28,by omega⟩ = (word 789172579 2068227756 102971462 21315240 0 0 0 0) := by rfl
theorem GammaSum5Read28Part0 : slice proofBytes 7479 16 = AspisRefine.Pinned.octets [99,209,9,47,172,166,70,123,70,56,35,6,168,62,69,1] := by
  rw [← slice_slice proofBytes 7216 1024 263 16 (by omega), segmentRead009]
  simp only [slice, segment009, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem GammaSum5Word28 : slice proofBytes 7479 16 = AspisRefine.Pinned.octets [99,209,9,47,172,166,70,123,70,56,35,6,168,62,69,1] := by
  rw [GammaSum5Read28Part0]
  all_goals rfl
attribute [local irreducible] proofBytes
theorem GammaSum5CompactRead : slice proofBytes 7031 464 = HonestCompactValues.compactValues GammaSum5Low := by
  apply eq_from_slices 29 16
  · rw [AspisOneTx.slice_length proofBytes 7031 464 (by rw [proofBytes_length]; omega)]
  · rw [HonestCompactValues.compactValues_length]
  · intro k hk
    interval_cases k
    · rw [slice_slice proofBytes 7031 464 0 16 (by omega),HonestCompactValues.compactValues_slice GammaSum5Low ⟨0,by omega⟩,GammaSum5Word00,compact_low_coordinates]
      change AspisRefine.Pinned.octets [203,121,139,47,253,20,130,55,228,115,156,73,176,156,14,45] = ExactLeafFieldCodec.encodeQM31 (GammaSum5Coefficients ⟨0,by omega⟩).re
      rw [GammaSum5Coefficient00,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 7031 464 16 16 (by omega),HonestCompactValues.compactValues_slice GammaSum5Low ⟨1,by omega⟩,GammaSum5Word01,compact_low_coordinates]
      change AspisRefine.Pinned.octets [94,5,198,127,185,254,184,48,191,148,55,18,8,71,18,99] = ExactLeafFieldCodec.encodeQM31 (GammaSum5Coefficients ⟨1,by omega⟩).re
      rw [GammaSum5Coefficient01,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 7031 464 32 16 (by omega),HonestCompactValues.compactValues_slice GammaSum5Low ⟨2,by omega⟩,GammaSum5Word02,compact_low_coordinates]
      change AspisRefine.Pinned.octets [229,62,156,20,78,150,198,75,192,254,169,26,140,64,68,58] = ExactLeafFieldCodec.encodeQM31 (GammaSum5Coefficients ⟨2,by omega⟩).re
      rw [GammaSum5Coefficient02,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 7031 464 48 16 (by omega),HonestCompactValues.compactValues_slice GammaSum5Low ⟨3,by omega⟩,GammaSum5Word03,compact_low_coordinates]
      change AspisRefine.Pinned.octets [196,227,45,19,152,82,254,42,180,153,73,41,19,207,163,108] = ExactLeafFieldCodec.encodeQM31 (GammaSum5Coefficients ⟨3,by omega⟩).re
      rw [GammaSum5Coefficient03,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 7031 464 64 16 (by omega),HonestCompactValues.compactValues_slice GammaSum5Low ⟨4,by omega⟩,GammaSum5Word04,compact_low_coordinates]
      change AspisRefine.Pinned.octets [104,101,92,93,251,30,234,94,5,189,110,109,91,148,184,34] = ExactLeafFieldCodec.encodeQM31 (GammaSum5Coefficients ⟨4,by omega⟩).re
      rw [GammaSum5Coefficient04,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 7031 464 80 16 (by omega),HonestCompactValues.compactValues_slice GammaSum5Low ⟨5,by omega⟩,GammaSum5Word05,compact_low_coordinates]
      change AspisRefine.Pinned.octets [18,18,199,15,31,12,159,114,121,40,153,6,61,66,135,109] = ExactLeafFieldCodec.encodeQM31 (GammaSum5Coefficients ⟨5,by omega⟩).re
      rw [GammaSum5Coefficient05,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 7031 464 96 16 (by omega),HonestCompactValues.compactValues_slice GammaSum5Low ⟨6,by omega⟩,GammaSum5Word06,compact_low_coordinates]
      change AspisRefine.Pinned.octets [58,112,161,2,45,191,118,35,198,79,238,17,57,211,26,77] = ExactLeafFieldCodec.encodeQM31 (GammaSum5Coefficients ⟨6,by omega⟩).re
      rw [GammaSum5Coefficient06,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 7031 464 112 16 (by omega),HonestCompactValues.compactValues_slice GammaSum5Low ⟨7,by omega⟩,GammaSum5Word07,compact_low_coordinates]
      change AspisRefine.Pinned.octets [253,160,102,54,183,85,245,0,238,12,209,44,237,240,37,108] = ExactLeafFieldCodec.encodeQM31 (GammaSum5Coefficients ⟨7,by omega⟩).re
      rw [GammaSum5Coefficient07,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 7031 464 128 16 (by omega),HonestCompactValues.compactValues_slice GammaSum5Low ⟨8,by omega⟩,GammaSum5Word08,compact_low_coordinates]
      change AspisRefine.Pinned.octets [14,207,109,104,158,212,17,62,102,109,167,27,223,25,31,71] = ExactLeafFieldCodec.encodeQM31 (GammaSum5Coefficients ⟨8,by omega⟩).re
      rw [GammaSum5Coefficient08,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 7031 464 144 16 (by omega),HonestCompactValues.compactValues_slice GammaSum5Low ⟨9,by omega⟩,GammaSum5Word09,compact_low_coordinates]
      change AspisRefine.Pinned.octets [29,194,9,46,139,149,70,99,67,255,113,31,177,39,12,99] = ExactLeafFieldCodec.encodeQM31 (GammaSum5Coefficients ⟨9,by omega⟩).re
      rw [GammaSum5Coefficient09,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 7031 464 160 16 (by omega),HonestCompactValues.compactValues_slice GammaSum5Low ⟨10,by omega⟩,GammaSum5Word10,compact_low_coordinates]
      change AspisRefine.Pinned.octets [24,45,94,94,202,172,171,116,7,8,195,52,192,32,147,121] = ExactLeafFieldCodec.encodeQM31 (GammaSum5Coefficients ⟨10,by omega⟩).re
      rw [GammaSum5Coefficient10,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 7031 464 176 16 (by omega),HonestCompactValues.compactValues_slice GammaSum5Low ⟨11,by omega⟩,GammaSum5Word11,compact_low_coordinates]
      change AspisRefine.Pinned.octets [30,164,0,54,137,77,3,11,98,223,181,109,139,5,235,12] = ExactLeafFieldCodec.encodeQM31 (GammaSum5Coefficients ⟨11,by omega⟩).re
      rw [GammaSum5Coefficient11,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 7031 464 192 16 (by omega),HonestCompactValues.compactValues_slice GammaSum5Low ⟨12,by omega⟩,GammaSum5Word12,compact_low_coordinates]
      change AspisRefine.Pinned.octets [24,48,95,53,151,200,112,114,255,95,65,126,222,160,48,121] = ExactLeafFieldCodec.encodeQM31 (GammaSum5Coefficients ⟨12,by omega⟩).re
      rw [GammaSum5Coefficient12,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 7031 464 208 16 (by omega),HonestCompactValues.compactValues_slice GammaSum5Low ⟨13,by omega⟩,GammaSum5Word13,compact_low_coordinates]
      change AspisRefine.Pinned.octets [145,122,170,63,233,162,235,124,112,195,195,41,133,235,104,35] = ExactLeafFieldCodec.encodeQM31 (GammaSum5Coefficients ⟨13,by omega⟩).re
      rw [GammaSum5Coefficient13,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 7031 464 224 16 (by omega),HonestCompactValues.compactValues_slice GammaSum5Low ⟨14,by omega⟩,GammaSum5Word14,compact_low_coordinates]
      change AspisRefine.Pinned.octets [175,23,130,48,45,48,255,26,187,169,72,39,91,139,248,7] = ExactLeafFieldCodec.encodeQM31 (GammaSum5Coefficients ⟨14,by omega⟩).re
      rw [GammaSum5Coefficient14,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 7031 464 240 16 (by omega),HonestCompactValues.compactValues_slice GammaSum5Low ⟨15,by omega⟩,GammaSum5Word15,compact_low_coordinates]
      change AspisRefine.Pinned.octets [132,108,87,35,218,127,187,37,134,1,163,97,101,52,87,125] = ExactLeafFieldCodec.encodeQM31 (GammaSum5Coefficients ⟨15,by omega⟩).re
      rw [GammaSum5Coefficient15,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 7031 464 256 16 (by omega),HonestCompactValues.compactValues_slice GammaSum5Low ⟨16,by omega⟩,GammaSum5Word16,compact_low_coordinates]
      change AspisRefine.Pinned.octets [214,81,115,31,8,95,55,118,22,246,216,0,9,188,38,38] = ExactLeafFieldCodec.encodeQM31 (GammaSum5Coefficients ⟨16,by omega⟩).re
      rw [GammaSum5Coefficient16,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 7031 464 272 16 (by omega),HonestCompactValues.compactValues_slice GammaSum5Low ⟨17,by omega⟩,GammaSum5Word17,compact_low_coordinates]
      change AspisRefine.Pinned.octets [227,86,51,9,214,92,48,18,84,84,205,24,32,157,178,105] = ExactLeafFieldCodec.encodeQM31 (GammaSum5Coefficients ⟨17,by omega⟩).re
      rw [GammaSum5Coefficient17,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 7031 464 288 16 (by omega),HonestCompactValues.compactValues_slice GammaSum5Low ⟨18,by omega⟩,GammaSum5Word18,compact_low_coordinates]
      change AspisRefine.Pinned.octets [190,205,118,59,131,46,255,32,253,59,220,11,170,22,235,109] = ExactLeafFieldCodec.encodeQM31 (GammaSum5Coefficients ⟨18,by omega⟩).re
      rw [GammaSum5Coefficient18,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 7031 464 304 16 (by omega),HonestCompactValues.compactValues_slice GammaSum5Low ⟨19,by omega⟩,GammaSum5Word19,compact_low_coordinates]
      change AspisRefine.Pinned.octets [118,123,96,127,192,108,89,21,29,226,60,6,68,197,134,70] = ExactLeafFieldCodec.encodeQM31 (GammaSum5Coefficients ⟨19,by omega⟩).re
      rw [GammaSum5Coefficient19,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 7031 464 320 16 (by omega),HonestCompactValues.compactValues_slice GammaSum5Low ⟨20,by omega⟩,GammaSum5Word20,compact_low_coordinates]
      change AspisRefine.Pinned.octets [31,88,2,63,141,121,208,122,169,183,189,66,28,164,238,32] = ExactLeafFieldCodec.encodeQM31 (GammaSum5Coefficients ⟨20,by omega⟩).re
      rw [GammaSum5Coefficient20,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 7031 464 336 16 (by omega),HonestCompactValues.compactValues_slice GammaSum5Low ⟨21,by omega⟩,GammaSum5Word21,compact_low_coordinates]
      change AspisRefine.Pinned.octets [94,211,61,26,4,116,196,33,246,144,115,27,60,44,156,56] = ExactLeafFieldCodec.encodeQM31 (GammaSum5Coefficients ⟨21,by omega⟩).re
      rw [GammaSum5Coefficient21,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 7031 464 352 16 (by omega),HonestCompactValues.compactValues_slice GammaSum5Low ⟨22,by omega⟩,GammaSum5Word22,compact_low_coordinates]
      change AspisRefine.Pinned.octets [61,47,10,86,220,42,127,0,73,248,249,58,116,153,97,5] = ExactLeafFieldCodec.encodeQM31 (GammaSum5Coefficients ⟨22,by omega⟩).re
      rw [GammaSum5Coefficient22,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 7031 464 368 16 (by omega),HonestCompactValues.compactValues_slice GammaSum5Low ⟨23,by omega⟩,GammaSum5Word23,compact_low_coordinates]
      change AspisRefine.Pinned.octets [25,180,27,113,120,63,103,29,231,246,1,15,195,198,157,54] = ExactLeafFieldCodec.encodeQM31 (GammaSum5Coefficients ⟨23,by omega⟩).re
      rw [GammaSum5Coefficient23,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 7031 464 384 16 (by omega),HonestCompactValues.compactValues_slice GammaSum5Low ⟨24,by omega⟩,GammaSum5Word24,compact_low_coordinates]
      change AspisRefine.Pinned.octets [97,144,80,72,33,54,191,89,143,0,105,63,28,228,120,96] = ExactLeafFieldCodec.encodeQM31 (GammaSum5Coefficients ⟨24,by omega⟩).re
      rw [GammaSum5Coefficient24,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 7031 464 400 16 (by omega),HonestCompactValues.compactValues_slice GammaSum5Low ⟨25,by omega⟩,GammaSum5Word25,compact_low_coordinates]
      change AspisRefine.Pinned.octets [189,92,135,125,59,17,214,20,103,44,215,92,129,11,96,0] = ExactLeafFieldCodec.encodeQM31 (GammaSum5Coefficients ⟨25,by omega⟩).re
      rw [GammaSum5Coefficient25,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 7031 464 416 16 (by omega),HonestCompactValues.compactValues_slice GammaSum5Low ⟨26,by omega⟩,GammaSum5Word26,compact_low_coordinates]
      change AspisRefine.Pinned.octets [181,63,27,48,168,22,59,37,101,179,175,13,195,148,217,40] = ExactLeafFieldCodec.encodeQM31 (GammaSum5Coefficients ⟨26,by omega⟩).re
      rw [GammaSum5Coefficient26,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 7031 464 432 16 (by omega),HonestCompactValues.compactValues_slice GammaSum5Low ⟨27,by omega⟩,GammaSum5Word27,compact_low_coordinates]
      change AspisRefine.Pinned.octets [185,148,164,27,244,46,255,90,155,245,50,55,232,147,108,92] = ExactLeafFieldCodec.encodeQM31 (GammaSum5Coefficients ⟨27,by omega⟩).re
      rw [GammaSum5Coefficient27,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 7031 464 448 16 (by omega),HonestCompactValues.compactValues_slice GammaSum5Low ⟨28,by omega⟩,GammaSum5Word28,compact_low_coordinates]
      change AspisRefine.Pinned.octets [99,209,9,47,172,166,70,123,70,56,35,6,168,62,69,1] = ExactLeafFieldCodec.encodeQM31 (GammaSum5Coefficients ⟨28,by omega⟩).re
      rw [GammaSum5Coefficient28,word,encode_qm31_coordinates]
      rfl
#print axioms GammaSum5CompactRead
end AspisRefine.PinnedArithmetic
