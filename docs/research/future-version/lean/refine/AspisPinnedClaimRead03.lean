import AspisPinnedArithmeticGammaSum3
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
def GammaSum3Low : Fin 29 → SemanticCoefficientCodec.LowWide := fun i => ⟨GammaSum3Coefficients i,by fin_cases i <;> rfl⟩
theorem GammaSum3Coefficient00 : GammaSum3Coefficients ⟨0,by omega⟩ = (word 481154429 1489308892 1820871983 699414569 0 0 0 0) := by rfl
theorem GammaSum3Read00Part0 : slice proofBytes 6098 16 = AspisRefine.Pinned.octets [125,213,173,28,220,12,197,88,47,77,136,108,41,56,176,41] := by
  rw [← slice_slice proofBytes 5168 1024 930 16 (by omega), segmentRead007]
  simp only [slice, segment007, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem GammaSum3Word00 : slice proofBytes 6098 16 = AspisRefine.Pinned.octets [125,213,173,28,220,12,197,88,47,77,136,108,41,56,176,41] := by
  rw [GammaSum3Read00Part0]
  all_goals rfl
theorem GammaSum3Coefficient01 : GammaSum3Coefficients ⟨1,by omega⟩ = (word 1890306041 1188618921 107456801 171034763 0 0 0 0) := by rfl
theorem GammaSum3Read01Part0 : slice proofBytes 6114 16 = AspisRefine.Pinned.octets [249,199,171,112,169,226,216,70,33,169,103,6,139,200,49,10] := by
  rw [← slice_slice proofBytes 5168 1024 946 16 (by omega), segmentRead007]
  simp only [slice, segment007, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem GammaSum3Word01 : slice proofBytes 6114 16 = AspisRefine.Pinned.octets [249,199,171,112,169,226,216,70,33,169,103,6,139,200,49,10] := by
  rw [GammaSum3Read01Part0]
  all_goals rfl
theorem GammaSum3Coefficient02 : GammaSum3Coefficients ⟨2,by omega⟩ = (word 766345514 10313235 1603124939 1719828520 0 0 0 0) := by rfl
theorem GammaSum3Read02Part0 : slice proofBytes 6130 16 = AspisRefine.Pinned.octets [42,129,173,45,19,94,157,0,203,190,141,95,40,128,130,102] := by
  rw [← slice_slice proofBytes 5168 1024 962 16 (by omega), segmentRead007]
  simp only [slice, segment007, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem GammaSum3Word02 : slice proofBytes 6130 16 = AspisRefine.Pinned.octets [42,129,173,45,19,94,157,0,203,190,141,95,40,128,130,102] := by
  rw [GammaSum3Read02Part0]
  all_goals rfl
theorem GammaSum3Coefficient03 : GammaSum3Coefficients ⟨3,by omega⟩ = (word 1314544209 1761073030 1619064207 1759391223 0 0 0 0) := by rfl
theorem GammaSum3Read03Part0 : slice proofBytes 6146 16 = AspisRefine.Pinned.octets [81,90,90,78,134,215,247,104,143,245,128,96,247,45,222,104] := by
  rw [← slice_slice proofBytes 5168 1024 978 16 (by omega), segmentRead007]
  simp only [slice, segment007, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem GammaSum3Word03 : slice proofBytes 6146 16 = AspisRefine.Pinned.octets [81,90,90,78,134,215,247,104,143,245,128,96,247,45,222,104] := by
  rw [GammaSum3Read03Part0]
  all_goals rfl
theorem GammaSum3Coefficient04 : GammaSum3Coefficients ⟨4,by omega⟩ = (word 171901796 1274910674 2121918255 1532423019 0 0 0 0) := by rfl
theorem GammaSum3Read04Part0 : slice proofBytes 6162 16 = AspisRefine.Pinned.octets [100,3,63,10,210,151,253,75,47,231,121,126,107,235,86,91] := by
  rw [← slice_slice proofBytes 5168 1024 994 16 (by omega), segmentRead007]
  simp only [slice, segment007, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem GammaSum3Word04 : slice proofBytes 6162 16 = AspisRefine.Pinned.octets [100,3,63,10,210,151,253,75,47,231,121,126,107,235,86,91] := by
  rw [GammaSum3Read04Part0]
  all_goals rfl
theorem GammaSum3Coefficient05 : GammaSum3Coefficients ⟨5,by omega⟩ = (word 58014439 1142674344 734887333 1966594496 0 0 0 0) := by rfl
theorem GammaSum3Read05Part0 : slice proofBytes 6178 14 = AspisRefine.Pinned.octets [231,58,117,3,168,211,27,68,165,125,205,43,192,217] := by
  rw [← slice_slice proofBytes 5168 1024 1010 14 (by omega), segmentRead007]
  simp only [slice, segment007, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem GammaSum3Read05Part1 : slice proofBytes 6192 2 = AspisRefine.Pinned.octets [55,117] := by
  rw [← slice_slice proofBytes 6192 1024 0 2 (by omega), segmentRead008]
  simp only [slice, segment008, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem GammaSum3Word05 : slice proofBytes 6178 16 = AspisRefine.Pinned.octets [231,58,117,3,168,211,27,68,165,125,205,43,192,217,55,117] := by
  rw [slice_join proofBytes 6178 14 2]
  rw [GammaSum3Read05Part0, GammaSum3Read05Part1]
  all_goals rfl
theorem GammaSum3Coefficient06 : GammaSum3Coefficients ⟨6,by omega⟩ = (word 1398444248 2131875816 56946727 1436273919 0 0 0 0) := by rfl
theorem GammaSum3Read06Part0 : slice proofBytes 6194 16 = AspisRefine.Pinned.octets [216,144,90,83,232,215,17,127,39,240,100,3,255,204,155,85] := by
  rw [← slice_slice proofBytes 6192 1024 2 16 (by omega), segmentRead008]
  simp only [slice, segment008, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem GammaSum3Word06 : slice proofBytes 6194 16 = AspisRefine.Pinned.octets [216,144,90,83,232,215,17,127,39,240,100,3,255,204,155,85] := by
  rw [GammaSum3Read06Part0]
  all_goals rfl
theorem GammaSum3Coefficient07 : GammaSum3Coefficients ⟨7,by omega⟩ = (word 873932773 1144347094 1582274019 1100308135 0 0 0 0) := by rfl
theorem GammaSum3Read07Part0 : slice proofBytes 6210 16 = AspisRefine.Pinned.octets [229,39,23,52,214,89,53,68,227,149,79,94,167,94,149,65] := by
  rw [← slice_slice proofBytes 6192 1024 18 16 (by omega), segmentRead008]
  simp only [slice, segment008, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem GammaSum3Word07 : slice proofBytes 6210 16 = AspisRefine.Pinned.octets [229,39,23,52,214,89,53,68,227,149,79,94,167,94,149,65] := by
  rw [GammaSum3Read07Part0]
  all_goals rfl
theorem GammaSum3Coefficient08 : GammaSum3Coefficients ⟨8,by omega⟩ = (word 1966714552 218696448 1331558680 1204880028 0 0 0 0) := by rfl
theorem GammaSum3Read08Part0 : slice proofBytes 6226 16 = AspisRefine.Pinned.octets [184,174,57,117,0,11,9,13,24,249,93,79,156,2,209,71] := by
  rw [← slice_slice proofBytes 6192 1024 34 16 (by omega), segmentRead008]
  simp only [slice, segment008, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem GammaSum3Word08 : slice proofBytes 6226 16 = AspisRefine.Pinned.octets [184,174,57,117,0,11,9,13,24,249,93,79,156,2,209,71] := by
  rw [GammaSum3Read08Part0]
  all_goals rfl
theorem GammaSum3Coefficient09 : GammaSum3Coefficients ⟨9,by omega⟩ = (word 1583258496 442008161 309708825 691292098 0 0 0 0) := by rfl
theorem GammaSum3Read09Part0 : slice proofBytes 6242 16 = AspisRefine.Pinned.octets [128,155,94,94,97,130,88,26,25,200,117,18,194,71,52,41] := by
  rw [← slice_slice proofBytes 6192 1024 50 16 (by omega), segmentRead008]
  simp only [slice, segment008, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem GammaSum3Word09 : slice proofBytes 6242 16 = AspisRefine.Pinned.octets [128,155,94,94,97,130,88,26,25,200,117,18,194,71,52,41] := by
  rw [GammaSum3Read09Part0]
  all_goals rfl
theorem GammaSum3Coefficient10 : GammaSum3Coefficients ⟨10,by omega⟩ = (word 2029498988 1937543396 1607642042 1052966506 0 0 0 0) := by rfl
theorem GammaSum3Read10Part0 : slice proofBytes 6258 16 = AspisRefine.Pinned.octets [108,178,247,120,228,144,124,115,186,171,210,95,106,254,194,62] := by
  rw [← slice_slice proofBytes 6192 1024 66 16 (by omega), segmentRead008]
  simp only [slice, segment008, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem GammaSum3Word10 : slice proofBytes 6258 16 = AspisRefine.Pinned.octets [108,178,247,120,228,144,124,115,186,171,210,95,106,254,194,62] := by
  rw [GammaSum3Read10Part0]
  all_goals rfl
theorem GammaSum3Coefficient11 : GammaSum3Coefficients ⟨11,by omega⟩ = (word 214786956 520852482 1098707762 1723657659 0 0 0 0) := by rfl
theorem GammaSum3Read11Part0 : slice proofBytes 6274 16 = AspisRefine.Pinned.octets [140,99,205,12,2,148,11,31,50,243,124,65,187,237,188,102] := by
  rw [← slice_slice proofBytes 6192 1024 82 16 (by omega), segmentRead008]
  simp only [slice, segment008, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem GammaSum3Word11 : slice proofBytes 6274 16 = AspisRefine.Pinned.octets [140,99,205,12,2,148,11,31,50,243,124,65,187,237,188,102] := by
  rw [GammaSum3Read11Part0]
  all_goals rfl
theorem GammaSum3Coefficient12 : GammaSum3Coefficients ⟨12,by omega⟩ = (word 2047888084 1349374326 829663163 1674422700 0 0 0 0) := by rfl
theorem GammaSum3Read12Part0 : slice proofBytes 6290 16 = AspisRefine.Pinned.octets [212,74,16,122,118,209,109,80,187,167,115,49,172,169,205,99] := by
  rw [← slice_slice proofBytes 6192 1024 98 16 (by omega), segmentRead008]
  simp only [slice, segment008, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem GammaSum3Word12 : slice proofBytes 6290 16 = AspisRefine.Pinned.octets [212,74,16,122,118,209,109,80,187,167,115,49,172,169,205,99] := by
  rw [GammaSum3Read12Part0]
  all_goals rfl
theorem GammaSum3Coefficient13 : GammaSum3Coefficients ⟨13,by omega⟩ = (word 1771912238 570760099 1611638841 558501042 0 0 0 0) := by rfl
theorem GammaSum3Read13Part0 : slice proofBytes 6306 16 = AspisRefine.Pinned.octets [46,60,157,105,163,27,5,34,57,168,15,96,178,12,74,33] := by
  rw [← slice_slice proofBytes 6192 1024 114 16 (by omega), segmentRead008]
  simp only [slice, segment008, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem GammaSum3Word13 : slice proofBytes 6306 16 = AspisRefine.Pinned.octets [46,60,157,105,163,27,5,34,57,168,15,96,178,12,74,33] := by
  rw [GammaSum3Read13Part0]
  all_goals rfl
theorem GammaSum3Coefficient14 : GammaSum3Coefficients ⟨14,by omega⟩ = (word 178655351 1957859954 707157661 344983265 0 0 0 0) := by rfl
theorem GammaSum3Read14Part0 : slice proofBytes 6322 16 = AspisRefine.Pinned.octets [119,16,166,10,114,146,178,116,157,94,38,42,225,6,144,20] := by
  rw [← slice_slice proofBytes 6192 1024 130 16 (by omega), segmentRead008]
  simp only [slice, segment008, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem GammaSum3Word14 : slice proofBytes 6322 16 = AspisRefine.Pinned.octets [119,16,166,10,114,146,178,116,157,94,38,42,225,6,144,20] := by
  rw [GammaSum3Read14Part0]
  all_goals rfl
theorem GammaSum3Coefficient15 : GammaSum3Coefficients ⟨15,by omega⟩ = (word 1320815013 158606710 1434393269 1103641165 0 0 0 0) := by rfl
theorem GammaSum3Read15Part0 : slice proofBytes 6338 16 = AspisRefine.Pinned.octets [165,9,186,78,118,37,116,9,181,26,127,85,77,58,200,65] := by
  rw [← slice_slice proofBytes 6192 1024 146 16 (by omega), segmentRead008]
  simp only [slice, segment008, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem GammaSum3Word15 : slice proofBytes 6338 16 = AspisRefine.Pinned.octets [165,9,186,78,118,37,116,9,181,26,127,85,77,58,200,65] := by
  rw [GammaSum3Read15Part0]
  all_goals rfl
theorem GammaSum3Coefficient16 : GammaSum3Coefficients ⟨16,by omega⟩ = (word 506089262 765249123 1491823679 837423368 0 0 0 0) := by rfl
theorem GammaSum3Read16Part0 : slice proofBytes 6354 16 = AspisRefine.Pinned.octets [46,79,42,30,99,198,156,45,63,108,235,88,8,17,234,49] := by
  rw [← slice_slice proofBytes 6192 1024 162 16 (by omega), segmentRead008]
  simp only [slice, segment008, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem GammaSum3Word16 : slice proofBytes 6354 16 = AspisRefine.Pinned.octets [46,79,42,30,99,198,156,45,63,108,235,88,8,17,234,49] := by
  rw [GammaSum3Read16Part0]
  all_goals rfl
theorem GammaSum3Coefficient17 : GammaSum3Coefficients ⟨17,by omega⟩ = (word 823980546 1041035269 1302663152 754071171 0 0 0 0) := by rfl
theorem GammaSum3Read17Part0 : slice proofBytes 6370 16 = AspisRefine.Pinned.octets [2,242,28,49,5,240,12,62,240,15,165,77,131,54,242,44] := by
  rw [← slice_slice proofBytes 6192 1024 178 16 (by omega), segmentRead008]
  simp only [slice, segment008, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem GammaSum3Word17 : slice proofBytes 6370 16 = AspisRefine.Pinned.octets [2,242,28,49,5,240,12,62,240,15,165,77,131,54,242,44] := by
  rw [GammaSum3Read17Part0]
  all_goals rfl
theorem GammaSum3Coefficient18 : GammaSum3Coefficients ⟨18,by omega⟩ = (word 529557523 991063086 1116901479 578382121 0 0 0 0) := by rfl
theorem GammaSum3Read18Part0 : slice proofBytes 6386 16 = AspisRefine.Pinned.octets [19,104,144,31,46,108,18,59,103,144,146,66,41,105,121,34] := by
  rw [← slice_slice proofBytes 6192 1024 194 16 (by omega), segmentRead008]
  simp only [slice, segment008, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem GammaSum3Word18 : slice proofBytes 6386 16 = AspisRefine.Pinned.octets [19,104,144,31,46,108,18,59,103,144,146,66,41,105,121,34] := by
  rw [GammaSum3Read18Part0]
  all_goals rfl
theorem GammaSum3Coefficient19 : GammaSum3Coefficients ⟨19,by omega⟩ = (word 1878971085 1362908645 1706265098 1036951411 0 0 0 0) := by rfl
theorem GammaSum3Read19Part0 : slice proofBytes 6402 16 = AspisRefine.Pinned.octets [205,210,254,111,229,85,60,81,10,138,179,101,115,159,206,61] := by
  rw [← slice_slice proofBytes 6192 1024 210 16 (by omega), segmentRead008]
  simp only [slice, segment008, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem GammaSum3Word19 : slice proofBytes 6402 16 = AspisRefine.Pinned.octets [205,210,254,111,229,85,60,81,10,138,179,101,115,159,206,61] := by
  rw [GammaSum3Read19Part0]
  all_goals rfl
theorem GammaSum3Coefficient20 : GammaSum3Coefficients ⟨20,by omega⟩ = (word 835570771 217058413 1962596672 796981635 0 0 0 0) := by rfl
theorem GammaSum3Read20Part0 : slice proofBytes 6418 16 = AspisRefine.Pinned.octets [83,204,205,49,109,12,240,12,64,217,250,116,131,249,128,47] := by
  rw [← slice_slice proofBytes 6192 1024 226 16 (by omega), segmentRead008]
  simp only [slice, segment008, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem GammaSum3Word20 : slice proofBytes 6418 16 = AspisRefine.Pinned.octets [83,204,205,49,109,12,240,12,64,217,250,116,131,249,128,47] := by
  rw [GammaSum3Read20Part0]
  all_goals rfl
theorem GammaSum3Coefficient21 : GammaSum3Coefficients ⟨21,by omega⟩ = (word 754279348 775561085 1996447771 1840346569 0 0 0 0) := by rfl
theorem GammaSum3Read21Part0 : slice proofBytes 6434 16 = AspisRefine.Pinned.octets [180,99,245,44,125,31,58,46,27,96,255,118,201,117,177,109] := by
  rw [← slice_slice proofBytes 6192 1024 242 16 (by omega), segmentRead008]
  simp only [slice, segment008, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem GammaSum3Word21 : slice proofBytes 6434 16 = AspisRefine.Pinned.octets [180,99,245,44,125,31,58,46,27,96,255,118,201,117,177,109] := by
  rw [GammaSum3Read21Part0]
  all_goals rfl
theorem GammaSum3Coefficient22 : GammaSum3Coefficients ⟨22,by omega⟩ = (word 1985411798 1326648940 529147035 22471158 0 0 0 0) := by rfl
theorem GammaSum3Read22Part0 : slice proofBytes 6450 16 = AspisRefine.Pinned.octets [214,250,86,118,108,14,19,79,155,36,138,31,246,225,86,1] := by
  rw [← slice_slice proofBytes 6192 1024 258 16 (by omega), segmentRead008]
  simp only [slice, segment008, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem GammaSum3Word22 : slice proofBytes 6450 16 = AspisRefine.Pinned.octets [214,250,86,118,108,14,19,79,155,36,138,31,246,225,86,1] := by
  rw [GammaSum3Read22Part0]
  all_goals rfl
theorem GammaSum3Coefficient23 : GammaSum3Coefficients ⟨23,by omega⟩ = (word 2056568063 1013834069 731292626 1242963375 0 0 0 0) := by rfl
theorem GammaSum3Read23Part0 : slice proofBytes 6466 16 = AspisRefine.Pinned.octets [255,188,148,122,85,225,109,60,210,163,150,43,175,29,22,74] := by
  rw [← slice_slice proofBytes 6192 1024 274 16 (by omega), segmentRead008]
  simp only [slice, segment008, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem GammaSum3Word23 : slice proofBytes 6466 16 = AspisRefine.Pinned.octets [255,188,148,122,85,225,109,60,210,163,150,43,175,29,22,74] := by
  rw [GammaSum3Read23Part0]
  all_goals rfl
theorem GammaSum3Coefficient24 : GammaSum3Coefficients ⟨24,by omega⟩ = (word 53412422 1413312004 164368395 2114283802 0 0 0 0) := by rfl
theorem GammaSum3Read24Part0 : slice proofBytes 6482 16 = AspisRefine.Pinned.octets [70,2,47,3,4,110,61,84,11,16,204,9,26,105,5,126] := by
  rw [← slice_slice proofBytes 6192 1024 290 16 (by omega), segmentRead008]
  simp only [slice, segment008, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem GammaSum3Word24 : slice proofBytes 6482 16 = AspisRefine.Pinned.octets [70,2,47,3,4,110,61,84,11,16,204,9,26,105,5,126] := by
  rw [GammaSum3Read24Part0]
  all_goals rfl
theorem GammaSum3Coefficient25 : GammaSum3Coefficients ⟨25,by omega⟩ = (word 726748365 1084175004 2088328003 1387765002 0 0 0 0) := by rfl
theorem GammaSum3Read25Part0 : slice proofBytes 6498 16 = AspisRefine.Pinned.octets [205,76,81,43,156,50,159,64,67,91,121,124,10,157,183,82] := by
  rw [← slice_slice proofBytes 6192 1024 306 16 (by omega), segmentRead008]
  simp only [slice, segment008, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem GammaSum3Word25 : slice proofBytes 6498 16 = AspisRefine.Pinned.octets [205,76,81,43,156,50,159,64,67,91,121,124,10,157,183,82] := by
  rw [GammaSum3Read25Part0]
  all_goals rfl
theorem GammaSum3Coefficient26 : GammaSum3Coefficients ⟨26,by omega⟩ = (word 531503584 823057777 1307348383 583338766 0 0 0 0) := by rfl
theorem GammaSum3Read26Part0 : slice proofBytes 6514 16 = AspisRefine.Pinned.octets [224,25,174,31,113,221,14,49,159,141,236,77,14,11,197,34] := by
  rw [← slice_slice proofBytes 6192 1024 322 16 (by omega), segmentRead008]
  simp only [slice, segment008, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem GammaSum3Word26 : slice proofBytes 6514 16 = AspisRefine.Pinned.octets [224,25,174,31,113,221,14,49,159,141,236,77,14,11,197,34] := by
  rw [GammaSum3Read26Part0]
  all_goals rfl
theorem GammaSum3Coefficient27 : GammaSum3Coefficients ⟨27,by omega⟩ = (word 827871504 1069671973 2128999111 1703774873 0 0 0 0) := by rfl
theorem GammaSum3Read27Part0 : slice proofBytes 6530 16 = AspisRefine.Pinned.octets [16,81,88,49,37,230,193,63,199,242,229,126,153,138,141,101] := by
  rw [← slice_slice proofBytes 6192 1024 338 16 (by omega), segmentRead008]
  simp only [slice, segment008, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem GammaSum3Word27 : slice proofBytes 6530 16 = AspisRefine.Pinned.octets [16,81,88,49,37,230,193,63,199,242,229,126,153,138,141,101] := by
  rw [GammaSum3Read27Part0]
  all_goals rfl
theorem GammaSum3Coefficient28 : GammaSum3Coefficients ⟨28,by omega⟩ = (word 146815649 1764625327 840285672 2079370435 0 0 0 0) := by rfl
theorem GammaSum3Read28Part0 : slice proofBytes 6546 16 = AspisRefine.Pinned.octets [161,58,192,8,175,11,46,105,232,189,21,50,195,172,240,123] := by
  rw [← slice_slice proofBytes 6192 1024 354 16 (by omega), segmentRead008]
  simp only [slice, segment008, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem GammaSum3Word28 : slice proofBytes 6546 16 = AspisRefine.Pinned.octets [161,58,192,8,175,11,46,105,232,189,21,50,195,172,240,123] := by
  rw [GammaSum3Read28Part0]
  all_goals rfl
attribute [local irreducible] proofBytes
theorem GammaSum3CompactRead : slice proofBytes 6098 464 = HonestCompactValues.compactValues GammaSum3Low := by
  apply eq_from_slices 29 16
  · rw [AspisOneTx.slice_length proofBytes 6098 464 (by rw [proofBytes_length]; omega)]
  · rw [HonestCompactValues.compactValues_length]
  · intro k hk
    interval_cases k
    · rw [slice_slice proofBytes 6098 464 0 16 (by omega),HonestCompactValues.compactValues_slice GammaSum3Low ⟨0,by omega⟩,GammaSum3Word00,compact_low_coordinates]
      change AspisRefine.Pinned.octets [125,213,173,28,220,12,197,88,47,77,136,108,41,56,176,41] = ExactLeafFieldCodec.encodeQM31 (GammaSum3Coefficients ⟨0,by omega⟩).re
      rw [GammaSum3Coefficient00,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 6098 464 16 16 (by omega),HonestCompactValues.compactValues_slice GammaSum3Low ⟨1,by omega⟩,GammaSum3Word01,compact_low_coordinates]
      change AspisRefine.Pinned.octets [249,199,171,112,169,226,216,70,33,169,103,6,139,200,49,10] = ExactLeafFieldCodec.encodeQM31 (GammaSum3Coefficients ⟨1,by omega⟩).re
      rw [GammaSum3Coefficient01,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 6098 464 32 16 (by omega),HonestCompactValues.compactValues_slice GammaSum3Low ⟨2,by omega⟩,GammaSum3Word02,compact_low_coordinates]
      change AspisRefine.Pinned.octets [42,129,173,45,19,94,157,0,203,190,141,95,40,128,130,102] = ExactLeafFieldCodec.encodeQM31 (GammaSum3Coefficients ⟨2,by omega⟩).re
      rw [GammaSum3Coefficient02,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 6098 464 48 16 (by omega),HonestCompactValues.compactValues_slice GammaSum3Low ⟨3,by omega⟩,GammaSum3Word03,compact_low_coordinates]
      change AspisRefine.Pinned.octets [81,90,90,78,134,215,247,104,143,245,128,96,247,45,222,104] = ExactLeafFieldCodec.encodeQM31 (GammaSum3Coefficients ⟨3,by omega⟩).re
      rw [GammaSum3Coefficient03,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 6098 464 64 16 (by omega),HonestCompactValues.compactValues_slice GammaSum3Low ⟨4,by omega⟩,GammaSum3Word04,compact_low_coordinates]
      change AspisRefine.Pinned.octets [100,3,63,10,210,151,253,75,47,231,121,126,107,235,86,91] = ExactLeafFieldCodec.encodeQM31 (GammaSum3Coefficients ⟨4,by omega⟩).re
      rw [GammaSum3Coefficient04,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 6098 464 80 16 (by omega),HonestCompactValues.compactValues_slice GammaSum3Low ⟨5,by omega⟩,GammaSum3Word05,compact_low_coordinates]
      change AspisRefine.Pinned.octets [231,58,117,3,168,211,27,68,165,125,205,43,192,217,55,117] = ExactLeafFieldCodec.encodeQM31 (GammaSum3Coefficients ⟨5,by omega⟩).re
      rw [GammaSum3Coefficient05,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 6098 464 96 16 (by omega),HonestCompactValues.compactValues_slice GammaSum3Low ⟨6,by omega⟩,GammaSum3Word06,compact_low_coordinates]
      change AspisRefine.Pinned.octets [216,144,90,83,232,215,17,127,39,240,100,3,255,204,155,85] = ExactLeafFieldCodec.encodeQM31 (GammaSum3Coefficients ⟨6,by omega⟩).re
      rw [GammaSum3Coefficient06,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 6098 464 112 16 (by omega),HonestCompactValues.compactValues_slice GammaSum3Low ⟨7,by omega⟩,GammaSum3Word07,compact_low_coordinates]
      change AspisRefine.Pinned.octets [229,39,23,52,214,89,53,68,227,149,79,94,167,94,149,65] = ExactLeafFieldCodec.encodeQM31 (GammaSum3Coefficients ⟨7,by omega⟩).re
      rw [GammaSum3Coefficient07,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 6098 464 128 16 (by omega),HonestCompactValues.compactValues_slice GammaSum3Low ⟨8,by omega⟩,GammaSum3Word08,compact_low_coordinates]
      change AspisRefine.Pinned.octets [184,174,57,117,0,11,9,13,24,249,93,79,156,2,209,71] = ExactLeafFieldCodec.encodeQM31 (GammaSum3Coefficients ⟨8,by omega⟩).re
      rw [GammaSum3Coefficient08,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 6098 464 144 16 (by omega),HonestCompactValues.compactValues_slice GammaSum3Low ⟨9,by omega⟩,GammaSum3Word09,compact_low_coordinates]
      change AspisRefine.Pinned.octets [128,155,94,94,97,130,88,26,25,200,117,18,194,71,52,41] = ExactLeafFieldCodec.encodeQM31 (GammaSum3Coefficients ⟨9,by omega⟩).re
      rw [GammaSum3Coefficient09,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 6098 464 160 16 (by omega),HonestCompactValues.compactValues_slice GammaSum3Low ⟨10,by omega⟩,GammaSum3Word10,compact_low_coordinates]
      change AspisRefine.Pinned.octets [108,178,247,120,228,144,124,115,186,171,210,95,106,254,194,62] = ExactLeafFieldCodec.encodeQM31 (GammaSum3Coefficients ⟨10,by omega⟩).re
      rw [GammaSum3Coefficient10,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 6098 464 176 16 (by omega),HonestCompactValues.compactValues_slice GammaSum3Low ⟨11,by omega⟩,GammaSum3Word11,compact_low_coordinates]
      change AspisRefine.Pinned.octets [140,99,205,12,2,148,11,31,50,243,124,65,187,237,188,102] = ExactLeafFieldCodec.encodeQM31 (GammaSum3Coefficients ⟨11,by omega⟩).re
      rw [GammaSum3Coefficient11,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 6098 464 192 16 (by omega),HonestCompactValues.compactValues_slice GammaSum3Low ⟨12,by omega⟩,GammaSum3Word12,compact_low_coordinates]
      change AspisRefine.Pinned.octets [212,74,16,122,118,209,109,80,187,167,115,49,172,169,205,99] = ExactLeafFieldCodec.encodeQM31 (GammaSum3Coefficients ⟨12,by omega⟩).re
      rw [GammaSum3Coefficient12,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 6098 464 208 16 (by omega),HonestCompactValues.compactValues_slice GammaSum3Low ⟨13,by omega⟩,GammaSum3Word13,compact_low_coordinates]
      change AspisRefine.Pinned.octets [46,60,157,105,163,27,5,34,57,168,15,96,178,12,74,33] = ExactLeafFieldCodec.encodeQM31 (GammaSum3Coefficients ⟨13,by omega⟩).re
      rw [GammaSum3Coefficient13,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 6098 464 224 16 (by omega),HonestCompactValues.compactValues_slice GammaSum3Low ⟨14,by omega⟩,GammaSum3Word14,compact_low_coordinates]
      change AspisRefine.Pinned.octets [119,16,166,10,114,146,178,116,157,94,38,42,225,6,144,20] = ExactLeafFieldCodec.encodeQM31 (GammaSum3Coefficients ⟨14,by omega⟩).re
      rw [GammaSum3Coefficient14,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 6098 464 240 16 (by omega),HonestCompactValues.compactValues_slice GammaSum3Low ⟨15,by omega⟩,GammaSum3Word15,compact_low_coordinates]
      change AspisRefine.Pinned.octets [165,9,186,78,118,37,116,9,181,26,127,85,77,58,200,65] = ExactLeafFieldCodec.encodeQM31 (GammaSum3Coefficients ⟨15,by omega⟩).re
      rw [GammaSum3Coefficient15,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 6098 464 256 16 (by omega),HonestCompactValues.compactValues_slice GammaSum3Low ⟨16,by omega⟩,GammaSum3Word16,compact_low_coordinates]
      change AspisRefine.Pinned.octets [46,79,42,30,99,198,156,45,63,108,235,88,8,17,234,49] = ExactLeafFieldCodec.encodeQM31 (GammaSum3Coefficients ⟨16,by omega⟩).re
      rw [GammaSum3Coefficient16,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 6098 464 272 16 (by omega),HonestCompactValues.compactValues_slice GammaSum3Low ⟨17,by omega⟩,GammaSum3Word17,compact_low_coordinates]
      change AspisRefine.Pinned.octets [2,242,28,49,5,240,12,62,240,15,165,77,131,54,242,44] = ExactLeafFieldCodec.encodeQM31 (GammaSum3Coefficients ⟨17,by omega⟩).re
      rw [GammaSum3Coefficient17,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 6098 464 288 16 (by omega),HonestCompactValues.compactValues_slice GammaSum3Low ⟨18,by omega⟩,GammaSum3Word18,compact_low_coordinates]
      change AspisRefine.Pinned.octets [19,104,144,31,46,108,18,59,103,144,146,66,41,105,121,34] = ExactLeafFieldCodec.encodeQM31 (GammaSum3Coefficients ⟨18,by omega⟩).re
      rw [GammaSum3Coefficient18,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 6098 464 304 16 (by omega),HonestCompactValues.compactValues_slice GammaSum3Low ⟨19,by omega⟩,GammaSum3Word19,compact_low_coordinates]
      change AspisRefine.Pinned.octets [205,210,254,111,229,85,60,81,10,138,179,101,115,159,206,61] = ExactLeafFieldCodec.encodeQM31 (GammaSum3Coefficients ⟨19,by omega⟩).re
      rw [GammaSum3Coefficient19,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 6098 464 320 16 (by omega),HonestCompactValues.compactValues_slice GammaSum3Low ⟨20,by omega⟩,GammaSum3Word20,compact_low_coordinates]
      change AspisRefine.Pinned.octets [83,204,205,49,109,12,240,12,64,217,250,116,131,249,128,47] = ExactLeafFieldCodec.encodeQM31 (GammaSum3Coefficients ⟨20,by omega⟩).re
      rw [GammaSum3Coefficient20,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 6098 464 336 16 (by omega),HonestCompactValues.compactValues_slice GammaSum3Low ⟨21,by omega⟩,GammaSum3Word21,compact_low_coordinates]
      change AspisRefine.Pinned.octets [180,99,245,44,125,31,58,46,27,96,255,118,201,117,177,109] = ExactLeafFieldCodec.encodeQM31 (GammaSum3Coefficients ⟨21,by omega⟩).re
      rw [GammaSum3Coefficient21,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 6098 464 352 16 (by omega),HonestCompactValues.compactValues_slice GammaSum3Low ⟨22,by omega⟩,GammaSum3Word22,compact_low_coordinates]
      change AspisRefine.Pinned.octets [214,250,86,118,108,14,19,79,155,36,138,31,246,225,86,1] = ExactLeafFieldCodec.encodeQM31 (GammaSum3Coefficients ⟨22,by omega⟩).re
      rw [GammaSum3Coefficient22,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 6098 464 368 16 (by omega),HonestCompactValues.compactValues_slice GammaSum3Low ⟨23,by omega⟩,GammaSum3Word23,compact_low_coordinates]
      change AspisRefine.Pinned.octets [255,188,148,122,85,225,109,60,210,163,150,43,175,29,22,74] = ExactLeafFieldCodec.encodeQM31 (GammaSum3Coefficients ⟨23,by omega⟩).re
      rw [GammaSum3Coefficient23,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 6098 464 384 16 (by omega),HonestCompactValues.compactValues_slice GammaSum3Low ⟨24,by omega⟩,GammaSum3Word24,compact_low_coordinates]
      change AspisRefine.Pinned.octets [70,2,47,3,4,110,61,84,11,16,204,9,26,105,5,126] = ExactLeafFieldCodec.encodeQM31 (GammaSum3Coefficients ⟨24,by omega⟩).re
      rw [GammaSum3Coefficient24,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 6098 464 400 16 (by omega),HonestCompactValues.compactValues_slice GammaSum3Low ⟨25,by omega⟩,GammaSum3Word25,compact_low_coordinates]
      change AspisRefine.Pinned.octets [205,76,81,43,156,50,159,64,67,91,121,124,10,157,183,82] = ExactLeafFieldCodec.encodeQM31 (GammaSum3Coefficients ⟨25,by omega⟩).re
      rw [GammaSum3Coefficient25,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 6098 464 416 16 (by omega),HonestCompactValues.compactValues_slice GammaSum3Low ⟨26,by omega⟩,GammaSum3Word26,compact_low_coordinates]
      change AspisRefine.Pinned.octets [224,25,174,31,113,221,14,49,159,141,236,77,14,11,197,34] = ExactLeafFieldCodec.encodeQM31 (GammaSum3Coefficients ⟨26,by omega⟩).re
      rw [GammaSum3Coefficient26,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 6098 464 432 16 (by omega),HonestCompactValues.compactValues_slice GammaSum3Low ⟨27,by omega⟩,GammaSum3Word27,compact_low_coordinates]
      change AspisRefine.Pinned.octets [16,81,88,49,37,230,193,63,199,242,229,126,153,138,141,101] = ExactLeafFieldCodec.encodeQM31 (GammaSum3Coefficients ⟨27,by omega⟩).re
      rw [GammaSum3Coefficient27,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 6098 464 448 16 (by omega),HonestCompactValues.compactValues_slice GammaSum3Low ⟨28,by omega⟩,GammaSum3Word28,compact_low_coordinates]
      change AspisRefine.Pinned.octets [161,58,192,8,175,11,46,105,232,189,21,50,195,172,240,123] = ExactLeafFieldCodec.encodeQM31 (GammaSum3Coefficients ⟨28,by omega⟩).re
      rw [GammaSum3Coefficient28,word,encode_qm31_coordinates]
      rfl
#print axioms GammaSum3CompactRead
end AspisRefine.PinnedArithmetic
