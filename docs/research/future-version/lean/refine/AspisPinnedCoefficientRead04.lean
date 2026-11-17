import AspisPinnedArithmeticSemantic04
import AspisPinnedSemanticParse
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
def Semantic04Low : SemanticCoefficientCodec.Coefficients := fun i => ⟨Semantic04Coefficients i,by fin_cases i <;> rfl⟩
theorem Semantic04Coefficient00 : Semantic04Coefficients ⟨0,by omega⟩ = (word 449195381 1807937781 1152496874 2116329999 0 0 0 0) := by rfl
theorem Semantic04Read00Part0 : slice proofBytes 1988 16 = AspisRefine.Pinned.octets [117,45,198,26,245,240,194,107,234,180,177,68,15,162,36,126] := by
  rw [← slice_slice proofBytes 1072 1024 916 16 (by omega), segmentRead003]
  simp only [slice, segment003, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic04Word00 : slice proofBytes 1988 16 = AspisRefine.Pinned.octets [117,45,198,26,245,240,194,107,234,180,177,68,15,162,36,126] := Semantic04Read00Part0
theorem Semantic04Coefficient01 : Semantic04Coefficients ⟨1,by omega⟩ = (word 715897534 1854047635 1070186212 813253182 0 0 0 0) := by rfl
theorem Semantic04Read01Part0 : slice proofBytes 2004 16 = AspisRefine.Pinned.octets [190,186,171,42,147,133,130,110,228,190,201,63,62,66,121,48] := by
  rw [← slice_slice proofBytes 1072 1024 932 16 (by omega), segmentRead003]
  simp only [slice, segment003, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic04Word01 : slice proofBytes 2004 16 = AspisRefine.Pinned.octets [190,186,171,42,147,133,130,110,228,190,201,63,62,66,121,48] := Semantic04Read01Part0
theorem Semantic04Coefficient02 : Semantic04Coefficients ⟨2,by omega⟩ = (word 2087196864 534830190 782848718 1953359382 0 0 0 0) := by rfl
theorem Semantic04Read02Part0 : slice proofBytes 2020 16 = AspisRefine.Pinned.octets [192,24,104,124,110,220,224,31,206,82,169,46,22,230,109,116] := by
  rw [← slice_slice proofBytes 1072 1024 948 16 (by omega), segmentRead003]
  simp only [slice, segment003, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic04Word02 : slice proofBytes 2020 16 = AspisRefine.Pinned.octets [192,24,104,124,110,220,224,31,206,82,169,46,22,230,109,116] := Semantic04Read02Part0
theorem Semantic04Coefficient03 : Semantic04Coefficients ⟨3,by omega⟩ = (word 876215078 1516514415 198078567 4392372 0 0 0 0) := by rfl
theorem Semantic04Read03Part0 : slice proofBytes 2036 16 = AspisRefine.Pinned.octets [38,251,57,52,111,44,100,90,103,112,206,11,180,5,67,0] := by
  rw [← slice_slice proofBytes 1072 1024 964 16 (by omega), segmentRead003]
  simp only [slice, segment003, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic04Word03 : slice proofBytes 2036 16 = AspisRefine.Pinned.octets [38,251,57,52,111,44,100,90,103,112,206,11,180,5,67,0] := Semantic04Read03Part0
theorem Semantic04Coefficient04 : Semantic04Coefficients ⟨4,by omega⟩ = (word 1486710674 69942807 1875430321 1947326346 0 0 0 0) := by rfl
theorem Semantic04Read04Part0 : slice proofBytes 2052 16 = AspisRefine.Pinned.octets [146,103,157,88,23,62,43,4,177,203,200,111,138,215,17,116] := by
  rw [← slice_slice proofBytes 1072 1024 980 16 (by omega), segmentRead003]
  simp only [slice, segment003, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic04Word04 : slice proofBytes 2052 16 = AspisRefine.Pinned.octets [146,103,157,88,23,62,43,4,177,203,200,111,138,215,17,116] := Semantic04Read04Part0
theorem Semantic04Coefficient05 : Semantic04Coefficients ⟨5,by omega⟩ = (word 1793401841 257630315 841695995 280613654 0 0 0 0) := by rfl
theorem Semantic04Read05Part0 : slice proofBytes 2068 16 = AspisRefine.Pinned.octets [241,35,229,106,107,32,91,15,251,66,43,50,22,211,185,16] := by
  rw [← slice_slice proofBytes 1072 1024 996 16 (by omega), segmentRead003]
  simp only [slice, segment003, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic04Word05 : slice proofBytes 2068 16 = AspisRefine.Pinned.octets [241,35,229,106,107,32,91,15,251,66,43,50,22,211,185,16] := Semantic04Read05Part0
theorem Semantic04Coefficient06 : Semantic04Coefficients ⟨6,by omega⟩ = (word 1534431485 911012636 696734689 1236214133 0 0 0 0) := by rfl
theorem Semantic04Read06Part0 : slice proofBytes 2084 12 = AspisRefine.Pinned.octets [253,144,117,91,28,243,76,54,225,83,135,41] := by
  rw [← slice_slice proofBytes 1072 1024 1012 12 (by omega), segmentRead003]
  simp only [slice, segment003, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic04Read06Part1 : slice proofBytes 2096 4 = AspisRefine.Pinned.octets [117,33,175,73] := by
  rw [← slice_slice proofBytes 2096 1024 0 4 (by omega), segmentRead004]
  simp only [slice, segment004, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic04Word06 : slice proofBytes 2084 16 = AspisRefine.Pinned.octets [253,144,117,91,28,243,76,54,225,83,135,41,117,33,175,73] := by
  rw [slice_join proofBytes 2084 12 4]
  rw [Semantic04Read06Part0, Semantic04Read06Part1]
  rfl
theorem Semantic04Coefficient07 : Semantic04Coefficients ⟨7,by omega⟩ = (word 417249180 1333845681 933438905 919367549 0 0 0 0) := by rfl
theorem Semantic04Read07Part0 : slice proofBytes 2100 16 = AspisRefine.Pinned.octets [156,183,222,24,177,222,128,79,185,37,163,55,125,111,204,54] := by
  rw [← slice_slice proofBytes 2096 1024 4 16 (by omega), segmentRead004]
  simp only [slice, segment004, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic04Word07 : slice proofBytes 2100 16 = AspisRefine.Pinned.octets [156,183,222,24,177,222,128,79,185,37,163,55,125,111,204,54] := Semantic04Read07Part0
theorem Semantic04Coefficient08 : Semantic04Coefficients ⟨8,by omega⟩ = (word 857040850 892412825 2020187868 1867692670 0 0 0 0) := by rfl
theorem Semantic04Read08Part0 : slice proofBytes 2116 16 = AspisRefine.Pinned.octets [210,103,21,51,153,35,49,53,220,158,105,120,126,186,82,111] := by
  rw [← slice_slice proofBytes 2096 1024 20 16 (by omega), segmentRead004]
  simp only [slice, segment004, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic04Word08 : slice proofBytes 2116 16 = AspisRefine.Pinned.octets [210,103,21,51,153,35,49,53,220,158,105,120,126,186,82,111] := Semantic04Read08Part0
theorem Semantic04Coefficient09 : Semantic04Coefficients ⟨9,by omega⟩ = (word 1249549168 788412508 253617259 1605522124 0 0 0 0) := by rfl
theorem Semantic04Read09Part0 : slice proofBytes 2132 16 = AspisRefine.Pinned.octets [112,155,122,74,92,56,254,46,107,228,29,15,204,82,178,95] := by
  rw [← slice_slice proofBytes 2096 1024 36 16 (by omega), segmentRead004]
  simp only [slice, segment004, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic04Word09 : slice proofBytes 2132 16 = AspisRefine.Pinned.octets [112,155,122,74,92,56,254,46,107,228,29,15,204,82,178,95] := Semantic04Read09Part0
theorem Semantic04Coefficient10 : Semantic04Coefficients ⟨10,by omega⟩ = (word 1971594760 2124805847 1811414510 800923079 0 0 0 0) := by rfl
theorem Semantic04Read10Part0 : slice proofBytes 2148 16 = AspisRefine.Pinned.octets [8,38,132,117,215,246,165,126,238,253,247,107,199,29,189,47] := by
  rw [← slice_slice proofBytes 2096 1024 52 16 (by omega), segmentRead004]
  simp only [slice, segment004, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic04Word10 : slice proofBytes 2148 16 = AspisRefine.Pinned.octets [8,38,132,117,215,246,165,126,238,253,247,107,199,29,189,47] := Semantic04Read10Part0
theorem Semantic04Coefficient11 : Semantic04Coefficients ⟨11,by omega⟩ = (word 875834816 1352783357 1828783195 373720866 0 0 0 0) := by rfl
theorem Semantic04Read11Part0 : slice proofBytes 2164 16 = AspisRefine.Pinned.octets [192,45,52,52,253,213,161,80,91,4,1,109,34,135,70,22] := by
  rw [← slice_slice proofBytes 2096 1024 68 16 (by omega), segmentRead004]
  simp only [slice, segment004, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic04Word11 : slice proofBytes 2164 16 = AspisRefine.Pinned.octets [192,45,52,52,253,213,161,80,91,4,1,109,34,135,70,22] := Semantic04Read11Part0
theorem Semantic04Coefficient12 : Semantic04Coefficients ⟨12,by omega⟩ = (word 1601990381 2017146115 1401794773 900725543 0 0 0 0) := by rfl
theorem Semantic04Read12Part0 : slice proofBytes 2180 16 = AspisRefine.Pinned.octets [237,110,124,95,3,53,59,120,213,176,141,83,39,251,175,53] := by
  rw [← slice_slice proofBytes 2096 1024 84 16 (by omega), segmentRead004]
  simp only [slice, segment004, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic04Word12 : slice proofBytes 2180 16 = AspisRefine.Pinned.octets [237,110,124,95,3,53,59,120,213,176,141,83,39,251,175,53] := Semantic04Read12Part0
theorem Semantic04Coefficient13 : Semantic04Coefficients ⟨13,by omega⟩ = (word 756753254 1316349068 451973900 1492304640 0 0 0 0) := by rfl
theorem Semantic04Read13Part0 : slice proofBytes 2196 16 = AspisRefine.Pinned.octets [102,35,27,45,140,228,117,78,12,147,240,26,0,195,242,88] := by
  rw [← slice_slice proofBytes 2096 1024 100 16 (by omega), segmentRead004]
  simp only [slice, segment004, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic04Word13 : slice proofBytes 2196 16 = AspisRefine.Pinned.octets [102,35,27,45,140,228,117,78,12,147,240,26,0,195,242,88] := Semantic04Read13Part0
theorem Semantic04Coefficient14 : Semantic04Coefficients ⟨14,by omega⟩ = (word 1339798162 1790248177 332145325 1439404381 0 0 0 0) := by rfl
theorem Semantic04Read14Part0 : slice proofBytes 2212 16 = AspisRefine.Pinned.octets [146,178,219,79,241,4,181,106,173,34,204,19,93,145,203,85] := by
  rw [← slice_slice proofBytes 2096 1024 116 16 (by omega), segmentRead004]
  simp only [slice, segment004, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic04Word14 : slice proofBytes 2212 16 = AspisRefine.Pinned.octets [146,178,219,79,241,4,181,106,173,34,204,19,93,145,203,85] := Semantic04Read14Part0
theorem Semantic04Coefficient15 : Semantic04Coefficients ⟨15,by omega⟩ = (word 1328887277 1424088728 1784436900 723305180 0 0 0 0) := by rfl
theorem Semantic04Read15Part0 : slice proofBytes 2228 16 = AspisRefine.Pinned.octets [237,53,53,79,152,222,225,84,164,88,92,106,220,194,28,43] := by
  rw [← slice_slice proofBytes 2096 1024 132 16 (by omega), segmentRead004]
  simp only [slice, segment004, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic04Word15 : slice proofBytes 2228 16 = AspisRefine.Pinned.octets [237,53,53,79,152,222,225,84,164,88,92,106,220,194,28,43] := Semantic04Read15Part0
theorem Semantic04Coefficient16 : Semantic04Coefficients ⟨16,by omega⟩ = (word 985950513 52340097 769191191 1976534383 0 0 0 0) := by rfl
theorem Semantic04Read16Part0 : slice proofBytes 2244 16 = AspisRefine.Pinned.octets [49,105,196,58,129,165,30,3,23,237,216,45,111,133,207,117] := by
  rw [← slice_slice proofBytes 2096 1024 148 16 (by omega), segmentRead004]
  simp only [slice, segment004, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic04Word16 : slice proofBytes 2244 16 = AspisRefine.Pinned.octets [49,105,196,58,129,165,30,3,23,237,216,45,111,133,207,117] := Semantic04Read16Part0
theorem Semantic04Coefficient17 : Semantic04Coefficients ⟨17,by omega⟩ = (word 776112924 1198426589 260139441 2016459147 0 0 0 0) := by rfl
theorem Semantic04Read17Part0 : slice proofBytes 2260 16 = AspisRefine.Pinned.octets [28,139,66,46,221,137,110,71,177,105,129,15,139,185,48,120] := by
  rw [← slice_slice proofBytes 2096 1024 164 16 (by omega), segmentRead004]
  simp only [slice, segment004, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic04Word17 : slice proofBytes 2260 16 = AspisRefine.Pinned.octets [28,139,66,46,221,137,110,71,177,105,129,15,139,185,48,120] := Semantic04Read17Part0
theorem Semantic04Coefficient18 : Semantic04Coefficients ⟨18,by omega⟩ = (word 2042598075 1649464177 557474232 1559458361 0 0 0 0) := by rfl
theorem Semantic04Read18Part0 : slice proofBytes 2276 16 = AspisRefine.Pinned.octets [187,146,191,121,113,211,80,98,184,97,58,33,57,114,243,92] := by
  rw [← slice_slice proofBytes 2096 1024 180 16 (by omega), segmentRead004]
  simp only [slice, segment004, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic04Word18 : slice proofBytes 2276 16 = AspisRefine.Pinned.octets [187,146,191,121,113,211,80,98,184,97,58,33,57,114,243,92] := Semantic04Read18Part0
theorem Semantic04Coefficient19 : Semantic04Coefficients ⟨19,by omega⟩ = (word 199042403 534761888 552402984 212500121 0 0 0 0) := by rfl
theorem Semantic04Read19Part0 : slice proofBytes 2292 16 = AspisRefine.Pinned.octets [99,37,221,11,160,209,223,31,40,0,237,32,153,126,170,12] := by
  rw [← slice_slice proofBytes 2096 1024 196 16 (by omega), segmentRead004]
  simp only [slice, segment004, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic04Word19 : slice proofBytes 2292 16 = AspisRefine.Pinned.octets [99,37,221,11,160,209,223,31,40,0,237,32,153,126,170,12] := Semantic04Read19Part0
theorem Semantic04Coefficient20 : Semantic04Coefficients ⟨20,by omega⟩ = (word 681565097 447105191 1207703975 2060841509 0 0 0 0) := by rfl
theorem Semantic04Read20Part0 : slice proofBytes 2308 16 = AspisRefine.Pinned.octets [169,219,159,40,167,72,166,26,167,25,252,71,37,242,213,122] := by
  rw [← slice_slice proofBytes 2096 1024 212 16 (by omega), segmentRead004]
  simp only [slice, segment004, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic04Word20 : slice proofBytes 2308 16 = AspisRefine.Pinned.octets [169,219,159,40,167,72,166,26,167,25,252,71,37,242,213,122] := Semantic04Read20Part0
theorem Semantic04Coefficient21 : Semantic04Coefficients ⟨21,by omega⟩ = (word 865199319 1958255938 862002292 1903779954 0 0 0 0) := by rfl
theorem Semantic04Read21Part0 : slice proofBytes 2324 16 = AspisRefine.Pinned.octets [215,228,145,51,66,157,184,116,116,28,97,51,114,96,121,113] := by
  rw [← slice_slice proofBytes 2096 1024 228 16 (by omega), segmentRead004]
  simp only [slice, segment004, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic04Word21 : slice proofBytes 2324 16 = AspisRefine.Pinned.octets [215,228,145,51,66,157,184,116,116,28,97,51,114,96,121,113] := Semantic04Read21Part0
theorem Semantic04Coefficient22 : Semantic04Coefficients ⟨22,by omega⟩ = (word 1039086767 1099964242 1874076762 204483982 0 0 0 0) := by rfl
theorem Semantic04Read22Part0 : slice proofBytes 2340 16 = AspisRefine.Pinned.octets [175,52,239,61,82,31,144,65,90,36,180,111,142,45,48,12] := by
  rw [← slice_slice proofBytes 2096 1024 244 16 (by omega), segmentRead004]
  simp only [slice, segment004, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic04Word22 : slice proofBytes 2340 16 = AspisRefine.Pinned.octets [175,52,239,61,82,31,144,65,90,36,180,111,142,45,48,12] := Semantic04Read22Part0
theorem Semantic04Coefficient23 : Semantic04Coefficients ⟨23,by omega⟩ = (word 1802720946 957344679 594261563 2041155941 0 0 0 0) := by rfl
theorem Semantic04Read23Part0 : slice proofBytes 2356 16 = AspisRefine.Pinned.octets [178,86,115,107,167,235,15,57,59,182,107,35,101,145,169,121] := by
  rw [← slice_slice proofBytes 2096 1024 260 16 (by omega), segmentRead004]
  simp only [slice, segment004, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic04Word23 : slice proofBytes 2356 16 = AspisRefine.Pinned.octets [178,86,115,107,167,235,15,57,59,182,107,35,101,145,169,121] := Semantic04Read23Part0
theorem Semantic04Coefficient24 : Semantic04Coefficients ⟨24,by omega⟩ = (word 919819856 1827600624 2083589849 560575312 0 0 0 0) := by rfl
theorem Semantic04Read24Part0 : slice proofBytes 2372 16 = AspisRefine.Pinned.octets [80,86,211,54,240,248,238,108,217,14,49,124,80,179,105,33] := by
  rw [← slice_slice proofBytes 2096 1024 276 16 (by omega), segmentRead004]
  simp only [slice, segment004, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic04Word24 : slice proofBytes 2372 16 = AspisRefine.Pinned.octets [80,86,211,54,240,248,238,108,217,14,49,124,80,179,105,33] := Semantic04Read24Part0
theorem Semantic04Coefficient25 : Semantic04Coefficients ⟨25,by omega⟩ = (word 215245582 1935086619 2043539946 1399077897 0 0 0 0) := by rfl
theorem Semantic04Read25Part0 : slice proofBytes 2388 16 = AspisRefine.Pinned.octets [14,99,212,12,27,20,87,115,234,241,205,121,9,60,100,83] := by
  rw [← slice_slice proofBytes 2096 1024 292 16 (by omega), segmentRead004]
  simp only [slice, segment004, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic04Word25 : slice proofBytes 2388 16 = AspisRefine.Pinned.octets [14,99,212,12,27,20,87,115,234,241,205,121,9,60,100,83] := Semantic04Read25Part0
theorem Semantic04Coefficient26 : Semantic04Coefficients ⟨26,by omega⟩ = (word 1814044442 1087578646 2098396763 1460134061 0 0 0 0) := by rfl
theorem Semantic04Read26Part0 : slice proofBytes 2404 16 = AspisRefine.Pinned.octets [26,31,32,108,22,34,211,64,91,254,18,125,173,224,7,87] := by
  rw [← slice_slice proofBytes 2096 1024 308 16 (by omega), segmentRead004]
  simp only [slice, segment004, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic04Word26 : slice proofBytes 2404 16 = AspisRefine.Pinned.octets [26,31,32,108,22,34,211,64,91,254,18,125,173,224,7,87] := Semantic04Read26Part0
theorem Semantic04Coefficient27 : Semantic04Coefficients ⟨27,by omega⟩ = (word 88179801 1484652562 613197323 1074195174 0 0 0 0) := by rfl
theorem Semantic04Read27Part0 : slice proofBytes 2420 16 = AspisRefine.Pinned.octets [89,132,65,5,18,0,126,88,11,166,140,36,230,234,6,64] := by
  rw [← slice_slice proofBytes 2096 1024 324 16 (by omega), segmentRead004]
  simp only [slice, segment004, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic04Word27 : slice proofBytes 2420 16 = AspisRefine.Pinned.octets [89,132,65,5,18,0,126,88,11,166,140,36,230,234,6,64] := Semantic04Read27Part0
attribute [local irreducible] proofBytes
theorem Semantic04CompactRead : slice proofBytes 1988 448 = HonestCompactValues.compactValues Semantic04Low := by
  apply eq_from_slices 28 16
  · rw [AspisOneTx.slice_length proofBytes 1988 448 (by rw [proofBytes_length]; omega)]
  · rw [HonestCompactValues.compactValues_length]
  · intro k hk
    interval_cases k
    · rw [slice_slice proofBytes 1988 448 0 16 (by omega),HonestCompactValues.compactValues_slice Semantic04Low ⟨0,by omega⟩,Semantic04Word00,compact_low_coordinates]
      change AspisRefine.Pinned.octets [117,45,198,26,245,240,194,107,234,180,177,68,15,162,36,126] = ExactLeafFieldCodec.encodeQM31 (Semantic04Coefficients ⟨0,by omega⟩).re
      rw [Semantic04Coefficient00,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 1988 448 16 16 (by omega),HonestCompactValues.compactValues_slice Semantic04Low ⟨1,by omega⟩,Semantic04Word01,compact_low_coordinates]
      change AspisRefine.Pinned.octets [190,186,171,42,147,133,130,110,228,190,201,63,62,66,121,48] = ExactLeafFieldCodec.encodeQM31 (Semantic04Coefficients ⟨1,by omega⟩).re
      rw [Semantic04Coefficient01,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 1988 448 32 16 (by omega),HonestCompactValues.compactValues_slice Semantic04Low ⟨2,by omega⟩,Semantic04Word02,compact_low_coordinates]
      change AspisRefine.Pinned.octets [192,24,104,124,110,220,224,31,206,82,169,46,22,230,109,116] = ExactLeafFieldCodec.encodeQM31 (Semantic04Coefficients ⟨2,by omega⟩).re
      rw [Semantic04Coefficient02,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 1988 448 48 16 (by omega),HonestCompactValues.compactValues_slice Semantic04Low ⟨3,by omega⟩,Semantic04Word03,compact_low_coordinates]
      change AspisRefine.Pinned.octets [38,251,57,52,111,44,100,90,103,112,206,11,180,5,67,0] = ExactLeafFieldCodec.encodeQM31 (Semantic04Coefficients ⟨3,by omega⟩).re
      rw [Semantic04Coefficient03,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 1988 448 64 16 (by omega),HonestCompactValues.compactValues_slice Semantic04Low ⟨4,by omega⟩,Semantic04Word04,compact_low_coordinates]
      change AspisRefine.Pinned.octets [146,103,157,88,23,62,43,4,177,203,200,111,138,215,17,116] = ExactLeafFieldCodec.encodeQM31 (Semantic04Coefficients ⟨4,by omega⟩).re
      rw [Semantic04Coefficient04,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 1988 448 80 16 (by omega),HonestCompactValues.compactValues_slice Semantic04Low ⟨5,by omega⟩,Semantic04Word05,compact_low_coordinates]
      change AspisRefine.Pinned.octets [241,35,229,106,107,32,91,15,251,66,43,50,22,211,185,16] = ExactLeafFieldCodec.encodeQM31 (Semantic04Coefficients ⟨5,by omega⟩).re
      rw [Semantic04Coefficient05,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 1988 448 96 16 (by omega),HonestCompactValues.compactValues_slice Semantic04Low ⟨6,by omega⟩,Semantic04Word06,compact_low_coordinates]
      change AspisRefine.Pinned.octets [253,144,117,91,28,243,76,54,225,83,135,41,117,33,175,73] = ExactLeafFieldCodec.encodeQM31 (Semantic04Coefficients ⟨6,by omega⟩).re
      rw [Semantic04Coefficient06,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 1988 448 112 16 (by omega),HonestCompactValues.compactValues_slice Semantic04Low ⟨7,by omega⟩,Semantic04Word07,compact_low_coordinates]
      change AspisRefine.Pinned.octets [156,183,222,24,177,222,128,79,185,37,163,55,125,111,204,54] = ExactLeafFieldCodec.encodeQM31 (Semantic04Coefficients ⟨7,by omega⟩).re
      rw [Semantic04Coefficient07,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 1988 448 128 16 (by omega),HonestCompactValues.compactValues_slice Semantic04Low ⟨8,by omega⟩,Semantic04Word08,compact_low_coordinates]
      change AspisRefine.Pinned.octets [210,103,21,51,153,35,49,53,220,158,105,120,126,186,82,111] = ExactLeafFieldCodec.encodeQM31 (Semantic04Coefficients ⟨8,by omega⟩).re
      rw [Semantic04Coefficient08,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 1988 448 144 16 (by omega),HonestCompactValues.compactValues_slice Semantic04Low ⟨9,by omega⟩,Semantic04Word09,compact_low_coordinates]
      change AspisRefine.Pinned.octets [112,155,122,74,92,56,254,46,107,228,29,15,204,82,178,95] = ExactLeafFieldCodec.encodeQM31 (Semantic04Coefficients ⟨9,by omega⟩).re
      rw [Semantic04Coefficient09,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 1988 448 160 16 (by omega),HonestCompactValues.compactValues_slice Semantic04Low ⟨10,by omega⟩,Semantic04Word10,compact_low_coordinates]
      change AspisRefine.Pinned.octets [8,38,132,117,215,246,165,126,238,253,247,107,199,29,189,47] = ExactLeafFieldCodec.encodeQM31 (Semantic04Coefficients ⟨10,by omega⟩).re
      rw [Semantic04Coefficient10,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 1988 448 176 16 (by omega),HonestCompactValues.compactValues_slice Semantic04Low ⟨11,by omega⟩,Semantic04Word11,compact_low_coordinates]
      change AspisRefine.Pinned.octets [192,45,52,52,253,213,161,80,91,4,1,109,34,135,70,22] = ExactLeafFieldCodec.encodeQM31 (Semantic04Coefficients ⟨11,by omega⟩).re
      rw [Semantic04Coefficient11,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 1988 448 192 16 (by omega),HonestCompactValues.compactValues_slice Semantic04Low ⟨12,by omega⟩,Semantic04Word12,compact_low_coordinates]
      change AspisRefine.Pinned.octets [237,110,124,95,3,53,59,120,213,176,141,83,39,251,175,53] = ExactLeafFieldCodec.encodeQM31 (Semantic04Coefficients ⟨12,by omega⟩).re
      rw [Semantic04Coefficient12,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 1988 448 208 16 (by omega),HonestCompactValues.compactValues_slice Semantic04Low ⟨13,by omega⟩,Semantic04Word13,compact_low_coordinates]
      change AspisRefine.Pinned.octets [102,35,27,45,140,228,117,78,12,147,240,26,0,195,242,88] = ExactLeafFieldCodec.encodeQM31 (Semantic04Coefficients ⟨13,by omega⟩).re
      rw [Semantic04Coefficient13,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 1988 448 224 16 (by omega),HonestCompactValues.compactValues_slice Semantic04Low ⟨14,by omega⟩,Semantic04Word14,compact_low_coordinates]
      change AspisRefine.Pinned.octets [146,178,219,79,241,4,181,106,173,34,204,19,93,145,203,85] = ExactLeafFieldCodec.encodeQM31 (Semantic04Coefficients ⟨14,by omega⟩).re
      rw [Semantic04Coefficient14,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 1988 448 240 16 (by omega),HonestCompactValues.compactValues_slice Semantic04Low ⟨15,by omega⟩,Semantic04Word15,compact_low_coordinates]
      change AspisRefine.Pinned.octets [237,53,53,79,152,222,225,84,164,88,92,106,220,194,28,43] = ExactLeafFieldCodec.encodeQM31 (Semantic04Coefficients ⟨15,by omega⟩).re
      rw [Semantic04Coefficient15,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 1988 448 256 16 (by omega),HonestCompactValues.compactValues_slice Semantic04Low ⟨16,by omega⟩,Semantic04Word16,compact_low_coordinates]
      change AspisRefine.Pinned.octets [49,105,196,58,129,165,30,3,23,237,216,45,111,133,207,117] = ExactLeafFieldCodec.encodeQM31 (Semantic04Coefficients ⟨16,by omega⟩).re
      rw [Semantic04Coefficient16,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 1988 448 272 16 (by omega),HonestCompactValues.compactValues_slice Semantic04Low ⟨17,by omega⟩,Semantic04Word17,compact_low_coordinates]
      change AspisRefine.Pinned.octets [28,139,66,46,221,137,110,71,177,105,129,15,139,185,48,120] = ExactLeafFieldCodec.encodeQM31 (Semantic04Coefficients ⟨17,by omega⟩).re
      rw [Semantic04Coefficient17,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 1988 448 288 16 (by omega),HonestCompactValues.compactValues_slice Semantic04Low ⟨18,by omega⟩,Semantic04Word18,compact_low_coordinates]
      change AspisRefine.Pinned.octets [187,146,191,121,113,211,80,98,184,97,58,33,57,114,243,92] = ExactLeafFieldCodec.encodeQM31 (Semantic04Coefficients ⟨18,by omega⟩).re
      rw [Semantic04Coefficient18,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 1988 448 304 16 (by omega),HonestCompactValues.compactValues_slice Semantic04Low ⟨19,by omega⟩,Semantic04Word19,compact_low_coordinates]
      change AspisRefine.Pinned.octets [99,37,221,11,160,209,223,31,40,0,237,32,153,126,170,12] = ExactLeafFieldCodec.encodeQM31 (Semantic04Coefficients ⟨19,by omega⟩).re
      rw [Semantic04Coefficient19,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 1988 448 320 16 (by omega),HonestCompactValues.compactValues_slice Semantic04Low ⟨20,by omega⟩,Semantic04Word20,compact_low_coordinates]
      change AspisRefine.Pinned.octets [169,219,159,40,167,72,166,26,167,25,252,71,37,242,213,122] = ExactLeafFieldCodec.encodeQM31 (Semantic04Coefficients ⟨20,by omega⟩).re
      rw [Semantic04Coefficient20,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 1988 448 336 16 (by omega),HonestCompactValues.compactValues_slice Semantic04Low ⟨21,by omega⟩,Semantic04Word21,compact_low_coordinates]
      change AspisRefine.Pinned.octets [215,228,145,51,66,157,184,116,116,28,97,51,114,96,121,113] = ExactLeafFieldCodec.encodeQM31 (Semantic04Coefficients ⟨21,by omega⟩).re
      rw [Semantic04Coefficient21,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 1988 448 352 16 (by omega),HonestCompactValues.compactValues_slice Semantic04Low ⟨22,by omega⟩,Semantic04Word22,compact_low_coordinates]
      change AspisRefine.Pinned.octets [175,52,239,61,82,31,144,65,90,36,180,111,142,45,48,12] = ExactLeafFieldCodec.encodeQM31 (Semantic04Coefficients ⟨22,by omega⟩).re
      rw [Semantic04Coefficient22,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 1988 448 368 16 (by omega),HonestCompactValues.compactValues_slice Semantic04Low ⟨23,by omega⟩,Semantic04Word23,compact_low_coordinates]
      change AspisRefine.Pinned.octets [178,86,115,107,167,235,15,57,59,182,107,35,101,145,169,121] = ExactLeafFieldCodec.encodeQM31 (Semantic04Coefficients ⟨23,by omega⟩).re
      rw [Semantic04Coefficient23,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 1988 448 384 16 (by omega),HonestCompactValues.compactValues_slice Semantic04Low ⟨24,by omega⟩,Semantic04Word24,compact_low_coordinates]
      change AspisRefine.Pinned.octets [80,86,211,54,240,248,238,108,217,14,49,124,80,179,105,33] = ExactLeafFieldCodec.encodeQM31 (Semantic04Coefficients ⟨24,by omega⟩).re
      rw [Semantic04Coefficient24,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 1988 448 400 16 (by omega),HonestCompactValues.compactValues_slice Semantic04Low ⟨25,by omega⟩,Semantic04Word25,compact_low_coordinates]
      change AspisRefine.Pinned.octets [14,99,212,12,27,20,87,115,234,241,205,121,9,60,100,83] = ExactLeafFieldCodec.encodeQM31 (Semantic04Coefficients ⟨25,by omega⟩).re
      rw [Semantic04Coefficient25,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 1988 448 416 16 (by omega),HonestCompactValues.compactValues_slice Semantic04Low ⟨26,by omega⟩,Semantic04Word26,compact_low_coordinates]
      change AspisRefine.Pinned.octets [26,31,32,108,22,34,211,64,91,254,18,125,173,224,7,87] = ExactLeafFieldCodec.encodeQM31 (Semantic04Coefficients ⟨26,by omega⟩).re
      rw [Semantic04Coefficient26,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 1988 448 432 16 (by omega),HonestCompactValues.compactValues_slice Semantic04Low ⟨27,by omega⟩,Semantic04Word27,compact_low_coordinates]
      change AspisRefine.Pinned.octets [89,132,65,5,18,0,126,88,11,166,140,36,230,234,6,64] = ExactLeafFieldCodec.encodeQM31 (Semantic04Coefficients ⟨27,by omega⟩).re
      rw [Semantic04Coefficient27,word,encode_qm31_coordinates]
      rfl
theorem Semantic04Physical : sem19Physical = HonestCompactValues.compactValues Semantic04Low :=
  sem19Physical_read.symm.trans Semantic04CompactRead
def Semantic04Payload : SemanticRecordCodec.RowPayload ⟨19,by omega⟩ :=
  ⟨.polynomial Semantic04Low,by change 15 ≤ 19; omega⟩

theorem Semantic04Logical : sem19Logical = SemanticRecordCodec.encode Semantic04Payload := by
  rw [sem19Logical,Semantic04Physical,HonestCompactValues.compactValues_expand]
  change HonestCompactRows.header 19 ++ FixedWidthDecoder.encode SemanticCoefficientCodec.encodeLow Semantic04Low =
    RecordFrameCodec.frame 2 (SemanticCoefficientCodec.encodeCoefficients Semantic04Low)
  rw [RecordFrameCodec.frame,SemanticCoefficientCodec.encodeCoefficients_length]
  rfl

theorem Semantic04PolynomialModel : SemanticCoefficientCodec.polynomial Semantic04Low =
    OpeningPolynomialView.polynomial Semantic04Coefficients := by rfl

theorem Semantic04Decode : SemanticRecordCodec.decode ⟨19,by omega⟩ (rowBytes pinnedParsed 19) =
    some Semantic04Payload := by
  rw [rowBytes,ite_eq_left (by omega : (19:Nat)<27),pinned_semantic_rows]
  change SemanticRecordCodec.decode ⟨19,by omega⟩ sem19Logical = _
  rw [Semantic04Logical]
  exact SemanticRecordCodec.decode_encode Semantic04Payload
#print axioms Semantic04CompactRead
#print axioms Semantic04Logical
#print axioms Semantic04Decode
end AspisRefine.PinnedArithmetic
