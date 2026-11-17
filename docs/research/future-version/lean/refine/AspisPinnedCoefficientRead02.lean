import AspisPinnedArithmeticSemantic02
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
def Semantic02Low : SemanticCoefficientCodec.Coefficients := fun i => ⟨Semantic02Coefficients i,by fin_cases i <;> rfl⟩
theorem Semantic02Coefficient00 : Semantic02Coefficients ⟨0,by omega⟩ = (word 2032010881 32314180 2020836172 2133297085 0 0 0 0) := by rfl
theorem Semantic02Read00Part0 : slice proofBytes 1082 16 = AspisRefine.Pinned.octets [129,6,30,121,68,19,237,1,76,131,115,120,189,135,39,127] := by
  rw [← slice_slice proofBytes 1072 1024 10 16 (by omega), segmentRead003]
  simp only [slice, segment003, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic02Word00 : slice proofBytes 1082 16 = AspisRefine.Pinned.octets [129,6,30,121,68,19,237,1,76,131,115,120,189,135,39,127] := Semantic02Read00Part0
theorem Semantic02Coefficient01 : Semantic02Coefficients ⟨1,by omega⟩ = (word 2144698971 1952824182 933913017 818012128 0 0 0 0) := by rfl
theorem Semantic02Read01Part0 : slice proofBytes 1098 16 = AspisRefine.Pinned.octets [91,130,213,127,118,187,101,116,185,97,170,55,224,223,193,48] := by
  rw [← slice_slice proofBytes 1072 1024 26 16 (by omega), segmentRead003]
  simp only [slice, segment003, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic02Word01 : slice proofBytes 1098 16 = AspisRefine.Pinned.octets [91,130,213,127,118,187,101,116,185,97,170,55,224,223,193,48] := Semantic02Read01Part0
theorem Semantic02Coefficient02 : Semantic02Coefficients ⟨2,by omega⟩ = (word 1671093123 946327669 435196592 1573321103 0 0 0 0) := by rfl
theorem Semantic02Read02Part0 : slice proofBytes 1114 16 = AspisRefine.Pinned.octets [131,219,154,99,117,208,103,56,176,146,240,25,143,249,198,93] := by
  rw [← slice_slice proofBytes 1072 1024 42 16 (by omega), segmentRead003]
  simp only [slice, segment003, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic02Word02 : slice proofBytes 1114 16 = AspisRefine.Pinned.octets [131,219,154,99,117,208,103,56,176,146,240,25,143,249,198,93] := Semantic02Read02Part0
theorem Semantic02Coefficient03 : Semantic02Coefficients ⟨3,by omega⟩ = (word 1663973047 1931296247 1877818213 949504691 0 0 0 0) := by rfl
theorem Semantic02Read03Part0 : slice proofBytes 1130 16 = AspisRefine.Pinned.octets [183,54,46,99,247,61,29,115,101,59,237,111,179,74,152,56] := by
  rw [← slice_slice proofBytes 1072 1024 58 16 (by omega), segmentRead003]
  simp only [slice, segment003, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic02Word03 : slice proofBytes 1130 16 = AspisRefine.Pinned.octets [183,54,46,99,247,61,29,115,101,59,237,111,179,74,152,56] := Semantic02Read03Part0
theorem Semantic02Coefficient04 : Semantic02Coefficients ⟨4,by omega⟩ = (word 134726877 540183923 382035853 1101670701 0 0 0 0) := by rfl
theorem Semantic02Read04Part0 : slice proofBytes 1146 16 = AspisRefine.Pinned.octets [221,196,7,8,115,141,50,32,141,103,197,22,45,41,170,65] := by
  rw [← slice_slice proofBytes 1072 1024 74 16 (by omega), segmentRead003]
  simp only [slice, segment003, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic02Word04 : slice proofBytes 1146 16 = AspisRefine.Pinned.octets [221,196,7,8,115,141,50,32,141,103,197,22,45,41,170,65] := Semantic02Read04Part0
theorem Semantic02Coefficient05 : Semantic02Coefficients ⟨5,by omega⟩ = (word 794789036 1193087619 1826450559 469210407 0 0 0 0) := by rfl
theorem Semantic02Read05Part0 : slice proofBytes 1162 16 = AspisRefine.Pinned.octets [172,132,95,47,131,18,29,71,127,108,221,108,39,149,247,27] := by
  rw [← slice_slice proofBytes 1072 1024 90 16 (by omega), segmentRead003]
  simp only [slice, segment003, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic02Word05 : slice proofBytes 1162 16 = AspisRefine.Pinned.octets [172,132,95,47,131,18,29,71,127,108,221,108,39,149,247,27] := Semantic02Read05Part0
theorem Semantic02Coefficient06 : Semantic02Coefficients ⟨6,by omega⟩ = (word 1336736790 1544888177 1480388991 80671070 0 0 0 0) := by rfl
theorem Semantic02Read06Part0 : slice proofBytes 1178 16 = AspisRefine.Pinned.octets [22,252,172,79,113,31,21,92,127,241,60,88,94,241,206,4] := by
  rw [← slice_slice proofBytes 1072 1024 106 16 (by omega), segmentRead003]
  simp only [slice, segment003, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic02Word06 : slice proofBytes 1178 16 = AspisRefine.Pinned.octets [22,252,172,79,113,31,21,92,127,241,60,88,94,241,206,4] := Semantic02Read06Part0
theorem Semantic02Coefficient07 : Semantic02Coefficients ⟨7,by omega⟩ = (word 795645962 1497958549 1442498425 785807223 0 0 0 0) := by rfl
theorem Semantic02Read07Part0 : slice proofBytes 1194 16 = AspisRefine.Pinned.octets [10,152,108,47,149,8,73,89,121,199,250,85,119,119,214,46] := by
  rw [← slice_slice proofBytes 1072 1024 122 16 (by omega), segmentRead003]
  simp only [slice, segment003, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic02Word07 : slice proofBytes 1194 16 = AspisRefine.Pinned.octets [10,152,108,47,149,8,73,89,121,199,250,85,119,119,214,46] := Semantic02Read07Part0
theorem Semantic02Coefficient08 : Semantic02Coefficients ⟨8,by omega⟩ = (word 151512037 919911774 875983605 16003755 0 0 0 0) := by rfl
theorem Semantic02Read08Part0 : slice proofBytes 1210 16 = AspisRefine.Pinned.octets [229,227,7,9,94,189,212,54,245,114,54,52,171,50,244,0] := by
  rw [← slice_slice proofBytes 1072 1024 138 16 (by omega), segmentRead003]
  simp only [slice, segment003, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic02Word08 : slice proofBytes 1210 16 = AspisRefine.Pinned.octets [229,227,7,9,94,189,212,54,245,114,54,52,171,50,244,0] := Semantic02Read08Part0
theorem Semantic02Coefficient09 : Semantic02Coefficients ⟨9,by omega⟩ = (word 1509395433 199329791 195746734 952767393 0 0 0 0) := by rfl
theorem Semantic02Read09Part0 : slice proofBytes 1226 16 = AspisRefine.Pinned.octets [233,139,247,89,255,135,225,11,174,219,170,11,161,19,202,56] := by
  rw [← slice_slice proofBytes 1072 1024 154 16 (by omega), segmentRead003]
  simp only [slice, segment003, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic02Word09 : slice proofBytes 1226 16 = AspisRefine.Pinned.octets [233,139,247,89,255,135,225,11,174,219,170,11,161,19,202,56] := Semantic02Read09Part0
theorem Semantic02Coefficient10 : Semantic02Coefficients ⟨10,by omega⟩ = (word 812359723 594790513 1434030514 878300408 0 0 0 0) := by rfl
theorem Semantic02Read10Part0 : slice proofBytes 1242 16 = AspisRefine.Pinned.octets [43,160,107,48,113,200,115,35,178,145,121,85,248,204,89,52] := by
  rw [← slice_slice proofBytes 1072 1024 170 16 (by omega), segmentRead003]
  simp only [slice, segment003, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic02Word10 : slice proofBytes 1242 16 = AspisRefine.Pinned.octets [43,160,107,48,113,200,115,35,178,145,121,85,248,204,89,52] := Semantic02Read10Part0
theorem Semantic02Coefficient11 : Semantic02Coefficients ⟨11,by omega⟩ = (word 555544862 1008472987 866875179 1188497637 0 0 0 0) := by rfl
theorem Semantic02Read11Part0 : slice proofBytes 1258 16 = AspisRefine.Pinned.octets [30,241,28,33,155,19,28,60,43,119,171,51,229,8,215,70] := by
  rw [← slice_slice proofBytes 1072 1024 186 16 (by omega), segmentRead003]
  simp only [slice, segment003, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic02Word11 : slice proofBytes 1258 16 = AspisRefine.Pinned.octets [30,241,28,33,155,19,28,60,43,119,171,51,229,8,215,70] := Semantic02Read11Part0
theorem Semantic02Coefficient12 : Semantic02Coefficients ⟨12,by omega⟩ = (word 1215708652 745982501 248424731 1541486044 0 0 0 0) := by rfl
theorem Semantic02Read12Part0 : slice proofBytes 1274 16 = AspisRefine.Pinned.octets [236,61,118,72,37,202,118,44,27,169,206,14,220,53,225,91] := by
  rw [← slice_slice proofBytes 1072 1024 202 16 (by omega), segmentRead003]
  simp only [slice, segment003, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic02Word12 : slice proofBytes 1274 16 = AspisRefine.Pinned.octets [236,61,118,72,37,202,118,44,27,169,206,14,220,53,225,91] := Semantic02Read12Part0
theorem Semantic02Coefficient13 : Semantic02Coefficients ⟨13,by omega⟩ = (word 1505836505 1930363133 1914484044 1275192140 0 0 0 0) := by rfl
theorem Semantic02Read13Part0 : slice proofBytes 1290 16 = AspisRefine.Pinned.octets [217,61,193,89,253,0,15,115,76,181,28,114,76,227,1,76] := by
  rw [← slice_slice proofBytes 1072 1024 218 16 (by omega), segmentRead003]
  simp only [slice, segment003, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic02Word13 : slice proofBytes 1290 16 = AspisRefine.Pinned.octets [217,61,193,89,253,0,15,115,76,181,28,114,76,227,1,76] := Semantic02Read13Part0
theorem Semantic02Coefficient14 : Semantic02Coefficients ⟨14,by omega⟩ = (word 460017210 139522457 477127829 1535716938 0 0 0 0) := by rfl
theorem Semantic02Read14Part0 : slice proofBytes 1306 16 = AspisRefine.Pinned.octets [58,78,107,27,153,241,80,8,149,100,112,28,74,46,137,91] := by
  rw [← slice_slice proofBytes 1072 1024 234 16 (by omega), segmentRead003]
  simp only [slice, segment003, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic02Word14 : slice proofBytes 1306 16 = AspisRefine.Pinned.octets [58,78,107,27,153,241,80,8,149,100,112,28,74,46,137,91] := Semantic02Read14Part0
theorem Semantic02Coefficient15 : Semantic02Coefficients ⟨15,by omega⟩ = (word 941486193 97235843 1279717390 473587399 0 0 0 0) := by rfl
theorem Semantic02Read15Part0 : slice proofBytes 1322 16 = AspisRefine.Pinned.octets [113,240,29,56,131,179,203,5,14,240,70,76,199,94,58,28] := by
  rw [← slice_slice proofBytes 1072 1024 250 16 (by omega), segmentRead003]
  simp only [slice, segment003, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic02Word15 : slice proofBytes 1322 16 = AspisRefine.Pinned.octets [113,240,29,56,131,179,203,5,14,240,70,76,199,94,58,28] := Semantic02Read15Part0
theorem Semantic02Coefficient16 : Semantic02Coefficients ⟨16,by omega⟩ = (word 1976378207 1904813568 1121569095 1539544880 0 0 0 0) := by rfl
theorem Semantic02Read16Part0 : slice proofBytes 1338 16 = AspisRefine.Pinned.octets [95,35,205,117,0,38,137,113,71,201,217,66,48,151,195,91] := by
  rw [← slice_slice proofBytes 1072 1024 266 16 (by omega), segmentRead003]
  simp only [slice, segment003, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic02Word16 : slice proofBytes 1338 16 = AspisRefine.Pinned.octets [95,35,205,117,0,38,137,113,71,201,217,66,48,151,195,91] := Semantic02Read16Part0
theorem Semantic02Coefficient17 : Semantic02Coefficients ⟨17,by omega⟩ = (word 939752468 1333752398 1295763230 1606830033 0 0 0 0) := by rfl
theorem Semantic02Read17Part0 : slice proofBytes 1354 16 = AspisRefine.Pinned.octets [20,124,3,56,78,114,127,79,30,199,59,77,209,71,198,95] := by
  rw [← slice_slice proofBytes 1072 1024 282 16 (by omega), segmentRead003]
  simp only [slice, segment003, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic02Word17 : slice proofBytes 1354 16 = AspisRefine.Pinned.octets [20,124,3,56,78,114,127,79,30,199,59,77,209,71,198,95] := Semantic02Read17Part0
theorem Semantic02Coefficient18 : Semantic02Coefficients ⟨18,by omega⟩ = (word 2073985365 1704878687 836595277 1162212472 0 0 0 0) := by rfl
theorem Semantic02Read18Part0 : slice proofBytes 1370 16 = AspisRefine.Pinned.octets [85,129,158,123,95,98,158,101,77,110,221,49,120,244,69,69] := by
  rw [← slice_slice proofBytes 1072 1024 298 16 (by omega), segmentRead003]
  simp only [slice, segment003, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic02Word18 : slice proofBytes 1370 16 = AspisRefine.Pinned.octets [85,129,158,123,95,98,158,101,77,110,221,49,120,244,69,69] := Semantic02Read18Part0
theorem Semantic02Coefficient19 : Semantic02Coefficients ⟨19,by omega⟩ = (word 147027434 1783800244 515871938 1110739397 0 0 0 0) := by rfl
theorem Semantic02Read19Part0 : slice proofBytes 1386 16 = AspisRefine.Pinned.octets [234,117,195,8,180,161,82,106,194,148,191,30,197,137,52,66] := by
  rw [← slice_slice proofBytes 1072 1024 314 16 (by omega), segmentRead003]
  simp only [slice, segment003, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic02Word19 : slice proofBytes 1386 16 = AspisRefine.Pinned.octets [234,117,195,8,180,161,82,106,194,148,191,30,197,137,52,66] := Semantic02Read19Part0
theorem Semantic02Coefficient20 : Semantic02Coefficients ⟨20,by omega⟩ = (word 1110002974 215747466 1832461086 529524883 0 0 0 0) := by rfl
theorem Semantic02Read20Part0 : slice proofBytes 1402 16 = AspisRefine.Pinned.octets [30,77,41,66,138,11,220,12,30,35,57,109,147,232,143,31] := by
  rw [← slice_slice proofBytes 1072 1024 330 16 (by omega), segmentRead003]
  simp only [slice, segment003, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic02Word20 : slice proofBytes 1402 16 = AspisRefine.Pinned.octets [30,77,41,66,138,11,220,12,30,35,57,109,147,232,143,31] := Semantic02Read20Part0
theorem Semantic02Coefficient21 : Semantic02Coefficients ⟨21,by omega⟩ = (word 528371687 1250238868 4675918 798451675 0 0 0 0) := by rfl
theorem Semantic02Read21Part0 : slice proofBytes 1418 16 = AspisRefine.Pinned.octets [231,79,126,31,148,33,133,74,78,89,71,0,219,103,151,47] := by
  rw [← slice_slice proofBytes 1072 1024 346 16 (by omega), segmentRead003]
  simp only [slice, segment003, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic02Word21 : slice proofBytes 1418 16 = AspisRefine.Pinned.octets [231,79,126,31,148,33,133,74,78,89,71,0,219,103,151,47] := Semantic02Read21Part0
theorem Semantic02Coefficient22 : Semantic02Coefficients ⟨22,by omega⟩ = (word 2129939084 1284688800 160815360 1484075232 0 0 0 0) := by rfl
theorem Semantic02Read22Part0 : slice proofBytes 1434 16 = AspisRefine.Pinned.octets [140,74,244,126,160,203,146,76,0,217,149,9,224,48,117,88] := by
  rw [← slice_slice proofBytes 1072 1024 362 16 (by omega), segmentRead003]
  simp only [slice, segment003, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic02Word22 : slice proofBytes 1434 16 = AspisRefine.Pinned.octets [140,74,244,126,160,203,146,76,0,217,149,9,224,48,117,88] := Semantic02Read22Part0
theorem Semantic02Coefficient23 : Semantic02Coefficients ⟨23,by omega⟩ = (word 2025588543 468232331 1555093676 893143465 0 0 0 0) := by rfl
theorem Semantic02Read23Part0 : slice proofBytes 1450 16 = AspisRefine.Pinned.octets [63,7,188,120,139,168,232,27,172,216,176,92,169,73,60,53] := by
  rw [← slice_slice proofBytes 1072 1024 378 16 (by omega), segmentRead003]
  simp only [slice, segment003, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic02Word23 : slice proofBytes 1450 16 = AspisRefine.Pinned.octets [63,7,188,120,139,168,232,27,172,216,176,92,169,73,60,53] := Semantic02Read23Part0
theorem Semantic02Coefficient24 : Semantic02Coefficients ⟨24,by omega⟩ = (word 12904646 574013317 769273348 1085941069 0 0 0 0) := by rfl
theorem Semantic02Read24Part0 : slice proofBytes 1466 16 = AspisRefine.Pinned.octets [198,232,196,0,133,191,54,34,4,46,218,45,77,37,186,64] := by
  rw [← slice_slice proofBytes 1072 1024 394 16 (by omega), segmentRead003]
  simp only [slice, segment003, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic02Word24 : slice proofBytes 1466 16 = AspisRefine.Pinned.octets [198,232,196,0,133,191,54,34,4,46,218,45,77,37,186,64] := Semantic02Read24Part0
theorem Semantic02Coefficient25 : Semantic02Coefficients ⟨25,by omega⟩ = (word 71290859 204698371 1815766556 2120536967 0 0 0 0) := by rfl
theorem Semantic02Read25Part0 : slice proofBytes 1482 16 = AspisRefine.Pinned.octets [235,207,63,4,3,115,51,12,28,102,58,108,135,211,100,126] := by
  rw [← slice_slice proofBytes 1072 1024 410 16 (by omega), segmentRead003]
  simp only [slice, segment003, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic02Word25 : slice proofBytes 1482 16 = AspisRefine.Pinned.octets [235,207,63,4,3,115,51,12,28,102,58,108,135,211,100,126] := Semantic02Read25Part0
theorem Semantic02Coefficient26 : Semantic02Coefficients ⟨26,by omega⟩ = (word 905756517 1904263826 1770418282 1232318541 0 0 0 0) := by rfl
theorem Semantic02Read26Part0 : slice proofBytes 1498 16 = AspisRefine.Pinned.octets [101,191,252,53,146,194,128,113,106,112,134,105,77,176,115,73] := by
  rw [← slice_slice proofBytes 1072 1024 426 16 (by omega), segmentRead003]
  simp only [slice, segment003, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic02Word26 : slice proofBytes 1498 16 = AspisRefine.Pinned.octets [101,191,252,53,146,194,128,113,106,112,134,105,77,176,115,73] := Semantic02Read26Part0
theorem Semantic02Coefficient27 : Semantic02Coefficients ⟨27,by omega⟩ = (word 239968159 1769524247 799044181 500244097 0 0 0 0) := by rfl
theorem Semantic02Read27Part0 : slice proofBytes 1514 16 = AspisRefine.Pinned.octets [159,159,77,14,23,204,120,105,85,114,160,47,129,30,209,29] := by
  rw [← slice_slice proofBytes 1072 1024 442 16 (by omega), segmentRead003]
  simp only [slice, segment003, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic02Word27 : slice proofBytes 1514 16 = AspisRefine.Pinned.octets [159,159,77,14,23,204,120,105,85,114,160,47,129,30,209,29] := Semantic02Read27Part0
attribute [local irreducible] proofBytes
theorem Semantic02CompactRead : slice proofBytes 1082 448 = HonestCompactValues.compactValues Semantic02Low := by
  apply eq_from_slices 28 16
  · rw [AspisOneTx.slice_length proofBytes 1082 448 (by rw [proofBytes_length]; omega)]
  · rw [HonestCompactValues.compactValues_length]
  · intro k hk
    interval_cases k
    · rw [slice_slice proofBytes 1082 448 0 16 (by omega),HonestCompactValues.compactValues_slice Semantic02Low ⟨0,by omega⟩,Semantic02Word00,compact_low_coordinates]
      change AspisRefine.Pinned.octets [129,6,30,121,68,19,237,1,76,131,115,120,189,135,39,127] = ExactLeafFieldCodec.encodeQM31 (Semantic02Coefficients ⟨0,by omega⟩).re
      rw [Semantic02Coefficient00,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 1082 448 16 16 (by omega),HonestCompactValues.compactValues_slice Semantic02Low ⟨1,by omega⟩,Semantic02Word01,compact_low_coordinates]
      change AspisRefine.Pinned.octets [91,130,213,127,118,187,101,116,185,97,170,55,224,223,193,48] = ExactLeafFieldCodec.encodeQM31 (Semantic02Coefficients ⟨1,by omega⟩).re
      rw [Semantic02Coefficient01,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 1082 448 32 16 (by omega),HonestCompactValues.compactValues_slice Semantic02Low ⟨2,by omega⟩,Semantic02Word02,compact_low_coordinates]
      change AspisRefine.Pinned.octets [131,219,154,99,117,208,103,56,176,146,240,25,143,249,198,93] = ExactLeafFieldCodec.encodeQM31 (Semantic02Coefficients ⟨2,by omega⟩).re
      rw [Semantic02Coefficient02,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 1082 448 48 16 (by omega),HonestCompactValues.compactValues_slice Semantic02Low ⟨3,by omega⟩,Semantic02Word03,compact_low_coordinates]
      change AspisRefine.Pinned.octets [183,54,46,99,247,61,29,115,101,59,237,111,179,74,152,56] = ExactLeafFieldCodec.encodeQM31 (Semantic02Coefficients ⟨3,by omega⟩).re
      rw [Semantic02Coefficient03,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 1082 448 64 16 (by omega),HonestCompactValues.compactValues_slice Semantic02Low ⟨4,by omega⟩,Semantic02Word04,compact_low_coordinates]
      change AspisRefine.Pinned.octets [221,196,7,8,115,141,50,32,141,103,197,22,45,41,170,65] = ExactLeafFieldCodec.encodeQM31 (Semantic02Coefficients ⟨4,by omega⟩).re
      rw [Semantic02Coefficient04,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 1082 448 80 16 (by omega),HonestCompactValues.compactValues_slice Semantic02Low ⟨5,by omega⟩,Semantic02Word05,compact_low_coordinates]
      change AspisRefine.Pinned.octets [172,132,95,47,131,18,29,71,127,108,221,108,39,149,247,27] = ExactLeafFieldCodec.encodeQM31 (Semantic02Coefficients ⟨5,by omega⟩).re
      rw [Semantic02Coefficient05,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 1082 448 96 16 (by omega),HonestCompactValues.compactValues_slice Semantic02Low ⟨6,by omega⟩,Semantic02Word06,compact_low_coordinates]
      change AspisRefine.Pinned.octets [22,252,172,79,113,31,21,92,127,241,60,88,94,241,206,4] = ExactLeafFieldCodec.encodeQM31 (Semantic02Coefficients ⟨6,by omega⟩).re
      rw [Semantic02Coefficient06,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 1082 448 112 16 (by omega),HonestCompactValues.compactValues_slice Semantic02Low ⟨7,by omega⟩,Semantic02Word07,compact_low_coordinates]
      change AspisRefine.Pinned.octets [10,152,108,47,149,8,73,89,121,199,250,85,119,119,214,46] = ExactLeafFieldCodec.encodeQM31 (Semantic02Coefficients ⟨7,by omega⟩).re
      rw [Semantic02Coefficient07,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 1082 448 128 16 (by omega),HonestCompactValues.compactValues_slice Semantic02Low ⟨8,by omega⟩,Semantic02Word08,compact_low_coordinates]
      change AspisRefine.Pinned.octets [229,227,7,9,94,189,212,54,245,114,54,52,171,50,244,0] = ExactLeafFieldCodec.encodeQM31 (Semantic02Coefficients ⟨8,by omega⟩).re
      rw [Semantic02Coefficient08,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 1082 448 144 16 (by omega),HonestCompactValues.compactValues_slice Semantic02Low ⟨9,by omega⟩,Semantic02Word09,compact_low_coordinates]
      change AspisRefine.Pinned.octets [233,139,247,89,255,135,225,11,174,219,170,11,161,19,202,56] = ExactLeafFieldCodec.encodeQM31 (Semantic02Coefficients ⟨9,by omega⟩).re
      rw [Semantic02Coefficient09,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 1082 448 160 16 (by omega),HonestCompactValues.compactValues_slice Semantic02Low ⟨10,by omega⟩,Semantic02Word10,compact_low_coordinates]
      change AspisRefine.Pinned.octets [43,160,107,48,113,200,115,35,178,145,121,85,248,204,89,52] = ExactLeafFieldCodec.encodeQM31 (Semantic02Coefficients ⟨10,by omega⟩).re
      rw [Semantic02Coefficient10,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 1082 448 176 16 (by omega),HonestCompactValues.compactValues_slice Semantic02Low ⟨11,by omega⟩,Semantic02Word11,compact_low_coordinates]
      change AspisRefine.Pinned.octets [30,241,28,33,155,19,28,60,43,119,171,51,229,8,215,70] = ExactLeafFieldCodec.encodeQM31 (Semantic02Coefficients ⟨11,by omega⟩).re
      rw [Semantic02Coefficient11,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 1082 448 192 16 (by omega),HonestCompactValues.compactValues_slice Semantic02Low ⟨12,by omega⟩,Semantic02Word12,compact_low_coordinates]
      change AspisRefine.Pinned.octets [236,61,118,72,37,202,118,44,27,169,206,14,220,53,225,91] = ExactLeafFieldCodec.encodeQM31 (Semantic02Coefficients ⟨12,by omega⟩).re
      rw [Semantic02Coefficient12,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 1082 448 208 16 (by omega),HonestCompactValues.compactValues_slice Semantic02Low ⟨13,by omega⟩,Semantic02Word13,compact_low_coordinates]
      change AspisRefine.Pinned.octets [217,61,193,89,253,0,15,115,76,181,28,114,76,227,1,76] = ExactLeafFieldCodec.encodeQM31 (Semantic02Coefficients ⟨13,by omega⟩).re
      rw [Semantic02Coefficient13,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 1082 448 224 16 (by omega),HonestCompactValues.compactValues_slice Semantic02Low ⟨14,by omega⟩,Semantic02Word14,compact_low_coordinates]
      change AspisRefine.Pinned.octets [58,78,107,27,153,241,80,8,149,100,112,28,74,46,137,91] = ExactLeafFieldCodec.encodeQM31 (Semantic02Coefficients ⟨14,by omega⟩).re
      rw [Semantic02Coefficient14,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 1082 448 240 16 (by omega),HonestCompactValues.compactValues_slice Semantic02Low ⟨15,by omega⟩,Semantic02Word15,compact_low_coordinates]
      change AspisRefine.Pinned.octets [113,240,29,56,131,179,203,5,14,240,70,76,199,94,58,28] = ExactLeafFieldCodec.encodeQM31 (Semantic02Coefficients ⟨15,by omega⟩).re
      rw [Semantic02Coefficient15,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 1082 448 256 16 (by omega),HonestCompactValues.compactValues_slice Semantic02Low ⟨16,by omega⟩,Semantic02Word16,compact_low_coordinates]
      change AspisRefine.Pinned.octets [95,35,205,117,0,38,137,113,71,201,217,66,48,151,195,91] = ExactLeafFieldCodec.encodeQM31 (Semantic02Coefficients ⟨16,by omega⟩).re
      rw [Semantic02Coefficient16,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 1082 448 272 16 (by omega),HonestCompactValues.compactValues_slice Semantic02Low ⟨17,by omega⟩,Semantic02Word17,compact_low_coordinates]
      change AspisRefine.Pinned.octets [20,124,3,56,78,114,127,79,30,199,59,77,209,71,198,95] = ExactLeafFieldCodec.encodeQM31 (Semantic02Coefficients ⟨17,by omega⟩).re
      rw [Semantic02Coefficient17,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 1082 448 288 16 (by omega),HonestCompactValues.compactValues_slice Semantic02Low ⟨18,by omega⟩,Semantic02Word18,compact_low_coordinates]
      change AspisRefine.Pinned.octets [85,129,158,123,95,98,158,101,77,110,221,49,120,244,69,69] = ExactLeafFieldCodec.encodeQM31 (Semantic02Coefficients ⟨18,by omega⟩).re
      rw [Semantic02Coefficient18,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 1082 448 304 16 (by omega),HonestCompactValues.compactValues_slice Semantic02Low ⟨19,by omega⟩,Semantic02Word19,compact_low_coordinates]
      change AspisRefine.Pinned.octets [234,117,195,8,180,161,82,106,194,148,191,30,197,137,52,66] = ExactLeafFieldCodec.encodeQM31 (Semantic02Coefficients ⟨19,by omega⟩).re
      rw [Semantic02Coefficient19,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 1082 448 320 16 (by omega),HonestCompactValues.compactValues_slice Semantic02Low ⟨20,by omega⟩,Semantic02Word20,compact_low_coordinates]
      change AspisRefine.Pinned.octets [30,77,41,66,138,11,220,12,30,35,57,109,147,232,143,31] = ExactLeafFieldCodec.encodeQM31 (Semantic02Coefficients ⟨20,by omega⟩).re
      rw [Semantic02Coefficient20,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 1082 448 336 16 (by omega),HonestCompactValues.compactValues_slice Semantic02Low ⟨21,by omega⟩,Semantic02Word21,compact_low_coordinates]
      change AspisRefine.Pinned.octets [231,79,126,31,148,33,133,74,78,89,71,0,219,103,151,47] = ExactLeafFieldCodec.encodeQM31 (Semantic02Coefficients ⟨21,by omega⟩).re
      rw [Semantic02Coefficient21,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 1082 448 352 16 (by omega),HonestCompactValues.compactValues_slice Semantic02Low ⟨22,by omega⟩,Semantic02Word22,compact_low_coordinates]
      change AspisRefine.Pinned.octets [140,74,244,126,160,203,146,76,0,217,149,9,224,48,117,88] = ExactLeafFieldCodec.encodeQM31 (Semantic02Coefficients ⟨22,by omega⟩).re
      rw [Semantic02Coefficient22,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 1082 448 368 16 (by omega),HonestCompactValues.compactValues_slice Semantic02Low ⟨23,by omega⟩,Semantic02Word23,compact_low_coordinates]
      change AspisRefine.Pinned.octets [63,7,188,120,139,168,232,27,172,216,176,92,169,73,60,53] = ExactLeafFieldCodec.encodeQM31 (Semantic02Coefficients ⟨23,by omega⟩).re
      rw [Semantic02Coefficient23,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 1082 448 384 16 (by omega),HonestCompactValues.compactValues_slice Semantic02Low ⟨24,by omega⟩,Semantic02Word24,compact_low_coordinates]
      change AspisRefine.Pinned.octets [198,232,196,0,133,191,54,34,4,46,218,45,77,37,186,64] = ExactLeafFieldCodec.encodeQM31 (Semantic02Coefficients ⟨24,by omega⟩).re
      rw [Semantic02Coefficient24,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 1082 448 400 16 (by omega),HonestCompactValues.compactValues_slice Semantic02Low ⟨25,by omega⟩,Semantic02Word25,compact_low_coordinates]
      change AspisRefine.Pinned.octets [235,207,63,4,3,115,51,12,28,102,58,108,135,211,100,126] = ExactLeafFieldCodec.encodeQM31 (Semantic02Coefficients ⟨25,by omega⟩).re
      rw [Semantic02Coefficient25,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 1082 448 416 16 (by omega),HonestCompactValues.compactValues_slice Semantic02Low ⟨26,by omega⟩,Semantic02Word26,compact_low_coordinates]
      change AspisRefine.Pinned.octets [101,191,252,53,146,194,128,113,106,112,134,105,77,176,115,73] = ExactLeafFieldCodec.encodeQM31 (Semantic02Coefficients ⟨26,by omega⟩).re
      rw [Semantic02Coefficient26,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 1082 448 432 16 (by omega),HonestCompactValues.compactValues_slice Semantic02Low ⟨27,by omega⟩,Semantic02Word27,compact_low_coordinates]
      change AspisRefine.Pinned.octets [159,159,77,14,23,204,120,105,85,114,160,47,129,30,209,29] = ExactLeafFieldCodec.encodeQM31 (Semantic02Coefficients ⟨27,by omega⟩).re
      rw [Semantic02Coefficient27,word,encode_qm31_coordinates]
      rfl
theorem Semantic02Physical : sem17Physical = HonestCompactValues.compactValues Semantic02Low :=
  sem17Physical_read.symm.trans Semantic02CompactRead
def Semantic02Payload : SemanticRecordCodec.RowPayload ⟨17,by omega⟩ :=
  ⟨.polynomial Semantic02Low,by change 15 ≤ 17; omega⟩

theorem Semantic02Logical : sem17Logical = SemanticRecordCodec.encode Semantic02Payload := by
  rw [sem17Logical,Semantic02Physical,HonestCompactValues.compactValues_expand]
  change HonestCompactRows.header 17 ++ FixedWidthDecoder.encode SemanticCoefficientCodec.encodeLow Semantic02Low =
    RecordFrameCodec.frame 2 (SemanticCoefficientCodec.encodeCoefficients Semantic02Low)
  rw [RecordFrameCodec.frame,SemanticCoefficientCodec.encodeCoefficients_length]
  rfl

theorem Semantic02PolynomialModel : SemanticCoefficientCodec.polynomial Semantic02Low =
    OpeningPolynomialView.polynomial Semantic02Coefficients := by rfl

theorem Semantic02Decode : SemanticRecordCodec.decode ⟨17,by omega⟩ (rowBytes pinnedParsed 17) =
    some Semantic02Payload := by
  rw [rowBytes,ite_eq_left (by omega : (17:Nat)<27),pinned_semantic_rows]
  change SemanticRecordCodec.decode ⟨17,by omega⟩ sem17Logical = _
  rw [Semantic02Logical]
  exact SemanticRecordCodec.decode_encode Semantic02Payload
#print axioms Semantic02CompactRead
#print axioms Semantic02Logical
#print axioms Semantic02Decode
end AspisRefine.PinnedArithmetic
