import AspisPinnedArithmeticSemantic06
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
def Semantic06Low : SemanticCoefficientCodec.Coefficients := fun i => ⟨Semantic06Coefficients i,by fin_cases i <;> rfl⟩
theorem Semantic06Coefficient00 : Semantic06Coefficients ⟨0,by omega⟩ = (word 391152143 1397567122 2055481904 1062386297 0 0 0 0) := by rfl
theorem Semantic06Read00Part0 : slice proofBytes 2894 16 = AspisRefine.Pinned.octets [15,130,80,23,146,46,77,83,48,42,132,122,121,186,82,63] := by
  rw [← slice_slice proofBytes 2096 1024 798 16 (by omega), segmentRead004]
  simp only [slice, segment004, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic06Word00 : slice proofBytes 2894 16 = AspisRefine.Pinned.octets [15,130,80,23,146,46,77,83,48,42,132,122,121,186,82,63] := Semantic06Read00Part0
theorem Semantic06Coefficient01 : Semantic06Coefficients ⟨1,by omega⟩ = (word 1963783861 58445981 1018898779 447373385 0 0 0 0) := by rfl
theorem Semantic06Read01Part0 : slice proofBytes 2910 16 = AspisRefine.Pinned.octets [181,246,12,117,157,208,123,3,91,41,187,60,73,96,170,26] := by
  rw [← slice_slice proofBytes 2096 1024 814 16 (by omega), segmentRead004]
  simp only [slice, segment004, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic06Word01 : slice proofBytes 2910 16 = AspisRefine.Pinned.octets [181,246,12,117,157,208,123,3,91,41,187,60,73,96,170,26] := Semantic06Read01Part0
theorem Semantic06Coefficient02 : Semantic06Coefficients ⟨2,by omega⟩ = (word 1147895602 2012485033 1210014591 1297714130 0 0 0 0) := by rfl
theorem Semantic06Read02Part0 : slice proofBytes 2926 16 = AspisRefine.Pinned.octets [50,127,107,68,169,21,244,119,127,91,31,72,210,139,89,77] := by
  rw [← slice_slice proofBytes 2096 1024 830 16 (by omega), segmentRead004]
  simp only [slice, segment004, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic06Word02 : slice proofBytes 2926 16 = AspisRefine.Pinned.octets [50,127,107,68,169,21,244,119,127,91,31,72,210,139,89,77] := Semantic06Read02Part0
theorem Semantic06Coefficient03 : Semantic06Coefficients ⟨3,by omega⟩ = (word 1419387656 939908125 39938057 682841950 0 0 0 0) := by rfl
theorem Semantic06Read03Part0 : slice proofBytes 2942 16 = AspisRefine.Pinned.octets [8,35,154,84,29,220,5,56,9,104,97,2,94,87,179,40] := by
  rw [← slice_slice proofBytes 2096 1024 846 16 (by omega), segmentRead004]
  simp only [slice, segment004, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic06Word03 : slice proofBytes 2942 16 = AspisRefine.Pinned.octets [8,35,154,84,29,220,5,56,9,104,97,2,94,87,179,40] := Semantic06Read03Part0
theorem Semantic06Coefficient04 : Semantic06Coefficients ⟨4,by omega⟩ = (word 329490707 1775736654 1027043646 1591583014 0 0 0 0) := by rfl
theorem Semantic06Read04Part0 : slice proofBytes 2958 16 = AspisRefine.Pinned.octets [19,161,163,19,78,151,215,105,62,113,55,61,38,161,221,94] := by
  rw [← slice_slice proofBytes 2096 1024 862 16 (by omega), segmentRead004]
  simp only [slice, segment004, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic06Word04 : slice proofBytes 2958 16 = AspisRefine.Pinned.octets [19,161,163,19,78,151,215,105,62,113,55,61,38,161,221,94] := Semantic06Read04Part0
theorem Semantic06Coefficient05 : Semantic06Coefficients ⟨5,by omega⟩ = (word 48001381 1846658752 161511691 2009698352 0 0 0 0) := by rfl
theorem Semantic06Read05Part0 : slice proofBytes 2974 16 = AspisRefine.Pinned.octets [101,113,220,2,192,198,17,110,11,121,160,9,48,144,201,119] := by
  rw [← slice_slice proofBytes 2096 1024 878 16 (by omega), segmentRead004]
  simp only [slice, segment004, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic06Word05 : slice proofBytes 2974 16 = AspisRefine.Pinned.octets [101,113,220,2,192,198,17,110,11,121,160,9,48,144,201,119] := Semantic06Read05Part0
theorem Semantic06Coefficient06 : Semantic06Coefficients ⟨6,by omega⟩ = (word 1039545546 1552865186 1038511441 1431107307 0 0 0 0) := by rfl
theorem Semantic06Read06Part0 : slice proofBytes 2990 16 = AspisRefine.Pinned.octets [202,52,246,61,162,215,142,92,81,109,230,61,235,246,76,85] := by
  rw [← slice_slice proofBytes 2096 1024 894 16 (by omega), segmentRead004]
  simp only [slice, segment004, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic06Word06 : slice proofBytes 2990 16 = AspisRefine.Pinned.octets [202,52,246,61,162,215,142,92,81,109,230,61,235,246,76,85] := Semantic06Read06Part0
theorem Semantic06Coefficient07 : Semantic06Coefficients ⟨7,by omega⟩ = (word 1450642330 1488324658 770876595 482843699 0 0 0 0) := by rfl
theorem Semantic06Read07Part0 : slice proofBytes 3006 16 = AspisRefine.Pinned.octets [154,11,119,86,50,8,182,88,179,164,242,45,51,156,199,28] := by
  rw [← slice_slice proofBytes 2096 1024 910 16 (by omega), segmentRead004]
  simp only [slice, segment004, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic06Word07 : slice proofBytes 3006 16 = AspisRefine.Pinned.octets [154,11,119,86,50,8,182,88,179,164,242,45,51,156,199,28] := Semantic06Read07Part0
theorem Semantic06Coefficient08 : Semantic06Coefficients ⟨8,by omega⟩ = (word 704675914 153869050 1996024682 1667993874 0 0 0 0) := by rfl
theorem Semantic06Read08Part0 : slice proofBytes 3022 16 = AspisRefine.Pinned.octets [74,128,0,42,250,218,43,9,106,235,248,118,18,145,107,99] := by
  rw [← slice_slice proofBytes 2096 1024 926 16 (by omega), segmentRead004]
  simp only [slice, segment004, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic06Word08 : slice proofBytes 3022 16 = AspisRefine.Pinned.octets [74,128,0,42,250,218,43,9,106,235,248,118,18,145,107,99] := Semantic06Read08Part0
theorem Semantic06Coefficient09 : Semantic06Coefficients ⟨9,by omega⟩ = (word 1545797891 1682882720 679191319 2024069524 0 0 0 0) := by rfl
theorem Semantic06Read09Part0 : slice proofBytes 3038 16 = AspisRefine.Pinned.octets [3,1,35,92,160,192,78,100,23,163,123,40,148,217,164,120] := by
  rw [← slice_slice proofBytes 2096 1024 942 16 (by omega), segmentRead004]
  simp only [slice, segment004, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic06Word09 : slice proofBytes 3038 16 = AspisRefine.Pinned.octets [3,1,35,92,160,192,78,100,23,163,123,40,148,217,164,120] := Semantic06Read09Part0
theorem Semantic06Coefficient10 : Semantic06Coefficients ⟨10,by omega⟩ = (word 392241964 730198618 1135470605 590368190 0 0 0 0) := by rfl
theorem Semantic06Read10Part0 : slice proofBytes 3054 16 = AspisRefine.Pinned.octets [44,35,97,23,90,242,133,43,13,232,173,67,190,77,48,35] := by
  rw [← slice_slice proofBytes 2096 1024 958 16 (by omega), segmentRead004]
  simp only [slice, segment004, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic06Word10 : slice proofBytes 3054 16 = AspisRefine.Pinned.octets [44,35,97,23,90,242,133,43,13,232,173,67,190,77,48,35] := Semantic06Read10Part0
theorem Semantic06Coefficient11 : Semantic06Coefficients ⟨11,by omega⟩ = (word 1910742338 1894633241 1894491962 951819757 0 0 0 0) := by rfl
theorem Semantic06Read11Part0 : slice proofBytes 3070 16 = AspisRefine.Pinned.octets [66,157,227,113,25,207,237,112,58,167,235,112,237,157,187,56] := by
  rw [← slice_slice proofBytes 2096 1024 974 16 (by omega), segmentRead004]
  simp only [slice, segment004, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic06Word11 : slice proofBytes 3070 16 = AspisRefine.Pinned.octets [66,157,227,113,25,207,237,112,58,167,235,112,237,157,187,56] := Semantic06Read11Part0
theorem Semantic06Coefficient12 : Semantic06Coefficients ⟨12,by omega⟩ = (word 265268303 1948031231 65541844 899153068 0 0 0 0) := by rfl
theorem Semantic06Read12Part0 : slice proofBytes 3086 16 = AspisRefine.Pinned.octets [79,172,207,15,255,152,28,116,212,22,232,3,172,252,151,53] := by
  rw [← slice_slice proofBytes 2096 1024 990 16 (by omega), segmentRead004]
  simp only [slice, segment004, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic06Word12 : slice proofBytes 3086 16 = AspisRefine.Pinned.octets [79,172,207,15,255,152,28,116,212,22,232,3,172,252,151,53] := Semantic06Read12Part0
theorem Semantic06Coefficient13 : Semantic06Coefficients ⟨13,by omega⟩ = (word 151207376 1147480812 1170610640 1140852368 0 0 0 0) := by rfl
theorem Semantic06Read13Part0 : slice proofBytes 3102 16 = AspisRefine.Pinned.octets [208,61,3,9,236,42,101,68,208,25,198,69,144,6,0,68] := by
  rw [← slice_slice proofBytes 2096 1024 1006 16 (by omega), segmentRead004]
  simp only [slice, segment004, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic06Word13 : slice proofBytes 3102 16 = AspisRefine.Pinned.octets [208,61,3,9,236,42,101,68,208,25,198,69,144,6,0,68] := Semantic06Read13Part0
theorem Semantic06Coefficient14 : Semantic06Coefficients ⟨14,by omega⟩ = (word 1912224755 826913355 1113207670 1522428180 0 0 0 0) := by rfl
theorem Semantic06Read14Part0 : slice proofBytes 3118 2 = AspisRefine.Pinned.octets [243,59] := by
  rw [← slice_slice proofBytes 2096 1024 1022 2 (by omega), segmentRead004]
  simp only [slice, segment004, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic06Read14Part1 : slice proofBytes 3120 14 = AspisRefine.Pinned.octets [250,113,75,178,73,49,118,51,90,66,20,105,190,90] := by
  rw [← slice_slice proofBytes 3120 1024 0 14 (by omega), segmentRead005]
  simp only [slice, segment005, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic06Word14 : slice proofBytes 3118 16 = AspisRefine.Pinned.octets [243,59,250,113,75,178,73,49,118,51,90,66,20,105,190,90] := by
  rw [slice_join proofBytes 3118 2 14]
  rw [Semantic06Read14Part0, Semantic06Read14Part1]
  rfl
theorem Semantic06Coefficient15 : Semantic06Coefficients ⟨15,by omega⟩ = (word 1258428590 421556499 1467378936 980208521 0 0 0 0) := by rfl
theorem Semantic06Read15Part0 : slice proofBytes 3134 16 = AspisRefine.Pinned.octets [174,24,2,75,19,113,32,25,248,108,118,87,137,203,108,58] := by
  rw [← slice_slice proofBytes 3120 1024 14 16 (by omega), segmentRead005]
  simp only [slice, segment005, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic06Word15 : slice proofBytes 3134 16 = AspisRefine.Pinned.octets [174,24,2,75,19,113,32,25,248,108,118,87,137,203,108,58] := Semantic06Read15Part0
theorem Semantic06Coefficient16 : Semantic06Coefficients ⟨16,by omega⟩ = (word 1144368062 1726808512 225051905 2120856538 0 0 0 0) := by rfl
theorem Semantic06Read16Part0 : slice proofBytes 3150 16 = AspisRefine.Pinned.octets [190,171,53,68,192,1,237,102,1,5,106,13,218,179,105,126] := by
  rw [← slice_slice proofBytes 3120 1024 30 16 (by omega), segmentRead005]
  simp only [slice, segment005, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic06Word16 : slice proofBytes 3150 16 = AspisRefine.Pinned.octets [190,171,53,68,192,1,237,102,1,5,106,13,218,179,105,126] := Semantic06Read16Part0
theorem Semantic06Coefficient17 : Semantic06Coefficients ⟨17,by omega⟩ = (word 821048778 1277417843 807872646 1165200130 0 0 0 0) := by rfl
theorem Semantic06Read17Part0 : slice proofBytes 3166 16 = AspisRefine.Pinned.octets [202,53,240,48,115,217,35,76,134,40,39,48,2,139,115,69] := by
  rw [← slice_slice proofBytes 3120 1024 46 16 (by omega), segmentRead005]
  simp only [slice, segment005, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic06Word17 : slice proofBytes 3166 16 = AspisRefine.Pinned.octets [202,53,240,48,115,217,35,76,134,40,39,48,2,139,115,69] := Semantic06Read17Part0
theorem Semantic06Coefficient18 : Semantic06Coefficients ⟨18,by omega⟩ = (word 995380442 711231589 1773233907 1093988545 0 0 0 0) := by rfl
theorem Semantic06Read18Part0 : slice proofBytes 3182 16 = AspisRefine.Pinned.octets [218,76,84,59,101,136,100,42,243,102,177,105,193,240,52,65] := by
  rw [← slice_slice proofBytes 3120 1024 62 16 (by omega), segmentRead005]
  simp only [slice, segment005, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic06Word18 : slice proofBytes 3182 16 = AspisRefine.Pinned.octets [218,76,84,59,101,136,100,42,243,102,177,105,193,240,52,65] := Semantic06Read18Part0
theorem Semantic06Coefficient19 : Semantic06Coefficients ⟨19,by omega⟩ = (word 62737625 697336197 2130575728 1475381112 0 0 0 0) := by rfl
theorem Semantic06Read19Part0 : slice proofBytes 3198 16 = AspisRefine.Pinned.octets [217,76,189,3,133,129,144,41,112,1,254,126,120,135,240,87] := by
  rw [← slice_slice proofBytes 3120 1024 78 16 (by omega), segmentRead005]
  simp only [slice, segment005, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic06Word19 : slice proofBytes 3198 16 = AspisRefine.Pinned.octets [217,76,189,3,133,129,144,41,112,1,254,126,120,135,240,87] := Semantic06Read19Part0
theorem Semantic06Coefficient20 : Semantic06Coefficients ⟨20,by omega⟩ = (word 1363139668 204065153 133319646 1083752348 0 0 0 0) := by rfl
theorem Semantic06Read20Part0 : slice proofBytes 3214 16 = AspisRefine.Pinned.octets [84,220,63,81,129,201,41,12,222,75,242,7,156,191,152,64] := by
  rw [← slice_slice proofBytes 3120 1024 94 16 (by omega), segmentRead005]
  simp only [slice, segment005, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic06Word20 : slice proofBytes 3214 16 = AspisRefine.Pinned.octets [84,220,63,81,129,201,41,12,222,75,242,7,156,191,152,64] := Semantic06Read20Part0
theorem Semantic06Coefficient21 : Semantic06Coefficients ⟨21,by omega⟩ = (word 1998287698 738378455 152696736 702250127 0 0 0 0) := by rfl
theorem Semantic06Read21Part0 : slice proofBytes 3230 16 = AspisRefine.Pinned.octets [82,115,27,119,215,194,2,44,160,247,25,9,143,124,219,41] := by
  rw [← slice_slice proofBytes 3120 1024 110 16 (by omega), segmentRead005]
  simp only [slice, segment005, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic06Word21 : slice proofBytes 3230 16 = AspisRefine.Pinned.octets [82,115,27,119,215,194,2,44,160,247,25,9,143,124,219,41] := Semantic06Read21Part0
theorem Semantic06Coefficient22 : Semantic06Coefficients ⟨22,by omega⟩ = (word 1921076389 2054059328 1316400135 1603485558 0 0 0 0) := by rfl
theorem Semantic06Read22Part0 : slice proofBytes 3246 16 = AspisRefine.Pinned.octets [165,76,129,114,64,117,110,122,7,172,118,78,118,63,147,95] := by
  rw [← slice_slice proofBytes 3120 1024 126 16 (by omega), segmentRead005]
  simp only [slice, segment005, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic06Word22 : slice proofBytes 3246 16 = AspisRefine.Pinned.octets [165,76,129,114,64,117,110,122,7,172,118,78,118,63,147,95] := Semantic06Read22Part0
theorem Semantic06Coefficient23 : Semantic06Coefficients ⟨23,by omega⟩ = (word 716136882 656166798 384011535 1981780903 0 0 0 0) := by rfl
theorem Semantic06Read23Part0 : slice proofBytes 3262 16 = AspisRefine.Pinned.octets [178,97,175,42,142,79,28,39,15,141,227,22,167,147,31,118] := by
  rw [← slice_slice proofBytes 3120 1024 142 16 (by omega), segmentRead005]
  simp only [slice, segment005, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic06Word23 : slice proofBytes 3262 16 = AspisRefine.Pinned.octets [178,97,175,42,142,79,28,39,15,141,227,22,167,147,31,118] := Semantic06Read23Part0
theorem Semantic06Coefficient24 : Semantic06Coefficients ⟨24,by omega⟩ = (word 25779489 832541142 2033752665 329546701 0 0 0 0) := by rfl
theorem Semantic06Read24Part0 : slice proofBytes 3278 16 = AspisRefine.Pinned.octets [33,93,137,1,214,145,159,49,89,154,56,121,205,123,164,19] := by
  rw [← slice_slice proofBytes 3120 1024 158 16 (by omega), segmentRead005]
  simp only [slice, segment005, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic06Word24 : slice proofBytes 3278 16 = AspisRefine.Pinned.octets [33,93,137,1,214,145,159,49,89,154,56,121,205,123,164,19] := Semantic06Read24Part0
theorem Semantic06Coefficient25 : Semantic06Coefficients ⟨25,by omega⟩ = (word 1243292539 1102231832 1281127392 898211715 0 0 0 0) := by rfl
theorem Semantic06Read25Part0 : slice proofBytes 3294 16 = AspisRefine.Pinned.octets [123,35,27,74,24,185,178,65,224,115,92,76,131,159,137,53] := by
  rw [← slice_slice proofBytes 3120 1024 174 16 (by omega), segmentRead005]
  simp only [slice, segment005, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic06Word25 : slice proofBytes 3294 16 = AspisRefine.Pinned.octets [123,35,27,74,24,185,178,65,224,115,92,76,131,159,137,53] := Semantic06Read25Part0
theorem Semantic06Coefficient26 : Semantic06Coefficients ⟨26,by omega⟩ = (word 168030951 1461261854 2046426216 342965832 0 0 0 0) := by rfl
theorem Semantic06Read26Part0 : slice proofBytes 3310 16 = AspisRefine.Pinned.octets [231,242,3,10,30,22,25,87,104,252,249,121,72,62,113,20] := by
  rw [← slice_slice proofBytes 3120 1024 190 16 (by omega), segmentRead005]
  simp only [slice, segment005, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic06Word26 : slice proofBytes 3310 16 = AspisRefine.Pinned.octets [231,242,3,10,30,22,25,87,104,252,249,121,72,62,113,20] := Semantic06Read26Part0
theorem Semantic06Coefficient27 : Semantic06Coefficients ⟨27,by omega⟩ = (word 665605227 396170858 1364855223 531679693 0 0 0 0) := by rfl
theorem Semantic06Read27Part0 : slice proofBytes 3326 16 = AspisRefine.Pinned.octets [107,84,172,39,106,22,157,23,183,9,90,81,205,201,176,31] := by
  rw [← slice_slice proofBytes 3120 1024 206 16 (by omega), segmentRead005]
  simp only [slice, segment005, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic06Word27 : slice proofBytes 3326 16 = AspisRefine.Pinned.octets [107,84,172,39,106,22,157,23,183,9,90,81,205,201,176,31] := Semantic06Read27Part0
attribute [local irreducible] proofBytes
theorem Semantic06CompactRead : slice proofBytes 2894 448 = HonestCompactValues.compactValues Semantic06Low := by
  apply eq_from_slices 28 16
  · rw [AspisOneTx.slice_length proofBytes 2894 448 (by rw [proofBytes_length]; omega)]
  · rw [HonestCompactValues.compactValues_length]
  · intro k hk
    interval_cases k
    · rw [slice_slice proofBytes 2894 448 0 16 (by omega),HonestCompactValues.compactValues_slice Semantic06Low ⟨0,by omega⟩,Semantic06Word00,compact_low_coordinates]
      change AspisRefine.Pinned.octets [15,130,80,23,146,46,77,83,48,42,132,122,121,186,82,63] = ExactLeafFieldCodec.encodeQM31 (Semantic06Coefficients ⟨0,by omega⟩).re
      rw [Semantic06Coefficient00,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 2894 448 16 16 (by omega),HonestCompactValues.compactValues_slice Semantic06Low ⟨1,by omega⟩,Semantic06Word01,compact_low_coordinates]
      change AspisRefine.Pinned.octets [181,246,12,117,157,208,123,3,91,41,187,60,73,96,170,26] = ExactLeafFieldCodec.encodeQM31 (Semantic06Coefficients ⟨1,by omega⟩).re
      rw [Semantic06Coefficient01,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 2894 448 32 16 (by omega),HonestCompactValues.compactValues_slice Semantic06Low ⟨2,by omega⟩,Semantic06Word02,compact_low_coordinates]
      change AspisRefine.Pinned.octets [50,127,107,68,169,21,244,119,127,91,31,72,210,139,89,77] = ExactLeafFieldCodec.encodeQM31 (Semantic06Coefficients ⟨2,by omega⟩).re
      rw [Semantic06Coefficient02,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 2894 448 48 16 (by omega),HonestCompactValues.compactValues_slice Semantic06Low ⟨3,by omega⟩,Semantic06Word03,compact_low_coordinates]
      change AspisRefine.Pinned.octets [8,35,154,84,29,220,5,56,9,104,97,2,94,87,179,40] = ExactLeafFieldCodec.encodeQM31 (Semantic06Coefficients ⟨3,by omega⟩).re
      rw [Semantic06Coefficient03,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 2894 448 64 16 (by omega),HonestCompactValues.compactValues_slice Semantic06Low ⟨4,by omega⟩,Semantic06Word04,compact_low_coordinates]
      change AspisRefine.Pinned.octets [19,161,163,19,78,151,215,105,62,113,55,61,38,161,221,94] = ExactLeafFieldCodec.encodeQM31 (Semantic06Coefficients ⟨4,by omega⟩).re
      rw [Semantic06Coefficient04,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 2894 448 80 16 (by omega),HonestCompactValues.compactValues_slice Semantic06Low ⟨5,by omega⟩,Semantic06Word05,compact_low_coordinates]
      change AspisRefine.Pinned.octets [101,113,220,2,192,198,17,110,11,121,160,9,48,144,201,119] = ExactLeafFieldCodec.encodeQM31 (Semantic06Coefficients ⟨5,by omega⟩).re
      rw [Semantic06Coefficient05,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 2894 448 96 16 (by omega),HonestCompactValues.compactValues_slice Semantic06Low ⟨6,by omega⟩,Semantic06Word06,compact_low_coordinates]
      change AspisRefine.Pinned.octets [202,52,246,61,162,215,142,92,81,109,230,61,235,246,76,85] = ExactLeafFieldCodec.encodeQM31 (Semantic06Coefficients ⟨6,by omega⟩).re
      rw [Semantic06Coefficient06,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 2894 448 112 16 (by omega),HonestCompactValues.compactValues_slice Semantic06Low ⟨7,by omega⟩,Semantic06Word07,compact_low_coordinates]
      change AspisRefine.Pinned.octets [154,11,119,86,50,8,182,88,179,164,242,45,51,156,199,28] = ExactLeafFieldCodec.encodeQM31 (Semantic06Coefficients ⟨7,by omega⟩).re
      rw [Semantic06Coefficient07,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 2894 448 128 16 (by omega),HonestCompactValues.compactValues_slice Semantic06Low ⟨8,by omega⟩,Semantic06Word08,compact_low_coordinates]
      change AspisRefine.Pinned.octets [74,128,0,42,250,218,43,9,106,235,248,118,18,145,107,99] = ExactLeafFieldCodec.encodeQM31 (Semantic06Coefficients ⟨8,by omega⟩).re
      rw [Semantic06Coefficient08,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 2894 448 144 16 (by omega),HonestCompactValues.compactValues_slice Semantic06Low ⟨9,by omega⟩,Semantic06Word09,compact_low_coordinates]
      change AspisRefine.Pinned.octets [3,1,35,92,160,192,78,100,23,163,123,40,148,217,164,120] = ExactLeafFieldCodec.encodeQM31 (Semantic06Coefficients ⟨9,by omega⟩).re
      rw [Semantic06Coefficient09,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 2894 448 160 16 (by omega),HonestCompactValues.compactValues_slice Semantic06Low ⟨10,by omega⟩,Semantic06Word10,compact_low_coordinates]
      change AspisRefine.Pinned.octets [44,35,97,23,90,242,133,43,13,232,173,67,190,77,48,35] = ExactLeafFieldCodec.encodeQM31 (Semantic06Coefficients ⟨10,by omega⟩).re
      rw [Semantic06Coefficient10,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 2894 448 176 16 (by omega),HonestCompactValues.compactValues_slice Semantic06Low ⟨11,by omega⟩,Semantic06Word11,compact_low_coordinates]
      change AspisRefine.Pinned.octets [66,157,227,113,25,207,237,112,58,167,235,112,237,157,187,56] = ExactLeafFieldCodec.encodeQM31 (Semantic06Coefficients ⟨11,by omega⟩).re
      rw [Semantic06Coefficient11,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 2894 448 192 16 (by omega),HonestCompactValues.compactValues_slice Semantic06Low ⟨12,by omega⟩,Semantic06Word12,compact_low_coordinates]
      change AspisRefine.Pinned.octets [79,172,207,15,255,152,28,116,212,22,232,3,172,252,151,53] = ExactLeafFieldCodec.encodeQM31 (Semantic06Coefficients ⟨12,by omega⟩).re
      rw [Semantic06Coefficient12,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 2894 448 208 16 (by omega),HonestCompactValues.compactValues_slice Semantic06Low ⟨13,by omega⟩,Semantic06Word13,compact_low_coordinates]
      change AspisRefine.Pinned.octets [208,61,3,9,236,42,101,68,208,25,198,69,144,6,0,68] = ExactLeafFieldCodec.encodeQM31 (Semantic06Coefficients ⟨13,by omega⟩).re
      rw [Semantic06Coefficient13,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 2894 448 224 16 (by omega),HonestCompactValues.compactValues_slice Semantic06Low ⟨14,by omega⟩,Semantic06Word14,compact_low_coordinates]
      change AspisRefine.Pinned.octets [243,59,250,113,75,178,73,49,118,51,90,66,20,105,190,90] = ExactLeafFieldCodec.encodeQM31 (Semantic06Coefficients ⟨14,by omega⟩).re
      rw [Semantic06Coefficient14,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 2894 448 240 16 (by omega),HonestCompactValues.compactValues_slice Semantic06Low ⟨15,by omega⟩,Semantic06Word15,compact_low_coordinates]
      change AspisRefine.Pinned.octets [174,24,2,75,19,113,32,25,248,108,118,87,137,203,108,58] = ExactLeafFieldCodec.encodeQM31 (Semantic06Coefficients ⟨15,by omega⟩).re
      rw [Semantic06Coefficient15,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 2894 448 256 16 (by omega),HonestCompactValues.compactValues_slice Semantic06Low ⟨16,by omega⟩,Semantic06Word16,compact_low_coordinates]
      change AspisRefine.Pinned.octets [190,171,53,68,192,1,237,102,1,5,106,13,218,179,105,126] = ExactLeafFieldCodec.encodeQM31 (Semantic06Coefficients ⟨16,by omega⟩).re
      rw [Semantic06Coefficient16,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 2894 448 272 16 (by omega),HonestCompactValues.compactValues_slice Semantic06Low ⟨17,by omega⟩,Semantic06Word17,compact_low_coordinates]
      change AspisRefine.Pinned.octets [202,53,240,48,115,217,35,76,134,40,39,48,2,139,115,69] = ExactLeafFieldCodec.encodeQM31 (Semantic06Coefficients ⟨17,by omega⟩).re
      rw [Semantic06Coefficient17,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 2894 448 288 16 (by omega),HonestCompactValues.compactValues_slice Semantic06Low ⟨18,by omega⟩,Semantic06Word18,compact_low_coordinates]
      change AspisRefine.Pinned.octets [218,76,84,59,101,136,100,42,243,102,177,105,193,240,52,65] = ExactLeafFieldCodec.encodeQM31 (Semantic06Coefficients ⟨18,by omega⟩).re
      rw [Semantic06Coefficient18,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 2894 448 304 16 (by omega),HonestCompactValues.compactValues_slice Semantic06Low ⟨19,by omega⟩,Semantic06Word19,compact_low_coordinates]
      change AspisRefine.Pinned.octets [217,76,189,3,133,129,144,41,112,1,254,126,120,135,240,87] = ExactLeafFieldCodec.encodeQM31 (Semantic06Coefficients ⟨19,by omega⟩).re
      rw [Semantic06Coefficient19,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 2894 448 320 16 (by omega),HonestCompactValues.compactValues_slice Semantic06Low ⟨20,by omega⟩,Semantic06Word20,compact_low_coordinates]
      change AspisRefine.Pinned.octets [84,220,63,81,129,201,41,12,222,75,242,7,156,191,152,64] = ExactLeafFieldCodec.encodeQM31 (Semantic06Coefficients ⟨20,by omega⟩).re
      rw [Semantic06Coefficient20,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 2894 448 336 16 (by omega),HonestCompactValues.compactValues_slice Semantic06Low ⟨21,by omega⟩,Semantic06Word21,compact_low_coordinates]
      change AspisRefine.Pinned.octets [82,115,27,119,215,194,2,44,160,247,25,9,143,124,219,41] = ExactLeafFieldCodec.encodeQM31 (Semantic06Coefficients ⟨21,by omega⟩).re
      rw [Semantic06Coefficient21,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 2894 448 352 16 (by omega),HonestCompactValues.compactValues_slice Semantic06Low ⟨22,by omega⟩,Semantic06Word22,compact_low_coordinates]
      change AspisRefine.Pinned.octets [165,76,129,114,64,117,110,122,7,172,118,78,118,63,147,95] = ExactLeafFieldCodec.encodeQM31 (Semantic06Coefficients ⟨22,by omega⟩).re
      rw [Semantic06Coefficient22,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 2894 448 368 16 (by omega),HonestCompactValues.compactValues_slice Semantic06Low ⟨23,by omega⟩,Semantic06Word23,compact_low_coordinates]
      change AspisRefine.Pinned.octets [178,97,175,42,142,79,28,39,15,141,227,22,167,147,31,118] = ExactLeafFieldCodec.encodeQM31 (Semantic06Coefficients ⟨23,by omega⟩).re
      rw [Semantic06Coefficient23,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 2894 448 384 16 (by omega),HonestCompactValues.compactValues_slice Semantic06Low ⟨24,by omega⟩,Semantic06Word24,compact_low_coordinates]
      change AspisRefine.Pinned.octets [33,93,137,1,214,145,159,49,89,154,56,121,205,123,164,19] = ExactLeafFieldCodec.encodeQM31 (Semantic06Coefficients ⟨24,by omega⟩).re
      rw [Semantic06Coefficient24,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 2894 448 400 16 (by omega),HonestCompactValues.compactValues_slice Semantic06Low ⟨25,by omega⟩,Semantic06Word25,compact_low_coordinates]
      change AspisRefine.Pinned.octets [123,35,27,74,24,185,178,65,224,115,92,76,131,159,137,53] = ExactLeafFieldCodec.encodeQM31 (Semantic06Coefficients ⟨25,by omega⟩).re
      rw [Semantic06Coefficient25,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 2894 448 416 16 (by omega),HonestCompactValues.compactValues_slice Semantic06Low ⟨26,by omega⟩,Semantic06Word26,compact_low_coordinates]
      change AspisRefine.Pinned.octets [231,242,3,10,30,22,25,87,104,252,249,121,72,62,113,20] = ExactLeafFieldCodec.encodeQM31 (Semantic06Coefficients ⟨26,by omega⟩).re
      rw [Semantic06Coefficient26,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 2894 448 432 16 (by omega),HonestCompactValues.compactValues_slice Semantic06Low ⟨27,by omega⟩,Semantic06Word27,compact_low_coordinates]
      change AspisRefine.Pinned.octets [107,84,172,39,106,22,157,23,183,9,90,81,205,201,176,31] = ExactLeafFieldCodec.encodeQM31 (Semantic06Coefficients ⟨27,by omega⟩).re
      rw [Semantic06Coefficient27,word,encode_qm31_coordinates]
      rfl
theorem Semantic06Physical : sem21Physical = HonestCompactValues.compactValues Semantic06Low :=
  sem21Physical_read.symm.trans Semantic06CompactRead
def Semantic06Payload : SemanticRecordCodec.RowPayload ⟨21,by omega⟩ :=
  ⟨.polynomial Semantic06Low,by change 15 ≤ 21; omega⟩

theorem Semantic06Logical : sem21Logical = SemanticRecordCodec.encode Semantic06Payload := by
  rw [sem21Logical,Semantic06Physical,HonestCompactValues.compactValues_expand]
  change HonestCompactRows.header 21 ++ FixedWidthDecoder.encode SemanticCoefficientCodec.encodeLow Semantic06Low =
    RecordFrameCodec.frame 2 (SemanticCoefficientCodec.encodeCoefficients Semantic06Low)
  rw [RecordFrameCodec.frame,SemanticCoefficientCodec.encodeCoefficients_length]
  rfl

theorem Semantic06PolynomialModel : SemanticCoefficientCodec.polynomial Semantic06Low =
    OpeningPolynomialView.polynomial Semantic06Coefficients := by rfl

theorem Semantic06Decode : SemanticRecordCodec.decode ⟨21,by omega⟩ (rowBytes pinnedParsed 21) =
    some Semantic06Payload := by
  rw [rowBytes,ite_eq_left (by omega : (21:Nat)<27),pinned_semantic_rows]
  change SemanticRecordCodec.decode ⟨21,by omega⟩ sem21Logical = _
  rw [Semantic06Logical]
  exact SemanticRecordCodec.decode_encode Semantic06Payload
#print axioms Semantic06CompactRead
#print axioms Semantic06Logical
#print axioms Semantic06Decode
end AspisRefine.PinnedArithmetic
