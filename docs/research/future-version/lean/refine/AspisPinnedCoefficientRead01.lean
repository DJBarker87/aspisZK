import AspisPinnedArithmeticSemantic01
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
def Semantic01Low : SemanticCoefficientCodec.Coefficients := fun i => ⟨Semantic01Coefficients i,by fin_cases i <;> rfl⟩
theorem Semantic01Coefficient00 : Semantic01Coefficients ⟨0,by omega⟩ = (word 1590618916 1579218560 355396973 907345019 0 0 0 0) := by rfl
theorem Semantic01Read00Part0 : slice proofBytes 629 16 = AspisRefine.Pinned.octets [36,235,206,94,128,246,32,94,109,237,46,21,123,252,20,54] := by
  rw [← slice_slice proofBytes 48 1024 581 16 (by omega), segmentRead002]
  simp only [slice, segment002, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic01Word00 : slice proofBytes 629 16 = AspisRefine.Pinned.octets [36,235,206,94,128,246,32,94,109,237,46,21,123,252,20,54] := Semantic01Read00Part0
theorem Semantic01Coefficient01 : Semantic01Coefficients ⟨1,by omega⟩ = (word 988917877 1861063755 1276975763 1577331384 0 0 0 0) := by rfl
theorem Semantic01Read01Part0 : slice proofBytes 645 16 = AspisRefine.Pinned.octets [117,176,241,58,75,148,237,110,147,26,29,76,184,42,4,94] := by
  rw [← slice_slice proofBytes 48 1024 597 16 (by omega), segmentRead002]
  simp only [slice, segment002, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic01Word01 : slice proofBytes 645 16 = AspisRefine.Pinned.octets [117,176,241,58,75,148,237,110,147,26,29,76,184,42,4,94] := Semantic01Read01Part0
theorem Semantic01Coefficient02 : Semantic01Coefficients ⟨2,by omega⟩ = (word 977505640 974207271 430207535 1622259496 0 0 0 0) := by rfl
theorem Semantic01Read02Part0 : slice proofBytes 661 16 = AspisRefine.Pinned.octets [104,141,67,58,39,57,17,58,47,114,164,25,40,183,177,96] := by
  rw [← slice_slice proofBytes 48 1024 613 16 (by omega), segmentRead002]
  simp only [slice, segment002, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic01Word02 : slice proofBytes 661 16 = AspisRefine.Pinned.octets [104,141,67,58,39,57,17,58,47,114,164,25,40,183,177,96] := Semantic01Read02Part0
theorem Semantic01Coefficient03 : Semantic01Coefficients ⟨3,by omega⟩ = (word 591058704 521345766 216024108 438339675 0 0 0 0) := by rfl
theorem Semantic01Read03Part0 : slice proofBytes 677 16 = AspisRefine.Pinned.octets [16,215,58,35,230,26,19,31,44,68,224,12,91,136,32,26] := by
  rw [← slice_slice proofBytes 48 1024 629 16 (by omega), segmentRead002]
  simp only [slice, segment002, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic01Word03 : slice proofBytes 677 16 = AspisRefine.Pinned.octets [16,215,58,35,230,26,19,31,44,68,224,12,91,136,32,26] := Semantic01Read03Part0
theorem Semantic01Coefficient04 : Semantic01Coefficients ⟨4,by omega⟩ = (word 1193906534 1072935093 832811202 1285307964 0 0 0 0) := by rfl
theorem Semantic01Read04Part0 : slice proofBytes 693 16 = AspisRefine.Pinned.octets [102,145,41,71,181,176,243,63,194,176,163,49,60,62,156,76] := by
  rw [← slice_slice proofBytes 48 1024 645 16 (by omega), segmentRead002]
  simp only [slice, segment002, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic01Word04 : slice proofBytes 693 16 = AspisRefine.Pinned.octets [102,145,41,71,181,176,243,63,194,176,163,49,60,62,156,76] := Semantic01Read04Part0
theorem Semantic01Coefficient05 : Semantic01Coefficients ⟨5,by omega⟩ = (word 382080170 483885871 409553525 119154566 0 0 0 0) := by rfl
theorem Semantic01Read05Part0 : slice proofBytes 709 16 = AspisRefine.Pinned.octets [170,20,198,22,47,131,215,28,117,74,105,24,134,39,26,7] := by
  rw [← slice_slice proofBytes 48 1024 661 16 (by omega), segmentRead002]
  simp only [slice, segment002, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic01Word05 : slice proofBytes 709 16 = AspisRefine.Pinned.octets [170,20,198,22,47,131,215,28,117,74,105,24,134,39,26,7] := Semantic01Read05Part0
theorem Semantic01Coefficient06 : Semantic01Coefficients ⟨6,by omega⟩ = (word 1919804718 552279878 1403377725 1902067212 0 0 0 0) := by rfl
theorem Semantic01Read06Part0 : slice proofBytes 725 16 = AspisRefine.Pinned.octets [46,229,109,114,70,31,235,32,61,216,165,83,12,62,95,113] := by
  rw [← slice_slice proofBytes 48 1024 677 16 (by omega), segmentRead002]
  simp only [slice, segment002, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic01Word06 : slice proofBytes 725 16 = AspisRefine.Pinned.octets [46,229,109,114,70,31,235,32,61,216,165,83,12,62,95,113] := Semantic01Read06Part0
theorem Semantic01Coefficient07 : Semantic01Coefficients ⟨7,by omega⟩ = (word 472671189 1528316495 1905197980 477153731 0 0 0 0) := by rfl
theorem Semantic01Read07Part0 : slice proofBytes 741 16 = AspisRefine.Pinned.octets [213,99,44,28,79,66,24,91,156,3,143,113,195,201,112,28] := by
  rw [← slice_slice proofBytes 48 1024 693 16 (by omega), segmentRead002]
  simp only [slice, segment002, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic01Word07 : slice proofBytes 741 16 = AspisRefine.Pinned.octets [213,99,44,28,79,66,24,91,156,3,143,113,195,201,112,28] := Semantic01Read07Part0
theorem Semantic01Coefficient08 : Semantic01Coefficients ⟨8,by omega⟩ = (word 75920257 130849734 1151142087 376224061 0 0 0 0) := by rfl
theorem Semantic01Read08Part0 : slice proofBytes 757 16 = AspisRefine.Pinned.octets [129,115,134,4,198,155,204,7,199,8,157,68,61,185,108,22] := by
  rw [← slice_slice proofBytes 48 1024 709 16 (by omega), segmentRead002]
  simp only [slice, segment002, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic01Word08 : slice proofBytes 757 16 = AspisRefine.Pinned.octets [129,115,134,4,198,155,204,7,199,8,157,68,61,185,108,22] := Semantic01Read08Part0
theorem Semantic01Coefficient09 : Semantic01Coefficients ⟨9,by omega⟩ = (word 49754650 733096831 1706547120 1468737940 0 0 0 0) := by rfl
theorem Semantic01Read09Part0 : slice proofBytes 773 16 = AspisRefine.Pinned.octets [26,50,247,2,127,43,178,43,176,215,183,101,148,41,139,87] := by
  rw [← slice_slice proofBytes 48 1024 725 16 (by omega), segmentRead002]
  simp only [slice, segment002, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic01Word09 : slice proofBytes 773 16 = AspisRefine.Pinned.octets [26,50,247,2,127,43,178,43,176,215,183,101,148,41,139,87] := Semantic01Read09Part0
theorem Semantic01Coefficient10 : Semantic01Coefficients ⟨10,by omega⟩ = (word 781334293 592601227 2117143487 839508013 0 0 0 0) := by rfl
theorem Semantic01Read10Part0 : slice proofBytes 789 16 = AspisRefine.Pinned.octets [21,55,146,46,139,96,82,35,191,11,49,126,45,224,9,50] := by
  rw [← slice_slice proofBytes 48 1024 741 16 (by omega), segmentRead002]
  simp only [slice, segment002, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic01Word10 : slice proofBytes 789 16 = AspisRefine.Pinned.octets [21,55,146,46,139,96,82,35,191,11,49,126,45,224,9,50] := Semantic01Read10Part0
theorem Semantic01Coefficient11 : Semantic01Coefficients ⟨11,by omega⟩ = (word 708810414 677265885 1849126611 1689000650 0 0 0 0) := by rfl
theorem Semantic01Read11Part0 : slice proofBytes 805 16 = AspisRefine.Pinned.octets [174,150,63,42,221,65,94,40,211,110,55,110,202,26,172,100] := by
  rw [← slice_slice proofBytes 48 1024 757 16 (by omega), segmentRead002]
  simp only [slice, segment002, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic01Word11 : slice proofBytes 805 16 = AspisRefine.Pinned.octets [174,150,63,42,221,65,94,40,211,110,55,110,202,26,172,100] := Semantic01Read11Part0
theorem Semantic01Coefficient12 : Semantic01Coefficients ⟨12,by omega⟩ = (word 972581484 1238166564 442483686 2113109927 0 0 0 0) := by rfl
theorem Semantic01Read12Part0 : slice proofBytes 821 16 = AspisRefine.Pinned.octets [108,106,248,57,36,236,204,73,230,195,95,26,167,127,243,125] := by
  rw [← slice_slice proofBytes 48 1024 773 16 (by omega), segmentRead002]
  simp only [slice, segment002, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic01Word12 : slice proofBytes 821 16 = AspisRefine.Pinned.octets [108,106,248,57,36,236,204,73,230,195,95,26,167,127,243,125] := Semantic01Read12Part0
theorem Semantic01Coefficient13 : Semantic01Coefficients ⟨13,by omega⟩ = (word 528828454 1752875914 1846403362 2092432981 0 0 0 0) := by rfl
theorem Semantic01Read13Part0 : slice proofBytes 837 16 = AspisRefine.Pinned.octets [38,72,133,31,138,195,122,104,34,225,13,110,85,254,183,124] := by
  rw [← slice_slice proofBytes 48 1024 789 16 (by omega), segmentRead002]
  simp only [slice, segment002, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic01Word13 : slice proofBytes 837 16 = AspisRefine.Pinned.octets [38,72,133,31,138,195,122,104,34,225,13,110,85,254,183,124] := Semantic01Read13Part0
theorem Semantic01Coefficient14 : Semantic01Coefficients ⟨14,by omega⟩ = (word 3161644 1995329494 1363126954 1596073555 0 0 0 0) := by rfl
theorem Semantic01Read14Part0 : slice proofBytes 853 16 = AspisRefine.Pinned.octets [44,62,48,0,214,79,238,118,170,170,63,81,83,38,34,95] := by
  rw [← slice_slice proofBytes 48 1024 805 16 (by omega), segmentRead002]
  simp only [slice, segment002, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic01Word14 : slice proofBytes 853 16 = AspisRefine.Pinned.octets [44,62,48,0,214,79,238,118,170,170,63,81,83,38,34,95] := Semantic01Read14Part0
theorem Semantic01Coefficient15 : Semantic01Coefficients ⟨15,by omega⟩ = (word 1681916170 1380871884 1696625811 524906478 0 0 0 0) := by rfl
theorem Semantic01Read15Part0 : slice proofBytes 869 16 = AspisRefine.Pinned.octets [10,1,64,100,204,110,78,82,147,116,32,101,238,111,73,31] := by
  rw [← slice_slice proofBytes 48 1024 821 16 (by omega), segmentRead002]
  simp only [slice, segment002, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic01Word15 : slice proofBytes 869 16 = AspisRefine.Pinned.octets [10,1,64,100,204,110,78,82,147,116,32,101,238,111,73,31] := Semantic01Read15Part0
theorem Semantic01Coefficient16 : Semantic01Coefficients ⟨16,by omega⟩ = (word 1101128229 709498862 125490548 209578281 0 0 0 0) := by rfl
theorem Semantic01Read16Part0 : slice proofBytes 885 16 = AspisRefine.Pinned.octets [37,226,161,65,238,23,74,42,116,213,122,7,41,233,125,12] := by
  rw [← slice_slice proofBytes 48 1024 837 16 (by omega), segmentRead002]
  simp only [slice, segment002, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic01Word16 : slice proofBytes 885 16 = AspisRefine.Pinned.octets [37,226,161,65,238,23,74,42,116,213,122,7,41,233,125,12] := Semantic01Read16Part0
theorem Semantic01Coefficient17 : Semantic01Coefficients ⟨17,by omega⟩ = (word 1280388455 422352588 1148380158 703288104 0 0 0 0) := by rfl
theorem Semantic01Read17Part0 : slice proofBytes 901 16 = AspisRefine.Pinned.octets [103,45,81,76,204,150,44,25,254,227,114,68,40,83,235,41] := by
  rw [← slice_slice proofBytes 48 1024 853 16 (by omega), segmentRead002]
  simp only [slice, segment002, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic01Word17 : slice proofBytes 901 16 = AspisRefine.Pinned.octets [103,45,81,76,204,150,44,25,254,227,114,68,40,83,235,41] := Semantic01Read17Part0
theorem Semantic01Coefficient18 : Semantic01Coefficients ⟨18,by omega⟩ = (word 1399727221 395294099 1340353252 1638169151 0 0 0 0) := by rfl
theorem Semantic01Read18Part0 : slice proofBytes 917 16 = AspisRefine.Pinned.octets [117,36,110,83,147,181,143,23,228,42,228,79,63,122,164,97] := by
  rw [← slice_slice proofBytes 48 1024 869 16 (by omega), segmentRead002]
  simp only [slice, segment002, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic01Word18 : slice proofBytes 917 16 = AspisRefine.Pinned.octets [117,36,110,83,147,181,143,23,228,42,228,79,63,122,164,97] := Semantic01Read18Part0
theorem Semantic01Coefficient19 : Semantic01Coefficients ⟨19,by omega⟩ = (word 1852504597 800973757 789525879 659417789 0 0 0 0) := by rfl
theorem Semantic01Read19Part0 : slice proofBytes 933 16 = AspisRefine.Pinned.octets [21,250,106,110,189,227,189,47,119,53,15,47,189,234,77,39] := by
  rw [← slice_slice proofBytes 48 1024 885 16 (by omega), segmentRead002]
  simp only [slice, segment002, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic01Word19 : slice proofBytes 933 16 = AspisRefine.Pinned.octets [21,250,106,110,189,227,189,47,119,53,15,47,189,234,77,39] := Semantic01Read19Part0
theorem Semantic01Coefficient20 : Semantic01Coefficients ⟨20,by omega⟩ = (word 703987096 1051080509 588392373 1413959181 0 0 0 0) := by rfl
theorem Semantic01Read20Part0 : slice proofBytes 949 16 = AspisRefine.Pinned.octets [152,253,245,41,61,55,166,62,181,39,18,35,13,78,71,84] := by
  rw [← slice_slice proofBytes 48 1024 901 16 (by omega), segmentRead002]
  simp only [slice, segment002, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic01Word20 : slice proofBytes 949 16 = AspisRefine.Pinned.octets [152,253,245,41,61,55,166,62,181,39,18,35,13,78,71,84] := Semantic01Read20Part0
theorem Semantic01Coefficient21 : Semantic01Coefficients ⟨21,by omega⟩ = (word 1234872565 1956441685 1552811584 1786408319 0 0 0 0) := by rfl
theorem Semantic01Read21Part0 : slice proofBytes 965 16 = AspisRefine.Pinned.octets [245,168,154,73,85,238,156,116,64,6,142,92,127,109,122,106] := by
  rw [← slice_slice proofBytes 48 1024 917 16 (by omega), segmentRead002]
  simp only [slice, segment002, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic01Word21 : slice proofBytes 965 16 = AspisRefine.Pinned.octets [245,168,154,73,85,238,156,116,64,6,142,92,127,109,122,106] := Semantic01Read21Part0
theorem Semantic01Coefficient22 : Semantic01Coefficients ⟨22,by omega⟩ = (word 1925651660 718679104 483473110 2079592519 0 0 0 0) := by rfl
theorem Semantic01Read22Part0 : slice proofBytes 981 16 = AspisRefine.Pinned.octets [204,28,199,114,64,44,214,42,214,54,209,28,71,16,244,123] := by
  rw [← slice_slice proofBytes 48 1024 933 16 (by omega), segmentRead002]
  simp only [slice, segment002, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic01Word22 : slice proofBytes 981 16 = AspisRefine.Pinned.octets [204,28,199,114,64,44,214,42,214,54,209,28,71,16,244,123] := Semantic01Read22Part0
theorem Semantic01Coefficient23 : Semantic01Coefficients ⟨23,by omega⟩ = (word 479286461 514507044 161395747 1825026731 0 0 0 0) := by rfl
theorem Semantic01Read23Part0 : slice proofBytes 997 16 = AspisRefine.Pinned.octets [189,84,145,28,36,193,170,30,35,180,158,9,171,178,199,108] := by
  rw [← slice_slice proofBytes 48 1024 949 16 (by omega), segmentRead002]
  simp only [slice, segment002, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic01Word23 : slice proofBytes 997 16 = AspisRefine.Pinned.octets [189,84,145,28,36,193,170,30,35,180,158,9,171,178,199,108] := Semantic01Read23Part0
theorem Semantic01Coefficient24 : Semantic01Coefficients ⟨24,by omega⟩ = (word 1350588663 474295663 1595823627 1174030948 0 0 0 0) := by rfl
theorem Semantic01Read24Part0 : slice proofBytes 1013 16 = AspisRefine.Pinned.octets [247,88,128,80,111,45,69,28,11,86,30,95,100,74,250,69] := by
  rw [← slice_slice proofBytes 48 1024 965 16 (by omega), segmentRead002]
  simp only [slice, segment002, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic01Word24 : slice proofBytes 1013 16 = AspisRefine.Pinned.octets [247,88,128,80,111,45,69,28,11,86,30,95,100,74,250,69] := Semantic01Read24Part0
theorem Semantic01Coefficient25 : Semantic01Coefficients ⟨25,by omega⟩ = (word 1387849572 376756593 1236411625 1413910481 0 0 0 0) := by rfl
theorem Semantic01Read25Part0 : slice proofBytes 1029 16 = AspisRefine.Pinned.octets [100,231,184,82,113,217,116,22,233,36,178,73,209,143,70,84] := by
  rw [← slice_slice proofBytes 48 1024 981 16 (by omega), segmentRead002]
  simp only [slice, segment002, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic01Word25 : slice proofBytes 1029 16 = AspisRefine.Pinned.octets [100,231,184,82,113,217,116,22,233,36,178,73,209,143,70,84] := Semantic01Read25Part0
theorem Semantic01Coefficient26 : Semantic01Coefficients ⟨26,by omega⟩ = (word 2103669001 2040899728 830714437 1168884858 0 0 0 0) := by rfl
theorem Semantic01Read26Part0 : slice proofBytes 1045 16 = AspisRefine.Pinned.octets [9,113,99,125,144,168,165,121,69,178,131,49,122,196,171,69] := by
  rw [← slice_slice proofBytes 48 1024 997 16 (by omega), segmentRead002]
  simp only [slice, segment002, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic01Word26 : slice proofBytes 1045 16 = AspisRefine.Pinned.octets [9,113,99,125,144,168,165,121,69,178,131,49,122,196,171,69] := Semantic01Read26Part0
theorem Semantic01Coefficient27 : Semantic01Coefficients ⟨27,by omega⟩ = (word 1072199687 47755270 1756636756 338743889 0 0 0 0) := by rfl
theorem Semantic01Read27Part0 : slice proofBytes 1061 11 = AspisRefine.Pinned.octets [7,120,232,63,6,176,216,2,84,38,180] := by
  rw [← slice_slice proofBytes 48 1024 1013 11 (by omega), segmentRead002]
  simp only [slice, segment002, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic01Read27Part1 : slice proofBytes 1072 5 = AspisRefine.Pinned.octets [104,81,210,48,20] := by
  rw [← slice_slice proofBytes 1072 1024 0 5 (by omega), segmentRead003]
  simp only [slice, segment003, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic01Word27 : slice proofBytes 1061 16 = AspisRefine.Pinned.octets [7,120,232,63,6,176,216,2,84,38,180,104,81,210,48,20] := by
  rw [slice_join proofBytes 1061 11 5]
  rw [Semantic01Read27Part0, Semantic01Read27Part1]
  rfl
attribute [local irreducible] proofBytes
theorem Semantic01CompactRead : slice proofBytes 629 448 = HonestCompactValues.compactValues Semantic01Low := by
  apply eq_from_slices 28 16
  · rw [AspisOneTx.slice_length proofBytes 629 448 (by rw [proofBytes_length]; omega)]
  · rw [HonestCompactValues.compactValues_length]
  · intro k hk
    interval_cases k
    · rw [slice_slice proofBytes 629 448 0 16 (by omega),HonestCompactValues.compactValues_slice Semantic01Low ⟨0,by omega⟩,Semantic01Word00,compact_low_coordinates]
      change AspisRefine.Pinned.octets [36,235,206,94,128,246,32,94,109,237,46,21,123,252,20,54] = ExactLeafFieldCodec.encodeQM31 (Semantic01Coefficients ⟨0,by omega⟩).re
      rw [Semantic01Coefficient00,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 629 448 16 16 (by omega),HonestCompactValues.compactValues_slice Semantic01Low ⟨1,by omega⟩,Semantic01Word01,compact_low_coordinates]
      change AspisRefine.Pinned.octets [117,176,241,58,75,148,237,110,147,26,29,76,184,42,4,94] = ExactLeafFieldCodec.encodeQM31 (Semantic01Coefficients ⟨1,by omega⟩).re
      rw [Semantic01Coefficient01,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 629 448 32 16 (by omega),HonestCompactValues.compactValues_slice Semantic01Low ⟨2,by omega⟩,Semantic01Word02,compact_low_coordinates]
      change AspisRefine.Pinned.octets [104,141,67,58,39,57,17,58,47,114,164,25,40,183,177,96] = ExactLeafFieldCodec.encodeQM31 (Semantic01Coefficients ⟨2,by omega⟩).re
      rw [Semantic01Coefficient02,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 629 448 48 16 (by omega),HonestCompactValues.compactValues_slice Semantic01Low ⟨3,by omega⟩,Semantic01Word03,compact_low_coordinates]
      change AspisRefine.Pinned.octets [16,215,58,35,230,26,19,31,44,68,224,12,91,136,32,26] = ExactLeafFieldCodec.encodeQM31 (Semantic01Coefficients ⟨3,by omega⟩).re
      rw [Semantic01Coefficient03,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 629 448 64 16 (by omega),HonestCompactValues.compactValues_slice Semantic01Low ⟨4,by omega⟩,Semantic01Word04,compact_low_coordinates]
      change AspisRefine.Pinned.octets [102,145,41,71,181,176,243,63,194,176,163,49,60,62,156,76] = ExactLeafFieldCodec.encodeQM31 (Semantic01Coefficients ⟨4,by omega⟩).re
      rw [Semantic01Coefficient04,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 629 448 80 16 (by omega),HonestCompactValues.compactValues_slice Semantic01Low ⟨5,by omega⟩,Semantic01Word05,compact_low_coordinates]
      change AspisRefine.Pinned.octets [170,20,198,22,47,131,215,28,117,74,105,24,134,39,26,7] = ExactLeafFieldCodec.encodeQM31 (Semantic01Coefficients ⟨5,by omega⟩).re
      rw [Semantic01Coefficient05,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 629 448 96 16 (by omega),HonestCompactValues.compactValues_slice Semantic01Low ⟨6,by omega⟩,Semantic01Word06,compact_low_coordinates]
      change AspisRefine.Pinned.octets [46,229,109,114,70,31,235,32,61,216,165,83,12,62,95,113] = ExactLeafFieldCodec.encodeQM31 (Semantic01Coefficients ⟨6,by omega⟩).re
      rw [Semantic01Coefficient06,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 629 448 112 16 (by omega),HonestCompactValues.compactValues_slice Semantic01Low ⟨7,by omega⟩,Semantic01Word07,compact_low_coordinates]
      change AspisRefine.Pinned.octets [213,99,44,28,79,66,24,91,156,3,143,113,195,201,112,28] = ExactLeafFieldCodec.encodeQM31 (Semantic01Coefficients ⟨7,by omega⟩).re
      rw [Semantic01Coefficient07,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 629 448 128 16 (by omega),HonestCompactValues.compactValues_slice Semantic01Low ⟨8,by omega⟩,Semantic01Word08,compact_low_coordinates]
      change AspisRefine.Pinned.octets [129,115,134,4,198,155,204,7,199,8,157,68,61,185,108,22] = ExactLeafFieldCodec.encodeQM31 (Semantic01Coefficients ⟨8,by omega⟩).re
      rw [Semantic01Coefficient08,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 629 448 144 16 (by omega),HonestCompactValues.compactValues_slice Semantic01Low ⟨9,by omega⟩,Semantic01Word09,compact_low_coordinates]
      change AspisRefine.Pinned.octets [26,50,247,2,127,43,178,43,176,215,183,101,148,41,139,87] = ExactLeafFieldCodec.encodeQM31 (Semantic01Coefficients ⟨9,by omega⟩).re
      rw [Semantic01Coefficient09,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 629 448 160 16 (by omega),HonestCompactValues.compactValues_slice Semantic01Low ⟨10,by omega⟩,Semantic01Word10,compact_low_coordinates]
      change AspisRefine.Pinned.octets [21,55,146,46,139,96,82,35,191,11,49,126,45,224,9,50] = ExactLeafFieldCodec.encodeQM31 (Semantic01Coefficients ⟨10,by omega⟩).re
      rw [Semantic01Coefficient10,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 629 448 176 16 (by omega),HonestCompactValues.compactValues_slice Semantic01Low ⟨11,by omega⟩,Semantic01Word11,compact_low_coordinates]
      change AspisRefine.Pinned.octets [174,150,63,42,221,65,94,40,211,110,55,110,202,26,172,100] = ExactLeafFieldCodec.encodeQM31 (Semantic01Coefficients ⟨11,by omega⟩).re
      rw [Semantic01Coefficient11,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 629 448 192 16 (by omega),HonestCompactValues.compactValues_slice Semantic01Low ⟨12,by omega⟩,Semantic01Word12,compact_low_coordinates]
      change AspisRefine.Pinned.octets [108,106,248,57,36,236,204,73,230,195,95,26,167,127,243,125] = ExactLeafFieldCodec.encodeQM31 (Semantic01Coefficients ⟨12,by omega⟩).re
      rw [Semantic01Coefficient12,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 629 448 208 16 (by omega),HonestCompactValues.compactValues_slice Semantic01Low ⟨13,by omega⟩,Semantic01Word13,compact_low_coordinates]
      change AspisRefine.Pinned.octets [38,72,133,31,138,195,122,104,34,225,13,110,85,254,183,124] = ExactLeafFieldCodec.encodeQM31 (Semantic01Coefficients ⟨13,by omega⟩).re
      rw [Semantic01Coefficient13,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 629 448 224 16 (by omega),HonestCompactValues.compactValues_slice Semantic01Low ⟨14,by omega⟩,Semantic01Word14,compact_low_coordinates]
      change AspisRefine.Pinned.octets [44,62,48,0,214,79,238,118,170,170,63,81,83,38,34,95] = ExactLeafFieldCodec.encodeQM31 (Semantic01Coefficients ⟨14,by omega⟩).re
      rw [Semantic01Coefficient14,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 629 448 240 16 (by omega),HonestCompactValues.compactValues_slice Semantic01Low ⟨15,by omega⟩,Semantic01Word15,compact_low_coordinates]
      change AspisRefine.Pinned.octets [10,1,64,100,204,110,78,82,147,116,32,101,238,111,73,31] = ExactLeafFieldCodec.encodeQM31 (Semantic01Coefficients ⟨15,by omega⟩).re
      rw [Semantic01Coefficient15,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 629 448 256 16 (by omega),HonestCompactValues.compactValues_slice Semantic01Low ⟨16,by omega⟩,Semantic01Word16,compact_low_coordinates]
      change AspisRefine.Pinned.octets [37,226,161,65,238,23,74,42,116,213,122,7,41,233,125,12] = ExactLeafFieldCodec.encodeQM31 (Semantic01Coefficients ⟨16,by omega⟩).re
      rw [Semantic01Coefficient16,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 629 448 272 16 (by omega),HonestCompactValues.compactValues_slice Semantic01Low ⟨17,by omega⟩,Semantic01Word17,compact_low_coordinates]
      change AspisRefine.Pinned.octets [103,45,81,76,204,150,44,25,254,227,114,68,40,83,235,41] = ExactLeafFieldCodec.encodeQM31 (Semantic01Coefficients ⟨17,by omega⟩).re
      rw [Semantic01Coefficient17,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 629 448 288 16 (by omega),HonestCompactValues.compactValues_slice Semantic01Low ⟨18,by omega⟩,Semantic01Word18,compact_low_coordinates]
      change AspisRefine.Pinned.octets [117,36,110,83,147,181,143,23,228,42,228,79,63,122,164,97] = ExactLeafFieldCodec.encodeQM31 (Semantic01Coefficients ⟨18,by omega⟩).re
      rw [Semantic01Coefficient18,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 629 448 304 16 (by omega),HonestCompactValues.compactValues_slice Semantic01Low ⟨19,by omega⟩,Semantic01Word19,compact_low_coordinates]
      change AspisRefine.Pinned.octets [21,250,106,110,189,227,189,47,119,53,15,47,189,234,77,39] = ExactLeafFieldCodec.encodeQM31 (Semantic01Coefficients ⟨19,by omega⟩).re
      rw [Semantic01Coefficient19,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 629 448 320 16 (by omega),HonestCompactValues.compactValues_slice Semantic01Low ⟨20,by omega⟩,Semantic01Word20,compact_low_coordinates]
      change AspisRefine.Pinned.octets [152,253,245,41,61,55,166,62,181,39,18,35,13,78,71,84] = ExactLeafFieldCodec.encodeQM31 (Semantic01Coefficients ⟨20,by omega⟩).re
      rw [Semantic01Coefficient20,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 629 448 336 16 (by omega),HonestCompactValues.compactValues_slice Semantic01Low ⟨21,by omega⟩,Semantic01Word21,compact_low_coordinates]
      change AspisRefine.Pinned.octets [245,168,154,73,85,238,156,116,64,6,142,92,127,109,122,106] = ExactLeafFieldCodec.encodeQM31 (Semantic01Coefficients ⟨21,by omega⟩).re
      rw [Semantic01Coefficient21,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 629 448 352 16 (by omega),HonestCompactValues.compactValues_slice Semantic01Low ⟨22,by omega⟩,Semantic01Word22,compact_low_coordinates]
      change AspisRefine.Pinned.octets [204,28,199,114,64,44,214,42,214,54,209,28,71,16,244,123] = ExactLeafFieldCodec.encodeQM31 (Semantic01Coefficients ⟨22,by omega⟩).re
      rw [Semantic01Coefficient22,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 629 448 368 16 (by omega),HonestCompactValues.compactValues_slice Semantic01Low ⟨23,by omega⟩,Semantic01Word23,compact_low_coordinates]
      change AspisRefine.Pinned.octets [189,84,145,28,36,193,170,30,35,180,158,9,171,178,199,108] = ExactLeafFieldCodec.encodeQM31 (Semantic01Coefficients ⟨23,by omega⟩).re
      rw [Semantic01Coefficient23,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 629 448 384 16 (by omega),HonestCompactValues.compactValues_slice Semantic01Low ⟨24,by omega⟩,Semantic01Word24,compact_low_coordinates]
      change AspisRefine.Pinned.octets [247,88,128,80,111,45,69,28,11,86,30,95,100,74,250,69] = ExactLeafFieldCodec.encodeQM31 (Semantic01Coefficients ⟨24,by omega⟩).re
      rw [Semantic01Coefficient24,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 629 448 400 16 (by omega),HonestCompactValues.compactValues_slice Semantic01Low ⟨25,by omega⟩,Semantic01Word25,compact_low_coordinates]
      change AspisRefine.Pinned.octets [100,231,184,82,113,217,116,22,233,36,178,73,209,143,70,84] = ExactLeafFieldCodec.encodeQM31 (Semantic01Coefficients ⟨25,by omega⟩).re
      rw [Semantic01Coefficient25,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 629 448 416 16 (by omega),HonestCompactValues.compactValues_slice Semantic01Low ⟨26,by omega⟩,Semantic01Word26,compact_low_coordinates]
      change AspisRefine.Pinned.octets [9,113,99,125,144,168,165,121,69,178,131,49,122,196,171,69] = ExactLeafFieldCodec.encodeQM31 (Semantic01Coefficients ⟨26,by omega⟩).re
      rw [Semantic01Coefficient26,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 629 448 432 16 (by omega),HonestCompactValues.compactValues_slice Semantic01Low ⟨27,by omega⟩,Semantic01Word27,compact_low_coordinates]
      change AspisRefine.Pinned.octets [7,120,232,63,6,176,216,2,84,38,180,104,81,210,48,20] = ExactLeafFieldCodec.encodeQM31 (Semantic01Coefficients ⟨27,by omega⟩).re
      rw [Semantic01Coefficient27,word,encode_qm31_coordinates]
      rfl
theorem Semantic01Physical : sem16Physical = HonestCompactValues.compactValues Semantic01Low :=
  sem16Physical_read.symm.trans Semantic01CompactRead
def Semantic01Payload : SemanticRecordCodec.RowPayload ⟨16,by omega⟩ :=
  ⟨.polynomial Semantic01Low,by change 15 ≤ 16; omega⟩

theorem Semantic01Logical : sem16Logical = SemanticRecordCodec.encode Semantic01Payload := by
  rw [sem16Logical,Semantic01Physical,HonestCompactValues.compactValues_expand]
  change HonestCompactRows.header 16 ++ FixedWidthDecoder.encode SemanticCoefficientCodec.encodeLow Semantic01Low =
    RecordFrameCodec.frame 2 (SemanticCoefficientCodec.encodeCoefficients Semantic01Low)
  rw [RecordFrameCodec.frame,SemanticCoefficientCodec.encodeCoefficients_length]
  rfl

theorem Semantic01PolynomialModel : SemanticCoefficientCodec.polynomial Semantic01Low =
    OpeningPolynomialView.polynomial Semantic01Coefficients := by rfl

theorem Semantic01Decode : SemanticRecordCodec.decode ⟨16,by omega⟩ (rowBytes pinnedParsed 16) =
    some Semantic01Payload := by
  rw [rowBytes,ite_eq_left (by omega : (16:Nat)<27),pinned_semantic_rows]
  change SemanticRecordCodec.decode ⟨16,by omega⟩ sem16Logical = _
  rw [Semantic01Logical]
  exact SemanticRecordCodec.decode_encode Semantic01Payload
#print axioms Semantic01CompactRead
#print axioms Semantic01Logical
#print axioms Semantic01Decode
end AspisRefine.PinnedArithmetic
