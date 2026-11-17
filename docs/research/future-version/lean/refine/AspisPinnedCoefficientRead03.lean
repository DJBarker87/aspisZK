import AspisPinnedArithmeticSemantic03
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
def Semantic03Low : SemanticCoefficientCodec.Coefficients := fun i => ⟨Semantic03Coefficients i,by fin_cases i <;> rfl⟩
theorem Semantic03Coefficient00 : Semantic03Coefficients ⟨0,by omega⟩ = (word 1024496732 859156057 800323266 1631971321 0 0 0 0) := by rfl
theorem Semantic03Read00Part0 : slice proofBytes 1535 16 = AspisRefine.Pinned.octets [92,148,16,61,89,174,53,51,194,246,179,47,249,231,69,97] := by
  rw [← slice_slice proofBytes 1072 1024 463 16 (by omega), segmentRead003]
  simp only [slice, segment003, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic03Word00 : slice proofBytes 1535 16 = AspisRefine.Pinned.octets [92,148,16,61,89,174,53,51,194,246,179,47,249,231,69,97] := Semantic03Read00Part0
theorem Semantic03Coefficient01 : Semantic03Coefficients ⟨1,by omega⟩ = (word 446105812 1053650729 214437514 2133347894 0 0 0 0) := by rfl
theorem Semantic03Read01Part0 : slice proofBytes 1551 16 = AspisRefine.Pinned.octets [212,8,151,26,41,111,205,62,138,14,200,12,54,78,40,127] := by
  rw [← slice_slice proofBytes 1072 1024 479 16 (by omega), segmentRead003]
  simp only [slice, segment003, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic03Word01 : slice proofBytes 1551 16 = AspisRefine.Pinned.octets [212,8,151,26,41,111,205,62,138,14,200,12,54,78,40,127] := Semantic03Read01Part0
theorem Semantic03Coefficient02 : Semantic03Coefficients ⟨2,by omega⟩ = (word 2093294297 1247542528 1252915028 658301505 0 0 0 0) := by rfl
theorem Semantic03Read02Part0 : slice proofBytes 1567 16 = AspisRefine.Pinned.octets [217,34,197,124,0,253,91,74,84,247,173,74,65,226,60,39] := by
  rw [← slice_slice proofBytes 1072 1024 495 16 (by omega), segmentRead003]
  simp only [slice, segment003, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic03Word02 : slice proofBytes 1567 16 = AspisRefine.Pinned.octets [217,34,197,124,0,253,91,74,84,247,173,74,65,226,60,39] := Semantic03Read02Part0
theorem Semantic03Coefficient03 : Semantic03Coefficients ⟨3,by omega⟩ = (word 556474353 1675740624 1765174653 489457360 0 0 0 0) := by rfl
theorem Semantic03Read03Part0 : slice proofBytes 1583 16 = AspisRefine.Pinned.octets [241,31,43,33,208,197,225,99,125,109,54,105,208,134,44,29] := by
  rw [← slice_slice proofBytes 1072 1024 511 16 (by omega), segmentRead003]
  simp only [slice, segment003, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic03Word03 : slice proofBytes 1583 16 = AspisRefine.Pinned.octets [241,31,43,33,208,197,225,99,125,109,54,105,208,134,44,29] := Semantic03Read03Part0
theorem Semantic03Coefficient04 : Semantic03Coefficients ⟨4,by omega⟩ = (word 1265862292 37142123 1755203666 630915527 0 0 0 0) := by rfl
theorem Semantic03Read04Part0 : slice proofBytes 1599 16 = AspisRefine.Pinned.octets [148,134,115,75,107,190,54,2,82,72,158,104,199,1,155,37] := by
  rw [← slice_slice proofBytes 1072 1024 527 16 (by omega), segmentRead003]
  simp only [slice, segment003, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic03Word04 : slice proofBytes 1599 16 = AspisRefine.Pinned.octets [148,134,115,75,107,190,54,2,82,72,158,104,199,1,155,37] := Semantic03Read04Part0
theorem Semantic03Coefficient05 : Semantic03Coefficients ⟨5,by omega⟩ = (word 983028039 2069003245 86781295 1517597475 0 0 0 0) := by rfl
theorem Semantic03Read05Part0 : slice proofBytes 1615 16 = AspisRefine.Pinned.octets [71,209,151,58,237,123,82,123,111,45,44,5,35,179,116,90] := by
  rw [← slice_slice proofBytes 1072 1024 543 16 (by omega), segmentRead003]
  simp only [slice, segment003, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic03Word05 : slice proofBytes 1615 16 = AspisRefine.Pinned.octets [71,209,151,58,237,123,82,123,111,45,44,5,35,179,116,90] := Semantic03Read05Part0
theorem Semantic03Coefficient06 : Semantic03Coefficients ⟨6,by omega⟩ = (word 1641983974 1600710806 1564449812 551931195 0 0 0 0) := by rfl
theorem Semantic03Read06Part0 : slice proofBytes 1631 16 = AspisRefine.Pinned.octets [230,175,222,97,150,232,104,95,20,156,63,93,59,205,229,32] := by
  rw [← slice_slice proofBytes 1072 1024 559 16 (by omega), segmentRead003]
  simp only [slice, segment003, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic03Word06 : slice proofBytes 1631 16 = AspisRefine.Pinned.octets [230,175,222,97,150,232,104,95,20,156,63,93,59,205,229,32] := Semantic03Read06Part0
theorem Semantic03Coefficient07 : Semantic03Coefficients ⟨7,by omega⟩ = (word 636542638 962265025 434282886 2007367434 0 0 0 0) := by rfl
theorem Semantic03Read07Part0 : slice proofBytes 1647 16 = AspisRefine.Pinned.octets [174,222,240,37,193,255,90,57,134,161,226,25,10,255,165,119] := by
  rw [← slice_slice proofBytes 1072 1024 575 16 (by omega), segmentRead003]
  simp only [slice, segment003, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic03Word07 : slice proofBytes 1647 16 = AspisRefine.Pinned.octets [174,222,240,37,193,255,90,57,134,161,226,25,10,255,165,119] := Semantic03Read07Part0
theorem Semantic03Coefficient08 : Semantic03Coefficients ⟨8,by omega⟩ = (word 1570611207 2082191953 1196261361 2114686043 0 0 0 0) := by rfl
theorem Semantic03Read08Part0 : slice proofBytes 1663 16 = AspisRefine.Pinned.octets [7,160,157,93,81,186,27,124,241,127,77,71,91,140,11,126] := by
  rw [← slice_slice proofBytes 1072 1024 591 16 (by omega), segmentRead003]
  simp only [slice, segment003, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic03Word08 : slice proofBytes 1663 16 = AspisRefine.Pinned.octets [7,160,157,93,81,186,27,124,241,127,77,71,91,140,11,126] := Semantic03Read08Part0
theorem Semantic03Coefficient09 : Semantic03Coefficients ⟨9,by omega⟩ = (word 902506901 38046140 1948715536 1845240090 0 0 0 0) := by rfl
theorem Semantic03Read09Part0 : slice proofBytes 1679 16 = AspisRefine.Pinned.octets [149,41,203,53,188,137,68,2,16,10,39,116,26,33,252,109] := by
  rw [← slice_slice proofBytes 1072 1024 607 16 (by omega), segmentRead003]
  simp only [slice, segment003, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic03Word09 : slice proofBytes 1679 16 = AspisRefine.Pinned.octets [149,41,203,53,188,137,68,2,16,10,39,116,26,33,252,109] := Semantic03Read09Part0
theorem Semantic03Coefficient10 : Semantic03Coefficients ⟨10,by omega⟩ = (word 752708343 489016621 1006432858 902750673 0 0 0 0) := by rfl
theorem Semantic03Read10Part0 : slice proofBytes 1695 16 = AspisRefine.Pinned.octets [247,106,221,44,45,205,37,29,90,242,252,59,209,225,206,53] := by
  rw [← slice_slice proofBytes 1072 1024 623 16 (by omega), segmentRead003]
  simp only [slice, segment003, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic03Word10 : slice proofBytes 1695 16 = AspisRefine.Pinned.octets [247,106,221,44,45,205,37,29,90,242,252,59,209,225,206,53] := Semantic03Read10Part0
theorem Semantic03Coefficient11 : Semantic03Coefficients ⟨11,by omega⟩ = (word 111906912 2004747913 448932196 1922511118 0 0 0 0) := by rfl
theorem Semantic03Read11Part0 : slice proofBytes 1711 16 = AspisRefine.Pinned.octets [96,144,171,6,137,6,126,119,100,41,194,26,14,49,151,114] := by
  rw [← slice_slice proofBytes 1072 1024 639 16 (by omega), segmentRead003]
  simp only [slice, segment003, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic03Word11 : slice proofBytes 1711 16 = AspisRefine.Pinned.octets [96,144,171,6,137,6,126,119,100,41,194,26,14,49,151,114] := Semantic03Read11Part0
theorem Semantic03Coefficient12 : Semantic03Coefficients ⟨12,by omega⟩ = (word 208002207 906677749 1799587976 22131382 0 0 0 0) := by rfl
theorem Semantic03Read12Part0 : slice proofBytes 1727 16 = AspisRefine.Pinned.octets [159,220,101,12,245,205,10,54,136,136,67,107,182,178,81,1] := by
  rw [← slice_slice proofBytes 1072 1024 655 16 (by omega), segmentRead003]
  simp only [slice, segment003, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic03Word12 : slice proofBytes 1727 16 = AspisRefine.Pinned.octets [159,220,101,12,245,205,10,54,136,136,67,107,182,178,81,1] := Semantic03Read12Part0
theorem Semantic03Coefficient13 : Semantic03Coefficients ⟨13,by omega⟩ = (word 1421675571 299871648 630549961 413710412 0 0 0 0) := by rfl
theorem Semantic03Read13Part0 : slice proofBytes 1743 16 = AspisRefine.Pinned.octets [51,12,189,84,160,173,223,17,201,109,149,37,76,184,168,24] := by
  rw [← slice_slice proofBytes 1072 1024 671 16 (by omega), segmentRead003]
  simp only [slice, segment003, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic03Word13 : slice proofBytes 1743 16 = AspisRefine.Pinned.octets [51,12,189,84,160,173,223,17,201,109,149,37,76,184,168,24] := Semantic03Read13Part0
theorem Semantic03Coefficient14 : Semantic03Coefficients ⟨14,by omega⟩ = (word 832905847 1149195743 1264300885 1317681778 0 0 0 0) := by rfl
theorem Semantic03Read14Part0 : slice proofBytes 1759 16 = AspisRefine.Pinned.octets [119,34,165,49,223,85,127,68,85,179,91,75,114,58,138,78] := by
  rw [← slice_slice proofBytes 1072 1024 687 16 (by omega), segmentRead003]
  simp only [slice, segment003, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic03Word14 : slice proofBytes 1759 16 = AspisRefine.Pinned.octets [119,34,165,49,223,85,127,68,85,179,91,75,114,58,138,78] := Semantic03Read14Part0
theorem Semantic03Coefficient15 : Semantic03Coefficients ⟨15,by omega⟩ = (word 1236452339 1995019575 641048608 1656603727 0 0 0 0) := by rfl
theorem Semantic03Read15Part0 : slice proofBytes 1775 16 = AspisRefine.Pinned.octets [243,195,178,73,55,149,233,118,32,160,53,38,79,196,189,98] := by
  rw [← slice_slice proofBytes 1072 1024 703 16 (by omega), segmentRead003]
  simp only [slice, segment003, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic03Word15 : slice proofBytes 1775 16 = AspisRefine.Pinned.octets [243,195,178,73,55,149,233,118,32,160,53,38,79,196,189,98] := Semantic03Read15Part0
theorem Semantic03Coefficient16 : Semantic03Coefficients ⟨16,by omega⟩ = (word 1653663929 1432407006 376159084 37634509 0 0 0 0) := by rfl
theorem Semantic03Read16Part0 : slice proofBytes 1791 16 = AspisRefine.Pinned.octets [185,232,144,98,222,203,96,85,108,187,107,22,205,65,62,2] := by
  rw [← slice_slice proofBytes 1072 1024 719 16 (by omega), segmentRead003]
  simp only [slice, segment003, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic03Word16 : slice proofBytes 1791 16 = AspisRefine.Pinned.octets [185,232,144,98,222,203,96,85,108,187,107,22,205,65,62,2] := Semantic03Read16Part0
theorem Semantic03Coefficient17 : Semantic03Coefficients ⟨17,by omega⟩ = (word 209480413 1402296407 1080395064 976070990 0 0 0 0) := by rfl
theorem Semantic03Read17Part0 : slice proofBytes 1807 16 = AspisRefine.Pinned.octets [221,106,124,12,87,88,149,83,56,133,101,64,78,169,45,58] := by
  rw [← slice_slice proofBytes 1072 1024 735 16 (by omega), segmentRead003]
  simp only [slice, segment003, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic03Word17 : slice proofBytes 1807 16 = AspisRefine.Pinned.octets [221,106,124,12,87,88,149,83,56,133,101,64,78,169,45,58] := Semantic03Read17Part0
theorem Semantic03Coefficient18 : Semantic03Coefficients ⟨18,by omega⟩ = (word 241535470 758436762 1195113938 543277265 0 0 0 0) := by rfl
theorem Semantic03Read18Part0 : slice proofBytes 1823 16 = AspisRefine.Pinned.octets [238,137,101,14,154,211,52,45,210,253,59,71,209,192,97,32] := by
  rw [← slice_slice proofBytes 1072 1024 751 16 (by omega), segmentRead003]
  simp only [slice, segment003, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic03Word18 : slice proofBytes 1823 16 = AspisRefine.Pinned.octets [238,137,101,14,154,211,52,45,210,253,59,71,209,192,97,32] := Semantic03Read18Part0
theorem Semantic03Coefficient19 : Semantic03Coefficients ⟨19,by omega⟩ = (word 636415052 2094276975 1134485447 230937800 0 0 0 0) := by rfl
theorem Semantic03Read19Part0 : slice proofBytes 1839 16 = AspisRefine.Pinned.octets [76,236,238,37,111,33,212,124,199,223,158,67,200,212,195,13] := by
  rw [← slice_slice proofBytes 1072 1024 767 16 (by omega), segmentRead003]
  simp only [slice, segment003, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic03Word19 : slice proofBytes 1839 16 = AspisRefine.Pinned.octets [76,236,238,37,111,33,212,124,199,223,158,67,200,212,195,13] := Semantic03Read19Part0
theorem Semantic03Coefficient20 : Semantic03Coefficients ⟨20,by omega⟩ = (word 233215191 1005887356 1932071117 1311365002 0 0 0 0) := by rfl
theorem Semantic03Read20Part0 : slice proofBytes 1855 16 = AspisRefine.Pinned.octets [215,148,230,13,124,159,244,59,205,16,41,115,138,215,41,78] := by
  rw [← slice_slice proofBytes 1072 1024 783 16 (by omega), segmentRead003]
  simp only [slice, segment003, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic03Word20 : slice proofBytes 1855 16 = AspisRefine.Pinned.octets [215,148,230,13,124,159,244,59,205,16,41,115,138,215,41,78] := Semantic03Read20Part0
theorem Semantic03Coefficient21 : Semantic03Coefficients ⟨21,by omega⟩ = (word 1944884844 49351087 742651441 102398602 0 0 0 0) := by rfl
theorem Semantic03Read21Part0 : slice proofBytes 1871 16 = AspisRefine.Pinned.octets [108,150,236,115,175,9,241,2,49,246,67,44,138,122,26,6] := by
  rw [← slice_slice proofBytes 1072 1024 799 16 (by omega), segmentRead003]
  simp only [slice, segment003, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic03Word21 : slice proofBytes 1871 16 = AspisRefine.Pinned.octets [108,150,236,115,175,9,241,2,49,246,67,44,138,122,26,6] := Semantic03Read21Part0
theorem Semantic03Coefficient22 : Semantic03Coefficients ⟨22,by omega⟩ = (word 153339275 1694414372 858616371 1170142138 0 0 0 0) := by rfl
theorem Semantic03Read22Part0 : slice proofBytes 1887 16 = AspisRefine.Pinned.octets [139,197,35,9,36,182,254,100,51,114,45,51,186,243,190,69] := by
  rw [← slice_slice proofBytes 1072 1024 815 16 (by omega), segmentRead003]
  simp only [slice, segment003, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic03Word22 : slice proofBytes 1887 16 = AspisRefine.Pinned.octets [139,197,35,9,36,182,254,100,51,114,45,51,186,243,190,69] := Semantic03Read22Part0
theorem Semantic03Coefficient23 : Semantic03Coefficients ⟨23,by omega⟩ = (word 2107130700 744577103 845779937 1511767597 0 0 0 0) := by rfl
theorem Semantic03Read23Part0 : slice proofBytes 1903 16 = AspisRefine.Pinned.octets [76,67,152,125,79,88,97,44,225,147,105,50,45,190,27,90] := by
  rw [← slice_slice proofBytes 1072 1024 831 16 (by omega), segmentRead003]
  simp only [slice, segment003, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic03Word23 : slice proofBytes 1903 16 = AspisRefine.Pinned.octets [76,67,152,125,79,88,97,44,225,147,105,50,45,190,27,90] := Semantic03Read23Part0
theorem Semantic03Coefficient24 : Semantic03Coefficients ⟨24,by omega⟩ = (word 140340672 853675001 356858042 1910324232 0 0 0 0) := by rfl
theorem Semantic03Read24Part0 : slice proofBytes 1919 16 = AspisRefine.Pinned.octets [192,109,93,8,249,11,226,50,186,56,69,21,8,60,221,113] := by
  rw [← slice_slice proofBytes 1072 1024 847 16 (by omega), segmentRead003]
  simp only [slice, segment003, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic03Word24 : slice proofBytes 1919 16 = AspisRefine.Pinned.octets [192,109,93,8,249,11,226,50,186,56,69,21,8,60,221,113] := Semantic03Read24Part0
theorem Semantic03Coefficient25 : Semantic03Coefficients ⟨25,by omega⟩ = (word 1820834652 1282189164 643001489 991492948 0 0 0 0) := by rfl
theorem Semantic03Read25Part0 : slice proofBytes 1935 16 = AspisRefine.Pinned.octets [92,187,135,108,108,167,108,76,145,108,83,38,84,251,24,59] := by
  rw [← slice_slice proofBytes 1072 1024 863 16 (by omega), segmentRead003]
  simp only [slice, segment003, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic03Word25 : slice proofBytes 1935 16 = AspisRefine.Pinned.octets [92,187,135,108,108,167,108,76,145,108,83,38,84,251,24,59] := Semantic03Read25Part0
theorem Semantic03Coefficient26 : Semantic03Coefficients ⟨26,by omega⟩ = (word 1809846149 1397291878 1443979843 2128625286 0 0 0 0) := by rfl
theorem Semantic03Read26Part0 : slice proofBytes 1951 16 = AspisRefine.Pinned.octets [133,15,224,107,102,251,72,83,67,98,17,86,134,62,224,126] := by
  rw [← slice_slice proofBytes 1072 1024 879 16 (by omega), segmentRead003]
  simp only [slice, segment003, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic03Word26 : slice proofBytes 1951 16 = AspisRefine.Pinned.octets [133,15,224,107,102,251,72,83,67,98,17,86,134,62,224,126] := Semantic03Read26Part0
theorem Semantic03Coefficient27 : Semantic03Coefficients ⟨27,by omega⟩ = (word 706136675 419275297 1914141339 808888014 0 0 0 0) := by rfl
theorem Semantic03Read27Part0 : slice proofBytes 1967 16 = AspisRefine.Pinned.octets [99,202,22,42,33,162,253,24,155,122,23,114,206,166,54,48] := by
  rw [← slice_slice proofBytes 1072 1024 895 16 (by omega), segmentRead003]
  simp only [slice, segment003, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic03Word27 : slice proofBytes 1967 16 = AspisRefine.Pinned.octets [99,202,22,42,33,162,253,24,155,122,23,114,206,166,54,48] := Semantic03Read27Part0
attribute [local irreducible] proofBytes
theorem Semantic03CompactRead : slice proofBytes 1535 448 = HonestCompactValues.compactValues Semantic03Low := by
  apply eq_from_slices 28 16
  · rw [AspisOneTx.slice_length proofBytes 1535 448 (by rw [proofBytes_length]; omega)]
  · rw [HonestCompactValues.compactValues_length]
  · intro k hk
    interval_cases k
    · rw [slice_slice proofBytes 1535 448 0 16 (by omega),HonestCompactValues.compactValues_slice Semantic03Low ⟨0,by omega⟩,Semantic03Word00,compact_low_coordinates]
      change AspisRefine.Pinned.octets [92,148,16,61,89,174,53,51,194,246,179,47,249,231,69,97] = ExactLeafFieldCodec.encodeQM31 (Semantic03Coefficients ⟨0,by omega⟩).re
      rw [Semantic03Coefficient00,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 1535 448 16 16 (by omega),HonestCompactValues.compactValues_slice Semantic03Low ⟨1,by omega⟩,Semantic03Word01,compact_low_coordinates]
      change AspisRefine.Pinned.octets [212,8,151,26,41,111,205,62,138,14,200,12,54,78,40,127] = ExactLeafFieldCodec.encodeQM31 (Semantic03Coefficients ⟨1,by omega⟩).re
      rw [Semantic03Coefficient01,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 1535 448 32 16 (by omega),HonestCompactValues.compactValues_slice Semantic03Low ⟨2,by omega⟩,Semantic03Word02,compact_low_coordinates]
      change AspisRefine.Pinned.octets [217,34,197,124,0,253,91,74,84,247,173,74,65,226,60,39] = ExactLeafFieldCodec.encodeQM31 (Semantic03Coefficients ⟨2,by omega⟩).re
      rw [Semantic03Coefficient02,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 1535 448 48 16 (by omega),HonestCompactValues.compactValues_slice Semantic03Low ⟨3,by omega⟩,Semantic03Word03,compact_low_coordinates]
      change AspisRefine.Pinned.octets [241,31,43,33,208,197,225,99,125,109,54,105,208,134,44,29] = ExactLeafFieldCodec.encodeQM31 (Semantic03Coefficients ⟨3,by omega⟩).re
      rw [Semantic03Coefficient03,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 1535 448 64 16 (by omega),HonestCompactValues.compactValues_slice Semantic03Low ⟨4,by omega⟩,Semantic03Word04,compact_low_coordinates]
      change AspisRefine.Pinned.octets [148,134,115,75,107,190,54,2,82,72,158,104,199,1,155,37] = ExactLeafFieldCodec.encodeQM31 (Semantic03Coefficients ⟨4,by omega⟩).re
      rw [Semantic03Coefficient04,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 1535 448 80 16 (by omega),HonestCompactValues.compactValues_slice Semantic03Low ⟨5,by omega⟩,Semantic03Word05,compact_low_coordinates]
      change AspisRefine.Pinned.octets [71,209,151,58,237,123,82,123,111,45,44,5,35,179,116,90] = ExactLeafFieldCodec.encodeQM31 (Semantic03Coefficients ⟨5,by omega⟩).re
      rw [Semantic03Coefficient05,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 1535 448 96 16 (by omega),HonestCompactValues.compactValues_slice Semantic03Low ⟨6,by omega⟩,Semantic03Word06,compact_low_coordinates]
      change AspisRefine.Pinned.octets [230,175,222,97,150,232,104,95,20,156,63,93,59,205,229,32] = ExactLeafFieldCodec.encodeQM31 (Semantic03Coefficients ⟨6,by omega⟩).re
      rw [Semantic03Coefficient06,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 1535 448 112 16 (by omega),HonestCompactValues.compactValues_slice Semantic03Low ⟨7,by omega⟩,Semantic03Word07,compact_low_coordinates]
      change AspisRefine.Pinned.octets [174,222,240,37,193,255,90,57,134,161,226,25,10,255,165,119] = ExactLeafFieldCodec.encodeQM31 (Semantic03Coefficients ⟨7,by omega⟩).re
      rw [Semantic03Coefficient07,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 1535 448 128 16 (by omega),HonestCompactValues.compactValues_slice Semantic03Low ⟨8,by omega⟩,Semantic03Word08,compact_low_coordinates]
      change AspisRefine.Pinned.octets [7,160,157,93,81,186,27,124,241,127,77,71,91,140,11,126] = ExactLeafFieldCodec.encodeQM31 (Semantic03Coefficients ⟨8,by omega⟩).re
      rw [Semantic03Coefficient08,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 1535 448 144 16 (by omega),HonestCompactValues.compactValues_slice Semantic03Low ⟨9,by omega⟩,Semantic03Word09,compact_low_coordinates]
      change AspisRefine.Pinned.octets [149,41,203,53,188,137,68,2,16,10,39,116,26,33,252,109] = ExactLeafFieldCodec.encodeQM31 (Semantic03Coefficients ⟨9,by omega⟩).re
      rw [Semantic03Coefficient09,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 1535 448 160 16 (by omega),HonestCompactValues.compactValues_slice Semantic03Low ⟨10,by omega⟩,Semantic03Word10,compact_low_coordinates]
      change AspisRefine.Pinned.octets [247,106,221,44,45,205,37,29,90,242,252,59,209,225,206,53] = ExactLeafFieldCodec.encodeQM31 (Semantic03Coefficients ⟨10,by omega⟩).re
      rw [Semantic03Coefficient10,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 1535 448 176 16 (by omega),HonestCompactValues.compactValues_slice Semantic03Low ⟨11,by omega⟩,Semantic03Word11,compact_low_coordinates]
      change AspisRefine.Pinned.octets [96,144,171,6,137,6,126,119,100,41,194,26,14,49,151,114] = ExactLeafFieldCodec.encodeQM31 (Semantic03Coefficients ⟨11,by omega⟩).re
      rw [Semantic03Coefficient11,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 1535 448 192 16 (by omega),HonestCompactValues.compactValues_slice Semantic03Low ⟨12,by omega⟩,Semantic03Word12,compact_low_coordinates]
      change AspisRefine.Pinned.octets [159,220,101,12,245,205,10,54,136,136,67,107,182,178,81,1] = ExactLeafFieldCodec.encodeQM31 (Semantic03Coefficients ⟨12,by omega⟩).re
      rw [Semantic03Coefficient12,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 1535 448 208 16 (by omega),HonestCompactValues.compactValues_slice Semantic03Low ⟨13,by omega⟩,Semantic03Word13,compact_low_coordinates]
      change AspisRefine.Pinned.octets [51,12,189,84,160,173,223,17,201,109,149,37,76,184,168,24] = ExactLeafFieldCodec.encodeQM31 (Semantic03Coefficients ⟨13,by omega⟩).re
      rw [Semantic03Coefficient13,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 1535 448 224 16 (by omega),HonestCompactValues.compactValues_slice Semantic03Low ⟨14,by omega⟩,Semantic03Word14,compact_low_coordinates]
      change AspisRefine.Pinned.octets [119,34,165,49,223,85,127,68,85,179,91,75,114,58,138,78] = ExactLeafFieldCodec.encodeQM31 (Semantic03Coefficients ⟨14,by omega⟩).re
      rw [Semantic03Coefficient14,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 1535 448 240 16 (by omega),HonestCompactValues.compactValues_slice Semantic03Low ⟨15,by omega⟩,Semantic03Word15,compact_low_coordinates]
      change AspisRefine.Pinned.octets [243,195,178,73,55,149,233,118,32,160,53,38,79,196,189,98] = ExactLeafFieldCodec.encodeQM31 (Semantic03Coefficients ⟨15,by omega⟩).re
      rw [Semantic03Coefficient15,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 1535 448 256 16 (by omega),HonestCompactValues.compactValues_slice Semantic03Low ⟨16,by omega⟩,Semantic03Word16,compact_low_coordinates]
      change AspisRefine.Pinned.octets [185,232,144,98,222,203,96,85,108,187,107,22,205,65,62,2] = ExactLeafFieldCodec.encodeQM31 (Semantic03Coefficients ⟨16,by omega⟩).re
      rw [Semantic03Coefficient16,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 1535 448 272 16 (by omega),HonestCompactValues.compactValues_slice Semantic03Low ⟨17,by omega⟩,Semantic03Word17,compact_low_coordinates]
      change AspisRefine.Pinned.octets [221,106,124,12,87,88,149,83,56,133,101,64,78,169,45,58] = ExactLeafFieldCodec.encodeQM31 (Semantic03Coefficients ⟨17,by omega⟩).re
      rw [Semantic03Coefficient17,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 1535 448 288 16 (by omega),HonestCompactValues.compactValues_slice Semantic03Low ⟨18,by omega⟩,Semantic03Word18,compact_low_coordinates]
      change AspisRefine.Pinned.octets [238,137,101,14,154,211,52,45,210,253,59,71,209,192,97,32] = ExactLeafFieldCodec.encodeQM31 (Semantic03Coefficients ⟨18,by omega⟩).re
      rw [Semantic03Coefficient18,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 1535 448 304 16 (by omega),HonestCompactValues.compactValues_slice Semantic03Low ⟨19,by omega⟩,Semantic03Word19,compact_low_coordinates]
      change AspisRefine.Pinned.octets [76,236,238,37,111,33,212,124,199,223,158,67,200,212,195,13] = ExactLeafFieldCodec.encodeQM31 (Semantic03Coefficients ⟨19,by omega⟩).re
      rw [Semantic03Coefficient19,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 1535 448 320 16 (by omega),HonestCompactValues.compactValues_slice Semantic03Low ⟨20,by omega⟩,Semantic03Word20,compact_low_coordinates]
      change AspisRefine.Pinned.octets [215,148,230,13,124,159,244,59,205,16,41,115,138,215,41,78] = ExactLeafFieldCodec.encodeQM31 (Semantic03Coefficients ⟨20,by omega⟩).re
      rw [Semantic03Coefficient20,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 1535 448 336 16 (by omega),HonestCompactValues.compactValues_slice Semantic03Low ⟨21,by omega⟩,Semantic03Word21,compact_low_coordinates]
      change AspisRefine.Pinned.octets [108,150,236,115,175,9,241,2,49,246,67,44,138,122,26,6] = ExactLeafFieldCodec.encodeQM31 (Semantic03Coefficients ⟨21,by omega⟩).re
      rw [Semantic03Coefficient21,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 1535 448 352 16 (by omega),HonestCompactValues.compactValues_slice Semantic03Low ⟨22,by omega⟩,Semantic03Word22,compact_low_coordinates]
      change AspisRefine.Pinned.octets [139,197,35,9,36,182,254,100,51,114,45,51,186,243,190,69] = ExactLeafFieldCodec.encodeQM31 (Semantic03Coefficients ⟨22,by omega⟩).re
      rw [Semantic03Coefficient22,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 1535 448 368 16 (by omega),HonestCompactValues.compactValues_slice Semantic03Low ⟨23,by omega⟩,Semantic03Word23,compact_low_coordinates]
      change AspisRefine.Pinned.octets [76,67,152,125,79,88,97,44,225,147,105,50,45,190,27,90] = ExactLeafFieldCodec.encodeQM31 (Semantic03Coefficients ⟨23,by omega⟩).re
      rw [Semantic03Coefficient23,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 1535 448 384 16 (by omega),HonestCompactValues.compactValues_slice Semantic03Low ⟨24,by omega⟩,Semantic03Word24,compact_low_coordinates]
      change AspisRefine.Pinned.octets [192,109,93,8,249,11,226,50,186,56,69,21,8,60,221,113] = ExactLeafFieldCodec.encodeQM31 (Semantic03Coefficients ⟨24,by omega⟩).re
      rw [Semantic03Coefficient24,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 1535 448 400 16 (by omega),HonestCompactValues.compactValues_slice Semantic03Low ⟨25,by omega⟩,Semantic03Word25,compact_low_coordinates]
      change AspisRefine.Pinned.octets [92,187,135,108,108,167,108,76,145,108,83,38,84,251,24,59] = ExactLeafFieldCodec.encodeQM31 (Semantic03Coefficients ⟨25,by omega⟩).re
      rw [Semantic03Coefficient25,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 1535 448 416 16 (by omega),HonestCompactValues.compactValues_slice Semantic03Low ⟨26,by omega⟩,Semantic03Word26,compact_low_coordinates]
      change AspisRefine.Pinned.octets [133,15,224,107,102,251,72,83,67,98,17,86,134,62,224,126] = ExactLeafFieldCodec.encodeQM31 (Semantic03Coefficients ⟨26,by omega⟩).re
      rw [Semantic03Coefficient26,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 1535 448 432 16 (by omega),HonestCompactValues.compactValues_slice Semantic03Low ⟨27,by omega⟩,Semantic03Word27,compact_low_coordinates]
      change AspisRefine.Pinned.octets [99,202,22,42,33,162,253,24,155,122,23,114,206,166,54,48] = ExactLeafFieldCodec.encodeQM31 (Semantic03Coefficients ⟨27,by omega⟩).re
      rw [Semantic03Coefficient27,word,encode_qm31_coordinates]
      rfl
theorem Semantic03Physical : sem18Physical = HonestCompactValues.compactValues Semantic03Low :=
  sem18Physical_read.symm.trans Semantic03CompactRead
def Semantic03Payload : SemanticRecordCodec.RowPayload ⟨18,by omega⟩ :=
  ⟨.polynomial Semantic03Low,by change 15 ≤ 18; omega⟩

theorem Semantic03Logical : sem18Logical = SemanticRecordCodec.encode Semantic03Payload := by
  rw [sem18Logical,Semantic03Physical,HonestCompactValues.compactValues_expand]
  change HonestCompactRows.header 18 ++ FixedWidthDecoder.encode SemanticCoefficientCodec.encodeLow Semantic03Low =
    RecordFrameCodec.frame 2 (SemanticCoefficientCodec.encodeCoefficients Semantic03Low)
  rw [RecordFrameCodec.frame,SemanticCoefficientCodec.encodeCoefficients_length]
  rfl

theorem Semantic03PolynomialModel : SemanticCoefficientCodec.polynomial Semantic03Low =
    OpeningPolynomialView.polynomial Semantic03Coefficients := by rfl

theorem Semantic03Decode : SemanticRecordCodec.decode ⟨18,by omega⟩ (rowBytes pinnedParsed 18) =
    some Semantic03Payload := by
  rw [rowBytes,ite_eq_left (by omega : (18:Nat)<27),pinned_semantic_rows]
  change SemanticRecordCodec.decode ⟨18,by omega⟩ sem18Logical = _
  rw [Semantic03Logical]
  exact SemanticRecordCodec.decode_encode Semantic03Payload
#print axioms Semantic03CompactRead
#print axioms Semantic03Logical
#print axioms Semantic03Decode
end AspisRefine.PinnedArithmetic
