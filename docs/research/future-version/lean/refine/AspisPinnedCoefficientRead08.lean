import AspisPinnedArithmeticSemantic08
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
def Semantic08Low : SemanticCoefficientCodec.Coefficients := fun i => ⟨Semantic08Coefficients i,by fin_cases i <;> rfl⟩
theorem Semantic08Read00Part0 : slice proofBytes 3800 16 = AspisRefine.Pinned.octets [211,185,192,16,26,20,226,61,5,31,61,9,43,52,181,20] := by
  rw [← slice_slice proofBytes 3120 1024 680 16 (by omega), segmentRead005]
  simp only [slice, segment005, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic08Word00 : slice proofBytes 3800 16 = AspisRefine.Pinned.octets [211,185,192,16,26,20,226,61,5,31,61,9,43,52,181,20] := Semantic08Read00Part0
theorem Semantic08Read01Part0 : slice proofBytes 3816 16 = AspisRefine.Pinned.octets [240,129,106,22,83,71,242,53,125,173,155,77,149,41,220,65] := by
  rw [← slice_slice proofBytes 3120 1024 696 16 (by omega), segmentRead005]
  simp only [slice, segment005, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic08Word01 : slice proofBytes 3816 16 = AspisRefine.Pinned.octets [240,129,106,22,83,71,242,53,125,173,155,77,149,41,220,65] := Semantic08Read01Part0
theorem Semantic08Read02Part0 : slice proofBytes 3832 16 = AspisRefine.Pinned.octets [146,252,226,4,72,12,138,73,193,53,129,112,177,245,222,109] := by
  rw [← slice_slice proofBytes 3120 1024 712 16 (by omega), segmentRead005]
  simp only [slice, segment005, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic08Word02 : slice proofBytes 3832 16 = AspisRefine.Pinned.octets [146,252,226,4,72,12,138,73,193,53,129,112,177,245,222,109] := Semantic08Read02Part0
theorem Semantic08Read03Part0 : slice proofBytes 3848 16 = AspisRefine.Pinned.octets [238,77,188,20,151,51,230,89,207,107,191,66,232,63,81,86] := by
  rw [← slice_slice proofBytes 3120 1024 728 16 (by omega), segmentRead005]
  simp only [slice, segment005, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic08Word03 : slice proofBytes 3848 16 = AspisRefine.Pinned.octets [238,77,188,20,151,51,230,89,207,107,191,66,232,63,81,86] := Semantic08Read03Part0
theorem Semantic08Read04Part0 : slice proofBytes 3864 16 = AspisRefine.Pinned.octets [77,160,29,37,235,42,240,103,129,92,76,106,184,91,19,80] := by
  rw [← slice_slice proofBytes 3120 1024 744 16 (by omega), segmentRead005]
  simp only [slice, segment005, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic08Word04 : slice proofBytes 3864 16 = AspisRefine.Pinned.octets [77,160,29,37,235,42,240,103,129,92,76,106,184,91,19,80] := Semantic08Read04Part0
theorem Semantic08Read05Part0 : slice proofBytes 3880 16 = AspisRefine.Pinned.octets [44,174,250,29,241,104,10,44,210,132,121,13,19,80,189,116] := by
  rw [← slice_slice proofBytes 3120 1024 760 16 (by omega), segmentRead005]
  simp only [slice, segment005, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic08Word05 : slice proofBytes 3880 16 = AspisRefine.Pinned.octets [44,174,250,29,241,104,10,44,210,132,121,13,19,80,189,116] := Semantic08Read05Part0
theorem Semantic08Read06Part0 : slice proofBytes 3896 16 = AspisRefine.Pinned.octets [94,122,229,119,196,95,60,20,162,155,23,65,67,47,149,42] := by
  rw [← slice_slice proofBytes 3120 1024 776 16 (by omega), segmentRead005]
  simp only [slice, segment005, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic08Word06 : slice proofBytes 3896 16 = AspisRefine.Pinned.octets [94,122,229,119,196,95,60,20,162,155,23,65,67,47,149,42] := Semantic08Read06Part0
theorem Semantic08Read07Part0 : slice proofBytes 3912 16 = AspisRefine.Pinned.octets [130,121,78,30,113,218,7,51,106,224,37,113,130,63,137,86] := by
  rw [← slice_slice proofBytes 3120 1024 792 16 (by omega), segmentRead005]
  simp only [slice, segment005, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic08Word07 : slice proofBytes 3912 16 = AspisRefine.Pinned.octets [130,121,78,30,113,218,7,51,106,224,37,113,130,63,137,86] := Semantic08Read07Part0
theorem Semantic08Read08Part0 : slice proofBytes 3928 16 = AspisRefine.Pinned.octets [121,156,81,94,84,0,74,86,250,181,76,40,103,129,253,43] := by
  rw [← slice_slice proofBytes 3120 1024 808 16 (by omega), segmentRead005]
  simp only [slice, segment005, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic08Word08 : slice proofBytes 3928 16 = AspisRefine.Pinned.octets [121,156,81,94,84,0,74,86,250,181,76,40,103,129,253,43] := Semantic08Read08Part0
theorem Semantic08Read09Part0 : slice proofBytes 3944 16 = AspisRefine.Pinned.octets [29,158,23,97,212,160,254,116,114,121,22,83,122,11,95,5] := by
  rw [← slice_slice proofBytes 3120 1024 824 16 (by omega), segmentRead005]
  simp only [slice, segment005, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic08Word09 : slice proofBytes 3944 16 = AspisRefine.Pinned.octets [29,158,23,97,212,160,254,116,114,121,22,83,122,11,95,5] := Semantic08Read09Part0
theorem Semantic08Read10Part0 : slice proofBytes 3960 16 = AspisRefine.Pinned.octets [244,213,82,11,170,23,185,85,99,218,110,89,138,14,33,15] := by
  rw [← slice_slice proofBytes 3120 1024 840 16 (by omega), segmentRead005]
  simp only [slice, segment005, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic08Word10 : slice proofBytes 3960 16 = AspisRefine.Pinned.octets [244,213,82,11,170,23,185,85,99,218,110,89,138,14,33,15] := Semantic08Read10Part0
theorem Semantic08Read11Part0 : slice proofBytes 3976 16 = AspisRefine.Pinned.octets [121,232,4,91,228,7,229,2,85,228,168,80,142,149,174,11] := by
  rw [← slice_slice proofBytes 3120 1024 856 16 (by omega), segmentRead005]
  simp only [slice, segment005, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic08Word11 : slice proofBytes 3976 16 = AspisRefine.Pinned.octets [121,232,4,91,228,7,229,2,85,228,168,80,142,149,174,11] := Semantic08Read11Part0
theorem Semantic08Read12Part0 : slice proofBytes 3992 16 = AspisRefine.Pinned.octets [207,122,40,103,32,24,1,75,252,163,98,10,183,198,176,122] := by
  rw [← slice_slice proofBytes 3120 1024 872 16 (by omega), segmentRead005]
  simp only [slice, segment005, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic08Word12 : slice proofBytes 3992 16 = AspisRefine.Pinned.octets [207,122,40,103,32,24,1,75,252,163,98,10,183,198,176,122] := Semantic08Read12Part0
theorem Semantic08Read13Part0 : slice proofBytes 4008 16 = AspisRefine.Pinned.octets [58,159,107,57,25,176,82,104,206,216,221,42,205,91,78,117] := by
  rw [← slice_slice proofBytes 3120 1024 888 16 (by omega), segmentRead005]
  simp only [slice, segment005, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic08Word13 : slice proofBytes 4008 16 = AspisRefine.Pinned.octets [58,159,107,57,25,176,82,104,206,216,221,42,205,91,78,117] := Semantic08Read13Part0
theorem Semantic08Read14Part0 : slice proofBytes 4024 16 = AspisRefine.Pinned.octets [103,213,149,91,108,194,97,102,119,243,184,57,107,197,67,57] := by
  rw [← slice_slice proofBytes 3120 1024 904 16 (by omega), segmentRead005]
  simp only [slice, segment005, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic08Word14 : slice proofBytes 4024 16 = AspisRefine.Pinned.octets [103,213,149,91,108,194,97,102,119,243,184,57,107,197,67,57] := Semantic08Read14Part0
theorem Semantic08Read15Part0 : slice proofBytes 4040 16 = AspisRefine.Pinned.octets [2,114,43,54,127,233,77,77,104,152,28,95,140,138,121,77] := by
  rw [← slice_slice proofBytes 3120 1024 920 16 (by omega), segmentRead005]
  simp only [slice, segment005, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic08Word15 : slice proofBytes 4040 16 = AspisRefine.Pinned.octets [2,114,43,54,127,233,77,77,104,152,28,95,140,138,121,77] := Semantic08Read15Part0
theorem Semantic08Read16Part0 : slice proofBytes 4056 16 = AspisRefine.Pinned.octets [238,38,17,120,191,33,58,59,165,44,100,61,231,82,135,92] := by
  rw [← slice_slice proofBytes 3120 1024 936 16 (by omega), segmentRead005]
  simp only [slice, segment005, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic08Word16 : slice proofBytes 4056 16 = AspisRefine.Pinned.octets [238,38,17,120,191,33,58,59,165,44,100,61,231,82,135,92] := Semantic08Read16Part0
theorem Semantic08Read17Part0 : slice proofBytes 4072 16 = AspisRefine.Pinned.octets [181,96,190,38,95,20,191,112,52,126,123,43,30,186,28,35] := by
  rw [← slice_slice proofBytes 3120 1024 952 16 (by omega), segmentRead005]
  simp only [slice, segment005, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic08Word17 : slice proofBytes 4072 16 = AspisRefine.Pinned.octets [181,96,190,38,95,20,191,112,52,126,123,43,30,186,28,35] := Semantic08Read17Part0
theorem Semantic08Read18Part0 : slice proofBytes 4088 16 = AspisRefine.Pinned.octets [199,98,70,41,22,183,197,116,15,225,173,54,105,97,68,122] := by
  rw [← slice_slice proofBytes 3120 1024 968 16 (by omega), segmentRead005]
  simp only [slice, segment005, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic08Word18 : slice proofBytes 4088 16 = AspisRefine.Pinned.octets [199,98,70,41,22,183,197,116,15,225,173,54,105,97,68,122] := Semantic08Read18Part0
theorem Semantic08Read19Part0 : slice proofBytes 4104 16 = AspisRefine.Pinned.octets [233,203,111,11,57,160,189,47,147,178,221,39,100,153,242,88] := by
  rw [← slice_slice proofBytes 3120 1024 984 16 (by omega), segmentRead005]
  simp only [slice, segment005, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic08Word19 : slice proofBytes 4104 16 = AspisRefine.Pinned.octets [233,203,111,11,57,160,189,47,147,178,221,39,100,153,242,88] := Semantic08Read19Part0
theorem Semantic08Read20Part0 : slice proofBytes 4120 16 = AspisRefine.Pinned.octets [179,219,87,1,233,17,198,66,253,62,61,41,233,76,81,103] := by
  rw [← slice_slice proofBytes 3120 1024 1000 16 (by omega), segmentRead005]
  simp only [slice, segment005, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic08Word20 : slice proofBytes 4120 16 = AspisRefine.Pinned.octets [179,219,87,1,233,17,198,66,253,62,61,41,233,76,81,103] := Semantic08Read20Part0
theorem Semantic08Read21Part0 : slice proofBytes 4136 8 = AspisRefine.Pinned.octets [10,121,188,47,115,118,140,108] := by
  rw [← slice_slice proofBytes 3120 1024 1016 8 (by omega), segmentRead005]
  simp only [slice, segment005, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic08Read21Part1 : slice proofBytes 4144 8 = AspisRefine.Pinned.octets [228,6,0,88,41,125,58,2] := by
  rw [← slice_slice proofBytes 4144 1024 0 8 (by omega), segmentRead006]
  simp only [slice, segment006, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic08Word21 : slice proofBytes 4136 16 = AspisRefine.Pinned.octets [10,121,188,47,115,118,140,108,228,6,0,88,41,125,58,2] := by
  rw [slice_join proofBytes 4136 8 8]
  rw [Semantic08Read21Part0, Semantic08Read21Part1]
  rfl
theorem Semantic08Read22Part0 : slice proofBytes 4152 16 = AspisRefine.Pinned.octets [230,153,249,118,75,220,169,108,187,22,93,8,127,234,238,21] := by
  rw [← slice_slice proofBytes 4144 1024 8 16 (by omega), segmentRead006]
  simp only [slice, segment006, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic08Word22 : slice proofBytes 4152 16 = AspisRefine.Pinned.octets [230,153,249,118,75,220,169,108,187,22,93,8,127,234,238,21] := Semantic08Read22Part0
theorem Semantic08Read23Part0 : slice proofBytes 4168 16 = AspisRefine.Pinned.octets [96,141,156,123,184,117,44,52,244,229,211,90,101,159,253,51] := by
  rw [← slice_slice proofBytes 4144 1024 24 16 (by omega), segmentRead006]
  simp only [slice, segment006, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic08Word23 : slice proofBytes 4168 16 = AspisRefine.Pinned.octets [96,141,156,123,184,117,44,52,244,229,211,90,101,159,253,51] := Semantic08Read23Part0
theorem Semantic08Read24Part0 : slice proofBytes 4184 16 = AspisRefine.Pinned.octets [156,197,238,22,239,187,1,30,103,117,154,47,160,34,245,16] := by
  rw [← slice_slice proofBytes 4144 1024 40 16 (by omega), segmentRead006]
  simp only [slice, segment006, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic08Word24 : slice proofBytes 4184 16 = AspisRefine.Pinned.octets [156,197,238,22,239,187,1,30,103,117,154,47,160,34,245,16] := Semantic08Read24Part0
theorem Semantic08Read25Part0 : slice proofBytes 4200 16 = AspisRefine.Pinned.octets [30,7,29,50,116,2,116,116,77,46,78,41,112,195,41,60] := by
  rw [← slice_slice proofBytes 4144 1024 56 16 (by omega), segmentRead006]
  simp only [slice, segment006, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic08Word25 : slice proofBytes 4200 16 = AspisRefine.Pinned.octets [30,7,29,50,116,2,116,116,77,46,78,41,112,195,41,60] := Semantic08Read25Part0
theorem Semantic08Read26Part0 : slice proofBytes 4216 16 = AspisRefine.Pinned.octets [34,187,202,98,125,90,189,104,118,255,15,126,18,41,79,110] := by
  rw [← slice_slice proofBytes 4144 1024 72 16 (by omega), segmentRead006]
  simp only [slice, segment006, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic08Word26 : slice proofBytes 4216 16 = AspisRefine.Pinned.octets [34,187,202,98,125,90,189,104,118,255,15,126,18,41,79,110] := Semantic08Read26Part0
theorem Semantic08Read27Part0 : slice proofBytes 4232 16 = AspisRefine.Pinned.octets [246,223,227,61,116,45,159,105,181,193,50,71,227,93,234,119] := by
  rw [← slice_slice proofBytes 4144 1024 88 16 (by omega), segmentRead006]
  simp only [slice, segment006, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic08Word27 : slice proofBytes 4232 16 = AspisRefine.Pinned.octets [246,223,227,61,116,45,159,105,181,193,50,71,227,93,234,119] := Semantic08Read27Part0
attribute [local irreducible] proofBytes
theorem Semantic08CompactRead : slice proofBytes 3800 448 = HonestCompactValues.compactValues Semantic08Low := by
  apply eq_from_slices 28 16
  · rw [AspisOneTx.slice_length proofBytes 3800 448 (by rw [proofBytes_length]; omega)]
  · rw [HonestCompactValues.compactValues_length]
  · intro k hk
    interval_cases k
    · rw [slice_slice proofBytes 3800 448 0 16 (by omega),HonestCompactValues.compactValues_slice Semantic08Low ⟨0,by omega⟩,Semantic08Word00]
      rw [compact_low_coordinates]
      dsimp only [Semantic08Low,Semantic08Coefficients,Matrix.cons_val_zero,Matrix.cons_val_succ,word]
      rw [encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 3800 448 16 16 (by omega),HonestCompactValues.compactValues_slice Semantic08Low ⟨1,by omega⟩,Semantic08Word01]
      rw [compact_low_coordinates]
      dsimp only [Semantic08Low,Semantic08Coefficients,Matrix.cons_val_zero,Matrix.cons_val_succ,word]
      rw [encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 3800 448 32 16 (by omega),HonestCompactValues.compactValues_slice Semantic08Low ⟨2,by omega⟩,Semantic08Word02]
      rw [compact_low_coordinates]
      dsimp only [Semantic08Low,Semantic08Coefficients,Matrix.cons_val_zero,Matrix.cons_val_succ,word]
      rw [encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 3800 448 48 16 (by omega),HonestCompactValues.compactValues_slice Semantic08Low ⟨3,by omega⟩,Semantic08Word03]
      rw [compact_low_coordinates]
      dsimp only [Semantic08Low,Semantic08Coefficients,Matrix.cons_val_zero,Matrix.cons_val_succ,word]
      rw [encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 3800 448 64 16 (by omega),HonestCompactValues.compactValues_slice Semantic08Low ⟨4,by omega⟩,Semantic08Word04]
      rw [compact_low_coordinates]
      dsimp only [Semantic08Low,Semantic08Coefficients,Matrix.cons_val_zero,Matrix.cons_val_succ,word]
      rw [encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 3800 448 80 16 (by omega),HonestCompactValues.compactValues_slice Semantic08Low ⟨5,by omega⟩,Semantic08Word05]
      rw [compact_low_coordinates]
      dsimp only [Semantic08Low,Semantic08Coefficients,Matrix.cons_val_zero,Matrix.cons_val_succ,word]
      rw [encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 3800 448 96 16 (by omega),HonestCompactValues.compactValues_slice Semantic08Low ⟨6,by omega⟩,Semantic08Word06]
      rw [compact_low_coordinates]
      dsimp only [Semantic08Low,Semantic08Coefficients,Matrix.cons_val_zero,Matrix.cons_val_succ,word]
      rw [encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 3800 448 112 16 (by omega),HonestCompactValues.compactValues_slice Semantic08Low ⟨7,by omega⟩,Semantic08Word07]
      rw [compact_low_coordinates]
      dsimp only [Semantic08Low,Semantic08Coefficients,Matrix.cons_val_zero,Matrix.cons_val_succ,word]
      rw [encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 3800 448 128 16 (by omega),HonestCompactValues.compactValues_slice Semantic08Low ⟨8,by omega⟩,Semantic08Word08]
      rw [compact_low_coordinates]
      dsimp only [Semantic08Low,Semantic08Coefficients,Matrix.cons_val_zero,Matrix.cons_val_succ,word]
      rw [encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 3800 448 144 16 (by omega),HonestCompactValues.compactValues_slice Semantic08Low ⟨9,by omega⟩,Semantic08Word09]
      rw [compact_low_coordinates]
      dsimp only [Semantic08Low,Semantic08Coefficients,Matrix.cons_val_zero,Matrix.cons_val_succ,word]
      rw [encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 3800 448 160 16 (by omega),HonestCompactValues.compactValues_slice Semantic08Low ⟨10,by omega⟩,Semantic08Word10]
      rw [compact_low_coordinates]
      dsimp only [Semantic08Low,Semantic08Coefficients,Matrix.cons_val_zero,Matrix.cons_val_succ,word]
      rw [encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 3800 448 176 16 (by omega),HonestCompactValues.compactValues_slice Semantic08Low ⟨11,by omega⟩,Semantic08Word11]
      rw [compact_low_coordinates]
      dsimp only [Semantic08Low,Semantic08Coefficients,Matrix.cons_val_zero,Matrix.cons_val_succ,word]
      rw [encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 3800 448 192 16 (by omega),HonestCompactValues.compactValues_slice Semantic08Low ⟨12,by omega⟩,Semantic08Word12]
      rw [compact_low_coordinates]
      dsimp only [Semantic08Low,Semantic08Coefficients,Matrix.cons_val_zero,Matrix.cons_val_succ,word]
      rw [encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 3800 448 208 16 (by omega),HonestCompactValues.compactValues_slice Semantic08Low ⟨13,by omega⟩,Semantic08Word13]
      rw [compact_low_coordinates]
      dsimp only [Semantic08Low,Semantic08Coefficients,Matrix.cons_val_zero,Matrix.cons_val_succ,word]
      rw [encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 3800 448 224 16 (by omega),HonestCompactValues.compactValues_slice Semantic08Low ⟨14,by omega⟩,Semantic08Word14]
      rw [compact_low_coordinates]
      dsimp only [Semantic08Low,Semantic08Coefficients,Matrix.cons_val_zero,Matrix.cons_val_succ,word]
      rw [encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 3800 448 240 16 (by omega),HonestCompactValues.compactValues_slice Semantic08Low ⟨15,by omega⟩,Semantic08Word15]
      rw [compact_low_coordinates]
      dsimp only [Semantic08Low,Semantic08Coefficients,Matrix.cons_val_zero,Matrix.cons_val_succ,word]
      rw [encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 3800 448 256 16 (by omega),HonestCompactValues.compactValues_slice Semantic08Low ⟨16,by omega⟩,Semantic08Word16]
      rw [compact_low_coordinates]
      dsimp only [Semantic08Low,Semantic08Coefficients,Matrix.cons_val_zero,Matrix.cons_val_succ,word]
      rw [encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 3800 448 272 16 (by omega),HonestCompactValues.compactValues_slice Semantic08Low ⟨17,by omega⟩,Semantic08Word17]
      rw [compact_low_coordinates]
      dsimp only [Semantic08Low,Semantic08Coefficients,Matrix.cons_val_zero,Matrix.cons_val_succ,word]
      rw [encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 3800 448 288 16 (by omega),HonestCompactValues.compactValues_slice Semantic08Low ⟨18,by omega⟩,Semantic08Word18]
      rw [compact_low_coordinates]
      dsimp only [Semantic08Low,Semantic08Coefficients,Matrix.cons_val_zero,Matrix.cons_val_succ,word]
      rw [encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 3800 448 304 16 (by omega),HonestCompactValues.compactValues_slice Semantic08Low ⟨19,by omega⟩,Semantic08Word19]
      rw [compact_low_coordinates]
      dsimp only [Semantic08Low,Semantic08Coefficients,Matrix.cons_val_zero,Matrix.cons_val_succ,word]
      rw [encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 3800 448 320 16 (by omega),HonestCompactValues.compactValues_slice Semantic08Low ⟨20,by omega⟩,Semantic08Word20]
      rw [compact_low_coordinates]
      dsimp only [Semantic08Low,Semantic08Coefficients,Matrix.cons_val_zero,Matrix.cons_val_succ,word]
      rw [encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 3800 448 336 16 (by omega),HonestCompactValues.compactValues_slice Semantic08Low ⟨21,by omega⟩,Semantic08Word21]
      rw [compact_low_coordinates]
      dsimp only [Semantic08Low,Semantic08Coefficients,Matrix.cons_val_zero,Matrix.cons_val_succ,word]
      rw [encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 3800 448 352 16 (by omega),HonestCompactValues.compactValues_slice Semantic08Low ⟨22,by omega⟩,Semantic08Word22]
      rw [compact_low_coordinates]
      dsimp only [Semantic08Low,Semantic08Coefficients,Matrix.cons_val_zero,Matrix.cons_val_succ,word]
      rw [encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 3800 448 368 16 (by omega),HonestCompactValues.compactValues_slice Semantic08Low ⟨23,by omega⟩,Semantic08Word23]
      rw [compact_low_coordinates]
      dsimp only [Semantic08Low,Semantic08Coefficients,Matrix.cons_val_zero,Matrix.cons_val_succ,word]
      rw [encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 3800 448 384 16 (by omega),HonestCompactValues.compactValues_slice Semantic08Low ⟨24,by omega⟩,Semantic08Word24]
      rw [compact_low_coordinates]
      dsimp only [Semantic08Low,Semantic08Coefficients,Matrix.cons_val_zero,Matrix.cons_val_succ,word]
      rw [encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 3800 448 400 16 (by omega),HonestCompactValues.compactValues_slice Semantic08Low ⟨25,by omega⟩,Semantic08Word25]
      rw [compact_low_coordinates]
      dsimp only [Semantic08Low,Semantic08Coefficients,Matrix.cons_val_zero,Matrix.cons_val_succ,word]
      rw [encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 3800 448 416 16 (by omega),HonestCompactValues.compactValues_slice Semantic08Low ⟨26,by omega⟩,Semantic08Word26]
      rw [compact_low_coordinates]
      dsimp only [Semantic08Low,Semantic08Coefficients,Matrix.cons_val_zero,Matrix.cons_val_succ,word]
      rw [encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 3800 448 432 16 (by omega),HonestCompactValues.compactValues_slice Semantic08Low ⟨27,by omega⟩,Semantic08Word27]
      rw [compact_low_coordinates]
      dsimp only [Semantic08Low,Semantic08Coefficients,Matrix.cons_val_zero,Matrix.cons_val_succ,word]
      rw [encode_qm31_coordinates]
      rfl
theorem Semantic08Physical : sem23Physical = HonestCompactValues.compactValues Semantic08Low :=
  sem23Physical_read.symm.trans Semantic08CompactRead
def Semantic08Payload : SemanticRecordCodec.RowPayload ⟨23,by omega⟩ :=
  ⟨.polynomial Semantic08Low,by change 15 ≤ 23; omega⟩

theorem Semantic08Logical : sem23Logical = SemanticRecordCodec.encode Semantic08Payload := by
  rw [sem23Logical,Semantic08Physical,HonestCompactValues.compactValues_expand]
  change HonestCompactRows.header 23 ++ FixedWidthDecoder.encode SemanticCoefficientCodec.encodeLow Semantic08Low =
    RecordFrameCodec.frame 2 (SemanticCoefficientCodec.encodeCoefficients Semantic08Low)
  rw [RecordFrameCodec.frame,SemanticCoefficientCodec.encodeCoefficients_length]
  rfl

theorem Semantic08PolynomialModel : SemanticCoefficientCodec.polynomial Semantic08Low =
    OpeningPolynomialView.polynomial Semantic08Coefficients := by rfl

theorem Semantic08Decode : SemanticRecordCodec.decode ⟨23,by omega⟩ (rowBytes pinnedParsed 23) =
    some Semantic08Payload := by
  rw [rowBytes,ite_eq_left (by omega : (23:Nat)<27),pinned_semantic_rows]
  change SemanticRecordCodec.decode ⟨23,by omega⟩ sem23Logical = _
  rw [Semantic08Logical]
  exact SemanticRecordCodec.decode_encode Semantic08Payload
#print axioms Semantic08CompactRead
#print axioms Semantic08Logical
#print axioms Semantic08Decode
end AspisRefine.PinnedArithmetic
