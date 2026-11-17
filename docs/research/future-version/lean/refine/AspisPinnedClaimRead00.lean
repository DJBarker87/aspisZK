import AspisPinnedArithmeticGammaSum0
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
def GammaSum0Low : Fin 29 → SemanticCoefficientCodec.LowWide := fun i => ⟨GammaSum0Coefficients i,by fin_cases i <;> rfl⟩
theorem GammaSum0Coefficient00 : GammaSum0Coefficients ⟨0,by omega⟩ = (word 547196836 1434886937 1357199167 627796895 0 0 0 0) := by rfl
theorem GammaSum0Read00Part0 : slice proofBytes 4706 16 = AspisRefine.Pinned.octets [164,143,157,32,25,163,134,85,63,55,229,80,159,107,107,37] := by
  rw [← slice_slice proofBytes 4144 1024 562 16 (by omega), segmentRead006]
  simp only [slice, segment006, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem GammaSum0Word00 : slice proofBytes 4706 16 = AspisRefine.Pinned.octets [164,143,157,32,25,163,134,85,63,55,229,80,159,107,107,37] := by
  rw [GammaSum0Read00Part0]
  all_goals rfl
theorem GammaSum0Coefficient01 : GammaSum0Coefficients ⟨1,by omega⟩ = (word 553864664 1965141462 255984205 355518061 0 0 0 0) := by rfl
theorem GammaSum0Read01Part0 : slice proofBytes 4722 16 = AspisRefine.Pinned.octets [216,77,3,33,214,173,33,117,77,2,66,15,109,198,48,21] := by
  rw [← slice_slice proofBytes 4144 1024 578 16 (by omega), segmentRead006]
  simp only [slice, segment006, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem GammaSum0Word01 : slice proofBytes 4722 16 = AspisRefine.Pinned.octets [216,77,3,33,214,173,33,117,77,2,66,15,109,198,48,21] := by
  rw [GammaSum0Read01Part0]
  all_goals rfl
theorem GammaSum0Coefficient02 : GammaSum0Coefficients ⟨2,by omega⟩ = (word 472556444 1575876712 2144836306 525506356 0 0 0 0) := by rfl
theorem GammaSum0Read02Part0 : slice proofBytes 4738 16 = AspisRefine.Pinned.octets [156,163,42,28,104,248,237,93,210,154,215,127,52,151,82,31] := by
  rw [← slice_slice proofBytes 4144 1024 594 16 (by omega), segmentRead006]
  simp only [slice, segment006, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem GammaSum0Word02 : slice proofBytes 4738 16 = AspisRefine.Pinned.octets [156,163,42,28,104,248,237,93,210,154,215,127,52,151,82,31] := by
  rw [GammaSum0Read02Part0]
  all_goals rfl
theorem GammaSum0Coefficient03 : GammaSum0Coefficients ⟨3,by omega⟩ = (word 1613982567 366832726 2121301842 108977022 0 0 0 0) := by rfl
theorem GammaSum0Read03Part0 : slice proofBytes 4754 16 = AspisRefine.Pinned.octets [103,107,51,96,86,108,221,21,82,127,112,126,126,219,126,6] := by
  rw [← slice_slice proofBytes 4144 1024 610 16 (by omega), segmentRead006]
  simp only [slice, segment006, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem GammaSum0Word03 : slice proofBytes 4754 16 = AspisRefine.Pinned.octets [103,107,51,96,86,108,221,21,82,127,112,126,126,219,126,6] := by
  rw [GammaSum0Read03Part0]
  all_goals rfl
theorem GammaSum0Coefficient04 : GammaSum0Coefficients ⟨4,by omega⟩ = (word 1810978029 512702204 1959898906 574954518 0 0 0 0) := by rfl
theorem GammaSum0Read04Part0 : slice proofBytes 4770 16 = AspisRefine.Pinned.octets [237,84,241,107,252,54,143,30,26,175,209,116,22,28,69,34] := by
  rw [← slice_slice proofBytes 4144 1024 626 16 (by omega), segmentRead006]
  simp only [slice, segment006, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem GammaSum0Word04 : slice proofBytes 4770 16 = AspisRefine.Pinned.octets [237,84,241,107,252,54,143,30,26,175,209,116,22,28,69,34] := by
  rw [GammaSum0Read04Part0]
  all_goals rfl
theorem GammaSum0Coefficient05 : GammaSum0Coefficients ⟨5,by omega⟩ = (word 920517993 5556121 1553393297 1547247936 0 0 0 0) := by rfl
theorem GammaSum0Read05Part0 : slice proofBytes 4786 16 = AspisRefine.Pinned.octets [105,253,221,54,153,199,84,0,145,230,150,92,64,33,57,92] := by
  rw [← slice_slice proofBytes 4144 1024 642 16 (by omega), segmentRead006]
  simp only [slice, segment006, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem GammaSum0Word05 : slice proofBytes 4786 16 = AspisRefine.Pinned.octets [105,253,221,54,153,199,84,0,145,230,150,92,64,33,57,92] := by
  rw [GammaSum0Read05Part0]
  all_goals rfl
theorem GammaSum0Coefficient06 : GammaSum0Coefficients ⟨6,by omega⟩ = (word 753481638 1939730458 38507011 768779889 0 0 0 0) := by rfl
theorem GammaSum0Read06Part0 : slice proofBytes 4802 16 = AspisRefine.Pinned.octets [166,55,233,44,26,240,157,115,3,146,75,2,113,166,210,45] := by
  rw [← slice_slice proofBytes 4144 1024 658 16 (by omega), segmentRead006]
  simp only [slice, segment006, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem GammaSum0Word06 : slice proofBytes 4802 16 = AspisRefine.Pinned.octets [166,55,233,44,26,240,157,115,3,146,75,2,113,166,210,45] := by
  rw [GammaSum0Read06Part0]
  all_goals rfl
theorem GammaSum0Coefficient07 : GammaSum0Coefficients ⟨7,by omega⟩ = (word 521516198 767075941 757923781 983187576 0 0 0 0) := by rfl
theorem GammaSum0Read07Part0 : slice proofBytes 4818 16 = AspisRefine.Pinned.octets [166,180,21,31,101,166,184,45,197,255,44,45,120,64,154,58] := by
  rw [← slice_slice proofBytes 4144 1024 674 16 (by omega), segmentRead006]
  simp only [slice, segment006, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem GammaSum0Word07 : slice proofBytes 4818 16 = AspisRefine.Pinned.octets [166,180,21,31,101,166,184,45,197,255,44,45,120,64,154,58] := by
  rw [GammaSum0Read07Part0]
  all_goals rfl
theorem GammaSum0Coefficient08 : GammaSum0Coefficients ⟨8,by omega⟩ = (word 1883048881 5329262 604411174 235349188 0 0 0 0) := by rfl
theorem GammaSum0Read08Part0 : slice proofBytes 4834 16 = AspisRefine.Pinned.octets [177,11,61,112,110,81,81,0,38,149,6,36,196,36,7,14] := by
  rw [← slice_slice proofBytes 4144 1024 690 16 (by omega), segmentRead006]
  simp only [slice, segment006, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem GammaSum0Word08 : slice proofBytes 4834 16 = AspisRefine.Pinned.octets [177,11,61,112,110,81,81,0,38,149,6,36,196,36,7,14] := by
  rw [GammaSum0Read08Part0]
  all_goals rfl
theorem GammaSum0Coefficient09 : GammaSum0Coefficients ⟨9,by omega⟩ = (word 1153790325 1133190550 733258935 1041626506 0 0 0 0) := by rfl
theorem GammaSum0Read09Part0 : slice proofBytes 4850 16 = AspisRefine.Pinned.octets [117,113,197,68,150,29,139,67,183,164,180,43,138,245,21,62] := by
  rw [← slice_slice proofBytes 4144 1024 706 16 (by omega), segmentRead006]
  simp only [slice, segment006, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem GammaSum0Word09 : slice proofBytes 4850 16 = AspisRefine.Pinned.octets [117,113,197,68,150,29,139,67,183,164,180,43,138,245,21,62] := by
  rw [GammaSum0Read09Part0]
  all_goals rfl
theorem GammaSum0Coefficient10 : GammaSum0Coefficients ⟨10,by omega⟩ = (word 1493680896 1584282736 565389447 1211743258 0 0 0 0) := by rfl
theorem GammaSum0Read10Part0 : slice proofBytes 4866 16 = AspisRefine.Pinned.octets [0,195,7,89,112,60,110,94,135,40,179,33,26,188,57,72] := by
  rw [← slice_slice proofBytes 4144 1024 722 16 (by omega), segmentRead006]
  simp only [slice, segment006, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem GammaSum0Word10 : slice proofBytes 4866 16 = AspisRefine.Pinned.octets [0,195,7,89,112,60,110,94,135,40,179,33,26,188,57,72] := by
  rw [GammaSum0Read10Part0]
  all_goals rfl
theorem GammaSum0Coefficient11 : GammaSum0Coefficients ⟨11,by omega⟩ = (word 277108840 1962536446 1155949280 184445304 0 0 0 0) := by rfl
theorem GammaSum0Read11Part0 : slice proofBytes 4882 16 = AspisRefine.Pinned.octets [104,88,132,16,254,237,249,116,224,98,230,68,120,105,254,10] := by
  rw [← slice_slice proofBytes 4144 1024 738 16 (by omega), segmentRead006]
  simp only [slice, segment006, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem GammaSum0Word11 : slice proofBytes 4882 16 = AspisRefine.Pinned.octets [104,88,132,16,254,237,249,116,224,98,230,68,120,105,254,10] := by
  rw [GammaSum0Read11Part0]
  all_goals rfl
theorem GammaSum0Coefficient12 : GammaSum0Coefficients ⟨12,by omega⟩ = (word 1551862670 1184512664 441038692 1907174009 0 0 0 0) := by rfl
theorem GammaSum0Read12Part0 : slice proofBytes 4898 16 = AspisRefine.Pinned.octets [142,139,127,92,152,58,154,70,100,183,73,26,121,42,173,113] := by
  rw [← slice_slice proofBytes 4144 1024 754 16 (by omega), segmentRead006]
  simp only [slice, segment006, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem GammaSum0Word12 : slice proofBytes 4898 16 = AspisRefine.Pinned.octets [142,139,127,92,152,58,154,70,100,183,73,26,121,42,173,113] := by
  rw [GammaSum0Read12Part0]
  all_goals rfl
theorem GammaSum0Coefficient13 : GammaSum0Coefficients ⟨13,by omega⟩ = (word 1698013225 447534046 2050751474 1811342771 0 0 0 0) := by rfl
theorem GammaSum0Read13Part0 : slice proofBytes 4914 16 = AspisRefine.Pinned.octets [41,160,53,101,222,211,172,26,242,251,59,122,179,229,246,107] := by
  rw [← slice_slice proofBytes 4144 1024 770 16 (by omega), segmentRead006]
  simp only [slice, segment006, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem GammaSum0Word13 : slice proofBytes 4914 16 = AspisRefine.Pinned.octets [41,160,53,101,222,211,172,26,242,251,59,122,179,229,246,107] := by
  rw [GammaSum0Read13Part0]
  all_goals rfl
theorem GammaSum0Coefficient14 : GammaSum0Coefficients ⟨14,by omega⟩ = (word 543087224 1954245425 1629739940 866984216 0 0 0 0) := by rfl
theorem GammaSum0Read14Part0 : slice proofBytes 4930 16 = AspisRefine.Pinned.octets [120,218,94,32,49,107,123,116,164,219,35,97,24,33,173,51] := by
  rw [← slice_slice proofBytes 4144 1024 786 16 (by omega), segmentRead006]
  simp only [slice, segment006, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem GammaSum0Word14 : slice proofBytes 4930 16 = AspisRefine.Pinned.octets [120,218,94,32,49,107,123,116,164,219,35,97,24,33,173,51] := by
  rw [GammaSum0Read14Part0]
  all_goals rfl
theorem GammaSum0Coefficient15 : GammaSum0Coefficients ⟨15,by omega⟩ = (word 780271156 1897715859 1798338315 1519993905 0 0 0 0) := by rfl
theorem GammaSum0Read15Part0 : slice proofBytes 4946 16 = AspisRefine.Pinned.octets [52,254,129,46,147,216,28,113,11,119,48,107,49,68,153,90] := by
  rw [← slice_slice proofBytes 4144 1024 802 16 (by omega), segmentRead006]
  simp only [slice, segment006, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem GammaSum0Word15 : slice proofBytes 4946 16 = AspisRefine.Pinned.octets [52,254,129,46,147,216,28,113,11,119,48,107,49,68,153,90] := by
  rw [GammaSum0Read15Part0]
  all_goals rfl
theorem GammaSum0Coefficient16 : GammaSum0Coefficients ⟨16,by omega⟩ = (word 980122161 1184989019 1862261457 879105712 0 0 0 0) := by rfl
theorem GammaSum0Read16Part0 : slice proofBytes 4962 16 = AspisRefine.Pinned.octets [49,122,107,58,91,127,161,70,209,218,255,110,176,22,102,52] := by
  rw [← slice_slice proofBytes 4144 1024 818 16 (by omega), segmentRead006]
  simp only [slice, segment006, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem GammaSum0Word16 : slice proofBytes 4962 16 = AspisRefine.Pinned.octets [49,122,107,58,91,127,161,70,209,218,255,110,176,22,102,52] := by
  rw [GammaSum0Read16Part0]
  all_goals rfl
theorem GammaSum0Coefficient17 : GammaSum0Coefficients ⟨17,by omega⟩ = (word 1893659109 1799162186 1566713831 2083159483 0 0 0 0) := by rfl
theorem GammaSum0Read17Part0 : slice proofBytes 4978 16 = AspisRefine.Pinned.octets [229,241,222,112,74,9,61,107,231,39,98,93,187,125,42,124] := by
  rw [← slice_slice proofBytes 4144 1024 834 16 (by omega), segmentRead006]
  simp only [slice, segment006, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem GammaSum0Word17 : slice proofBytes 4978 16 = AspisRefine.Pinned.octets [229,241,222,112,74,9,61,107,231,39,98,93,187,125,42,124] := by
  rw [GammaSum0Read17Part0]
  all_goals rfl
theorem GammaSum0Coefficient18 : GammaSum0Coefficients ⟨18,by omega⟩ = (word 757435007 1183553824 1097231850 908375303 0 0 0 0) := by rfl
theorem GammaSum0Read18Part0 : slice proofBytes 4994 16 = AspisRefine.Pinned.octets [127,138,37,45,32,153,139,70,234,109,102,65,7,181,36,54] := by
  rw [← slice_slice proofBytes 4144 1024 850 16 (by omega), segmentRead006]
  simp only [slice, segment006, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem GammaSum0Word18 : slice proofBytes 4994 16 = AspisRefine.Pinned.octets [127,138,37,45,32,153,139,70,234,109,102,65,7,181,36,54] := by
  rw [GammaSum0Read18Part0]
  all_goals rfl
theorem GammaSum0Coefficient19 : GammaSum0Coefficients ⟨19,by omega⟩ = (word 137001964 402694172 1601017790 2046137334 0 0 0 0) := by rfl
theorem GammaSum0Read19Part0 : slice proofBytes 5010 16 = AspisRefine.Pinned.octets [236,123,42,8,28,160,0,24,190,151,109,95,246,147,245,121] := by
  rw [← slice_slice proofBytes 4144 1024 866 16 (by omega), segmentRead006]
  simp only [slice, segment006, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem GammaSum0Word19 : slice proofBytes 5010 16 = AspisRefine.Pinned.octets [236,123,42,8,28,160,0,24,190,151,109,95,246,147,245,121] := by
  rw [GammaSum0Read19Part0]
  all_goals rfl
theorem GammaSum0Coefficient20 : GammaSum0Coefficients ⟨20,by omega⟩ = (word 2024154440 1541739926 1054429501 1073586483 0 0 0 0) := by rfl
theorem GammaSum0Read20Part0 : slice proofBytes 5026 16 = AspisRefine.Pinned.octets [72,37,166,120,150,21,229,91,61,81,217,62,51,161,253,63] := by
  rw [← slice_slice proofBytes 4144 1024 882 16 (by omega), segmentRead006]
  simp only [slice, segment006, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem GammaSum0Word20 : slice proofBytes 5026 16 = AspisRefine.Pinned.octets [72,37,166,120,150,21,229,91,61,81,217,62,51,161,253,63] := by
  rw [GammaSum0Read20Part0]
  all_goals rfl
theorem GammaSum0Coefficient21 : GammaSum0Coefficients ⟨21,by omega⟩ = (word 1950980998 1777445326 49042680 691734477 0 0 0 0) := by rfl
theorem GammaSum0Read21Part0 : slice proofBytes 5042 16 = AspisRefine.Pinned.octets [134,155,73,116,206,169,241,105,248,84,236,2,205,7,59,41] := by
  rw [← slice_slice proofBytes 4144 1024 898 16 (by omega), segmentRead006]
  simp only [slice, segment006, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem GammaSum0Word21 : slice proofBytes 5042 16 = AspisRefine.Pinned.octets [134,155,73,116,206,169,241,105,248,84,236,2,205,7,59,41] := by
  rw [GammaSum0Read21Part0]
  all_goals rfl
theorem GammaSum0Coefficient22 : GammaSum0Coefficients ⟨22,by omega⟩ = (word 1169391929 468312380 1860204119 1921413030 0 0 0 0) := by rfl
theorem GammaSum0Read22Part0 : slice proofBytes 5058 16 = AspisRefine.Pinned.octets [57,129,179,69,60,225,233,27,87,118,224,110,166,111,134,114] := by
  rw [← slice_slice proofBytes 4144 1024 914 16 (by omega), segmentRead006]
  simp only [slice, segment006, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem GammaSum0Word22 : slice proofBytes 5058 16 = AspisRefine.Pinned.octets [57,129,179,69,60,225,233,27,87,118,224,110,166,111,134,114] := by
  rw [GammaSum0Read22Part0]
  all_goals rfl
theorem GammaSum0Coefficient23 : GammaSum0Coefficients ⟨23,by omega⟩ = (word 881059397 1680694993 1121790973 2046641351 0 0 0 0) := by rfl
theorem GammaSum0Read23Part0 : slice proofBytes 5074 16 = AspisRefine.Pinned.octets [69,230,131,52,209,94,45,100,253,43,221,66,199,68,253,121] := by
  rw [← slice_slice proofBytes 4144 1024 930 16 (by omega), segmentRead006]
  simp only [slice, segment006, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem GammaSum0Word23 : slice proofBytes 5074 16 = AspisRefine.Pinned.octets [69,230,131,52,209,94,45,100,253,43,221,66,199,68,253,121] := by
  rw [GammaSum0Read23Part0]
  all_goals rfl
theorem GammaSum0Coefficient24 : GammaSum0Coefficients ⟨24,by omega⟩ = (word 1702394309 1506846410 1187804153 174757213 0 0 0 0) := by rfl
theorem GammaSum0Read24Part0 : slice proofBytes 5090 16 = AspisRefine.Pinned.octets [197,121,120,101,202,166,208,89,249,115,204,70,93,149,106,10] := by
  rw [← slice_slice proofBytes 4144 1024 946 16 (by omega), segmentRead006]
  simp only [slice, segment006, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem GammaSum0Word24 : slice proofBytes 5090 16 = AspisRefine.Pinned.octets [197,121,120,101,202,166,208,89,249,115,204,70,93,149,106,10] := by
  rw [GammaSum0Read24Part0]
  all_goals rfl
theorem GammaSum0Coefficient25 : GammaSum0Coefficients ⟨25,by omega⟩ = (word 1687022145 1424574667 1199287722 21959275 0 0 0 0) := by rfl
theorem GammaSum0Read25Part0 : slice proofBytes 5106 16 = AspisRefine.Pinned.octets [65,234,141,100,203,72,233,84,170,173,123,71,107,18,79,1] := by
  rw [← slice_slice proofBytes 4144 1024 962 16 (by omega), segmentRead006]
  simp only [slice, segment006, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem GammaSum0Word25 : slice proofBytes 5106 16 = AspisRefine.Pinned.octets [65,234,141,100,203,72,233,84,170,173,123,71,107,18,79,1] := by
  rw [GammaSum0Read25Part0]
  all_goals rfl
theorem GammaSum0Coefficient26 : GammaSum0Coefficients ⟨26,by omega⟩ = (word 374701603 1569174101 1755877782 618597165 0 0 0 0) := by rfl
theorem GammaSum0Read26Part0 : slice proofBytes 5122 16 = AspisRefine.Pinned.octets [35,126,85,22,85,178,135,93,150,145,168,104,45,11,223,36] := by
  rw [← slice_slice proofBytes 4144 1024 978 16 (by omega), segmentRead006]
  simp only [slice, segment006, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem GammaSum0Word26 : slice proofBytes 5122 16 = AspisRefine.Pinned.octets [35,126,85,22,85,178,135,93,150,145,168,104,45,11,223,36] := by
  rw [GammaSum0Read26Part0]
  all_goals rfl
theorem GammaSum0Coefficient27 : GammaSum0Coefficients ⟨27,by omega⟩ = (word 1665056724 582802028 1218745382 1192540752 0 0 0 0) := by rfl
theorem GammaSum0Read27Part0 : slice proofBytes 5138 16 = AspisRefine.Pinned.octets [212,191,62,99,108,218,188,34,38,148,164,72,80,186,20,71] := by
  rw [← slice_slice proofBytes 4144 1024 994 16 (by omega), segmentRead006]
  simp only [slice, segment006, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem GammaSum0Word27 : slice proofBytes 5138 16 = AspisRefine.Pinned.octets [212,191,62,99,108,218,188,34,38,148,164,72,80,186,20,71] := by
  rw [GammaSum0Read27Part0]
  all_goals rfl
theorem GammaSum0Coefficient28 : GammaSum0Coefficients ⟨28,by omega⟩ = (word 523150227 1313043928 445447660 831602068 0 0 0 0) := by rfl
theorem GammaSum0Read28Part0 : slice proofBytes 5154 14 = AspisRefine.Pinned.octets [147,163,46,31,216,117,67,78,236,253,140,26,148,61] := by
  rw [← slice_slice proofBytes 4144 1024 1010 14 (by omega), segmentRead006]
  simp only [slice, segment006, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem GammaSum0Read28Part1 : slice proofBytes 5168 2 = AspisRefine.Pinned.octets [145,49] := by
  rw [← slice_slice proofBytes 5168 1024 0 2 (by omega), segmentRead007]
  simp only [slice, segment007, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem GammaSum0Word28 : slice proofBytes 5154 16 = AspisRefine.Pinned.octets [147,163,46,31,216,117,67,78,236,253,140,26,148,61,145,49] := by
  rw [slice_join proofBytes 5154 14 2]
  rw [GammaSum0Read28Part0, GammaSum0Read28Part1]
  all_goals rfl
attribute [local irreducible] proofBytes
theorem GammaSum0CompactRead : slice proofBytes 4706 464 = HonestCompactValues.compactValues GammaSum0Low := by
  apply eq_from_slices 29 16
  · rw [AspisOneTx.slice_length proofBytes 4706 464 (by rw [proofBytes_length]; omega)]
  · rw [HonestCompactValues.compactValues_length]
  · intro k hk
    interval_cases k
    · rw [slice_slice proofBytes 4706 464 0 16 (by omega),HonestCompactValues.compactValues_slice GammaSum0Low ⟨0,by omega⟩,GammaSum0Word00,compact_low_coordinates]
      change AspisRefine.Pinned.octets [164,143,157,32,25,163,134,85,63,55,229,80,159,107,107,37] = ExactLeafFieldCodec.encodeQM31 (GammaSum0Coefficients ⟨0,by omega⟩).re
      rw [GammaSum0Coefficient00,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 4706 464 16 16 (by omega),HonestCompactValues.compactValues_slice GammaSum0Low ⟨1,by omega⟩,GammaSum0Word01,compact_low_coordinates]
      change AspisRefine.Pinned.octets [216,77,3,33,214,173,33,117,77,2,66,15,109,198,48,21] = ExactLeafFieldCodec.encodeQM31 (GammaSum0Coefficients ⟨1,by omega⟩).re
      rw [GammaSum0Coefficient01,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 4706 464 32 16 (by omega),HonestCompactValues.compactValues_slice GammaSum0Low ⟨2,by omega⟩,GammaSum0Word02,compact_low_coordinates]
      change AspisRefine.Pinned.octets [156,163,42,28,104,248,237,93,210,154,215,127,52,151,82,31] = ExactLeafFieldCodec.encodeQM31 (GammaSum0Coefficients ⟨2,by omega⟩).re
      rw [GammaSum0Coefficient02,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 4706 464 48 16 (by omega),HonestCompactValues.compactValues_slice GammaSum0Low ⟨3,by omega⟩,GammaSum0Word03,compact_low_coordinates]
      change AspisRefine.Pinned.octets [103,107,51,96,86,108,221,21,82,127,112,126,126,219,126,6] = ExactLeafFieldCodec.encodeQM31 (GammaSum0Coefficients ⟨3,by omega⟩).re
      rw [GammaSum0Coefficient03,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 4706 464 64 16 (by omega),HonestCompactValues.compactValues_slice GammaSum0Low ⟨4,by omega⟩,GammaSum0Word04,compact_low_coordinates]
      change AspisRefine.Pinned.octets [237,84,241,107,252,54,143,30,26,175,209,116,22,28,69,34] = ExactLeafFieldCodec.encodeQM31 (GammaSum0Coefficients ⟨4,by omega⟩).re
      rw [GammaSum0Coefficient04,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 4706 464 80 16 (by omega),HonestCompactValues.compactValues_slice GammaSum0Low ⟨5,by omega⟩,GammaSum0Word05,compact_low_coordinates]
      change AspisRefine.Pinned.octets [105,253,221,54,153,199,84,0,145,230,150,92,64,33,57,92] = ExactLeafFieldCodec.encodeQM31 (GammaSum0Coefficients ⟨5,by omega⟩).re
      rw [GammaSum0Coefficient05,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 4706 464 96 16 (by omega),HonestCompactValues.compactValues_slice GammaSum0Low ⟨6,by omega⟩,GammaSum0Word06,compact_low_coordinates]
      change AspisRefine.Pinned.octets [166,55,233,44,26,240,157,115,3,146,75,2,113,166,210,45] = ExactLeafFieldCodec.encodeQM31 (GammaSum0Coefficients ⟨6,by omega⟩).re
      rw [GammaSum0Coefficient06,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 4706 464 112 16 (by omega),HonestCompactValues.compactValues_slice GammaSum0Low ⟨7,by omega⟩,GammaSum0Word07,compact_low_coordinates]
      change AspisRefine.Pinned.octets [166,180,21,31,101,166,184,45,197,255,44,45,120,64,154,58] = ExactLeafFieldCodec.encodeQM31 (GammaSum0Coefficients ⟨7,by omega⟩).re
      rw [GammaSum0Coefficient07,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 4706 464 128 16 (by omega),HonestCompactValues.compactValues_slice GammaSum0Low ⟨8,by omega⟩,GammaSum0Word08,compact_low_coordinates]
      change AspisRefine.Pinned.octets [177,11,61,112,110,81,81,0,38,149,6,36,196,36,7,14] = ExactLeafFieldCodec.encodeQM31 (GammaSum0Coefficients ⟨8,by omega⟩).re
      rw [GammaSum0Coefficient08,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 4706 464 144 16 (by omega),HonestCompactValues.compactValues_slice GammaSum0Low ⟨9,by omega⟩,GammaSum0Word09,compact_low_coordinates]
      change AspisRefine.Pinned.octets [117,113,197,68,150,29,139,67,183,164,180,43,138,245,21,62] = ExactLeafFieldCodec.encodeQM31 (GammaSum0Coefficients ⟨9,by omega⟩).re
      rw [GammaSum0Coefficient09,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 4706 464 160 16 (by omega),HonestCompactValues.compactValues_slice GammaSum0Low ⟨10,by omega⟩,GammaSum0Word10,compact_low_coordinates]
      change AspisRefine.Pinned.octets [0,195,7,89,112,60,110,94,135,40,179,33,26,188,57,72] = ExactLeafFieldCodec.encodeQM31 (GammaSum0Coefficients ⟨10,by omega⟩).re
      rw [GammaSum0Coefficient10,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 4706 464 176 16 (by omega),HonestCompactValues.compactValues_slice GammaSum0Low ⟨11,by omega⟩,GammaSum0Word11,compact_low_coordinates]
      change AspisRefine.Pinned.octets [104,88,132,16,254,237,249,116,224,98,230,68,120,105,254,10] = ExactLeafFieldCodec.encodeQM31 (GammaSum0Coefficients ⟨11,by omega⟩).re
      rw [GammaSum0Coefficient11,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 4706 464 192 16 (by omega),HonestCompactValues.compactValues_slice GammaSum0Low ⟨12,by omega⟩,GammaSum0Word12,compact_low_coordinates]
      change AspisRefine.Pinned.octets [142,139,127,92,152,58,154,70,100,183,73,26,121,42,173,113] = ExactLeafFieldCodec.encodeQM31 (GammaSum0Coefficients ⟨12,by omega⟩).re
      rw [GammaSum0Coefficient12,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 4706 464 208 16 (by omega),HonestCompactValues.compactValues_slice GammaSum0Low ⟨13,by omega⟩,GammaSum0Word13,compact_low_coordinates]
      change AspisRefine.Pinned.octets [41,160,53,101,222,211,172,26,242,251,59,122,179,229,246,107] = ExactLeafFieldCodec.encodeQM31 (GammaSum0Coefficients ⟨13,by omega⟩).re
      rw [GammaSum0Coefficient13,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 4706 464 224 16 (by omega),HonestCompactValues.compactValues_slice GammaSum0Low ⟨14,by omega⟩,GammaSum0Word14,compact_low_coordinates]
      change AspisRefine.Pinned.octets [120,218,94,32,49,107,123,116,164,219,35,97,24,33,173,51] = ExactLeafFieldCodec.encodeQM31 (GammaSum0Coefficients ⟨14,by omega⟩).re
      rw [GammaSum0Coefficient14,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 4706 464 240 16 (by omega),HonestCompactValues.compactValues_slice GammaSum0Low ⟨15,by omega⟩,GammaSum0Word15,compact_low_coordinates]
      change AspisRefine.Pinned.octets [52,254,129,46,147,216,28,113,11,119,48,107,49,68,153,90] = ExactLeafFieldCodec.encodeQM31 (GammaSum0Coefficients ⟨15,by omega⟩).re
      rw [GammaSum0Coefficient15,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 4706 464 256 16 (by omega),HonestCompactValues.compactValues_slice GammaSum0Low ⟨16,by omega⟩,GammaSum0Word16,compact_low_coordinates]
      change AspisRefine.Pinned.octets [49,122,107,58,91,127,161,70,209,218,255,110,176,22,102,52] = ExactLeafFieldCodec.encodeQM31 (GammaSum0Coefficients ⟨16,by omega⟩).re
      rw [GammaSum0Coefficient16,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 4706 464 272 16 (by omega),HonestCompactValues.compactValues_slice GammaSum0Low ⟨17,by omega⟩,GammaSum0Word17,compact_low_coordinates]
      change AspisRefine.Pinned.octets [229,241,222,112,74,9,61,107,231,39,98,93,187,125,42,124] = ExactLeafFieldCodec.encodeQM31 (GammaSum0Coefficients ⟨17,by omega⟩).re
      rw [GammaSum0Coefficient17,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 4706 464 288 16 (by omega),HonestCompactValues.compactValues_slice GammaSum0Low ⟨18,by omega⟩,GammaSum0Word18,compact_low_coordinates]
      change AspisRefine.Pinned.octets [127,138,37,45,32,153,139,70,234,109,102,65,7,181,36,54] = ExactLeafFieldCodec.encodeQM31 (GammaSum0Coefficients ⟨18,by omega⟩).re
      rw [GammaSum0Coefficient18,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 4706 464 304 16 (by omega),HonestCompactValues.compactValues_slice GammaSum0Low ⟨19,by omega⟩,GammaSum0Word19,compact_low_coordinates]
      change AspisRefine.Pinned.octets [236,123,42,8,28,160,0,24,190,151,109,95,246,147,245,121] = ExactLeafFieldCodec.encodeQM31 (GammaSum0Coefficients ⟨19,by omega⟩).re
      rw [GammaSum0Coefficient19,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 4706 464 320 16 (by omega),HonestCompactValues.compactValues_slice GammaSum0Low ⟨20,by omega⟩,GammaSum0Word20,compact_low_coordinates]
      change AspisRefine.Pinned.octets [72,37,166,120,150,21,229,91,61,81,217,62,51,161,253,63] = ExactLeafFieldCodec.encodeQM31 (GammaSum0Coefficients ⟨20,by omega⟩).re
      rw [GammaSum0Coefficient20,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 4706 464 336 16 (by omega),HonestCompactValues.compactValues_slice GammaSum0Low ⟨21,by omega⟩,GammaSum0Word21,compact_low_coordinates]
      change AspisRefine.Pinned.octets [134,155,73,116,206,169,241,105,248,84,236,2,205,7,59,41] = ExactLeafFieldCodec.encodeQM31 (GammaSum0Coefficients ⟨21,by omega⟩).re
      rw [GammaSum0Coefficient21,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 4706 464 352 16 (by omega),HonestCompactValues.compactValues_slice GammaSum0Low ⟨22,by omega⟩,GammaSum0Word22,compact_low_coordinates]
      change AspisRefine.Pinned.octets [57,129,179,69,60,225,233,27,87,118,224,110,166,111,134,114] = ExactLeafFieldCodec.encodeQM31 (GammaSum0Coefficients ⟨22,by omega⟩).re
      rw [GammaSum0Coefficient22,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 4706 464 368 16 (by omega),HonestCompactValues.compactValues_slice GammaSum0Low ⟨23,by omega⟩,GammaSum0Word23,compact_low_coordinates]
      change AspisRefine.Pinned.octets [69,230,131,52,209,94,45,100,253,43,221,66,199,68,253,121] = ExactLeafFieldCodec.encodeQM31 (GammaSum0Coefficients ⟨23,by omega⟩).re
      rw [GammaSum0Coefficient23,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 4706 464 384 16 (by omega),HonestCompactValues.compactValues_slice GammaSum0Low ⟨24,by omega⟩,GammaSum0Word24,compact_low_coordinates]
      change AspisRefine.Pinned.octets [197,121,120,101,202,166,208,89,249,115,204,70,93,149,106,10] = ExactLeafFieldCodec.encodeQM31 (GammaSum0Coefficients ⟨24,by omega⟩).re
      rw [GammaSum0Coefficient24,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 4706 464 400 16 (by omega),HonestCompactValues.compactValues_slice GammaSum0Low ⟨25,by omega⟩,GammaSum0Word25,compact_low_coordinates]
      change AspisRefine.Pinned.octets [65,234,141,100,203,72,233,84,170,173,123,71,107,18,79,1] = ExactLeafFieldCodec.encodeQM31 (GammaSum0Coefficients ⟨25,by omega⟩).re
      rw [GammaSum0Coefficient25,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 4706 464 416 16 (by omega),HonestCompactValues.compactValues_slice GammaSum0Low ⟨26,by omega⟩,GammaSum0Word26,compact_low_coordinates]
      change AspisRefine.Pinned.octets [35,126,85,22,85,178,135,93,150,145,168,104,45,11,223,36] = ExactLeafFieldCodec.encodeQM31 (GammaSum0Coefficients ⟨26,by omega⟩).re
      rw [GammaSum0Coefficient26,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 4706 464 432 16 (by omega),HonestCompactValues.compactValues_slice GammaSum0Low ⟨27,by omega⟩,GammaSum0Word27,compact_low_coordinates]
      change AspisRefine.Pinned.octets [212,191,62,99,108,218,188,34,38,148,164,72,80,186,20,71] = ExactLeafFieldCodec.encodeQM31 (GammaSum0Coefficients ⟨27,by omega⟩).re
      rw [GammaSum0Coefficient27,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 4706 464 448 16 (by omega),HonestCompactValues.compactValues_slice GammaSum0Low ⟨28,by omega⟩,GammaSum0Word28,compact_low_coordinates]
      change AspisRefine.Pinned.octets [147,163,46,31,216,117,67,78,236,253,140,26,148,61,145,49] = ExactLeafFieldCodec.encodeQM31 (GammaSum0Coefficients ⟨28,by omega⟩).re
      rw [GammaSum0Coefficient28,word,encode_qm31_coordinates]
      rfl
#print axioms GammaSum0CompactRead
end AspisRefine.PinnedArithmetic
