import AspisPinnedArithmeticGammaSum2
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
def GammaSum2Low : Fin 29 → SemanticCoefficientCodec.LowWide := fun i => ⟨GammaSum2Coefficients i,by fin_cases i <;> rfl⟩
theorem GammaSum2Coefficient00 : GammaSum2Coefficients ⟨0,by omega⟩ = (word 2101471118 1084132104 1912544231 1532210289 0 0 0 0) := by rfl
theorem GammaSum2Read00Part0 : slice proofBytes 5634 16 = AspisRefine.Pinned.octets [142,231,65,125,8,139,158,64,231,27,255,113,113,172,83,91] := by
  rw [← slice_slice proofBytes 5168 1024 466 16 (by omega), segmentRead007]
  simp only [slice, segment007, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem GammaSum2Word00 : slice proofBytes 5634 16 = AspisRefine.Pinned.octets [142,231,65,125,8,139,158,64,231,27,255,113,113,172,83,91] := by
  rw [GammaSum2Read00Part0]
  all_goals rfl
theorem GammaSum2Coefficient01 : GammaSum2Coefficients ⟨1,by omega⟩ = (word 1758645883 2101851399 1003575906 1982816445 0 0 0 0) := by rfl
theorem GammaSum2Read01Part0 : slice proofBytes 5650 16 = AspisRefine.Pinned.octets [123,206,210,104,7,181,71,125,98,90,209,59,189,96,47,118] := by
  rw [← slice_slice proofBytes 5168 1024 482 16 (by omega), segmentRead007]
  simp only [slice, segment007, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem GammaSum2Word01 : slice proofBytes 5650 16 = AspisRefine.Pinned.octets [123,206,210,104,7,181,71,125,98,90,209,59,189,96,47,118] := by
  rw [GammaSum2Read01Part0]
  all_goals rfl
theorem GammaSum2Coefficient02 : GammaSum2Coefficients ⟨2,by omega⟩ = (word 1251533780 346858670 2123361625 2112542981 0 0 0 0) := by rfl
theorem GammaSum2Read02Part0 : slice proofBytes 5666 16 = AspisRefine.Pinned.octets [212,227,152,74,174,164,172,20,89,237,143,126,5,217,234,125] := by
  rw [← slice_slice proofBytes 5168 1024 498 16 (by omega), segmentRead007]
  simp only [slice, segment007, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem GammaSum2Word02 : slice proofBytes 5666 16 = AspisRefine.Pinned.octets [212,227,152,74,174,164,172,20,89,237,143,126,5,217,234,125] := by
  rw [GammaSum2Read02Part0]
  all_goals rfl
theorem GammaSum2Coefficient03 : GammaSum2Coefficients ⟨3,by omega⟩ = (word 1139374394 773670672 1608776882 197773264 0 0 0 0) := by rfl
theorem GammaSum2Read03Part0 : slice proofBytes 5682 16 = AspisRefine.Pinned.octets [58,121,233,67,16,71,29,46,178,252,227,95,208,199,201,11] := by
  rw [← slice_slice proofBytes 5168 1024 514 16 (by omega), segmentRead007]
  simp only [slice, segment007, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem GammaSum2Word03 : slice proofBytes 5682 16 = AspisRefine.Pinned.octets [58,121,233,67,16,71,29,46,178,252,227,95,208,199,201,11] := by
  rw [GammaSum2Read03Part0]
  all_goals rfl
theorem GammaSum2Coefficient04 : GammaSum2Coefficients ⟨4,by omega⟩ = (word 964787738 1918021524 1115208284 1695434417 0 0 0 0) := by rfl
theorem GammaSum2Read04Part0 : slice proofBytes 5698 16 = AspisRefine.Pinned.octets [26,126,129,57,148,175,82,114,92,186,120,66,177,70,14,101] := by
  rw [← slice_slice proofBytes 5168 1024 530 16 (by omega), segmentRead007]
  simp only [slice, segment007, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem GammaSum2Word04 : slice proofBytes 5698 16 = AspisRefine.Pinned.octets [26,126,129,57,148,175,82,114,92,186,120,66,177,70,14,101] := by
  rw [GammaSum2Read04Part0]
  all_goals rfl
theorem GammaSum2Coefficient05 : GammaSum2Coefficients ⟨5,by omega⟩ = (word 455345343 329806724 1127852191 280512800 0 0 0 0) := by rfl
theorem GammaSum2Read05Part0 : slice proofBytes 5714 16 = AspisRefine.Pinned.octets [191,4,36,27,132,115,168,19,159,168,57,67,32,73,184,16] := by
  rw [← slice_slice proofBytes 5168 1024 546 16 (by omega), segmentRead007]
  simp only [slice, segment007, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem GammaSum2Word05 : slice proofBytes 5714 16 = AspisRefine.Pinned.octets [191,4,36,27,132,115,168,19,159,168,57,67,32,73,184,16] := by
  rw [GammaSum2Read05Part0]
  all_goals rfl
theorem GammaSum2Coefficient06 : GammaSum2Coefficients ⟨6,by omega⟩ = (word 629043514 658188504 1008918201 1434380049 0 0 0 0) := by rfl
theorem GammaSum2Read06Part0 : slice proofBytes 5730 16 = AspisRefine.Pinned.octets [58,113,126,37,216,40,59,39,185,222,34,60,17,231,126,85] := by
  rw [← slice_slice proofBytes 5168 1024 562 16 (by omega), segmentRead007]
  simp only [slice, segment007, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem GammaSum2Word06 : slice proofBytes 5730 16 = AspisRefine.Pinned.octets [58,113,126,37,216,40,59,39,185,222,34,60,17,231,126,85] := by
  rw [GammaSum2Read06Part0]
  all_goals rfl
theorem GammaSum2Coefficient07 : GammaSum2Coefficients ⟨7,by omega⟩ = (word 262126399 188381397 1262802469 2116870547 0 0 0 0) := by rfl
theorem GammaSum2Read07Part0 : slice proofBytes 5746 16 = AspisRefine.Pinned.octets [63,187,159,15,213,120,58,11,37,214,68,75,147,225,44,126] := by
  rw [← slice_slice proofBytes 5168 1024 578 16 (by omega), segmentRead007]
  simp only [slice, segment007, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem GammaSum2Word07 : slice proofBytes 5746 16 = AspisRefine.Pinned.octets [63,187,159,15,213,120,58,11,37,214,68,75,147,225,44,126] := by
  rw [GammaSum2Read07Part0]
  all_goals rfl
theorem GammaSum2Coefficient08 : GammaSum2Coefficients ⟨8,by omega⟩ = (word 1403910873 1177890449 1265424007 1616130070 0 0 0 0) := by rfl
theorem GammaSum2Read08Part0 : slice proofBytes 5762 16 = AspisRefine.Pinned.octets [217,250,173,83,145,46,53,70,135,214,108,75,22,48,84,96] := by
  rw [← slice_slice proofBytes 5168 1024 594 16 (by omega), segmentRead007]
  simp only [slice, segment007, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem GammaSum2Word08 : slice proofBytes 5762 16 = AspisRefine.Pinned.octets [217,250,173,83,145,46,53,70,135,214,108,75,22,48,84,96] := by
  rw [GammaSum2Read08Part0]
  all_goals rfl
theorem GammaSum2Coefficient09 : GammaSum2Coefficients ⟨9,by omega⟩ = (word 1462090427 2044544632 1565658723 117374461 0 0 0 0) := by rfl
theorem GammaSum2Read09Part0 : slice proofBytes 5778 16 = AspisRefine.Pinned.octets [187,186,37,87,120,70,221,121,99,14,82,93,253,253,254,6] := by
  rw [← slice_slice proofBytes 5168 1024 610 16 (by omega), segmentRead007]
  simp only [slice, segment007, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem GammaSum2Word09 : slice proofBytes 5778 16 = AspisRefine.Pinned.octets [187,186,37,87,120,70,221,121,99,14,82,93,253,253,254,6] := by
  rw [GammaSum2Read09Part0]
  all_goals rfl
theorem GammaSum2Coefficient10 : GammaSum2Coefficients ⟨10,by omega⟩ = (word 249141395 862696845 633502889 1271690303 0 0 0 0) := by rfl
theorem GammaSum2Read10Part0 : slice proofBytes 5794 16 = AspisRefine.Pinned.octets [147,152,217,14,141,181,107,51,169,124,194,37,63,116,204,75] := by
  rw [← slice_slice proofBytes 5168 1024 626 16 (by omega), segmentRead007]
  simp only [slice, segment007, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem GammaSum2Word10 : slice proofBytes 5794 16 = AspisRefine.Pinned.octets [147,152,217,14,141,181,107,51,169,124,194,37,63,116,204,75] := by
  rw [GammaSum2Read10Part0]
  all_goals rfl
theorem GammaSum2Coefficient11 : GammaSum2Coefficients ⟨11,by omega⟩ = (word 1228435525 491087960 1129691692 1945387899 0 0 0 0) := by rfl
theorem GammaSum2Read11Part0 : slice proofBytes 5810 16 = AspisRefine.Pinned.octets [69,112,56,73,88,104,69,29,44,186,85,67,123,67,244,115] := by
  rw [← slice_slice proofBytes 5168 1024 642 16 (by omega), segmentRead007]
  simp only [slice, segment007, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem GammaSum2Word11 : slice proofBytes 5810 16 = AspisRefine.Pinned.octets [69,112,56,73,88,104,69,29,44,186,85,67,123,67,244,115] := by
  rw [GammaSum2Read11Part0]
  all_goals rfl
theorem GammaSum2Coefficient12 : GammaSum2Coefficients ⟨12,by omega⟩ = (word 2003288971 995280839 984327907 1695204425 0 0 0 0) := by rfl
theorem GammaSum2Read12Part0 : slice proofBytes 5826 16 = AspisRefine.Pinned.octets [139,195,103,119,199,199,82,59,227,166,171,58,73,196,10,101] := by
  rw [← slice_slice proofBytes 5168 1024 658 16 (by omega), segmentRead007]
  simp only [slice, segment007, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem GammaSum2Word12 : slice proofBytes 5826 16 = AspisRefine.Pinned.octets [139,195,103,119,199,199,82,59,227,166,171,58,73,196,10,101] := by
  rw [GammaSum2Read12Part0]
  all_goals rfl
theorem GammaSum2Coefficient13 : GammaSum2Coefficients ⟨13,by omega⟩ = (word 1310265786 835171586 2038894877 484358033 0 0 0 0) := by rfl
theorem GammaSum2Read13Part0 : slice proofBytes 5842 16 = AspisRefine.Pinned.octets [186,17,25,78,2,181,199,49,29,17,135,121,145,183,222,28] := by
  rw [← slice_slice proofBytes 5168 1024 674 16 (by omega), segmentRead007]
  simp only [slice, segment007, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem GammaSum2Word13 : slice proofBytes 5842 16 = AspisRefine.Pinned.octets [186,17,25,78,2,181,199,49,29,17,135,121,145,183,222,28] := by
  rw [GammaSum2Read13Part0]
  all_goals rfl
theorem GammaSum2Coefficient14 : GammaSum2Coefficients ⟨14,by omega⟩ = (word 639527152 1667563303 824993722 564919442 0 0 0 0) := by rfl
theorem GammaSum2Read14Part0 : slice proofBytes 5858 16 = AspisRefine.Pinned.octets [240,104,30,38,39,255,100,99,186,103,44,49,146,252,171,33] := by
  rw [← slice_slice proofBytes 5168 1024 690 16 (by omega), segmentRead007]
  simp only [slice, segment007, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem GammaSum2Word14 : slice proofBytes 5858 16 = AspisRefine.Pinned.octets [240,104,30,38,39,255,100,99,186,103,44,49,146,252,171,33] := by
  rw [GammaSum2Read14Part0]
  all_goals rfl
theorem GammaSum2Coefficient15 : GammaSum2Coefficients ⟨15,by omega⟩ = (word 1376844396 1852490025 1660334624 903902718 0 0 0 0) := by rfl
theorem GammaSum2Read15Part0 : slice proofBytes 5874 16 = AspisRefine.Pinned.octets [108,250,16,82,41,193,106,110,32,178,246,98,254,117,224,53] := by
  rw [← slice_slice proofBytes 5168 1024 706 16 (by omega), segmentRead007]
  simp only [slice, segment007, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem GammaSum2Word15 : slice proofBytes 5874 16 = AspisRefine.Pinned.octets [108,250,16,82,41,193,106,110,32,178,246,98,254,117,224,53] := by
  rw [GammaSum2Read15Part0]
  all_goals rfl
theorem GammaSum2Coefficient16 : GammaSum2Coefficients ⟨16,by omega⟩ = (word 686228735 312684573 71591858 1138047851 0 0 0 0) := by rfl
theorem GammaSum2Read16Part0 : slice proofBytes 5890 16 = AspisRefine.Pinned.octets [255,4,231,40,29,48,163,18,178,103,68,4,107,59,213,67] := by
  rw [← slice_slice proofBytes 5168 1024 722 16 (by omega), segmentRead007]
  simp only [slice, segment007, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem GammaSum2Word16 : slice proofBytes 5890 16 = AspisRefine.Pinned.octets [255,4,231,40,29,48,163,18,178,103,68,4,107,59,213,67] := by
  rw [GammaSum2Read16Part0]
  all_goals rfl
theorem GammaSum2Coefficient17 : GammaSum2Coefficients ⟨17,by omega⟩ = (word 1399003430 7118575 325965628 1262147245 0 0 0 0) := by rfl
theorem GammaSum2Read17Part0 : slice proofBytes 5906 16 = AspisRefine.Pinned.octets [38,25,99,83,239,158,108,0,60,215,109,19,173,214,58,75] := by
  rw [← slice_slice proofBytes 5168 1024 738 16 (by omega), segmentRead007]
  simp only [slice, segment007, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem GammaSum2Word17 : slice proofBytes 5906 16 = AspisRefine.Pinned.octets [38,25,99,83,239,158,108,0,60,215,109,19,173,214,58,75] := by
  rw [GammaSum2Read17Part0]
  all_goals rfl
theorem GammaSum2Coefficient18 : GammaSum2Coefficients ⟨18,by omega⟩ = (word 29210846 2076042972 1649358258 1198283643 0 0 0 0) := by rfl
theorem GammaSum2Read18Part0 : slice proofBytes 5922 16 = AspisRefine.Pinned.octets [222,184,189,1,220,230,189,123,178,53,79,98,123,91,108,71] := by
  rw [← slice_slice proofBytes 5168 1024 754 16 (by omega), segmentRead007]
  simp only [slice, segment007, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem GammaSum2Word18 : slice proofBytes 5922 16 = AspisRefine.Pinned.octets [222,184,189,1,220,230,189,123,178,53,79,98,123,91,108,71] := by
  rw [GammaSum2Read18Part0]
  all_goals rfl
theorem GammaSum2Coefficient19 : GammaSum2Coefficients ⟨19,by omega⟩ = (word 1076540628 593670126 1408188035 246502029 0 0 0 0) := by rfl
theorem GammaSum2Read19Part0 : slice proofBytes 5938 16 = AspisRefine.Pinned.octets [212,180,42,64,238,175,98,35,131,62,239,83,141,82,177,14] := by
  rw [← slice_slice proofBytes 5168 1024 770 16 (by omega), segmentRead007]
  simp only [slice, segment007, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem GammaSum2Word19 : slice proofBytes 5938 16 = AspisRefine.Pinned.octets [212,180,42,64,238,175,98,35,131,62,239,83,141,82,177,14] := by
  rw [GammaSum2Read19Part0]
  all_goals rfl
theorem GammaSum2Coefficient20 : GammaSum2Coefficients ⟨20,by omega⟩ = (word 1811485580 1585674380 1571999251 1155026254 0 0 0 0) := by rfl
theorem GammaSum2Read20Part0 : slice proofBytes 5954 16 = AspisRefine.Pinned.octets [140,19,249,107,140,120,131,94,19,206,178,93,78,77,216,68] := by
  rw [← slice_slice proofBytes 5168 1024 786 16 (by omega), segmentRead007]
  simp only [slice, segment007, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem GammaSum2Word20 : slice proofBytes 5954 16 = AspisRefine.Pinned.octets [140,19,249,107,140,120,131,94,19,206,178,93,78,77,216,68] := by
  rw [GammaSum2Read20Part0]
  all_goals rfl
theorem GammaSum2Coefficient21 : GammaSum2Coefficients ⟨21,by omega⟩ = (word 2087464159 1882780524 1645911124 994017713 0 0 0 0) := by rfl
theorem GammaSum2Read21Part0 : slice proofBytes 5970 16 = AspisRefine.Pinned.octets [223,44,108,124,108,243,56,112,84,156,26,98,177,129,63,59] := by
  rw [← slice_slice proofBytes 5168 1024 802 16 (by omega), segmentRead007]
  simp only [slice, segment007, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem GammaSum2Word21 : slice proofBytes 5970 16 = AspisRefine.Pinned.octets [223,44,108,124,108,243,56,112,84,156,26,98,177,129,63,59] := by
  rw [GammaSum2Read21Part0]
  all_goals rfl
theorem GammaSum2Coefficient22 : GammaSum2Coefficients ⟨22,by omega⟩ = (word 1451324340 1131642104 1605705539 97048795 0 0 0 0) := by rfl
theorem GammaSum2Read22Part0 : slice proofBytes 5986 16 = AspisRefine.Pinned.octets [180,115,129,86,248,124,115,67,67,31,181,95,219,216,200,5] := by
  rw [← slice_slice proofBytes 5168 1024 818 16 (by omega), segmentRead007]
  simp only [slice, segment007, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem GammaSum2Word22 : slice proofBytes 5986 16 = AspisRefine.Pinned.octets [180,115,129,86,248,124,115,67,67,31,181,95,219,216,200,5] := by
  rw [GammaSum2Read22Part0]
  all_goals rfl
theorem GammaSum2Coefficient23 : GammaSum2Coefficients ⟨23,by omega⟩ = (word 1132344301 1028734743 1829651432 1413292969 0 0 0 0) := by rfl
theorem GammaSum2Read23Part0 : slice proofBytes 6002 16 = AspisRefine.Pinned.octets [237,51,126,67,23,63,81,61,232,67,14,109,169,35,61,84] := by
  rw [← slice_slice proofBytes 5168 1024 834 16 (by omega), segmentRead007]
  simp only [slice, segment007, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem GammaSum2Word23 : slice proofBytes 6002 16 = AspisRefine.Pinned.octets [237,51,126,67,23,63,81,61,232,67,14,109,169,35,61,84] := by
  rw [GammaSum2Read23Part0]
  all_goals rfl
theorem GammaSum2Coefficient24 : GammaSum2Coefficients ⟨24,by omega⟩ = (word 1288022437 671177912 541384783 262302187 0 0 0 0) := by rfl
theorem GammaSum2Read24Part0 : slice proofBytes 6018 16 = AspisRefine.Pinned.octets [165,169,197,76,184,92,1,40,79,224,68,32,235,105,162,15] := by
  rw [← slice_slice proofBytes 5168 1024 850 16 (by omega), segmentRead007]
  simp only [slice, segment007, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem GammaSum2Word24 : slice proofBytes 6018 16 = AspisRefine.Pinned.octets [165,169,197,76,184,92,1,40,79,224,68,32,235,105,162,15] := by
  rw [GammaSum2Read24Part0]
  all_goals rfl
theorem GammaSum2Coefficient25 : GammaSum2Coefficients ⟨25,by omega⟩ = (word 1948257555 496521106 111151358 345232263 0 0 0 0) := by rfl
theorem GammaSum2Read25Part0 : slice proofBytes 6034 16 = AspisRefine.Pinned.octets [19,13,32,116,146,79,152,29,254,8,160,6,135,211,147,20] := by
  rw [← slice_slice proofBytes 5168 1024 866 16 (by omega), segmentRead007]
  simp only [slice, segment007, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem GammaSum2Word25 : slice proofBytes 6034 16 = AspisRefine.Pinned.octets [19,13,32,116,146,79,152,29,254,8,160,6,135,211,147,20] := by
  rw [GammaSum2Read25Part0]
  all_goals rfl
theorem GammaSum2Coefficient26 : GammaSum2Coefficients ⟨26,by omega⟩ = (word 11967370 505202129 495755471 230434949 0 0 0 0) := by rfl
theorem GammaSum2Read26Part0 : slice proofBytes 6050 16 = AspisRefine.Pinned.octets [138,155,182,0,209,197,28,30,207,160,140,29,133,40,188,13] := by
  rw [← slice_slice proofBytes 5168 1024 882 16 (by omega), segmentRead007]
  simp only [slice, segment007, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem GammaSum2Word26 : slice proofBytes 6050 16 = AspisRefine.Pinned.octets [138,155,182,0,209,197,28,30,207,160,140,29,133,40,188,13] := by
  rw [GammaSum2Read26Part0]
  all_goals rfl
theorem GammaSum2Coefficient27 : GammaSum2Coefficients ⟨27,by omega⟩ = (word 437282277 1057115515 558603334 838434959 0 0 0 0) := by rfl
theorem GammaSum2Read27Part0 : slice proofBytes 6066 16 = AspisRefine.Pinned.octets [229,101,16,26,123,77,2,63,70,156,75,33,143,128,249,49] := by
  rw [← slice_slice proofBytes 5168 1024 898 16 (by omega), segmentRead007]
  simp only [slice, segment007, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem GammaSum2Word27 : slice proofBytes 6066 16 = AspisRefine.Pinned.octets [229,101,16,26,123,77,2,63,70,156,75,33,143,128,249,49] := by
  rw [GammaSum2Read27Part0]
  all_goals rfl
theorem GammaSum2Coefficient28 : GammaSum2Coefficients ⟨28,by omega⟩ = (word 690949182 2090933665 2136603653 1503060243 0 0 0 0) := by rfl
theorem GammaSum2Read28Part0 : slice proofBytes 6082 16 = AspisRefine.Pinned.octets [62,12,47,41,161,29,161,124,5,252,89,127,19,225,150,89] := by
  rw [← slice_slice proofBytes 5168 1024 914 16 (by omega), segmentRead007]
  simp only [slice, segment007, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem GammaSum2Word28 : slice proofBytes 6082 16 = AspisRefine.Pinned.octets [62,12,47,41,161,29,161,124,5,252,89,127,19,225,150,89] := by
  rw [GammaSum2Read28Part0]
  all_goals rfl
attribute [local irreducible] proofBytes
theorem GammaSum2CompactRead : slice proofBytes 5634 464 = HonestCompactValues.compactValues GammaSum2Low := by
  apply eq_from_slices 29 16
  · rw [AspisOneTx.slice_length proofBytes 5634 464 (by rw [proofBytes_length]; omega)]
  · rw [HonestCompactValues.compactValues_length]
  · intro k hk
    interval_cases k
    · rw [slice_slice proofBytes 5634 464 0 16 (by omega),HonestCompactValues.compactValues_slice GammaSum2Low ⟨0,by omega⟩,GammaSum2Word00,compact_low_coordinates]
      change AspisRefine.Pinned.octets [142,231,65,125,8,139,158,64,231,27,255,113,113,172,83,91] = ExactLeafFieldCodec.encodeQM31 (GammaSum2Coefficients ⟨0,by omega⟩).re
      rw [GammaSum2Coefficient00,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 5634 464 16 16 (by omega),HonestCompactValues.compactValues_slice GammaSum2Low ⟨1,by omega⟩,GammaSum2Word01,compact_low_coordinates]
      change AspisRefine.Pinned.octets [123,206,210,104,7,181,71,125,98,90,209,59,189,96,47,118] = ExactLeafFieldCodec.encodeQM31 (GammaSum2Coefficients ⟨1,by omega⟩).re
      rw [GammaSum2Coefficient01,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 5634 464 32 16 (by omega),HonestCompactValues.compactValues_slice GammaSum2Low ⟨2,by omega⟩,GammaSum2Word02,compact_low_coordinates]
      change AspisRefine.Pinned.octets [212,227,152,74,174,164,172,20,89,237,143,126,5,217,234,125] = ExactLeafFieldCodec.encodeQM31 (GammaSum2Coefficients ⟨2,by omega⟩).re
      rw [GammaSum2Coefficient02,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 5634 464 48 16 (by omega),HonestCompactValues.compactValues_slice GammaSum2Low ⟨3,by omega⟩,GammaSum2Word03,compact_low_coordinates]
      change AspisRefine.Pinned.octets [58,121,233,67,16,71,29,46,178,252,227,95,208,199,201,11] = ExactLeafFieldCodec.encodeQM31 (GammaSum2Coefficients ⟨3,by omega⟩).re
      rw [GammaSum2Coefficient03,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 5634 464 64 16 (by omega),HonestCompactValues.compactValues_slice GammaSum2Low ⟨4,by omega⟩,GammaSum2Word04,compact_low_coordinates]
      change AspisRefine.Pinned.octets [26,126,129,57,148,175,82,114,92,186,120,66,177,70,14,101] = ExactLeafFieldCodec.encodeQM31 (GammaSum2Coefficients ⟨4,by omega⟩).re
      rw [GammaSum2Coefficient04,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 5634 464 80 16 (by omega),HonestCompactValues.compactValues_slice GammaSum2Low ⟨5,by omega⟩,GammaSum2Word05,compact_low_coordinates]
      change AspisRefine.Pinned.octets [191,4,36,27,132,115,168,19,159,168,57,67,32,73,184,16] = ExactLeafFieldCodec.encodeQM31 (GammaSum2Coefficients ⟨5,by omega⟩).re
      rw [GammaSum2Coefficient05,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 5634 464 96 16 (by omega),HonestCompactValues.compactValues_slice GammaSum2Low ⟨6,by omega⟩,GammaSum2Word06,compact_low_coordinates]
      change AspisRefine.Pinned.octets [58,113,126,37,216,40,59,39,185,222,34,60,17,231,126,85] = ExactLeafFieldCodec.encodeQM31 (GammaSum2Coefficients ⟨6,by omega⟩).re
      rw [GammaSum2Coefficient06,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 5634 464 112 16 (by omega),HonestCompactValues.compactValues_slice GammaSum2Low ⟨7,by omega⟩,GammaSum2Word07,compact_low_coordinates]
      change AspisRefine.Pinned.octets [63,187,159,15,213,120,58,11,37,214,68,75,147,225,44,126] = ExactLeafFieldCodec.encodeQM31 (GammaSum2Coefficients ⟨7,by omega⟩).re
      rw [GammaSum2Coefficient07,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 5634 464 128 16 (by omega),HonestCompactValues.compactValues_slice GammaSum2Low ⟨8,by omega⟩,GammaSum2Word08,compact_low_coordinates]
      change AspisRefine.Pinned.octets [217,250,173,83,145,46,53,70,135,214,108,75,22,48,84,96] = ExactLeafFieldCodec.encodeQM31 (GammaSum2Coefficients ⟨8,by omega⟩).re
      rw [GammaSum2Coefficient08,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 5634 464 144 16 (by omega),HonestCompactValues.compactValues_slice GammaSum2Low ⟨9,by omega⟩,GammaSum2Word09,compact_low_coordinates]
      change AspisRefine.Pinned.octets [187,186,37,87,120,70,221,121,99,14,82,93,253,253,254,6] = ExactLeafFieldCodec.encodeQM31 (GammaSum2Coefficients ⟨9,by omega⟩).re
      rw [GammaSum2Coefficient09,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 5634 464 160 16 (by omega),HonestCompactValues.compactValues_slice GammaSum2Low ⟨10,by omega⟩,GammaSum2Word10,compact_low_coordinates]
      change AspisRefine.Pinned.octets [147,152,217,14,141,181,107,51,169,124,194,37,63,116,204,75] = ExactLeafFieldCodec.encodeQM31 (GammaSum2Coefficients ⟨10,by omega⟩).re
      rw [GammaSum2Coefficient10,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 5634 464 176 16 (by omega),HonestCompactValues.compactValues_slice GammaSum2Low ⟨11,by omega⟩,GammaSum2Word11,compact_low_coordinates]
      change AspisRefine.Pinned.octets [69,112,56,73,88,104,69,29,44,186,85,67,123,67,244,115] = ExactLeafFieldCodec.encodeQM31 (GammaSum2Coefficients ⟨11,by omega⟩).re
      rw [GammaSum2Coefficient11,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 5634 464 192 16 (by omega),HonestCompactValues.compactValues_slice GammaSum2Low ⟨12,by omega⟩,GammaSum2Word12,compact_low_coordinates]
      change AspisRefine.Pinned.octets [139,195,103,119,199,199,82,59,227,166,171,58,73,196,10,101] = ExactLeafFieldCodec.encodeQM31 (GammaSum2Coefficients ⟨12,by omega⟩).re
      rw [GammaSum2Coefficient12,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 5634 464 208 16 (by omega),HonestCompactValues.compactValues_slice GammaSum2Low ⟨13,by omega⟩,GammaSum2Word13,compact_low_coordinates]
      change AspisRefine.Pinned.octets [186,17,25,78,2,181,199,49,29,17,135,121,145,183,222,28] = ExactLeafFieldCodec.encodeQM31 (GammaSum2Coefficients ⟨13,by omega⟩).re
      rw [GammaSum2Coefficient13,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 5634 464 224 16 (by omega),HonestCompactValues.compactValues_slice GammaSum2Low ⟨14,by omega⟩,GammaSum2Word14,compact_low_coordinates]
      change AspisRefine.Pinned.octets [240,104,30,38,39,255,100,99,186,103,44,49,146,252,171,33] = ExactLeafFieldCodec.encodeQM31 (GammaSum2Coefficients ⟨14,by omega⟩).re
      rw [GammaSum2Coefficient14,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 5634 464 240 16 (by omega),HonestCompactValues.compactValues_slice GammaSum2Low ⟨15,by omega⟩,GammaSum2Word15,compact_low_coordinates]
      change AspisRefine.Pinned.octets [108,250,16,82,41,193,106,110,32,178,246,98,254,117,224,53] = ExactLeafFieldCodec.encodeQM31 (GammaSum2Coefficients ⟨15,by omega⟩).re
      rw [GammaSum2Coefficient15,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 5634 464 256 16 (by omega),HonestCompactValues.compactValues_slice GammaSum2Low ⟨16,by omega⟩,GammaSum2Word16,compact_low_coordinates]
      change AspisRefine.Pinned.octets [255,4,231,40,29,48,163,18,178,103,68,4,107,59,213,67] = ExactLeafFieldCodec.encodeQM31 (GammaSum2Coefficients ⟨16,by omega⟩).re
      rw [GammaSum2Coefficient16,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 5634 464 272 16 (by omega),HonestCompactValues.compactValues_slice GammaSum2Low ⟨17,by omega⟩,GammaSum2Word17,compact_low_coordinates]
      change AspisRefine.Pinned.octets [38,25,99,83,239,158,108,0,60,215,109,19,173,214,58,75] = ExactLeafFieldCodec.encodeQM31 (GammaSum2Coefficients ⟨17,by omega⟩).re
      rw [GammaSum2Coefficient17,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 5634 464 288 16 (by omega),HonestCompactValues.compactValues_slice GammaSum2Low ⟨18,by omega⟩,GammaSum2Word18,compact_low_coordinates]
      change AspisRefine.Pinned.octets [222,184,189,1,220,230,189,123,178,53,79,98,123,91,108,71] = ExactLeafFieldCodec.encodeQM31 (GammaSum2Coefficients ⟨18,by omega⟩).re
      rw [GammaSum2Coefficient18,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 5634 464 304 16 (by omega),HonestCompactValues.compactValues_slice GammaSum2Low ⟨19,by omega⟩,GammaSum2Word19,compact_low_coordinates]
      change AspisRefine.Pinned.octets [212,180,42,64,238,175,98,35,131,62,239,83,141,82,177,14] = ExactLeafFieldCodec.encodeQM31 (GammaSum2Coefficients ⟨19,by omega⟩).re
      rw [GammaSum2Coefficient19,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 5634 464 320 16 (by omega),HonestCompactValues.compactValues_slice GammaSum2Low ⟨20,by omega⟩,GammaSum2Word20,compact_low_coordinates]
      change AspisRefine.Pinned.octets [140,19,249,107,140,120,131,94,19,206,178,93,78,77,216,68] = ExactLeafFieldCodec.encodeQM31 (GammaSum2Coefficients ⟨20,by omega⟩).re
      rw [GammaSum2Coefficient20,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 5634 464 336 16 (by omega),HonestCompactValues.compactValues_slice GammaSum2Low ⟨21,by omega⟩,GammaSum2Word21,compact_low_coordinates]
      change AspisRefine.Pinned.octets [223,44,108,124,108,243,56,112,84,156,26,98,177,129,63,59] = ExactLeafFieldCodec.encodeQM31 (GammaSum2Coefficients ⟨21,by omega⟩).re
      rw [GammaSum2Coefficient21,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 5634 464 352 16 (by omega),HonestCompactValues.compactValues_slice GammaSum2Low ⟨22,by omega⟩,GammaSum2Word22,compact_low_coordinates]
      change AspisRefine.Pinned.octets [180,115,129,86,248,124,115,67,67,31,181,95,219,216,200,5] = ExactLeafFieldCodec.encodeQM31 (GammaSum2Coefficients ⟨22,by omega⟩).re
      rw [GammaSum2Coefficient22,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 5634 464 368 16 (by omega),HonestCompactValues.compactValues_slice GammaSum2Low ⟨23,by omega⟩,GammaSum2Word23,compact_low_coordinates]
      change AspisRefine.Pinned.octets [237,51,126,67,23,63,81,61,232,67,14,109,169,35,61,84] = ExactLeafFieldCodec.encodeQM31 (GammaSum2Coefficients ⟨23,by omega⟩).re
      rw [GammaSum2Coefficient23,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 5634 464 384 16 (by omega),HonestCompactValues.compactValues_slice GammaSum2Low ⟨24,by omega⟩,GammaSum2Word24,compact_low_coordinates]
      change AspisRefine.Pinned.octets [165,169,197,76,184,92,1,40,79,224,68,32,235,105,162,15] = ExactLeafFieldCodec.encodeQM31 (GammaSum2Coefficients ⟨24,by omega⟩).re
      rw [GammaSum2Coefficient24,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 5634 464 400 16 (by omega),HonestCompactValues.compactValues_slice GammaSum2Low ⟨25,by omega⟩,GammaSum2Word25,compact_low_coordinates]
      change AspisRefine.Pinned.octets [19,13,32,116,146,79,152,29,254,8,160,6,135,211,147,20] = ExactLeafFieldCodec.encodeQM31 (GammaSum2Coefficients ⟨25,by omega⟩).re
      rw [GammaSum2Coefficient25,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 5634 464 416 16 (by omega),HonestCompactValues.compactValues_slice GammaSum2Low ⟨26,by omega⟩,GammaSum2Word26,compact_low_coordinates]
      change AspisRefine.Pinned.octets [138,155,182,0,209,197,28,30,207,160,140,29,133,40,188,13] = ExactLeafFieldCodec.encodeQM31 (GammaSum2Coefficients ⟨26,by omega⟩).re
      rw [GammaSum2Coefficient26,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 5634 464 432 16 (by omega),HonestCompactValues.compactValues_slice GammaSum2Low ⟨27,by omega⟩,GammaSum2Word27,compact_low_coordinates]
      change AspisRefine.Pinned.octets [229,101,16,26,123,77,2,63,70,156,75,33,143,128,249,49] = ExactLeafFieldCodec.encodeQM31 (GammaSum2Coefficients ⟨27,by omega⟩).re
      rw [GammaSum2Coefficient27,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 5634 464 448 16 (by omega),HonestCompactValues.compactValues_slice GammaSum2Low ⟨28,by omega⟩,GammaSum2Word28,compact_low_coordinates]
      change AspisRefine.Pinned.octets [62,12,47,41,161,29,161,124,5,252,89,127,19,225,150,89] = ExactLeafFieldCodec.encodeQM31 (GammaSum2Coefficients ⟨28,by omega⟩).re
      rw [GammaSum2Coefficient28,word,encode_qm31_coordinates]
      rfl
#print axioms GammaSum2CompactRead
end AspisRefine.PinnedArithmetic
