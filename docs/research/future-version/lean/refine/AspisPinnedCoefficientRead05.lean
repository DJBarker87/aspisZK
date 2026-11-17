import AspisPinnedArithmeticSemantic05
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
def Semantic05Low : SemanticCoefficientCodec.Coefficients := fun i => ⟨Semantic05Coefficients i,by fin_cases i <;> rfl⟩
theorem Semantic05Coefficient00 : Semantic05Coefficients ⟨0,by omega⟩ = (word 1150129705 422688344 1435606827 1731073319 0 0 0 0) := by rfl
theorem Semantic05Read00Part0 : slice proofBytes 2441 16 = AspisRefine.Pinned.octets [41,150,141,68,88,182,49,25,43,159,145,85,39,21,46,103] := by
  rw [← slice_slice proofBytes 2096 1024 345 16 (by omega), segmentRead004]
  simp only [slice, segment004, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic05Word00 : slice proofBytes 2441 16 = AspisRefine.Pinned.octets [41,150,141,68,88,182,49,25,43,159,145,85,39,21,46,103] := Semantic05Read00Part0
theorem Semantic05Coefficient01 : Semantic05Coefficients ⟨1,by omega⟩ = (word 1516049228 1509964646 762684979 996440379 0 0 0 0) := by rfl
theorem Semantic05Read01Part0 : slice proofBytes 2457 16 = AspisRefine.Pinned.octets [76,19,93,90,102,59,0,90,51,166,117,45,59,121,100,59] := by
  rw [← slice_slice proofBytes 2096 1024 361 16 (by omega), segmentRead004]
  simp only [slice, segment004, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic05Word01 : slice proofBytes 2457 16 = AspisRefine.Pinned.octets [76,19,93,90,102,59,0,90,51,166,117,45,59,121,100,59] := Semantic05Read01Part0
theorem Semantic05Coefficient02 : Semantic05Coefficients ⟨2,by omega⟩ = (word 836365668 1861677382 1391553093 1966579410 0 0 0 0) := by rfl
theorem Semantic05Read02Part0 : slice proofBytes 2473 16 = AspisRefine.Pinned.octets [100,237,217,49,70,241,246,110,69,106,241,82,210,158,55,117] := by
  rw [← slice_slice proofBytes 2096 1024 377 16 (by omega), segmentRead004]
  simp only [slice, segment004, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic05Word02 : slice proofBytes 2473 16 = AspisRefine.Pinned.octets [100,237,217,49,70,241,246,110,69,106,241,82,210,158,55,117] := Semantic05Read02Part0
theorem Semantic05Coefficient03 : Semantic05Coefficients ⟨3,by omega⟩ = (word 362503172 928870141 1845170521 1851037312 0 0 0 0) := by rfl
theorem Semantic05Read03Part0 : slice proofBytes 2489 16 = AspisRefine.Pinned.octets [4,92,155,21,253,110,93,55,89,17,251,109,128,150,84,110] := by
  rw [← slice_slice proofBytes 2096 1024 393 16 (by omega), segmentRead004]
  simp only [slice, segment004, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic05Word03 : slice proofBytes 2489 16 = AspisRefine.Pinned.octets [4,92,155,21,253,110,93,55,89,17,251,109,128,150,84,110] := Semantic05Read03Part0
theorem Semantic05Coefficient04 : Semantic05Coefficients ⟨4,by omega⟩ = (word 190589753 2026444312 1976160791 1008945614 0 0 0 0) := by rfl
theorem Semantic05Read04Part0 : slice proofBytes 2505 16 = AspisRefine.Pinned.octets [57,43,92,11,24,22,201,120,23,210,201,117,206,73,35,60] := by
  rw [← slice_slice proofBytes 2096 1024 409 16 (by omega), segmentRead004]
  simp only [slice, segment004, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic05Word04 : slice proofBytes 2505 16 = AspisRefine.Pinned.octets [57,43,92,11,24,22,201,120,23,210,201,117,206,73,35,60] := Semantic05Read04Part0
theorem Semantic05Coefficient05 : Semantic05Coefficients ⟨5,by omega⟩ = (word 1792388858 1863478345 1463401935 766415679 0 0 0 0) := by rfl
theorem Semantic05Read05Part0 : slice proofBytes 2521 16 = AspisRefine.Pinned.octets [250,174,213,106,73,108,18,111,207,189,57,87,63,147,174,45] := by
  rw [← slice_slice proofBytes 2096 1024 425 16 (by omega), segmentRead004]
  simp only [slice, segment004, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic05Word05 : slice proofBytes 2521 16 = AspisRefine.Pinned.octets [250,174,213,106,73,108,18,111,207,189,57,87,63,147,174,45] := Semantic05Read05Part0
theorem Semantic05Coefficient06 : Semantic05Coefficients ⟨6,by omega⟩ = (word 679641430 1074864733 993485513 371890261 0 0 0 0) := by rfl
theorem Semantic05Read06Part0 : slice proofBytes 2537 16 = AspisRefine.Pinned.octets [86,129,130,40,93,34,17,64,201,98,55,59,85,152,42,22] := by
  rw [← slice_slice proofBytes 2096 1024 441 16 (by omega), segmentRead004]
  simp only [slice, segment004, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic05Word06 : slice proofBytes 2537 16 = AspisRefine.Pinned.octets [86,129,130,40,93,34,17,64,201,98,55,59,85,152,42,22] := Semantic05Read06Part0
theorem Semantic05Coefficient07 : Semantic05Coefficients ⟨7,by omega⟩ = (word 182301325 2000829149 197512126 181689095 0 0 0 0) := by rfl
theorem Semantic05Read07Part0 : slice proofBytes 2553 16 = AspisRefine.Pinned.octets [141,178,221,10,221,58,66,119,190,203,197,11,7,91,212,10] := by
  rw [← slice_slice proofBytes 2096 1024 457 16 (by omega), segmentRead004]
  simp only [slice, segment004, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic05Word07 : slice proofBytes 2553 16 = AspisRefine.Pinned.octets [141,178,221,10,221,58,66,119,190,203,197,11,7,91,212,10] := Semantic05Read07Part0
theorem Semantic05Coefficient08 : Semantic05Coefficients ⟨8,by omega⟩ = (word 770404432 869635242 718870198 1272507825 0 0 0 0) := by rfl
theorem Semantic05Read08Part0 : slice proofBytes 2569 16 = AspisRefine.Pinned.octets [80,112,235,45,170,148,213,51,182,22,217,42,177,237,216,75] := by
  rw [← slice_slice proofBytes 2096 1024 473 16 (by omega), segmentRead004]
  simp only [slice, segment004, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic05Word08 : slice proofBytes 2569 16 = AspisRefine.Pinned.octets [80,112,235,45,170,148,213,51,182,22,217,42,177,237,216,75] := Semantic05Read08Part0
theorem Semantic05Coefficient09 : Semantic05Coefficients ⟨9,by omega⟩ = (word 1551838769 1565535422 1338886154 1662701808 0 0 0 0) := by rfl
theorem Semantic05Read09Part0 : slice proofBytes 2585 16 = AspisRefine.Pinned.octets [49,46,127,92,190,44,80,93,10,200,205,79,240,208,26,99] := by
  rw [← slice_slice proofBytes 2096 1024 489 16 (by omega), segmentRead004]
  simp only [slice, segment004, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic05Word09 : slice proofBytes 2585 16 = AspisRefine.Pinned.octets [49,46,127,92,190,44,80,93,10,200,205,79,240,208,26,99] := Semantic05Read09Part0
theorem Semantic05Coefficient10 : Semantic05Coefficients ⟨10,by omega⟩ = (word 1236830234 1108532344 1957168732 492556191 0 0 0 0) := by rfl
theorem Semantic05Read10Part0 : slice proofBytes 2601 16 = AspisRefine.Pinned.octets [26,136,184,73,120,220,18,66,92,6,168,116,159,207,91,29] := by
  rw [← slice_slice proofBytes 2096 1024 505 16 (by omega), segmentRead004]
  simp only [slice, segment004, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic05Word10 : slice proofBytes 2601 16 = AspisRefine.Pinned.octets [26,136,184,73,120,220,18,66,92,6,168,116,159,207,91,29] := Semantic05Read10Part0
theorem Semantic05Coefficient11 : Semantic05Coefficients ⟨11,by omega⟩ = (word 898647770 154163641 1941488179 2108153866 0 0 0 0) := by rfl
theorem Semantic05Read11Part0 : slice proofBytes 2617 16 = AspisRefine.Pinned.octets [218,70,144,53,185,89,48,9,51,194,184,115,10,224,167,125] := by
  rw [← slice_slice proofBytes 2096 1024 521 16 (by omega), segmentRead004]
  simp only [slice, segment004, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic05Word11 : slice proofBytes 2617 16 = AspisRefine.Pinned.octets [218,70,144,53,185,89,48,9,51,194,184,115,10,224,167,125] := Semantic05Read11Part0
theorem Semantic05Coefficient12 : Semantic05Coefficients ⟨12,by omega⟩ = (word 512857307 49993290 1105560529 1059292775 0 0 0 0) := by rfl
theorem Semantic05Read12Part0 : slice proofBytes 2633 16 = AspisRefine.Pinned.octets [219,148,145,30,74,214,250,2,209,131,229,65,103,134,35,63] := by
  rw [← slice_slice proofBytes 2096 1024 537 16 (by omega), segmentRead004]
  simp only [slice, segment004, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic05Word12 : slice proofBytes 2633 16 = AspisRefine.Pinned.octets [219,148,145,30,74,214,250,2,209,131,229,65,103,134,35,63] := Semantic05Read12Part0
theorem Semantic05Coefficient13 : Semantic05Coefficients ⟨13,by omega⟩ = (word 629577782 1011650797 1486958273 302434385 0 0 0 0) := by rfl
theorem Semantic05Read13Part0 : slice proofBytes 2649 16 = AspisRefine.Pinned.octets [54,152,134,37,237,144,76,60,193,46,161,88,81,200,6,18] := by
  rw [← slice_slice proofBytes 2096 1024 553 16 (by omega), segmentRead004]
  simp only [slice, segment004, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic05Word13 : slice proofBytes 2649 16 = AspisRefine.Pinned.octets [54,152,134,37,237,144,76,60,193,46,161,88,81,200,6,18] := Semantic05Read13Part0
theorem Semantic05Coefficient14 : Semantic05Coefficients ⟨14,by omega⟩ = (word 1632174621 56965432 1421684511 2032552766 0 0 0 0) := by rfl
theorem Semantic05Read14Part0 : slice proofBytes 2665 16 = AspisRefine.Pinned.octets [29,2,73,97,56,57,101,3,31,47,189,84,62,75,38,121] := by
  rw [← slice_slice proofBytes 2096 1024 569 16 (by omega), segmentRead004]
  simp only [slice, segment004, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic05Word14 : slice proofBytes 2665 16 = AspisRefine.Pinned.octets [29,2,73,97,56,57,101,3,31,47,189,84,62,75,38,121] := Semantic05Read14Part0
theorem Semantic05Coefficient15 : Semantic05Coefficients ⟨15,by omega⟩ = (word 366626260 292360600 1551052594 264315538 0 0 0 0) := by rfl
theorem Semantic05Read15Part0 : slice proofBytes 2681 16 = AspisRefine.Pinned.octets [212,69,218,21,152,17,109,17,50,47,115,92,146,34,193,15] := by
  rw [← slice_slice proofBytes 2096 1024 585 16 (by omega), segmentRead004]
  simp only [slice, segment004, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic05Word15 : slice proofBytes 2681 16 = AspisRefine.Pinned.octets [212,69,218,21,152,17,109,17,50,47,115,92,146,34,193,15] := Semantic05Read15Part0
theorem Semantic05Coefficient16 : Semantic05Coefficients ⟨16,by omega⟩ = (word 1877155295 138841220 517739387 510007870 0 0 0 0) := by rfl
theorem Semantic05Read16Part0 : slice proofBytes 2697 16 = AspisRefine.Pinned.octets [223,29,227,111,132,140,70,8,123,19,220,30,62,26,102,30] := by
  rw [← slice_slice proofBytes 2096 1024 601 16 (by omega), segmentRead004]
  simp only [slice, segment004, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic05Word16 : slice proofBytes 2697 16 = AspisRefine.Pinned.octets [223,29,227,111,132,140,70,8,123,19,220,30,62,26,102,30] := Semantic05Read16Part0
theorem Semantic05Coefficient17 : Semantic05Coefficients ⟨17,by omega⟩ = (word 1976626020 1426667652 343763314 833321768 0 0 0 0) := by rfl
theorem Semantic05Read17Part0 : slice proofBytes 2713 16 = AspisRefine.Pinned.octets [100,235,208,117,132,56,9,85,114,105,125,20,40,123,171,49] := by
  rw [← slice_slice proofBytes 2096 1024 617 16 (by omega), segmentRead004]
  simp only [slice, segment004, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic05Word17 : slice proofBytes 2713 16 = AspisRefine.Pinned.octets [100,235,208,117,132,56,9,85,114,105,125,20,40,123,171,49] := Semantic05Read17Part0
theorem Semantic05Coefficient18 : Semantic05Coefficients ⟨18,by omega⟩ = (word 1066991473 340849524 664080537 499350146 0 0 0 0) := by rfl
theorem Semantic05Read18Part0 : slice proofBytes 2729 16 = AspisRefine.Pinned.octets [113,255,152,63,116,243,80,20,153,16,149,39,130,122,195,29] := by
  rw [← slice_slice proofBytes 2096 1024 633 16 (by omega), segmentRead004]
  simp only [slice, segment004, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic05Word18 : slice proofBytes 2729 16 = AspisRefine.Pinned.octets [113,255,152,63,116,243,80,20,153,16,149,39,130,122,195,29] := Semantic05Read18Part0
theorem Semantic05Coefficient19 : Semantic05Coefficients ⟨19,by omega⟩ = (word 1082145414 631793012 956325765 1829555995 0 0 0 0) := by rfl
theorem Semantic05Read19Part0 : slice proofBytes 2745 16 = AspisRefine.Pinned.octets [134,58,128,64,116,101,168,37,133,95,0,57,27,207,12,109] := by
  rw [← slice_slice proofBytes 2096 1024 649 16 (by omega), segmentRead004]
  simp only [slice, segment004, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic05Word19 : slice proofBytes 2745 16 = AspisRefine.Pinned.octets [134,58,128,64,116,101,168,37,133,95,0,57,27,207,12,109] := Semantic05Read19Part0
theorem Semantic05Coefficient20 : Semantic05Coefficients ⟨20,by omega⟩ = (word 102421823 1293253536 1246182646 912884502 0 0 0 0) := by rfl
theorem Semantic05Read20Part0 : slice proofBytes 2761 16 = AspisRefine.Pinned.octets [63,213,26,6,160,123,21,77,246,60,71,74,22,131,105,54] := by
  rw [← slice_slice proofBytes 2096 1024 665 16 (by omega), segmentRead004]
  simp only [slice, segment004, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic05Word20 : slice proofBytes 2761 16 = AspisRefine.Pinned.octets [63,213,26,6,160,123,21,77,246,60,71,74,22,131,105,54] := Semantic05Read20Part0
theorem Semantic05Coefficient21 : Semantic05Coefficients ⟨21,by omega⟩ = (word 1903992966 692671239 1479340298 1472812781 0 0 0 0) := by rfl
theorem Semantic05Read21Part0 : slice proofBytes 2777 16 = AspisRefine.Pinned.octets [134,160,124,113,7,83,73,41,10,241,44,88,237,86,201,87] := by
  rw [← slice_slice proofBytes 2096 1024 681 16 (by omega), segmentRead004]
  simp only [slice, segment004, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic05Word21 : slice proofBytes 2777 16 = AspisRefine.Pinned.octets [134,160,124,113,7,83,73,41,10,241,44,88,237,86,201,87] := Semantic05Read21Part0
theorem Semantic05Coefficient22 : Semantic05Coefficients ⟨22,by omega⟩ = (word 1463569799 1977635415 1670193850 1584227714 0 0 0 0) := by rfl
theorem Semantic05Read22Part0 : slice proofBytes 2793 16 = AspisRefine.Pinned.octets [135,77,60,87,87,82,224,117,186,34,141,99,130,101,109,94] := by
  rw [← slice_slice proofBytes 2096 1024 697 16 (by omega), segmentRead004]
  simp only [slice, segment004, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic05Word22 : slice proofBytes 2793 16 = AspisRefine.Pinned.octets [135,77,60,87,87,82,224,117,186,34,141,99,130,101,109,94] := Semantic05Read22Part0
theorem Semantic05Coefficient23 : Semantic05Coefficients ⟨23,by omega⟩ = (word 1503817756 1373295290 39212576 561631953 0 0 0 0) := by rfl
theorem Semantic05Read23Part0 : slice proofBytes 2809 16 = AspisRefine.Pinned.octets [28,112,162,89,186,210,218,81,32,86,86,2,209,210,121,33] := by
  rw [← slice_slice proofBytes 2096 1024 713 16 (by omega), segmentRead004]
  simp only [slice, segment004, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic05Word23 : slice proofBytes 2809 16 = AspisRefine.Pinned.octets [28,112,162,89,186,210,218,81,32,86,86,2,209,210,121,33] := Semantic05Read23Part0
theorem Semantic05Coefficient24 : Semantic05Coefficients ⟨24,by omega⟩ = (word 1109272388 206741735 1843981346 119610519 0 0 0 0) := by rfl
theorem Semantic05Read24Part0 : slice proofBytes 2825 16 = AspisRefine.Pinned.octets [68,39,30,66,231,160,82,12,34,236,232,109,151,28,33,7] := by
  rw [← slice_slice proofBytes 2096 1024 729 16 (by omega), segmentRead004]
  simp only [slice, segment004, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic05Word24 : slice proofBytes 2825 16 = AspisRefine.Pinned.octets [68,39,30,66,231,160,82,12,34,236,232,109,151,28,33,7] := Semantic05Read24Part0
theorem Semantic05Coefficient25 : Semantic05Coefficients ⟨25,by omega⟩ = (word 29314966 1349929851 1184641815 609944675 0 0 0 0) := by rfl
theorem Semantic05Read25Part0 : slice proofBytes 2841 16 = AspisRefine.Pinned.octets [150,79,191,1,123,75,118,80,23,51,156,70,99,4,91,36] := by
  rw [← slice_slice proofBytes 2096 1024 745 16 (by omega), segmentRead004]
  simp only [slice, segment004, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic05Word25 : slice proofBytes 2841 16 = AspisRefine.Pinned.octets [150,79,191,1,123,75,118,80,23,51,156,70,99,4,91,36] := Semantic05Read25Part0
theorem Semantic05Coefficient26 : Semantic05Coefficients ⟨26,by omega⟩ = (word 724701857 663278495 589203447 473291775 0 0 0 0) := by rfl
theorem Semantic05Read26Part0 : slice proofBytes 2857 16 = AspisRefine.Pinned.octets [161,18,50,43,159,211,136,39,247,135,30,35,255,219,53,28] := by
  rw [← slice_slice proofBytes 2096 1024 761 16 (by omega), segmentRead004]
  simp only [slice, segment004, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic05Word26 : slice proofBytes 2857 16 = AspisRefine.Pinned.octets [161,18,50,43,159,211,136,39,247,135,30,35,255,219,53,28] := Semantic05Read26Part0
theorem Semantic05Coefficient27 : Semantic05Coefficients ⟨27,by omega⟩ = (word 46793097 338538807 2004575929 1996895335 0 0 0 0) := by rfl
theorem Semantic05Read27Part0 : slice proofBytes 2873 16 = AspisRefine.Pinned.octets [137,1,202,2,55,177,45,20,185,102,123,119,103,52,6,119] := by
  rw [← slice_slice proofBytes 2096 1024 777 16 (by omega), segmentRead004]
  simp only [slice, segment004, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic05Word27 : slice proofBytes 2873 16 = AspisRefine.Pinned.octets [137,1,202,2,55,177,45,20,185,102,123,119,103,52,6,119] := Semantic05Read27Part0
attribute [local irreducible] proofBytes
theorem Semantic05CompactRead : slice proofBytes 2441 448 = HonestCompactValues.compactValues Semantic05Low := by
  apply eq_from_slices 28 16
  · rw [AspisOneTx.slice_length proofBytes 2441 448 (by rw [proofBytes_length]; omega)]
  · rw [HonestCompactValues.compactValues_length]
  · intro k hk
    interval_cases k
    · rw [slice_slice proofBytes 2441 448 0 16 (by omega),HonestCompactValues.compactValues_slice Semantic05Low ⟨0,by omega⟩,Semantic05Word00,compact_low_coordinates]
      change AspisRefine.Pinned.octets [41,150,141,68,88,182,49,25,43,159,145,85,39,21,46,103] = ExactLeafFieldCodec.encodeQM31 (Semantic05Coefficients ⟨0,by omega⟩).re
      rw [Semantic05Coefficient00,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 2441 448 16 16 (by omega),HonestCompactValues.compactValues_slice Semantic05Low ⟨1,by omega⟩,Semantic05Word01,compact_low_coordinates]
      change AspisRefine.Pinned.octets [76,19,93,90,102,59,0,90,51,166,117,45,59,121,100,59] = ExactLeafFieldCodec.encodeQM31 (Semantic05Coefficients ⟨1,by omega⟩).re
      rw [Semantic05Coefficient01,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 2441 448 32 16 (by omega),HonestCompactValues.compactValues_slice Semantic05Low ⟨2,by omega⟩,Semantic05Word02,compact_low_coordinates]
      change AspisRefine.Pinned.octets [100,237,217,49,70,241,246,110,69,106,241,82,210,158,55,117] = ExactLeafFieldCodec.encodeQM31 (Semantic05Coefficients ⟨2,by omega⟩).re
      rw [Semantic05Coefficient02,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 2441 448 48 16 (by omega),HonestCompactValues.compactValues_slice Semantic05Low ⟨3,by omega⟩,Semantic05Word03,compact_low_coordinates]
      change AspisRefine.Pinned.octets [4,92,155,21,253,110,93,55,89,17,251,109,128,150,84,110] = ExactLeafFieldCodec.encodeQM31 (Semantic05Coefficients ⟨3,by omega⟩).re
      rw [Semantic05Coefficient03,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 2441 448 64 16 (by omega),HonestCompactValues.compactValues_slice Semantic05Low ⟨4,by omega⟩,Semantic05Word04,compact_low_coordinates]
      change AspisRefine.Pinned.octets [57,43,92,11,24,22,201,120,23,210,201,117,206,73,35,60] = ExactLeafFieldCodec.encodeQM31 (Semantic05Coefficients ⟨4,by omega⟩).re
      rw [Semantic05Coefficient04,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 2441 448 80 16 (by omega),HonestCompactValues.compactValues_slice Semantic05Low ⟨5,by omega⟩,Semantic05Word05,compact_low_coordinates]
      change AspisRefine.Pinned.octets [250,174,213,106,73,108,18,111,207,189,57,87,63,147,174,45] = ExactLeafFieldCodec.encodeQM31 (Semantic05Coefficients ⟨5,by omega⟩).re
      rw [Semantic05Coefficient05,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 2441 448 96 16 (by omega),HonestCompactValues.compactValues_slice Semantic05Low ⟨6,by omega⟩,Semantic05Word06,compact_low_coordinates]
      change AspisRefine.Pinned.octets [86,129,130,40,93,34,17,64,201,98,55,59,85,152,42,22] = ExactLeafFieldCodec.encodeQM31 (Semantic05Coefficients ⟨6,by omega⟩).re
      rw [Semantic05Coefficient06,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 2441 448 112 16 (by omega),HonestCompactValues.compactValues_slice Semantic05Low ⟨7,by omega⟩,Semantic05Word07,compact_low_coordinates]
      change AspisRefine.Pinned.octets [141,178,221,10,221,58,66,119,190,203,197,11,7,91,212,10] = ExactLeafFieldCodec.encodeQM31 (Semantic05Coefficients ⟨7,by omega⟩).re
      rw [Semantic05Coefficient07,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 2441 448 128 16 (by omega),HonestCompactValues.compactValues_slice Semantic05Low ⟨8,by omega⟩,Semantic05Word08,compact_low_coordinates]
      change AspisRefine.Pinned.octets [80,112,235,45,170,148,213,51,182,22,217,42,177,237,216,75] = ExactLeafFieldCodec.encodeQM31 (Semantic05Coefficients ⟨8,by omega⟩).re
      rw [Semantic05Coefficient08,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 2441 448 144 16 (by omega),HonestCompactValues.compactValues_slice Semantic05Low ⟨9,by omega⟩,Semantic05Word09,compact_low_coordinates]
      change AspisRefine.Pinned.octets [49,46,127,92,190,44,80,93,10,200,205,79,240,208,26,99] = ExactLeafFieldCodec.encodeQM31 (Semantic05Coefficients ⟨9,by omega⟩).re
      rw [Semantic05Coefficient09,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 2441 448 160 16 (by omega),HonestCompactValues.compactValues_slice Semantic05Low ⟨10,by omega⟩,Semantic05Word10,compact_low_coordinates]
      change AspisRefine.Pinned.octets [26,136,184,73,120,220,18,66,92,6,168,116,159,207,91,29] = ExactLeafFieldCodec.encodeQM31 (Semantic05Coefficients ⟨10,by omega⟩).re
      rw [Semantic05Coefficient10,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 2441 448 176 16 (by omega),HonestCompactValues.compactValues_slice Semantic05Low ⟨11,by omega⟩,Semantic05Word11,compact_low_coordinates]
      change AspisRefine.Pinned.octets [218,70,144,53,185,89,48,9,51,194,184,115,10,224,167,125] = ExactLeafFieldCodec.encodeQM31 (Semantic05Coefficients ⟨11,by omega⟩).re
      rw [Semantic05Coefficient11,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 2441 448 192 16 (by omega),HonestCompactValues.compactValues_slice Semantic05Low ⟨12,by omega⟩,Semantic05Word12,compact_low_coordinates]
      change AspisRefine.Pinned.octets [219,148,145,30,74,214,250,2,209,131,229,65,103,134,35,63] = ExactLeafFieldCodec.encodeQM31 (Semantic05Coefficients ⟨12,by omega⟩).re
      rw [Semantic05Coefficient12,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 2441 448 208 16 (by omega),HonestCompactValues.compactValues_slice Semantic05Low ⟨13,by omega⟩,Semantic05Word13,compact_low_coordinates]
      change AspisRefine.Pinned.octets [54,152,134,37,237,144,76,60,193,46,161,88,81,200,6,18] = ExactLeafFieldCodec.encodeQM31 (Semantic05Coefficients ⟨13,by omega⟩).re
      rw [Semantic05Coefficient13,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 2441 448 224 16 (by omega),HonestCompactValues.compactValues_slice Semantic05Low ⟨14,by omega⟩,Semantic05Word14,compact_low_coordinates]
      change AspisRefine.Pinned.octets [29,2,73,97,56,57,101,3,31,47,189,84,62,75,38,121] = ExactLeafFieldCodec.encodeQM31 (Semantic05Coefficients ⟨14,by omega⟩).re
      rw [Semantic05Coefficient14,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 2441 448 240 16 (by omega),HonestCompactValues.compactValues_slice Semantic05Low ⟨15,by omega⟩,Semantic05Word15,compact_low_coordinates]
      change AspisRefine.Pinned.octets [212,69,218,21,152,17,109,17,50,47,115,92,146,34,193,15] = ExactLeafFieldCodec.encodeQM31 (Semantic05Coefficients ⟨15,by omega⟩).re
      rw [Semantic05Coefficient15,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 2441 448 256 16 (by omega),HonestCompactValues.compactValues_slice Semantic05Low ⟨16,by omega⟩,Semantic05Word16,compact_low_coordinates]
      change AspisRefine.Pinned.octets [223,29,227,111,132,140,70,8,123,19,220,30,62,26,102,30] = ExactLeafFieldCodec.encodeQM31 (Semantic05Coefficients ⟨16,by omega⟩).re
      rw [Semantic05Coefficient16,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 2441 448 272 16 (by omega),HonestCompactValues.compactValues_slice Semantic05Low ⟨17,by omega⟩,Semantic05Word17,compact_low_coordinates]
      change AspisRefine.Pinned.octets [100,235,208,117,132,56,9,85,114,105,125,20,40,123,171,49] = ExactLeafFieldCodec.encodeQM31 (Semantic05Coefficients ⟨17,by omega⟩).re
      rw [Semantic05Coefficient17,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 2441 448 288 16 (by omega),HonestCompactValues.compactValues_slice Semantic05Low ⟨18,by omega⟩,Semantic05Word18,compact_low_coordinates]
      change AspisRefine.Pinned.octets [113,255,152,63,116,243,80,20,153,16,149,39,130,122,195,29] = ExactLeafFieldCodec.encodeQM31 (Semantic05Coefficients ⟨18,by omega⟩).re
      rw [Semantic05Coefficient18,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 2441 448 304 16 (by omega),HonestCompactValues.compactValues_slice Semantic05Low ⟨19,by omega⟩,Semantic05Word19,compact_low_coordinates]
      change AspisRefine.Pinned.octets [134,58,128,64,116,101,168,37,133,95,0,57,27,207,12,109] = ExactLeafFieldCodec.encodeQM31 (Semantic05Coefficients ⟨19,by omega⟩).re
      rw [Semantic05Coefficient19,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 2441 448 320 16 (by omega),HonestCompactValues.compactValues_slice Semantic05Low ⟨20,by omega⟩,Semantic05Word20,compact_low_coordinates]
      change AspisRefine.Pinned.octets [63,213,26,6,160,123,21,77,246,60,71,74,22,131,105,54] = ExactLeafFieldCodec.encodeQM31 (Semantic05Coefficients ⟨20,by omega⟩).re
      rw [Semantic05Coefficient20,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 2441 448 336 16 (by omega),HonestCompactValues.compactValues_slice Semantic05Low ⟨21,by omega⟩,Semantic05Word21,compact_low_coordinates]
      change AspisRefine.Pinned.octets [134,160,124,113,7,83,73,41,10,241,44,88,237,86,201,87] = ExactLeafFieldCodec.encodeQM31 (Semantic05Coefficients ⟨21,by omega⟩).re
      rw [Semantic05Coefficient21,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 2441 448 352 16 (by omega),HonestCompactValues.compactValues_slice Semantic05Low ⟨22,by omega⟩,Semantic05Word22,compact_low_coordinates]
      change AspisRefine.Pinned.octets [135,77,60,87,87,82,224,117,186,34,141,99,130,101,109,94] = ExactLeafFieldCodec.encodeQM31 (Semantic05Coefficients ⟨22,by omega⟩).re
      rw [Semantic05Coefficient22,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 2441 448 368 16 (by omega),HonestCompactValues.compactValues_slice Semantic05Low ⟨23,by omega⟩,Semantic05Word23,compact_low_coordinates]
      change AspisRefine.Pinned.octets [28,112,162,89,186,210,218,81,32,86,86,2,209,210,121,33] = ExactLeafFieldCodec.encodeQM31 (Semantic05Coefficients ⟨23,by omega⟩).re
      rw [Semantic05Coefficient23,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 2441 448 384 16 (by omega),HonestCompactValues.compactValues_slice Semantic05Low ⟨24,by omega⟩,Semantic05Word24,compact_low_coordinates]
      change AspisRefine.Pinned.octets [68,39,30,66,231,160,82,12,34,236,232,109,151,28,33,7] = ExactLeafFieldCodec.encodeQM31 (Semantic05Coefficients ⟨24,by omega⟩).re
      rw [Semantic05Coefficient24,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 2441 448 400 16 (by omega),HonestCompactValues.compactValues_slice Semantic05Low ⟨25,by omega⟩,Semantic05Word25,compact_low_coordinates]
      change AspisRefine.Pinned.octets [150,79,191,1,123,75,118,80,23,51,156,70,99,4,91,36] = ExactLeafFieldCodec.encodeQM31 (Semantic05Coefficients ⟨25,by omega⟩).re
      rw [Semantic05Coefficient25,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 2441 448 416 16 (by omega),HonestCompactValues.compactValues_slice Semantic05Low ⟨26,by omega⟩,Semantic05Word26,compact_low_coordinates]
      change AspisRefine.Pinned.octets [161,18,50,43,159,211,136,39,247,135,30,35,255,219,53,28] = ExactLeafFieldCodec.encodeQM31 (Semantic05Coefficients ⟨26,by omega⟩).re
      rw [Semantic05Coefficient26,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 2441 448 432 16 (by omega),HonestCompactValues.compactValues_slice Semantic05Low ⟨27,by omega⟩,Semantic05Word27,compact_low_coordinates]
      change AspisRefine.Pinned.octets [137,1,202,2,55,177,45,20,185,102,123,119,103,52,6,119] = ExactLeafFieldCodec.encodeQM31 (Semantic05Coefficients ⟨27,by omega⟩).re
      rw [Semantic05Coefficient27,word,encode_qm31_coordinates]
      rfl
theorem Semantic05Physical : sem20Physical = HonestCompactValues.compactValues Semantic05Low :=
  sem20Physical_read.symm.trans Semantic05CompactRead
def Semantic05Payload : SemanticRecordCodec.RowPayload ⟨20,by omega⟩ :=
  ⟨.polynomial Semantic05Low,by change 15 ≤ 20; omega⟩

theorem Semantic05Logical : sem20Logical = SemanticRecordCodec.encode Semantic05Payload := by
  rw [sem20Logical,Semantic05Physical,HonestCompactValues.compactValues_expand]
  change HonestCompactRows.header 20 ++ FixedWidthDecoder.encode SemanticCoefficientCodec.encodeLow Semantic05Low =
    RecordFrameCodec.frame 2 (SemanticCoefficientCodec.encodeCoefficients Semantic05Low)
  rw [RecordFrameCodec.frame,SemanticCoefficientCodec.encodeCoefficients_length]
  rfl

theorem Semantic05PolynomialModel : SemanticCoefficientCodec.polynomial Semantic05Low =
    OpeningPolynomialView.polynomial Semantic05Coefficients := by rfl

theorem Semantic05Decode : SemanticRecordCodec.decode ⟨20,by omega⟩ (rowBytes pinnedParsed 20) =
    some Semantic05Payload := by
  rw [rowBytes,ite_eq_left (by omega : (20:Nat)<27),pinned_semantic_rows]
  change SemanticRecordCodec.decode ⟨20,by omega⟩ sem20Logical = _
  rw [Semantic05Logical]
  exact SemanticRecordCodec.decode_encode Semantic05Payload
#print axioms Semantic05CompactRead
#print axioms Semantic05Logical
#print axioms Semantic05Decode
end AspisRefine.PinnedArithmetic
