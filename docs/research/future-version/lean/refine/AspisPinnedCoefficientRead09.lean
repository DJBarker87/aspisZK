import AspisPinnedArithmeticSemantic09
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
def Semantic09Low : SemanticCoefficientCodec.Coefficients := fun i => ⟨Semantic09Coefficients i,by fin_cases i <;> rfl⟩
theorem Semantic09Coefficient00 : Semantic09Coefficients ⟨0,by omega⟩ = (word 1204971861 619811398 1714985798 791751704 0 0 0 0) := by rfl
theorem Semantic09Read00Part0 : slice proofBytes 4253 16 = AspisRefine.Pinned.octets [85,105,210,71,70,146,241,36,70,155,56,102,24,44,49,47] := by
  rw [← slice_slice proofBytes 4144 1024 109 16 (by omega), segmentRead006]
  simp only [slice, segment006, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic09Word00 : slice proofBytes 4253 16 = AspisRefine.Pinned.octets [85,105,210,71,70,146,241,36,70,155,56,102,24,44,49,47] := Semantic09Read00Part0
theorem Semantic09Coefficient01 : Semantic09Coefficients ⟨1,by omega⟩ = (word 1279433088 2019487548 1331002708 232263788 0 0 0 0) := by rfl
theorem Semantic09Read01Part0 : slice proofBytes 4269 16 = AspisRefine.Pinned.octets [128,153,66,76,60,239,94,120,84,125,85,79,108,16,216,13] := by
  rw [← slice_slice proofBytes 4144 1024 125 16 (by omega), segmentRead006]
  simp only [slice, segment006, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic09Word01 : slice proofBytes 4269 16 = AspisRefine.Pinned.octets [128,153,66,76,60,239,94,120,84,125,85,79,108,16,216,13] := Semantic09Read01Part0
theorem Semantic09Coefficient02 : Semantic09Coefficients ⟨2,by omega⟩ = (word 161451145 1634716265 246764577 1522595687 0 0 0 0) := by rfl
theorem Semantic09Read02Part0 : slice proofBytes 4285 16 = AspisRefine.Pinned.octets [137,140,159,9,105,202,111,97,33,84,181,14,103,247,192,90] := by
  rw [← slice_slice proofBytes 4144 1024 141 16 (by omega), segmentRead006]
  simp only [slice, segment006, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic09Word02 : slice proofBytes 4285 16 = AspisRefine.Pinned.octets [137,140,159,9,105,202,111,97,33,84,181,14,103,247,192,90] := Semantic09Read02Part0
theorem Semantic09Coefficient03 : Semantic09Coefficients ⟨3,by omega⟩ = (word 651079206 1653479438 1512036478 1215448552 0 0 0 0) := by rfl
theorem Semantic09Read03Part0 : slice proofBytes 4301 16 = AspisRefine.Pinned.octets [38,174,206,38,14,24,142,98,126,216,31,90,232,69,114,72] := by
  rw [← slice_slice proofBytes 4144 1024 157 16 (by omega), segmentRead006]
  simp only [slice, segment006, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic09Word03 : slice proofBytes 4301 16 = AspisRefine.Pinned.octets [38,174,206,38,14,24,142,98,126,216,31,90,232,69,114,72] := Semantic09Read03Part0
theorem Semantic09Coefficient04 : Semantic09Coefficients ⟨4,by omega⟩ = (word 1387454838 459938785 1126319639 2127323499 0 0 0 0) := by rfl
theorem Semantic09Read04Part0 : slice proofBytes 4317 16 = AspisRefine.Pinned.octets [118,225,178,82,225,27,106,27,23,70,34,67,107,97,204,126] := by
  rw [← slice_slice proofBytes 4144 1024 173 16 (by omega), segmentRead006]
  simp only [slice, segment006, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic09Word04 : slice proofBytes 4317 16 = AspisRefine.Pinned.octets [118,225,178,82,225,27,106,27,23,70,34,67,107,97,204,126] := Semantic09Read04Part0
theorem Semantic09Coefficient05 : Semantic09Coefficients ⟨5,by omega⟩ = (word 1350785350 1817016191 329544235 540156846 0 0 0 0) := by rfl
theorem Semantic09Read05Part0 : slice proofBytes 4333 16 = AspisRefine.Pinned.octets [70,89,131,80,127,119,77,108,43,114,164,19,174,35,50,32] := by
  rw [← slice_slice proofBytes 4144 1024 189 16 (by omega), segmentRead006]
  simp only [slice, segment006, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic09Word05 : slice proofBytes 4333 16 = AspisRefine.Pinned.octets [70,89,131,80,127,119,77,108,43,114,164,19,174,35,50,32] := Semantic09Read05Part0
theorem Semantic09Coefficient06 : Semantic09Coefficients ⟨6,by omega⟩ = (word 2034136131 714899234 1435285979 1026526817 0 0 0 0) := by rfl
theorem Semantic09Read06Part0 : slice proofBytes 4349 16 = AspisRefine.Pinned.octets [67,116,62,121,34,127,156,42,219,185,140,85,97,142,47,61] := by
  rw [← slice_slice proofBytes 4144 1024 205 16 (by omega), segmentRead006]
  simp only [slice, segment006, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic09Word06 : slice proofBytes 4349 16 = AspisRefine.Pinned.octets [67,116,62,121,34,127,156,42,219,185,140,85,97,142,47,61] := Semantic09Read06Part0
theorem Semantic09Coefficient07 : Semantic09Coefficients ⟨7,by omega⟩ = (word 1154155408 437245531 566648356 1036816860 0 0 0 0) := by rfl
theorem Semantic09Read07Part0 : slice proofBytes 4365 16 = AspisRefine.Pinned.octets [144,3,203,68,91,214,15,26,36,94,198,33,220,145,204,61] := by
  rw [← slice_slice proofBytes 4144 1024 221 16 (by omega), segmentRead006]
  simp only [slice, segment006, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic09Word07 : slice proofBytes 4365 16 = AspisRefine.Pinned.octets [144,3,203,68,91,214,15,26,36,94,198,33,220,145,204,61] := Semantic09Read07Part0
theorem Semantic09Coefficient08 : Semantic09Coefficients ⟨8,by omega⟩ = (word 722684876 899534393 427594024 1646897494 0 0 0 0) := by rfl
theorem Semantic09Read08Part0 : slice proofBytes 4381 16 = AspisRefine.Pinned.octets [204,75,19,43,57,206,157,53,40,145,124,25,86,169,41,98] := by
  rw [← slice_slice proofBytes 4144 1024 237 16 (by omega), segmentRead006]
  simp only [slice, segment006, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic09Word08 : slice proofBytes 4381 16 = AspisRefine.Pinned.octets [204,75,19,43,57,206,157,53,40,145,124,25,86,169,41,98] := Semantic09Read08Part0
theorem Semantic09Coefficient09 : Semantic09Coefficients ⟨9,by omega⟩ = (word 519815647 19799896 1679252480 103075898 0 0 0 0) := by rfl
theorem Semantic09Read09Part0 : slice proofBytes 4397 16 = AspisRefine.Pinned.octets [223,193,251,30,88,31,46,1,0,92,23,100,58,208,36,6] := by
  rw [← slice_slice proofBytes 4144 1024 253 16 (by omega), segmentRead006]
  simp only [slice, segment006, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic09Word09 : slice proofBytes 4397 16 = AspisRefine.Pinned.octets [223,193,251,30,88,31,46,1,0,92,23,100,58,208,36,6] := Semantic09Read09Part0
theorem Semantic09Coefficient10 : Semantic09Coefficients ⟨10,by omega⟩ = (word 481302999 66799110 1410695151 874790533 0 0 0 0) := by rfl
theorem Semantic09Read10Part0 : slice proofBytes 4413 16 = AspisRefine.Pinned.octets [215,25,176,28,6,70,251,3,239,127,21,84,133,62,36,52] := by
  rw [← slice_slice proofBytes 4144 1024 269 16 (by omega), segmentRead006]
  simp only [slice, segment006, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic09Word10 : slice proofBytes 4413 16 = AspisRefine.Pinned.octets [215,25,176,28,6,70,251,3,239,127,21,84,133,62,36,52] := Semantic09Read10Part0
theorem Semantic09Coefficient11 : Semantic09Coefficients ⟨11,by omega⟩ = (word 1780070487 2104498762 765657079 477090098 0 0 0 0) := by rfl
theorem Semantic09Read11Part0 : slice proofBytes 4429 16 = AspisRefine.Pinned.octets [87,184,25,106,74,26,112,125,247,255,162,45,50,209,111,28] := by
  rw [← slice_slice proofBytes 4144 1024 285 16 (by omega), segmentRead006]
  simp only [slice, segment006, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic09Word11 : slice proofBytes 4429 16 = AspisRefine.Pinned.octets [87,184,25,106,74,26,112,125,247,255,162,45,50,209,111,28] := Semantic09Read11Part0
theorem Semantic09Coefficient12 : Semantic09Coefficients ⟨12,by omega⟩ = (word 1963944352 884435894 854956785 328348139 0 0 0 0) := by rfl
theorem Semantic09Read12Part0 : slice proofBytes 4445 16 = AspisRefine.Pinned.octets [160,105,15,117,182,107,183,52,241,154,245,50,235,49,146,19] := by
  rw [← slice_slice proofBytes 4144 1024 301 16 (by omega), segmentRead006]
  simp only [slice, segment006, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic09Word12 : slice proofBytes 4445 16 = AspisRefine.Pinned.octets [160,105,15,117,182,107,183,52,241,154,245,50,235,49,146,19] := Semantic09Read12Part0
theorem Semantic09Coefficient13 : Semantic09Coefficients ⟨13,by omega⟩ = (word 1384718149 1922906414 276103203 2024609594 0 0 0 0) := by rfl
theorem Semantic09Read13Part0 : slice proofBytes 4461 16 = AspisRefine.Pinned.octets [69,31,137,82,46,57,157,114,35,0,117,16,58,23,173,120] := by
  rw [← slice_slice proofBytes 4144 1024 317 16 (by omega), segmentRead006]
  simp only [slice, segment006, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic09Word13 : slice proofBytes 4461 16 = AspisRefine.Pinned.octets [69,31,137,82,46,57,157,114,35,0,117,16,58,23,173,120] := Semantic09Read13Part0
theorem Semantic09Coefficient14 : Semantic09Coefficients ⟨14,by omega⟩ = (word 149429367 1880575459 645000214 1192864665 0 0 0 0) := by rfl
theorem Semantic09Read14Part0 : slice proofBytes 4477 16 = AspisRefine.Pinned.octets [119,28,232,8,227,77,23,112,22,236,113,38,153,171,25,71] := by
  rw [← slice_slice proofBytes 4144 1024 333 16 (by omega), segmentRead006]
  simp only [slice, segment006, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic09Word14 : slice proofBytes 4477 16 = AspisRefine.Pinned.octets [119,28,232,8,227,77,23,112,22,236,113,38,153,171,25,71] := Semantic09Read14Part0
theorem Semantic09Coefficient15 : Semantic09Coefficients ⟨15,by omega⟩ = (word 1143743729 436586263 880441910 1054971967 0 0 0 0) := by rfl
theorem Semantic09Read15Part0 : slice proofBytes 4493 16 = AspisRefine.Pinned.octets [241,36,44,68,23,199,5,26,54,122,122,52,63,152,225,62] := by
  rw [← slice_slice proofBytes 4144 1024 349 16 (by omega), segmentRead006]
  simp only [slice, segment006, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic09Word15 : slice proofBytes 4493 16 = AspisRefine.Pinned.octets [241,36,44,68,23,199,5,26,54,122,122,52,63,152,225,62] := Semantic09Read15Part0
theorem Semantic09Coefficient16 : Semantic09Coefficients ⟨16,by omega⟩ = (word 1856058109 1844567911 1994533648 442659794 0 0 0 0) := by rfl
theorem Semantic09Read16Part0 : slice proofBytes 4509 16 = AspisRefine.Pinned.octets [253,50,161,110,103,223,241,109,16,43,226,118,210,115,98,26] := by
  rw [← slice_slice proofBytes 4144 1024 365 16 (by omega), segmentRead006]
  simp only [slice, segment006, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic09Word16 : slice proofBytes 4509 16 = AspisRefine.Pinned.octets [253,50,161,110,103,223,241,109,16,43,226,118,210,115,98,26] := Semantic09Read16Part0
theorem Semantic09Coefficient17 : Semantic09Coefficients ⟨17,by omega⟩ = (word 259302084 234598335 1513435835 292081983 0 0 0 0) := by rfl
theorem Semantic09Read17Part0 : slice proofBytes 4525 16 = AspisRefine.Pinned.octets [196,162,116,15,191,175,251,13,187,50,53,90,63,209,104,17] := by
  rw [← slice_slice proofBytes 4144 1024 381 16 (by omega), segmentRead006]
  simp only [slice, segment006, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic09Word17 : slice proofBytes 4525 16 = AspisRefine.Pinned.octets [196,162,116,15,191,175,251,13,187,50,53,90,63,209,104,17] := Semantic09Read17Part0
theorem Semantic09Coefficient18 : Semantic09Coefficients ⟨18,by omega⟩ = (word 821684225 1511963216 1759576103 1077141523 0 0 0 0) := by rfl
theorem Semantic09Read18Part0 : slice proofBytes 4541 16 = AspisRefine.Pinned.octets [1,232,249,48,80,186,30,90,39,0,225,104,19,224,51,64] := by
  rw [← slice_slice proofBytes 4144 1024 397 16 (by omega), segmentRead006]
  simp only [slice, segment006, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic09Word18 : slice proofBytes 4541 16 = AspisRefine.Pinned.octets [1,232,249,48,80,186,30,90,39,0,225,104,19,224,51,64] := Semantic09Read18Part0
theorem Semantic09Coefficient19 : Semantic09Coefficients ⟨19,by omega⟩ = (word 810663596 332836677 1720465266 689692688 0 0 0 0) := by rfl
theorem Semantic09Read19Part0 : slice proofBytes 4557 16 = AspisRefine.Pinned.octets [172,190,81,48,69,175,214,19,114,55,140,102,16,224,27,41] := by
  rw [← slice_slice proofBytes 4144 1024 413 16 (by omega), segmentRead006]
  simp only [slice, segment006, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic09Word19 : slice proofBytes 4557 16 = AspisRefine.Pinned.octets [172,190,81,48,69,175,214,19,114,55,140,102,16,224,27,41] := Semantic09Read19Part0
theorem Semantic09Coefficient20 : Semantic09Coefficients ⟨20,by omega⟩ = (word 1839807800 1488315388 1730653279 751906593 0 0 0 0) := by rfl
theorem Semantic09Read20Part0 : slice proofBytes 4573 16 = AspisRefine.Pinned.octets [56,61,169,109,252,227,181,88,95,172,39,103,33,47,209,44] := by
  rw [← slice_slice proofBytes 4144 1024 429 16 (by omega), segmentRead006]
  simp only [slice, segment006, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic09Word20 : slice proofBytes 4573 16 = AspisRefine.Pinned.octets [56,61,169,109,252,227,181,88,95,172,39,103,33,47,209,44] := Semantic09Read20Part0
theorem Semantic09Coefficient21 : Semantic09Coefficients ⟨21,by omega⟩ = (word 1448617179 1209755125 1611257347 2007492605 0 0 0 0) := by rfl
theorem Semantic09Read21Part0 : slice proofBytes 4589 16 = AspisRefine.Pinned.octets [219,36,88,86,245,101,27,72,3,214,9,96,253,231,167,119] := by
  rw [← slice_slice proofBytes 4144 1024 445 16 (by omega), segmentRead006]
  simp only [slice, segment006, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic09Word21 : slice proofBytes 4589 16 = AspisRefine.Pinned.octets [219,36,88,86,245,101,27,72,3,214,9,96,253,231,167,119] := Semantic09Read21Part0
theorem Semantic09Coefficient22 : Semantic09Coefficients ⟨22,by omega⟩ = (word 1737251137 2125569277 2063989915 9747542 0 0 0 0) := by rfl
theorem Semantic09Read22Part0 : slice proofBytes 4605 16 = AspisRefine.Pinned.octets [65,89,140,103,253,156,177,126,155,252,5,123,86,188,148,0] := by
  rw [← slice_slice proofBytes 4144 1024 461 16 (by omega), segmentRead006]
  simp only [slice, segment006, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic09Word22 : slice proofBytes 4605 16 = AspisRefine.Pinned.octets [65,89,140,103,253,156,177,126,155,252,5,123,86,188,148,0] := Semantic09Read22Part0
theorem Semantic09Coefficient23 : Semantic09Coefficients ⟨23,by omega⟩ = (word 1801359371 1933469572 2078399968 765157258 0 0 0 0) := by rfl
theorem Semantic09Read23Part0 : slice proofBytes 4621 16 = AspisRefine.Pinned.octets [11,144,94,107,132,103,62,115,224,221,225,123,138,95,155,45] := by
  rw [← slice_slice proofBytes 4144 1024 477 16 (by omega), segmentRead006]
  simp only [slice, segment006, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic09Word23 : slice proofBytes 4621 16 = AspisRefine.Pinned.octets [11,144,94,107,132,103,62,115,224,221,225,123,138,95,155,45] := Semantic09Read23Part0
theorem Semantic09Coefficient24 : Semantic09Coefficients ⟨24,by omega⟩ = (word 1362268913 278465802 1326655420 1280166002 0 0 0 0) := by rfl
theorem Semantic09Read24Part0 : slice proofBytes 4637 16 = AspisRefine.Pinned.octets [241,146,50,81,10,13,153,16,188,39,19,79,114,200,77,76] := by
  rw [← slice_slice proofBytes 4144 1024 493 16 (by omega), segmentRead006]
  simp only [slice, segment006, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic09Word24 : slice proofBytes 4637 16 = AspisRefine.Pinned.octets [241,146,50,81,10,13,153,16,188,39,19,79,114,200,77,76] := Semantic09Read24Part0
theorem Semantic09Coefficient25 : Semantic09Coefficients ⟨25,by omega⟩ = (word 626805802 491133046 1094234916 1537105147 0 0 0 0) := by rfl
theorem Semantic09Read25Part0 : slice proofBytes 4653 16 = AspisRefine.Pinned.octets [42,76,92,37,118,24,70,29,36,179,56,65,251,92,158,91] := by
  rw [← slice_slice proofBytes 4144 1024 509 16 (by omega), segmentRead006]
  simp only [slice, segment006, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic09Word25 : slice proofBytes 4653 16 = AspisRefine.Pinned.octets [42,76,92,37,118,24,70,29,36,179,56,65,251,92,158,91] := Semantic09Read25Part0
theorem Semantic09Coefficient26 : Semantic09Coefficients ⟨26,by omega⟩ = (word 2095055796 1594110253 654213474 220717353 0 0 0 0) := by rfl
theorem Semantic09Read26Part0 : slice proofBytes 4669 16 = AspisRefine.Pinned.octets [180,3,224,124,45,49,4,95,98,129,254,38,41,225,39,13] := by
  rw [← slice_slice proofBytes 4144 1024 525 16 (by omega), segmentRead006]
  simp only [slice, segment006, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic09Word26 : slice proofBytes 4669 16 = AspisRefine.Pinned.octets [180,3,224,124,45,49,4,95,98,129,254,38,41,225,39,13] := Semantic09Read26Part0
theorem Semantic09Coefficient27 : Semantic09Coefficients ⟨27,by omega⟩ = (word 264061925 263513788 112402697 430847826 0 0 0 0) := by rfl
theorem Semantic09Read27Part0 : slice proofBytes 4685 16 = AspisRefine.Pinned.octets [229,67,189,15,188,230,180,15,9,33,179,6,82,55,174,25] := by
  rw [← slice_slice proofBytes 4144 1024 541 16 (by omega), segmentRead006]
  simp only [slice, segment006, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic09Word27 : slice proofBytes 4685 16 = AspisRefine.Pinned.octets [229,67,189,15,188,230,180,15,9,33,179,6,82,55,174,25] := Semantic09Read27Part0
attribute [local irreducible] proofBytes
theorem Semantic09CompactRead : slice proofBytes 4253 448 = HonestCompactValues.compactValues Semantic09Low := by
  apply eq_from_slices 28 16
  · rw [AspisOneTx.slice_length proofBytes 4253 448 (by rw [proofBytes_length]; omega)]
  · rw [HonestCompactValues.compactValues_length]
  · intro k hk
    interval_cases k
    · rw [slice_slice proofBytes 4253 448 0 16 (by omega),HonestCompactValues.compactValues_slice Semantic09Low ⟨0,by omega⟩,Semantic09Word00,compact_low_coordinates]
      change AspisRefine.Pinned.octets [85,105,210,71,70,146,241,36,70,155,56,102,24,44,49,47] = ExactLeafFieldCodec.encodeQM31 (Semantic09Coefficients ⟨0,by omega⟩).re
      rw [Semantic09Coefficient00,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 4253 448 16 16 (by omega),HonestCompactValues.compactValues_slice Semantic09Low ⟨1,by omega⟩,Semantic09Word01,compact_low_coordinates]
      change AspisRefine.Pinned.octets [128,153,66,76,60,239,94,120,84,125,85,79,108,16,216,13] = ExactLeafFieldCodec.encodeQM31 (Semantic09Coefficients ⟨1,by omega⟩).re
      rw [Semantic09Coefficient01,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 4253 448 32 16 (by omega),HonestCompactValues.compactValues_slice Semantic09Low ⟨2,by omega⟩,Semantic09Word02,compact_low_coordinates]
      change AspisRefine.Pinned.octets [137,140,159,9,105,202,111,97,33,84,181,14,103,247,192,90] = ExactLeafFieldCodec.encodeQM31 (Semantic09Coefficients ⟨2,by omega⟩).re
      rw [Semantic09Coefficient02,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 4253 448 48 16 (by omega),HonestCompactValues.compactValues_slice Semantic09Low ⟨3,by omega⟩,Semantic09Word03,compact_low_coordinates]
      change AspisRefine.Pinned.octets [38,174,206,38,14,24,142,98,126,216,31,90,232,69,114,72] = ExactLeafFieldCodec.encodeQM31 (Semantic09Coefficients ⟨3,by omega⟩).re
      rw [Semantic09Coefficient03,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 4253 448 64 16 (by omega),HonestCompactValues.compactValues_slice Semantic09Low ⟨4,by omega⟩,Semantic09Word04,compact_low_coordinates]
      change AspisRefine.Pinned.octets [118,225,178,82,225,27,106,27,23,70,34,67,107,97,204,126] = ExactLeafFieldCodec.encodeQM31 (Semantic09Coefficients ⟨4,by omega⟩).re
      rw [Semantic09Coefficient04,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 4253 448 80 16 (by omega),HonestCompactValues.compactValues_slice Semantic09Low ⟨5,by omega⟩,Semantic09Word05,compact_low_coordinates]
      change AspisRefine.Pinned.octets [70,89,131,80,127,119,77,108,43,114,164,19,174,35,50,32] = ExactLeafFieldCodec.encodeQM31 (Semantic09Coefficients ⟨5,by omega⟩).re
      rw [Semantic09Coefficient05,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 4253 448 96 16 (by omega),HonestCompactValues.compactValues_slice Semantic09Low ⟨6,by omega⟩,Semantic09Word06,compact_low_coordinates]
      change AspisRefine.Pinned.octets [67,116,62,121,34,127,156,42,219,185,140,85,97,142,47,61] = ExactLeafFieldCodec.encodeQM31 (Semantic09Coefficients ⟨6,by omega⟩).re
      rw [Semantic09Coefficient06,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 4253 448 112 16 (by omega),HonestCompactValues.compactValues_slice Semantic09Low ⟨7,by omega⟩,Semantic09Word07,compact_low_coordinates]
      change AspisRefine.Pinned.octets [144,3,203,68,91,214,15,26,36,94,198,33,220,145,204,61] = ExactLeafFieldCodec.encodeQM31 (Semantic09Coefficients ⟨7,by omega⟩).re
      rw [Semantic09Coefficient07,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 4253 448 128 16 (by omega),HonestCompactValues.compactValues_slice Semantic09Low ⟨8,by omega⟩,Semantic09Word08,compact_low_coordinates]
      change AspisRefine.Pinned.octets [204,75,19,43,57,206,157,53,40,145,124,25,86,169,41,98] = ExactLeafFieldCodec.encodeQM31 (Semantic09Coefficients ⟨8,by omega⟩).re
      rw [Semantic09Coefficient08,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 4253 448 144 16 (by omega),HonestCompactValues.compactValues_slice Semantic09Low ⟨9,by omega⟩,Semantic09Word09,compact_low_coordinates]
      change AspisRefine.Pinned.octets [223,193,251,30,88,31,46,1,0,92,23,100,58,208,36,6] = ExactLeafFieldCodec.encodeQM31 (Semantic09Coefficients ⟨9,by omega⟩).re
      rw [Semantic09Coefficient09,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 4253 448 160 16 (by omega),HonestCompactValues.compactValues_slice Semantic09Low ⟨10,by omega⟩,Semantic09Word10,compact_low_coordinates]
      change AspisRefine.Pinned.octets [215,25,176,28,6,70,251,3,239,127,21,84,133,62,36,52] = ExactLeafFieldCodec.encodeQM31 (Semantic09Coefficients ⟨10,by omega⟩).re
      rw [Semantic09Coefficient10,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 4253 448 176 16 (by omega),HonestCompactValues.compactValues_slice Semantic09Low ⟨11,by omega⟩,Semantic09Word11,compact_low_coordinates]
      change AspisRefine.Pinned.octets [87,184,25,106,74,26,112,125,247,255,162,45,50,209,111,28] = ExactLeafFieldCodec.encodeQM31 (Semantic09Coefficients ⟨11,by omega⟩).re
      rw [Semantic09Coefficient11,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 4253 448 192 16 (by omega),HonestCompactValues.compactValues_slice Semantic09Low ⟨12,by omega⟩,Semantic09Word12,compact_low_coordinates]
      change AspisRefine.Pinned.octets [160,105,15,117,182,107,183,52,241,154,245,50,235,49,146,19] = ExactLeafFieldCodec.encodeQM31 (Semantic09Coefficients ⟨12,by omega⟩).re
      rw [Semantic09Coefficient12,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 4253 448 208 16 (by omega),HonestCompactValues.compactValues_slice Semantic09Low ⟨13,by omega⟩,Semantic09Word13,compact_low_coordinates]
      change AspisRefine.Pinned.octets [69,31,137,82,46,57,157,114,35,0,117,16,58,23,173,120] = ExactLeafFieldCodec.encodeQM31 (Semantic09Coefficients ⟨13,by omega⟩).re
      rw [Semantic09Coefficient13,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 4253 448 224 16 (by omega),HonestCompactValues.compactValues_slice Semantic09Low ⟨14,by omega⟩,Semantic09Word14,compact_low_coordinates]
      change AspisRefine.Pinned.octets [119,28,232,8,227,77,23,112,22,236,113,38,153,171,25,71] = ExactLeafFieldCodec.encodeQM31 (Semantic09Coefficients ⟨14,by omega⟩).re
      rw [Semantic09Coefficient14,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 4253 448 240 16 (by omega),HonestCompactValues.compactValues_slice Semantic09Low ⟨15,by omega⟩,Semantic09Word15,compact_low_coordinates]
      change AspisRefine.Pinned.octets [241,36,44,68,23,199,5,26,54,122,122,52,63,152,225,62] = ExactLeafFieldCodec.encodeQM31 (Semantic09Coefficients ⟨15,by omega⟩).re
      rw [Semantic09Coefficient15,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 4253 448 256 16 (by omega),HonestCompactValues.compactValues_slice Semantic09Low ⟨16,by omega⟩,Semantic09Word16,compact_low_coordinates]
      change AspisRefine.Pinned.octets [253,50,161,110,103,223,241,109,16,43,226,118,210,115,98,26] = ExactLeafFieldCodec.encodeQM31 (Semantic09Coefficients ⟨16,by omega⟩).re
      rw [Semantic09Coefficient16,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 4253 448 272 16 (by omega),HonestCompactValues.compactValues_slice Semantic09Low ⟨17,by omega⟩,Semantic09Word17,compact_low_coordinates]
      change AspisRefine.Pinned.octets [196,162,116,15,191,175,251,13,187,50,53,90,63,209,104,17] = ExactLeafFieldCodec.encodeQM31 (Semantic09Coefficients ⟨17,by omega⟩).re
      rw [Semantic09Coefficient17,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 4253 448 288 16 (by omega),HonestCompactValues.compactValues_slice Semantic09Low ⟨18,by omega⟩,Semantic09Word18,compact_low_coordinates]
      change AspisRefine.Pinned.octets [1,232,249,48,80,186,30,90,39,0,225,104,19,224,51,64] = ExactLeafFieldCodec.encodeQM31 (Semantic09Coefficients ⟨18,by omega⟩).re
      rw [Semantic09Coefficient18,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 4253 448 304 16 (by omega),HonestCompactValues.compactValues_slice Semantic09Low ⟨19,by omega⟩,Semantic09Word19,compact_low_coordinates]
      change AspisRefine.Pinned.octets [172,190,81,48,69,175,214,19,114,55,140,102,16,224,27,41] = ExactLeafFieldCodec.encodeQM31 (Semantic09Coefficients ⟨19,by omega⟩).re
      rw [Semantic09Coefficient19,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 4253 448 320 16 (by omega),HonestCompactValues.compactValues_slice Semantic09Low ⟨20,by omega⟩,Semantic09Word20,compact_low_coordinates]
      change AspisRefine.Pinned.octets [56,61,169,109,252,227,181,88,95,172,39,103,33,47,209,44] = ExactLeafFieldCodec.encodeQM31 (Semantic09Coefficients ⟨20,by omega⟩).re
      rw [Semantic09Coefficient20,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 4253 448 336 16 (by omega),HonestCompactValues.compactValues_slice Semantic09Low ⟨21,by omega⟩,Semantic09Word21,compact_low_coordinates]
      change AspisRefine.Pinned.octets [219,36,88,86,245,101,27,72,3,214,9,96,253,231,167,119] = ExactLeafFieldCodec.encodeQM31 (Semantic09Coefficients ⟨21,by omega⟩).re
      rw [Semantic09Coefficient21,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 4253 448 352 16 (by omega),HonestCompactValues.compactValues_slice Semantic09Low ⟨22,by omega⟩,Semantic09Word22,compact_low_coordinates]
      change AspisRefine.Pinned.octets [65,89,140,103,253,156,177,126,155,252,5,123,86,188,148,0] = ExactLeafFieldCodec.encodeQM31 (Semantic09Coefficients ⟨22,by omega⟩).re
      rw [Semantic09Coefficient22,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 4253 448 368 16 (by omega),HonestCompactValues.compactValues_slice Semantic09Low ⟨23,by omega⟩,Semantic09Word23,compact_low_coordinates]
      change AspisRefine.Pinned.octets [11,144,94,107,132,103,62,115,224,221,225,123,138,95,155,45] = ExactLeafFieldCodec.encodeQM31 (Semantic09Coefficients ⟨23,by omega⟩).re
      rw [Semantic09Coefficient23,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 4253 448 384 16 (by omega),HonestCompactValues.compactValues_slice Semantic09Low ⟨24,by omega⟩,Semantic09Word24,compact_low_coordinates]
      change AspisRefine.Pinned.octets [241,146,50,81,10,13,153,16,188,39,19,79,114,200,77,76] = ExactLeafFieldCodec.encodeQM31 (Semantic09Coefficients ⟨24,by omega⟩).re
      rw [Semantic09Coefficient24,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 4253 448 400 16 (by omega),HonestCompactValues.compactValues_slice Semantic09Low ⟨25,by omega⟩,Semantic09Word25,compact_low_coordinates]
      change AspisRefine.Pinned.octets [42,76,92,37,118,24,70,29,36,179,56,65,251,92,158,91] = ExactLeafFieldCodec.encodeQM31 (Semantic09Coefficients ⟨25,by omega⟩).re
      rw [Semantic09Coefficient25,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 4253 448 416 16 (by omega),HonestCompactValues.compactValues_slice Semantic09Low ⟨26,by omega⟩,Semantic09Word26,compact_low_coordinates]
      change AspisRefine.Pinned.octets [180,3,224,124,45,49,4,95,98,129,254,38,41,225,39,13] = ExactLeafFieldCodec.encodeQM31 (Semantic09Coefficients ⟨26,by omega⟩).re
      rw [Semantic09Coefficient26,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 4253 448 432 16 (by omega),HonestCompactValues.compactValues_slice Semantic09Low ⟨27,by omega⟩,Semantic09Word27,compact_low_coordinates]
      change AspisRefine.Pinned.octets [229,67,189,15,188,230,180,15,9,33,179,6,82,55,174,25] = ExactLeafFieldCodec.encodeQM31 (Semantic09Coefficients ⟨27,by omega⟩).re
      rw [Semantic09Coefficient27,word,encode_qm31_coordinates]
      rfl
theorem Semantic09Physical : sem24Physical = HonestCompactValues.compactValues Semantic09Low :=
  sem24Physical_read.symm.trans Semantic09CompactRead
def Semantic09Payload : SemanticRecordCodec.RowPayload ⟨24,by omega⟩ :=
  ⟨.polynomial Semantic09Low,by change 15 ≤ 24; omega⟩

theorem Semantic09Logical : sem24Logical = SemanticRecordCodec.encode Semantic09Payload := by
  rw [sem24Logical,Semantic09Physical,HonestCompactValues.compactValues_expand]
  change HonestCompactRows.header 24 ++ FixedWidthDecoder.encode SemanticCoefficientCodec.encodeLow Semantic09Low =
    RecordFrameCodec.frame 2 (SemanticCoefficientCodec.encodeCoefficients Semantic09Low)
  rw [RecordFrameCodec.frame,SemanticCoefficientCodec.encodeCoefficients_length]
  rfl

theorem Semantic09PolynomialModel : SemanticCoefficientCodec.polynomial Semantic09Low =
    OpeningPolynomialView.polynomial Semantic09Coefficients := by rfl

theorem Semantic09Decode : SemanticRecordCodec.decode ⟨24,by omega⟩ (rowBytes pinnedParsed 24) =
    some Semantic09Payload := by
  rw [rowBytes,ite_eq_left (by omega : (24:Nat)<27),pinned_semantic_rows]
  change SemanticRecordCodec.decode ⟨24,by omega⟩ sem24Logical = _
  rw [Semantic09Logical]
  exact SemanticRecordCodec.decode_encode Semantic09Payload
#print axioms Semantic09CompactRead
#print axioms Semantic09Logical
#print axioms Semantic09Decode
end AspisRefine.PinnedArithmetic
