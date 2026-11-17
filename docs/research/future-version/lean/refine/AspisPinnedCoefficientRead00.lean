import AspisPinnedArithmeticSemantic00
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
def Semantic00Low : SemanticCoefficientCodec.Coefficients := fun i => ⟨Semantic00Coefficients i,by fin_cases i <;> rfl⟩
theorem Semantic00Read00Part0 : slice proofBytes 176 16 = AspisRefine.Pinned.octets [206,180,107,99,241,135,209,68,104,209,194,81,171,21,99,36] := by
  rw [← slice_slice proofBytes 48 1024 128 16 (by omega), segmentRead002]
  simp only [slice, segment002, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic00Word00 : slice proofBytes 176 16 = AspisRefine.Pinned.octets [206,180,107,99,241,135,209,68,104,209,194,81,171,21,99,36] := Semantic00Read00Part0
theorem Semantic00Read01Part0 : slice proofBytes 192 16 = AspisRefine.Pinned.octets [168,138,250,23,89,40,97,119,22,236,76,29,19,168,175,1] := by
  rw [← slice_slice proofBytes 48 1024 144 16 (by omega), segmentRead002]
  simp only [slice, segment002, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic00Word01 : slice proofBytes 192 16 = AspisRefine.Pinned.octets [168,138,250,23,89,40,97,119,22,236,76,29,19,168,175,1] := Semantic00Read01Part0
theorem Semantic00Read02Part0 : slice proofBytes 208 16 = AspisRefine.Pinned.octets [7,87,103,105,232,72,236,75,64,139,0,63,224,156,146,78] := by
  rw [← slice_slice proofBytes 48 1024 160 16 (by omega), segmentRead002]
  simp only [slice, segment002, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic00Word02 : slice proofBytes 208 16 = AspisRefine.Pinned.octets [7,87,103,105,232,72,236,75,64,139,0,63,224,156,146,78] := Semantic00Read02Part0
theorem Semantic00Read03Part0 : slice proofBytes 224 16 = AspisRefine.Pinned.octets [172,46,136,108,194,56,47,53,54,254,50,63,164,17,96,15] := by
  rw [← slice_slice proofBytes 48 1024 176 16 (by omega), segmentRead002]
  simp only [slice, segment002, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic00Word03 : slice proofBytes 224 16 = AspisRefine.Pinned.octets [172,46,136,108,194,56,47,53,54,254,50,63,164,17,96,15] := Semantic00Read03Part0
theorem Semantic00Read04Part0 : slice proofBytes 240 16 = AspisRefine.Pinned.octets [43,65,186,88,23,144,183,101,25,83,243,54,175,162,127,97] := by
  rw [← slice_slice proofBytes 48 1024 192 16 (by omega), segmentRead002]
  simp only [slice, segment002, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic00Word04 : slice proofBytes 240 16 = AspisRefine.Pinned.octets [43,65,186,88,23,144,183,101,25,83,243,54,175,162,127,97] := Semantic00Read04Part0
theorem Semantic00Read05Part0 : slice proofBytes 256 16 = AspisRefine.Pinned.octets [101,177,27,88,189,229,57,61,193,206,236,10,39,55,210,114] := by
  rw [← slice_slice proofBytes 48 1024 208 16 (by omega), segmentRead002]
  simp only [slice, segment002, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic00Word05 : slice proofBytes 256 16 = AspisRefine.Pinned.octets [101,177,27,88,189,229,57,61,193,206,236,10,39,55,210,114] := Semantic00Read05Part0
theorem Semantic00Read06Part0 : slice proofBytes 272 16 = AspisRefine.Pinned.octets [162,63,61,93,185,220,43,101,207,174,229,0,248,205,169,100] := by
  rw [← slice_slice proofBytes 48 1024 224 16 (by omega), segmentRead002]
  simp only [slice, segment002, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic00Word06 : slice proofBytes 272 16 = AspisRefine.Pinned.octets [162,63,61,93,185,220,43,101,207,174,229,0,248,205,169,100] := Semantic00Read06Part0
theorem Semantic00Read07Part0 : slice proofBytes 288 16 = AspisRefine.Pinned.octets [64,24,232,114,143,6,47,69,148,156,164,78,15,110,159,13] := by
  rw [← slice_slice proofBytes 48 1024 240 16 (by omega), segmentRead002]
  simp only [slice, segment002, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic00Word07 : slice proofBytes 288 16 = AspisRefine.Pinned.octets [64,24,232,114,143,6,47,69,148,156,164,78,15,110,159,13] := Semantic00Read07Part0
theorem Semantic00Read08Part0 : slice proofBytes 304 16 = AspisRefine.Pinned.octets [248,153,178,87,220,55,93,108,86,58,239,122,37,151,132,99] := by
  rw [← slice_slice proofBytes 48 1024 256 16 (by omega), segmentRead002]
  simp only [slice, segment002, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic00Word08 : slice proofBytes 304 16 = AspisRefine.Pinned.octets [248,153,178,87,220,55,93,108,86,58,239,122,37,151,132,99] := Semantic00Read08Part0
theorem Semantic00Read09Part0 : slice proofBytes 320 16 = AspisRefine.Pinned.octets [226,59,249,112,218,25,190,88,208,163,129,53,99,214,77,39] := by
  rw [← slice_slice proofBytes 48 1024 272 16 (by omega), segmentRead002]
  simp only [slice, segment002, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic00Word09 : slice proofBytes 320 16 = AspisRefine.Pinned.octets [226,59,249,112,218,25,190,88,208,163,129,53,99,214,77,39] := Semantic00Read09Part0
theorem Semantic00Read10Part0 : slice proofBytes 336 16 = AspisRefine.Pinned.octets [159,101,122,33,161,115,178,71,248,178,217,33,11,206,56,69] := by
  rw [← slice_slice proofBytes 48 1024 288 16 (by omega), segmentRead002]
  simp only [slice, segment002, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic00Word10 : slice proofBytes 336 16 = AspisRefine.Pinned.octets [159,101,122,33,161,115,178,71,248,178,217,33,11,206,56,69] := Semantic00Read10Part0
theorem Semantic00Read11Part0 : slice proofBytes 352 16 = AspisRefine.Pinned.octets [3,203,244,35,120,132,168,21,98,68,116,22,83,78,61,107] := by
  rw [← slice_slice proofBytes 48 1024 304 16 (by omega), segmentRead002]
  simp only [slice, segment002, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic00Word11 : slice proofBytes 352 16 = AspisRefine.Pinned.octets [3,203,244,35,120,132,168,21,98,68,116,22,83,78,61,107] := Semantic00Read11Part0
theorem Semantic00Read12Part0 : slice proofBytes 368 16 = AspisRefine.Pinned.octets [48,164,60,5,97,138,70,22,91,201,27,55,11,92,205,81] := by
  rw [← slice_slice proofBytes 48 1024 320 16 (by omega), segmentRead002]
  simp only [slice, segment002, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic00Word12 : slice proofBytes 368 16 = AspisRefine.Pinned.octets [48,164,60,5,97,138,70,22,91,201,27,55,11,92,205,81] := Semantic00Read12Part0
theorem Semantic00Read13Part0 : slice proofBytes 384 16 = AspisRefine.Pinned.octets [159,181,253,70,236,115,182,111,133,117,117,76,220,129,158,21] := by
  rw [← slice_slice proofBytes 48 1024 336 16 (by omega), segmentRead002]
  simp only [slice, segment002, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic00Word13 : slice proofBytes 384 16 = AspisRefine.Pinned.octets [159,181,253,70,236,115,182,111,133,117,117,76,220,129,158,21] := Semantic00Read13Part0
theorem Semantic00Read14Part0 : slice proofBytes 400 16 = AspisRefine.Pinned.octets [113,2,91,97,228,197,25,79,251,98,176,40,8,192,130,79] := by
  rw [← slice_slice proofBytes 48 1024 352 16 (by omega), segmentRead002]
  simp only [slice, segment002, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic00Word14 : slice proofBytes 400 16 = AspisRefine.Pinned.octets [113,2,91,97,228,197,25,79,251,98,176,40,8,192,130,79] := Semantic00Read14Part0
theorem Semantic00Read15Part0 : slice proofBytes 416 16 = AspisRefine.Pinned.octets [66,249,24,95,28,156,116,73,251,159,100,120,98,38,231,3] := by
  rw [← slice_slice proofBytes 48 1024 368 16 (by omega), segmentRead002]
  simp only [slice, segment002, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic00Word15 : slice proofBytes 416 16 = AspisRefine.Pinned.octets [66,249,24,95,28,156,116,73,251,159,100,120,98,38,231,3] := Semantic00Read15Part0
theorem Semantic00Read16Part0 : slice proofBytes 432 16 = AspisRefine.Pinned.octets [71,219,235,102,50,249,131,79,29,113,214,39,164,65,144,89] := by
  rw [← slice_slice proofBytes 48 1024 384 16 (by omega), segmentRead002]
  simp only [slice, segment002, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic00Word16 : slice proofBytes 432 16 = AspisRefine.Pinned.octets [71,219,235,102,50,249,131,79,29,113,214,39,164,65,144,89] := Semantic00Read16Part0
theorem Semantic00Read17Part0 : slice proofBytes 448 16 = AspisRefine.Pinned.octets [129,221,16,44,135,108,126,4,24,143,4,25,236,198,196,80] := by
  rw [← slice_slice proofBytes 48 1024 400 16 (by omega), segmentRead002]
  simp only [slice, segment002, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic00Word17 : slice proofBytes 448 16 = AspisRefine.Pinned.octets [129,221,16,44,135,108,126,4,24,143,4,25,236,198,196,80] := Semantic00Read17Part0
theorem Semantic00Read18Part0 : slice proofBytes 464 16 = AspisRefine.Pinned.octets [222,37,214,109,76,130,108,7,18,42,181,79,146,92,198,68] := by
  rw [← slice_slice proofBytes 48 1024 416 16 (by omega), segmentRead002]
  simp only [slice, segment002, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic00Word18 : slice proofBytes 464 16 = AspisRefine.Pinned.octets [222,37,214,109,76,130,108,7,18,42,181,79,146,92,198,68] := Semantic00Read18Part0
theorem Semantic00Read19Part0 : slice proofBytes 480 16 = AspisRefine.Pinned.octets [199,62,44,47,127,238,26,109,100,227,134,86,207,65,128,82] := by
  rw [← slice_slice proofBytes 48 1024 432 16 (by omega), segmentRead002]
  simp only [slice, segment002, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic00Word19 : slice proofBytes 480 16 = AspisRefine.Pinned.octets [199,62,44,47,127,238,26,109,100,227,134,86,207,65,128,82] := Semantic00Read19Part0
theorem Semantic00Read20Part0 : slice proofBytes 496 16 = AspisRefine.Pinned.octets [218,3,189,37,164,27,52,101,39,212,254,46,238,79,148,16] := by
  rw [← slice_slice proofBytes 48 1024 448 16 (by omega), segmentRead002]
  simp only [slice, segment002, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic00Word20 : slice proofBytes 496 16 = AspisRefine.Pinned.octets [218,3,189,37,164,27,52,101,39,212,254,46,238,79,148,16] := Semantic00Read20Part0
theorem Semantic00Read21Part0 : slice proofBytes 512 16 = AspisRefine.Pinned.octets [204,188,87,15,41,205,199,96,119,142,65,105,3,203,158,75] := by
  rw [← slice_slice proofBytes 48 1024 464 16 (by omega), segmentRead002]
  simp only [slice, segment002, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic00Word21 : slice proofBytes 512 16 = AspisRefine.Pinned.octets [204,188,87,15,41,205,199,96,119,142,65,105,3,203,158,75] := Semantic00Read21Part0
theorem Semantic00Read22Part0 : slice proofBytes 528 16 = AspisRefine.Pinned.octets [208,72,98,2,250,191,101,127,179,121,50,48,140,136,151,34] := by
  rw [← slice_slice proofBytes 48 1024 480 16 (by omega), segmentRead002]
  simp only [slice, segment002, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic00Word22 : slice proofBytes 528 16 = AspisRefine.Pinned.octets [208,72,98,2,250,191,101,127,179,121,50,48,140,136,151,34] := Semantic00Read22Part0
theorem Semantic00Read23Part0 : slice proofBytes 544 16 = AspisRefine.Pinned.octets [250,122,45,51,76,175,50,14,158,165,243,7,161,202,100,48] := by
  rw [← slice_slice proofBytes 48 1024 496 16 (by omega), segmentRead002]
  simp only [slice, segment002, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic00Word23 : slice proofBytes 544 16 = AspisRefine.Pinned.octets [250,122,45,51,76,175,50,14,158,165,243,7,161,202,100,48] := Semantic00Read23Part0
theorem Semantic00Read24Part0 : slice proofBytes 560 16 = AspisRefine.Pinned.octets [160,2,151,117,168,140,246,85,250,106,65,81,88,64,131,49] := by
  rw [← slice_slice proofBytes 48 1024 512 16 (by omega), segmentRead002]
  simp only [slice, segment002, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic00Word24 : slice proofBytes 560 16 = AspisRefine.Pinned.octets [160,2,151,117,168,140,246,85,250,106,65,81,88,64,131,49] := Semantic00Read24Part0
theorem Semantic00Read25Part0 : slice proofBytes 576 16 = AspisRefine.Pinned.octets [124,59,207,29,85,202,6,125,134,47,198,78,179,162,42,92] := by
  rw [← slice_slice proofBytes 48 1024 528 16 (by omega), segmentRead002]
  simp only [slice, segment002, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic00Word25 : slice proofBytes 576 16 = AspisRefine.Pinned.octets [124,59,207,29,85,202,6,125,134,47,198,78,179,162,42,92] := Semantic00Read25Part0
theorem Semantic00Read26Part0 : slice proofBytes 592 16 = AspisRefine.Pinned.octets [231,17,13,90,87,104,95,66,146,24,148,5,157,28,93,6] := by
  rw [← slice_slice proofBytes 48 1024 544 16 (by omega), segmentRead002]
  simp only [slice, segment002, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic00Word26 : slice proofBytes 592 16 = AspisRefine.Pinned.octets [231,17,13,90,87,104,95,66,146,24,148,5,157,28,93,6] := Semantic00Read26Part0
theorem Semantic00Read27Part0 : slice proofBytes 608 16 = AspisRefine.Pinned.octets [220,206,162,17,227,212,77,96,158,217,79,91,38,176,125,59] := by
  rw [← slice_slice proofBytes 48 1024 560 16 (by omega), segmentRead002]
  simp only [slice, segment002, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic00Word27 : slice proofBytes 608 16 = AspisRefine.Pinned.octets [220,206,162,17,227,212,77,96,158,217,79,91,38,176,125,59] := Semantic00Read27Part0
attribute [local irreducible] proofBytes
theorem Semantic00CompactRead : slice proofBytes 176 448 = HonestCompactValues.compactValues Semantic00Low := by
  apply eq_from_slices 28 16
  · rw [AspisOneTx.slice_length proofBytes 176 448 (by rw [proofBytes_length]; omega)]
  · rw [HonestCompactValues.compactValues_length]
  · intro k hk
    interval_cases k
    · rw [slice_slice proofBytes 176 448 0 16 (by omega),HonestCompactValues.compactValues_slice Semantic00Low ⟨0,by omega⟩,Semantic00Word00]
      rw [compact_low_coordinates]
      dsimp only [Semantic00Low,Semantic00Coefficients,Matrix.cons_val_zero,Matrix.cons_val_succ,word]
      rw [encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 176 448 16 16 (by omega),HonestCompactValues.compactValues_slice Semantic00Low ⟨1,by omega⟩,Semantic00Word01]
      rw [compact_low_coordinates]
      dsimp only [Semantic00Low,Semantic00Coefficients,Matrix.cons_val_zero,Matrix.cons_val_succ,word]
      rw [encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 176 448 32 16 (by omega),HonestCompactValues.compactValues_slice Semantic00Low ⟨2,by omega⟩,Semantic00Word02]
      rw [compact_low_coordinates]
      dsimp only [Semantic00Low,Semantic00Coefficients,Matrix.cons_val_zero,Matrix.cons_val_succ,word]
      rw [encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 176 448 48 16 (by omega),HonestCompactValues.compactValues_slice Semantic00Low ⟨3,by omega⟩,Semantic00Word03]
      rw [compact_low_coordinates]
      dsimp only [Semantic00Low,Semantic00Coefficients,Matrix.cons_val_zero,Matrix.cons_val_succ,word]
      rw [encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 176 448 64 16 (by omega),HonestCompactValues.compactValues_slice Semantic00Low ⟨4,by omega⟩,Semantic00Word04]
      rw [compact_low_coordinates]
      dsimp only [Semantic00Low,Semantic00Coefficients,Matrix.cons_val_zero,Matrix.cons_val_succ,word]
      rw [encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 176 448 80 16 (by omega),HonestCompactValues.compactValues_slice Semantic00Low ⟨5,by omega⟩,Semantic00Word05]
      rw [compact_low_coordinates]
      dsimp only [Semantic00Low,Semantic00Coefficients,Matrix.cons_val_zero,Matrix.cons_val_succ,word]
      rw [encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 176 448 96 16 (by omega),HonestCompactValues.compactValues_slice Semantic00Low ⟨6,by omega⟩,Semantic00Word06]
      rw [compact_low_coordinates]
      dsimp only [Semantic00Low,Semantic00Coefficients,Matrix.cons_val_zero,Matrix.cons_val_succ,word]
      rw [encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 176 448 112 16 (by omega),HonestCompactValues.compactValues_slice Semantic00Low ⟨7,by omega⟩,Semantic00Word07]
      rw [compact_low_coordinates]
      dsimp only [Semantic00Low,Semantic00Coefficients,Matrix.cons_val_zero,Matrix.cons_val_succ,word]
      rw [encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 176 448 128 16 (by omega),HonestCompactValues.compactValues_slice Semantic00Low ⟨8,by omega⟩,Semantic00Word08]
      rw [compact_low_coordinates]
      dsimp only [Semantic00Low,Semantic00Coefficients,Matrix.cons_val_zero,Matrix.cons_val_succ,word]
      rw [encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 176 448 144 16 (by omega),HonestCompactValues.compactValues_slice Semantic00Low ⟨9,by omega⟩,Semantic00Word09]
      rw [compact_low_coordinates]
      dsimp only [Semantic00Low,Semantic00Coefficients,Matrix.cons_val_zero,Matrix.cons_val_succ,word]
      rw [encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 176 448 160 16 (by omega),HonestCompactValues.compactValues_slice Semantic00Low ⟨10,by omega⟩,Semantic00Word10]
      rw [compact_low_coordinates]
      dsimp only [Semantic00Low,Semantic00Coefficients,Matrix.cons_val_zero,Matrix.cons_val_succ,word]
      rw [encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 176 448 176 16 (by omega),HonestCompactValues.compactValues_slice Semantic00Low ⟨11,by omega⟩,Semantic00Word11]
      rw [compact_low_coordinates]
      dsimp only [Semantic00Low,Semantic00Coefficients,Matrix.cons_val_zero,Matrix.cons_val_succ,word]
      rw [encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 176 448 192 16 (by omega),HonestCompactValues.compactValues_slice Semantic00Low ⟨12,by omega⟩,Semantic00Word12]
      rw [compact_low_coordinates]
      dsimp only [Semantic00Low,Semantic00Coefficients,Matrix.cons_val_zero,Matrix.cons_val_succ,word]
      rw [encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 176 448 208 16 (by omega),HonestCompactValues.compactValues_slice Semantic00Low ⟨13,by omega⟩,Semantic00Word13]
      rw [compact_low_coordinates]
      dsimp only [Semantic00Low,Semantic00Coefficients,Matrix.cons_val_zero,Matrix.cons_val_succ,word]
      rw [encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 176 448 224 16 (by omega),HonestCompactValues.compactValues_slice Semantic00Low ⟨14,by omega⟩,Semantic00Word14]
      rw [compact_low_coordinates]
      dsimp only [Semantic00Low,Semantic00Coefficients,Matrix.cons_val_zero,Matrix.cons_val_succ,word]
      rw [encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 176 448 240 16 (by omega),HonestCompactValues.compactValues_slice Semantic00Low ⟨15,by omega⟩,Semantic00Word15]
      rw [compact_low_coordinates]
      dsimp only [Semantic00Low,Semantic00Coefficients,Matrix.cons_val_zero,Matrix.cons_val_succ,word]
      rw [encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 176 448 256 16 (by omega),HonestCompactValues.compactValues_slice Semantic00Low ⟨16,by omega⟩,Semantic00Word16]
      rw [compact_low_coordinates]
      dsimp only [Semantic00Low,Semantic00Coefficients,Matrix.cons_val_zero,Matrix.cons_val_succ,word]
      rw [encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 176 448 272 16 (by omega),HonestCompactValues.compactValues_slice Semantic00Low ⟨17,by omega⟩,Semantic00Word17]
      rw [compact_low_coordinates]
      dsimp only [Semantic00Low,Semantic00Coefficients,Matrix.cons_val_zero,Matrix.cons_val_succ,word]
      rw [encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 176 448 288 16 (by omega),HonestCompactValues.compactValues_slice Semantic00Low ⟨18,by omega⟩,Semantic00Word18]
      rw [compact_low_coordinates]
      dsimp only [Semantic00Low,Semantic00Coefficients,Matrix.cons_val_zero,Matrix.cons_val_succ,word]
      rw [encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 176 448 304 16 (by omega),HonestCompactValues.compactValues_slice Semantic00Low ⟨19,by omega⟩,Semantic00Word19]
      rw [compact_low_coordinates]
      dsimp only [Semantic00Low,Semantic00Coefficients,Matrix.cons_val_zero,Matrix.cons_val_succ,word]
      rw [encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 176 448 320 16 (by omega),HonestCompactValues.compactValues_slice Semantic00Low ⟨20,by omega⟩,Semantic00Word20]
      rw [compact_low_coordinates]
      dsimp only [Semantic00Low,Semantic00Coefficients,Matrix.cons_val_zero,Matrix.cons_val_succ,word]
      rw [encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 176 448 336 16 (by omega),HonestCompactValues.compactValues_slice Semantic00Low ⟨21,by omega⟩,Semantic00Word21]
      rw [compact_low_coordinates]
      dsimp only [Semantic00Low,Semantic00Coefficients,Matrix.cons_val_zero,Matrix.cons_val_succ,word]
      rw [encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 176 448 352 16 (by omega),HonestCompactValues.compactValues_slice Semantic00Low ⟨22,by omega⟩,Semantic00Word22]
      rw [compact_low_coordinates]
      dsimp only [Semantic00Low,Semantic00Coefficients,Matrix.cons_val_zero,Matrix.cons_val_succ,word]
      rw [encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 176 448 368 16 (by omega),HonestCompactValues.compactValues_slice Semantic00Low ⟨23,by omega⟩,Semantic00Word23]
      rw [compact_low_coordinates]
      dsimp only [Semantic00Low,Semantic00Coefficients,Matrix.cons_val_zero,Matrix.cons_val_succ,word]
      rw [encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 176 448 384 16 (by omega),HonestCompactValues.compactValues_slice Semantic00Low ⟨24,by omega⟩,Semantic00Word24]
      rw [compact_low_coordinates]
      dsimp only [Semantic00Low,Semantic00Coefficients,Matrix.cons_val_zero,Matrix.cons_val_succ,word]
      rw [encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 176 448 400 16 (by omega),HonestCompactValues.compactValues_slice Semantic00Low ⟨25,by omega⟩,Semantic00Word25]
      rw [compact_low_coordinates]
      dsimp only [Semantic00Low,Semantic00Coefficients,Matrix.cons_val_zero,Matrix.cons_val_succ,word]
      rw [encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 176 448 416 16 (by omega),HonestCompactValues.compactValues_slice Semantic00Low ⟨26,by omega⟩,Semantic00Word26]
      rw [compact_low_coordinates]
      dsimp only [Semantic00Low,Semantic00Coefficients,Matrix.cons_val_zero,Matrix.cons_val_succ,word]
      rw [encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 176 448 432 16 (by omega),HonestCompactValues.compactValues_slice Semantic00Low ⟨27,by omega⟩,Semantic00Word27]
      rw [compact_low_coordinates]
      dsimp only [Semantic00Low,Semantic00Coefficients,Matrix.cons_val_zero,Matrix.cons_val_succ,word]
      rw [encode_qm31_coordinates]
      rfl
theorem Semantic00Physical : sem15Physical = HonestCompactValues.compactValues Semantic00Low :=
  sem15Physical_read.symm.trans Semantic00CompactRead
def Semantic00Payload : SemanticRecordCodec.RowPayload ⟨15,by omega⟩ :=
  ⟨.polynomial Semantic00Low,by change 15 ≤ 15; omega⟩

theorem Semantic00Logical : sem15Logical = SemanticRecordCodec.encode Semantic00Payload := by
  rw [sem15Logical,Semantic00Physical,HonestCompactValues.compactValues_expand]
  change HonestCompactRows.header 15 ++ FixedWidthDecoder.encode SemanticCoefficientCodec.encodeLow Semantic00Low =
    RecordFrameCodec.frame 2 (SemanticCoefficientCodec.encodeCoefficients Semantic00Low)
  rw [RecordFrameCodec.frame,SemanticCoefficientCodec.encodeCoefficients_length]
  rfl

theorem Semantic00PolynomialModel : SemanticCoefficientCodec.polynomial Semantic00Low =
    OpeningPolynomialView.polynomial Semantic00Coefficients := by rfl

theorem Semantic00Decode : SemanticRecordCodec.decode ⟨15,by omega⟩ (rowBytes pinnedParsed 15) =
    some Semantic00Payload := by
  rw [rowBytes,ite_eq_left (by omega : (15:Nat)<27),pinned_semantic_rows]
  change SemanticRecordCodec.decode ⟨15,by omega⟩ sem15Logical = _
  rw [Semantic00Logical]
  exact SemanticRecordCodec.decode_encode Semantic00Payload
#print axioms Semantic00CompactRead
#print axioms Semantic00Logical
#print axioms Semantic00Decode
end AspisRefine.PinnedArithmetic
