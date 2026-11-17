import AspisPinnedArithmeticSemantic07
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
def Semantic07Low : SemanticCoefficientCodec.Coefficients := fun i => ⟨Semantic07Coefficients i,by fin_cases i <;> rfl⟩
theorem Semantic07Coefficient00 : Semantic07Coefficients ⟨0,by omega⟩ = (word 250022198 1018400792 836610175 604045997 0 0 0 0) := by rfl
theorem Semantic07Read00Part0 : slice proofBytes 3347 16 = AspisRefine.Pinned.octets [54,9,231,14,24,144,179,60,127,168,221,49,173,2,1,36] := by
  rw [← slice_slice proofBytes 3120 1024 227 16 (by omega), segmentRead005]
  simp only [slice, segment005, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic07Word00 : slice proofBytes 3347 16 = AspisRefine.Pinned.octets [54,9,231,14,24,144,179,60,127,168,221,49,173,2,1,36] := Semantic07Read00Part0
theorem Semantic07Coefficient01 : Semantic07Coefficients ⟨1,by omega⟩ = (word 1035988184 1506207174 905303758 1893339831 0 0 0 0) := by rfl
theorem Semantic07Read01Part0 : slice proofBytes 3363 16 = AspisRefine.Pinned.octets [216,236,191,61,198,229,198,89,206,214,245,53,183,18,218,112] := by
  rw [← slice_slice proofBytes 3120 1024 243 16 (by omega), segmentRead005]
  simp only [slice, segment005, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic07Word01 : slice proofBytes 3363 16 = AspisRefine.Pinned.octets [216,236,191,61,198,229,198,89,206,214,245,53,183,18,218,112] := Semantic07Read01Part0
theorem Semantic07Coefficient02 : Semantic07Coefficients ⟨2,by omega⟩ = (word 1112321710 2143024796 180337407 1056580247 0 0 0 0) := by rfl
theorem Semantic07Read02Part0 : slice proofBytes 3379 16 = AspisRefine.Pinned.octets [174,174,76,66,156,246,187,127,255,186,191,10,151,34,250,62] := by
  rw [← slice_slice proofBytes 3120 1024 259 16 (by omega), segmentRead005]
  simp only [slice, segment005, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic07Word02 : slice proofBytes 3379 16 = AspisRefine.Pinned.octets [174,174,76,66,156,246,187,127,255,186,191,10,151,34,250,62] := Semantic07Read02Part0
theorem Semantic07Coefficient03 : Semantic07Coefficients ⟨3,by omega⟩ = (word 2066104232 1015429532 214394845 1600842722 0 0 0 0) := by rfl
theorem Semantic07Read03Part0 : slice proofBytes 3395 16 = AspisRefine.Pinned.octets [168,63,38,123,156,57,134,60,221,103,199,12,226,235,106,95] := by
  rw [← slice_slice proofBytes 3120 1024 275 16 (by omega), segmentRead005]
  simp only [slice, segment005, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic07Word03 : slice proofBytes 3395 16 = AspisRefine.Pinned.octets [168,63,38,123,156,57,134,60,221,103,199,12,226,235,106,95] := Semantic07Read03Part0
theorem Semantic07Coefficient04 : Semantic07Coefficients ⟨4,by omega⟩ = (word 361157136 443751029 1816354781 693225757 0 0 0 0) := by rfl
theorem Semantic07Read04Part0 : slice proofBytes 3411 16 = AspisRefine.Pinned.octets [16,210,134,21,117,26,115,26,221,95,67,108,29,201,81,41] := by
  rw [← slice_slice proofBytes 3120 1024 291 16 (by omega), segmentRead005]
  simp only [slice, segment005, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic07Word04 : slice proofBytes 3411 16 = AspisRefine.Pinned.octets [16,210,134,21,117,26,115,26,221,95,67,108,29,201,81,41] := Semantic07Read04Part0
theorem Semantic07Coefficient05 : Semantic07Coefficients ⟨5,by omega⟩ = (word 1043612392 1626536415 437990583 1530936418 0 0 0 0) := by rfl
theorem Semantic07Read05Part0 : slice proofBytes 3427 16 = AspisRefine.Pinned.octets [232,66,52,62,223,249,242,96,183,52,27,26,98,60,64,91] := by
  rw [← slice_slice proofBytes 3120 1024 307 16 (by omega), segmentRead005]
  simp only [slice, segment005, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic07Word05 : slice proofBytes 3427 16 = AspisRefine.Pinned.octets [232,66,52,62,223,249,242,96,183,52,27,26,98,60,64,91] := Semantic07Read05Part0
theorem Semantic07Coefficient06 : Semantic07Coefficients ⟨6,by omega⟩ = (word 1717280443 356864862 2062724505 1603638330 0 0 0 0) := by rfl
theorem Semantic07Read06Part0 : slice proofBytes 3443 16 = AspisRefine.Pinned.octets [187,158,91,102,94,83,69,21,153,173,242,122,58,148,149,95] := by
  rw [← slice_slice proofBytes 3120 1024 323 16 (by omega), segmentRead005]
  simp only [slice, segment005, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic07Word06 : slice proofBytes 3443 16 = AspisRefine.Pinned.octets [187,158,91,102,94,83,69,21,153,173,242,122,58,148,149,95] := Semantic07Read06Part0
theorem Semantic07Coefficient07 : Semantic07Coefficients ⟨7,by omega⟩ = (word 576622255 1171868167 567844871 735599593 0 0 0 0) := by rfl
theorem Semantic07Read07Part0 : slice proofBytes 3459 16 = AspisRefine.Pinned.octets [175,142,94,34,7,74,217,69,7,160,216,33,233,91,216,43] := by
  rw [← slice_slice proofBytes 3120 1024 339 16 (by omega), segmentRead005]
  simp only [slice, segment005, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic07Word07 : slice proofBytes 3459 16 = AspisRefine.Pinned.octets [175,142,94,34,7,74,217,69,7,160,216,33,233,91,216,43] := Semantic07Read07Part0
theorem Semantic07Coefficient08 : Semantic07Coefficients ⟨8,by omega⟩ = (word 1078761486 550698427 1927682891 1968412750 0 0 0 0) := by rfl
theorem Semantic07Read08Part0 : slice proofBytes 3475 16 = AspisRefine.Pinned.octets [14,152,76,64,187,253,210,32,75,27,230,114,78,152,83,117] := by
  rw [← slice_slice proofBytes 3120 1024 355 16 (by omega), segmentRead005]
  simp only [slice, segment005, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic07Word08 : slice proofBytes 3475 16 = AspisRefine.Pinned.octets [14,152,76,64,187,253,210,32,75,27,230,114,78,152,83,117] := Semantic07Read08Part0
theorem Semantic07Coefficient09 : Semantic07Coefficients ⟨9,by omega⟩ = (word 992811421 1687478818 321727560 1782726519 0 0 0 0) := by rfl
theorem Semantic07Read09Part0 : slice proofBytes 3491 16 = AspisRefine.Pinned.octets [157,25,45,59,34,226,148,100,72,44,45,19,119,63,66,106] := by
  rw [← slice_slice proofBytes 3120 1024 371 16 (by omega), segmentRead005]
  simp only [slice, segment005, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic07Word09 : slice proofBytes 3491 16 = AspisRefine.Pinned.octets [157,25,45,59,34,226,148,100,72,44,45,19,119,63,66,106] := Semantic07Read09Part0
theorem Semantic07Coefficient10 : Semantic07Coefficients ⟨10,by omega⟩ = (word 1673383475 12545277 1901703027 1675230645 0 0 0 0) := by rfl
theorem Semantic07Read10Part0 : slice proofBytes 3507 16 = AspisRefine.Pinned.octets [51,206,189,99,253,108,191,0,115,175,89,113,181,253,217,99] := by
  rw [← slice_slice proofBytes 3120 1024 387 16 (by omega), segmentRead005]
  simp only [slice, segment005, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic07Word10 : slice proofBytes 3507 16 = AspisRefine.Pinned.octets [51,206,189,99,253,108,191,0,115,175,89,113,181,253,217,99] := Semantic07Read10Part0
theorem Semantic07Coefficient11 : Semantic07Coefficients ⟨11,by omega⟩ = (word 859840845 58542493 1766420563 366866474 0 0 0 0) := by rfl
theorem Semantic07Read11Part0 : slice proofBytes 3523 16 = AspisRefine.Pinned.octets [77,33,64,51,157,73,125,3,83,112,73,105,42,240,221,21] := by
  rw [← slice_slice proofBytes 3120 1024 403 16 (by omega), segmentRead005]
  simp only [slice, segment005, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic07Word11 : slice proofBytes 3523 16 = AspisRefine.Pinned.octets [77,33,64,51,157,73,125,3,83,112,73,105,42,240,221,21] := Semantic07Read11Part0
theorem Semantic07Coefficient12 : Semantic07Coefficients ⟨12,by omega⟩ = (word 428811946 166060799 782938927 974254465 0 0 0 0) := by rfl
theorem Semantic07Read12Part0 : slice proofBytes 3539 16 = AspisRefine.Pinned.octets [170,38,143,25,255,226,229,9,47,179,170,46,129,241,17,58] := by
  rw [← slice_slice proofBytes 3120 1024 419 16 (by omega), segmentRead005]
  simp only [slice, segment005, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic07Word12 : slice proofBytes 3539 16 = AspisRefine.Pinned.octets [170,38,143,25,255,226,229,9,47,179,170,46,129,241,17,58] := Semantic07Read12Part0
theorem Semantic07Coefficient13 : Semantic07Coefficients ⟨13,by omega⟩ = (word 2086688986 1987576476 1080110244 918811811 0 0 0 0) := by rfl
theorem Semantic07Read13Part0 : slice proofBytes 3555 16 = AspisRefine.Pinned.octets [218,88,96,124,156,2,120,118,164,44,97,64,163,244,195,54] := by
  rw [← slice_slice proofBytes 3120 1024 435 16 (by omega), segmentRead005]
  simp only [slice, segment005, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic07Word13 : slice proofBytes 3555 16 = AspisRefine.Pinned.octets [218,88,96,124,156,2,120,118,164,44,97,64,163,244,195,54] := Semantic07Read13Part0
theorem Semantic07Coefficient14 : Semantic07Coefficients ⟨14,by omega⟩ = (word 643674845 1665370124 1437512929 494563189 0 0 0 0) := by rfl
theorem Semantic07Read14Part0 : slice proofBytes 3571 16 = AspisRefine.Pinned.octets [221,178,93,38,12,136,67,99,225,180,174,85,117,111,122,29] := by
  rw [← slice_slice proofBytes 3120 1024 451 16 (by omega), segmentRead005]
  simp only [slice, segment005, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic07Word14 : slice proofBytes 3571 16 = AspisRefine.Pinned.octets [221,178,93,38,12,136,67,99,225,180,174,85,117,111,122,29] := Semantic07Read14Part0
theorem Semantic07Coefficient15 : Semantic07Coefficients ⟨15,by omega⟩ = (word 1644677153 1543832673 1612974658 1134692933 0 0 0 0) := by rfl
theorem Semantic07Read15Part0 : slice proofBytes 3587 16 = AspisRefine.Pinned.octets [33,200,7,98,97,4,5,92,66,10,36,96,69,10,162,67] := by
  rw [← slice_slice proofBytes 3120 1024 467 16 (by omega), segmentRead005]
  simp only [slice, segment005, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic07Word15 : slice proofBytes 3587 16 = AspisRefine.Pinned.octets [33,200,7,98,97,4,5,92,66,10,36,96,69,10,162,67] := Semantic07Read15Part0
theorem Semantic07Coefficient16 : Semantic07Coefficients ⟨16,by omega⟩ = (word 297599923 1037637049 1255194910 759558859 0 0 0 0) := by rfl
theorem Semantic07Read16Part0 : slice proofBytes 3603 16 = AspisRefine.Pinned.octets [179,3,189,17,185,21,217,61,30,193,208,74,203,242,69,45] := by
  rw [← slice_slice proofBytes 3120 1024 483 16 (by omega), segmentRead005]
  simp only [slice, segment005, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic07Word16 : slice proofBytes 3603 16 = AspisRefine.Pinned.octets [179,3,189,17,185,21,217,61,30,193,208,74,203,242,69,45] := Semantic07Read16Part0
theorem Semantic07Coefficient17 : Semantic07Coefficients ⟨17,by omega⟩ = (word 1636466547 1085092764 2043039656 551838052 0 0 0 0) := by rfl
theorem Semantic07Read17Part0 : slice proofBytes 3619 16 = AspisRefine.Pinned.octets [115,127,138,97,156,51,173,64,168,79,198,121,100,97,228,32] := by
  rw [← slice_slice proofBytes 3120 1024 499 16 (by omega), segmentRead005]
  simp only [slice, segment005, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic07Word17 : slice proofBytes 3619 16 = AspisRefine.Pinned.octets [115,127,138,97,156,51,173,64,168,79,198,121,100,97,228,32] := Semantic07Read17Part0
theorem Semantic07Coefficient18 : Semantic07Coefficients ⟨18,by omega⟩ = (word 2126126311 1985953020 1740592441 1944629575 0 0 0 0) := by rfl
theorem Semantic07Read18Part0 : slice proofBytes 3635 16 = AspisRefine.Pinned.octets [231,28,186,126,252,60,95,118,57,85,191,103,71,177,232,115] := by
  rw [← slice_slice proofBytes 3120 1024 515 16 (by omega), segmentRead005]
  simp only [slice, segment005, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic07Word18 : slice proofBytes 3635 16 = AspisRefine.Pinned.octets [231,28,186,126,252,60,95,118,57,85,191,103,71,177,232,115] := Semantic07Read18Part0
theorem Semantic07Coefficient19 : Semantic07Coefficients ⟨19,by omega⟩ = (word 1282330808 1661327974 1968839366 1502856270 0 0 0 0) := by rfl
theorem Semantic07Read19Part0 : slice proofBytes 3651 16 = AspisRefine.Pinned.octets [184,208,110,76,102,218,5,99,198,26,90,117,78,196,147,89] := by
  rw [← slice_slice proofBytes 3120 1024 531 16 (by omega), segmentRead005]
  simp only [slice, segment005, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic07Word19 : slice proofBytes 3651 16 = AspisRefine.Pinned.octets [184,208,110,76,102,218,5,99,198,26,90,117,78,196,147,89] := Semantic07Read19Part0
theorem Semantic07Coefficient20 : Semantic07Coefficients ⟨20,by omega⟩ = (word 267077678 1115348531 1683779904 285854876 0 0 0 0) := by rfl
theorem Semantic07Read20Part0 : slice proofBytes 3667 16 = AspisRefine.Pinned.octets [46,72,235,15,51,222,122,66,64,113,92,100,156,204,9,17] := by
  rw [← slice_slice proofBytes 3120 1024 547 16 (by omega), segmentRead005]
  simp only [slice, segment005, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic07Word20 : slice proofBytes 3667 16 = AspisRefine.Pinned.octets [46,72,235,15,51,222,122,66,64,113,92,100,156,204,9,17] := Semantic07Read20Part0
theorem Semantic07Coefficient21 : Semantic07Coefficients ⟨21,by omega⟩ = (word 351354606 1462844177 1186749758 627528681 0 0 0 0) := by rfl
theorem Semantic07Read21Part0 : slice proofBytes 3683 16 = AspisRefine.Pinned.octets [238,62,241,20,17,59,49,87,62,93,188,70,233,83,103,37] := by
  rw [← slice_slice proofBytes 3120 1024 563 16 (by omega), segmentRead005]
  simp only [slice, segment005, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic07Word21 : slice proofBytes 3683 16 = AspisRefine.Pinned.octets [238,62,241,20,17,59,49,87,62,93,188,70,233,83,103,37] := Semantic07Read21Part0
theorem Semantic07Coefficient22 : Semantic07Coefficients ⟨22,by omega⟩ = (word 1599576339 1807046506 1132561045 746036202 0 0 0 0) := by rfl
theorem Semantic07Read22Part0 : slice proofBytes 3699 16 = AspisRefine.Pinned.octets [19,153,87,95,106,87,181,107,149,130,129,67,234,155,119,44] := by
  rw [← slice_slice proofBytes 3120 1024 579 16 (by omega), segmentRead005]
  simp only [slice, segment005, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic07Word22 : slice proofBytes 3699 16 = AspisRefine.Pinned.octets [19,153,87,95,106,87,181,107,149,130,129,67,234,155,119,44] := Semantic07Read22Part0
theorem Semantic07Coefficient23 : Semantic07Coefficients ⟨23,by omega⟩ = (word 2003613167 1572957737 1504829318 1833295296 0 0 0 0) := by rfl
theorem Semantic07Read23Part0 : slice proofBytes 3715 16 = AspisRefine.Pinned.octets [239,181,108,119,41,110,193,93,134,223,177,89,192,221,69,109] := by
  rw [← slice_slice proofBytes 3120 1024 595 16 (by omega), segmentRead005]
  simp only [slice, segment005, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic07Word23 : slice proofBytes 3715 16 = AspisRefine.Pinned.octets [239,181,108,119,41,110,193,93,134,223,177,89,192,221,69,109] := Semantic07Read23Part0
theorem Semantic07Coefficient24 : Semantic07Coefficients ⟨24,by omega⟩ = (word 1295677263 1928114681 323872920 907080793 0 0 0 0) := by rfl
theorem Semantic07Read24Part0 : slice proofBytes 3731 16 = AspisRefine.Pinned.octets [79,119,58,77,249,177,236,114,152,232,77,19,89,244,16,54] := by
  rw [← slice_slice proofBytes 3120 1024 611 16 (by omega), segmentRead005]
  simp only [slice, segment005, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic07Word24 : slice proofBytes 3731 16 = AspisRefine.Pinned.octets [79,119,58,77,249,177,236,114,152,232,77,19,89,244,16,54] := Semantic07Read24Part0
theorem Semantic07Coefficient25 : Semantic07Coefficients ⟨25,by omega⟩ = (word 7573269 520954101 642012173 1779066710 0 0 0 0) := by rfl
theorem Semantic07Read25Part0 : slice proofBytes 3747 16 = AspisRefine.Pinned.octets [21,143,115,0,245,32,13,31,13,84,68,38,86,103,10,106] := by
  rw [← slice_slice proofBytes 3120 1024 627 16 (by omega), segmentRead005]
  simp only [slice, segment005, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic07Word25 : slice proofBytes 3747 16 = AspisRefine.Pinned.octets [21,143,115,0,245,32,13,31,13,84,68,38,86,103,10,106] := Semantic07Read25Part0
theorem Semantic07Coefficient26 : Semantic07Coefficients ⟨26,by omega⟩ = (word 1818394226 1833520017 851826522 843879552 0 0 0 0) := by rfl
theorem Semantic07Read26Part0 : slice proofBytes 3763 16 = AspisRefine.Pinned.octets [114,126,98,108,145,75,73,109,90,215,197,50,128,148,76,50] := by
  rw [← slice_slice proofBytes 3120 1024 643 16 (by omega), segmentRead005]
  simp only [slice, segment005, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic07Word26 : slice proofBytes 3763 16 = AspisRefine.Pinned.octets [114,126,98,108,145,75,73,109,90,215,197,50,128,148,76,50] := Semantic07Read26Part0
theorem Semantic07Coefficient27 : Semantic07Coefficients ⟨27,by omega⟩ = (word 1615242411 84417731 1298373659 1905429711 0 0 0 0) := by rfl
theorem Semantic07Read27Part0 : slice proofBytes 3779 16 = AspisRefine.Pinned.octets [171,164,70,96,195,28,8,5,27,156,99,77,207,140,146,113] := by
  rw [← slice_slice proofBytes 3120 1024 659 16 (by omega), segmentRead005]
  simp only [slice, segment005, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Semantic07Word27 : slice proofBytes 3779 16 = AspisRefine.Pinned.octets [171,164,70,96,195,28,8,5,27,156,99,77,207,140,146,113] := Semantic07Read27Part0
attribute [local irreducible] proofBytes
theorem Semantic07CompactRead : slice proofBytes 3347 448 = HonestCompactValues.compactValues Semantic07Low := by
  apply eq_from_slices 28 16
  · rw [AspisOneTx.slice_length proofBytes 3347 448 (by rw [proofBytes_length]; omega)]
  · rw [HonestCompactValues.compactValues_length]
  · intro k hk
    interval_cases k
    · rw [slice_slice proofBytes 3347 448 0 16 (by omega),HonestCompactValues.compactValues_slice Semantic07Low ⟨0,by omega⟩,Semantic07Word00,compact_low_coordinates]
      change AspisRefine.Pinned.octets [54,9,231,14,24,144,179,60,127,168,221,49,173,2,1,36] = ExactLeafFieldCodec.encodeQM31 (Semantic07Coefficients ⟨0,by omega⟩).re
      rw [Semantic07Coefficient00,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 3347 448 16 16 (by omega),HonestCompactValues.compactValues_slice Semantic07Low ⟨1,by omega⟩,Semantic07Word01,compact_low_coordinates]
      change AspisRefine.Pinned.octets [216,236,191,61,198,229,198,89,206,214,245,53,183,18,218,112] = ExactLeafFieldCodec.encodeQM31 (Semantic07Coefficients ⟨1,by omega⟩).re
      rw [Semantic07Coefficient01,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 3347 448 32 16 (by omega),HonestCompactValues.compactValues_slice Semantic07Low ⟨2,by omega⟩,Semantic07Word02,compact_low_coordinates]
      change AspisRefine.Pinned.octets [174,174,76,66,156,246,187,127,255,186,191,10,151,34,250,62] = ExactLeafFieldCodec.encodeQM31 (Semantic07Coefficients ⟨2,by omega⟩).re
      rw [Semantic07Coefficient02,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 3347 448 48 16 (by omega),HonestCompactValues.compactValues_slice Semantic07Low ⟨3,by omega⟩,Semantic07Word03,compact_low_coordinates]
      change AspisRefine.Pinned.octets [168,63,38,123,156,57,134,60,221,103,199,12,226,235,106,95] = ExactLeafFieldCodec.encodeQM31 (Semantic07Coefficients ⟨3,by omega⟩).re
      rw [Semantic07Coefficient03,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 3347 448 64 16 (by omega),HonestCompactValues.compactValues_slice Semantic07Low ⟨4,by omega⟩,Semantic07Word04,compact_low_coordinates]
      change AspisRefine.Pinned.octets [16,210,134,21,117,26,115,26,221,95,67,108,29,201,81,41] = ExactLeafFieldCodec.encodeQM31 (Semantic07Coefficients ⟨4,by omega⟩).re
      rw [Semantic07Coefficient04,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 3347 448 80 16 (by omega),HonestCompactValues.compactValues_slice Semantic07Low ⟨5,by omega⟩,Semantic07Word05,compact_low_coordinates]
      change AspisRefine.Pinned.octets [232,66,52,62,223,249,242,96,183,52,27,26,98,60,64,91] = ExactLeafFieldCodec.encodeQM31 (Semantic07Coefficients ⟨5,by omega⟩).re
      rw [Semantic07Coefficient05,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 3347 448 96 16 (by omega),HonestCompactValues.compactValues_slice Semantic07Low ⟨6,by omega⟩,Semantic07Word06,compact_low_coordinates]
      change AspisRefine.Pinned.octets [187,158,91,102,94,83,69,21,153,173,242,122,58,148,149,95] = ExactLeafFieldCodec.encodeQM31 (Semantic07Coefficients ⟨6,by omega⟩).re
      rw [Semantic07Coefficient06,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 3347 448 112 16 (by omega),HonestCompactValues.compactValues_slice Semantic07Low ⟨7,by omega⟩,Semantic07Word07,compact_low_coordinates]
      change AspisRefine.Pinned.octets [175,142,94,34,7,74,217,69,7,160,216,33,233,91,216,43] = ExactLeafFieldCodec.encodeQM31 (Semantic07Coefficients ⟨7,by omega⟩).re
      rw [Semantic07Coefficient07,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 3347 448 128 16 (by omega),HonestCompactValues.compactValues_slice Semantic07Low ⟨8,by omega⟩,Semantic07Word08,compact_low_coordinates]
      change AspisRefine.Pinned.octets [14,152,76,64,187,253,210,32,75,27,230,114,78,152,83,117] = ExactLeafFieldCodec.encodeQM31 (Semantic07Coefficients ⟨8,by omega⟩).re
      rw [Semantic07Coefficient08,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 3347 448 144 16 (by omega),HonestCompactValues.compactValues_slice Semantic07Low ⟨9,by omega⟩,Semantic07Word09,compact_low_coordinates]
      change AspisRefine.Pinned.octets [157,25,45,59,34,226,148,100,72,44,45,19,119,63,66,106] = ExactLeafFieldCodec.encodeQM31 (Semantic07Coefficients ⟨9,by omega⟩).re
      rw [Semantic07Coefficient09,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 3347 448 160 16 (by omega),HonestCompactValues.compactValues_slice Semantic07Low ⟨10,by omega⟩,Semantic07Word10,compact_low_coordinates]
      change AspisRefine.Pinned.octets [51,206,189,99,253,108,191,0,115,175,89,113,181,253,217,99] = ExactLeafFieldCodec.encodeQM31 (Semantic07Coefficients ⟨10,by omega⟩).re
      rw [Semantic07Coefficient10,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 3347 448 176 16 (by omega),HonestCompactValues.compactValues_slice Semantic07Low ⟨11,by omega⟩,Semantic07Word11,compact_low_coordinates]
      change AspisRefine.Pinned.octets [77,33,64,51,157,73,125,3,83,112,73,105,42,240,221,21] = ExactLeafFieldCodec.encodeQM31 (Semantic07Coefficients ⟨11,by omega⟩).re
      rw [Semantic07Coefficient11,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 3347 448 192 16 (by omega),HonestCompactValues.compactValues_slice Semantic07Low ⟨12,by omega⟩,Semantic07Word12,compact_low_coordinates]
      change AspisRefine.Pinned.octets [170,38,143,25,255,226,229,9,47,179,170,46,129,241,17,58] = ExactLeafFieldCodec.encodeQM31 (Semantic07Coefficients ⟨12,by omega⟩).re
      rw [Semantic07Coefficient12,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 3347 448 208 16 (by omega),HonestCompactValues.compactValues_slice Semantic07Low ⟨13,by omega⟩,Semantic07Word13,compact_low_coordinates]
      change AspisRefine.Pinned.octets [218,88,96,124,156,2,120,118,164,44,97,64,163,244,195,54] = ExactLeafFieldCodec.encodeQM31 (Semantic07Coefficients ⟨13,by omega⟩).re
      rw [Semantic07Coefficient13,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 3347 448 224 16 (by omega),HonestCompactValues.compactValues_slice Semantic07Low ⟨14,by omega⟩,Semantic07Word14,compact_low_coordinates]
      change AspisRefine.Pinned.octets [221,178,93,38,12,136,67,99,225,180,174,85,117,111,122,29] = ExactLeafFieldCodec.encodeQM31 (Semantic07Coefficients ⟨14,by omega⟩).re
      rw [Semantic07Coefficient14,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 3347 448 240 16 (by omega),HonestCompactValues.compactValues_slice Semantic07Low ⟨15,by omega⟩,Semantic07Word15,compact_low_coordinates]
      change AspisRefine.Pinned.octets [33,200,7,98,97,4,5,92,66,10,36,96,69,10,162,67] = ExactLeafFieldCodec.encodeQM31 (Semantic07Coefficients ⟨15,by omega⟩).re
      rw [Semantic07Coefficient15,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 3347 448 256 16 (by omega),HonestCompactValues.compactValues_slice Semantic07Low ⟨16,by omega⟩,Semantic07Word16,compact_low_coordinates]
      change AspisRefine.Pinned.octets [179,3,189,17,185,21,217,61,30,193,208,74,203,242,69,45] = ExactLeafFieldCodec.encodeQM31 (Semantic07Coefficients ⟨16,by omega⟩).re
      rw [Semantic07Coefficient16,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 3347 448 272 16 (by omega),HonestCompactValues.compactValues_slice Semantic07Low ⟨17,by omega⟩,Semantic07Word17,compact_low_coordinates]
      change AspisRefine.Pinned.octets [115,127,138,97,156,51,173,64,168,79,198,121,100,97,228,32] = ExactLeafFieldCodec.encodeQM31 (Semantic07Coefficients ⟨17,by omega⟩).re
      rw [Semantic07Coefficient17,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 3347 448 288 16 (by omega),HonestCompactValues.compactValues_slice Semantic07Low ⟨18,by omega⟩,Semantic07Word18,compact_low_coordinates]
      change AspisRefine.Pinned.octets [231,28,186,126,252,60,95,118,57,85,191,103,71,177,232,115] = ExactLeafFieldCodec.encodeQM31 (Semantic07Coefficients ⟨18,by omega⟩).re
      rw [Semantic07Coefficient18,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 3347 448 304 16 (by omega),HonestCompactValues.compactValues_slice Semantic07Low ⟨19,by omega⟩,Semantic07Word19,compact_low_coordinates]
      change AspisRefine.Pinned.octets [184,208,110,76,102,218,5,99,198,26,90,117,78,196,147,89] = ExactLeafFieldCodec.encodeQM31 (Semantic07Coefficients ⟨19,by omega⟩).re
      rw [Semantic07Coefficient19,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 3347 448 320 16 (by omega),HonestCompactValues.compactValues_slice Semantic07Low ⟨20,by omega⟩,Semantic07Word20,compact_low_coordinates]
      change AspisRefine.Pinned.octets [46,72,235,15,51,222,122,66,64,113,92,100,156,204,9,17] = ExactLeafFieldCodec.encodeQM31 (Semantic07Coefficients ⟨20,by omega⟩).re
      rw [Semantic07Coefficient20,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 3347 448 336 16 (by omega),HonestCompactValues.compactValues_slice Semantic07Low ⟨21,by omega⟩,Semantic07Word21,compact_low_coordinates]
      change AspisRefine.Pinned.octets [238,62,241,20,17,59,49,87,62,93,188,70,233,83,103,37] = ExactLeafFieldCodec.encodeQM31 (Semantic07Coefficients ⟨21,by omega⟩).re
      rw [Semantic07Coefficient21,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 3347 448 352 16 (by omega),HonestCompactValues.compactValues_slice Semantic07Low ⟨22,by omega⟩,Semantic07Word22,compact_low_coordinates]
      change AspisRefine.Pinned.octets [19,153,87,95,106,87,181,107,149,130,129,67,234,155,119,44] = ExactLeafFieldCodec.encodeQM31 (Semantic07Coefficients ⟨22,by omega⟩).re
      rw [Semantic07Coefficient22,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 3347 448 368 16 (by omega),HonestCompactValues.compactValues_slice Semantic07Low ⟨23,by omega⟩,Semantic07Word23,compact_low_coordinates]
      change AspisRefine.Pinned.octets [239,181,108,119,41,110,193,93,134,223,177,89,192,221,69,109] = ExactLeafFieldCodec.encodeQM31 (Semantic07Coefficients ⟨23,by omega⟩).re
      rw [Semantic07Coefficient23,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 3347 448 384 16 (by omega),HonestCompactValues.compactValues_slice Semantic07Low ⟨24,by omega⟩,Semantic07Word24,compact_low_coordinates]
      change AspisRefine.Pinned.octets [79,119,58,77,249,177,236,114,152,232,77,19,89,244,16,54] = ExactLeafFieldCodec.encodeQM31 (Semantic07Coefficients ⟨24,by omega⟩).re
      rw [Semantic07Coefficient24,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 3347 448 400 16 (by omega),HonestCompactValues.compactValues_slice Semantic07Low ⟨25,by omega⟩,Semantic07Word25,compact_low_coordinates]
      change AspisRefine.Pinned.octets [21,143,115,0,245,32,13,31,13,84,68,38,86,103,10,106] = ExactLeafFieldCodec.encodeQM31 (Semantic07Coefficients ⟨25,by omega⟩).re
      rw [Semantic07Coefficient25,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 3347 448 416 16 (by omega),HonestCompactValues.compactValues_slice Semantic07Low ⟨26,by omega⟩,Semantic07Word26,compact_low_coordinates]
      change AspisRefine.Pinned.octets [114,126,98,108,145,75,73,109,90,215,197,50,128,148,76,50] = ExactLeafFieldCodec.encodeQM31 (Semantic07Coefficients ⟨26,by omega⟩).re
      rw [Semantic07Coefficient26,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 3347 448 432 16 (by omega),HonestCompactValues.compactValues_slice Semantic07Low ⟨27,by omega⟩,Semantic07Word27,compact_low_coordinates]
      change AspisRefine.Pinned.octets [171,164,70,96,195,28,8,5,27,156,99,77,207,140,146,113] = ExactLeafFieldCodec.encodeQM31 (Semantic07Coefficients ⟨27,by omega⟩).re
      rw [Semantic07Coefficient27,word,encode_qm31_coordinates]
      rfl
theorem Semantic07Physical : sem22Physical = HonestCompactValues.compactValues Semantic07Low :=
  sem22Physical_read.symm.trans Semantic07CompactRead
def Semantic07Payload : SemanticRecordCodec.RowPayload ⟨22,by omega⟩ :=
  ⟨.polynomial Semantic07Low,by change 15 ≤ 22; omega⟩

theorem Semantic07Logical : sem22Logical = SemanticRecordCodec.encode Semantic07Payload := by
  rw [sem22Logical,Semantic07Physical,HonestCompactValues.compactValues_expand]
  change HonestCompactRows.header 22 ++ FixedWidthDecoder.encode SemanticCoefficientCodec.encodeLow Semantic07Low =
    RecordFrameCodec.frame 2 (SemanticCoefficientCodec.encodeCoefficients Semantic07Low)
  rw [RecordFrameCodec.frame,SemanticCoefficientCodec.encodeCoefficients_length]
  rfl

theorem Semantic07PolynomialModel : SemanticCoefficientCodec.polynomial Semantic07Low =
    OpeningPolynomialView.polynomial Semantic07Coefficients := by rfl

theorem Semantic07Decode : SemanticRecordCodec.decode ⟨22,by omega⟩ (rowBytes pinnedParsed 22) =
    some Semantic07Payload := by
  rw [rowBytes,ite_eq_left (by omega : (22:Nat)<27),pinned_semantic_rows]
  change SemanticRecordCodec.decode ⟨22,by omega⟩ sem22Logical = _
  rw [Semantic07Logical]
  exact SemanticRecordCodec.decode_encode Semantic07Payload
#print axioms Semantic07CompactRead
#print axioms Semantic07Logical
#print axioms Semantic07Decode
end AspisRefine.PinnedArithmetic
