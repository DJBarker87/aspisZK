import AspisPinnedArithmeticGammaSum4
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
def GammaSum4Low : Fin 29 → SemanticCoefficientCodec.LowWide := fun i => ⟨GammaSum4Coefficients i,by fin_cases i <;> rfl⟩
theorem GammaSum4Coefficient00 : GammaSum4Coefficients ⟨0,by omega⟩ = (word 1486457510 1904852402 2120503604 117789814 0 0 0 0) := by rfl
theorem GammaSum4Read00Part0 : slice proofBytes 6567 16 = AspisRefine.Pinned.octets [166,138,153,88,178,189,137,113,52,81,100,126,118,84,5,7] := by
  rw [← slice_slice proofBytes 6192 1024 375 16 (by omega), segmentRead008]
  simp only [slice, segment008, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem GammaSum4Word00 : slice proofBytes 6567 16 = AspisRefine.Pinned.octets [166,138,153,88,178,189,137,113,52,81,100,126,118,84,5,7] := by
  rw [GammaSum4Read00Part0]
  all_goals rfl
theorem GammaSum4Coefficient01 : GammaSum4Coefficients ⟨1,by omega⟩ = (word 821613324 185910463 212766978 770425532 0 0 0 0) := by rfl
theorem GammaSum4Read01Part0 : slice proofBytes 6583 16 = AspisRefine.Pinned.octets [12,211,248,48,191,196,20,11,2,145,174,12,188,194,235,45] := by
  rw [← slice_slice proofBytes 6192 1024 391 16 (by omega), segmentRead008]
  simp only [slice, segment008, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem GammaSum4Word01 : slice proofBytes 6583 16 = AspisRefine.Pinned.octets [12,211,248,48,191,196,20,11,2,145,174,12,188,194,235,45] := by
  rw [GammaSum4Read01Part0]
  all_goals rfl
theorem GammaSum4Coefficient02 : GammaSum4Coefficients ⟨2,by omega⟩ = (word 1984423823 1328771331 755383177 456042778 0 0 0 0) := by rfl
theorem GammaSum4Read02Part0 : slice proofBytes 6599 16 = AspisRefine.Pinned.octets [143,231,71,118,3,113,51,79,137,59,6,45,26,169,46,27] := by
  rw [← slice_slice proofBytes 6192 1024 407 16 (by omega), segmentRead008]
  simp only [slice, segment008, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem GammaSum4Word02 : slice proofBytes 6599 16 = AspisRefine.Pinned.octets [143,231,71,118,3,113,51,79,137,59,6,45,26,169,46,27] := by
  rw [GammaSum4Read02Part0]
  all_goals rfl
theorem GammaSum4Coefficient03 : GammaSum4Coefficients ⟨3,by omega⟩ = (word 1131313772 870649319 261885975 2061885552 0 0 0 0) := by rfl
theorem GammaSum4Read03Part0 : slice proofBytes 6615 16 = AspisRefine.Pinned.octets [108,122,110,67,231,13,229,51,23,16,156,15,112,224,229,122] := by
  rw [← slice_slice proofBytes 6192 1024 423 16 (by omega), segmentRead008]
  simp only [slice, segment008, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem GammaSum4Word03 : slice proofBytes 6615 16 = AspisRefine.Pinned.octets [108,122,110,67,231,13,229,51,23,16,156,15,112,224,229,122] := by
  rw [GammaSum4Read03Part0]
  all_goals rfl
theorem GammaSum4Coefficient04 : GammaSum4Coefficients ⟨4,by omega⟩ = (word 1362134316 1004833936 1233065603 1388013313 0 0 0 0) := by rfl
theorem GammaSum4Read04Part0 : slice proofBytes 6631 16 = AspisRefine.Pinned.octets [44,133,48,81,144,140,228,59,131,22,127,73,1,103,187,82] := by
  rw [← slice_slice proofBytes 6192 1024 439 16 (by omega), segmentRead008]
  simp only [slice, segment008, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem GammaSum4Word04 : slice proofBytes 6631 16 = AspisRefine.Pinned.octets [44,133,48,81,144,140,228,59,131,22,127,73,1,103,187,82] := by
  rw [GammaSum4Read04Part0]
  all_goals rfl
theorem GammaSum4Coefficient05 : GammaSum4Coefficients ⟨5,by omega⟩ = (word 1412286109 1673953715 175549938 1349347910 0 0 0 0) := by rfl
theorem GammaSum4Read05Part0 : slice proofBytes 6647 16 = AspisRefine.Pinned.octets [157,198,45,84,179,129,198,99,242,173,118,10,70,106,109,80] := by
  rw [← slice_slice proofBytes 6192 1024 455 16 (by omega), segmentRead008]
  simp only [slice, segment008, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem GammaSum4Word05 : slice proofBytes 6647 16 = AspisRefine.Pinned.octets [157,198,45,84,179,129,198,99,242,173,118,10,70,106,109,80] := by
  rw [GammaSum4Read05Part0]
  all_goals rfl
theorem GammaSum4Coefficient06 : GammaSum4Coefficients ⟨6,by omega⟩ = (word 545681703 1455677527 2115196660 462713595 0 0 0 0) := by rfl
theorem GammaSum4Read06Part0 : slice proofBytes 6663 16 = AspisRefine.Pinned.octets [39,113,134,32,87,224,195,86,244,86,19,126,251,114,148,27] := by
  rw [← slice_slice proofBytes 6192 1024 471 16 (by omega), segmentRead008]
  simp only [slice, segment008, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem GammaSum4Word06 : slice proofBytes 6663 16 = AspisRefine.Pinned.octets [39,113,134,32,87,224,195,86,244,86,19,126,251,114,148,27] := by
  rw [GammaSum4Read06Part0]
  all_goals rfl
theorem GammaSum4Coefficient07 : GammaSum4Coefficients ⟨7,by omega⟩ = (word 242264233 760687187 905410990 811070889 0 0 0 0) := by rfl
theorem GammaSum4Read07Part0 : slice proofBytes 6679 16 = AspisRefine.Pinned.octets [169,168,112,14,83,42,87,45,174,121,247,53,169,245,87,48] := by
  rw [← slice_slice proofBytes 6192 1024 487 16 (by omega), segmentRead008]
  simp only [slice, segment008, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem GammaSum4Word07 : slice proofBytes 6679 16 = AspisRefine.Pinned.octets [169,168,112,14,83,42,87,45,174,121,247,53,169,245,87,48] := by
  rw [GammaSum4Read07Part0]
  all_goals rfl
theorem GammaSum4Coefficient08 : GammaSum4Coefficients ⟨8,by omega⟩ = (word 1138486958 1892559940 1630807183 916489649 0 0 0 0) := by rfl
theorem GammaSum4Read08Part0 : slice proofBytes 6695 16 = AspisRefine.Pinned.octets [174,238,219,67,68,44,206,112,143,36,52,97,177,133,160,54] := by
  rw [← slice_slice proofBytes 6192 1024 503 16 (by omega), segmentRead008]
  simp only [slice, segment008, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem GammaSum4Word08 : slice proofBytes 6695 16 = AspisRefine.Pinned.octets [174,238,219,67,68,44,206,112,143,36,52,97,177,133,160,54] := by
  rw [GammaSum4Read08Part0]
  all_goals rfl
theorem GammaSum4Coefficient09 : GammaSum4Coefficients ⟨9,by omega⟩ = (word 1054011620 353760142 676491422 521397192 0 0 0 0) := by rfl
theorem GammaSum4Read09Part0 : slice proofBytes 6711 16 = AspisRefine.Pinned.octets [228,240,210,62,142,243,21,21,158,112,82,40,200,227,19,31] := by
  rw [← slice_slice proofBytes 6192 1024 519 16 (by omega), segmentRead008]
  simp only [slice, segment008, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem GammaSum4Word09 : slice proofBytes 6711 16 = AspisRefine.Pinned.octets [228,240,210,62,142,243,21,21,158,112,82,40,200,227,19,31] := by
  rw [GammaSum4Read09Part0]
  all_goals rfl
theorem GammaSum4Coefficient10 : GammaSum4Coefficients ⟨10,by omega⟩ = (word 909146538 465830307 2113475418 1383696694 0 0 0 0) := by rfl
theorem GammaSum4Read10Part0 : slice proofBytes 6727 16 = AspisRefine.Pinned.octets [170,121,48,54,163,1,196,27,90,19,249,125,54,137,121,82] := by
  rw [← slice_slice proofBytes 6192 1024 535 16 (by omega), segmentRead008]
  simp only [slice, segment008, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem GammaSum4Word10 : slice proofBytes 6727 16 = AspisRefine.Pinned.octets [170,121,48,54,163,1,196,27,90,19,249,125,54,137,121,82] := by
  rw [GammaSum4Read10Part0]
  all_goals rfl
theorem GammaSum4Coefficient11 : GammaSum4Coefficients ⟨11,by omega⟩ = (word 1507770454 974438142 1644348656 292097028 0 0 0 0) := by rfl
theorem GammaSum4Read11Part0 : slice proofBytes 6743 16 = AspisRefine.Pinned.octets [86,192,222,89,254,190,20,58,240,196,2,98,4,12,105,17] := by
  rw [← slice_slice proofBytes 6192 1024 551 16 (by omega), segmentRead008]
  simp only [slice, segment008, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem GammaSum4Word11 : slice proofBytes 6743 16 = AspisRefine.Pinned.octets [86,192,222,89,254,190,20,58,240,196,2,98,4,12,105,17] := by
  rw [GammaSum4Read11Part0]
  all_goals rfl
theorem GammaSum4Coefficient12 : GammaSum4Coefficients ⟨12,by omega⟩ = (word 1001845913 217757797 871571971 384312640 0 0 0 0) := by rfl
theorem GammaSum4Read12Part0 : slice proofBytes 6759 16 = AspisRefine.Pinned.octets [153,244,182,59,101,184,250,12,3,34,243,51,64,37,232,22] := by
  rw [← slice_slice proofBytes 6192 1024 567 16 (by omega), segmentRead008]
  simp only [slice, segment008, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem GammaSum4Word12 : slice proofBytes 6759 16 = AspisRefine.Pinned.octets [153,244,182,59,101,184,250,12,3,34,243,51,64,37,232,22] := by
  rw [GammaSum4Read12Part0]
  all_goals rfl
theorem GammaSum4Coefficient13 : GammaSum4Coefficients ⟨13,by omega⟩ = (word 1290541723 63721072 789504369 899654040 0 0 0 0) := by rfl
theorem GammaSum4Read13Part0 : slice proofBytes 6775 16 = AspisRefine.Pinned.octets [155,26,236,76,112,78,204,3,113,225,14,47,152,161,159,53] := by
  rw [← slice_slice proofBytes 6192 1024 583 16 (by omega), segmentRead008]
  simp only [slice, segment008, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem GammaSum4Word13 : slice proofBytes 6775 16 = AspisRefine.Pinned.octets [155,26,236,76,112,78,204,3,113,225,14,47,152,161,159,53] := by
  rw [GammaSum4Read13Part0]
  all_goals rfl
theorem GammaSum4Coefficient14 : GammaSum4Coefficients ⟨14,by omega⟩ = (word 805888598 2014899200 898410709 1514810846 0 0 0 0) := by rfl
theorem GammaSum4Read14Part0 : slice proofBytes 6791 16 = AspisRefine.Pinned.octets [86,226,8,48,0,236,24,120,213,168,140,53,222,45,74,90] := by
  rw [← slice_slice proofBytes 6192 1024 599 16 (by omega), segmentRead008]
  simp only [slice, segment008, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem GammaSum4Word14 : slice proofBytes 6791 16 = AspisRefine.Pinned.octets [86,226,8,48,0,236,24,120,213,168,140,53,222,45,74,90] := by
  rw [GammaSum4Read14Part0]
  all_goals rfl
theorem GammaSum4Coefficient15 : GammaSum4Coefficients ⟨15,by omega⟩ = (word 929627748 1697419414 350511157 1182170864 0 0 0 0) := by rfl
theorem GammaSum4Read15Part0 : slice proofBytes 6807 16 = AspisRefine.Pinned.octets [100,254,104,55,150,144,44,101,53,96,228,20,240,126,118,70] := by
  rw [← slice_slice proofBytes 6192 1024 615 16 (by omega), segmentRead008]
  simp only [slice, segment008, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem GammaSum4Word15 : slice proofBytes 6807 16 = AspisRefine.Pinned.octets [100,254,104,55,150,144,44,101,53,96,228,20,240,126,118,70] := by
  rw [GammaSum4Read15Part0]
  all_goals rfl
theorem GammaSum4Coefficient16 : GammaSum4Coefficients ⟨16,by omega⟩ = (word 1542281219 910829405 1829653516 284199569 0 0 0 0) := by rfl
theorem GammaSum4Read16Part0 : slice proofBytes 6823 16 = AspisRefine.Pinned.octets [3,88,237,91,93,39,74,54,12,76,14,109,145,138,240,16] := by
  rw [← slice_slice proofBytes 6192 1024 631 16 (by omega), segmentRead008]
  simp only [slice, segment008, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem GammaSum4Word16 : slice proofBytes 6823 16 = AspisRefine.Pinned.octets [3,88,237,91,93,39,74,54,12,76,14,109,145,138,240,16] := by
  rw [GammaSum4Read16Part0]
  all_goals rfl
theorem GammaSum4Coefficient17 : GammaSum4Coefficients ⟨17,by omega⟩ = (word 863147121 1027359184 480019657 875055345 0 0 0 0) := by rfl
theorem GammaSum4Read17Part0 : slice proofBytes 6839 16 = AspisRefine.Pinned.octets [113,148,114,51,208,65,60,61,201,132,156,28,241,72,40,52] := by
  rw [← slice_slice proofBytes 6192 1024 647 16 (by omega), segmentRead008]
  simp only [slice, segment008, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem GammaSum4Word17 : slice proofBytes 6839 16 = AspisRefine.Pinned.octets [113,148,114,51,208,65,60,61,201,132,156,28,241,72,40,52] := by
  rw [GammaSum4Read17Part0]
  all_goals rfl
theorem GammaSum4Coefficient18 : GammaSum4Coefficients ⟨18,by omega⟩ = (word 935930082 239021146 797341028 65092619 0 0 0 0) := by rfl
theorem GammaSum4Read18Part0 : slice proofBytes 6855 16 = AspisRefine.Pinned.octets [226,40,201,55,90,44,63,14,100,117,134,47,11,60,225,3] := by
  rw [← slice_slice proofBytes 6192 1024 663 16 (by omega), segmentRead008]
  simp only [slice, segment008, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem GammaSum4Word18 : slice proofBytes 6855 16 = AspisRefine.Pinned.octets [226,40,201,55,90,44,63,14,100,117,134,47,11,60,225,3] := by
  rw [GammaSum4Read18Part0]
  all_goals rfl
theorem GammaSum4Coefficient19 : GammaSum4Coefficients ⟨19,by omega⟩ = (word 40242899 874924741 1072070728 1833300030 0 0 0 0) := by rfl
theorem GammaSum4Read19Part0 : slice proofBytes 6871 16 = AspisRefine.Pinned.octets [211,14,102,2,197,74,38,52,72,128,230,63,62,240,69,109] := by
  rw [← slice_slice proofBytes 6192 1024 679 16 (by omega), segmentRead008]
  simp only [slice, segment008, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem GammaSum4Word19 : slice proofBytes 6871 16 = AspisRefine.Pinned.octets [211,14,102,2,197,74,38,52,72,128,230,63,62,240,69,109] := by
  rw [GammaSum4Read19Part0]
  all_goals rfl
theorem GammaSum4Coefficient20 : GammaSum4Coefficients ⟨20,by omega⟩ = (word 1341574040 1139129554 941407611 905947778 0 0 0 0) := by rfl
theorem GammaSum4Read20Part0 : slice proofBytes 6887 16 = AspisRefine.Pinned.octets [152,203,246,79,210,188,229,67,123,189,28,56,130,170,255,53] := by
  rw [← slice_slice proofBytes 6192 1024 695 16 (by omega), segmentRead008]
  simp only [slice, segment008, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem GammaSum4Word20 : slice proofBytes 6887 16 = AspisRefine.Pinned.octets [152,203,246,79,210,188,229,67,123,189,28,56,130,170,255,53] := by
  rw [GammaSum4Read20Part0]
  all_goals rfl
theorem GammaSum4Coefficient21 : GammaSum4Coefficients ⟨21,by omega⟩ = (word 423561222 1472080809 2117508539 1195313672 0 0 0 0) := by rfl
theorem GammaSum4Read21Part0 : slice proofBytes 6903 16 = AspisRefine.Pinned.octets [6,8,63,25,169,43,190,87,187,157,54,126,8,10,63,71] := by
  rw [← slice_slice proofBytes 6192 1024 711 16 (by omega), segmentRead008]
  simp only [slice, segment008, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem GammaSum4Word21 : slice proofBytes 6903 16 = AspisRefine.Pinned.octets [6,8,63,25,169,43,190,87,187,157,54,126,8,10,63,71] := by
  rw [GammaSum4Read21Part0]
  all_goals rfl
theorem GammaSum4Coefficient22 : GammaSum4Coefficients ⟨22,by omega⟩ = (word 730801596 1967517142 2116198602 703667139 0 0 0 0) := by rfl
theorem GammaSum4Read22Part0 : slice proofBytes 6919 16 = AspisRefine.Pinned.octets [188,37,143,43,214,237,69,117,202,160,34,126,195,27,241,41] := by
  rw [← slice_slice proofBytes 6192 1024 727 16 (by omega), segmentRead008]
  simp only [slice, segment008, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem GammaSum4Word22 : slice proofBytes 6919 16 = AspisRefine.Pinned.octets [188,37,143,43,214,237,69,117,202,160,34,126,195,27,241,41] := by
  rw [GammaSum4Read22Part0]
  all_goals rfl
theorem GammaSum4Coefficient23 : GammaSum4Coefficients ⟨23,by omega⟩ = (word 1166973072 1093691406 1952823095 1614406189 0 0 0 0) := by rfl
theorem GammaSum4Read23Part0 : slice proofBytes 6935 16 = AspisRefine.Pinned.octets [144,152,142,69,14,104,48,65,55,183,101,116,45,226,57,96] := by
  rw [← slice_slice proofBytes 6192 1024 743 16 (by omega), segmentRead008]
  simp only [slice, segment008, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem GammaSum4Word23 : slice proofBytes 6935 16 = AspisRefine.Pinned.octets [144,152,142,69,14,104,48,65,55,183,101,116,45,226,57,96] := by
  rw [GammaSum4Read23Part0]
  all_goals rfl
theorem GammaSum4Coefficient24 : GammaSum4Coefficients ⟨24,by omega⟩ = (word 870947876 2103923307 1399660802 2114686255 0 0 0 0) := by rfl
theorem GammaSum4Read24Part0 : slice proofBytes 6951 16 = AspisRefine.Pinned.octets [36,156,233,51,107,82,103,125,2,33,109,83,47,141,11,126] := by
  rw [← slice_slice proofBytes 6192 1024 759 16 (by omega), segmentRead008]
  simp only [slice, segment008, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem GammaSum4Word24 : slice proofBytes 6951 16 = AspisRefine.Pinned.octets [36,156,233,51,107,82,103,125,2,33,109,83,47,141,11,126] := by
  rw [GammaSum4Read24Part0]
  all_goals rfl
theorem GammaSum4Coefficient25 : GammaSum4Coefficients ⟨25,by omega⟩ = (word 386544591 1285086979 511121995 412592321 0 0 0 0) := by rfl
theorem GammaSum4Read25Part0 : slice proofBytes 6967 16 = AspisRefine.Pinned.octets [207,51,10,23,3,223,152,76,75,26,119,30,193,168,151,24] := by
  rw [← slice_slice proofBytes 6192 1024 775 16 (by omega), segmentRead008]
  simp only [slice, segment008, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem GammaSum4Word25 : slice proofBytes 6967 16 = AspisRefine.Pinned.octets [207,51,10,23,3,223,152,76,75,26,119,30,193,168,151,24] := by
  rw [GammaSum4Read25Part0]
  all_goals rfl
theorem GammaSum4Coefficient26 : GammaSum4Coefficients ⟨26,by omega⟩ = (word 106273103 724192376 2119290814 210268844 0 0 0 0) := by rfl
theorem GammaSum4Read26Part0 : slice proofBytes 6983 16 = AspisRefine.Pinned.octets [79,153,85,6,120,76,42,43,190,207,81,126,172,114,136,12] := by
  rw [← slice_slice proofBytes 6192 1024 791 16 (by omega), segmentRead008]
  simp only [slice, segment008, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem GammaSum4Word26 : slice proofBytes 6983 16 = AspisRefine.Pinned.octets [79,153,85,6,120,76,42,43,190,207,81,126,172,114,136,12] := by
  rw [GammaSum4Read26Part0]
  all_goals rfl
theorem GammaSum4Coefficient27 : GammaSum4Coefficients ⟨27,by omega⟩ = (word 190698791 690823757 1457169943 1784548812 0 0 0 0) := by rfl
theorem GammaSum4Read27Part0 : slice proofBytes 6999 16 = AspisRefine.Pinned.octets [39,213,93,11,77,34,45,41,23,166,218,86,204,13,94,106] := by
  rw [← slice_slice proofBytes 6192 1024 807 16 (by omega), segmentRead008]
  simp only [slice, segment008, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem GammaSum4Word27 : slice proofBytes 6999 16 = AspisRefine.Pinned.octets [39,213,93,11,77,34,45,41,23,166,218,86,204,13,94,106] := by
  rw [GammaSum4Read27Part0]
  all_goals rfl
theorem GammaSum4Coefficient28 : GammaSum4Coefficients ⟨28,by omega⟩ = (word 1370470590 265208200 566056602 1996920994 0 0 0 0) := by rfl
theorem GammaSum4Read28Part0 : slice proofBytes 7015 16 = AspisRefine.Pinned.octets [190,184,175,81,136,193,206,15,154,86,189,33,162,152,6,119] := by
  rw [← slice_slice proofBytes 6192 1024 823 16 (by omega), segmentRead008]
  simp only [slice, segment008, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem GammaSum4Word28 : slice proofBytes 7015 16 = AspisRefine.Pinned.octets [190,184,175,81,136,193,206,15,154,86,189,33,162,152,6,119] := by
  rw [GammaSum4Read28Part0]
  all_goals rfl
attribute [local irreducible] proofBytes
theorem GammaSum4CompactRead : slice proofBytes 6567 464 = HonestCompactValues.compactValues GammaSum4Low := by
  apply eq_from_slices 29 16
  · rw [AspisOneTx.slice_length proofBytes 6567 464 (by rw [proofBytes_length]; omega)]
  · rw [HonestCompactValues.compactValues_length]
  · intro k hk
    interval_cases k
    · rw [slice_slice proofBytes 6567 464 0 16 (by omega),HonestCompactValues.compactValues_slice GammaSum4Low ⟨0,by omega⟩,GammaSum4Word00,compact_low_coordinates]
      change AspisRefine.Pinned.octets [166,138,153,88,178,189,137,113,52,81,100,126,118,84,5,7] = ExactLeafFieldCodec.encodeQM31 (GammaSum4Coefficients ⟨0,by omega⟩).re
      rw [GammaSum4Coefficient00,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 6567 464 16 16 (by omega),HonestCompactValues.compactValues_slice GammaSum4Low ⟨1,by omega⟩,GammaSum4Word01,compact_low_coordinates]
      change AspisRefine.Pinned.octets [12,211,248,48,191,196,20,11,2,145,174,12,188,194,235,45] = ExactLeafFieldCodec.encodeQM31 (GammaSum4Coefficients ⟨1,by omega⟩).re
      rw [GammaSum4Coefficient01,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 6567 464 32 16 (by omega),HonestCompactValues.compactValues_slice GammaSum4Low ⟨2,by omega⟩,GammaSum4Word02,compact_low_coordinates]
      change AspisRefine.Pinned.octets [143,231,71,118,3,113,51,79,137,59,6,45,26,169,46,27] = ExactLeafFieldCodec.encodeQM31 (GammaSum4Coefficients ⟨2,by omega⟩).re
      rw [GammaSum4Coefficient02,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 6567 464 48 16 (by omega),HonestCompactValues.compactValues_slice GammaSum4Low ⟨3,by omega⟩,GammaSum4Word03,compact_low_coordinates]
      change AspisRefine.Pinned.octets [108,122,110,67,231,13,229,51,23,16,156,15,112,224,229,122] = ExactLeafFieldCodec.encodeQM31 (GammaSum4Coefficients ⟨3,by omega⟩).re
      rw [GammaSum4Coefficient03,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 6567 464 64 16 (by omega),HonestCompactValues.compactValues_slice GammaSum4Low ⟨4,by omega⟩,GammaSum4Word04,compact_low_coordinates]
      change AspisRefine.Pinned.octets [44,133,48,81,144,140,228,59,131,22,127,73,1,103,187,82] = ExactLeafFieldCodec.encodeQM31 (GammaSum4Coefficients ⟨4,by omega⟩).re
      rw [GammaSum4Coefficient04,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 6567 464 80 16 (by omega),HonestCompactValues.compactValues_slice GammaSum4Low ⟨5,by omega⟩,GammaSum4Word05,compact_low_coordinates]
      change AspisRefine.Pinned.octets [157,198,45,84,179,129,198,99,242,173,118,10,70,106,109,80] = ExactLeafFieldCodec.encodeQM31 (GammaSum4Coefficients ⟨5,by omega⟩).re
      rw [GammaSum4Coefficient05,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 6567 464 96 16 (by omega),HonestCompactValues.compactValues_slice GammaSum4Low ⟨6,by omega⟩,GammaSum4Word06,compact_low_coordinates]
      change AspisRefine.Pinned.octets [39,113,134,32,87,224,195,86,244,86,19,126,251,114,148,27] = ExactLeafFieldCodec.encodeQM31 (GammaSum4Coefficients ⟨6,by omega⟩).re
      rw [GammaSum4Coefficient06,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 6567 464 112 16 (by omega),HonestCompactValues.compactValues_slice GammaSum4Low ⟨7,by omega⟩,GammaSum4Word07,compact_low_coordinates]
      change AspisRefine.Pinned.octets [169,168,112,14,83,42,87,45,174,121,247,53,169,245,87,48] = ExactLeafFieldCodec.encodeQM31 (GammaSum4Coefficients ⟨7,by omega⟩).re
      rw [GammaSum4Coefficient07,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 6567 464 128 16 (by omega),HonestCompactValues.compactValues_slice GammaSum4Low ⟨8,by omega⟩,GammaSum4Word08,compact_low_coordinates]
      change AspisRefine.Pinned.octets [174,238,219,67,68,44,206,112,143,36,52,97,177,133,160,54] = ExactLeafFieldCodec.encodeQM31 (GammaSum4Coefficients ⟨8,by omega⟩).re
      rw [GammaSum4Coefficient08,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 6567 464 144 16 (by omega),HonestCompactValues.compactValues_slice GammaSum4Low ⟨9,by omega⟩,GammaSum4Word09,compact_low_coordinates]
      change AspisRefine.Pinned.octets [228,240,210,62,142,243,21,21,158,112,82,40,200,227,19,31] = ExactLeafFieldCodec.encodeQM31 (GammaSum4Coefficients ⟨9,by omega⟩).re
      rw [GammaSum4Coefficient09,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 6567 464 160 16 (by omega),HonestCompactValues.compactValues_slice GammaSum4Low ⟨10,by omega⟩,GammaSum4Word10,compact_low_coordinates]
      change AspisRefine.Pinned.octets [170,121,48,54,163,1,196,27,90,19,249,125,54,137,121,82] = ExactLeafFieldCodec.encodeQM31 (GammaSum4Coefficients ⟨10,by omega⟩).re
      rw [GammaSum4Coefficient10,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 6567 464 176 16 (by omega),HonestCompactValues.compactValues_slice GammaSum4Low ⟨11,by omega⟩,GammaSum4Word11,compact_low_coordinates]
      change AspisRefine.Pinned.octets [86,192,222,89,254,190,20,58,240,196,2,98,4,12,105,17] = ExactLeafFieldCodec.encodeQM31 (GammaSum4Coefficients ⟨11,by omega⟩).re
      rw [GammaSum4Coefficient11,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 6567 464 192 16 (by omega),HonestCompactValues.compactValues_slice GammaSum4Low ⟨12,by omega⟩,GammaSum4Word12,compact_low_coordinates]
      change AspisRefine.Pinned.octets [153,244,182,59,101,184,250,12,3,34,243,51,64,37,232,22] = ExactLeafFieldCodec.encodeQM31 (GammaSum4Coefficients ⟨12,by omega⟩).re
      rw [GammaSum4Coefficient12,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 6567 464 208 16 (by omega),HonestCompactValues.compactValues_slice GammaSum4Low ⟨13,by omega⟩,GammaSum4Word13,compact_low_coordinates]
      change AspisRefine.Pinned.octets [155,26,236,76,112,78,204,3,113,225,14,47,152,161,159,53] = ExactLeafFieldCodec.encodeQM31 (GammaSum4Coefficients ⟨13,by omega⟩).re
      rw [GammaSum4Coefficient13,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 6567 464 224 16 (by omega),HonestCompactValues.compactValues_slice GammaSum4Low ⟨14,by omega⟩,GammaSum4Word14,compact_low_coordinates]
      change AspisRefine.Pinned.octets [86,226,8,48,0,236,24,120,213,168,140,53,222,45,74,90] = ExactLeafFieldCodec.encodeQM31 (GammaSum4Coefficients ⟨14,by omega⟩).re
      rw [GammaSum4Coefficient14,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 6567 464 240 16 (by omega),HonestCompactValues.compactValues_slice GammaSum4Low ⟨15,by omega⟩,GammaSum4Word15,compact_low_coordinates]
      change AspisRefine.Pinned.octets [100,254,104,55,150,144,44,101,53,96,228,20,240,126,118,70] = ExactLeafFieldCodec.encodeQM31 (GammaSum4Coefficients ⟨15,by omega⟩).re
      rw [GammaSum4Coefficient15,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 6567 464 256 16 (by omega),HonestCompactValues.compactValues_slice GammaSum4Low ⟨16,by omega⟩,GammaSum4Word16,compact_low_coordinates]
      change AspisRefine.Pinned.octets [3,88,237,91,93,39,74,54,12,76,14,109,145,138,240,16] = ExactLeafFieldCodec.encodeQM31 (GammaSum4Coefficients ⟨16,by omega⟩).re
      rw [GammaSum4Coefficient16,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 6567 464 272 16 (by omega),HonestCompactValues.compactValues_slice GammaSum4Low ⟨17,by omega⟩,GammaSum4Word17,compact_low_coordinates]
      change AspisRefine.Pinned.octets [113,148,114,51,208,65,60,61,201,132,156,28,241,72,40,52] = ExactLeafFieldCodec.encodeQM31 (GammaSum4Coefficients ⟨17,by omega⟩).re
      rw [GammaSum4Coefficient17,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 6567 464 288 16 (by omega),HonestCompactValues.compactValues_slice GammaSum4Low ⟨18,by omega⟩,GammaSum4Word18,compact_low_coordinates]
      change AspisRefine.Pinned.octets [226,40,201,55,90,44,63,14,100,117,134,47,11,60,225,3] = ExactLeafFieldCodec.encodeQM31 (GammaSum4Coefficients ⟨18,by omega⟩).re
      rw [GammaSum4Coefficient18,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 6567 464 304 16 (by omega),HonestCompactValues.compactValues_slice GammaSum4Low ⟨19,by omega⟩,GammaSum4Word19,compact_low_coordinates]
      change AspisRefine.Pinned.octets [211,14,102,2,197,74,38,52,72,128,230,63,62,240,69,109] = ExactLeafFieldCodec.encodeQM31 (GammaSum4Coefficients ⟨19,by omega⟩).re
      rw [GammaSum4Coefficient19,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 6567 464 320 16 (by omega),HonestCompactValues.compactValues_slice GammaSum4Low ⟨20,by omega⟩,GammaSum4Word20,compact_low_coordinates]
      change AspisRefine.Pinned.octets [152,203,246,79,210,188,229,67,123,189,28,56,130,170,255,53] = ExactLeafFieldCodec.encodeQM31 (GammaSum4Coefficients ⟨20,by omega⟩).re
      rw [GammaSum4Coefficient20,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 6567 464 336 16 (by omega),HonestCompactValues.compactValues_slice GammaSum4Low ⟨21,by omega⟩,GammaSum4Word21,compact_low_coordinates]
      change AspisRefine.Pinned.octets [6,8,63,25,169,43,190,87,187,157,54,126,8,10,63,71] = ExactLeafFieldCodec.encodeQM31 (GammaSum4Coefficients ⟨21,by omega⟩).re
      rw [GammaSum4Coefficient21,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 6567 464 352 16 (by omega),HonestCompactValues.compactValues_slice GammaSum4Low ⟨22,by omega⟩,GammaSum4Word22,compact_low_coordinates]
      change AspisRefine.Pinned.octets [188,37,143,43,214,237,69,117,202,160,34,126,195,27,241,41] = ExactLeafFieldCodec.encodeQM31 (GammaSum4Coefficients ⟨22,by omega⟩).re
      rw [GammaSum4Coefficient22,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 6567 464 368 16 (by omega),HonestCompactValues.compactValues_slice GammaSum4Low ⟨23,by omega⟩,GammaSum4Word23,compact_low_coordinates]
      change AspisRefine.Pinned.octets [144,152,142,69,14,104,48,65,55,183,101,116,45,226,57,96] = ExactLeafFieldCodec.encodeQM31 (GammaSum4Coefficients ⟨23,by omega⟩).re
      rw [GammaSum4Coefficient23,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 6567 464 384 16 (by omega),HonestCompactValues.compactValues_slice GammaSum4Low ⟨24,by omega⟩,GammaSum4Word24,compact_low_coordinates]
      change AspisRefine.Pinned.octets [36,156,233,51,107,82,103,125,2,33,109,83,47,141,11,126] = ExactLeafFieldCodec.encodeQM31 (GammaSum4Coefficients ⟨24,by omega⟩).re
      rw [GammaSum4Coefficient24,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 6567 464 400 16 (by omega),HonestCompactValues.compactValues_slice GammaSum4Low ⟨25,by omega⟩,GammaSum4Word25,compact_low_coordinates]
      change AspisRefine.Pinned.octets [207,51,10,23,3,223,152,76,75,26,119,30,193,168,151,24] = ExactLeafFieldCodec.encodeQM31 (GammaSum4Coefficients ⟨25,by omega⟩).re
      rw [GammaSum4Coefficient25,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 6567 464 416 16 (by omega),HonestCompactValues.compactValues_slice GammaSum4Low ⟨26,by omega⟩,GammaSum4Word26,compact_low_coordinates]
      change AspisRefine.Pinned.octets [79,153,85,6,120,76,42,43,190,207,81,126,172,114,136,12] = ExactLeafFieldCodec.encodeQM31 (GammaSum4Coefficients ⟨26,by omega⟩).re
      rw [GammaSum4Coefficient26,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 6567 464 432 16 (by omega),HonestCompactValues.compactValues_slice GammaSum4Low ⟨27,by omega⟩,GammaSum4Word27,compact_low_coordinates]
      change AspisRefine.Pinned.octets [39,213,93,11,77,34,45,41,23,166,218,86,204,13,94,106] = ExactLeafFieldCodec.encodeQM31 (GammaSum4Coefficients ⟨27,by omega⟩).re
      rw [GammaSum4Coefficient27,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 6567 464 448 16 (by omega),HonestCompactValues.compactValues_slice GammaSum4Low ⟨28,by omega⟩,GammaSum4Word28,compact_low_coordinates]
      change AspisRefine.Pinned.octets [190,184,175,81,136,193,206,15,154,86,189,33,162,152,6,119] = ExactLeafFieldCodec.encodeQM31 (GammaSum4Coefficients ⟨28,by omega⟩).re
      rw [GammaSum4Coefficient28,word,encode_qm31_coordinates]
      rfl
#print axioms GammaSum4CompactRead
end AspisRefine.PinnedArithmetic
