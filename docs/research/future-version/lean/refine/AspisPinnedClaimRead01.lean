import AspisPinnedArithmeticGammaSum1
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
def GammaSum1Low : Fin 29 → SemanticCoefficientCodec.LowWide := fun i => ⟨GammaSum1Coefficients i,by fin_cases i <;> rfl⟩
theorem GammaSum1Coefficient00 : GammaSum1Coefficients ⟨0,by omega⟩ = (word 990304031 804878216 159556764 1355125418 0 0 0 0) := by rfl
theorem GammaSum1Read00Part0 : slice proofBytes 5170 16 = AspisRefine.Pinned.octets [31,215,6,59,136,119,249,47,156,164,130,9,170,146,197,80] := by
  rw [← slice_slice proofBytes 5168 1024 2 16 (by omega), segmentRead007]
  simp only [slice, segment007, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem GammaSum1Word00 : slice proofBytes 5170 16 = AspisRefine.Pinned.octets [31,215,6,59,136,119,249,47,156,164,130,9,170,146,197,80] := by
  rw [GammaSum1Read00Part0]
  all_goals rfl
theorem GammaSum1Coefficient01 : GammaSum1Coefficients ⟨1,by omega⟩ = (word 851641442 960539392 1887191612 1747055978 0 0 0 0) := by rfl
theorem GammaSum1Read01Part0 : slice proofBytes 5186 16 = AspisRefine.Pinned.octets [98,4,195,50,0,171,64,57,60,66,124,112,106,245,33,104] := by
  rw [← slice_slice proofBytes 5168 1024 18 16 (by omega), segmentRead007]
  simp only [slice, segment007, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem GammaSum1Word01 : slice proofBytes 5186 16 = AspisRefine.Pinned.octets [98,4,195,50,0,171,64,57,60,66,124,112,106,245,33,104] := by
  rw [GammaSum1Read01Part0]
  all_goals rfl
theorem GammaSum1Coefficient02 : GammaSum1Coefficients ⟨2,by omega⟩ = (word 1594117035 1975425198 1820869232 1451923374 0 0 0 0) := by rfl
theorem GammaSum1Read02Part0 : slice proofBytes 5202 16 = AspisRefine.Pinned.octets [171,75,4,95,174,152,190,117,112,66,136,108,174,151,138,86] := by
  rw [← slice_slice proofBytes 5168 1024 34 16 (by omega), segmentRead007]
  simp only [slice, segment007, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem GammaSum1Word02 : slice proofBytes 5202 16 = AspisRefine.Pinned.octets [171,75,4,95,174,152,190,117,112,66,136,108,174,151,138,86] := by
  rw [GammaSum1Read02Part0]
  all_goals rfl
theorem GammaSum1Coefficient03 : GammaSum1Coefficients ⟨3,by omega⟩ = (word 1456077396 32217138 1382346386 1612716054 0 0 0 0) := by rfl
theorem GammaSum1Read03Part0 : slice proofBytes 5218 16 = AspisRefine.Pinned.octets [84,250,201,86,50,152,235,1,146,238,100,82,22,24,32,96] := by
  rw [← slice_slice proofBytes 5168 1024 50 16 (by omega), segmentRead007]
  simp only [slice, segment007, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem GammaSum1Word03 : slice proofBytes 5218 16 = AspisRefine.Pinned.octets [84,250,201,86,50,152,235,1,146,238,100,82,22,24,32,96] := by
  rw [GammaSum1Read03Part0]
  all_goals rfl
theorem GammaSum1Coefficient04 : GammaSum1Coefficients ⟨4,by omega⟩ = (word 233046466 750844826 39092479 2011958685 0 0 0 0) := by rfl
theorem GammaSum1Read04Part0 : slice proofBytes 5234 16 = AspisRefine.Pinned.octets [194,1,228,13,154,251,192,44,255,128,84,2,157,13,236,119] := by
  rw [← slice_slice proofBytes 5168 1024 66 16 (by omega), segmentRead007]
  simp only [slice, segment007, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem GammaSum1Word04 : slice proofBytes 5234 16 = AspisRefine.Pinned.octets [194,1,228,13,154,251,192,44,255,128,84,2,157,13,236,119] := by
  rw [GammaSum1Read04Part0]
  all_goals rfl
theorem GammaSum1Coefficient05 : GammaSum1Coefficients ⟨5,by omega⟩ = (word 1197265939 67240966 202513822 686902928 0 0 0 0) := by rfl
theorem GammaSum1Read05Part0 : slice proofBytes 5250 16 = AspisRefine.Pinned.octets [19,212,92,71,6,4,2,4,158,29,18,12,144,78,241,40] := by
  rw [← slice_slice proofBytes 5168 1024 82 16 (by omega), segmentRead007]
  simp only [slice, segment007, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem GammaSum1Word05 : slice proofBytes 5250 16 = AspisRefine.Pinned.octets [19,212,92,71,6,4,2,4,158,29,18,12,144,78,241,40] := by
  rw [GammaSum1Read05Part0]
  all_goals rfl
theorem GammaSum1Coefficient06 : GammaSum1Coefficients ⟨6,by omega⟩ = (word 956091260 1736053633 1669160341 598874377 0 0 0 0) := by rfl
theorem GammaSum1Read06Part0 : slice proofBytes 5266 16 = AspisRefine.Pinned.octets [124,203,252,56,129,19,122,103,149,93,125,99,9,25,178,35] := by
  rw [← slice_slice proofBytes 5168 1024 98 16 (by omega), segmentRead007]
  simp only [slice, segment007, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem GammaSum1Word06 : slice proofBytes 5266 16 = AspisRefine.Pinned.octets [124,203,252,56,129,19,122,103,149,93,125,99,9,25,178,35] := by
  rw [GammaSum1Read06Part0]
  all_goals rfl
theorem GammaSum1Coefficient07 : GammaSum1Coefficients ⟨7,by omega⟩ = (word 668023373 774044097 751952453 1510570544 0 0 0 0) := by rfl
theorem GammaSum1Read07Part0 : slice proofBytes 5282 16 = AspisRefine.Pinned.octets [77,58,209,39,193,249,34,46,69,226,209,44,48,122,9,90] := by
  rw [← slice_slice proofBytes 5168 1024 114 16 (by omega), segmentRead007]
  simp only [slice, segment007, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem GammaSum1Word07 : slice proofBytes 5282 16 = AspisRefine.Pinned.octets [77,58,209,39,193,249,34,46,69,226,209,44,48,122,9,90] := by
  rw [GammaSum1Read07Part0]
  all_goals rfl
theorem GammaSum1Coefficient08 : GammaSum1Coefficients ⟨8,by omega⟩ = (word 1995642144 330722464 1521630187 369592016 0 0 0 0) := by rfl
theorem GammaSum1Read08Part0 : slice proofBytes 5298 16 = AspisRefine.Pinned.octets [32,21,243,118,160,108,182,19,235,59,178,90,208,134,7,22] := by
  rw [← slice_slice proofBytes 5168 1024 130 16 (by omega), segmentRead007]
  simp only [slice, segment007, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem GammaSum1Word08 : slice proofBytes 5298 16 = AspisRefine.Pinned.octets [32,21,243,118,160,108,182,19,235,59,178,90,208,134,7,22] := by
  rw [GammaSum1Read08Part0]
  all_goals rfl
theorem GammaSum1Coefficient09 : GammaSum1Coefficients ⟨9,by omega⟩ = (word 1087456548 1240230625 1191780760 206404268 0 0 0 0) := by rfl
theorem GammaSum1Read09Part0 : slice proofBytes 5314 16 = AspisRefine.Pinned.octets [36,69,209,64,225,106,236,73,152,33,9,71,172,122,77,12] := by
  rw [← slice_slice proofBytes 5168 1024 146 16 (by omega), segmentRead007]
  simp only [slice, segment007, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem GammaSum1Word09 : slice proofBytes 5314 16 = AspisRefine.Pinned.octets [36,69,209,64,225,106,236,73,152,33,9,71,172,122,77,12] := by
  rw [GammaSum1Read09Part0]
  all_goals rfl
theorem GammaSum1Coefficient10 : GammaSum1Coefficients ⟨10,by omega⟩ = (word 1603559176 1841171133 1086313796 1257477372 0 0 0 0) := by rfl
theorem GammaSum1Read10Part0 : slice proofBytes 5330 16 = AspisRefine.Pinned.octets [8,95,148,95,189,10,190,109,68,213,191,64,252,148,243,74] := by
  rw [← slice_slice proofBytes 5168 1024 162 16 (by omega), segmentRead007]
  simp only [slice, segment007, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem GammaSum1Word10 : slice proofBytes 5330 16 = AspisRefine.Pinned.octets [8,95,148,95,189,10,190,109,68,213,191,64,252,148,243,74] := by
  rw [GammaSum1Read10Part0]
  all_goals rfl
theorem GammaSum1Coefficient11 : GammaSum1Coefficients ⟨11,by omega⟩ = (word 132771383 2146668017 626023748 786596195 0 0 0 0) := by rfl
theorem GammaSum1Read11Part0 : slice proofBytes 5346 16 = AspisRefine.Pinned.octets [55,238,233,7,241,141,243,127,68,93,80,37,99,129,226,46] := by
  rw [← slice_slice proofBytes 5168 1024 178 16 (by omega), segmentRead007]
  simp only [slice, segment007, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem GammaSum1Word11 : slice proofBytes 5346 16 = AspisRefine.Pinned.octets [55,238,233,7,241,141,243,127,68,93,80,37,99,129,226,46] := by
  rw [GammaSum1Read11Part0]
  all_goals rfl
theorem GammaSum1Coefficient12 : GammaSum1Coefficients ⟨12,by omega⟩ = (word 659809604 610605800 1757654167 969358737 0 0 0 0) := by rfl
theorem GammaSum1Read12Part0 : slice proofBytes 5362 16 = AspisRefine.Pinned.octets [68,229,83,39,232,26,101,36,151,172,195,104,145,61,199,57] := by
  rw [← slice_slice proofBytes 5168 1024 194 16 (by omega), segmentRead007]
  simp only [slice, segment007, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem GammaSum1Word12 : slice proofBytes 5362 16 = AspisRefine.Pinned.octets [68,229,83,39,232,26,101,36,151,172,195,104,145,61,199,57] := by
  rw [GammaSum1Read12Part0]
  all_goals rfl
theorem GammaSum1Coefficient13 : GammaSum1Coefficients ⟨13,by omega⟩ = (word 1495542775 58613527 1889381071 463440198 0 0 0 0) := by rfl
theorem GammaSum1Read13Part0 : slice proofBytes 5378 16 = AspisRefine.Pinned.octets [247,43,36,89,23,95,126,3,207,170,157,112,70,137,159,27] := by
  rw [← slice_slice proofBytes 5168 1024 210 16 (by omega), segmentRead007]
  simp only [slice, segment007, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem GammaSum1Word13 : slice proofBytes 5378 16 = AspisRefine.Pinned.octets [247,43,36,89,23,95,126,3,207,170,157,112,70,137,159,27] := by
  rw [GammaSum1Read13Part0]
  all_goals rfl
theorem GammaSum1Coefficient14 : GammaSum1Coefficients ⟨14,by omega⟩ = (word 139369146 908651896 360962814 1878833451 0 0 0 0) := by rfl
theorem GammaSum1Read14Part0 : slice proofBytes 5394 16 = AspisRefine.Pinned.octets [186,154,78,8,120,237,40,54,254,218,131,21,43,185,252,111] := by
  rw [← slice_slice proofBytes 5168 1024 226 16 (by omega), segmentRead007]
  simp only [slice, segment007, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem GammaSum1Word14 : slice proofBytes 5394 16 = AspisRefine.Pinned.octets [186,154,78,8,120,237,40,54,254,218,131,21,43,185,252,111] := by
  rw [GammaSum1Read14Part0]
  all_goals rfl
theorem GammaSum1Coefficient15 : GammaSum1Coefficients ⟨15,by omega⟩ = (word 1028240037 655798683 1437250259 1210672550 0 0 0 0) := by rfl
theorem GammaSum1Read15Part0 : slice proofBytes 5410 16 = AspisRefine.Pinned.octets [165,178,73,61,155,177,22,39,211,178,170,85,166,101,41,72] := by
  rw [← slice_slice proofBytes 5168 1024 242 16 (by omega), segmentRead007]
  simp only [slice, segment007, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem GammaSum1Word15 : slice proofBytes 5410 16 = AspisRefine.Pinned.octets [165,178,73,61,155,177,22,39,211,178,170,85,166,101,41,72] := by
  rw [GammaSum1Read15Part0]
  all_goals rfl
theorem GammaSum1Coefficient16 : GammaSum1Coefficients ⟨16,by omega⟩ = (word 1196694305 928310490 672307396 688389634 0 0 0 0) := by rfl
theorem GammaSum1Read16Part0 : slice proofBytes 5426 16 = AspisRefine.Pinned.octets [33,27,84,71,218,228,84,55,196,152,18,40,2,254,7,41] := by
  rw [← slice_slice proofBytes 5168 1024 258 16 (by omega), segmentRead007]
  simp only [slice, segment007, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem GammaSum1Word16 : slice proofBytes 5426 16 = AspisRefine.Pinned.octets [33,27,84,71,218,228,84,55,196,152,18,40,2,254,7,41] := by
  rw [GammaSum1Read16Part0]
  all_goals rfl
theorem GammaSum1Coefficient17 : GammaSum1Coefficients ⟨17,by omega⟩ = (word 1363072737 756857416 2082875296 336103721 0 0 0 0) := by rfl
theorem GammaSum1Read17Part0 : slice proofBytes 5442 16 = AspisRefine.Pinned.octets [225,214,62,81,72,186,28,45,160,39,38,124,41,137,8,20] := by
  rw [← slice_slice proofBytes 5168 1024 274 16 (by omega), segmentRead007]
  simp only [slice, segment007, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem GammaSum1Word17 : slice proofBytes 5442 16 = AspisRefine.Pinned.octets [225,214,62,81,72,186,28,45,160,39,38,124,41,137,8,20] := by
  rw [GammaSum1Read17Part0]
  all_goals rfl
theorem GammaSum1Coefficient18 : GammaSum1Coefficients ⟨18,by omega⟩ = (word 666164299 1739365700 1208098575 1392998827 0 0 0 0) := by rfl
theorem GammaSum1Read18Part0 : slice proofBytes 5458 16 = AspisRefine.Pinned.octets [75,220,180,39,68,157,172,103,15,31,2,72,171,121,7,83] := by
  rw [← slice_slice proofBytes 5168 1024 290 16 (by omega), segmentRead007]
  simp only [slice, segment007, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem GammaSum1Word18 : slice proofBytes 5458 16 = AspisRefine.Pinned.octets [75,220,180,39,68,157,172,103,15,31,2,72,171,121,7,83] := by
  rw [GammaSum1Read18Part0]
  all_goals rfl
theorem GammaSum1Coefficient19 : GammaSum1Coefficients ⟨19,by omega⟩ = (word 1877571188 435519910 1330387977 945075001 0 0 0 0) := by rfl
theorem GammaSum1Read19Part0 : slice proofBytes 5474 16 = AspisRefine.Pinned.octets [116,118,233,111,166,129,245,25,9,28,76,79,57,179,84,56] := by
  rw [← slice_slice proofBytes 5168 1024 306 16 (by omega), segmentRead007]
  simp only [slice, segment007, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem GammaSum1Word19 : slice proofBytes 5474 16 = AspisRefine.Pinned.octets [116,118,233,111,166,129,245,25,9,28,76,79,57,179,84,56] := by
  rw [GammaSum1Read19Part0]
  all_goals rfl
theorem GammaSum1Coefficient20 : GammaSum1Coefficients ⟨20,by omega⟩ = (word 1212045305 121158573 1535738945 1948453861 0 0 0 0) := by rfl
theorem GammaSum1Read20Part0 : slice proofBytes 5490 16 = AspisRefine.Pinned.octets [249,87,62,72,173,187,56,7,65,132,137,91,229,11,35,116] := by
  rw [← slice_slice proofBytes 5168 1024 322 16 (by omega), segmentRead007]
  simp only [slice, segment007, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem GammaSum1Word20 : slice proofBytes 5490 16 = AspisRefine.Pinned.octets [249,87,62,72,173,187,56,7,65,132,137,91,229,11,35,116] := by
  rw [GammaSum1Read20Part0]
  all_goals rfl
theorem GammaSum1Coefficient21 : GammaSum1Coefficients ⟨21,by omega⟩ = (word 2132905522 1915160092 1368164085 191398140 0 0 0 0) := by rfl
theorem GammaSum1Read21Part0 : slice proofBytes 5506 16 = AspisRefine.Pinned.octets [50,142,33,127,28,6,39,114,245,134,140,81,252,128,104,11] := by
  rw [← slice_slice proofBytes 5168 1024 338 16 (by omega), segmentRead007]
  simp only [slice, segment007, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem GammaSum1Word21 : slice proofBytes 5506 16 = AspisRefine.Pinned.octets [50,142,33,127,28,6,39,114,245,134,140,81,252,128,104,11] := by
  rw [GammaSum1Read21Part0]
  all_goals rfl
theorem GammaSum1Coefficient22 : GammaSum1Coefficients ⟨22,by omega⟩ = (word 678078691 1359490881 129282203 71803565 0 0 0 0) := by rfl
theorem GammaSum1Read22Part0 : slice proofBytes 5522 16 = AspisRefine.Pinned.octets [227,168,106,40,65,47,8,81,155,176,180,7,173,162,71,4] := by
  rw [← slice_slice proofBytes 5168 1024 354 16 (by omega), segmentRead007]
  simp only [slice, segment007, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem GammaSum1Word22 : slice proofBytes 5522 16 = AspisRefine.Pinned.octets [227,168,106,40,65,47,8,81,155,176,180,7,173,162,71,4] := by
  rw [GammaSum1Read22Part0]
  all_goals rfl
theorem GammaSum1Coefficient23 : GammaSum1Coefficients ⟨23,by omega⟩ = (word 1870085681 1458433521 168380329 243738882 0 0 0 0) := by rfl
theorem GammaSum1Read23Part0 : slice proofBytes 5538 16 = AspisRefine.Pinned.octets [49,62,119,111,241,237,237,86,169,71,9,10,2,41,135,14] := by
  rw [← slice_slice proofBytes 5168 1024 370 16 (by omega), segmentRead007]
  simp only [slice, segment007, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem GammaSum1Word23 : slice proofBytes 5538 16 = AspisRefine.Pinned.octets [49,62,119,111,241,237,237,86,169,71,9,10,2,41,135,14] := by
  rw [GammaSum1Read23Part0]
  all_goals rfl
theorem GammaSum1Coefficient24 : GammaSum1Coefficients ⟨24,by omega⟩ = (word 2043977098 1853960505 1104568479 1457670417 0 0 0 0) := by rfl
theorem GammaSum1Read24Part0 : slice proofBytes 5554 16 = AspisRefine.Pinned.octets [138,157,212,121,57,49,129,110,159,96,214,65,17,73,226,86] := by
  rw [← slice_slice proofBytes 5168 1024 386 16 (by omega), segmentRead007]
  simp only [slice, segment007, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem GammaSum1Word24 : slice proofBytes 5554 16 = AspisRefine.Pinned.octets [138,157,212,121,57,49,129,110,159,96,214,65,17,73,226,86] := by
  rw [GammaSum1Read24Part0]
  all_goals rfl
theorem GammaSum1Coefficient25 : GammaSum1Coefficients ⟨25,by omega⟩ = (word 1917513771 1308576698 739010360 712081189 0 0 0 0) := by rfl
theorem GammaSum1Read25Part0 : slice proofBytes 5570 16 = AspisRefine.Pinned.octets [43,240,74,114,186,75,255,77,56,103,12,44,37,127,113,42] := by
  rw [← slice_slice proofBytes 5168 1024 402 16 (by omega), segmentRead007]
  simp only [slice, segment007, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem GammaSum1Word25 : slice proofBytes 5570 16 = AspisRefine.Pinned.octets [43,240,74,114,186,75,255,77,56,103,12,44,37,127,113,42] := by
  rw [GammaSum1Read25Part0]
  all_goals rfl
theorem GammaSum1Coefficient26 : GammaSum1Coefficients ⟨26,by omega⟩ = (word 1206035589 1102851957 1460362447 1816655941 0 0 0 0) := by rfl
theorem GammaSum1Read26Part0 : slice proofBytes 5586 16 = AspisRefine.Pinned.octets [133,164,226,71,117,47,188,65,207,92,11,87,69,248,71,108] := by
  rw [← slice_slice proofBytes 5168 1024 418 16 (by omega), segmentRead007]
  simp only [slice, segment007, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem GammaSum1Word26 : slice proofBytes 5586 16 = AspisRefine.Pinned.octets [133,164,226,71,117,47,188,65,207,92,11,87,69,248,71,108] := by
  rw [GammaSum1Read26Part0]
  all_goals rfl
theorem GammaSum1Coefficient27 : GammaSum1Coefficients ⟨27,by omega⟩ = (word 900484428 1584573947 588155840 6061060 0 0 0 0) := by rfl
theorem GammaSum1Read27Part0 : slice proofBytes 5602 16 = AspisRefine.Pinned.octets [76,77,172,53,251,173,114,94,192,139,14,35,4,124,92,0] := by
  rw [← slice_slice proofBytes 5168 1024 434 16 (by omega), segmentRead007]
  simp only [slice, segment007, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem GammaSum1Word27 : slice proofBytes 5602 16 = AspisRefine.Pinned.octets [76,77,172,53,251,173,114,94,192,139,14,35,4,124,92,0] := by
  rw [GammaSum1Read27Part0]
  all_goals rfl
theorem GammaSum1Coefficient28 : GammaSum1Coefficients ⟨28,by omega⟩ = (word 2105750651 816447454 1334330530 1236314179 0 0 0 0) := by rfl
theorem GammaSum1Read28Part0 : slice proofBytes 5618 16 = AspisRefine.Pinned.octets [123,52,131,125,222,255,169,48,162,68,136,79,67,168,176,73] := by
  rw [← slice_slice proofBytes 5168 1024 450 16 (by omega), segmentRead007]
  simp only [slice, segment007, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem GammaSum1Word28 : slice proofBytes 5618 16 = AspisRefine.Pinned.octets [123,52,131,125,222,255,169,48,162,68,136,79,67,168,176,73] := by
  rw [GammaSum1Read28Part0]
  all_goals rfl
attribute [local irreducible] proofBytes
theorem GammaSum1CompactRead : slice proofBytes 5170 464 = HonestCompactValues.compactValues GammaSum1Low := by
  apply eq_from_slices 29 16
  · rw [AspisOneTx.slice_length proofBytes 5170 464 (by rw [proofBytes_length]; omega)]
  · rw [HonestCompactValues.compactValues_length]
  · intro k hk
    interval_cases k
    · rw [slice_slice proofBytes 5170 464 0 16 (by omega),HonestCompactValues.compactValues_slice GammaSum1Low ⟨0,by omega⟩,GammaSum1Word00,compact_low_coordinates]
      change AspisRefine.Pinned.octets [31,215,6,59,136,119,249,47,156,164,130,9,170,146,197,80] = ExactLeafFieldCodec.encodeQM31 (GammaSum1Coefficients ⟨0,by omega⟩).re
      rw [GammaSum1Coefficient00,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 5170 464 16 16 (by omega),HonestCompactValues.compactValues_slice GammaSum1Low ⟨1,by omega⟩,GammaSum1Word01,compact_low_coordinates]
      change AspisRefine.Pinned.octets [98,4,195,50,0,171,64,57,60,66,124,112,106,245,33,104] = ExactLeafFieldCodec.encodeQM31 (GammaSum1Coefficients ⟨1,by omega⟩).re
      rw [GammaSum1Coefficient01,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 5170 464 32 16 (by omega),HonestCompactValues.compactValues_slice GammaSum1Low ⟨2,by omega⟩,GammaSum1Word02,compact_low_coordinates]
      change AspisRefine.Pinned.octets [171,75,4,95,174,152,190,117,112,66,136,108,174,151,138,86] = ExactLeafFieldCodec.encodeQM31 (GammaSum1Coefficients ⟨2,by omega⟩).re
      rw [GammaSum1Coefficient02,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 5170 464 48 16 (by omega),HonestCompactValues.compactValues_slice GammaSum1Low ⟨3,by omega⟩,GammaSum1Word03,compact_low_coordinates]
      change AspisRefine.Pinned.octets [84,250,201,86,50,152,235,1,146,238,100,82,22,24,32,96] = ExactLeafFieldCodec.encodeQM31 (GammaSum1Coefficients ⟨3,by omega⟩).re
      rw [GammaSum1Coefficient03,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 5170 464 64 16 (by omega),HonestCompactValues.compactValues_slice GammaSum1Low ⟨4,by omega⟩,GammaSum1Word04,compact_low_coordinates]
      change AspisRefine.Pinned.octets [194,1,228,13,154,251,192,44,255,128,84,2,157,13,236,119] = ExactLeafFieldCodec.encodeQM31 (GammaSum1Coefficients ⟨4,by omega⟩).re
      rw [GammaSum1Coefficient04,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 5170 464 80 16 (by omega),HonestCompactValues.compactValues_slice GammaSum1Low ⟨5,by omega⟩,GammaSum1Word05,compact_low_coordinates]
      change AspisRefine.Pinned.octets [19,212,92,71,6,4,2,4,158,29,18,12,144,78,241,40] = ExactLeafFieldCodec.encodeQM31 (GammaSum1Coefficients ⟨5,by omega⟩).re
      rw [GammaSum1Coefficient05,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 5170 464 96 16 (by omega),HonestCompactValues.compactValues_slice GammaSum1Low ⟨6,by omega⟩,GammaSum1Word06,compact_low_coordinates]
      change AspisRefine.Pinned.octets [124,203,252,56,129,19,122,103,149,93,125,99,9,25,178,35] = ExactLeafFieldCodec.encodeQM31 (GammaSum1Coefficients ⟨6,by omega⟩).re
      rw [GammaSum1Coefficient06,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 5170 464 112 16 (by omega),HonestCompactValues.compactValues_slice GammaSum1Low ⟨7,by omega⟩,GammaSum1Word07,compact_low_coordinates]
      change AspisRefine.Pinned.octets [77,58,209,39,193,249,34,46,69,226,209,44,48,122,9,90] = ExactLeafFieldCodec.encodeQM31 (GammaSum1Coefficients ⟨7,by omega⟩).re
      rw [GammaSum1Coefficient07,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 5170 464 128 16 (by omega),HonestCompactValues.compactValues_slice GammaSum1Low ⟨8,by omega⟩,GammaSum1Word08,compact_low_coordinates]
      change AspisRefine.Pinned.octets [32,21,243,118,160,108,182,19,235,59,178,90,208,134,7,22] = ExactLeafFieldCodec.encodeQM31 (GammaSum1Coefficients ⟨8,by omega⟩).re
      rw [GammaSum1Coefficient08,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 5170 464 144 16 (by omega),HonestCompactValues.compactValues_slice GammaSum1Low ⟨9,by omega⟩,GammaSum1Word09,compact_low_coordinates]
      change AspisRefine.Pinned.octets [36,69,209,64,225,106,236,73,152,33,9,71,172,122,77,12] = ExactLeafFieldCodec.encodeQM31 (GammaSum1Coefficients ⟨9,by omega⟩).re
      rw [GammaSum1Coefficient09,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 5170 464 160 16 (by omega),HonestCompactValues.compactValues_slice GammaSum1Low ⟨10,by omega⟩,GammaSum1Word10,compact_low_coordinates]
      change AspisRefine.Pinned.octets [8,95,148,95,189,10,190,109,68,213,191,64,252,148,243,74] = ExactLeafFieldCodec.encodeQM31 (GammaSum1Coefficients ⟨10,by omega⟩).re
      rw [GammaSum1Coefficient10,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 5170 464 176 16 (by omega),HonestCompactValues.compactValues_slice GammaSum1Low ⟨11,by omega⟩,GammaSum1Word11,compact_low_coordinates]
      change AspisRefine.Pinned.octets [55,238,233,7,241,141,243,127,68,93,80,37,99,129,226,46] = ExactLeafFieldCodec.encodeQM31 (GammaSum1Coefficients ⟨11,by omega⟩).re
      rw [GammaSum1Coefficient11,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 5170 464 192 16 (by omega),HonestCompactValues.compactValues_slice GammaSum1Low ⟨12,by omega⟩,GammaSum1Word12,compact_low_coordinates]
      change AspisRefine.Pinned.octets [68,229,83,39,232,26,101,36,151,172,195,104,145,61,199,57] = ExactLeafFieldCodec.encodeQM31 (GammaSum1Coefficients ⟨12,by omega⟩).re
      rw [GammaSum1Coefficient12,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 5170 464 208 16 (by omega),HonestCompactValues.compactValues_slice GammaSum1Low ⟨13,by omega⟩,GammaSum1Word13,compact_low_coordinates]
      change AspisRefine.Pinned.octets [247,43,36,89,23,95,126,3,207,170,157,112,70,137,159,27] = ExactLeafFieldCodec.encodeQM31 (GammaSum1Coefficients ⟨13,by omega⟩).re
      rw [GammaSum1Coefficient13,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 5170 464 224 16 (by omega),HonestCompactValues.compactValues_slice GammaSum1Low ⟨14,by omega⟩,GammaSum1Word14,compact_low_coordinates]
      change AspisRefine.Pinned.octets [186,154,78,8,120,237,40,54,254,218,131,21,43,185,252,111] = ExactLeafFieldCodec.encodeQM31 (GammaSum1Coefficients ⟨14,by omega⟩).re
      rw [GammaSum1Coefficient14,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 5170 464 240 16 (by omega),HonestCompactValues.compactValues_slice GammaSum1Low ⟨15,by omega⟩,GammaSum1Word15,compact_low_coordinates]
      change AspisRefine.Pinned.octets [165,178,73,61,155,177,22,39,211,178,170,85,166,101,41,72] = ExactLeafFieldCodec.encodeQM31 (GammaSum1Coefficients ⟨15,by omega⟩).re
      rw [GammaSum1Coefficient15,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 5170 464 256 16 (by omega),HonestCompactValues.compactValues_slice GammaSum1Low ⟨16,by omega⟩,GammaSum1Word16,compact_low_coordinates]
      change AspisRefine.Pinned.octets [33,27,84,71,218,228,84,55,196,152,18,40,2,254,7,41] = ExactLeafFieldCodec.encodeQM31 (GammaSum1Coefficients ⟨16,by omega⟩).re
      rw [GammaSum1Coefficient16,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 5170 464 272 16 (by omega),HonestCompactValues.compactValues_slice GammaSum1Low ⟨17,by omega⟩,GammaSum1Word17,compact_low_coordinates]
      change AspisRefine.Pinned.octets [225,214,62,81,72,186,28,45,160,39,38,124,41,137,8,20] = ExactLeafFieldCodec.encodeQM31 (GammaSum1Coefficients ⟨17,by omega⟩).re
      rw [GammaSum1Coefficient17,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 5170 464 288 16 (by omega),HonestCompactValues.compactValues_slice GammaSum1Low ⟨18,by omega⟩,GammaSum1Word18,compact_low_coordinates]
      change AspisRefine.Pinned.octets [75,220,180,39,68,157,172,103,15,31,2,72,171,121,7,83] = ExactLeafFieldCodec.encodeQM31 (GammaSum1Coefficients ⟨18,by omega⟩).re
      rw [GammaSum1Coefficient18,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 5170 464 304 16 (by omega),HonestCompactValues.compactValues_slice GammaSum1Low ⟨19,by omega⟩,GammaSum1Word19,compact_low_coordinates]
      change AspisRefine.Pinned.octets [116,118,233,111,166,129,245,25,9,28,76,79,57,179,84,56] = ExactLeafFieldCodec.encodeQM31 (GammaSum1Coefficients ⟨19,by omega⟩).re
      rw [GammaSum1Coefficient19,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 5170 464 320 16 (by omega),HonestCompactValues.compactValues_slice GammaSum1Low ⟨20,by omega⟩,GammaSum1Word20,compact_low_coordinates]
      change AspisRefine.Pinned.octets [249,87,62,72,173,187,56,7,65,132,137,91,229,11,35,116] = ExactLeafFieldCodec.encodeQM31 (GammaSum1Coefficients ⟨20,by omega⟩).re
      rw [GammaSum1Coefficient20,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 5170 464 336 16 (by omega),HonestCompactValues.compactValues_slice GammaSum1Low ⟨21,by omega⟩,GammaSum1Word21,compact_low_coordinates]
      change AspisRefine.Pinned.octets [50,142,33,127,28,6,39,114,245,134,140,81,252,128,104,11] = ExactLeafFieldCodec.encodeQM31 (GammaSum1Coefficients ⟨21,by omega⟩).re
      rw [GammaSum1Coefficient21,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 5170 464 352 16 (by omega),HonestCompactValues.compactValues_slice GammaSum1Low ⟨22,by omega⟩,GammaSum1Word22,compact_low_coordinates]
      change AspisRefine.Pinned.octets [227,168,106,40,65,47,8,81,155,176,180,7,173,162,71,4] = ExactLeafFieldCodec.encodeQM31 (GammaSum1Coefficients ⟨22,by omega⟩).re
      rw [GammaSum1Coefficient22,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 5170 464 368 16 (by omega),HonestCompactValues.compactValues_slice GammaSum1Low ⟨23,by omega⟩,GammaSum1Word23,compact_low_coordinates]
      change AspisRefine.Pinned.octets [49,62,119,111,241,237,237,86,169,71,9,10,2,41,135,14] = ExactLeafFieldCodec.encodeQM31 (GammaSum1Coefficients ⟨23,by omega⟩).re
      rw [GammaSum1Coefficient23,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 5170 464 384 16 (by omega),HonestCompactValues.compactValues_slice GammaSum1Low ⟨24,by omega⟩,GammaSum1Word24,compact_low_coordinates]
      change AspisRefine.Pinned.octets [138,157,212,121,57,49,129,110,159,96,214,65,17,73,226,86] = ExactLeafFieldCodec.encodeQM31 (GammaSum1Coefficients ⟨24,by omega⟩).re
      rw [GammaSum1Coefficient24,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 5170 464 400 16 (by omega),HonestCompactValues.compactValues_slice GammaSum1Low ⟨25,by omega⟩,GammaSum1Word25,compact_low_coordinates]
      change AspisRefine.Pinned.octets [43,240,74,114,186,75,255,77,56,103,12,44,37,127,113,42] = ExactLeafFieldCodec.encodeQM31 (GammaSum1Coefficients ⟨25,by omega⟩).re
      rw [GammaSum1Coefficient25,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 5170 464 416 16 (by omega),HonestCompactValues.compactValues_slice GammaSum1Low ⟨26,by omega⟩,GammaSum1Word26,compact_low_coordinates]
      change AspisRefine.Pinned.octets [133,164,226,71,117,47,188,65,207,92,11,87,69,248,71,108] = ExactLeafFieldCodec.encodeQM31 (GammaSum1Coefficients ⟨26,by omega⟩).re
      rw [GammaSum1Coefficient26,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 5170 464 432 16 (by omega),HonestCompactValues.compactValues_slice GammaSum1Low ⟨27,by omega⟩,GammaSum1Word27,compact_low_coordinates]
      change AspisRefine.Pinned.octets [76,77,172,53,251,173,114,94,192,139,14,35,4,124,92,0] = ExactLeafFieldCodec.encodeQM31 (GammaSum1Coefficients ⟨27,by omega⟩).re
      rw [GammaSum1Coefficient27,word,encode_qm31_coordinates]
      rfl
    · rw [slice_slice proofBytes 5170 464 448 16 (by omega),HonestCompactValues.compactValues_slice GammaSum1Low ⟨28,by omega⟩,GammaSum1Word28,compact_low_coordinates]
      change AspisRefine.Pinned.octets [123,52,131,125,222,255,169,48,162,68,136,79,67,168,176,73] = ExactLeafFieldCodec.encodeQM31 (GammaSum1Coefficients ⟨28,by omega⟩).re
      rw [GammaSum1Coefficient28,word,encode_qm31_coordinates]
      rfl
#print axioms GammaSum1CompactRead
end AspisRefine.PinnedArithmetic
