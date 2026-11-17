import AspisPinnedArithmeticOpening0
import AspisPinnedSegmentReads
import AspisPinnedWideReadCertificates
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
open AspisR1 OraclePortCompactDraft
open AspisRefine.Pinned AspisRefine.PinnedCertificates
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
theorem Opening0WideCoefficient00 : Opening0Coefficients ⟨0,by omega⟩ = (word 863329223 1007486469 1721116756 997706120 1834414165 1832038896 992546709 13877736) := by rfl
theorem Opening0WideBytes00Part0 : slice proofBytes 7527 32 = AspisRefine.Pinned.octets [199,91,117,51,5,6,13,60,84,40,150,102,136,201,119,59,85,240,86,109,240,177,50,109,149,15,41,59,232,193,211,0] := by
  rw [← slice_slice proofBytes 7216 1024 311 32 (by omega), segmentRead009]
  simp only [slice, segment009, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Opening0WideRead00 : FoldedLeafCodec.decodeWide (slice proofBytes 7527 32) = some (Opening0Coefficients ⟨0,by omega⟩) := by
  rw [Opening0WideBytes00Part0]
  rw [FoldedLeafCodec.decodeWide_eq_some_iff,Opening0WideCoefficient00]
  rfl
theorem Opening0WideCoefficient01 : Opening0Coefficients ⟨1,by omega⟩ = (word 1913782331 123962636 393037565 1278510550 1532567821 1311816763 1635356972 1657362867) := by rfl
theorem Opening0WideBytes01Part0 : slice proofBytes 7559 32 = AspisRefine.Pinned.octets [59,0,18,114,12,133,99,7,253,70,109,23,214,133,52,76,13,33,89,91,59,188,48,78,44,145,121,97,179,89,201,98] := by
  rw [← slice_slice proofBytes 7216 1024 343 32 (by omega), segmentRead009]
  simp only [slice, segment009, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Opening0WideRead01 : FoldedLeafCodec.decodeWide (slice proofBytes 7559 32) = some (Opening0Coefficients ⟨1,by omega⟩) := by
  rw [Opening0WideBytes01Part0]
  rw [FoldedLeafCodec.decodeWide_eq_some_iff,Opening0WideCoefficient01]
  rfl
theorem Opening0WideCoefficient02 : Opening0Coefficients ⟨2,by omega⟩ = (word 1557055350 541197248 1683071326 296559514 579124774 1053880795 746478975 846479640) := by rfl
theorem Opening0WideBytes02Part0 : slice proofBytes 7591 32 = AspisRefine.Pinned.octets [118,199,206,92,192,3,66,32,94,161,81,100,154,35,173,17,38,190,132,34,219,241,208,62,127,93,126,44,24,65,116,50] := by
  rw [← slice_slice proofBytes 7216 1024 375 32 (by omega), segmentRead009]
  simp only [slice, segment009, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Opening0WideRead02 : FoldedLeafCodec.decodeWide (slice proofBytes 7591 32) = some (Opening0Coefficients ⟨2,by omega⟩) := by
  rw [Opening0WideBytes02Part0]
  rw [FoldedLeafCodec.decodeWide_eq_some_iff,Opening0WideCoefficient02]
  rfl
theorem Opening0WideCoefficient03 : Opening0Coefficients ⟨3,by omega⟩ = (word 1914215988 1047338386 564240331 406657366 1937769060 458723684 1648047494 951087951) := by rfl
theorem Opening0WideBytes03Part0 : slice proofBytes 7623 32 = AspisRefine.Pinned.octets [52,158,24,114,146,29,109,62,203,159,161,33,86,25,61,24,100,2,128,115,100,145,87,27,134,53,59,98,79,115,176,56] := by
  rw [← slice_slice proofBytes 7216 1024 407 32 (by omega), segmentRead009]
  simp only [slice, segment009, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Opening0WideRead03 : FoldedLeafCodec.decodeWide (slice proofBytes 7623 32) = some (Opening0Coefficients ⟨3,by omega⟩) := by
  rw [Opening0WideBytes03Part0]
  rw [FoldedLeafCodec.decodeWide_eq_some_iff,Opening0WideCoefficient03]
  rfl
theorem Opening0WideCoefficient04 : Opening0Coefficients ⟨4,by omega⟩ = (word 1313158935 880638671 959519654 905521034 951148398 1437948869 1470030706 1333093950) := by rfl
theorem Opening0WideBytes04Part0 : slice proofBytes 7655 32 = AspisRefine.Pinned.octets [23,55,69,78,207,122,125,52,166,27,49,57,138,39,249,53,110,95,177,56,197,91,181,85,114,227,158,87,62,102,117,79] := by
  rw [← slice_slice proofBytes 7216 1024 439 32 (by omega), segmentRead009]
  simp only [slice, segment009, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Opening0WideRead04 : FoldedLeafCodec.decodeWide (slice proofBytes 7655 32) = some (Opening0Coefficients ⟨4,by omega⟩) := by
  rw [Opening0WideBytes04Part0]
  rw [FoldedLeafCodec.decodeWide_eq_some_iff,Opening0WideCoefficient04]
  rfl
theorem Opening0WideCoefficient05 : Opening0Coefficients ⟨5,by omega⟩ = (word 1672760903 1453637501 797336624 228475280 319836039 1505806864 1084255547 378085413) := by rfl
theorem Opening0WideBytes05Part0 : slice proofBytes 7687 32 = AspisRefine.Pinned.octets [71,78,180,99,125,191,164,86,48,100,134,47,144,65,158,13,135,79,16,19,16,202,192,89,59,109,160,64,37,32,137,22] := by
  rw [← slice_slice proofBytes 7216 1024 471 32 (by omega), segmentRead009]
  simp only [slice, segment009, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Opening0WideRead05 : FoldedLeafCodec.decodeWide (slice proofBytes 7687 32) = some (Opening0Coefficients ⟨5,by omega⟩) := by
  rw [Opening0WideBytes05Part0]
  rw [FoldedLeafCodec.decodeWide_eq_some_iff,Opening0WideCoefficient05]
  rfl
theorem Opening0WideCoefficient06 : Opening0Coefficients ⟨6,by omega⟩ = (word 984789774 311596910 655651083 1961483256 844261772 128083469 1601503095 780112270) := by rfl
theorem Opening0WideBytes06Part0 : slice proofBytes 7719 32 = AspisRefine.Pinned.octets [14,179,178,58,110,151,146,18,11,113,20,39,248,219,233,116,140,105,82,50,13,102,162,7,119,255,116,95,142,145,127,46] := by
  rw [← slice_slice proofBytes 7216 1024 503 32 (by omega), segmentRead009]
  simp only [slice, segment009, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Opening0WideRead06 : FoldedLeafCodec.decodeWide (slice proofBytes 7719 32) = some (Opening0Coefficients ⟨6,by omega⟩) := by
  rw [Opening0WideBytes06Part0]
  rw [FoldedLeafCodec.decodeWide_eq_some_iff,Opening0WideCoefficient06]
  rfl
attribute [local irreducible] proofBytes
theorem Opening0WideSequenceRead : SelectedFieldSequenceCodec.decodeWide 7 (slice proofBytes 7527 224) = some Opening0Coefficients := by
  apply wide_sequence_read proofBytes 7527 Opening0Coefficients (by rw [proofBytes_length]; omega)
  intro j
  fin_cases j
  · exact Opening0WideRead00
  · exact Opening0WideRead01
  · exact Opening0WideRead02
  · exact Opening0WideRead03
  · exact Opening0WideRead04
  · exact Opening0WideRead05
  · exact Opening0WideRead06
theorem Opening0WideSequenceEncode : slice proofBytes 7527 224 = SelectedFieldSequenceCodec.encodeWide Opening0Coefficients :=
  (SelectedFieldSequenceCodec.encodeWide_of_decode _ _ Opening0WideSequenceRead).symm
#print axioms Opening0WideSequenceRead
#print axioms Opening0WideSequenceEncode
end AspisRefine.PinnedArithmetic
