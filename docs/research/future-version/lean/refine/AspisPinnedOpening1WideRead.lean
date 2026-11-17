import AspisPinnedArithmeticOpening1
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
theorem Opening1WideCoefficient00 : Opening1Coefficients ⟨0,by omega⟩ = (word 1149139813 993817140 1289251705 294433471 1101165186 1152899332 1444545812 674489647) := by rfl
theorem Opening1WideBytes00Part0 : slice proofBytes 7783 32 = AspisRefine.Pinned.octets [101,123,126,68,52,114,60,59,121,107,216,76,191,178,140,17,130,114,162,65,4,217,183,68,20,5,26,86,47,229,51,40] := by
  rw [← slice_slice proofBytes 7216 1024 567 32 (by omega), segmentRead009]
  simp only [slice, segment009, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Opening1WideRead00 : FoldedLeafCodec.decodeWide (slice proofBytes 7783 32) = some (Opening1Coefficients ⟨0,by omega⟩) := by
  rw [Opening1WideBytes00Part0]
  rw [FoldedLeafCodec.decodeWide_eq_some_iff,Opening1WideCoefficient00]
  rfl
theorem Opening1WideCoefficient01 : Opening1Coefficients ⟨1,by omega⟩ = (word 649123668 96431614 631236611 1175431640 799150538 509074271 1573139600 349068507) := by rfl
theorem Opening1WideBytes01Part0 : slice proofBytes 7815 32 = AspisRefine.Pinned.octets [84,215,176,38,254,109,191,5,3,232,159,37,216,169,15,70,202,17,162,47,95,219,87,30,144,52,196,93,219,92,206,20] := by
  rw [← slice_slice proofBytes 7216 1024 599 32 (by omega), segmentRead009]
  simp only [slice, segment009, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Opening1WideRead01 : FoldedLeafCodec.decodeWide (slice proofBytes 7815 32) = some (Opening1Coefficients ⟨1,by omega⟩) := by
  rw [Opening1WideBytes01Part0]
  rw [FoldedLeafCodec.decodeWide_eq_some_iff,Opening1WideCoefficient01]
  rfl
theorem Opening1WideCoefficient02 : Opening1Coefficients ⟨2,by omega⟩ = (word 1322076744 1346271735 1361397419 1231492343 1917487225 1287159890 115129920 5817998) := by rfl
theorem Opening1WideBytes02Part0 : slice proofBytes 7847 32 = AspisRefine.Pinned.octets [72,74,205,78,247,121,62,80,171,70,37,81,247,20,103,73,121,136,74,114,82,128,184,76,64,190,220,6,142,198,88,0] := by
  rw [← slice_slice proofBytes 7216 1024 631 32 (by omega), segmentRead009]
  simp only [slice, segment009, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Opening1WideRead02 : FoldedLeafCodec.decodeWide (slice proofBytes 7847 32) = some (Opening1Coefficients ⟨2,by omega⟩) := by
  rw [Opening1WideBytes02Part0]
  rw [FoldedLeafCodec.decodeWide_eq_some_iff,Opening1WideCoefficient02]
  rfl
theorem Opening1WideCoefficient03 : Opening1Coefficients ⟨3,by omega⟩ = (word 652741334 950948763 1330758602 125128538 1518558381 2009980003 1634187385 1971556666) := by rfl
theorem Opening1WideBytes03Part0 : slice proofBytes 7879 32 = AspisRefine.Pinned.octets [214,10,232,38,155,83,174,56,202,195,81,79,90,79,117,7,173,92,131,90,99,220,205,119,121,184,103,97,58,145,131,117] := by
  rw [← slice_slice proofBytes 7216 1024 663 32 (by omega), segmentRead009]
  simp only [slice, segment009, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Opening1WideRead03 : FoldedLeafCodec.decodeWide (slice proofBytes 7879 32) = some (Opening1Coefficients ⟨3,by omega⟩) := by
  rw [Opening1WideBytes03Part0]
  rw [FoldedLeafCodec.decodeWide_eq_some_iff,Opening1WideCoefficient03]
  rfl
theorem Opening1WideCoefficient04 : Opening1Coefficients ⟨4,by omega⟩ = (word 1008517000 88923538 1786430160 1356486103 1125181089 401558572 1732879017 171356471) := by rfl
theorem Opening1WideBytes04Part0 : slice proofBytes 7911 32 = AspisRefine.Pinned.octets [136,191,28,60,146,221,76,5,208,194,122,106,215,85,218,80,161,230,16,67,44,76,239,23,169,162,73,103,55,177,54,10] := by
  rw [← slice_slice proofBytes 7216 1024 695 32 (by omega), segmentRead009]
  simp only [slice, segment009, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Opening1WideRead04 : FoldedLeafCodec.decodeWide (slice proofBytes 7911 32) = some (Opening1Coefficients ⟨4,by omega⟩) := by
  rw [Opening1WideBytes04Part0]
  rw [FoldedLeafCodec.decodeWide_eq_some_iff,Opening1WideCoefficient04]
  rfl
theorem Opening1WideCoefficient05 : Opening1Coefficients ⟨5,by omega⟩ = (word 1061531124 1627379759 2111513655 1659348454 1295048588 2074129916 403131554 960762825) := by rfl
theorem Opening1WideBytes05Part0 : slice proofBytes 7943 32 = AspisRefine.Pinned.octets [244,173,69,63,47,216,255,96,55,36,219,125,230,165,231,98,140,223,48,77,252,181,160,123,162,76,7,24,201,19,68,57] := by
  rw [← slice_slice proofBytes 7216 1024 727 32 (by omega), segmentRead009]
  simp only [slice, segment009, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Opening1WideRead05 : FoldedLeafCodec.decodeWide (slice proofBytes 7943 32) = some (Opening1Coefficients ⟨5,by omega⟩) := by
  rw [Opening1WideBytes05Part0]
  rw [FoldedLeafCodec.decodeWide_eq_some_iff,Opening1WideCoefficient05]
  rfl
theorem Opening1WideCoefficient06 : Opening1Coefficients ⟨6,by omega⟩ = (word 1268461932 1260100224 1314548057 1023062711 535940467 529694980 1730028110 1537144353) := by rfl
theorem Opening1WideBytes06Part0 : slice proofBytes 7975 32 = AspisRefine.Pinned.octets [108,49,155,75,128,154,27,75,89,105,90,78,183,178,250,60,115,205,241,31,4,129,146,31,78,34,30,103,33,246,158,91] := by
  rw [← slice_slice proofBytes 7216 1024 759 32 (by omega), segmentRead009]
  simp only [slice, segment009, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Opening1WideRead06 : FoldedLeafCodec.decodeWide (slice proofBytes 7975 32) = some (Opening1Coefficients ⟨6,by omega⟩) := by
  rw [Opening1WideBytes06Part0]
  rw [FoldedLeafCodec.decodeWide_eq_some_iff,Opening1WideCoefficient06]
  rfl
attribute [local irreducible] proofBytes
theorem Opening1WideSequenceRead : SelectedFieldSequenceCodec.decodeWide 7 (slice proofBytes 7783 224) = some Opening1Coefficients := by
  apply wide_sequence_read proofBytes 7783 Opening1Coefficients (by rw [proofBytes_length]; omega)
  intro j
  fin_cases j
  · exact Opening1WideRead00
  · exact Opening1WideRead01
  · exact Opening1WideRead02
  · exact Opening1WideRead03
  · exact Opening1WideRead04
  · exact Opening1WideRead05
  · exact Opening1WideRead06
theorem Opening1WideSequenceEncode : slice proofBytes 7783 224 = SelectedFieldSequenceCodec.encodeWide Opening1Coefficients :=
  (SelectedFieldSequenceCodec.encodeWide_of_decode _ _ Opening1WideSequenceRead).symm
#print axioms Opening1WideSequenceRead
#print axioms Opening1WideSequenceEncode
end AspisRefine.PinnedArithmetic
