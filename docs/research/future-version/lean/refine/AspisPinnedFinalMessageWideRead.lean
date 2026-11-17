import AspisPinnedFinalMessageValues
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
theorem FinalMessageWideCoefficient00 : FinalMessageValues ⟨0,by omega⟩ = (word 1213667367 813612957 1407149891 1066313972 1402109752 1212378485 230946242 1892204200) := by rfl
theorem FinalMessageWideBytes00Part0 : slice proofBytes 8007 32 = AspisRefine.Pinned.octets [39,24,87,72,157,191,126,48,67,103,223,83,244,168,142,63,56,127,146,83,117,109,67,72,194,245,195,13,168,190,200,112] := by
  rw [← slice_slice proofBytes 7216 1024 791 32 (by omega), segmentRead009]
  simp only [slice, segment009, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem FinalMessageWideRead00 : FoldedLeafCodec.decodeWide (slice proofBytes 8007 32) = some (FinalMessageValues ⟨0,by omega⟩) := by
  rw [FinalMessageWideBytes00Part0]
  rw [FoldedLeafCodec.decodeWide_eq_some_iff,FinalMessageWideCoefficient00]
  rfl
theorem FinalMessageWideCoefficient01 : FinalMessageValues ⟨1,by omega⟩ = (word 2002895451 953660078 557004559 920382345 1892417994 1292801089 1711431510 1448758410) := by rfl
theorem FinalMessageWideBytes01Part0 : slice proofBytes 8039 32 = AspisRefine.Pinned.octets [91,194,97,119,174,178,215,56,15,55,51,33,137,235,219,54,202,1,204,112,65,148,14,77,86,95,2,102,138,76,90,86] := by
  rw [← slice_slice proofBytes 7216 1024 823 32 (by omega), segmentRead009]
  simp only [slice, segment009, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem FinalMessageWideRead01 : FoldedLeafCodec.decodeWide (slice proofBytes 8039 32) = some (FinalMessageValues ⟨1,by omega⟩) := by
  rw [FinalMessageWideBytes01Part0]
  rw [FoldedLeafCodec.decodeWide_eq_some_iff,FinalMessageWideCoefficient01]
  rfl
theorem FinalMessageWideCoefficient02 : FinalMessageValues ⟨2,by omega⟩ = (word 1880912690 660280061 1186833777 297197628 922682951 1337023565 545965685 366803473) := by rfl
theorem FinalMessageWideBytes02Part0 : slice proofBytes 8071 32 = AspisRefine.Pinned.octets [50,115,28,112,253,18,91,39,113,165,189,70,60,224,182,17,71,6,255,54,77,92,177,79,117,198,138,32,17,250,220,21] := by
  rw [← slice_slice proofBytes 7216 1024 855 32 (by omega), segmentRead009]
  simp only [slice, segment009, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem FinalMessageWideRead02 : FoldedLeafCodec.decodeWide (slice proofBytes 8071 32) = some (FinalMessageValues ⟨2,by omega⟩) := by
  rw [FinalMessageWideBytes02Part0]
  rw [FoldedLeafCodec.decodeWide_eq_some_iff,FinalMessageWideCoefficient02]
  rfl
theorem FinalMessageWideCoefficient03 : FinalMessageValues ⟨3,by omega⟩ = (word 1362666293 911857269 1552563394 149296628 952313246 2120128743 646266367 770823197) := by rfl
theorem FinalMessageWideBytes03Part0 : slice proofBytes 8103 32 = AspisRefine.Pinned.octets [53,163,56,81,117,214,89,54,194,60,138,92,244,21,230,8,158,37,195,56,231,152,94,126,255,61,133,38,29,212,241,45] := by
  rw [← slice_slice proofBytes 7216 1024 887 32 (by omega), segmentRead009]
  simp only [slice, segment009, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem FinalMessageWideRead03 : FoldedLeafCodec.decodeWide (slice proofBytes 8103 32) = some (FinalMessageValues ⟨3,by omega⟩) := by
  rw [FinalMessageWideBytes03Part0]
  rw [FoldedLeafCodec.decodeWide_eq_some_iff,FinalMessageWideCoefficient03]
  rfl
theorem FinalMessageWideCoefficient04 : FinalMessageValues ⟨4,by omega⟩ = (word 826798254 1904578664 1291927052 1994897758 289426841 727445281 869799204 1927009626) := by rfl
theorem FinalMessageWideBytes04Part0 : slice proofBytes 8135 32 = AspisRefine.Pinned.octets [174,240,71,49,104,144,133,113,12,62,1,77,94,185,231,118,153,77,64,17,33,239,91,43,36,21,216,51,90,213,219,114] := by
  rw [← slice_slice proofBytes 7216 1024 919 32 (by omega), segmentRead009]
  simp only [slice, segment009, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem FinalMessageWideRead04 : FoldedLeafCodec.decodeWide (slice proofBytes 8135 32) = some (FinalMessageValues ⟨4,by omega⟩) := by
  rw [FinalMessageWideBytes04Part0]
  rw [FoldedLeafCodec.decodeWide_eq_some_iff,FinalMessageWideCoefficient04]
  rfl
theorem FinalMessageWideCoefficient05 : FinalMessageValues ⟨5,by omega⟩ = (word 701766016 1786921711 929497062 45896138 1452004862 952601227 536486153 158584055) := by rfl
theorem FinalMessageWideBytes05Part0 : slice proofBytes 8167 32 = AspisRefine.Pinned.octets [128,25,212,41,239,66,130,106,230,255,102,55,202,81,188,2,254,213,139,86,139,138,199,56,9,33,250,31,247,204,115,9] := by
  rw [← slice_slice proofBytes 7216 1024 951 32 (by omega), segmentRead009]
  simp only [slice, segment009, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem FinalMessageWideRead05 : FoldedLeafCodec.decodeWide (slice proofBytes 8167 32) = some (FinalMessageValues ⟨5,by omega⟩) := by
  rw [FinalMessageWideBytes05Part0]
  rw [FoldedLeafCodec.decodeWide_eq_some_iff,FinalMessageWideCoefficient05]
  rfl
theorem FinalMessageWideCoefficient06 : FinalMessageValues ⟨6,by omega⟩ = (word 1734560868 546381972 1639882131 1252371562 893595628 1094481224 76206554 443509071) := by rfl
theorem FinalMessageWideBytes06Part0 : slice proofBytes 8199 32 = AspisRefine.Pinned.octets [100,76,99,103,148,32,145,32,147,157,190,97,106,172,165,74,236,47,67,53,72,117,60,65,218,209,138,4,79,105,111,26] := by
  rw [← slice_slice proofBytes 7216 1024 983 32 (by omega), segmentRead009]
  simp only [slice, segment009, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem FinalMessageWideRead06 : FoldedLeafCodec.decodeWide (slice proofBytes 8199 32) = some (FinalMessageValues ⟨6,by omega⟩) := by
  rw [FinalMessageWideBytes06Part0]
  rw [FoldedLeafCodec.decodeWide_eq_some_iff,FinalMessageWideCoefficient06]
  rfl
theorem FinalMessageWideCoefficient07 : FinalMessageValues ⟨7,by omega⟩ = (word 569767527 1427717573 1504072235 766459532 1136083084 527494939 376967863 1273957856) := by rfl
theorem FinalMessageWideBytes07Part0 : slice proofBytes 8231 9 = AspisRefine.Pinned.octets [103,246,245,33,197,61,25,85,43] := by
  rw [← slice_slice proofBytes 7216 1024 1015 9 (by omega), segmentRead009]
  simp only [slice, segment009, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem FinalMessageWideBytes07Part1 : slice proofBytes 8240 23 = AspisRefine.Pinned.octets [82,166,89,140,62,175,45,140,64,183,67,27,239,112,31,183,18,120,22,224,13,239,75] := by
  rw [← slice_slice proofBytes 8240 1024 0 23 (by omega), segmentRead010]
  simp only [slice, segment010, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem FinalMessageWideRead07 : FoldedLeafCodec.decodeWide (slice proofBytes 8231 32) = some (FinalMessageValues ⟨7,by omega⟩) := by
  rw [slice_join proofBytes 8231 9 23]
  rw [FinalMessageWideBytes07Part0, FinalMessageWideBytes07Part1]
  rw [FoldedLeafCodec.decodeWide_eq_some_iff,FinalMessageWideCoefficient07]
  rfl
theorem FinalMessageWideCoefficient08 : FinalMessageValues ⟨8,by omega⟩ = (word 40985726 2077261552 815186184 1221210842 1266598038 1679999064 600855812 1700107522) := by rfl
theorem FinalMessageWideBytes08Part0 : slice proofBytes 8263 32 = AspisRefine.Pinned.octets [126,100,113,2,240,126,208,123,8,193,150,48,218,50,202,72,150,192,126,75,88,192,34,100,4,85,208,35,2,149,85,101] := by
  rw [← slice_slice proofBytes 8240 1024 23 32 (by omega), segmentRead010]
  simp only [slice, segment010, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem FinalMessageWideRead08 : FoldedLeafCodec.decodeWide (slice proofBytes 8263 32) = some (FinalMessageValues ⟨8,by omega⟩) := by
  rw [FinalMessageWideBytes08Part0]
  rw [FoldedLeafCodec.decodeWide_eq_some_iff,FinalMessageWideCoefficient08]
  rfl
theorem FinalMessageWideCoefficient09 : FinalMessageValues ⟨9,by omega⟩ = (word 1738068416 1038636041 1981653355 1620136026 1954754734 1932749779 1253966448 1154563041) := by rfl
theorem FinalMessageWideBytes09Part0 : slice proofBytes 8295 32 = AspisRefine.Pinned.octets [192,209,152,103,9,84,232,61,107,161,29,118,90,80,145,96,174,48,131,116,211,107,51,115,112,2,190,74,225,59,209,68] := by
  rw [← slice_slice proofBytes 8240 1024 55 32 (by omega), segmentRead010]
  simp only [slice, segment010, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem FinalMessageWideRead09 : FoldedLeafCodec.decodeWide (slice proofBytes 8295 32) = some (FinalMessageValues ⟨9,by omega⟩) := by
  rw [FinalMessageWideBytes09Part0]
  rw [FoldedLeafCodec.decodeWide_eq_some_iff,FinalMessageWideCoefficient09]
  rfl
theorem FinalMessageWideCoefficient10 : FinalMessageValues ⟨10,by omega⟩ = (word 81466254 1563301421 217830750 1781109876 1736384049 144298571 839653157 1077327547) := by rfl
theorem FinalMessageWideBytes10Part0 : slice proofBytes 8327 32 = AspisRefine.Pinned.octets [142,19,219,4,45,22,46,93,94,213,251,12,116,148,41,106,49,30,127,103,75,210,153,8,37,23,12,50,187,182,54,64] := by
  rw [← slice_slice proofBytes 8240 1024 87 32 (by omega), segmentRead010]
  simp only [slice, segment010, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem FinalMessageWideRead10 : FoldedLeafCodec.decodeWide (slice proofBytes 8327 32) = some (FinalMessageValues ⟨10,by omega⟩) := by
  rw [FinalMessageWideBytes10Part0]
  rw [FoldedLeafCodec.decodeWide_eq_some_iff,FinalMessageWideCoefficient10]
  rfl
theorem FinalMessageWideCoefficient11 : FinalMessageValues ⟨11,by omega⟩ = (word 1706684148 921988922 1154085551 662839737 1908473997 360723301 765506805 1449232563) := by rfl
theorem FinalMessageWideBytes11Part0 : slice proofBytes 8359 32 = AspisRefine.Pinned.octets [244,238,185,101,58,111,244,54,175,242,201,68,185,33,130,39,141,0,193,113,101,51,128,21,245,180,160,45,179,136,97,86] := by
  rw [← slice_slice proofBytes 8240 1024 119 32 (by omega), segmentRead010]
  simp only [slice, segment010, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem FinalMessageWideRead11 : FoldedLeafCodec.decodeWide (slice proofBytes 8359 32) = some (FinalMessageValues ⟨11,by omega⟩) := by
  rw [FinalMessageWideBytes11Part0]
  rw [FoldedLeafCodec.decodeWide_eq_some_iff,FinalMessageWideCoefficient11]
  rfl
theorem FinalMessageWideCoefficient12 : FinalMessageValues ⟨12,by omega⟩ = (word 791729310 1099013888 1545474896 546014370 1055382302 600854957 2017071000 1058194325) := by rfl
theorem FinalMessageWideBytes12Part0 : slice proofBytes 8391 32 = AspisRefine.Pinned.octets [158,212,48,47,0,159,129,65,80,19,30,92,162,132,139,32,30,219,231,62,173,81,208,35,152,15,58,120,149,195,18,63] := by
  rw [← slice_slice proofBytes 8240 1024 151 32 (by omega), segmentRead010]
  simp only [slice, segment010, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem FinalMessageWideRead12 : FoldedLeafCodec.decodeWide (slice proofBytes 8391 32) = some (FinalMessageValues ⟨12,by omega⟩) := by
  rw [FinalMessageWideBytes12Part0]
  rw [FoldedLeafCodec.decodeWide_eq_some_iff,FinalMessageWideCoefficient12]
  rfl
theorem FinalMessageWideCoefficient13 : FinalMessageValues ⟨13,by omega⟩ = (word 2040755468 716815140 1477303637 773613905 1592352310 281416948 631311106 1835926509) := by rfl
theorem FinalMessageWideBytes13Part0 : slice proofBytes 8423 32 = AspisRefine.Pinned.octets [12,117,163,121,36,187,185,42,85,221,13,88,81,105,28,46,54,94,233,94,244,20,198,16,2,11,161,37,237,3,110,109] := by
  rw [← slice_slice proofBytes 8240 1024 183 32 (by omega), segmentRead010]
  simp only [slice, segment010, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem FinalMessageWideRead13 : FoldedLeafCodec.decodeWide (slice proofBytes 8423 32) = some (FinalMessageValues ⟨13,by omega⟩) := by
  rw [FinalMessageWideBytes13Part0]
  rw [FoldedLeafCodec.decodeWide_eq_some_iff,FinalMessageWideCoefficient13]
  rfl
theorem FinalMessageWideCoefficient14 : FinalMessageValues ⟨14,by omega⟩ = (word 957752921 125264841 891846573 610486465 2109076135 49218582 372688874 8561597) := by rfl
theorem FinalMessageWideBytes14Part0 : slice proofBytes 8455 32 = AspisRefine.Pinned.octets [89,38,22,57,201,99,119,7,173,127,40,53,193,72,99,36,167,242,181,125,22,4,239,2,234,199,54,22,189,163,130,0] := by
  rw [← slice_slice proofBytes 8240 1024 215 32 (by omega), segmentRead010]
  simp only [slice, segment010, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem FinalMessageWideRead14 : FoldedLeafCodec.decodeWide (slice proofBytes 8455 32) = some (FinalMessageValues ⟨14,by omega⟩) := by
  rw [FinalMessageWideBytes14Part0]
  rw [FoldedLeafCodec.decodeWide_eq_some_iff,FinalMessageWideCoefficient14]
  rfl
theorem FinalMessageWideCoefficient15 : FinalMessageValues ⟨15,by omega⟩ = (word 1739234899 1697759587 959978287 1273913376 1086921205 2138272825 1925879882 1533915518) := by rfl
theorem FinalMessageWideBytes15Part0 : slice proofBytes 8487 32 = AspisRefine.Pinned.octets [83,158,170,103,99,193,49,101,47,27,56,57,32,96,238,75,245,25,201,64,57,116,115,127,74,152,202,114,126,177,109,91] := by
  rw [← slice_slice proofBytes 8240 1024 247 32 (by omega), segmentRead010]
  simp only [slice, segment010, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem FinalMessageWideRead15 : FoldedLeafCodec.decodeWide (slice proofBytes 8487 32) = some (FinalMessageValues ⟨15,by omega⟩) := by
  rw [FinalMessageWideBytes15Part0]
  rw [FoldedLeafCodec.decodeWide_eq_some_iff,FinalMessageWideCoefficient15]
  rfl
theorem FinalMessageWideCoefficient16 : FinalMessageValues ⟨16,by omega⟩ = (word 751593879 808070751 1584866399 35810466 1361495387 1063123509 215986458 1841095909) := by rfl
theorem FinalMessageWideBytes16Part0 : slice proofBytes 8519 32 = AspisRefine.Pinned.octets [151,105,204,44,95,46,42,48,95,36,119,94,162,108,34,2,91,197,38,81,53,250,93,63,26,177,223,12,229,228,188,109] := by
  rw [← slice_slice proofBytes 8240 1024 279 32 (by omega), segmentRead010]
  simp only [slice, segment010, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem FinalMessageWideRead16 : FoldedLeafCodec.decodeWide (slice proofBytes 8519 32) = some (FinalMessageValues ⟨16,by omega⟩) := by
  rw [FinalMessageWideBytes16Part0]
  rw [FoldedLeafCodec.decodeWide_eq_some_iff,FinalMessageWideCoefficient16]
  rfl
theorem FinalMessageWideCoefficient17 : FinalMessageValues ⟨17,by omega⟩ = (word 1240286347 673037698 1145852876 1041509897 748559103 1277064078 817980808 343424958) := by rfl
theorem FinalMessageWideBytes17Part0 : slice proofBytes 8551 32 = AspisRefine.Pinned.octets [139,68,237,73,130,189,29,40,204,83,76,68,9,46,20,62,255,26,158,44,142,115,30,76,136,101,193,48,190,63,120,20] := by
  rw [← slice_slice proofBytes 8240 1024 311 32 (by omega), segmentRead010]
  simp only [slice, segment010, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem FinalMessageWideRead17 : FoldedLeafCodec.decodeWide (slice proofBytes 8551 32) = some (FinalMessageValues ⟨17,by omega⟩) := by
  rw [FinalMessageWideBytes17Part0]
  rw [FoldedLeafCodec.decodeWide_eq_some_iff,FinalMessageWideCoefficient17]
  rfl
theorem FinalMessageWideCoefficient18 : FinalMessageValues ⟨18,by omega⟩ = (word 1211672466 2007098220 1990770429 1774169198 175930457 1287461035 641631008 1061682432) := by rfl
theorem FinalMessageWideBytes18Part0 : slice proofBytes 8583 32 = AspisRefine.Pinned.octets [146,167,56,72,108,227,161,119,253,190,168,118,110,172,191,105,89,124,124,10,171,24,189,76,32,131,62,38,0,253,71,63] := by
  rw [← slice_slice proofBytes 8240 1024 343 32 (by omega), segmentRead010]
  simp only [slice, segment010, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem FinalMessageWideRead18 : FoldedLeafCodec.decodeWide (slice proofBytes 8583 32) = some (FinalMessageValues ⟨18,by omega⟩) := by
  rw [FinalMessageWideBytes18Part0]
  rw [FoldedLeafCodec.decodeWide_eq_some_iff,FinalMessageWideCoefficient18]
  rfl
theorem FinalMessageWideCoefficient19 : FinalMessageValues ⟨19,by omega⟩ = (word 756028143 1888813554 1972575303 2070576874 666077865 1433541773 1072857355 967758545) := by rfl
theorem FinalMessageWideBytes19Part0 : slice proofBytes 8615 32 = AspisRefine.Pinned.octets [239,18,16,45,242,1,149,112,71,28,147,117,234,126,106,123,169,138,179,39,141,28,114,85,11,129,242,63,209,210,174,57] := by
  rw [← slice_slice proofBytes 8240 1024 375 32 (by omega), segmentRead010]
  simp only [slice, segment010, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem FinalMessageWideRead19 : FoldedLeafCodec.decodeWide (slice proofBytes 8615 32) = some (FinalMessageValues ⟨19,by omega⟩) := by
  rw [FinalMessageWideBytes19Part0]
  rw [FoldedLeafCodec.decodeWide_eq_some_iff,FinalMessageWideCoefficient19]
  rfl
theorem FinalMessageWideCoefficient20 : FinalMessageValues ⟨20,by omega⟩ = (word 1427230089 1648723266 2446663 1517011596 2000549500 628428508 932028528 208088860) := by rfl
theorem FinalMessageWideBytes20Part0 : slice proofBytes 8647 32 = AspisRefine.Pinned.octets [137,205,17,85,66,133,69,98,71,85,37,0,140,194,107,90,124,246,61,119,220,14,117,37,112,160,141,55,28,47,103,12] := by
  rw [← slice_slice proofBytes 8240 1024 407 32 (by omega), segmentRead010]
  simp only [slice, segment010, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem FinalMessageWideRead20 : FoldedLeafCodec.decodeWide (slice proofBytes 8647 32) = some (FinalMessageValues ⟨20,by omega⟩) := by
  rw [FinalMessageWideBytes20Part0]
  rw [FoldedLeafCodec.decodeWide_eq_some_iff,FinalMessageWideCoefficient20]
  rfl
theorem FinalMessageWideCoefficient21 : FinalMessageValues ⟨21,by omega⟩ = (word 1365805159 507202732 734531367 1262848629 1131543424 67322234 1552721576 1738479331) := by rfl
theorem FinalMessageWideBytes21Part0 : slice proofBytes 8679 32 = AspisRefine.Pinned.octets [103,136,104,81,172,76,59,30,39,15,200,43,117,138,69,75,128,251,113,67,122,65,3,4,168,166,140,92,227,22,159,103] := by
  rw [← slice_slice proofBytes 8240 1024 439 32 (by omega), segmentRead010]
  simp only [slice, segment010, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem FinalMessageWideRead21 : FoldedLeafCodec.decodeWide (slice proofBytes 8679 32) = some (FinalMessageValues ⟨21,by omega⟩) := by
  rw [FinalMessageWideBytes21Part0]
  rw [FoldedLeafCodec.decodeWide_eq_some_iff,FinalMessageWideCoefficient21]
  rfl
theorem FinalMessageWideCoefficient22 : FinalMessageValues ⟨22,by omega⟩ = (word 1400394723 422684986 1748176610 103254916 107062810 1179612014 1103261431 804441243) := by rfl
theorem FinalMessageWideBytes22Part0 : slice proofBytes 8711 32 = AspisRefine.Pinned.octets [227,83,120,83,58,169,49,25,226,14,51,104,132,139,39,6,26,166,97,6,110,115,79,70,247,110,194,65,155,204,242,47] := by
  rw [← slice_slice proofBytes 8240 1024 471 32 (by omega), segmentRead010]
  simp only [slice, segment010, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem FinalMessageWideRead22 : FoldedLeafCodec.decodeWide (slice proofBytes 8711 32) = some (FinalMessageValues ⟨22,by omega⟩) := by
  rw [FinalMessageWideBytes22Part0]
  rw [FoldedLeafCodec.decodeWide_eq_some_iff,FinalMessageWideCoefficient22]
  rfl
theorem FinalMessageWideCoefficient23 : FinalMessageValues ⟨23,by omega⟩ = (word 1353093512 731853579 67160740 1619860889 236269217 1263539210 832904608 769335086) := by rfl
theorem FinalMessageWideBytes23Part0 : slice proofBytes 8743 32 = AspisRefine.Pinned.octets [136,145,166,80,11,51,159,43,164,202,0,4,153,29,141,96,161,46,21,14,10,20,80,75,160,29,165,49,46,31,219,45] := by
  rw [← slice_slice proofBytes 8240 1024 503 32 (by omega), segmentRead010]
  simp only [slice, segment010, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem FinalMessageWideRead23 : FoldedLeafCodec.decodeWide (slice proofBytes 8743 32) = some (FinalMessageValues ⟨23,by omega⟩) := by
  rw [FinalMessageWideBytes23Part0]
  rw [FoldedLeafCodec.decodeWide_eq_some_iff,FinalMessageWideCoefficient23]
  rfl
theorem FinalMessageWideCoefficient24 : FinalMessageValues ⟨24,by omega⟩ = (word 2032020984 1186504707 368739285 347985122 1258351098 1129109443 119468654 1066674864) := by rfl
theorem FinalMessageWideBytes24Part0 : slice proofBytes 8775 32 = AspisRefine.Pinned.octets [248,45,30,121,3,160,184,70,213,131,250,21,226,212,189,20,250,233,0,75,195,215,76,67,110,242,30,7,176,42,148,63] := by
  rw [← slice_slice proofBytes 8240 1024 535 32 (by omega), segmentRead010]
  simp only [slice, segment010, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem FinalMessageWideRead24 : FoldedLeafCodec.decodeWide (slice proofBytes 8775 32) = some (FinalMessageValues ⟨24,by omega⟩) := by
  rw [FinalMessageWideBytes24Part0]
  rw [FoldedLeafCodec.decodeWide_eq_some_iff,FinalMessageWideCoefficient24]
  rfl
theorem FinalMessageWideCoefficient25 : FinalMessageValues ⟨25,by omega⟩ = (word 919343220 499620580 1936402594 675935549 1080748348 573538804 1303715547 1571772747) := by rfl
theorem FinalMessageWideBytes25Part0 : slice proofBytes 8807 32 = AspisRefine.Pinned.octets [116,16,204,54,228,154,199,29,162,40,107,115,61,245,73,40,60,233,106,64,244,129,47,34,219,30,181,77,75,89,175,93] := by
  rw [← slice_slice proofBytes 8240 1024 567 32 (by omega), segmentRead010]
  simp only [slice, segment010, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem FinalMessageWideRead25 : FoldedLeafCodec.decodeWide (slice proofBytes 8807 32) = some (FinalMessageValues ⟨25,by omega⟩) := by
  rw [FinalMessageWideBytes25Part0]
  rw [FoldedLeafCodec.decodeWide_eq_some_iff,FinalMessageWideCoefficient25]
  rfl
theorem FinalMessageWideCoefficient26 : FinalMessageValues ⟨26,by omega⟩ = (word 1077550674 1865434086 1617690904 189370635 1377716938 1338708756 227398819 1443889058) := by rfl
theorem FinalMessageWideBytes26Part0 : slice proofBytes 8839 32 = AspisRefine.Pinned.octets [82,30,58,64,230,67,48,111,24,1,108,96,11,145,73,11,202,74,30,82,20,19,203,79,163,212,141,13,162,255,15,86] := by
  rw [← slice_slice proofBytes 8240 1024 599 32 (by omega), segmentRead010]
  simp only [slice, segment010, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem FinalMessageWideRead26 : FoldedLeafCodec.decodeWide (slice proofBytes 8839 32) = some (FinalMessageValues ⟨26,by omega⟩) := by
  rw [FinalMessageWideBytes26Part0]
  rw [FoldedLeafCodec.decodeWide_eq_some_iff,FinalMessageWideCoefficient26]
  rfl
theorem FinalMessageWideCoefficient27 : FinalMessageValues ⟨27,by omega⟩ = (word 1339962493 1073833835 520806336 1910940601 598849932 1244099351 2020040453 2037057138) := by rfl
theorem FinalMessageWideBytes27Part0 : slice proofBytes 8871 32 = AspisRefine.Pinned.octets [125,52,222,79,107,103,1,64,192,223,10,31,185,163,230,113,140,185,177,35,23,115,39,74,5,95,103,120,114,6,107,121] := by
  rw [← slice_slice proofBytes 8240 1024 631 32 (by omega), segmentRead010]
  simp only [slice, segment010, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem FinalMessageWideRead27 : FoldedLeafCodec.decodeWide (slice proofBytes 8871 32) = some (FinalMessageValues ⟨27,by omega⟩) := by
  rw [FinalMessageWideBytes27Part0]
  rw [FoldedLeafCodec.decodeWide_eq_some_iff,FinalMessageWideCoefficient27]
  rfl
theorem FinalMessageWideCoefficient28 : FinalMessageValues ⟨28,by omega⟩ = (word 770888467 789102194 1194338439 133011904 1639320894 179525265 1889270345 1780791738) := by rfl
theorem FinalMessageWideBytes28Part0 : slice proofBytes 8903 32 = AspisRefine.Pinned.octets [19,211,242,45,114,190,8,47,135,40,48,71,192,153,237,7,62,13,182,97,145,86,179,10,73,250,155,112,186,185,36,106] := by
  rw [← slice_slice proofBytes 8240 1024 663 32 (by omega), segmentRead010]
  simp only [slice, segment010, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem FinalMessageWideRead28 : FoldedLeafCodec.decodeWide (slice proofBytes 8903 32) = some (FinalMessageValues ⟨28,by omega⟩) := by
  rw [FinalMessageWideBytes28Part0]
  rw [FoldedLeafCodec.decodeWide_eq_some_iff,FinalMessageWideCoefficient28]
  rfl
theorem FinalMessageWideCoefficient29 : FinalMessageValues ⟨29,by omega⟩ = (word 1958184019 1834450816 1665574902 1894693592 1896311131 662530775 324417899 1624795963) := by rfl
theorem FinalMessageWideBytes29Part0 : slice proofBytes 8935 32 = AspisRefine.Pinned.octets [83,132,183,116,128,127,87,109,246,167,70,99,216,186,238,112,91,105,7,113,215,106,125,39,107,57,86,19,59,107,216,96] := by
  rw [← slice_slice proofBytes 8240 1024 695 32 (by omega), segmentRead010]
  simp only [slice, segment010, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem FinalMessageWideRead29 : FoldedLeafCodec.decodeWide (slice proofBytes 8935 32) = some (FinalMessageValues ⟨29,by omega⟩) := by
  rw [FinalMessageWideBytes29Part0]
  rw [FoldedLeafCodec.decodeWide_eq_some_iff,FinalMessageWideCoefficient29]
  rfl
theorem FinalMessageWideCoefficient30 : FinalMessageValues ⟨30,by omega⟩ = (word 1004505928 1022597149 1565631316 1432639353 1457205385 158525068 1613242693 976766208) := by rfl
theorem FinalMessageWideBytes30Part0 : slice proofBytes 8967 32 = AspisRefine.Pinned.octets [72,139,223,59,29,152,243,60,84,163,81,93,121,87,100,85,137,48,219,86,140,230,114,9,69,33,40,96,0,69,56,58] := by
  rw [← slice_slice proofBytes 8240 1024 727 32 (by omega), segmentRead010]
  simp only [slice, segment010, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem FinalMessageWideRead30 : FoldedLeafCodec.decodeWide (slice proofBytes 8967 32) = some (FinalMessageValues ⟨30,by omega⟩) := by
  rw [FinalMessageWideBytes30Part0]
  rw [FoldedLeafCodec.decodeWide_eq_some_iff,FinalMessageWideCoefficient30]
  rfl
theorem FinalMessageWideCoefficient31 : FinalMessageValues ⟨31,by omega⟩ = (word 1773492390 1851153202 1624910221 909678176 2081799927 1049870639 1464528567 94345376) := by rfl
theorem FinalMessageWideBytes31Part0 : slice proofBytes 8999 32 = AspisRefine.Pinned.octets [166,88,181,105,50,91,86,110,141,41,218,96,96,150,56,54,247,190,21,124,47,193,147,62,183,238,74,87,160,152,159,5] := by
  rw [← slice_slice proofBytes 8240 1024 759 32 (by omega), segmentRead010]
  simp only [slice, segment010, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem FinalMessageWideRead31 : FoldedLeafCodec.decodeWide (slice proofBytes 8999 32) = some (FinalMessageValues ⟨31,by omega⟩) := by
  rw [FinalMessageWideBytes31Part0]
  rw [FoldedLeafCodec.decodeWide_eq_some_iff,FinalMessageWideCoefficient31]
  rfl
theorem FinalMessageWideCoefficient32 : FinalMessageValues ⟨32,by omega⟩ = (word 965491571 1577915901 90082722 1860944331 981936563 583530391 400888017 390354927) := by rfl
theorem FinalMessageWideBytes32Part0 : slice proofBytes 9031 32 = AspisRefine.Pinned.octets [115,59,140,57,253,21,13,94,162,141,94,5,203,193,235,110,179,41,135,58,151,247,199,34,209,16,229,23,239,87,68,23] := by
  rw [← slice_slice proofBytes 8240 1024 791 32 (by omega), segmentRead010]
  simp only [slice, segment010, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem FinalMessageWideRead32 : FoldedLeafCodec.decodeWide (slice proofBytes 9031 32) = some (FinalMessageValues ⟨32,by omega⟩) := by
  rw [FinalMessageWideBytes32Part0]
  rw [FoldedLeafCodec.decodeWide_eq_some_iff,FinalMessageWideCoefficient32]
  rfl
theorem FinalMessageWideCoefficient33 : FinalMessageValues ⟨33,by omega⟩ = (word 1472111981 135957766 700456534 1921974776 1274128909 1677442717 949319292 707987642) := by rfl
theorem FinalMessageWideBytes33Part0 : slice proofBytes 9063 32 = AspisRefine.Pinned.octets [109,165,190,87,6,141,26,8,86,30,192,41,248,1,143,114,13,170,241,75,157,190,251,99,124,118,149,56,186,8,51,42] := by
  rw [← slice_slice proofBytes 8240 1024 823 32 (by omega), segmentRead010]
  simp only [slice, segment010, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem FinalMessageWideRead33 : FoldedLeafCodec.decodeWide (slice proofBytes 9063 32) = some (FinalMessageValues ⟨33,by omega⟩) := by
  rw [FinalMessageWideBytes33Part0]
  rw [FoldedLeafCodec.decodeWide_eq_some_iff,FinalMessageWideCoefficient33]
  rfl
theorem FinalMessageWideCoefficient34 : FinalMessageValues ⟨34,by omega⟩ = (word 695333426 1459316988 1376598833 2061015321 1079705427 1111491005 1442601209 1057885874) := by rfl
theorem FinalMessageWideBytes34Part0 : slice proofBytes 9095 32 = AspisRefine.Pinned.octets [50,242,113,41,252,104,251,86,49,59,13,82,25,153,216,122,83,255,90,64,189,1,64,66,249,88,252,85,178,14,14,63] := by
  rw [← slice_slice proofBytes 8240 1024 855 32 (by omega), segmentRead010]
  simp only [slice, segment010, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem FinalMessageWideRead34 : FoldedLeafCodec.decodeWide (slice proofBytes 9095 32) = some (FinalMessageValues ⟨34,by omega⟩) := by
  rw [FinalMessageWideBytes34Part0]
  rw [FoldedLeafCodec.decodeWide_eq_some_iff,FinalMessageWideCoefficient34]
  rfl
theorem FinalMessageWideCoefficient35 : FinalMessageValues ⟨35,by omega⟩ = (word 773225407 536336896 1832688748 694768904 178865529 179821784 1259195074 2106577592) := by rfl
theorem FinalMessageWideBytes35Part0 : slice proofBytes 9127 32 = AspisRefine.Pinned.octets [191,123,22,46,0,218,247,31,108,156,60,109,8,85,105,41,121,69,169,10,216,220,183,10,194,202,13,75,184,210,143,125] := by
  rw [← slice_slice proofBytes 8240 1024 887 32 (by omega), segmentRead010]
  simp only [slice, segment010, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem FinalMessageWideRead35 : FoldedLeafCodec.decodeWide (slice proofBytes 9127 32) = some (FinalMessageValues ⟨35,by omega⟩) := by
  rw [FinalMessageWideBytes35Part0]
  rw [FoldedLeafCodec.decodeWide_eq_some_iff,FinalMessageWideCoefficient35]
  rfl
theorem FinalMessageWideCoefficient36 : FinalMessageValues ⟨36,by omega⟩ = (word 97059888 1029978200 684868367 976842103 2067396965 1332387641 1084141282 1404862811) := by rfl
theorem FinalMessageWideBytes36Part0 : slice proofBytes 9159 32 = AspisRefine.Pinned.octets [48,4,201,5,88,56,100,61,15,67,210,40,119,109,57,58,101,249,57,123,57,159,106,79,226,174,158,64,91,129,188,83] := by
  rw [← slice_slice proofBytes 8240 1024 919 32 (by omega), segmentRead010]
  simp only [slice, segment010, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem FinalMessageWideRead36 : FoldedLeafCodec.decodeWide (slice proofBytes 9159 32) = some (FinalMessageValues ⟨36,by omega⟩) := by
  rw [FinalMessageWideBytes36Part0]
  rw [FoldedLeafCodec.decodeWide_eq_some_iff,FinalMessageWideCoefficient36]
  rfl
theorem FinalMessageWideCoefficient37 : FinalMessageValues ⟨37,by omega⟩ = (word 1699573066 1829985965 1037842756 1048156995 495356252 1641777978 2106411162 827264285) := by rfl
theorem FinalMessageWideBytes37Part0 : slice proofBytes 9191 32 = AspisRefine.Pinned.octets [74,109,77,101,173,94,19,109,68,57,220,61,67,155,121,62,92,137,134,29,58,139,219,97,154,72,141,125,29,13,79,49] := by
  rw [← slice_slice proofBytes 8240 1024 951 32 (by omega), segmentRead010]
  simp only [slice, segment010, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem FinalMessageWideRead37 : FoldedLeafCodec.decodeWide (slice proofBytes 9191 32) = some (FinalMessageValues ⟨37,by omega⟩) := by
  rw [FinalMessageWideBytes37Part0]
  rw [FoldedLeafCodec.decodeWide_eq_some_iff,FinalMessageWideCoefficient37]
  rfl
theorem FinalMessageWideCoefficient38 : FinalMessageValues ⟨38,by omega⟩ = (word 654256867 1416688936 190582695 1719892130 2022121743 182689139 1423723770 1484067363) := by rfl
theorem FinalMessageWideBytes38Part0 : slice proofBytes 9223 32 = AspisRefine.Pinned.octets [227,42,255,38,40,245,112,84,167,15,92,11,162,120,131,102,15,33,135,120,115,157,227,10,250,76,220,84,35,18,117,88] := by
  rw [← slice_slice proofBytes 8240 1024 983 32 (by omega), segmentRead010]
  simp only [slice, segment010, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem FinalMessageWideRead38 : FoldedLeafCodec.decodeWide (slice proofBytes 9223 32) = some (FinalMessageValues ⟨38,by omega⟩) := by
  rw [FinalMessageWideBytes38Part0]
  rw [FoldedLeafCodec.decodeWide_eq_some_iff,FinalMessageWideCoefficient38]
  rfl
theorem FinalMessageWideCoefficient39 : FinalMessageValues ⟨39,by omega⟩ = (word 588560971 1983147768 828165522 132028568 1093531756 2016444521 874627610 1900437752) := by rfl
theorem FinalMessageWideBytes39Part0 : slice proofBytes 9255 9 = AspisRefine.Pinned.octets [75,186,20,35,248,110,52,118,146] := by
  rw [← slice_slice proofBytes 8240 1024 1015 9 (by omega), segmentRead010]
  simp only [slice, segment010, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem FinalMessageWideBytes39Part1 : slice proofBytes 9264 23 = AspisRefine.Pinned.octets [205,92,49,152,152,222,7,108,248,45,65,105,128,48,120,26,194,33,52,248,96,70,113] := by
  rw [← slice_slice proofBytes 9264 1024 0 23 (by omega), segmentRead011]
  simp only [slice, segment011, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem FinalMessageWideRead39 : FoldedLeafCodec.decodeWide (slice proofBytes 9255 32) = some (FinalMessageValues ⟨39,by omega⟩) := by
  rw [slice_join proofBytes 9255 9 23]
  rw [FinalMessageWideBytes39Part0, FinalMessageWideBytes39Part1]
  rw [FoldedLeafCodec.decodeWide_eq_some_iff,FinalMessageWideCoefficient39]
  rfl
theorem FinalMessageWideCoefficient40 : FinalMessageValues ⟨40,by omega⟩ = (word 304505542 569595373 1126667917 1742760777 2052679802 970299213 2121408984 1852620772) := by rfl
theorem FinalMessageWideBytes40Part0 : slice proofBytes 9287 32 = AspisRefine.Pinned.octets [198,98,38,18,237,85,243,33,141,150,39,67,73,107,224,103,122,104,89,122,77,151,213,57,216,33,114,126,228,191,108,110] := by
  rw [← slice_slice proofBytes 9264 1024 23 32 (by omega), segmentRead011]
  simp only [slice, segment011, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem FinalMessageWideRead40 : FoldedLeafCodec.decodeWide (slice proofBytes 9287 32) = some (FinalMessageValues ⟨40,by omega⟩) := by
  rw [FinalMessageWideBytes40Part0]
  rw [FoldedLeafCodec.decodeWide_eq_some_iff,FinalMessageWideCoefficient40]
  rfl
theorem FinalMessageWideCoefficient41 : FinalMessageValues ⟨41,by omega⟩ = (word 3437992 831071894 2089413953 1804944823 557041174 557859801 1525194956 653704742) := by rfl
theorem FinalMessageWideBytes41Part0 : slice proofBytes 9319 32 = AspisRefine.Pinned.octets [168,117,52,0,150,38,137,49,65,237,137,124,183,69,149,107,22,198,51,33,217,67,64,33,204,160,232,90,38,190,246,38] := by
  rw [← slice_slice proofBytes 9264 1024 55 32 (by omega), segmentRead011]
  simp only [slice, segment011, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem FinalMessageWideRead41 : FoldedLeafCodec.decodeWide (slice proofBytes 9319 32) = some (FinalMessageValues ⟨41,by omega⟩) := by
  rw [FinalMessageWideBytes41Part0]
  rw [FoldedLeafCodec.decodeWide_eq_some_iff,FinalMessageWideCoefficient41]
  rfl
theorem FinalMessageWideCoefficient42 : FinalMessageValues ⟨42,by omega⟩ = (word 1327547215 1198723222 1626757231 1539824390 917129150 1477045477 1691691957 647484010) := by rfl
theorem FinalMessageWideBytes42Part0 : slice proofBytes 9351 32 = AspisRefine.Pinned.octets [79,195,32,79,150,16,115,71,111,88,246,96,6,219,199,91,190,71,170,54,229,236,9,88,181,43,213,100,106,210,151,38] := by
  rw [← slice_slice proofBytes 9264 1024 87 32 (by omega), segmentRead011]
  simp only [slice, segment011, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem FinalMessageWideRead42 : FoldedLeafCodec.decodeWide (slice proofBytes 9351 32) = some (FinalMessageValues ⟨42,by omega⟩) := by
  rw [FinalMessageWideBytes42Part0]
  rw [FoldedLeafCodec.decodeWide_eq_some_iff,FinalMessageWideCoefficient42]
  rfl
theorem FinalMessageWideCoefficient43 : FinalMessageValues ⟨43,by omega⟩ = (word 181495091 1917637105 1800899294 432504816 181186600 268396836 1557560603 1348734091) := by rfl
theorem FinalMessageWideBytes43Part0 : slice proofBytes 9383 32 = AspisRefine.Pinned.octets [51,101,209,10,241,209,76,114,222,138,87,107,240,127,199,25,40,176,204,10,36,105,255,15,27,125,214,92,139,12,100,80] := by
  rw [← slice_slice proofBytes 9264 1024 119 32 (by omega), segmentRead011]
  simp only [slice, segment011, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem FinalMessageWideRead43 : FoldedLeafCodec.decodeWide (slice proofBytes 9383 32) = some (FinalMessageValues ⟨43,by omega⟩) := by
  rw [FinalMessageWideBytes43Part0]
  rw [FoldedLeafCodec.decodeWide_eq_some_iff,FinalMessageWideCoefficient43]
  rfl
theorem FinalMessageWideCoefficient44 : FinalMessageValues ⟨44,by omega⟩ = (word 878102572 1824698862 588449883 976673936 1935660151 432607327 1589278674 1719400223) := by rfl
theorem FinalMessageWideBytes44Part0 : slice proofBytes 9415 32 = AspisRefine.Pinned.octets [44,200,86,52,238,177,194,108,91,8,19,35,144,220,54,58,119,212,95,115,95,16,201,25,210,119,186,94,31,247,123,102] := by
  rw [← slice_slice proofBytes 9264 1024 151 32 (by omega), segmentRead011]
  simp only [slice, segment011, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem FinalMessageWideRead44 : FoldedLeafCodec.decodeWide (slice proofBytes 9415 32) = some (FinalMessageValues ⟨44,by omega⟩) := by
  rw [FinalMessageWideBytes44Part0]
  rw [FoldedLeafCodec.decodeWide_eq_some_iff,FinalMessageWideCoefficient44]
  rfl
theorem FinalMessageWideCoefficient45 : FinalMessageValues ⟨45,by omega⟩ = (word 1897859934 1013484353 991383237 885856602 900455215 488174219 1228912004 1510512964) := by rfl
theorem FinalMessageWideBytes45Part0 : slice proofBytes 9447 32 = AspisRefine.Pinned.octets [94,11,31,113,65,139,104,60,197,78,23,59,90,25,205,52,47,219,171,53,139,242,24,29,132,181,63,73,68,153,8,90] := by
  rw [← slice_slice proofBytes 9264 1024 183 32 (by omega), segmentRead011]
  simp only [slice, segment011, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem FinalMessageWideRead45 : FoldedLeafCodec.decodeWide (slice proofBytes 9447 32) = some (FinalMessageValues ⟨45,by omega⟩) := by
  rw [FinalMessageWideBytes45Part0]
  rw [FoldedLeafCodec.decodeWide_eq_some_iff,FinalMessageWideCoefficient45]
  rfl
theorem FinalMessageWideCoefficient46 : FinalMessageValues ⟨46,by omega⟩ = (word 1592261697 61738824 1565083106 77946543 938268265 953093326 1649156379 497586824) := by rfl
theorem FinalMessageWideBytes46Part0 : slice proofBytes 9479 32 = AspisRefine.Pinned.octets [65,252,231,94,72,15,174,3,226,69,73,93,175,94,165,4,105,214,236,55,206,12,207,56,27,33,76,98,136,146,168,29] := by
  rw [← slice_slice proofBytes 9264 1024 215 32 (by omega), segmentRead011]
  simp only [slice, segment011, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem FinalMessageWideRead46 : FoldedLeafCodec.decodeWide (slice proofBytes 9479 32) = some (FinalMessageValues ⟨46,by omega⟩) := by
  rw [FinalMessageWideBytes46Part0]
  rw [FoldedLeafCodec.decodeWide_eq_some_iff,FinalMessageWideCoefficient46]
  rfl
theorem FinalMessageWideCoefficient47 : FinalMessageValues ⟨47,by omega⟩ = (word 1640131817 189315871 550290793 1859592344 626169717 439822314 1890981756 859698715) := by rfl
theorem FinalMessageWideBytes47Part0 : slice proofBytes 9511 32 = AspisRefine.Pinned.octets [233,108,194,97,31,187,72,11,105,197,204,32,152,32,215,110,117,151,82,37,234,39,55,26,124,23,182,112,27,246,61,51] := by
  rw [← slice_slice proofBytes 9264 1024 247 32 (by omega), segmentRead011]
  simp only [slice, segment011, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem FinalMessageWideRead47 : FoldedLeafCodec.decodeWide (slice proofBytes 9511 32) = some (FinalMessageValues ⟨47,by omega⟩) := by
  rw [FinalMessageWideBytes47Part0]
  rw [FoldedLeafCodec.decodeWide_eq_some_iff,FinalMessageWideCoefficient47]
  rfl
theorem FinalMessageWideCoefficient48 : FinalMessageValues ⟨48,by omega⟩ = (word 1302875526 934732730 698845500 1146617063 597313715 1779758593 1722077052 1102277409) := by rfl
theorem FinalMessageWideBytes48Part0 : slice proofBytes 9543 32 = AspisRefine.Pinned.octets [134,77,168,77,186,227,182,55,60,137,167,41,231,252,87,68,179,72,154,35,1,246,20,106,124,207,164,102,33,107,179,65] := by
  rw [← slice_slice proofBytes 9264 1024 279 32 (by omega), segmentRead011]
  simp only [slice, segment011, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem FinalMessageWideRead48 : FoldedLeafCodec.decodeWide (slice proofBytes 9543 32) = some (FinalMessageValues ⟨48,by omega⟩) := by
  rw [FinalMessageWideBytes48Part0]
  rw [FoldedLeafCodec.decodeWide_eq_some_iff,FinalMessageWideCoefficient48]
  rfl
theorem FinalMessageWideCoefficient49 : FinalMessageValues ⟨49,by omega⟩ = (word 586924800 1377695922 325141626 1964622932 1501305823 1360114342 938685863 1726292752) := by rfl
theorem FinalMessageWideBytes49Part0 : slice proofBytes 9575 32 = AspisRefine.Pinned.octets [0,195,251,34,178,248,29,82,122,68,97,19,84,196,25,117,223,27,124,89,166,178,17,81,167,53,243,55,16,35,229,102] := by
  rw [← slice_slice proofBytes 9264 1024 311 32 (by omega), segmentRead011]
  simp only [slice, segment011, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem FinalMessageWideRead49 : FoldedLeafCodec.decodeWide (slice proofBytes 9575 32) = some (FinalMessageValues ⟨49,by omega⟩) := by
  rw [FinalMessageWideBytes49Part0]
  rw [FoldedLeafCodec.decodeWide_eq_some_iff,FinalMessageWideCoefficient49]
  rfl
theorem FinalMessageWideCoefficient50 : FinalMessageValues ⟨50,by omega⟩ = (word 1729631629 1975984695 467054622 1860482885 712707596 907524256 642022818 1288910147) := by rfl
theorem FinalMessageWideBytes50Part0 : slice proofBytes 9607 32 = AspisRefine.Pinned.octets [141,21,24,103,55,34,199,117,30,176,214,27,69,183,228,110,12,14,123,42,160,184,23,54,162,125,68,38,67,53,211,76] := by
  rw [← slice_slice proofBytes 9264 1024 343 32 (by omega), segmentRead011]
  simp only [slice, segment011, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem FinalMessageWideRead50 : FoldedLeafCodec.decodeWide (slice proofBytes 9607 32) = some (FinalMessageValues ⟨50,by omega⟩) := by
  rw [FinalMessageWideBytes50Part0]
  rw [FoldedLeafCodec.decodeWide_eq_some_iff,FinalMessageWideCoefficient50]
  rfl
theorem FinalMessageWideCoefficient51 : FinalMessageValues ⟨51,by omega⟩ = (word 1233431217 770320347 296381319 130711738 1626102696 179322177 1006726690 1818054735) := by rfl
theorem FinalMessageWideBytes51Part0 : slice proofBytes 9639 32 = AspisRefine.Pinned.octets [177,170,132,73,219,39,234,45,135,107,170,17,186,128,202,7,168,91,236,96,65,61,176,10,34,110,1,60,79,80,93,108] := by
  rw [← slice_slice proofBytes 9264 1024 375 32 (by omega), segmentRead011]
  simp only [slice, segment011, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem FinalMessageWideRead51 : FoldedLeafCodec.decodeWide (slice proofBytes 9639 32) = some (FinalMessageValues ⟨51,by omega⟩) := by
  rw [FinalMessageWideBytes51Part0]
  rw [FoldedLeafCodec.decodeWide_eq_some_iff,FinalMessageWideCoefficient51]
  rfl
theorem FinalMessageWideCoefficient52 : FinalMessageValues ⟨52,by omega⟩ = (word 1258828241 1939959230 1850357758 1336006516 73321534 1793716322 799233515 500617635) := by rfl
theorem FinalMessageWideBytes52Part0 : slice proofBytes 9671 32 = AspisRefine.Pinned.octets [209,49,8,75,190,109,161,115,254,55,74,110,116,215,161,79,62,204,94,4,98,240,233,106,235,85,163,47,163,209,214,29] := by
  rw [← slice_slice proofBytes 9264 1024 407 32 (by omega), segmentRead011]
  simp only [slice, segment011, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem FinalMessageWideRead52 : FoldedLeafCodec.decodeWide (slice proofBytes 9671 32) = some (FinalMessageValues ⟨52,by omega⟩) := by
  rw [FinalMessageWideBytes52Part0]
  rw [FoldedLeafCodec.decodeWide_eq_some_iff,FinalMessageWideCoefficient52]
  rfl
theorem FinalMessageWideCoefficient53 : FinalMessageValues ⟨53,by omega⟩ = (word 1580943388 847150595 933493053 1665921149 192178774 494935171 1063671361 2136126097) := by rfl
theorem FinalMessageWideBytes53Part0 : slice proofBytes 9703 32 = AspisRefine.Pinned.octets [28,72,59,94,3,126,126,50,61,249,163,55,125,240,75,99,86,106,116,11,131,28,128,29,65,86,102,63,145,178,82,127] := by
  rw [← slice_slice proofBytes 9264 1024 439 32 (by omega), segmentRead011]
  simp only [slice, segment011, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem FinalMessageWideRead53 : FoldedLeafCodec.decodeWide (slice proofBytes 9703 32) = some (FinalMessageValues ⟨53,by omega⟩) := by
  rw [FinalMessageWideBytes53Part0]
  rw [FoldedLeafCodec.decodeWide_eq_some_iff,FinalMessageWideCoefficient53]
  rfl
theorem FinalMessageWideCoefficient54 : FinalMessageValues ⟨54,by omega⟩ = (word 2026615258 1349724939 646327374 191484995 1347318141 1997866085 2125028805 1540710641) := by rfl
theorem FinalMessageWideBytes54Part0 : slice proofBytes 9735 32 = AspisRefine.Pinned.octets [218,177,203,120,11,43,115,80,78,44,134,38,67,212,105,11,125,113,78,80,101,4,21,119,197,93,169,126,241,96,213,91] := by
  rw [← slice_slice proofBytes 9264 1024 471 32 (by omega), segmentRead011]
  simp only [slice, segment011, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem FinalMessageWideRead54 : FoldedLeafCodec.decodeWide (slice proofBytes 9735 32) = some (FinalMessageValues ⟨54,by omega⟩) := by
  rw [FinalMessageWideBytes54Part0]
  rw [FoldedLeafCodec.decodeWide_eq_some_iff,FinalMessageWideCoefficient54]
  rfl
theorem FinalMessageWideCoefficient55 : FinalMessageValues ⟨55,by omega⟩ = (word 903084279 1434180133 2016368744 570529293 939267574 739215321 923820497 911424067) := by rfl
theorem FinalMessageWideBytes55Part0 : slice proofBytes 9767 32 = AspisRefine.Pinned.octets [247,248,211,53,37,218,123,85,104,88,47,120,13,150,1,34,246,21,252,55,217,135,15,44,209,97,16,55,67,58,83,54] := by
  rw [← slice_slice proofBytes 9264 1024 503 32 (by omega), segmentRead011]
  simp only [slice, segment011, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem FinalMessageWideRead55 : FoldedLeafCodec.decodeWide (slice proofBytes 9767 32) = some (FinalMessageValues ⟨55,by omega⟩) := by
  rw [FinalMessageWideBytes55Part0]
  rw [FoldedLeafCodec.decodeWide_eq_some_iff,FinalMessageWideCoefficient55]
  rfl
theorem FinalMessageWideCoefficient56 : FinalMessageValues ⟨56,by omega⟩ = (word 750890526 2056811945 1172644005 256225607 1486534926 1124832238 110081123 294948549) := by rfl
theorem FinalMessageWideBytes56Part0 : slice proofBytes 9799 32 = AspisRefine.Pinned.octets [30,174,193,44,169,117,152,122,165,32,229,69,71,177,69,15,14,185,154,88,238,147,11,67,99,180,143,6,197,142,148,17] := by
  rw [← slice_slice proofBytes 9264 1024 535 32 (by omega), segmentRead011]
  simp only [slice, segment011, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem FinalMessageWideRead56 : FoldedLeafCodec.decodeWide (slice proofBytes 9799 32) = some (FinalMessageValues ⟨56,by omega⟩) := by
  rw [FinalMessageWideBytes56Part0]
  rw [FoldedLeafCodec.decodeWide_eq_some_iff,FinalMessageWideCoefficient56]
  rfl
theorem FinalMessageWideCoefficient57 : FinalMessageValues ⟨57,by omega⟩ = (word 1872533969 1705733611 332232435 260704632 1979911412 1286223411 2039816679 1787653285) := by rfl
theorem FinalMessageWideBytes57Part0 : slice proofBytes 9831 32 = AspisRefine.Pinned.octets [209,153,156,111,235,109,171,101,243,118,205,19,120,9,138,15,244,12,3,118,51,54,170,76,231,33,149,121,165,108,141,106] := by
  rw [← slice_slice proofBytes 9264 1024 567 32 (by omega), segmentRead011]
  simp only [slice, segment011, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem FinalMessageWideRead57 : FoldedLeafCodec.decodeWide (slice proofBytes 9831 32) = some (FinalMessageValues ⟨57,by omega⟩) := by
  rw [FinalMessageWideBytes57Part0]
  rw [FoldedLeafCodec.decodeWide_eq_some_iff,FinalMessageWideCoefficient57]
  rfl
theorem FinalMessageWideCoefficient58 : FinalMessageValues ⟨58,by omega⟩ = (word 922278865 1324991809 1249854805 904317839 2113865559 1300060568 100017089 2028993762) := by rfl
theorem FinalMessageWideBytes58Part0 : slice proofBytes 9863 32 = AspisRefine.Pinned.octets [209,219,248,54,65,197,249,78,85,69,127,74,143,203,230,53,87,7,255,125,152,89,125,77,193,35,246,5,226,252,239,120] := by
  rw [← slice_slice proofBytes 9264 1024 599 32 (by omega), segmentRead011]
  simp only [slice, segment011, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem FinalMessageWideRead58 : FoldedLeafCodec.decodeWide (slice proofBytes 9863 32) = some (FinalMessageValues ⟨58,by omega⟩) := by
  rw [FinalMessageWideBytes58Part0]
  rw [FoldedLeafCodec.decodeWide_eq_some_iff,FinalMessageWideCoefficient58]
  rfl
theorem FinalMessageWideCoefficient59 : FinalMessageValues ⟨59,by omega⟩ = (word 1392561343 462937713 362938346 1686835687 79801046 1812202781 437866733 131412183) := by rfl
theorem FinalMessageWideBytes59Part0 : slice proofBytes 9895 32 = AspisRefine.Pinned.octets [191,204,0,83,113,222,151,27,234,255,161,21,231,17,139,100,214,170,193,4,29,5,4,108,237,80,25,26,215,48,213,7] := by
  rw [← slice_slice proofBytes 9264 1024 631 32 (by omega), segmentRead011]
  simp only [slice, segment011, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem FinalMessageWideRead59 : FoldedLeafCodec.decodeWide (slice proofBytes 9895 32) = some (FinalMessageValues ⟨59,by omega⟩) := by
  rw [FinalMessageWideBytes59Part0]
  rw [FoldedLeafCodec.decodeWide_eq_some_iff,FinalMessageWideCoefficient59]
  rfl
theorem FinalMessageWideCoefficient60 : FinalMessageValues ⟨60,by omega⟩ = (word 1048225283 566912653 422006833 857647012 404532783 1625677519 1380713545 1934286288) := by rfl
theorem FinalMessageWideBytes60Part0 : slice proofBytes 9927 32 = AspisRefine.Pinned.octets [3,166,122,62,141,102,202,33,49,80,39,25,164,167,30,51,47,174,28,24,207,222,229,96,73,4,76,82,208,221,74,115] := by
  rw [← slice_slice proofBytes 9264 1024 663 32 (by omega), segmentRead011]
  simp only [slice, segment011, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem FinalMessageWideRead60 : FoldedLeafCodec.decodeWide (slice proofBytes 9927 32) = some (FinalMessageValues ⟨60,by omega⟩) := by
  rw [FinalMessageWideBytes60Part0]
  rw [FoldedLeafCodec.decodeWide_eq_some_iff,FinalMessageWideCoefficient60]
  rfl
theorem FinalMessageWideCoefficient61 : FinalMessageValues ⟨61,by omega⟩ = (word 379945446 565465623 1186479859 1113874840 2047470627 1185494922 238835888 1128623140) := by rfl
theorem FinalMessageWideBytes61Part0 : slice proofBytes 9959 32 = AspisRefine.Pinned.octets [230,129,165,22,23,82,180,33,243,62,184,70,152,97,100,66,35,236,9,122,138,55,169,70,176,88,60,14,36,108,69,67] := by
  rw [← slice_slice proofBytes 9264 1024 695 32 (by omega), segmentRead011]
  simp only [slice, segment011, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem FinalMessageWideRead61 : FoldedLeafCodec.decodeWide (slice proofBytes 9959 32) = some (FinalMessageValues ⟨61,by omega⟩) := by
  rw [FinalMessageWideBytes61Part0]
  rw [FoldedLeafCodec.decodeWide_eq_some_iff,FinalMessageWideCoefficient61]
  rfl
theorem FinalMessageWideCoefficient62 : FinalMessageValues ⟨62,by omega⟩ = (word 854945702 941065007 1023041188 1402387984 1060180522 960615987 1540585618 1851075825) := by rfl
theorem FinalMessageWideBytes62Part0 : slice proofBytes 9991 32 = AspisRefine.Pinned.octets [166,111,245,50,47,131,23,56,164,94,250,60,16,190,150,83,42,18,49,63,51,214,65,57,146,120,211,91,241,44,85,110] := by
  rw [← slice_slice proofBytes 9264 1024 727 32 (by omega), segmentRead011]
  simp only [slice, segment011, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem FinalMessageWideRead62 : FoldedLeafCodec.decodeWide (slice proofBytes 9991 32) = some (FinalMessageValues ⟨62,by omega⟩) := by
  rw [FinalMessageWideBytes62Part0]
  rw [FoldedLeafCodec.decodeWide_eq_some_iff,FinalMessageWideCoefficient62]
  rfl
theorem FinalMessageWideCoefficient63 : FinalMessageValues ⟨63,by omega⟩ = (word 32228253 2052381846 1573135816 1915509097 317914350 219372887 1175271043 1147703641) := by rfl
theorem FinalMessageWideBytes63Part0 : slice proofBytes 10023 32 = AspisRefine.Pinned.octets [157,195,235,1,150,220,84,122,200,37,196,93,105,89,44,114,238,252,242,18,87,93,19,13,131,54,13,70,89,145,104,68] := by
  rw [← slice_slice proofBytes 9264 1024 759 32 (by omega), segmentRead011]
  simp only [slice, segment011, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem FinalMessageWideRead63 : FoldedLeafCodec.decodeWide (slice proofBytes 10023 32) = some (FinalMessageValues ⟨63,by omega⟩) := by
  rw [FinalMessageWideBytes63Part0]
  rw [FoldedLeafCodec.decodeWide_eq_some_iff,FinalMessageWideCoefficient63]
  rfl
attribute [local irreducible] proofBytes
theorem FinalMessageWideSequenceRead : SelectedFieldSequenceCodec.decodeWide 64 (slice proofBytes 8007 2048) = some FinalMessageValues := by
  apply wide_sequence_read proofBytes 8007 FinalMessageValues (by rw [proofBytes_length]; omega)
  intro j
  fin_cases j
  · exact FinalMessageWideRead00
  · exact FinalMessageWideRead01
  · exact FinalMessageWideRead02
  · exact FinalMessageWideRead03
  · exact FinalMessageWideRead04
  · exact FinalMessageWideRead05
  · exact FinalMessageWideRead06
  · exact FinalMessageWideRead07
  · exact FinalMessageWideRead08
  · exact FinalMessageWideRead09
  · exact FinalMessageWideRead10
  · exact FinalMessageWideRead11
  · exact FinalMessageWideRead12
  · exact FinalMessageWideRead13
  · exact FinalMessageWideRead14
  · exact FinalMessageWideRead15
  · exact FinalMessageWideRead16
  · exact FinalMessageWideRead17
  · exact FinalMessageWideRead18
  · exact FinalMessageWideRead19
  · exact FinalMessageWideRead20
  · exact FinalMessageWideRead21
  · exact FinalMessageWideRead22
  · exact FinalMessageWideRead23
  · exact FinalMessageWideRead24
  · exact FinalMessageWideRead25
  · exact FinalMessageWideRead26
  · exact FinalMessageWideRead27
  · exact FinalMessageWideRead28
  · exact FinalMessageWideRead29
  · exact FinalMessageWideRead30
  · exact FinalMessageWideRead31
  · exact FinalMessageWideRead32
  · exact FinalMessageWideRead33
  · exact FinalMessageWideRead34
  · exact FinalMessageWideRead35
  · exact FinalMessageWideRead36
  · exact FinalMessageWideRead37
  · exact FinalMessageWideRead38
  · exact FinalMessageWideRead39
  · exact FinalMessageWideRead40
  · exact FinalMessageWideRead41
  · exact FinalMessageWideRead42
  · exact FinalMessageWideRead43
  · exact FinalMessageWideRead44
  · exact FinalMessageWideRead45
  · exact FinalMessageWideRead46
  · exact FinalMessageWideRead47
  · exact FinalMessageWideRead48
  · exact FinalMessageWideRead49
  · exact FinalMessageWideRead50
  · exact FinalMessageWideRead51
  · exact FinalMessageWideRead52
  · exact FinalMessageWideRead53
  · exact FinalMessageWideRead54
  · exact FinalMessageWideRead55
  · exact FinalMessageWideRead56
  · exact FinalMessageWideRead57
  · exact FinalMessageWideRead58
  · exact FinalMessageWideRead59
  · exact FinalMessageWideRead60
  · exact FinalMessageWideRead61
  · exact FinalMessageWideRead62
  · exact FinalMessageWideRead63
theorem FinalMessageWideSequenceEncode : slice proofBytes 8007 2048 = SelectedFieldSequenceCodec.encodeWide FinalMessageValues :=
  (SelectedFieldSequenceCodec.encodeWide_of_decode _ _ FinalMessageWideSequenceRead).symm
#print axioms FinalMessageWideSequenceRead
#print axioms FinalMessageWideSequenceEncode
end AspisRefine.PinnedArithmetic
