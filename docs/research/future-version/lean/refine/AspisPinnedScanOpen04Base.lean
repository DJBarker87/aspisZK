import AspisPinnedSegmentReads
import AspisHonestEncodingCanonical
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option autoImplicit false
noncomputable section
namespace AspisRefine.Pinned
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft
open PinnedCertificates
attribute [local instance] Classical.propDecidable
def scanOpen04BasePart00 : Bytes := ([1747161453,588849843,34793220,1808195495,518815311,652402268,1634332986,2091370167,756521391,1515884717,1942128800,1292821213,794195781,2110979486,330505515,66694232,1966314189,590256769,550155024,1894668920,1789875616,1527893675,734016069,577676095,252815776,1081801335,2043359104,1813931073,2019501407,362330109,135572358,933428794] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem scanOpen04BasePart00_canonical : canonical scanOpen04BasePart00 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem scanOpen04BasePart00Part0 : slice proofBytes 13383 128 = octets [109,145,35,104,179,34,25,35,4,231,18,2,167,223,198,107,79,126,236,30,92,222,226,38,58,241,105,97,183,198,167,124,175,153,23,45,173,144,90,90,160,136,194,115,221,226,14,77,69,119,86,47,158,253,210,125,43,29,179,19,88,172,249,3,205,146,51,117,129,154,46,35,16,179,202,32,120,90,238,112,160,85,175,106,171,206,17,91,69,50,192,43,63,163,110,34,160,169,17,15,119,250,122,64,128,47,203,121,65,100,30,108,95,37,95,120,253,183,152,21,134,171,20,8,58,254,162,55] := by
  rw [← slice_slice proofBytes 13360 1024 23 128 (by omega), segmentRead015]
  simp only [slice, segment015, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem scanOpen04BasePart00_read : slice proofBytes 13383 128 = scanOpen04BasePart00 := by
  rw [scanOpen04BasePart00Part0]
  all_goals rfl
def scanOpen04BasePart01 : Bytes := ([1572523302,1567386384,113942827,892024865,1766392785,1289987855,1252775699,1494676753,866599989,451288633,1174995428,820233279,136869751,147754824,1860522248,1739108308,465943339,1310751810,1333148652,2140982732,1240239269,441436294,1361360177,1071864536,1904901346,45982724,393394356,276322086,1742529648,971773559,53304762,1643114735] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem scanOpen04BasePart01_canonical : canonical scanOpen04BasePart01 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem scanOpen04BasePart01Part0 : slice proofBytes 13511 128 = octets [38,205,186,93,16,107,108,93,43,161,202,6,33,56,43,53,209,3,73,105,15,167,227,76,19,215,171,74,17,245,22,89,53,68,167,51,57,30,230,26,228,1,9,70,63,196,227,48,119,119,40,8,72,143,206,8,8,81,229,110,212,175,168,103,43,187,197,27,66,124,32,78,236,59,118,79,204,205,156,127,165,140,236,73,134,200,79,26,49,181,36,81,216,90,227,63,226,124,138,113,4,164,189,2,180,184,114,23,38,87,120,16,112,228,220,103,119,22,236,57,186,93,45,3,239,240,239,97] := by
  rw [← slice_slice proofBytes 13360 1024 151 128 (by omega), segmentRead015]
  simp only [slice, segment015, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem scanOpen04BasePart01_read : slice proofBytes 13511 128 = scanOpen04BasePart01 := by
  rw [scanOpen04BasePart01Part0]
  all_goals rfl
def scanOpen04BasePart02 : Bytes := ([2034039953,1894025331,658384409,1319616680,1226932374,1950000821,457206180,48516366,462456612,2145280021,1046775704,883335067,2082731229,16732769,2005402066,224432379,927913376,1454926274,760896419,810868852,1250529786,112594396,1164680221,2121871829,584440208,1861436567,885737397,1716676498,1153481814,402100091,1222887674,1766450543] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem scanOpen04BasePart02_canonical : canonical scanOpen04BasePart02 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem scanOpen04BasePart02Part0 : slice proofBytes 13639 128 = octets [145,252,60,121,115,136,228,112,25,38,62,39,168,192,167,78,150,128,33,73,181,166,58,116,164,105,64,27,14,77,228,2,36,135,144,27,21,96,222,127,152,135,100,62,155,159,166,52,221,244,35,124,97,82,255,0,210,1,136,119,251,144,96,13,160,213,78,55,194,105,184,86,163,91,90,45,116,224,84,48,250,145,137,74,220,13,182,6,29,156,107,69,213,49,121,126,144,217,213,34,151,68,243,110,181,71,203,52,146,103,82,102,86,188,192,68,123,143,247,23,250,200,227,72,111,229,73,105] := by
  rw [← slice_slice proofBytes 13360 1024 279 128 (by omega), segmentRead015]
  simp only [slice, segment015, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem scanOpen04BasePart02_read : slice proofBytes 13639 128 = scanOpen04BasePart02 := by
  rw [scanOpen04BasePart02Part0]
  all_goals rfl
def scanOpen04BasePart03 : Bytes := ([800788684,55524961,323636476,2086347869,810563521,1415000444,880707213,101140237,151993893,552531401,1738220096,174682902,1038563845,1538081298,917362966,1542118207,46476393,58817272,1588011443,1108797346,1397473273,823530099,924328148,1784608657,293134387,323692840,715978701,1507716841,1399490944,1792364153,530058607,863043463] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem scanOpen04BasePart03_canonical : canonical scanOpen04BasePart03 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem scanOpen04BasePart03Part0 : slice proofBytes 13767 128 = octets [204,16,187,47,97,62,79,3,252,76,74,19,93,36,91,124,193,55,80,48,124,49,87,84,141,134,126,52,13,71,7,6,37,62,15,9,201,245,238,32,64,34,155,103,22,115,105,10,5,58,231,61,18,66,173,91,22,217,173,54,63,219,234,91,105,44,197,2,248,122,129,3,179,33,167,94,162,231,22,66,249,191,75,83,115,18,22,49,212,32,24,55,145,247,94,106,51,224,120,17,40,41,75,19,205,247,172,42,233,238,221,89,128,137,106,83,121,78,213,106,111,13,152,31,135,255,112,51] := by
  rw [← slice_slice proofBytes 13360 1024 407 128 (by omega), segmentRead015]
  simp only [slice, segment015, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem scanOpen04BasePart03_read : slice proofBytes 13767 128 = scanOpen04BasePart03 := by
  rw [scanOpen04BasePart03Part0]
  all_goals rfl
def scanOpen04BasePart04 : Bytes := ([995433694,2014536191,708541578,2054068767,1074197527,302747736,1280316451,1761897778,1178278744,1355967586,353536027,385060111,1925304946,464048165,574343157,1805267727,773138958,1162378373,292429134,1394949302,1279725290,2081504145,252750276,1135796928] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem scanOpen04BasePart04_canonical : canonical scanOpen04BasePart04 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem scanOpen04BasePart04Part0 : slice proofBytes 13895 96 = octets [222,28,85,59,255,97,19,120,138,124,59,42,31,154,110,122,23,244,6,64,88,144,11,18,35,20,80,76,50,109,4,105,88,27,59,70,98,108,210,80,27,136,18,21,15,141,243,22,114,210,193,114,37,208,168,27,245,199,59,34,15,51,154,107,14,42,21,46,133,124,72,69,78,29,110,17,182,60,37,83,234,14,71,76,145,59,17,124,196,169,16,15,192,226,178,67] := by
  rw [← slice_slice proofBytes 13360 1024 535 96 (by omega), segmentRead015]
  simp only [slice, segment015, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem scanOpen04BasePart04_read : slice proofBytes 13895 96 = scanOpen04BasePart04 := by
  rw [scanOpen04BasePart04Part0]
  all_goals rfl
attribute [local irreducible] scanOpen04BasePart00 scanOpen04BasePart01 scanOpen04BasePart02 scanOpen04BasePart03 scanOpen04BasePart04
theorem scanOpen04Base_canonical : canonical (slice proofBytes 13383 608) := by
  rw [slice_join proofBytes 13383 128 480]
  rw [slice_join proofBytes 13511 128 352]
  rw [slice_join proofBytes 13639 128 224]
  rw [slice_join proofBytes 13767 128 96]
  rw [scanOpen04BasePart00_read, scanOpen04BasePart01_read, scanOpen04BasePart02_read, scanOpen04BasePart03_read, scanOpen04BasePart04_read]
  apply HonestEncodingCanonical.append _ _ scanOpen04BasePart00_canonical
  apply HonestEncodingCanonical.append _ _ scanOpen04BasePart01_canonical
  apply HonestEncodingCanonical.append _ _ scanOpen04BasePart02_canonical
  apply HonestEncodingCanonical.append _ _ scanOpen04BasePart03_canonical
  exact scanOpen04BasePart04_canonical
#print axioms scanOpen04Base_canonical
end AspisRefine.Pinned
