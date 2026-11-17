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
def scanOpen01BasePart00 : Bytes := ([1301448847,790693278,1285902168,1432288001,2101888908,394204439,407627172,501904861,311997651,623959147,1979460658,1704280739,1819247742,447956880,1742512996,396323365,727629238,1361991170,1314476831,1065500828,532591140,599471560,1620452227,801308460,681444713,1152152954,824265753,951736784,686888365,2030971601,1560034033,1762503605] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem scanOpen01BasePart00_canonical : canonical scanOpen01BasePart00 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem scanOpen01BasePart00Part0 : slice proofBytes 10887 128 = octets [143,136,146,77,158,5,33,47,88,79,165,76,1,251,94,85,140,71,72,125,23,21,127,23,164,229,75,24,221,117,234,29,211,180,152,18,107,220,48,37,50,44,252,117,163,66,149,101,126,132,111,108,144,71,179,26,100,163,220,103,37,106,159,23,182,189,94,43,2,86,46,81,31,83,89,78,156,64,130,63,36,178,190,31,200,53,187,35,131,35,150,96,44,255,194,47,105,5,158,40,122,117,172,68,25,76,33,49,208,89,186,56,173,21,241,40,209,42,14,121,241,58,252,92,181,171,13,105] := by
  rw [← slice_slice proofBytes 10288 1024 599 128 (by omega), segmentRead012]
  simp only [slice, segment012, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem scanOpen01BasePart00_read : slice proofBytes 10887 128 = scanOpen01BasePart00 := by
  rw [scanOpen01BasePart00Part0]
  all_goals rfl
def scanOpen01BasePart01 : Bytes := ([1854863240,1852448249,364338337,720474305,2125609916,1375608358,149032628,213189099,831497245,344709216,706925258,76393603,1673484188,1336144694,1745493565,263755237,504618476,965016469,519432993,323889420,1094164352,1668129412,552088266,393391624,863981527,785048527,1003383184,1530164956,1380495763,1296897183,2094754142,2082442151] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem scanOpen01BasePart01_canonical : canonical scanOpen01BasePart01 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem scanOpen01BasePart01Part0 : slice proofBytes 11015 128 = octets [136,247,142,110,249,29,106,110,161,92,183,21,193,144,241,42,188,59,178,126,38,30,254,81,180,14,226,8,235,1,181,12,29,164,143,49,96,216,139,20,202,210,34,42,131,172,141,4,156,87,191,99,54,243,163,79,61,30,10,104,229,149,184,15,236,221,19,30,149,251,132,57,33,235,245,30,12,41,78,19,128,159,55,65,132,162,109,99,202,50,232,32,8,174,114,23,215,79,127,51,207,227,202,46,144,105,206,59,220,118,52,91,147,177,72,82,159,20,77,77,94,105,219,124,167,139,31,124] := by
  rw [← slice_slice proofBytes 10288 1024 727 128 (by omega), segmentRead012]
  simp only [slice, segment012, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem scanOpen01BasePart01_read : slice proofBytes 11015 128 = scanOpen01BasePart01 := by
  rw [scanOpen01BasePart01Part0]
  all_goals rfl
def scanOpen01BasePart02 : Bytes := ([1047301055,515550987,1002274460,1492743612,1625460005,1314130422,161902148,1579399839,382117453,194087961,2032561972,776922159,1650939370,2033519414,2136518758,1946619697,1109767735,735305331,875405918,1043561125,179745962,1988531071,1681937766,429834551,1343361997,798061941,503442682,1819639025,881945594,750921080,930196498,191946232] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem scanOpen01BasePart02_canonical : canonical scanOpen01BasePart02 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem scanOpen01BasePart02Part0 : slice proofBytes 11143 128 = octets [191,139,108,62,11,175,186,30,156,126,189,59,188,117,249,88,37,141,226,96,246,9,84,78,68,110,166,9,159,186,35,94,77,166,198,22,25,140,145,11,52,111,38,121,47,228,78,46,234,85,103,98,54,11,53,121,102,176,88,127,49,15,7,116,55,182,37,66,115,222,211,43,94,162,45,52,165,122,51,62,170,180,182,10,127,147,134,118,102,85,64,100,55,193,158,25,205,19,18,80,117,117,145,47,250,236,1,30,241,124,117,108,250,107,145,52,120,37,194,44,18,172,113,55,248,221,112,11] := by
  rw [← slice_slice proofBytes 10288 1024 855 128 (by omega), segmentRead012]
  simp only [slice, segment012, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem scanOpen01BasePart02_read : slice proofBytes 11143 128 = scanOpen01BasePart02 := by
  rw [scanOpen01BasePart02Part0]
  all_goals rfl
def scanOpen01BasePart03 : Bytes := ([51242007,1403176292,923666785,1305363262,1750273840,1018444158,1439413579,1944008585,881459362,1798910220,2093805584,1735042656,391960346,58153393,511671518,1827472552,419287017,200845225,1982545504,292301397,1928337120,1094494502,1468207237,1010017811,1592339683,1513263162,655619598,754984084,818624039,1640421272,624640254,737238132] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem scanOpen01BasePart03_canonical : canonical scanOpen01BasePart03 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem scanOpen01BasePart03Part0 : slice proofBytes 11271 41 = octets [23,228,13,3,100,197,162,83,97,9,14,55,62,67,206,77,48,15,83,104,126,57,180,60,75,181,203,85,137,55,223,115,162,0,138,52,12,49,57,107,16] := by
  rw [← slice_slice proofBytes 10288 1024 983 41 (by omega), segmentRead012]
  simp only [slice, segment012, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem scanOpen01BasePart03Part1 : slice proofBytes 11312 87 = octets [240,204,124,96,166,106,103,26,215,92,23,177,89,119,3,222,124,127,30,168,4,237,108,233,207,253,24,169,167,248,11,96,62,43,118,85,42,108,17,224,22,240,114,38,169,60,65,133,16,131,87,19,166,51,60,227,44,233,94,58,144,50,90,14,246,19,39,148,36,0,45,39,54,203,48,152,215,198,97,254,64,59,37,116,92,241,43] := by
  rw [← slice_slice proofBytes 11312 1024 0 87 (by omega), segmentRead013]
  simp only [slice, segment013, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem scanOpen01BasePart03_read : slice proofBytes 11271 128 = scanOpen01BasePart03 := by
  rw [slice_join proofBytes 11271 41 87]
  rw [scanOpen01BasePart03Part0, scanOpen01BasePart03Part1]
  all_goals rfl
def scanOpen01BasePart04 : Bytes := ([672680959,1404688680,2027342863,596870711,1941266427,1788550484,773578797,1676281,1827937363,14599828,1106479874,1802530252,1202723823,47598070,2058938651,2060128003,385536696,127276270,1515554413,947604003,169492380,666750165,1996393069,1162192383] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem scanOpen01BasePart04_canonical : canonical scanOpen01BasePart04 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem scanOpen01BasePart04Part0 : slice proofBytes 11399 96 = octets [255,75,24,40,40,217,185,83,15,204,214,120,55,134,147,35,251,95,181,115,84,29,155,106,45,224,27,46,249,147,25,0,83,28,244,108,148,198,222,0,2,139,243,65,204,109,112,107,239,27,176,71,246,73,214,2,27,233,184,122,3,15,203,122,184,210,250,22,238,20,150,7,109,134,85,90,35,74,123,56,156,63,26,10,213,204,189,39,109,138,254,118,255,165,69,69] := by
  rw [← slice_slice proofBytes 11312 1024 87 96 (by omega), segmentRead013]
  simp only [slice, segment013, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem scanOpen01BasePart04_read : slice proofBytes 11399 96 = scanOpen01BasePart04 := by
  rw [scanOpen01BasePart04Part0]
  all_goals rfl
attribute [local irreducible] scanOpen01BasePart00 scanOpen01BasePart01 scanOpen01BasePart02 scanOpen01BasePart03 scanOpen01BasePart04
theorem scanOpen01Base_canonical : canonical (slice proofBytes 10887 608) := by
  rw [slice_join proofBytes 10887 128 480]
  rw [slice_join proofBytes 11015 128 352]
  rw [slice_join proofBytes 11143 128 224]
  rw [slice_join proofBytes 11271 128 96]
  rw [scanOpen01BasePart00_read, scanOpen01BasePart01_read, scanOpen01BasePart02_read, scanOpen01BasePart03_read, scanOpen01BasePart04_read]
  apply HonestEncodingCanonical.append _ _ scanOpen01BasePart00_canonical
  apply HonestEncodingCanonical.append _ _ scanOpen01BasePart01_canonical
  apply HonestEncodingCanonical.append _ _ scanOpen01BasePart02_canonical
  apply HonestEncodingCanonical.append _ _ scanOpen01BasePart03_canonical
  exact scanOpen01BasePart04_canonical
#print axioms scanOpen01Base_canonical
end AspisRefine.Pinned
