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
def scanOpen15BasePart00 : Bytes := ([627539981,1804003056,1067696636,1629253946,1347612311,406868037,728649005,1636976282,161754199,1504589032,1762963727,665955289,206082759,302870307,718976072,136212791,1957983712,450874245,138790275,626135755,2091936240,1864552310,226120464,241588297,1711532740,1701593058,1335389841,95916349,1676926112,1415955120,230241558,1996240775] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem scanOpen15BasePart00_canonical : canonical scanOpen15BasePart00 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem scanOpen15BasePart00Part0 : slice proofBytes 22535 128 = octets [13,128,103,37,240,230,134,107,252,193,163,63,58,113,28,97,151,238,82,80,69,80,64,24,45,77,110,43,154,70,146,97,87,44,164,9,232,52,174,89,15,177,20,105,217,171,177,39,199,146,72,12,35,111,13,18,72,180,218,42,55,113,30,8,224,117,180,116,133,203,223,26,131,197,69,8,203,18,82,37,240,105,176,124,118,207,34,111,16,83,122,13,73,88,102,14,196,234,3,102,226,63,108,101,145,110,152,79,61,145,183,5,160,220,243,99,176,194,101,84,22,53,185,13,135,55,252,118] := by
  rw [← slice_slice proofBytes 22087 1024 448 128 (by omega), segmentRead026]
  simp only [slice, segment026, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem scanOpen15BasePart00_read : slice proofBytes 22535 128 = scanOpen15BasePart00 := by
  rw [scanOpen15BasePart00Part0]
  all_goals rfl
def scanOpen15BasePart01 : Bytes := ([1202190601,1249971833,1591567788,192497396,966548156,190470914,1392789651,1324363710,1690408105,645681041,1607900421,1330173830,602055596,1423072500,704998022,1256589991,2082292092,1368470493,885650325,434273455,1321040944,1350024231,1157155246,180079908,1817204240,1666064398,2019784259,1934060097,45929613,1888521527,1681343253,234045498] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem scanOpen15BasePart01_canonical : canonical scanOpen15BasePart01 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem scanOpen15BasePart01Part0 : slice proofBytes 22663 128 = octets [9,249,167,71,121,14,129,74,172,101,221,94,244,70,121,11,188,90,156,57,2,91,90,11,147,72,4,83,190,47,240,78,169,148,193,100,145,79,124,38,5,157,214,95,134,215,72,79,172,163,226,35,244,92,210,84,134,106,5,42,167,10,230,74,124,65,29,124,221,51,145,81,149,243,201,52,175,124,226,25,48,124,189,78,39,188,119,80,174,201,248,68,36,205,187,10,16,86,80,108,14,32,78,99,67,118,99,120,65,106,71,115,141,212,188,2,55,141,144,112,21,67,55,100,58,64,243,13] := by
  rw [← slice_slice proofBytes 22087 1024 576 128 (by omega), segmentRead026]
  simp only [slice, segment026, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem scanOpen15BasePart01_read : slice proofBytes 22663 128 = scanOpen15BasePart01 := by
  rw [scanOpen15BasePart01Part0]
  all_goals rfl
def scanOpen15BasePart02 : Bytes := ([1392018166,1058024705,437799700,390193478,441550430,390721362,261837598,140744022,186989120,1413297493,463578501,1006063346,16438867,128013949,827388231,40160120,751435539,1336184584,1597719220,1590352276,1818386168,2022120198,1148675720,1184772436,1459622531,434267733,1292398186,2119401819,2016008868,1049668966,2034525076,725382068] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem scanOpen15BasePart02_canonical : canonical scanOpen15BasePart02 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem scanOpen15BasePart02Part0 : slice proofBytes 22791 128 = octets [246,130,248,82,1,45,16,63,20,75,24,26,70,225,65,23,94,134,81,26,82,239,73,23,30,83,155,15,86,149,99,8,64,58,37,11,85,53,61,84,133,165,161,27,242,78,247,59,83,214,250,0,125,86,161,7,71,241,80,49,120,203,100,2,19,255,201,44,8,143,164,79,180,66,59,95,148,217,202,94,248,94,98,108,6,27,135,120,136,102,119,68,84,49,158,70,131,18,0,87,85,102,226,25,106,110,8,77,91,129,83,126,164,218,41,120,102,173,144,62,148,99,68,121,180,115,60,43] := by
  rw [← slice_slice proofBytes 22087 1024 704 128 (by omega), segmentRead026]
  simp only [slice, segment026, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem scanOpen15BasePart02_read : slice proofBytes 22791 128 = scanOpen15BasePart02 := by
  rw [scanOpen15BasePart02Part0]
  all_goals rfl
def scanOpen15BasePart03 : Bytes := ([606437714,1216581077,1152759238,60948844,1807181875,1907304757,390729095,1354535772,1811469960,1328733349,241435222,883131817,2074166104,1590955366,7774828,1394107207,209720228,409451662,1607917066,1893026667,324720563,1514332112,139382403,144308169,2095121997,179884147,896163809,2730819,1293903907,141915885,218623058,1127727619] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem scanOpen15BasePart03_canonical : canonical scanOpen15BasePart03 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem scanOpen15BasePart03Part0 : slice proofBytes 22919 128 = octets [82,129,37,36,213,141,131,72,198,181,181,68,108,1,162,3,51,104,183,107,53,41,175,113,135,13,74,23,92,147,188,80,136,214,248,107,165,220,50,79,86,2,100,14,169,133,163,52,88,67,161,123,102,13,212,94,108,162,118,0,71,99,24,83,164,19,128,12,142,188,103,24,10,222,214,95,107,75,213,112,179,215,90,19,208,223,66,90,131,206,78,8,201,247,153,8,77,6,225,124,115,208,184,10,225,95,106,53,67,171,41,0,35,104,31,77,237,118,117,8,82,236,7,13,3,194,55,67] := by
  rw [← slice_slice proofBytes 22087 1024 832 128 (by omega), segmentRead026]
  simp only [slice, segment026, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem scanOpen15BasePart03_read : slice proofBytes 22919 128 = scanOpen15BasePart03 := by
  rw [scanOpen15BasePart03Part0]
  all_goals rfl
def scanOpen15BasePart04 : Bytes := ([407917043,565740084,1630365603,619216904,1002025398,1567173376,1581755733,440585814,822821442,1013150553,1924271565,589490443,1918116353,497053928,578343887,1635378753,1090320951,382567642,781259104,1427647960,1815644954,1083411868,898902774,344917656] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem scanOpen15BasePart04_canonical : canonical scanOpen15BasePart04 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem scanOpen15BasePart04Part0 : slice proofBytes 23047 64 = octets [243,81,80,24,52,130,184,33,163,103,45,97,8,128,232,36,182,177,185,59,0,43,105,93,85,173,71,94,86,206,66,26,66,66,11,49,89,115,99,60,205,13,178,114,11,233,34,35,1,34,84,114,232,112,160,29,207,211,120,34,65,230,121,97] := by
  rw [← slice_slice proofBytes 22087 1024 960 64 (by omega), segmentRead026]
  simp only [slice, segment026, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem scanOpen15BasePart04Part1 : slice proofBytes 23111 32 = octets [55,250,252,64,218,132,205,22,96,17,145,46,216,45,24,85,26,139,56,108,156,141,147,64,246,42,148,53,152,6,143,20] := by
  rw [← slice_slice proofBytes 23111 1024 0 32 (by omega), segmentRead027]
  simp only [slice, segment027, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem scanOpen15BasePart04_read : slice proofBytes 23047 96 = scanOpen15BasePart04 := by
  rw [slice_join proofBytes 23047 64 32]
  rw [scanOpen15BasePart04Part0, scanOpen15BasePart04Part1]
  all_goals rfl
attribute [local irreducible] scanOpen15BasePart00 scanOpen15BasePart01 scanOpen15BasePart02 scanOpen15BasePart03 scanOpen15BasePart04
theorem scanOpen15Base_canonical : canonical (slice proofBytes 22535 608) := by
  rw [slice_join proofBytes 22535 128 480]
  rw [slice_join proofBytes 22663 128 352]
  rw [slice_join proofBytes 22791 128 224]
  rw [slice_join proofBytes 22919 128 96]
  rw [scanOpen15BasePart00_read, scanOpen15BasePart01_read, scanOpen15BasePart02_read, scanOpen15BasePart03_read, scanOpen15BasePart04_read]
  apply HonestEncodingCanonical.append _ _ scanOpen15BasePart00_canonical
  apply HonestEncodingCanonical.append _ _ scanOpen15BasePart01_canonical
  apply HonestEncodingCanonical.append _ _ scanOpen15BasePart02_canonical
  apply HonestEncodingCanonical.append _ _ scanOpen15BasePart03_canonical
  exact scanOpen15BasePart04_canonical
#print axioms scanOpen15Base_canonical
end AspisRefine.Pinned
