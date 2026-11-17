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
def scanOpen13BasePart00 : Bytes := ([912798387,1609202372,1079081972,810733230,1074586380,177952188,596618166,700999376,137658406,325081576,1428389325,1069284739,382588397,1751651482,2109647323,1410170466,1692821291,1299411634,735844747,1205525631,221722859,2050333742,1407939817,1752331554,1773544075,148231191,1743508587,487255716,1257033544,596899425,905177606,1635880475] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem scanOpen13BasePart00_canonical : canonical scanOpen13BasePart00 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem scanOpen13BasePart00Part0 : slice proofBytes 20871 128 = octets [179,50,104,54,196,122,234,95,244,123,81,64,174,206,82,48,12,227,12,64,188,85,155,10,182,171,143,35,208,102,200,41,38,128,52,8,232,89,96,19,205,125,35,85,131,253,187,63,237,213,205,22,154,20,104,104,219,169,190,125,98,126,13,84,43,103,230,100,178,114,115,77,139,25,220,43,127,220,218,71,235,56,55,13,46,156,53,122,233,116,235,83,34,117,114,104,139,34,182,105,23,212,213,8,107,212,235,103,164,238,10,29,72,207,236,74,97,246,147,35,6,234,243,53,27,142,129,97] := by
  rw [← slice_slice proofBytes 20039 1024 832 128 (by omega), segmentRead024]
  simp only [slice, segment024, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem scanOpen13BasePart00_read : slice proofBytes 20871 128 = scanOpen13BasePart00 := by
  rw [scanOpen13BasePart00Part0]
  all_goals rfl
def scanOpen13BasePart01 : Bytes := ([546563623,1152710710,35816978,972301364,1079973924,616995589,1205492122,551661074,1078473526,601325324,1709584312,54345270,910344905,1435662574,216005189,1688833792,569670579,1362380724,1227628307,2024959598,1295208832,358211703,1191732144,1746123903,117549073,396073755,255456552,50951543,716896621,111054653,1366163403,69160112] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem scanOpen13BasePart01_canonical : canonical scanOpen13BasePart01 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem scanOpen13BasePart01Part0 : slice proofBytes 20999 64 = octets [39,230,147,32,54,248,180,68,18,134,34,2,52,36,244,57,36,24,95,64,5,155,198,36,154,89,218,71,18,174,225,32,54,51,72,64,12,127,215,35,184,47,230,101,54,62,61,3,201,194,66,54,238,120,146,85,69,250,223,12,0,143,169,100] := by
  rw [← slice_slice proofBytes 20039 1024 960 64 (by omega), segmentRead024]
  simp only [slice, segment024, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem scanOpen13BasePart01Part1 : slice proofBytes 21063 64 = octets [179,123,244,33,180,71,52,81,19,31,44,73,110,110,178,120,128,81,51,77,119,224,89,21,176,99,8,71,127,188,19,104,17,168,1,7,27,155,155,23,40,245,57,15,119,117,9,3,109,249,186,42,61,143,158,6,203,255,109,81,176,76,31,4] := by
  rw [← slice_slice proofBytes 21063 1024 0 64 (by omega), segmentRead025]
  simp only [slice, segment025, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem scanOpen13BasePart01_read : slice proofBytes 20999 128 = scanOpen13BasePart01 := by
  rw [slice_join proofBytes 20999 64 64]
  rw [scanOpen13BasePart01Part0, scanOpen13BasePart01Part1]
  all_goals rfl
def scanOpen13BasePart02 : Bytes := ([669194655,848211777,1012475086,1750897583,1514164647,1304998545,2091695403,342360264,235093843,1597711642,685150272,1202323216,1778003393,1253823504,360584890,1489873292,1374808720,750802159,76332752,1895248992,1116901779,1694830144,985339812,91560348,1325728475,560590049,1904350124,470798486,1446673571,2049638469,778644940,631512194] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem scanOpen13BasePart02_canonical : canonical scanOpen13BasePart02 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem scanOpen13BasePart02Part0 : slice proofBytes 21127 128 = octets [159,25,227,39,65,175,142,50,206,36,89,60,175,147,92,104,167,81,64,90,145,178,200,77,43,189,172,124,200,0,104,20,83,63,3,14,26,37,59,95,64,144,214,40,16,255,169,71,193,45,250,105,16,212,187,74,186,22,126,21,140,169,205,88,144,234,241,81,239,84,192,44,208,190,140,4,96,52,247,112,147,145,146,66,64,14,5,101,164,23,187,58,156,25,117,5,219,2,5,79,225,236,105,33,172,19,130,113,150,208,15,28,163,124,58,86,69,0,43,122,204,45,105,46,130,28,164,37] := by
  rw [← slice_slice proofBytes 21063 1024 64 128 (by omega), segmentRead025]
  simp only [slice, segment025, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem scanOpen13BasePart02_read : slice proofBytes 21127 128 = scanOpen13BasePart02 := by
  rw [scanOpen13BasePart02Part0]
  all_goals rfl
def scanOpen13BasePart03 : Bytes := ([262940711,1212859838,1913922409,532249159,256331673,10655009,622223851,812046009,942586112,1721026468,89447414,1247490878,1766791582,2068659628,1439314160,150765684,1176317563,989515670,1507767972,730216234,322554582,275948279,716749372,422031400,1799247808,1920335936,793602073,1004863381,1853994964,615806204,1113341835,1404559592] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem scanOpen13BasePart03_canonical : canonical scanOpen13BasePart03 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem scanOpen13BasePart03Part0 : slice proofBytes 21255 128 = octets [39,40,172,15,190,197,74,72,105,35,20,114,71,122,185,31,153,79,71,15,33,149,162,0,235,97,22,37,185,214,102,48,0,185,46,56,164,199,148,102,246,219,84,5,62,51,91,74,158,25,79,105,172,61,77,123,240,48,202,85,116,128,252,8,123,46,29,70,150,207,250,58,164,182,222,89,42,55,134,43,214,202,57,19,247,162,114,16,60,186,184,42,40,176,39,25,192,87,62,107,64,0,118,114,25,104,77,47,149,255,228,59,212,183,129,110,252,116,180,36,139,63,92,66,232,224,183,83] := by
  rw [← slice_slice proofBytes 21063 1024 192 128 (by omega), segmentRead025]
  simp only [slice, segment025, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem scanOpen13BasePart03_read : slice proofBytes 21255 128 = scanOpen13BasePart03 := by
  rw [scanOpen13BasePart03Part0]
  all_goals rfl
def scanOpen13BasePart04 : Bytes := ([1302712426,1364074865,1468374842,990074385,601018303,842989318,1676370039,384343995,792485221,1018849009,708243942,2105223550,865790568,398939727,1551860808,653327456,835863278,377461726,406885387,1699810423,444960609,853578295,1657682486,142673013] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem scanOpen13BasePart04_canonical : canonical scanOpen13BasePart04 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem scanOpen13BasePart04Part0 : slice proofBytes 21383 96 = octets [106,208,165,77,113,33,78,81,58,159,133,87,17,86,3,59,191,207,210,35,6,255,62,50,119,96,235,99,187,159,232,22,101,93,60,47,241,102,186,60,230,241,54,42,126,41,123,125,104,234,154,51,79,86,199,23,72,132,127,92,96,252,240,38,238,66,210,49,222,155,127,22,11,148,64,24,119,12,81,101,97,143,133,26,55,146,224,50,54,58,206,98,117,4,129,8] := by
  rw [← slice_slice proofBytes 21063 1024 320 96 (by omega), segmentRead025]
  simp only [slice, segment025, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem scanOpen13BasePart04_read : slice proofBytes 21383 96 = scanOpen13BasePart04 := by
  rw [scanOpen13BasePart04Part0]
  all_goals rfl
attribute [local irreducible] scanOpen13BasePart00 scanOpen13BasePart01 scanOpen13BasePart02 scanOpen13BasePart03 scanOpen13BasePart04
theorem scanOpen13Base_canonical : canonical (slice proofBytes 20871 608) := by
  rw [slice_join proofBytes 20871 128 480]
  rw [slice_join proofBytes 20999 128 352]
  rw [slice_join proofBytes 21127 128 224]
  rw [slice_join proofBytes 21255 128 96]
  rw [scanOpen13BasePart00_read, scanOpen13BasePart01_read, scanOpen13BasePart02_read, scanOpen13BasePart03_read, scanOpen13BasePart04_read]
  apply HonestEncodingCanonical.append _ _ scanOpen13BasePart00_canonical
  apply HonestEncodingCanonical.append _ _ scanOpen13BasePart01_canonical
  apply HonestEncodingCanonical.append _ _ scanOpen13BasePart02_canonical
  apply HonestEncodingCanonical.append _ _ scanOpen13BasePart03_canonical
  exact scanOpen13BasePart04_canonical
#print axioms scanOpen13Base_canonical
end AspisRefine.Pinned
