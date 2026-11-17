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
def scanOpen00BasePart00 : Bytes := ([1394404348,371826749,1015855832,256684996,1311116385,425844574,957303834,1532255589,447760132,1290167810,793344289,139466608,1562590686,260345198,419765019,1762374893,380619623,851758858,1518336140,1270769767,447108279,1318660700,680090812,764079352,2073562048,2091193231,409022457,1304670245,1326931185,462621732,1071530157,759442301] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem scanOpen00BasePart00_canonical : canonical scanOpen00BasePart00 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem scanOpen00BasePart00Part0 : slice proofBytes 10055 128 = octets [252,235,28,83,61,160,41,22,216,186,140,60,196,179,76,15,97,12,38,78,94,223,97,25,26,76,15,57,101,93,84,91,4,71,176,26,2,102,230,76,33,121,73,47,112,23,80,8,222,61,35,93,110,141,132,15,27,27,5,25,237,180,11,105,103,203,175,22,10,207,196,50,140,248,127,90,103,104,190,75,183,84,166,26,92,42,153,78,188,92,137,40,248,236,138,45,192,11,152,123,143,19,165,124,249,47,97,24,37,176,195,77,241,92,23,79,36,12,147,27,173,64,222,63,125,43,68,45] := by
  rw [← slice_slice proofBytes 9264 1024 791 128 (by omega), segmentRead011]
  simp only [slice, segment011, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem scanOpen00BasePart00_read : slice proofBytes 10055 128 = scanOpen00BasePart00 := by
  rw [scanOpen00BasePart00Part0]
  all_goals rfl
def scanOpen00BasePart01 : Bytes := ([399406180,390655451,1173008406,590570171,1536589745,1270976281,64159246,1505883638,306869981,281252566,651230387,1592420952,1541186249,1225512326,929455875,637499917,997771140,1487008320,1853472516,855249868,642759746,843670006,2053012260,981259814,516960859,1400415265,1780496250,1586822822,1069200610,1313740949,1667217854,1328526297] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem scanOpen00BasePart01_canonical : canonical scanOpen00BasePart01 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem scanOpen00BasePart01Part0 : slice proofBytes 10183 105 = octets [100,116,206,23,219,237,72,23,22,176,234,69,187,98,51,35,177,127,150,91,25,143,193,75,14,254,210,3,246,245,193,89,221,118,74,18,214,146,195,16,179,252,208,38,88,106,234,94,201,162,220,91,134,213,11,73,3,95,102,55,13,122,255,37,132,199,120,59,64,242,161,88,4,191,121,110,204,19,250,50,66,188,79,38,246,97,73,50,36,123,94,122,38,214,124,58,91,50,208,30,33,164,120,83,122] := by
  rw [← slice_slice proofBytes 9264 1024 919 105 (by omega), segmentRead011]
  simp only [slice, segment011, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem scanOpen00BasePart01Part1 : slice proofBytes 10288 23 = octets [55,32,106,166,254,148,94,226,180,186,63,149,24,78,78,190,185,95,99,217,179,47,79] := by
  rw [← slice_slice proofBytes 10288 1024 0 23 (by omega), segmentRead012]
  simp only [slice, segment012, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem scanOpen00BasePart01_read : slice proofBytes 10183 128 = scanOpen00BasePart01 := by
  rw [slice_join proofBytes 10183 105 23]
  rw [scanOpen00BasePart01Part0, scanOpen00BasePart01Part1]
  all_goals rfl
def scanOpen00BasePart02 : Bytes := ([1632387178,495265836,1005200449,542693320,33990244,497010728,1493539531,1270770109,772220308,1660004669,370902014,1202554491,1038196666,893886765,994259979,1034655373,1155834426,109736769,1874661514,1082438912,2028822132,9487069,1865633615,945347994,1517871896,327029392,1963386660,1857957514,192601545,228380814,188221943,1663370759] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem scanOpen00BasePart02_canonical : canonical scanOpen00BasePart02 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem scanOpen00BasePart02Part0 : slice proofBytes 10311 128 = octets [106,64,76,97,44,40,133,29,65,36,234,59,200,215,88,32,100,166,6,2,40,200,159,29,203,154,5,89,189,105,190,75,148,37,7,46,61,169,241,98,254,131,27,22,123,134,173,71,186,159,225,61,45,161,71,53,11,52,67,59,141,150,171,61,58,162,228,68,65,115,138,6,138,16,189,111,0,181,132,64,116,94,237,120,221,194,144,0,79,79,51,111,154,221,88,56,24,227,120,90,144,18,126,19,36,231,6,117,138,46,190,110,201,221,122,11,142,208,156,13,247,9,56,11,7,6,37,99] := by
  rw [← slice_slice proofBytes 10288 1024 23 128 (by omega), segmentRead012]
  simp only [slice, segment012, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem scanOpen00BasePart02_read : slice proofBytes 10311 128 = scanOpen00BasePart02 := by
  rw [scanOpen00BasePart02Part0]
  all_goals rfl
def scanOpen00BasePart03 : Bytes := ([976997208,1372686187,574823810,644959857,1374579655,534665877,1926861377,712314397,590833426,531495543,1042300038,1317171271,648523913,89571326,769756088,1825193269,332015810,1385033401,832865872,1327365540,576964923,211378692,1891985713,499983532,1882554993,1771558810,907145534,269773124,1918173085,2068984933,2794920,324458405] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem scanOpen00BasePart03_canonical : canonical scanOpen00BasePart03 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem scanOpen00BasePart03Part0 : slice proofBytes 10439 128 = octets [88,203,59,58,107,135,209,81,130,29,67,34,113,78,113,38,199,107,238,81,149,90,222,31,65,146,217,114,29,14,117,42,18,103,55,35,119,250,173,31,134,60,32,62,71,112,130,78,137,176,167,38,254,191,86,5,184,139,225,45,53,61,202,108,194,40,202,19,185,238,141,82,80,134,164,49,164,253,29,79,59,201,99,34,4,98,153,12,49,105,197,112,172,36,205,29,113,130,53,112,154,215,151,105,62,241,17,54,68,105,20,16,157,255,84,114,101,52,82,123,168,165,42,0,165,215,86,19] := by
  rw [← slice_slice proofBytes 10288 1024 151 128 (by omega), segmentRead012]
  simp only [slice, segment012, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem scanOpen00BasePart03_read : slice proofBytes 10439 128 = scanOpen00BasePart03 := by
  rw [scanOpen00BasePart03Part0]
  all_goals rfl
def scanOpen00BasePart04 : Bytes := ([926961603,1830739901,636834609,117369970,1248104187,290495046,100936191,370867146,325305344,2024518767,710427312,243100611,1120806679,1105945918,1377623905,1039550567,1829672158,1397702409,584259540,1785136530,540569912,915596853,20787070,343716728] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem scanOpen00BasePart04_canonical : canonical scanOpen00BasePart04 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem scanOpen00BasePart04Part0 : slice proofBytes 10567 96 = octets [195,79,64,55,189,223,30,109,49,83,245,37,114,236,254,6,251,142,100,74,70,154,80,17,255,41,4,6,202,251,26,22,0,196,99,19,111,180,171,120,176,66,88,42,195,107,125,14,23,39,206,66,62,101,235,65,97,223,28,82,103,72,246,61,222,148,14,109,9,63,79,83,212,23,211,34,146,5,103,106,56,113,56,32,53,230,146,54,126,47,61,1,120,179,124,20] := by
  rw [← slice_slice proofBytes 10288 1024 279 96 (by omega), segmentRead012]
  simp only [slice, segment012, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem scanOpen00BasePart04_read : slice proofBytes 10567 96 = scanOpen00BasePart04 := by
  rw [scanOpen00BasePart04Part0]
  all_goals rfl
attribute [local irreducible] scanOpen00BasePart00 scanOpen00BasePart01 scanOpen00BasePart02 scanOpen00BasePart03 scanOpen00BasePart04
theorem scanOpen00Base_canonical : canonical (slice proofBytes 10055 608) := by
  rw [slice_join proofBytes 10055 128 480]
  rw [slice_join proofBytes 10183 128 352]
  rw [slice_join proofBytes 10311 128 224]
  rw [slice_join proofBytes 10439 128 96]
  rw [scanOpen00BasePart00_read, scanOpen00BasePart01_read, scanOpen00BasePart02_read, scanOpen00BasePart03_read, scanOpen00BasePart04_read]
  apply HonestEncodingCanonical.append _ _ scanOpen00BasePart00_canonical
  apply HonestEncodingCanonical.append _ _ scanOpen00BasePart01_canonical
  apply HonestEncodingCanonical.append _ _ scanOpen00BasePart02_canonical
  apply HonestEncodingCanonical.append _ _ scanOpen00BasePart03_canonical
  exact scanOpen00BasePart04_canonical
#print axioms scanOpen00Base_canonical
end AspisRefine.Pinned
