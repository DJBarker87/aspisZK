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
def scanOpen08BasePart00 : Bytes := ([519464551,1396577103,1718335123,1255561643,957984210,128890643,288126175,290740876,57423413,315573845,453980343,1062896350,106969295,894099824,1511929151,2008134935,129016005,742912649,1689359138,424727571,366924235,487007170,995851605,1358652453,880649847,1962660720,863284573,291736793,1666736321,1152038034,96829227,397779183] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem scanOpen08BasePart00_canonical : canonical scanOpen08BasePart00 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem scanOpen08BasePart00Part0 : slice proofBytes 16711 128 = octets [103,102,246,30,79,19,62,83,147,182,107,102,171,89,214,74,210,173,25,57,19,183,174,7,223,116,44,17,140,90,84,17,53,54,108,3,85,70,207,18,183,48,15,27,222,130,90,63,207,56,96,6,112,225,74,53,63,53,30,90,23,181,177,119,197,160,176,7,137,242,71,44,34,147,177,100,19,212,80,25,203,209,222,21,194,35,7,29,85,125,91,59,37,100,251,80,119,166,125,52,112,211,251,116,93,173,116,51,217,140,99,17,193,96,88,99,146,180,170,68,43,127,197,5,239,160,181,23] := by
  rw [← slice_slice proofBytes 16432 1024 279 128 (by omega), segmentRead018]
  simp only [slice, segment018, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem scanOpen08BasePart00_read : slice proofBytes 16711 128 = scanOpen08BasePart00 := by
  rw [scanOpen08BasePart00Part0]
  all_goals rfl
def scanOpen08BasePart01 : Bytes := ([1581872574,972556119,612579337,1191419183,408754040,123635791,1936581749,2001017979,471641967,1640973986,2075585101,1515124934,1447139815,1874789139,2020069673,2066177436,1549270986,1327813916,677769254,263468915,797621439,1273532538,945715193,1677246154,1923167887,119551639,792472640,1674301555,349487116,717881164,821986960,282886009] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem scanOpen08BasePart01_canonical : canonical scanOpen08BasePart01 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem scanOpen08BasePart01Part0 : slice proofBytes 16839 128 = octets [190,117,73,94,87,7,248,57,9,56,131,36,47,157,3,71,120,23,93,24,79,136,94,7,117,228,109,115,123,28,69,119,111,175,28,28,162,70,207,97,77,234,182,123,198,248,78,90,231,153,65,86,19,3,191,111,41,209,103,120,156,93,39,123,202,255,87,92,28,213,36,79,38,240,101,40,115,55,180,15,191,188,138,47,122,144,232,75,249,119,94,56,202,190,248,99,143,54,161,114,151,54,32,7,64,44,60,47,115,208,203,99,12,192,212,20,76,255,201,42,144,134,254,48,121,127,220,16] := by
  rw [← slice_slice proofBytes 16432 1024 407 128 (by omega), segmentRead018]
  simp only [slice, segment018, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem scanOpen08BasePart01_read : slice proofBytes 16839 128 = scanOpen08BasePart01 := by
  rw [scanOpen08BasePart01Part0]
  all_goals rfl
def scanOpen08BasePart02 : Bytes := ([902730131,634041339,1278712938,1937792680,1495969200,369884598,182499269,1374438426,881185017,1374582163,1255906778,177778493,2015320825,276462556,963544420,1146996030,940612423,1975848335,1440460536,1383048235,760826532,404591443,1550474244,1819467714,1527154337,1356394705,882015427,1711323710,775970867,1101804586,2115398419,972441895] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem scanOpen08BasePart02_canonical : canonical scanOpen08BasePart02 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem scanOpen08BasePart02Part0 : slice proofBytes 16967 128 = octets [147,145,206,53,251,179,202,37,106,156,55,76,168,94,128,115,176,173,42,89,182,253,11,22,197,183,224,10,26,68,236,81,249,208,133,52,147,117,238,81,218,157,219,74,61,175,152,10,249,90,31,120,220,123,122,16,100,133,110,57,62,197,93,68,71,155,16,56,143,13,197,117,248,174,219,85,43,164,111,82,164,74,89,45,83,147,29,24,4,92,106,92,194,223,114,108,161,134,6,91,209,240,216,80,195,124,146,52,62,186,0,102,51,96,64,46,42,52,172,65,19,107,22,126,39,73,246,57] := by
  rw [← slice_slice proofBytes 16432 1024 535 128 (by omega), segmentRead018]
  simp only [slice, segment018, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem scanOpen08BasePart02_read : slice proofBytes 16967 128 = scanOpen08BasePart02 := by
  rw [scanOpen08BasePart02Part0]
  all_goals rfl
def scanOpen08BasePart03 : Bytes := ([1578206945,1748453624,1973481516,1613503305,2050812620,1348633126,1053396465,2100279698,538583236,1256124918,476411938,1833602263,2089855618,1364820801,1325687677,1299501752,401713399,1460265112,759640923,1491963469,1901329684,305165812,548324297,170391570,894294545,1680666715,264666759,1947349780,1833096448,52724632,1867705354,479711935] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem scanOpen08BasePart03_canonical : canonical scanOpen08BasePart03 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem scanOpen08BasePart03Part0 : slice proofBytes 17095 128 = octets [225,134,17,94,248,72,55,104,44,240,160,117,73,27,44,96,204,234,60,122,38,130,98,80,241,141,201,62,146,185,47,125,196,32,26,32,246,241,222,74,34,120,101,28,215,140,74,109,130,170,144,124,65,131,89,81,125,99,4,79,184,210,116,77,247,168,241,23,152,224,9,87,91,51,71,45,77,142,237,88,20,253,83,113,244,117,48,18,201,195,174,32,18,248,39,10,17,218,77,53,91,240,44,100,135,126,198,15,20,51,18,116,0,213,66,109,152,131,36,3,10,236,82,111,191,210,151,28] := by
  rw [← slice_slice proofBytes 16432 1024 663 128 (by omega), segmentRead018]
  simp only [slice, segment018, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem scanOpen08BasePart03_read : slice proofBytes 17095 128 = scanOpen08BasePart03 := by
  rw [scanOpen08BasePart03Part0]
  all_goals rfl
def scanOpen08BasePart04 : Bytes := ([1343050889,897593945,1344964697,345775777,1821211050,1869805116,959205297,343897367,1900489862,518135752,1260823315,114644023,474729380,1505645621,1104110258,234898526,94727835,1476273833,1644292593,450306263,141755417,1193630140,364616131,1113997174] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem scanOpen08BasePart04_canonical : canonical scanOpen08BasePart04 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem scanOpen08BasePart04Part0 : slice proofBytes 17223 96 = octets [137,84,13,80,89,50,128,53,89,136,42,80,161,30,156,20,170,121,141,108,60,246,114,111,177,79,44,57,23,117,127,20,134,44,71,113,200,31,226,30,19,163,38,75,55,84,213,6,164,203,75,28,53,84,190,89,178,98,207,65,94,68,0,14,155,110,165,5,169,38,254,87,241,233,1,98,215,32,215,26,25,4,115,8,188,89,37,71,195,153,187,21,118,63,102,66] := by
  rw [← slice_slice proofBytes 16432 1024 791 96 (by omega), segmentRead018]
  simp only [slice, segment018, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem scanOpen08BasePart04_read : slice proofBytes 17223 96 = scanOpen08BasePart04 := by
  rw [scanOpen08BasePart04Part0]
  all_goals rfl
attribute [local irreducible] scanOpen08BasePart00 scanOpen08BasePart01 scanOpen08BasePart02 scanOpen08BasePart03 scanOpen08BasePart04
theorem scanOpen08Base_canonical : canonical (slice proofBytes 16711 608) := by
  rw [slice_join proofBytes 16711 128 480]
  rw [slice_join proofBytes 16839 128 352]
  rw [slice_join proofBytes 16967 128 224]
  rw [slice_join proofBytes 17095 128 96]
  rw [scanOpen08BasePart00_read, scanOpen08BasePart01_read, scanOpen08BasePart02_read, scanOpen08BasePart03_read, scanOpen08BasePart04_read]
  apply HonestEncodingCanonical.append _ _ scanOpen08BasePart00_canonical
  apply HonestEncodingCanonical.append _ _ scanOpen08BasePart01_canonical
  apply HonestEncodingCanonical.append _ _ scanOpen08BasePart02_canonical
  apply HonestEncodingCanonical.append _ _ scanOpen08BasePart03_canonical
  exact scanOpen08BasePart04_canonical
#print axioms scanOpen08Base_canonical
end AspisRefine.Pinned
