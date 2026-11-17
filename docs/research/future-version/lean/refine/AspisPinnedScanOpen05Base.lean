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
def scanOpen05BasePart00 : Bytes := ([1156835774,1142904177,1101240727,1808985432,1141514301,864450934,1397279497,1461888695,1606828372,2118207596,1492791873,77463720,1565980171,133014768,533203834,1760471597,217336054,32063236,1704554893,789396116,1657905827,1335154022,533831987,881873324,854564091,2106671933,756712139,337560277,562533156,1980139316,956508122,1654198825] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem scanOpen05BasePart00_canonical : canonical scanOpen05BasePart00 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem scanOpen05BasePart00Part0 : slice proofBytes 14215 128 = octets [190,233,243,68,113,85,31,68,151,153,163,65,88,237,210,107,61,32,10,68,118,121,134,51,9,203,72,83,183,166,34,87,84,65,198,95,108,72,65,126,65,50,250,88,168,0,158,4,11,246,86,93,240,164,237,7,122,11,200,31,45,170,238,104,246,72,244,12,4,63,233,1,141,113,153,101,148,58,13,47,163,162,209,98,102,213,148,79,51,161,209,31,172,81,144,52,251,156,239,50,61,67,145,125,203,130,26,45,213,194,30,20,36,147,135,33,52,135,6,118,218,39,3,57,41,18,153,98] := by
  rw [← slice_slice proofBytes 13360 1024 855 128 (by omega), segmentRead015]
  simp only [slice, segment015, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem scanOpen05BasePart00_read : slice proofBytes 14215 128 = scanOpen05BasePart00 := by
  rw [scanOpen05BasePart00Part0]
  all_goals rfl
def scanOpen05BasePart01 : Bytes := ([452187806,1334453124,873592921,604120584,2120945090,1292788191,1274995104,1474796081,64114309,1056029453,608019463,359904804,1739217648,923867447,1082773250,1175221063,704044393,549429705,1046834827,1974835860,488102391,1843984032,1173636728,425896102,557416045,1787829031,1546381928,1434175550,747997668,1458336142,1025037882,1603919705] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem scanOpen05BasePart01_canonical : canonical scanOpen05BasePart01 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem scanOpen05BasePart01Part0 : slice proofBytes 14343 41 = octets [158,214,243,26,132,35,138,79,89,248,17,52,8,38,2,36,194,13,107,126,223,97,14,77,160,225,254,75,49,154,231,87,133,78,210,3,13,187,241,62,7] := by
  rw [← slice_slice proofBytes 13360 1024 983 41 (by omega), segmentRead015]
  simp only [slice, segment015, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem scanOpen05BasePart01Part1 : slice proofBytes 14384 87 = octets [164,61,36,36,182,115,21,240,90,170,103,55,25,17,55,2,207,137,64,71,115,12,70,105,221,246,41,201,161,191,32,139,110,101,62,148,154,181,117,247,217,23,29,160,246,232,109,120,70,244,69,166,168,98,25,109,126,57,33,39,27,144,106,104,234,43,92,62,200,123,85,228,137,149,44,142,113,236,86,58,214,24,61,89,223,153,95] := by
  rw [← slice_slice proofBytes 14384 1024 0 87 (by omega), segmentRead016]
  simp only [slice, segment016, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem scanOpen05BasePart01_read : slice proofBytes 14343 128 = scanOpen05BasePart01 := by
  rw [slice_join proofBytes 14343 41 87]
  rw [scanOpen05BasePart01Part0, scanOpen05BasePart01Part1]
  all_goals rfl
def scanOpen05BasePart02 : Bytes := ([2123908758,1742712456,202896732,921574209,126050292,818354128,1064672995,206000125,491824525,616930564,2073044670,1607576300,1913307674,423564037,496114706,264186950,6577991,1276642855,1617586774,162046065,303987054,1225283035,1107803906,251096270,1502632877,1506910259,539384834,937347304,74136256,1411306613,237773185,32659699] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem scanOpen05BasePart02_canonical : canonical scanOpen05BasePart02 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem scanOpen05BasePart02Part0 : slice proofBytes 14471 128 = octets [150,70,152,126,136,174,223,103,92,245,23,12,65,27,238,54,244,95,131,7,208,23,199,48,227,158,117,63,253,79,71,12,141,165,80,29,4,157,197,36,190,38,144,123,236,170,209,95,26,194,10,114,5,19,63,25,18,28,146,29,70,44,191,15,71,95,100,0,39,6,24,76,86,106,106,96,113,160,168,9,110,121,30,18,219,85,8,73,2,191,7,66,206,108,247,14,173,91,144,89,51,160,209,89,2,92,38,32,232,200,222,55,192,58,107,4,117,212,30,84,129,33,44,14,243,88,242,1] := by
  rw [← slice_slice proofBytes 14384 1024 87 128 (by omega), segmentRead016]
  simp only [slice, segment016, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem scanOpen05BasePart02_read : slice proofBytes 14471 128 = scanOpen05BasePart02 := by
  rw [scanOpen05BasePart02Part0]
  all_goals rfl
def scanOpen05BasePart03 : Bytes := ([620273812,190499404,489845640,1713499899,1668723524,2089398972,1005978198,2005807672,2114483383,1099572358,762597697,1084484403,574965901,1605363419,1201991655,202384476,345833465,718201576,1236510693,575037860,1140765513,579755738,943198924,370702440,1556009632,1536436282,45033511,2127041667,349930879,1941728663,702096769,1470432838] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem scanOpen05BasePart03_canonical : canonical scanOpen05BasePart03 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem scanOpen05BasePart03Part0 : slice proofBytes 14599 128 = octets [148,160,248,36,76,202,90,11,136,115,50,29,251,238,33,102,68,179,118,99,188,178,137,124,86,2,246,59,56,50,142,119,183,116,8,126,134,36,138,65,65,81,116,45,51,235,163,64,141,72,69,34,219,230,175,95,231,239,164,71,92,36,16,12,249,255,156,20,232,226,206,42,229,167,179,73,164,97,70,34,73,179,254,67,218,94,142,34,204,18,56,56,104,120,24,22,160,210,190,92,58,40,148,91,39,40,175,2,131,20,200,126,127,133,219,20,151,109,188,115,129,37,217,41,70,6,165,87] := by
  rw [← slice_slice proofBytes 14384 1024 215 128 (by omega), segmentRead016]
  simp only [slice, segment016, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem scanOpen05BasePart03_read : slice proofBytes 14599 128 = scanOpen05BasePart03 := by
  rw [scanOpen05BasePart03Part0]
  all_goals rfl
def scanOpen05BasePart04 : Bytes := ([1211365536,239754328,1292293433,111708112,1629790841,430807481,1415723807,1716050530,605280762,2108449078,1397235234,683576180,943808894,1017880814,1382139927,1907039775,1029946699,2095474265,1854946689,1748696271,1112870911,1026318092,730589843,1013862668] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem scanOpen05BasePart04_canonical : canonical scanOpen05BasePart04 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem scanOpen05BasePart04Part0 : slice proofBytes 14727 96 = octets [160,248,51,72,88,92,74,14,57,213,6,77,208,135,168,6,121,162,36,97,185,153,173,25,31,59,98,84,98,218,72,102,250,217,19,36,54,97,172,125,34,30,72,83,116,139,190,40,126,97,65,56,238,160,171,60,23,200,97,82,31,30,171,113,75,189,99,61,89,102,230,124,129,61,144,110,207,252,58,104,255,15,85,66,12,95,44,61,147,234,139,43,12,81,110,60] := by
  rw [← slice_slice proofBytes 14384 1024 343 96 (by omega), segmentRead016]
  simp only [slice, segment016, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem scanOpen05BasePart04_read : slice proofBytes 14727 96 = scanOpen05BasePart04 := by
  rw [scanOpen05BasePart04Part0]
  all_goals rfl
attribute [local irreducible] scanOpen05BasePart00 scanOpen05BasePart01 scanOpen05BasePart02 scanOpen05BasePart03 scanOpen05BasePart04
theorem scanOpen05Base_canonical : canonical (slice proofBytes 14215 608) := by
  rw [slice_join proofBytes 14215 128 480]
  rw [slice_join proofBytes 14343 128 352]
  rw [slice_join proofBytes 14471 128 224]
  rw [slice_join proofBytes 14599 128 96]
  rw [scanOpen05BasePart00_read, scanOpen05BasePart01_read, scanOpen05BasePart02_read, scanOpen05BasePart03_read, scanOpen05BasePart04_read]
  apply HonestEncodingCanonical.append _ _ scanOpen05BasePart00_canonical
  apply HonestEncodingCanonical.append _ _ scanOpen05BasePart01_canonical
  apply HonestEncodingCanonical.append _ _ scanOpen05BasePart02_canonical
  apply HonestEncodingCanonical.append _ _ scanOpen05BasePart03_canonical
  exact scanOpen05BasePart04_canonical
#print axioms scanOpen05Base_canonical
end AspisRefine.Pinned
