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
def scanOpen02BasePart00 : Bytes := ([2107797230,562587164,1253443816,130744092,2045592531,1356532273,845560862,167050192,1679221445,1060827289,938476044,1648593195,594960168,1796387876,1890470700,58211175,708451801,1547160855,15083665,946712651,261501613,1534808671,1287153125,461244717,90396379,459204701,1593246676,1005816296,363416148,790642176,1382799589,1967385233] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem scanOpen02BasePart00_canonical : canonical scanOpen02BasePart00 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem scanOpen02BasePart00Part0 : slice proofBytes 11719 128 = octets [238,110,162,125,28,102,136,33,232,8,182,74,28,255,202,7,211,67,237,121,49,10,219,80,30,60,102,50,208,251,244,9,197,226,22,100,153,240,58,63,12,2,240,55,43,137,67,98,40,95,118,35,36,180,18,107,44,75,174,112,103,59,120,3,217,29,58,42,23,205,55,92,145,40,230,0,75,176,109,56,173,50,150,15,95,82,123,91,229,101,184,76,45,9,126,27,219,86,99,5,93,232,94,27,212,3,247,94,232,137,243,59,84,74,169,21,0,62,32,47,229,216,107,82,145,234,67,117] := by
  rw [← slice_slice proofBytes 11312 1024 407 128 (by omega), segmentRead013]
  simp only [slice, segment013, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem scanOpen02BasePart00_read : slice proofBytes 11719 128 = scanOpen02BasePart00 := by
  rw [scanOpen02BasePart00Part0]
  all_goals rfl
def scanOpen02BasePart01 : Bytes := ([396948999,486711438,12727828,1525661515,463084398,880385004,579202706,1812041338,2131521870,231770150,527284227,1273218344,906603204,1482159232,1040836578,1154164775,1997674440,960375450,710051921,1305015177,1178906650,1113011970,1771179484,351214530,539234995,1357377259,466702223,1626401030,977822206,873340037,664193383,530259172] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem scanOpen02BasePart01_canonical : canonical scanOpen02BasePart01 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem scanOpen02BasePart01Part0 : slice proofBytes 11847 128 = octets [7,246,168,23,142,160,2,29,20,54,194,0,75,191,239,90,110,27,154,27,236,155,121,52,146,238,133,34,122,142,1,108,78,113,12,127,38,136,208,13,3,184,109,31,40,197,227,75,196,170,9,54,128,244,87,88,226,231,9,62,39,40,203,68,200,23,18,119,154,42,62,57,81,136,82,42,137,243,200,77,26,176,68,70,2,55,87,66,220,13,146,105,194,27,239,20,179,18,36,32,235,238,231,80,143,79,209,27,6,233,240,96,254,97,72,58,133,28,14,52,103,201,150,39,228,28,155,31] := by
  rw [← slice_slice proofBytes 11312 1024 535 128 (by omega), segmentRead013]
  simp only [slice, segment013, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem scanOpen02BasePart01_read : slice proofBytes 11847 128 = scanOpen02BasePart01 := by
  rw [scanOpen02BasePart01Part0]
  all_goals rfl
def scanOpen02BasePart02 : Bytes := ([2008873430,1749596763,1843379924,376883089,1758840452,555958412,1524769624,1242655475,1788029120,611320336,2021671652,2122539353,1783284887,549168081,914572372,1982664551,1620227203,463403729,1621589424,1326711194,836066133,935916647,1225882697,1868844736,2117550930,185661937,1233554664,1296281363,335646662,1203655153,1373566400,617433504] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem scanOpen02BasePart02_canonical : canonical scanOpen02BasePart02 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem scanOpen02BasePart02Part0 : slice proofBytes 11975 128 = octets [214,249,188,119,91,186,72,104,212,190,223,109,145,199,118,22,132,198,213,104,140,64,35,33,88,35,226,90,243,106,17,74,192,40,147,106,16,2,112,36,228,66,128,120,89,97,131,126,151,196,74,106,209,163,187,32,84,68,131,54,103,15,45,118,131,180,146,96,209,250,158,27,176,125,167,96,154,1,20,79,85,91,213,49,103,244,200,55,73,124,17,73,192,78,100,111,82,67,55,126,241,249,16,11,232,140,134,73,19,175,67,77,198,143,1,20,241,81,190,71,192,245,222,81,160,73,205,36] := by
  rw [← slice_slice proofBytes 11312 1024 663 128 (by omega), segmentRead013]
  simp only [slice, segment013, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem scanOpen02BasePart02_read : slice proofBytes 11975 128 = scanOpen02BasePart02 := by
  rw [scanOpen02BasePart02Part0]
  all_goals rfl
def scanOpen02BasePart03 : Bytes := ([1015659919,355507324,551769186,1493676673,1202535666,727741081,2121767139,1054325689,1678556187,923759813,1222113919,1704872907,2048399061,1634831792,1843933458,17396917,565189400,475026168,383746998,2060679031,328636364,960660620,788483218,1449848877,814502306,303042363,573153291,1353167929,1288184516,652045392,1303308311,1843595804] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem scanOpen02BasePart03_canonical : canonical scanOpen02BasePart03 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem scanOpen02BasePart03Part0 : slice proofBytes 12103 128 = octets [143,189,137,60,124,156,48,21,98,84,227,32,129,178,7,89,242,60,173,71,153,114,96,43,227,152,119,126,185,187,215,62,27,188,12,100,197,116,15,55,127,250,215,72,203,75,158,101,213,22,24,122,176,141,113,97,18,49,232,109,181,116,9,1,24,27,176,33,248,82,80,28,182,131,223,22,119,119,211,122,204,151,150,19,140,132,66,57,146,76,255,46,45,240,106,86,162,81,140,48,59,15,16,18,11,160,41,34,57,180,167,80,196,34,200,76,80,108,221,38,23,232,174,77,28,10,227,109] := by
  rw [← slice_slice proofBytes 11312 1024 791 128 (by omega), segmentRead013]
  simp only [slice, segment013, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem scanOpen02BasePart03_read : slice proofBytes 12103 128 = scanOpen02BasePart03 := by
  rw [scanOpen02BasePart03Part0]
  all_goals rfl
def scanOpen02BasePart04 : Bytes := ([1155504834,1134425916,7484216,114522176,9258295,849147140,964411910,1279309279,1082768905,565297365,545363608,1382360689,447641622,755368262,669256816,183667359,1679273955,654784509,800498804,1053000374,674337782,562330235,1704113708,724520539] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem scanOpen02BasePart04_canonical : canonical scanOpen02BasePart04 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem scanOpen02BasePart04Part0 : slice proofBytes 12231 96 = octets [194,154,223,68,60,247,157,67,56,51,114,0,64,120,211,6,55,69,141,0,4,245,156,50,6,194,123,57,223,181,64,76,9,190,137,64,213,192,177,33,152,150,129,32,113,38,101,82,22,120,174,26,70,1,6,45,112,12,228,39,159,138,242,10,227,175,23,100,253,55,7,39,116,164,182,47,182,130,195,62,246,147,49,40,123,122,132,33,44,182,146,101,91,78,47,43] := by
  rw [← slice_slice proofBytes 11312 1024 919 96 (by omega), segmentRead013]
  simp only [slice, segment013, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem scanOpen02BasePart04_read : slice proofBytes 12231 96 = scanOpen02BasePart04 := by
  rw [scanOpen02BasePart04Part0]
  all_goals rfl
attribute [local irreducible] scanOpen02BasePart00 scanOpen02BasePart01 scanOpen02BasePart02 scanOpen02BasePart03 scanOpen02BasePart04
theorem scanOpen02Base_canonical : canonical (slice proofBytes 11719 608) := by
  rw [slice_join proofBytes 11719 128 480]
  rw [slice_join proofBytes 11847 128 352]
  rw [slice_join proofBytes 11975 128 224]
  rw [slice_join proofBytes 12103 128 96]
  rw [scanOpen02BasePart00_read, scanOpen02BasePart01_read, scanOpen02BasePart02_read, scanOpen02BasePart03_read, scanOpen02BasePart04_read]
  apply HonestEncodingCanonical.append _ _ scanOpen02BasePart00_canonical
  apply HonestEncodingCanonical.append _ _ scanOpen02BasePart01_canonical
  apply HonestEncodingCanonical.append _ _ scanOpen02BasePart02_canonical
  apply HonestEncodingCanonical.append _ _ scanOpen02BasePart03_canonical
  exact scanOpen02BasePart04_canonical
#print axioms scanOpen02Base_canonical
end AspisRefine.Pinned
