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
def scanOpen17BasePart00 : Bytes := ([1892452958,1343186871,1991455636,498616169,1897498955,358992020,532824462,605912285,2101541778,2118646835,1602476700,959982211,1557579884,1500641773,397543496,1020945615,1086402525,1555704644,1543498072,122191362,524206374,401165036,33726594,629241740,551400353,95023992,963612614,1179476545,1252277694,1284528634,1666457350,393796214] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem scanOpen17BasePart00_canonical : canonical scanOpen17BasePart00 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem scanOpen17BasePart00Part0 : slice proofBytes 24199 128 = octets [94,138,204,112,183,103,15,80,148,51,179,118,105,71,184,29,75,137,25,113,148,200,101,21,142,65,194,31,221,124,29,36,146,251,66,125,51,252,71,126,156,218,131,95,131,42,56,57,108,200,214,92,237,249,113,89,72,8,178,23,207,100,218,60,221,47,193,64,68,43,186,92,88,233,255,91,2,126,72,7,38,193,62,31,236,74,233,23,130,160,2,2,140,119,129,37,161,179,221,32,120,243,169,5,198,143,111,57,65,98,77,70,190,61,164,74,250,89,144,76,6,31,84,99,118,218,120,23] := by
  rw [← slice_slice proofBytes 24135 1024 64 128 (by omega), segmentRead028]
  simp only [slice, segment028, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem scanOpen17BasePart00_read : slice proofBytes 24199 128 = scanOpen17BasePart00 := by
  rw [scanOpen17BasePart00Part0]
  all_goals rfl
def scanOpen17BasePart01 : Bytes := ([142074101,1745153805,688186521,1529072445,827068176,313130730,199588233,246995990,858624345,2043143849,2005682699,1827755635,1012944641,1086288831,723619943,1220636685,1587304593,1386982656,711230981,1030230494,1461154306,1340998309,1711159581,1827702948,443087889,1841385803,418486102,1459060308,1361394725,1439076381,1764073861,1620676889] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem scanOpen17BasePart01_canonical : canonical scanOpen17BasePart01 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem scanOpen17BasePart01Part0 : slice proofBytes 24327 128 = octets [245,224,119,8,13,239,4,104,153,228,4,41,61,203,35,91,16,15,76,49,234,254,169,18,137,121,229,11,22,220,184,14,89,145,45,51,169,230,199,121,11,74,140,119,115,86,241,108,1,79,96,60,191,115,191,64,103,144,33,43,13,112,193,72,145,88,156,94,0,173,171,82,5,134,100,42,222,17,104,61,2,114,23,87,165,2,238,79,29,57,254,101,164,136,240,108,17,252,104,26,75,81,193,109,86,151,241,24,84,126,247,86,37,60,37,81,29,144,198,85,133,161,37,105,25,145,153,96] := by
  rw [← slice_slice proofBytes 24135 1024 192 128 (by omega), segmentRead028]
  simp only [slice, segment028, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem scanOpen17BasePart01_read : slice proofBytes 24327 128 = scanOpen17BasePart01 := by
  rw [scanOpen17BasePart01Part0]
  all_goals rfl
def scanOpen17BasePart02 : Bytes := ([530293018,2101833671,297236573,398272229,451161670,1134740955,938125964,1144995850,603699104,934593904,1598571477,2052095053,802600887,542011438,1343625202,1133105863,1135194221,2071524982,1005248891,1236977645,1992935409,995944427,846349692,1332796403,328165794,1968910903,1587939157,2120861929,820106421,344115852,2058134219,2045431275] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem scanOpen17BasePart02_canonical : canonical scanOpen17BasePart02 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem scanOpen17BasePart02Part0 : slice proofBytes 24455 128 = octets [26,161,155,31,199,111,71,125,93,120,183,17,229,38,189,23,70,46,228,26,219,197,162,67,140,170,234,55,10,64,63,68,160,183,251,35,112,197,180,55,213,67,72,95,77,124,80,122,183,183,214,47,46,112,78,32,242,23,22,80,199,210,137,67,109,176,169,67,118,246,120,123,123,225,234,59,237,199,186,73,241,199,201,118,235,231,92,59,124,69,114,50,243,219,112,79,162,105,143,19,55,50,91,117,85,7,166,94,233,200,105,126,181,212,225,48,140,202,130,20,203,162,172,122,235,205,234,121] := by
  rw [← slice_slice proofBytes 24135 1024 320 128 (by omega), segmentRead028]
  simp only [slice, segment028, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem scanOpen17BasePart02_read : slice proofBytes 24455 128 = scanOpen17BasePart02 := by
  rw [scanOpen17BasePart02Part0]
  all_goals rfl
def scanOpen17BasePart03 : Bytes := ([2094140032,1535254783,978129856,270870160,502060794,1436636867,688813085,1507408204,1112822964,643878920,33187267,2134852982,1789839197,1192004663,1841030544,666626066,131680061,700354862,1495118490,2118933114,610222741,1182364164,867337243,529212590,628316841,1228335938,776928740,57401117,1734869244,1519433231,1071417977,1951649294] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem scanOpen17BasePart03_canonical : canonical scanOpen17BasePart03 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem scanOpen17BasePart03Part0 : slice proofBytes 24583 128 = octets [128,10,210,124,255,32,130,91,192,19,77,58,144,38,37,16,250,214,236,29,195,86,161,85,29,116,14,41,76,57,217,89,180,84,84,66,8,208,96,38,195,101,250,1,118,69,63,127,93,199,174,106,55,140,12,71,144,229,187,109,18,232,187,39,61,71,217,7,46,145,190,41,154,178,29,89,122,90,76,126,149,66,95,36,4,114,121,70,27,132,178,51,174,36,139,31,169,90,115,37,66,235,54,73,228,253,78,46,29,223,107,3,252,0,104,103,15,182,144,90,121,138,220,63,14,206,83,116] := by
  rw [← slice_slice proofBytes 24135 1024 448 128 (by omega), segmentRead028]
  simp only [slice, segment028, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem scanOpen17BasePart03_read : slice proofBytes 24583 128 = scanOpen17BasePart03 := by
  rw [scanOpen17BasePart03Part0]
  all_goals rfl
def scanOpen17BasePart04 : Bytes := ([2130190425,68005543,1390234285,2027187040,1032868898,1054354247,1630638564,2062621960,394558695,1184947604,26233988,111207150,184822852,230990892,1625434710,926032151,1130213445,1333200925,1959453201,873677781,507430708,769670277,1160040924,821456939] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem scanOpen17BasePart04_canonical : canonical scanOpen17BasePart04 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem scanOpen17BasePart04Part0 : slice proofBytes 24711 96 = octets [89,32,248,126,167,174,13,4,173,74,221,82,96,107,212,120,34,84,144,61,71,43,216,62,228,145,49,97,8,29,241,122,231,124,132,23,148,221,160,70,132,76,144,1,238,226,160,6,68,44,4,11,44,164,196,13,86,42,226,96,23,33,50,55,69,176,93,67,29,8,119,79,17,226,202,116,213,67,19,52,52,199,62,30,133,60,224,45,220,209,36,69,43,112,246,48] := by
  rw [← slice_slice proofBytes 24135 1024 576 96 (by omega), segmentRead028]
  simp only [slice, segment028, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem scanOpen17BasePart04_read : slice proofBytes 24711 96 = scanOpen17BasePart04 := by
  rw [scanOpen17BasePart04Part0]
  all_goals rfl
attribute [local irreducible] scanOpen17BasePart00 scanOpen17BasePart01 scanOpen17BasePart02 scanOpen17BasePart03 scanOpen17BasePart04
theorem scanOpen17Base_canonical : canonical (slice proofBytes 24199 608) := by
  rw [slice_join proofBytes 24199 128 480]
  rw [slice_join proofBytes 24327 128 352]
  rw [slice_join proofBytes 24455 128 224]
  rw [slice_join proofBytes 24583 128 96]
  rw [scanOpen17BasePart00_read, scanOpen17BasePart01_read, scanOpen17BasePart02_read, scanOpen17BasePart03_read, scanOpen17BasePart04_read]
  apply HonestEncodingCanonical.append _ _ scanOpen17BasePart00_canonical
  apply HonestEncodingCanonical.append _ _ scanOpen17BasePart01_canonical
  apply HonestEncodingCanonical.append _ _ scanOpen17BasePart02_canonical
  apply HonestEncodingCanonical.append _ _ scanOpen17BasePart03_canonical
  exact scanOpen17BasePart04_canonical
#print axioms scanOpen17Base_canonical
end AspisRefine.Pinned
