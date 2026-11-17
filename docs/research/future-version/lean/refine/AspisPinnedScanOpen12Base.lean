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
def scanOpen12BasePart00 : Bytes := ([1386061579,370423863,903185462,1211432201,420326776,1637671951,829568726,1873320770,952283932,1426278197,1528450810,59224464,547311475,261660772,451374462,579357422,1287986030,1028805112,858273036,1182686194,81614637,1946024194,826806051,215523933,1076726607,1483991631,292616747,1340653895,1611931756,1610335832,23705927,193973120] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem scanOpen12BasePart00_canonical : canonical scanOpen12BasePart00 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem scanOpen12BasePart00Part0 : slice proofBytes 20039 128 = octets [11,159,157,82,55,56,20,22,54,132,213,53,9,253,52,72,120,173,13,25,15,228,156,97,214,54,114,49,66,155,168,111,28,179,194,56,53,71,3,85,250,78,26,91,144,177,135,3,115,79,159,32,100,160,152,15,126,109,231,26,238,74,136,34,110,27,197,76,248,81,82,61,12,53,40,51,242,91,126,70,45,87,221,4,2,249,253,115,35,15,72,49,93,162,216,12,79,139,45,64,79,234,115,88,43,250,112,17,71,193,232,79,108,32,20,96,88,198,251,95,71,185,105,1,128,203,143,11] := by
  rw [← slice_slice proofBytes 20039 1024 0 128 (by omega), segmentRead024]
  simp only [slice, segment024, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem scanOpen12BasePart00_read : slice proofBytes 20039 128 = scanOpen12BasePart00 := by
  rw [scanOpen12BasePart00Part0]
  all_goals rfl
def scanOpen12BasePart01 : Bytes := ([1159371059,2069489814,1615857347,1522033319,1647652634,340377044,168274615,1805323248,2010247659,795859493,1242919195,2066218023,1190762682,1790595889,919939271,399875305,1506996411,341594017,253912574,1083577124,1326774635,1240548126,1708093572,709093126,1900684609,1821233152,1185012972,1157560056,1203785530,969591230,1900905646,1327704829] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem scanOpen12BasePart01_canonical : canonical scanOpen12BasePart01 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem scanOpen12BasePart01Part0 : slice proofBytes 20167 128 = octets [51,153,26,69,150,232,89,123,195,6,80,96,167,98,184,90,26,47,53,98,212,189,73,20,183,170,7,10,240,11,155,107,235,241,209,119,37,218,111,47,27,113,21,74,39,252,39,123,186,152,249,70,49,83,186,106,199,40,213,54,233,156,213,23,187,240,210,89,161,79,92,20,254,101,34,15,36,19,150,64,107,249,20,79,30,67,241,73,132,112,207,101,6,231,67,42,65,37,74,113,0,208,141,108,236,220,161,70,248,246,254,68,58,79,192,71,190,201,202,57,174,132,77,113,253,42,35,79] := by
  rw [← slice_slice proofBytes 20039 1024 128 128 (by omega), segmentRead024]
  simp only [slice, segment024, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem scanOpen12BasePart01_read : slice proofBytes 20167 128 = scanOpen12BasePart01 := by
  rw [scanOpen12BasePart01Part0]
  all_goals rfl
def scanOpen12BasePart02 : Bytes := ([1740613636,685319327,1594241963,672428368,1189304664,1459234441,489003210,1815295054,297157597,1327060345,485298558,933870357,541605503,132593185,1203018214,1466199081,1033222491,1171235902,150105802,229474607,260462056,115653151,1252463905,1542442534,2037722374,820799119,1759685250,1679569388,436541436,1152615796,163723511,208799104] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem scanOpen12BasePart02_canonical : canonical scanOpen12BasePart02 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem scanOpen12BasePart02Part0 : slice proofBytes 20295 128 = octets [4,168,191,103,159,36,217,40,171,51,6,95,80,113,20,40,88,89,227,70,137,38,250,86,202,152,37,29,78,52,51,108,221,67,182,17,121,85,25,79,126,17,237,28,21,187,169,55,127,62,72,32,33,54,231,7,230,153,180,71,41,108,100,87,91,185,149,61,62,164,207,69,202,110,242,8,47,129,173,13,232,85,134,15,31,186,228,6,33,21,167,74,38,206,239,91,6,45,117,121,143,102,236,48,130,170,226,104,236,49,28,100,252,23,5,26,116,133,179,68,247,56,194,9,128,5,114,12] := by
  rw [← slice_slice proofBytes 20039 1024 256 128 (by omega), segmentRead024]
  simp only [slice, segment024, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem scanOpen12BasePart02_read : slice proofBytes 20295 128 = scanOpen12BasePart02 := by
  rw [scanOpen12BasePart02Part0]
  all_goals rfl
def scanOpen12BasePart03 : Bytes := ([1712619850,826944996,771373610,1345743802,971560750,276639279,1484936961,1049063817,1342566738,1019032144,1194548225,1112125314,1569555204,191578330,2022182994,985541110,342892654,782954243,592755826,1928155348,654007110,941569692,1466912427,1445557885,1367833576,174108200,1329805809,823514204,1255480136,1062937626,1158335193,1251203366] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem scanOpen12BasePart03_canonical : canonical scanOpen12BasePart03 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem scanOpen12BasePart03Part0 : slice proofBytes 20423 128 = octets [74,129,20,102,228,45,74,49,42,58,250,45,186,107,54,80,46,215,232,57,47,46,125,16,1,87,130,88,137,113,135,62,82,241,5,80,80,50,189,60,1,92,51,71,130,175,73,66,4,131,141,93,218,64,107,11,82,16,136,120,246,41,190,58,110,32,112,20,3,239,170,46,114,188,84,35,212,80,237,114,70,91,251,38,156,54,31,56,171,78,111,87,125,118,41,86,232,123,135,81,40,174,96,10,241,57,67,79,92,212,21,49,72,27,213,74,26,36,91,63,217,202,10,69,38,217,147,74] := by
  rw [← slice_slice proofBytes 20039 1024 384 128 (by omega), segmentRead024]
  simp only [slice, segment024, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem scanOpen12BasePart03_read : slice proofBytes 20423 128 = scanOpen12BasePart03 := by
  rw [scanOpen12BasePart03Part0]
  all_goals rfl
def scanOpen12BasePart04 : Bytes := ([1961043165,597277152,1901199902,1995440982,1090938978,1460864010,386347362,63844313,1584820452,274950923,1363230640,599207491,696654614,1368528179,1446252041,1292641298,2131231418,2108470507,1546185005,721485433,1302976455,2002773664,1306479009,1972379587] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem scanOpen12BasePart04_canonical : canonical scanOpen12BasePart04 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem scanOpen12BasePart04Part0 : slice proofBytes 20551 96 = octets [221,36,227,116,224,185,153,35,30,2,82,113,86,3,240,118,98,104,6,65,10,4,19,87,98,49,7,23,217,47,206,3,228,112,118,94,11,107,99,16,176,63,65,81,67,46,183,35,22,27,134,41,51,21,146,81,9,14,52,86,18,36,12,77,186,2,8,127,235,180,172,125,45,233,40,92,121,254,0,43,199,215,169,77,160,230,95,119,161,73,223,77,195,31,144,117] := by
  rw [← slice_slice proofBytes 20039 1024 512 96 (by omega), segmentRead024]
  simp only [slice, segment024, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem scanOpen12BasePart04_read : slice proofBytes 20551 96 = scanOpen12BasePart04 := by
  rw [scanOpen12BasePart04Part0]
  all_goals rfl
attribute [local irreducible] scanOpen12BasePart00 scanOpen12BasePart01 scanOpen12BasePart02 scanOpen12BasePart03 scanOpen12BasePart04
theorem scanOpen12Base_canonical : canonical (slice proofBytes 20039 608) := by
  rw [slice_join proofBytes 20039 128 480]
  rw [slice_join proofBytes 20167 128 352]
  rw [slice_join proofBytes 20295 128 224]
  rw [slice_join proofBytes 20423 128 96]
  rw [scanOpen12BasePart00_read, scanOpen12BasePart01_read, scanOpen12BasePart02_read, scanOpen12BasePart03_read, scanOpen12BasePart04_read]
  apply HonestEncodingCanonical.append _ _ scanOpen12BasePart00_canonical
  apply HonestEncodingCanonical.append _ _ scanOpen12BasePart01_canonical
  apply HonestEncodingCanonical.append _ _ scanOpen12BasePart02_canonical
  apply HonestEncodingCanonical.append _ _ scanOpen12BasePart03_canonical
  exact scanOpen12BasePart04_canonical
#print axioms scanOpen12Base_canonical
end AspisRefine.Pinned
