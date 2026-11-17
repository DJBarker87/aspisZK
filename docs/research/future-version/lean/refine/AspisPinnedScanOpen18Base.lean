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
def scanOpen18BasePart00 : Bytes := ([1582503706,230863887,255301997,854341288,132681821,2022441889,1387655740,970870128,1518786401,1458553612,283499657,111769443,528473837,921411137,1791991090,1475644652,39317791,1004787094,1012797779,1553174336,12658529,711162883,1772518356,478130882,1289152905,562136829,2010326521,111223004,1078555477,407648312,1090270613,543998030] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem scanOpen18BasePart00_canonical : canonical scanOpen18BasePart00 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem scanOpen18BasePart00Part0 : slice proofBytes 25031 128 = octets [26,23,83,94,15,180,194,13,109,153,55,15,168,54,236,50,93,144,232,7,161,3,140,120,60,242,181,82,112,77,222,57,97,215,134,90,12,195,239,86,137,220,229,16,99,119,169,6,237,222,127,31,65,158,235,54,50,157,207,106,236,140,244,87,31,241,87,2,150,213,227,59,83,17,94,60,64,143,147,92,97,39,193,0,3,124,99,42,212,123,166,105,194,178,127,28,137,233,214,76,253,134,129,33,249,37,211,119,220,32,161,6,85,115,73,64,56,56,76,24,149,53,252,64,78,192,108,32] := by
  rw [← slice_slice proofBytes 24135 1024 896 128 (by omega), segmentRead028]
  simp only [slice, segment028, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem scanOpen18BasePart00_read : slice proofBytes 25031 128 = scanOpen18BasePart00 := by
  rw [scanOpen18BasePart00Part0]
  all_goals rfl
def scanOpen18BasePart01 : Bytes := ([1089352998,1287178695,40814182,1477883852,1318007977,1180214836,1540086962,882056534,1465618949,433707007,1763200099,1969117960,325675565,208824560,2027429195,105783736,1487984220,1013800227,1583684857,1491532939,1334445804,2094428679,901976546,1671177287,1034542385,564792707,969326575,971294031,249543450,382610683,1243157787,169753730] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem scanOpen18BasePart01_canonical : canonical scanOpen18BasePart01 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem scanOpen18BasePart01Part0 : slice proofBytes 25159 128 = octets [38,53,238,64,199,201,184,76,102,198,110,2,204,183,22,88,169,52,143,78,52,166,88,70,178,220,203,91,86,29,147,52,5,146,91,87,255,215,217,25,99,76,24,105,8,91,94,117,45,106,105,19,240,104,114,12,75,29,216,120,184,33,78,6,92,214,176,88,35,93,109,60,249,28,101,94,139,252,230,88,236,6,138,79,7,114,214,124,226,17,195,53,71,36,156,99,49,221,169,61,131,13,170,33,239,191,198,57,79,197,228,57,26,187,223,14,251,44,206,22,27,21,25,74,130,60,30,10] := by
  rw [← slice_slice proofBytes 25159 1024 0 128 (by omega), segmentRead029]
  simp only [slice, segment029, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem scanOpen18BasePart01_read : slice proofBytes 25159 128 = scanOpen18BasePart01 := by
  rw [scanOpen18BasePart01Part0]
  all_goals rfl
def scanOpen18BasePart02 : Bytes := ([2075847576,1702535515,5443152,1051421454,2026172819,2092005647,1573948331,87708430,693426984,1385615455,175749214,2054301619,1052537811,1823219905,1967351626,71358221,835446901,65349923,1365969220,454853289,178657211,1656157334,1055232645,1436600891,1304137101,150510384,418397301,1031811167,1111908831,511155426,867161462,2091789540] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem scanOpen18BasePart02_canonical : canonical scanOpen18BasePart02 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem scanOpen18BasePart02Part0 : slice proofBytes 25287 128 = octets [152,235,186,123,91,161,122,101,80,14,83,0,14,107,171,62,147,241,196,120,15,121,177,124,171,139,208,93,14,83,58,5,40,219,84,41,95,208,150,82,94,184,121,10,179,39,114,122,211,115,188,62,193,32,172,108,74,103,67,117,13,215,64,4,117,232,203,49,35,41,229,3,68,9,107,81,169,130,28,27,187,23,166,10,150,244,182,98,133,146,229,62,59,202,160,85,141,141,187,77,48,155,248,8,117,60,240,24,95,48,128,61,223,97,70,66,226,156,119,30,118,213,175,51,228,44,174,124] := by
  rw [← slice_slice proofBytes 25159 1024 128 128 (by omega), segmentRead029]
  simp only [slice, segment029, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem scanOpen18BasePart02_read : slice proofBytes 25287 128 = scanOpen18BasePart02 := by
  rw [scanOpen18BasePart02Part0]
  all_goals rfl
def scanOpen18BasePart03 : Bytes := ([2031879273,473397980,282080473,1729042163,2007365624,1060922305,1689050832,1028595311,1918658507,833705350,1880926914,177611655,836453266,1381023048,2041409985,1722349680,1071279654,466663410,2037137830,1022625497,1444561054,145229240,1422002428,357055701,520213756,1612723490,1431473500,773949076,1412395122,1050403972,1746823744,1472949830] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem scanOpen18BasePart03_canonical : canonical scanOpen18BasePart03 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem scanOpen18BasePart03Part0 : slice proofBytes 25415 128 = octets [105,4,28,121,220,122,55,28,217,52,208,16,243,22,15,103,248,247,165,119,193,99,60,63,208,222,172,100,111,30,79,61,203,103,92,114,134,85,177,49,194,170,28,112,135,35,150,10,146,67,219,49,72,189,80,82,193,113,173,121,112,248,168,102,38,110,218,63,242,183,208,27,166,65,108,121,217,6,244,60,158,64,26,86,184,5,168,8,252,8,194,84,213,60,72,21,252,212,1,31,34,53,32,96,92,141,82,85,148,134,33,46,114,112,47,84,132,228,155,62,64,106,30,104,70,110,203,87] := by
  rw [← slice_slice proofBytes 25159 1024 256 128 (by omega), segmentRead029]
  simp only [slice, segment029, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem scanOpen18BasePart03_read : slice proofBytes 25415 128 = scanOpen18BasePart03 := by
  rw [scanOpen18BasePart03Part0]
  all_goals rfl
def scanOpen18BasePart04 : Bytes := ([1068385246,1871874651,1397125877,429548339,1762636648,1350840225,23041542,489250912,1677806772,639953662,578235031,1390029197,1192333443,967562661,114337539,262059948,1343364578,1435982024,1453104460,1095340024,1625066454,1568521110,826501777,1067782761] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem scanOpen18BasePart04_canonical : canonical scanOpen18BasePart04 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem scanOpen18BasePart04Part0 : slice proofBytes 25543 96 = octets [222,67,174,63,91,138,146,111,245,114,70,83,51,99,154,25,104,179,15,105,161,47,132,80,6,150,95,1,96,96,41,29,180,76,1,100,254,234,36,38,151,42,119,34,141,41,218,82,131,144,17,71,165,213,171,57,3,167,208,6,172,183,158,15,226,29,18,80,200,88,151,85,76,157,156,86,248,143,73,65,214,139,220,96,150,187,125,93,145,106,67,49,105,18,165,63] := by
  rw [← slice_slice proofBytes 25159 1024 384 96 (by omega), segmentRead029]
  simp only [slice, segment029, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem scanOpen18BasePart04_read : slice proofBytes 25543 96 = scanOpen18BasePart04 := by
  rw [scanOpen18BasePart04Part0]
  all_goals rfl
attribute [local irreducible] scanOpen18BasePart00 scanOpen18BasePart01 scanOpen18BasePart02 scanOpen18BasePart03 scanOpen18BasePart04
theorem scanOpen18Base_canonical : canonical (slice proofBytes 25031 608) := by
  rw [slice_join proofBytes 25031 128 480]
  rw [slice_join proofBytes 25159 128 352]
  rw [slice_join proofBytes 25287 128 224]
  rw [slice_join proofBytes 25415 128 96]
  rw [scanOpen18BasePart00_read, scanOpen18BasePart01_read, scanOpen18BasePart02_read, scanOpen18BasePart03_read, scanOpen18BasePart04_read]
  apply HonestEncodingCanonical.append _ _ scanOpen18BasePart00_canonical
  apply HonestEncodingCanonical.append _ _ scanOpen18BasePart01_canonical
  apply HonestEncodingCanonical.append _ _ scanOpen18BasePart02_canonical
  apply HonestEncodingCanonical.append _ _ scanOpen18BasePart03_canonical
  exact scanOpen18BasePart04_canonical
#print axioms scanOpen18Base_canonical
end AspisRefine.Pinned
