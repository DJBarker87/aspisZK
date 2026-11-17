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
def scanOpen16BasePart00 : Bytes := ([383646462,1168174994,1668452565,1725054993,2046006200,1623990662,262884025,676660111,1253847952,1425566910,114550044,1046957768,1762908735,2074066396,963650250,1541543135,683855903,945380166,1737713353,1023317041,1776478445,1465183491,1438300743,64357049,460690267,1613164282,581464941,376100025,353126462,719367340,114521907,339621500] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem scanOpen16BasePart00_canonical : canonical scanOpen16BasePart00 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem scanOpen16BasePart00Part0 : slice proofBytes 23367 128 = octets [254,250,221,22,146,239,160,69,213,144,114,99,17,64,210,102,184,147,243,121,134,33,204,96,185,74,171,15,143,3,85,40,144,51,188,74,190,108,248,84,28,229,211,6,200,78,103,62,63,218,19,105,220,189,159,123,202,34,112,57,223,20,226,91,31,208,194,40,70,91,89,56,201,102,147,103,49,148,254,60,237,232,226,105,3,237,84,87,71,186,186,85,185,2,214,3,91,147,117,27,250,238,38,96,109,115,168,34,185,212,106,22,62,72,12,21,172,172,224,42,51,119,211,6,124,54,62,20] := by
  rw [← slice_slice proofBytes 23111 1024 256 128 (by omega), segmentRead027]
  simp only [slice, segment027, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem scanOpen16BasePart00_read : slice proofBytes 23367 128 = scanOpen16BasePart00 := by
  rw [scanOpen16BasePart00Part0]
  all_goals rfl
def scanOpen16BasePart01 : Bytes := ([665934068,682425963,2010248770,932463725,159312846,1988556544,1884621250,1581395875,1624452120,686750474,649219724,1266045690,1741965474,816943314,1514797590,1787905401,513468455,1629977144,861848941,1985146147,2125522646,1791951784,680833510,1606055999,1185677518,819888186,1432573365,1317884008,472285940,1537703861,1992179409,322774721] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem scanOpen16BasePart01_canonical : canonical scanOpen16BasePart01 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem scanOpen16BasePart01Part0 : slice proofBytes 23495 128 = octets [244,88,177,39,107,254,172,40,66,246,209,119,109,68,148,55,206,235,126,9,0,247,134,118,194,9,85,112,163,47,66,94,24,44,211,96,10,251,238,40,140,78,178,38,250,82,118,75,162,72,212,103,210,144,177,48,22,250,73,90,121,69,145,106,39,232,154,30,56,122,39,97,109,197,94,51,35,237,82,118,214,230,176,126,168,3,207,106,230,177,148,40,63,120,186,95,206,0,172,70,58,128,222,48,181,85,99,85,104,80,141,78,244,130,38,28,181,127,167,91,209,62,190,118,193,38,61,19] := by
  rw [← slice_slice proofBytes 23111 1024 384 128 (by omega), segmentRead027]
  simp only [slice, segment027, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem scanOpen16BasePart01_read : slice proofBytes 23495 128 = scanOpen16BasePart01 := by
  rw [scanOpen16BasePart01Part0]
  all_goals rfl
def scanOpen16BasePart02 : Bytes := ([213316902,1994084423,479973677,526929710,1602910000,1197637229,952108723,1814436769,1741983844,814939726,609549887,577616677,905026100,188677378,1103429855,1377506226,908293994,1992899825,915376960,1589577777,713438066,1384337263,1657463822,179712540,865699671,357597602,1161393733,252626101,1149052738,147031578,1385969116,1038308172] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem scanOpen16BasePart02_canonical : canonical scanOpen16BasePart02 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem scanOpen16BasePart02Part0 : slice proofBytes 23623 128 = octets [38,245,182,12,71,80,219,118,45,209,155,28,46,79,104,31,48,119,138,95,109,126,98,71,179,6,192,56,161,27,38,108,100,144,212,103,78,254,146,48,63,254,84,36,37,187,109,34,52,154,241,53,2,253,62,11,223,0,197,65,178,19,27,82,106,119,35,54,241,60,201,118,64,139,143,54,49,8,191,94,114,51,134,42,111,79,131,82,14,228,202,98,28,50,182,10,87,135,153,51,162,129,80,21,69,118,57,69,181,196,14,15,66,39,125,68,26,134,195,8,220,53,156,82,76,83,227,61] := by
  rw [← slice_slice proofBytes 23111 1024 512 128 (by omega), segmentRead027]
  simp only [slice, segment027, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem scanOpen16BasePart02_read : slice proofBytes 23623 128 = scanOpen16BasePart02 := by
  rw [scanOpen16BasePart02Part0]
  all_goals rfl
def scanOpen16BasePart03 : Bytes := ([542653238,121410343,376304148,1367313830,519956703,172597396,10664785,2046652557,1669614477,1815046028,653532809,1563388791,687325791,1118525752,939798099,1210279762,1408400557,1823432132,965303985,1981927127,996107283,974348495,2059760624,639500223,540538034,1544160479,1674795230,1406776296,1613060480,484390464,741020355,1915363978] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem scanOpen16BasePart03_canonical : canonical scanOpen16BasePart03 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem scanOpen16BasePart03Part0 : slice proofBytes 23751 128 = octets [54,59,88,32,39,147,60,7,20,242,109,22,166,141,127,81,223,232,253,30,148,160,73,10,81,187,162,0,141,112,253,121,141,75,132,99,140,103,47,108,137,30,244,38,119,107,47,93,95,194,247,40,56,89,171,66,83,46,4,56,82,103,35,72,173,124,242,83,196,93,175,108,177,94,137,57,215,206,33,118,19,100,95,59,207,96,19,58,240,115,197,122,191,255,29,38,178,244,55,32,223,4,10,92,222,88,211,99,232,179,217,83,128,89,37,96,64,54,223,28,195,18,43,44,138,34,42,114] := by
  rw [← slice_slice proofBytes 23111 1024 640 128 (by omega), segmentRead027]
  simp only [slice, segment027, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem scanOpen16BasePart03_read : slice proofBytes 23751 128 = scanOpen16BasePart03 := by
  rw [scanOpen16BasePart03Part0]
  all_goals rfl
def scanOpen16BasePart04 : Bytes := ([21778968,1916323189,838583092,159104161,240797992,154139966,183598075,1155673902,863330529,345096576,2030038985,146720402,1209487073,1304644965,2051100404,1100068505,884992656,735836609,943728608,2086793370,585884150,1287364193,1545949233,1689036705] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem scanOpen16BasePart04_canonical : canonical scanOpen16BasePart04 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem scanOpen16BasePart04Part0 : slice proofBytes 23879 96 = octets [24,82,76,1,117,197,56,114,52,195,251,49,161,188,123,9,40,73,90,14,62,253,47,9,251,123,241,10,46,47,226,68,225,96,117,51,128,193,145,20,201,239,255,120,146,198,190,8,225,78,23,72,101,77,195,77,244,78,65,122,153,182,145,65,144,234,191,52,193,249,219,43,224,39,64,56,154,240,97,124,246,225,235,34,97,158,187,76,49,80,37,92,161,167,172,100] := by
  rw [← slice_slice proofBytes 23111 1024 768 96 (by omega), segmentRead027]
  simp only [slice, segment027, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem scanOpen16BasePart04_read : slice proofBytes 23879 96 = scanOpen16BasePart04 := by
  rw [scanOpen16BasePart04Part0]
  all_goals rfl
attribute [local irreducible] scanOpen16BasePart00 scanOpen16BasePart01 scanOpen16BasePart02 scanOpen16BasePart03 scanOpen16BasePart04
theorem scanOpen16Base_canonical : canonical (slice proofBytes 23367 608) := by
  rw [slice_join proofBytes 23367 128 480]
  rw [slice_join proofBytes 23495 128 352]
  rw [slice_join proofBytes 23623 128 224]
  rw [slice_join proofBytes 23751 128 96]
  rw [scanOpen16BasePart00_read, scanOpen16BasePart01_read, scanOpen16BasePart02_read, scanOpen16BasePart03_read, scanOpen16BasePart04_read]
  apply HonestEncodingCanonical.append _ _ scanOpen16BasePart00_canonical
  apply HonestEncodingCanonical.append _ _ scanOpen16BasePart01_canonical
  apply HonestEncodingCanonical.append _ _ scanOpen16BasePart02_canonical
  apply HonestEncodingCanonical.append _ _ scanOpen16BasePart03_canonical
  exact scanOpen16BasePart04_canonical
#print axioms scanOpen16Base_canonical
end AspisRefine.Pinned
