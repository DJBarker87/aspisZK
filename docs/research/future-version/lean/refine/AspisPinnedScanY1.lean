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
def scanY1Part00 : Bytes := ([797669835,931271933,1234990052,755932336,2143683934,817430201,305632447,1662142216,345784037,1271305806,447348416,977551500,321774532,721310360,692689332,1822674707,1566336360,1592401659,1835973893,582521947,264704530,1923025951,110700665,1837580861,44134458,594984749,300830662,1293603641,912695549,16078263,751897838,1814425837] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem scanY1Part00_canonical : canonical scanY1Part00 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem scanY1Part00Part0 : slice proofBytes 7031 128 = octets [203,121,139,47,253,20,130,55,228,115,156,73,176,156,14,45,94,5,198,127,185,254,184,48,191,148,55,18,8,71,18,99,229,62,156,20,78,150,198,75,192,254,169,26,140,64,68,58,196,227,45,19,152,82,254,42,180,153,73,41,19,207,163,108,104,101,92,93,251,30,234,94,5,189,110,109,91,148,184,34,18,18,199,15,31,12,159,114,121,40,153,6,61,66,135,109,58,112,161,2,45,191,118,35,198,79,238,17,57,211,26,77,253,160,102,54,183,85,245,0,238,12,209,44,237,240,37,108] := by
  rw [← slice_slice proofBytes 6192 1024 839 128 (by omega), segmentRead008]
  simp only [slice, segment008, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem scanY1Part00_read : slice proofBytes 7031 128 = scanY1Part00 := by
  rw [scanY1Part00Part0]
  all_goals rfl
def scanY1Part01 : Bytes := ([1752026894,1041355934,463957350,1193220575,772391453,1665570187,527564611,1661740977,1583230232,1957407946,885196807,2039685312,906011678,184765833,1840635746,216728971,895430680,1919994007,2118213631,2033230046,1068137105,2095817449,700695408,594078597,813832111,452931629,659073467,133729115,592931972,633044954,1638072710,2102867045] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem scanY1Part01_canonical : canonical scanY1Part01 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem scanY1Part01Part0 : slice proofBytes 7159 57 = octets [14,207,109,104,158,212,17,62,102,109,167,27,223,25,31,71,29,194,9,46,139,149,70,99,67,255,113,31,177,39,12,99,24,45,94,94,202,172,171,116,7,8,195,52,192,32,147,121,30,164,0,54,137,77,3,11,98] := by
  rw [← slice_slice proofBytes 6192 1024 967 57 (by omega), segmentRead008]
  simp only [slice, segment008, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem scanY1Part01Part1 : slice proofBytes 7216 71 = octets [223,181,109,139,5,235,12,24,48,95,53,151,200,112,114,255,95,65,126,222,160,48,121,145,122,170,63,233,162,235,124,112,195,195,41,133,235,104,35,175,23,130,48,45,48,255,26,187,169,72,39,91,139,248,7,132,108,87,35,218,127,187,37,134,1,163,97,101,52,87,125] := by
  rw [← slice_slice proofBytes 7216 1024 0 71 (by omega), segmentRead009]
  simp only [slice, segment009, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem scanY1Part01_read : slice proofBytes 7159 128 = scanY1Part01 := by
  rw [slice_join proofBytes 7159 57 71]
  rw [scanY1Part01Part0, scanY1Part01Part1]
  all_goals rfl
def scanY1Part02 : Bytes := ([527651286,1983340296,14218774,640072713,154359523,305159382,416109652,1773313312,997641662,553594499,198982653,1844123306,2137029494,358182080,104653341,1183237444,1057118239,2060482957,1119729577,552510492,440259422,566522884,460558582,949759036,1443508029,8334044,989460553,90282356,1897640985,493305720,251786983,916309699] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem scanY1Part02_canonical : canonical scanY1Part02 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem scanY1Part02Part0 : slice proofBytes 7287 128 = octets [214,81,115,31,8,95,55,118,22,246,216,0,9,188,38,38,227,86,51,9,214,92,48,18,84,84,205,24,32,157,178,105,190,205,118,59,131,46,255,32,253,59,220,11,170,22,235,109,118,123,96,127,192,108,89,21,29,226,60,6,68,197,134,70,31,88,2,63,141,121,208,122,169,183,189,66,28,164,238,32,94,211,61,26,4,116,196,33,246,144,115,27,60,44,156,56,61,47,10,86,220,42,127,0,73,248,249,58,116,153,97,5,25,180,27,113,120,63,103,29,231,246,1,15,195,198,157,54] := by
  rw [← slice_slice proofBytes 7216 1024 71 128 (by omega), segmentRead009]
  simp only [slice, segment009, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem scanY1Part02_read : slice proofBytes 7287 128 = scanY1Part02 := by
  rw [scanY1Part02Part0]
  all_goals rfl
def scanY1Part03 : Bytes := ([1213239393,1505703457,1063846031,1618535452,2106023101,349573435,1557605479,6294401,807092149,624629416,229618533,685348035,463770809,1526673140,926086555,1550619624,789172579,2068227756,102971462,21315240] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem scanY1Part03_canonical : canonical scanY1Part03 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem scanY1Part03Part0 : slice proofBytes 7415 80 = octets [97,144,80,72,33,54,191,89,143,0,105,63,28,228,120,96,189,92,135,125,59,17,214,20,103,44,215,92,129,11,96,0,181,63,27,48,168,22,59,37,101,179,175,13,195,148,217,40,185,148,164,27,244,46,255,90,155,245,50,55,232,147,108,92,99,209,9,47,172,166,70,123,70,56,35,6,168,62,69,1] := by
  rw [← slice_slice proofBytes 7216 1024 199 80 (by omega), segmentRead009]
  simp only [slice, segment009, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem scanY1Part03_read : slice proofBytes 7415 80 = scanY1Part03 := by
  rw [scanY1Part03Part0]
  all_goals rfl
attribute [local irreducible] scanY1Part00 scanY1Part01 scanY1Part02 scanY1Part03
theorem scanY1_canonical : canonical (slice proofBytes 7031 464) := by
  rw [slice_join proofBytes 7031 128 336]
  rw [slice_join proofBytes 7159 128 208]
  rw [slice_join proofBytes 7287 128 80]
  rw [scanY1Part00_read, scanY1Part01_read, scanY1Part02_read, scanY1Part03_read]
  apply HonestEncodingCanonical.append _ _ scanY1Part00_canonical
  apply HonestEncodingCanonical.append _ _ scanY1Part01_canonical
  apply HonestEncodingCanonical.append _ _ scanY1Part02_canonical
  exact scanY1Part03_canonical
#print axioms scanY1_canonical
end AspisRefine.Pinned
