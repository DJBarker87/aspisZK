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
def scanOpen14BasePart00 : Bytes := ([766769640,1539537703,231448878,1965082146,1234368218,1379108539,1677187402,1433358045,1936895081,1350639333,988058474,1381919621,1335353011,408572206,1147832507,1185113185,188177897,1211933374,756601024,1336766301,1998309579,1432244077,1389819571,1974515023,659652163,724955851,253152731,330726297,1439188493,1063255676,185610229,1938099589] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem scanOpen14BasePart00_canonical : canonical scanOpen14BasePart00 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem scanOpen14BasePart00Part0 : slice proofBytes 21703 128 = octets [232,249,179,45,39,123,195,91,46,161,203,13,34,198,32,117,218,246,146,73,187,134,51,82,74,217,247,99,221,78,111,85,105,172,114,115,229,30,129,80,106,147,228,58,133,107,94,82,179,222,151,79,46,81,90,24,187,136,106,68,97,100,163,70,233,93,55,11,190,162,60,72,192,208,24,45,93,111,173,79,203,200,27,119,109,79,94,85,179,246,214,82,79,181,176,117,67,126,81,39,203,242,53,43,219,205,22,15,153,123,182,19,13,70,200,85,124,254,95,63,245,47,16,11,133,13,133,115] := by
  rw [← slice_slice proofBytes 21063 1024 640 128 (by omega), segmentRead025]
  simp only [slice, segment025, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem scanOpen14BasePart00_read : slice proofBytes 21703 128 = scanOpen14BasePart00 := by
  rw [scanOpen14BasePart00Part0]
  all_goals rfl
def scanOpen14BasePart01 : Bytes := ([1310870477,954900662,1830956565,229506737,1157119261,2007865262,1598755170,2112560721,1128435864,17947440,1098469957,607284008,596931269,1653059543,393088469,1250775898,1505341084,1873630526,710966598,344980555,1430304122,157876263,997892756,936643111,921169893,873500101,1782090420,444112690,646400693,844731006,1982011199,357255843] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem scanOpen14BasePart01_canonical : canonical scanOpen14BasePart01 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem scanOpen14BasePart01Part0 : slice proofBytes 21831 128 = octets [205,75,34,78,182,160,234,56,21,46,34,109,177,254,173,13,29,61,248,68,174,151,173,119,98,17,75,95,81,30,235,125,152,144,66,67,48,219,17,1,69,82,121,65,40,107,50,36,197,114,148,35,215,175,135,98,213,13,110,23,90,83,141,74,156,174,185,89,62,85,173,111,70,125,96,42,75,252,143,20,122,181,64,85,39,0,105,9,148,162,122,59,39,10,212,55,229,239,231,54,197,141,16,52,180,138,56,106,50,159,120,26,181,74,135,38,126,146,89,50,63,23,35,118,163,74,75,21] := by
  rw [← slice_slice proofBytes 21063 1024 768 128 (by omega), segmentRead025]
  simp only [slice, segment025, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem scanOpen14BasePart01_read : slice proofBytes 21831 128 = scanOpen14BasePart01 := by
  rw [scanOpen14BasePart01Part0]
  all_goals rfl
def scanOpen14BasePart02 : Bytes := ([1567225870,1835758788,2121000067,518207139,2090283408,1842738905,2040583689,1173422486,127629591,538473353,302997978,1912038115,460695506,2116473407,1628777929,1690879328,770293744,557107484,956120260,747905896,1973616432,955318940,409054939,220474254,1291879999,751219431,673822466,1975882221,86342706,1583450020,988303849,2088276313] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem scanOpen14BasePart02_canonical : canonical scanOpen14BasePart02 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem scanOpen14BasePart02Part0 : slice proofBytes 21959 128 = octets [14,248,105,93,196,116,107,109,131,228,107,126,163,54,227,30,144,49,151,124,217,246,213,109,9,214,160,121,150,1,241,69,23,121,155,7,137,115,24,32,218,97,15,18,227,98,247,113,210,167,117,27,63,210,38,126,201,45,21,97,96,197,200,100,240,191,233,45,28,201,52,33,196,60,253,56,104,35,148,44,48,255,162,117,156,2,241,56,219,174,97,24,142,43,36,13,63,134,0,77,231,178,198,44,2,183,41,40,237,145,197,117,50,124,37,5,164,135,97,94,233,81,232,58,89,145,120,124] := by
  rw [← slice_slice proofBytes 21063 1024 896 128 (by omega), segmentRead025]
  simp only [slice, segment025, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem scanOpen14BasePart02_read : slice proofBytes 21959 128 = scanOpen14BasePart02 := by
  rw [scanOpen14BasePart02Part0]
  all_goals rfl
def scanOpen14BasePart03 : Bytes := ([363663504,1278301890,1452092624,1055927601,2103843757,1095011701,1629442476,1687530735,1515863506,1183353521,202568075,1416269817,1536971079,137979718,783391535,339080009,833728871,1782520021,248644407,632849087,1511565977,1609901445,1717746555,2054666899,63446053,1143056492,80253280,1191020285,1821568540,156604305,455237382,1309963418] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem scanOpen14BasePart03_canonical : canonical scanOpen14BasePart03 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem scanOpen14BasePart03Part0 : slice proofBytes 22087 128 = octets [144,16,173,21,194,86,49,76,208,44,141,86,49,45,240,62,173,27,102,125,117,141,68,65,172,81,31,97,239,172,149,100,210,61,90,90,177,138,136,70,139,241,18,12,249,143,106,84,71,81,156,91,70,103,57,8,47,155,177,46,73,243,53,20,103,177,177,49,213,24,63,106,55,3,210,14,191,130,184,37,153,170,24,90,133,37,245,95,123,187,98,102,147,186,119,122,37,28,200,3,108,168,33,68,96,145,200,4,253,134,253,70,28,238,146,108,145,151,85,9,6,95,34,27,154,116,20,78] := by
  rw [← slice_slice proofBytes 22087 1024 0 128 (by omega), segmentRead026]
  simp only [slice, segment026, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem scanOpen14BasePart03_read : slice proofBytes 22087 128 = scanOpen14BasePart03 := by
  rw [scanOpen14BasePart03Part0]
  all_goals rfl
def scanOpen14BasePart04 : Bytes := ([131562802,193700430,1563509017,563140326,1927645836,164988249,848280261,755122961,1163670079,1506828888,569559494,172032925,331481330,1148859940,718054579,1395347343,1707823838,1250851960,62528951,950708175,1572340501,2007569991,873191737,1612902440] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem scanOpen14BasePart04_canonical : canonical scanOpen14BasePart04 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem scanOpen14BasePart04Part0 : slice proofBytes 22215 96 = octets [50,125,215,7,78,162,139,11,25,65,49,93,230,214,144,33,140,138,229,114,89,133,213,9,197,186,143,50,17,67,2,45,63,50,92,69,88,98,208,89,198,201,242,33,157,3,65,10,242,0,194,19,36,54,122,68,179,164,204,42,143,79,43,83,222,82,203,101,120,124,142,74,183,29,186,3,207,167,170,56,21,3,184,93,71,22,169,119,57,217,11,52,40,240,34,96] := by
  rw [← slice_slice proofBytes 22087 1024 128 96 (by omega), segmentRead026]
  simp only [slice, segment026, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem scanOpen14BasePart04_read : slice proofBytes 22215 96 = scanOpen14BasePart04 := by
  rw [scanOpen14BasePart04Part0]
  all_goals rfl
attribute [local irreducible] scanOpen14BasePart00 scanOpen14BasePart01 scanOpen14BasePart02 scanOpen14BasePart03 scanOpen14BasePart04
theorem scanOpen14Base_canonical : canonical (slice proofBytes 21703 608) := by
  rw [slice_join proofBytes 21703 128 480]
  rw [slice_join proofBytes 21831 128 352]
  rw [slice_join proofBytes 21959 128 224]
  rw [slice_join proofBytes 22087 128 96]
  rw [scanOpen14BasePart00_read, scanOpen14BasePart01_read, scanOpen14BasePart02_read, scanOpen14BasePart03_read, scanOpen14BasePart04_read]
  apply HonestEncodingCanonical.append _ _ scanOpen14BasePart00_canonical
  apply HonestEncodingCanonical.append _ _ scanOpen14BasePart01_canonical
  apply HonestEncodingCanonical.append _ _ scanOpen14BasePart02_canonical
  apply HonestEncodingCanonical.append _ _ scanOpen14BasePart03_canonical
  exact scanOpen14BasePart04_canonical
#print axioms scanOpen14Base_canonical
end AspisRefine.Pinned
