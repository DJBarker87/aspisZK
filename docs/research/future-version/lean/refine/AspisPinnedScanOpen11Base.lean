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
def scanOpen11BasePart00 : Bytes := ([1695471091,307793975,1757941454,298425506,343567622,45365836,665912382,843419000,1082690615,1335940933,2136770626,859999694,2072103317,1298110315,1903679007,758942315,279589149,1056044272,286879869,2109562501,1826262622,1779896681,1924706130,1381624216,1519598621,123773767,1192939350,165381761,488283393,990797268,1999389388,1713621767] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem scanOpen11BasePart00_canonical : canonical scanOpen11BasePart00 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem scanOpen11BasePart00Part0 : slice proofBytes 19207 128 = octets [243,213,14,101,55,144,88,18,206,14,200,104,162,156,201,17,6,109,122,20,76,58,180,2,62,4,177,39,120,141,69,50,55,140,136,64,69,215,160,79,66,136,92,127,206,141,66,51,149,201,129,123,107,151,95,77,31,214,119,113,107,138,60,45,29,49,170,16,240,244,241,62,125,112,25,17,133,94,189,125,94,142,218,108,105,17,23,106,82,175,184,114,152,233,89,82,29,60,147,90,71,163,96,7,86,207,26,71,129,134,219,9,1,157,26,29,212,93,14,59,204,66,44,119,7,203,35,102] := by
  rw [← slice_slice proofBytes 19015 1024 192 128 (by omega), segmentRead023]
  simp only [slice, segment023, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem scanOpen11BasePart00_read : slice proofBytes 19207 128 = scanOpen11BasePart00 := by
  rw [scanOpen11BasePart00Part0]
  all_goals rfl
def scanOpen11BasePart01 : Bytes := ([1215196068,651165340,1492360517,2066736046,1765387255,1147303110,1491155993,297225137,1707843327,545853461,269792098,870075018,592660747,1285545782,1675221239,447580154,1454813972,219639584,723821769,2056554728,2030436332,597038449,1302578103,1719134069,1894133480,55139246,1040742727,136123578,1562403868,747454328,2037379575,1149629073] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem scanOpen11BasePart01_canonical : canonical scanOpen11BasePart01 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem scanOpen11BasePart01Part0 : slice proofBytes 19335 128 = octets [164,107,110,72,156,254,207,38,69,157,243,88,174,227,47,123,247,171,57,105,198,116,98,68,25,60,225,88,177,75,183,17,255,158,203,101,21,16,137,32,98,179,20,16,138,74,220,51,11,73,83,35,54,223,159,76,247,216,217,99,250,135,173,26,20,179,182,86,32,111,23,13,201,164,36,43,232,136,148,122,236,255,5,121,113,21,150,35,183,195,163,77,117,231,119,102,232,46,230,112,174,91,73,3,71,121,8,62,186,20,29,8,28,100,32,93,120,63,141,44,247,241,111,121,145,242,133,68] := by
  rw [← slice_slice proofBytes 19015 1024 320 128 (by omega), segmentRead023]
  simp only [slice, segment023, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem scanOpen11BasePart01_read : slice proofBytes 19335 128 = scanOpen11BasePart01 := by
  rw [scanOpen11BasePart01Part0]
  all_goals rfl
def scanOpen11BasePart02 : Bytes := ([217286019,41319367,1605481909,1409772144,873012449,4969673,691985321,704621444,1120380317,857557285,1914368270,1687546217,2119459358,2067647978,1302912064,846092866,1244021853,311004011,1550542046,1929459757,312586779,159880611,201273111,404418621,950302395,103846119,1483882925,1699448269,768259581,1923189999,1108569047,2062587598] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem scanOpen11BasePart02_canonical : canonical scanOpen11BasePart02 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem scanOpen11BasePart02Part0 : slice proofBytes 19463 128 = octets [131,133,243,12,199,123,118,2,181,181,177,95,112,106,7,84,225,28,9,52,201,212,75,0,169,219,62,41,132,171,255,41,157,165,199,66,37,73,29,51,14,241,26,114,105,233,149,100,30,98,84,126,234,205,61,123,64,220,168,77,66,90,110,50,93,68,38,74,107,139,137,18,222,100,107,92,45,56,1,115,27,178,161,18,163,149,135,9,23,47,255,11,61,240,26,24,187,118,164,56,231,144,48,6,173,65,114,88,205,133,75,101,253,181,202,45,239,140,161,114,215,107,19,66,206,150,240,122] := by
  rw [← slice_slice proofBytes 19015 1024 448 128 (by omega), segmentRead023]
  simp only [slice, segment023, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem scanOpen11BasePart02_read : slice proofBytes 19463 128 = scanOpen11BasePart02 := by
  rw [scanOpen11BasePart02Part0]
  all_goals rfl
def scanOpen11BasePart03 : Bytes := ([302160746,1798277829,1864300,56753446,1922216327,1283486059,1748892463,563064536,1704917587,1944865004,1865734898,1284398442,169733586,408817408,1824955129,1024079105,1080661352,1150349853,2014567534,2018929085,1504912113,881536370,2055303202,797301946,1264920761,2118187251,1871395864,661219061,287192600,864210136,717092378,1895887918] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem scanOpen11BasePart03_canonical : canonical scanOpen11BasePart03 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem scanOpen11BasePart03Part0 : slice proofBytes 19591 128 = octets [106,155,2,18,197,138,47,107,108,114,28,0,38,253,97,3,135,177,146,114,107,113,128,76,47,251,61,104,216,174,143,33,83,250,158,101,236,72,236,115,242,218,52,111,106,93,142,76,210,237,29,10,0,15,94,24,249,154,198,108,1,53,10,61,104,149,105,64,29,242,144,68,110,220,19,120,189,105,86,120,241,34,179,89,114,45,139,52,34,112,129,122,186,220,133,47,185,40,101,75,243,248,64,126,24,60,139,111,245,102,105,39,24,54,30,17,216,204,130,51,26,246,189,42,46,244,0,113] := by
  rw [← slice_slice proofBytes 19015 1024 576 128 (by omega), segmentRead023]
  simp only [slice, segment023, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem scanOpen11BasePart03_read : slice proofBytes 19591 128 = scanOpen11BasePart03 := by
  rw [scanOpen11BasePart03Part0]
  all_goals rfl
def scanOpen11BasePart04 : Bytes := ([268093878,475270519,564270804,1432810087,1101362855,1349754458,1859875488,978115330,250516952,1249886960,2058593555,1130665343,1550657105,797551058,724770614,1607804148,200909051,1320764799,1082332203,438156014,1436042106,1049639648,1458641489,1516813744] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem scanOpen11BasePart04_canonical : canonical scanOpen11BasePart04 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem scanOpen11BasePart04Part0 : slice proofBytes 19719 96 = octets [182,201,250,15,119,13,84,28,212,22,162,33,103,242,102,85,167,118,165,65,90,158,115,80,160,114,219,110,2,219,76,58,216,149,238,14,240,194,127,74,19,165,179,122,127,149,100,67,81,38,109,92,210,169,137,47,54,31,51,43,244,36,213,95,251,160,249,11,127,69,185,78,43,20,131,64,238,186,29,26,122,67,152,85,224,58,144,62,81,26,241,86,176,189,104,90] := by
  rw [← slice_slice proofBytes 19015 1024 704 96 (by omega), segmentRead023]
  simp only [slice, segment023, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem scanOpen11BasePart04_read : slice proofBytes 19719 96 = scanOpen11BasePart04 := by
  rw [scanOpen11BasePart04Part0]
  all_goals rfl
attribute [local irreducible] scanOpen11BasePart00 scanOpen11BasePart01 scanOpen11BasePart02 scanOpen11BasePart03 scanOpen11BasePart04
theorem scanOpen11Base_canonical : canonical (slice proofBytes 19207 608) := by
  rw [slice_join proofBytes 19207 128 480]
  rw [slice_join proofBytes 19335 128 352]
  rw [slice_join proofBytes 19463 128 224]
  rw [slice_join proofBytes 19591 128 96]
  rw [scanOpen11BasePart00_read, scanOpen11BasePart01_read, scanOpen11BasePart02_read, scanOpen11BasePart03_read, scanOpen11BasePart04_read]
  apply HonestEncodingCanonical.append _ _ scanOpen11BasePart00_canonical
  apply HonestEncodingCanonical.append _ _ scanOpen11BasePart01_canonical
  apply HonestEncodingCanonical.append _ _ scanOpen11BasePart02_canonical
  apply HonestEncodingCanonical.append _ _ scanOpen11BasePart03_canonical
  exact scanOpen11BasePart04_canonical
#print axioms scanOpen11Base_canonical
end AspisRefine.Pinned
