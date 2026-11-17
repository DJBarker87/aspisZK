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
def scanOpen06BasePart00 : Bytes := ([1690425114,282013087,1454892163,1909638544,1412124745,1564399371,2060912882,84558139,461088031,2025578318,534876177,2120681201,28788884,1330960133,1283344919,1256739843,1430608744,196570222,612498432,1442578011,26802298,1716960273,729514705,1653094023,1213773082,2140427237,276066092,463799986,1273885595,1069291301,673806352,948273933] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem scanOpen06BasePart00_canonical : canonical scanOpen06BasePart00 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem scanOpen06BasePart00Part0 : slice proofBytes 15047 128 = octets [26,215,193,100,159,45,207,16,131,228,183,86,144,197,210,113,73,80,43,84,11,215,62,93,242,8,215,122,59,65,10,5,31,165,123,27,78,223,187,120,17,144,225,31,241,6,103,126,148,72,183,1,5,215,84,79,23,74,126,76,3,84,232,74,104,91,69,85,110,108,183,11,0,252,129,36,91,254,251,85,122,248,152,1,17,188,86,102,209,130,123,43,135,54,136,98,26,181,88,72,229,83,148,127,44,111,116,16,178,6,165,27,155,243,237,75,37,23,188,63,16,120,41,40,13,131,133,56] := by
  rw [← slice_slice proofBytes 14384 1024 663 128 (by omega), segmentRead016]
  simp only [slice, segment016, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem scanOpen06BasePart00_read : slice proofBytes 15047 128 = scanOpen06BasePart00 := by
  rw [scanOpen06BasePart00Part0]
  all_goals rfl
def scanOpen06BasePart01 : Bytes := ([1783037129,1508193421,299055347,1984543205,1844022734,2079981957,2057403693,1715622463,1221002383,1235211450,1255326606,1075181556,1547692560,18622866,2046787351,1485302326,1760040689,1426267488,453987246,326909168,1255593683,25145271,510618182,1835771751,239528923,2027559923,200181794,356803571,1525095911,1244525096,1051046463,1977881264] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem scanOpen06BasePart01_canonical : canonical scanOpen06BasePart01 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem scanOpen06BasePart01Part0 : slice proofBytes 15175 128 = octets [201,252,70,106,141,52,229,89,243,56,211,17,229,185,73,118,206,141,233,109,133,1,250,123,45,125,161,122,63,82,66,102,143,4,199,72,186,212,159,73,142,195,210,74,244,247,21,64,16,234,63,92,146,41,28,1,23,127,255,121,54,234,135,88,241,22,232,104,96,29,3,85,174,75,15,27,240,60,124,19,211,214,214,74,183,175,127,1,70,106,111,30,103,167,107,109,219,235,70,14,243,27,218,120,34,136,238,11,243,99,68,21,231,29,231,90,40,242,45,74,63,178,165,62,176,18,228,117] := by
  rw [← slice_slice proofBytes 14384 1024 791 128 (by omega), segmentRead016]
  simp only [slice, segment016, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem scanOpen06BasePart01_read : slice proofBytes 15175 128 = scanOpen06BasePart01 := by
  rw [scanOpen06BasePart01Part0]
  all_goals rfl
def scanOpen06BasePart02 : Bytes := ([2044906536,1473507621,949599329,2075683816,1872973501,1119794229,1403893473,1145142386,629560428,1151269383,464405267,352384471,140339990,617844194,816649860,1439027477,700535541,260537976,762900116,2129897722,615790418,497679290,398998710,387277005,1791103089,1411607353,1082537594,729120529,860074606,941230283,767899371,1437401096] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem scanOpen06BasePart02_canonical : canonical scanOpen06BasePart02 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem scanOpen06BasePart02Part0 : slice proofBytes 15303 105 = octets [40,204,226,121,37,241,211,87,97,188,153,56,232,107,184,123,189,78,163,111,53,180,190,66,225,182,173,83,114,124,65,68,108,84,134,37,7,250,158,68,19,67,174,27,215,245,0,21,22,107,93,8,226,141,211,36,132,22,173,48,21,209,197,85,245,82,193,41,120,126,135,15,148,238,120,45,250,168,243,126,82,55,180,36,186,251,169,29,182,60,200,23,205,96,21,23,113,16,194,106,57,107,35,84,122] := by
  rw [← slice_slice proofBytes 14384 1024 919 105 (by omega), segmentRead016]
  simp only [slice, segment016, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem scanOpen06BasePart02Part1 : slice proofBytes 15408 23 = octets [54,134,64,17,127,117,43,110,178,67,51,203,8,26,56,235,54,197,45,8,0,173,85] := by
  rw [← slice_slice proofBytes 15408 1024 0 23 (by omega), segmentRead017]
  simp only [slice, segment017, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem scanOpen06BasePart02_read : slice proofBytes 15303 128 = scanOpen06BasePart02 := by
  rw [slice_join proofBytes 15303 105 23]
  rw [scanOpen06BasePart02Part0, scanOpen06BasePart02Part1]
  all_goals rfl
def scanOpen06BasePart03 : Bytes := ([1657569411,1940135028,1620905389,1548819859,631189841,1772912881,419177404,592903509,1935025884,1909381850,1507211762,209374642,2119019832,1520892985,1676957678,520042732,828612031,2147413781,525877881,1368234179,6486385,852091410,1672208841,1126595713,1424880966,380802174,1316807441,209011315,2067866848,851539959,1809327409,1535367355] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem scanOpen06BasePart03_canonical : canonical scanOpen06BasePart03 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem scanOpen06BasePart03Part0 : slice proofBytes 15431 128 = octets [131,128,204,98,116,28,164,115,173,13,157,96,147,29,81,92,81,49,159,37,241,128,172,105,188,35,252,24,85,253,86,35,220,38,86,115,218,218,206,113,242,57,214,89,178,205,122,12,56,173,77,126,57,252,166,90,238,87,244,99,236,56,255,30,191,157,99,49,21,239,254,127,121,66,88,31,195,152,141,81,113,249,98,0,18,226,201,50,201,225,171,99,129,124,38,67,70,245,237,84,126,148,178,22,17,227,124,78,115,66,117,12,224,36,65,123,247,119,193,50,49,37,216,107,187,216,131,91] := by
  rw [← slice_slice proofBytes 15408 1024 23 128 (by omega), segmentRead017]
  simp only [slice, segment017, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem scanOpen06BasePart03_read : slice proofBytes 15431 128 = scanOpen06BasePart03 := by
  rw [scanOpen06BasePart03Part0]
  all_goals rfl
def scanOpen06BasePart04 : Bytes := ([108774779,1965366767,457295082,1227742854,1055980119,1880830128,124847968,1413317110,249794280,796374542,1290820251,832074749,1606926843,1657025782,2112900239,1556604818,1432831947,970633057,670654912,883385373,1464153472,383626146,2130021383,82582235] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem scanOpen06BasePart04_canonical : canonical scanOpen06BasePart04 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem scanOpen06BasePart04Part0 : slice proofBytes 15559 96 = octets [123,197,123,6,239,29,37,117,234,196,65,27,134,222,45,73,87,250,240,62,176,48,27,112,96,7,113,7,246,129,61,84,232,142,227,14,14,182,119,47,155,90,240,76,253,115,152,49,251,193,199,95,246,52,196,98,143,76,240,125,146,231,199,92,203,71,103,85,97,175,218,57,192,97,249,39,29,100,167,52,128,53,69,87,162,171,221,22,7,140,245,126,219,26,236,4] := by
  rw [← slice_slice proofBytes 15408 1024 151 96 (by omega), segmentRead017]
  simp only [slice, segment017, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem scanOpen06BasePart04_read : slice proofBytes 15559 96 = scanOpen06BasePart04 := by
  rw [scanOpen06BasePart04Part0]
  all_goals rfl
attribute [local irreducible] scanOpen06BasePart00 scanOpen06BasePart01 scanOpen06BasePart02 scanOpen06BasePart03 scanOpen06BasePart04
theorem scanOpen06Base_canonical : canonical (slice proofBytes 15047 608) := by
  rw [slice_join proofBytes 15047 128 480]
  rw [slice_join proofBytes 15175 128 352]
  rw [slice_join proofBytes 15303 128 224]
  rw [slice_join proofBytes 15431 128 96]
  rw [scanOpen06BasePart00_read, scanOpen06BasePart01_read, scanOpen06BasePart02_read, scanOpen06BasePart03_read, scanOpen06BasePart04_read]
  apply HonestEncodingCanonical.append _ _ scanOpen06BasePart00_canonical
  apply HonestEncodingCanonical.append _ _ scanOpen06BasePart01_canonical
  apply HonestEncodingCanonical.append _ _ scanOpen06BasePart02_canonical
  apply HonestEncodingCanonical.append _ _ scanOpen06BasePart03_canonical
  exact scanOpen06BasePart04_canonical
#print axioms scanOpen06Base_canonical
end AspisRefine.Pinned
