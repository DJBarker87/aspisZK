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
def scanOpen21BasePart00 : Bytes := ([119462292,1689837976,926909307,433707374,514253979,1615586636,1408804708,1150818946,1816448493,672089433,904775167,121934865,612167349,111589248,372806464,139734823,1304129286,1331227780,186778017,926720675,110835114,216698067,1377355777,2071700466,1355377137,912927897,718499758,1588869328,1221076202,1284906481,1990371621,1043310599] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem scanOpen21BasePart00_canonical : canonical scanOpen21BasePart00 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem scanOpen21BasePart00Part0 : slice proofBytes 27527 128 = octets [148,217,30,7,152,225,184,100,123,131,63,55,110,217,217,25,155,228,166,30,76,229,75,96,100,167,248,83,130,26,152,68,237,205,68,108,89,69,15,40,255,197,237,53,17,148,68,7,181,238,124,36,128,183,166,6,64,147,56,22,39,47,84,8,6,111,187,77,132,236,88,79,161,1,34,11,163,162,60,55,170,53,155,6,211,140,234,12,1,200,24,82,242,163,123,123,241,105,201,80,153,44,106,54,174,111,211,42,208,56,180,94,234,36,200,72,241,29,150,76,37,169,162,118,7,168,47,62] := by
  rw [← slice_slice proofBytes 27207 1024 320 128 (by omega), segmentRead031]
  simp only [slice, segment031, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem scanOpen21BasePart00_read : slice proofBytes 27527 128 = scanOpen21BasePart00 := by
  rw [scanOpen21BasePart00Part0]
  all_goals rfl
def scanOpen21BasePart01 : Bytes := ([1833533072,590863762,1463879087,467593208,1318713588,627227263,732551038,330154661,1034265650,251221085,1920115582,1050851344,884315497,528197834,1318576216,2126572377,383462838,53881010,824510961,392589789,2083357532,1270042741,326874178,1901634852,1546007900,227600622,1970856552,1970194433,1357848114,1926640976,1583347689,2106655796] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem scanOpen21BasePart01_canonical : canonical scanOpen21BasePart01 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem scanOpen21BasePart01Part0 : slice proofBytes 27655 128 = octets [144,126,73,109,146,221,55,35,175,5,65,87,248,231,222,27,244,248,153,78,127,186,98,37,126,215,169,43,165,194,173,19,50,164,165,61,93,84,249,14,126,163,114,114,16,184,162,62,105,149,181,52,202,168,123,31,88,224,151,78,89,235,192,126,182,45,219,22,178,40,54,3,241,9,37,49,221,113,102,23,92,131,45,124,117,80,179,75,66,180,123,19,36,165,88,113,92,53,38,92,238,232,144,13,104,226,120,117,1,200,110,117,50,30,239,80,80,53,214,114,233,247,95,94,52,4,145,125] := by
  rw [← slice_slice proofBytes 27207 1024 448 128 (by omega), segmentRead031]
  simp only [slice, segment031, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem scanOpen21BasePart01_read : slice proofBytes 27655 128 = scanOpen21BasePart01 := by
  rw [scanOpen21BasePart01Part0]
  all_goals rfl
def scanOpen21BasePart02 : Bytes := ([622267602,1185240162,1768153676,1468439146,1875994374,1924619802,144439701,1739165300,1981061042,1013587864,1358054119,573109361,1116783459,1713229657,566460457,98907975,1620297879,79428992,594045972,1408220671,1662021864,924402148,93916805,1690641487,1830129955,920063455,285946297,446871804,1217976390,1318958233,865757702,1637988655] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem scanOpen21BasePart02_canonical : canonical scanOpen21BasePart02 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem scanOpen21BasePart02Part0 : slice proofBytes 27783 128 = octets [210,12,23,37,98,84,165,70,76,226,99,105,106,154,134,87,6,103,209,111,26,94,183,114,149,249,155,8,116,142,169,103,178,151,20,118,152,31,106,60,231,66,242,80,113,244,40,34,99,195,144,66,89,207,29,102,41,128,195,33,71,55,229,5,151,200,147,96,128,253,187,4,20,108,104,35,255,189,239,83,232,112,16,99,228,65,25,55,133,14,153,5,79,36,197,100,35,145,21,109,223,13,215,54,185,49,11,17,252,184,162,26,70,216,152,72,153,180,157,78,6,106,154,51,47,185,161,97] := by
  rw [← slice_slice proofBytes 27207 1024 576 128 (by omega), segmentRead031]
  simp only [slice, segment031, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem scanOpen21BasePart02_read : slice proofBytes 27783 128 = scanOpen21BasePart02 := by
  rw [scanOpen21BasePart02Part0]
  all_goals rfl
def scanOpen21BasePart03 : Bytes := ([1216523725,77671947,344906223,1462895421,162264694,1668275047,2076955474,1772503303,2125003156,87636852,1950288932,1871363204,1490283032,1100180139,322087540,1485950264,831071300,90650001,408387719,1740480024,1478895671,592397010,1929876004,2088493171,785632856,1898046048,381043500,2017725290,839931838,1703173667,962294262,2011903590] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem scanOpen21BasePart03_canonical : canonical scanOpen21BasePart03 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem scanOpen21BasePart03Part0 : slice proofBytes 27911 128 = octets [205,173,130,72,11,46,161,4,239,217,142,20,61,3,50,87,118,246,171,9,103,219,111,99,82,211,203,123,7,65,166,105,148,249,168,126,116,59,57,5,36,12,63,116,132,188,138,111,24,234,211,88,171,106,147,65,116,170,50,19,56,205,145,88,68,36,137,49,145,53,103,5,135,128,87,24,24,158,189,103,55,40,38,88,210,66,79,35,36,146,7,115,115,224,123,124,88,206,211,46,96,226,33,113,44,67,182,22,106,11,68,120,190,87,16,50,35,94,132,101,246,113,91,57,102,54,235,119] := by
  rw [← slice_slice proofBytes 27207 1024 704 128 (by omega), segmentRead031]
  simp only [slice, segment031, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem scanOpen21BasePart03_read : slice proofBytes 27911 128 = scanOpen21BasePart03 := by
  rw [scanOpen21BasePart03Part0]
  all_goals rfl
def scanOpen21BasePart04 : Bytes := ([670297840,335072181,1305470286,1624022777,896687813,2033228576,498806847,1930322846,2112539989,468919701,1939738141,566591058,2138167432,1557144077,1420713557,22998917,626628549,189324724,690646333,302055054,1310127156,187016595,663597027,669534428] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem scanOpen21BasePart04_canonical : canonical scanOpen21BasePart04 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem scanOpen21BasePart04Part0 : slice proofBytes 28039 96 = octets [240,238,243,39,181,203,248,19,78,229,207,77,249,158,204,96,197,94,114,53,32,155,48,121,63,48,187,29,158,99,14,115,85,205,234,125,149,37,243,27,29,14,158,115,82,126,197,33,136,216,113,127,13,34,208,92,85,94,174,84,133,239,94,1,197,151,89,37,180,221,72,11,61,109,42,41,142,254,0,18,52,244,22,78,147,165,37,11,227,175,141,39,220,72,232,39] := by
  rw [← slice_slice proofBytes 27207 1024 832 96 (by omega), segmentRead031]
  simp only [slice, segment031, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem scanOpen21BasePart04_read : slice proofBytes 28039 96 = scanOpen21BasePart04 := by
  rw [scanOpen21BasePart04Part0]
  all_goals rfl
attribute [local irreducible] scanOpen21BasePart00 scanOpen21BasePart01 scanOpen21BasePart02 scanOpen21BasePart03 scanOpen21BasePart04
theorem scanOpen21Base_canonical : canonical (slice proofBytes 27527 608) := by
  rw [slice_join proofBytes 27527 128 480]
  rw [slice_join proofBytes 27655 128 352]
  rw [slice_join proofBytes 27783 128 224]
  rw [slice_join proofBytes 27911 128 96]
  rw [scanOpen21BasePart00_read, scanOpen21BasePart01_read, scanOpen21BasePart02_read, scanOpen21BasePart03_read, scanOpen21BasePart04_read]
  apply HonestEncodingCanonical.append _ _ scanOpen21BasePart00_canonical
  apply HonestEncodingCanonical.append _ _ scanOpen21BasePart01_canonical
  apply HonestEncodingCanonical.append _ _ scanOpen21BasePart02_canonical
  apply HonestEncodingCanonical.append _ _ scanOpen21BasePart03_canonical
  exact scanOpen21BasePart04_canonical
#print axioms scanOpen21Base_canonical
end AspisRefine.Pinned
