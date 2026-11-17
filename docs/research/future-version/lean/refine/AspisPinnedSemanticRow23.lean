import AspisPinnedSegmentReads
import AspisHonestCompactRows
import AspisHonestEncodingCanonical
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option autoImplicit false
noncomputable section
namespace AspisRefine.Pinned
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft OraclePortFrozenOrder
open PinnedCertificates
attribute [local instance] Classical.propDecidable
open HonestCompactRows
def sem23Part00 : Bytes := ([281065939,1038226458,155000581,347419691,376078832,905070419,1302048125,1104947605,81984658,1233783880,1887516097,1843328433,347885038,1508258711,1119841231,1448165352,622698573,1743792875,1783389313,1343445944,502967852,738879729,226067666,1958563859,2011527774,339500996,1092066210,714420035,508459394,856152689,1898307690,1451835266] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem sem23Part00_canonical : canonical sem23Part00 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem sem23Part00_length : sem23Part00.length = 128 := by
  simp only [sem23Part00, List.flatMap_cons, List.flatMap_nil, List.length_append, ExactLeafFieldCodec.encodeM31_length, List.length_nil]
theorem sem23Part00Part0 : slice proofBytes 3800 128 = octets [211,185,192,16,26,20,226,61,5,31,61,9,43,52,181,20,240,129,106,22,83,71,242,53,125,173,155,77,149,41,220,65,146,252,226,4,72,12,138,73,193,53,129,112,177,245,222,109,238,77,188,20,151,51,230,89,207,107,191,66,232,63,81,86,77,160,29,37,235,42,240,103,129,92,76,106,184,91,19,80,44,174,250,29,241,104,10,44,210,132,121,13,19,80,189,116,94,122,229,119,196,95,60,20,162,155,23,65,67,47,149,42,130,121,78,30,113,218,7,51,106,224,37,113,130,63,137,86] := by
  rw [← slice_slice proofBytes 3120 1024 680 128 (by omega), segmentRead005]
  simp only [slice, segment005, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem sem23Part00_read : slice proofBytes 3800 128 = sem23Part00 := by
  rw [sem23Part00Part0]
  all_goals rfl
def sem23Part01 : Bytes := ([1582406777,1447690324,676115962,738034023,1628937757,1962844372,1393981810,90114938,189978100,1438193578,1500437091,253824650,1527048313,48564196,1353245781,195990926,1730706127,1258362912,174236668,2058405559,963354426,1750249497,719182030,1968069581,1536546151,1717682796,968422263,960742763,908816898,1296951679,1595709544,1299810956] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem sem23Part01_canonical : canonical sem23Part01 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem sem23Part01_length : sem23Part01.length = 128 := by
  simp only [sem23Part01, List.flatMap_cons, List.flatMap_nil, List.length_append, ExactLeafFieldCodec.encodeM31_length, List.length_nil]
theorem sem23Part01Part0 : slice proofBytes 3928 128 = octets [121,156,81,94,84,0,74,86,250,181,76,40,103,129,253,43,29,158,23,97,212,160,254,116,114,121,22,83,122,11,95,5,244,213,82,11,170,23,185,85,99,218,110,89,138,14,33,15,121,232,4,91,228,7,229,2,85,228,168,80,142,149,174,11,207,122,40,103,32,24,1,75,252,163,98,10,183,198,176,122,58,159,107,57,25,176,82,104,206,216,221,42,205,91,78,117,103,213,149,91,108,194,97,102,119,243,184,57,107,197,67,57,2,114,43,54,127,233,77,77,104,152,28,95,140,138,121,77] := by
  rw [← slice_slice proofBytes 3120 1024 808 128 (by omega), segmentRead005]
  simp only [slice, segment005, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem sem23Part01_read : slice proofBytes 3928 128 = sem23Part01 := by
  rw [sem23Part01Part0]
  all_goals rfl
def sem23Part02 : Bytes := ([2014389998,993665471,1029975205,1552372455,650010805,1891570783,729513524,589085214,692478663,1959114518,917365007,2051301737,191876073,800956473,668840595,1492293988,22535091,1120276969,691879677,1733381353,800880906,1821144691,1476396772,37387561,1996069350,1823071307,140318395,367979135,2073857376,875328952,1523836404,872259429] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem sem23Part02_canonical : canonical sem23Part02 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem sem23Part02_length : sem23Part02.length = 128 := by
  simp only [sem23Part02, List.flatMap_cons, List.flatMap_nil, List.length_append, ExactLeafFieldCodec.encodeM31_length, List.length_nil]
theorem sem23Part02Part0 : slice proofBytes 4056 88 = octets [238,38,17,120,191,33,58,59,165,44,100,61,231,82,135,92,181,96,190,38,95,20,191,112,52,126,123,43,30,186,28,35,199,98,70,41,22,183,197,116,15,225,173,54,105,97,68,122,233,203,111,11,57,160,189,47,147,178,221,39,100,153,242,88,179,219,87,1,233,17,198,66,253,62,61,41,233,76,81,103,10,121,188,47,115,118,140,108] := by
  rw [← slice_slice proofBytes 3120 1024 936 88 (by omega), segmentRead005]
  simp only [slice, segment005, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem sem23Part02Part1 : slice proofBytes 4144 40 = octets [228,6,0,88,41,125,58,2,230,153,249,118,75,220,169,108,187,22,93,8,127,234,238,21,96,141,156,123,184,117,44,52,244,229,211,90,101,159,253,51] := by
  rw [← slice_slice proofBytes 4144 1024 0 40 (by omega), segmentRead006]
  simp only [slice, segment006, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem sem23Part02_read : slice proofBytes 4056 128 = sem23Part02 := by
  rw [slice_join proofBytes 4056 88 40]
  rw [sem23Part02Part0, sem23Part02Part1]
  all_goals rfl
def sem23Part03 : Bytes := ([384746908,503430127,798651751,284500640,840763166,1953759860,692989517,1009369968,1657453346,1757239933,2114977654,1850681618,1038344182,1772039540,1194508725,2011848163] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem sem23Part03_canonical : canonical sem23Part03 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem sem23Part03_length : sem23Part03.length = 64 := by
  simp only [sem23Part03, List.flatMap_cons, List.flatMap_nil, List.length_append, ExactLeafFieldCodec.encodeM31_length, List.length_nil]
theorem sem23Part03Part0 : slice proofBytes 4184 64 = octets [156,197,238,22,239,187,1,30,103,117,154,47,160,34,245,16,30,7,29,50,116,2,116,116,77,46,78,41,112,195,41,60,34,187,202,98,125,90,189,104,118,255,15,126,18,41,79,110,246,223,227,61,116,45,159,105,181,193,50,71,227,93,234,119] := by
  rw [← slice_slice proofBytes 4144 1024 40 64 (by omega), segmentRead006]
  simp only [slice, segment006, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem sem23Part03_read : slice proofBytes 4184 64 = sem23Part03 := by
  rw [sem23Part03Part0]
  all_goals rfl
def sem23Physical : Bytes := sem23Part00 ++ sem23Part01 ++ sem23Part02 ++ sem23Part03 ++ []
theorem sem23Physical_length : sem23Physical.length = 448 := by
  simp only [sem23Physical, List.length_append, List.length_nil, sem23Part00_length, sem23Part01_length, sem23Part02_length, sem23Part03_length]
theorem sem23Physical_canonical : canonical sem23Physical := by
  unfold sem23Physical
  apply HonestEncodingCanonical.append _ _ sem23Part00_canonical
  apply HonestEncodingCanonical.append _ _ sem23Part01_canonical
  apply HonestEncodingCanonical.append _ _ sem23Part02_canonical
  apply HonestEncodingCanonical.append _ _ sem23Part03_canonical
  simp [canonical]
attribute [local irreducible] sem23Part00 sem23Part01 sem23Part02 sem23Part03
theorem sem23Physical_read : slice proofBytes 3800 448 = sem23Physical := by
  rw [slice_join proofBytes 3800 128 320]
  rw [slice_join proofBytes 3928 128 192]
  rw [slice_join proofBytes 4056 128 64]
  rw [sem23Part00_read, sem23Part01_read, sem23Part02_read, sem23Part03_read]
  simp only [sem23Physical, List.append_nil, List.append_assoc]
theorem sem23HeaderPart0 : slice proofBytes 3795 5 = octets [2,128,3,0,0] := by
  rw [← slice_slice proofBytes 3120 1024 675 5 (by omega), segmentRead005]
  simp only [slice, segment005, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem sem23Header_read : slice proofBytes 3795 5 = header 23 := by
  rw [sem23HeaderPart0]
  all_goals rfl
def sem23Logical : Bytes := header 23 ++ expand 28 sem23Physical
#print axioms sem23Physical_read
end AspisRefine.Pinned
