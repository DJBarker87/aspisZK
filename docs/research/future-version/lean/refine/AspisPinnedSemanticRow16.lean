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
def sem16Part00 : Bytes := ([1590618916,1579218560,355396973,907345019,988917877,1861063755,1276975763,1577331384,977505640,974207271,430207535,1622259496,591058704,521345766,216024108,438339675,1193906534,1072935093,832811202,1285307964,382080170,483885871,409553525,119154566,1919804718,552279878,1403377725,1902067212,472671189,1528316495,1905197980,477153731] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem sem16Part00_canonical : canonical sem16Part00 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem sem16Part00_length : sem16Part00.length = 128 := by
  simp only [sem16Part00, List.flatMap_cons, List.flatMap_nil, List.length_append, ExactLeafFieldCodec.encodeM31_length, List.length_nil]
theorem sem16Part00Part0 : slice proofBytes 629 128 = octets [36,235,206,94,128,246,32,94,109,237,46,21,123,252,20,54,117,176,241,58,75,148,237,110,147,26,29,76,184,42,4,94,104,141,67,58,39,57,17,58,47,114,164,25,40,183,177,96,16,215,58,35,230,26,19,31,44,68,224,12,91,136,32,26,102,145,41,71,181,176,243,63,194,176,163,49,60,62,156,76,170,20,198,22,47,131,215,28,117,74,105,24,134,39,26,7,46,229,109,114,70,31,235,32,61,216,165,83,12,62,95,113,213,99,44,28,79,66,24,91,156,3,143,113,195,201,112,28] := by
  rw [← slice_slice proofBytes 48 1024 581 128 (by omega), segmentRead002]
  simp only [slice, segment002, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem sem16Part00_read : slice proofBytes 629 128 = sem16Part00 := by
  rw [sem16Part00Part0]
  all_goals rfl
def sem16Part01 : Bytes := ([75920257,130849734,1151142087,376224061,49754650,733096831,1706547120,1468737940,781334293,592601227,2117143487,839508013,708810414,677265885,1849126611,1689000650,972581484,1238166564,442483686,2113109927,528828454,1752875914,1846403362,2092432981,3161644,1995329494,1363126954,1596073555,1681916170,1380871884,1696625811,524906478] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem sem16Part01_canonical : canonical sem16Part01 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem sem16Part01_length : sem16Part01.length = 128 := by
  simp only [sem16Part01, List.flatMap_cons, List.flatMap_nil, List.length_append, ExactLeafFieldCodec.encodeM31_length, List.length_nil]
theorem sem16Part01Part0 : slice proofBytes 757 128 = octets [129,115,134,4,198,155,204,7,199,8,157,68,61,185,108,22,26,50,247,2,127,43,178,43,176,215,183,101,148,41,139,87,21,55,146,46,139,96,82,35,191,11,49,126,45,224,9,50,174,150,63,42,221,65,94,40,211,110,55,110,202,26,172,100,108,106,248,57,36,236,204,73,230,195,95,26,167,127,243,125,38,72,133,31,138,195,122,104,34,225,13,110,85,254,183,124,44,62,48,0,214,79,238,118,170,170,63,81,83,38,34,95,10,1,64,100,204,110,78,82,147,116,32,101,238,111,73,31] := by
  rw [← slice_slice proofBytes 48 1024 709 128 (by omega), segmentRead002]
  simp only [slice, segment002, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem sem16Part01_read : slice proofBytes 757 128 = sem16Part01 := by
  rw [sem16Part01Part0]
  all_goals rfl
def sem16Part02 : Bytes := ([1101128229,709498862,125490548,209578281,1280388455,422352588,1148380158,703288104,1399727221,395294099,1340353252,1638169151,1852504597,800973757,789525879,659417789,703987096,1051080509,588392373,1413959181,1234872565,1956441685,1552811584,1786408319,1925651660,718679104,483473110,2079592519,479286461,514507044,161395747,1825026731] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem sem16Part02_canonical : canonical sem16Part02 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem sem16Part02_length : sem16Part02.length = 128 := by
  simp only [sem16Part02, List.flatMap_cons, List.flatMap_nil, List.length_append, ExactLeafFieldCodec.encodeM31_length, List.length_nil]
theorem sem16Part02Part0 : slice proofBytes 885 128 = octets [37,226,161,65,238,23,74,42,116,213,122,7,41,233,125,12,103,45,81,76,204,150,44,25,254,227,114,68,40,83,235,41,117,36,110,83,147,181,143,23,228,42,228,79,63,122,164,97,21,250,106,110,189,227,189,47,119,53,15,47,189,234,77,39,152,253,245,41,61,55,166,62,181,39,18,35,13,78,71,84,245,168,154,73,85,238,156,116,64,6,142,92,127,109,122,106,204,28,199,114,64,44,214,42,214,54,209,28,71,16,244,123,189,84,145,28,36,193,170,30,35,180,158,9,171,178,199,108] := by
  rw [← slice_slice proofBytes 48 1024 837 128 (by omega), segmentRead002]
  simp only [slice, segment002, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem sem16Part02_read : slice proofBytes 885 128 = sem16Part02 := by
  rw [sem16Part02Part0]
  all_goals rfl
def sem16Part03 : Bytes := ([1350588663,474295663,1595823627,1174030948,1387849572,376756593,1236411625,1413910481,2103669001,2040899728,830714437,1168884858,1072199687,47755270,1756636756,338743889] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem sem16Part03_canonical : canonical sem16Part03 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem sem16Part03_length : sem16Part03.length = 64 := by
  simp only [sem16Part03, List.flatMap_cons, List.flatMap_nil, List.length_append, ExactLeafFieldCodec.encodeM31_length, List.length_nil]
theorem sem16Part03Part0 : slice proofBytes 1013 59 = octets [247,88,128,80,111,45,69,28,11,86,30,95,100,74,250,69,100,231,184,82,113,217,116,22,233,36,178,73,209,143,70,84,9,113,99,125,144,168,165,121,69,178,131,49,122,196,171,69,7,120,232,63,6,176,216,2,84,38,180] := by
  rw [← slice_slice proofBytes 48 1024 965 59 (by omega), segmentRead002]
  simp only [slice, segment002, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem sem16Part03Part1 : slice proofBytes 1072 5 = octets [104,81,210,48,20] := by
  rw [← slice_slice proofBytes 1072 1024 0 5 (by omega), segmentRead003]
  simp only [slice, segment003, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem sem16Part03_read : slice proofBytes 1013 64 = sem16Part03 := by
  rw [slice_join proofBytes 1013 59 5]
  rw [sem16Part03Part0, sem16Part03Part1]
  all_goals rfl
def sem16Physical : Bytes := sem16Part00 ++ sem16Part01 ++ sem16Part02 ++ sem16Part03 ++ []
theorem sem16Physical_length : sem16Physical.length = 448 := by
  simp only [sem16Physical, List.length_append, List.length_nil, sem16Part00_length, sem16Part01_length, sem16Part02_length, sem16Part03_length]
theorem sem16Physical_canonical : canonical sem16Physical := by
  unfold sem16Physical
  apply HonestEncodingCanonical.append _ _ sem16Part00_canonical
  apply HonestEncodingCanonical.append _ _ sem16Part01_canonical
  apply HonestEncodingCanonical.append _ _ sem16Part02_canonical
  apply HonestEncodingCanonical.append _ _ sem16Part03_canonical
  simp [canonical]
attribute [local irreducible] sem16Part00 sem16Part01 sem16Part02 sem16Part03
theorem sem16Physical_read : slice proofBytes 629 448 = sem16Physical := by
  rw [slice_join proofBytes 629 128 320]
  rw [slice_join proofBytes 757 128 192]
  rw [slice_join proofBytes 885 128 64]
  rw [sem16Part00_read, sem16Part01_read, sem16Part02_read, sem16Part03_read]
  simp only [sem16Physical, List.append_nil, List.append_assoc]
theorem sem16HeaderPart0 : slice proofBytes 624 5 = octets [2,128,3,0,0] := by
  rw [← slice_slice proofBytes 48 1024 576 5 (by omega), segmentRead002]
  simp only [slice, segment002, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem sem16Header_read : slice proofBytes 624 5 = header 16 := by
  rw [sem16HeaderPart0]
  all_goals rfl
def sem16Logical : Bytes := header 16 ++ expand 28 sem16Physical
#print axioms sem16Physical_read
end AspisRefine.Pinned
