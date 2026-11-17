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
def sem20Part00 : Bytes := ([1150129705,422688344,1435606827,1731073319,1516049228,1509964646,762684979,996440379,836365668,1861677382,1391553093,1966579410,362503172,928870141,1845170521,1851037312,190589753,2026444312,1976160791,1008945614,1792388858,1863478345,1463401935,766415679,679641430,1074864733,993485513,371890261,182301325,2000829149,197512126,181689095] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem sem20Part00_canonical : canonical sem20Part00 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem sem20Part00_length : sem20Part00.length = 128 := by
  simp only [sem20Part00, List.flatMap_cons, List.flatMap_nil, List.length_append, ExactLeafFieldCodec.encodeM31_length, List.length_nil]
theorem sem20Part00Part0 : slice proofBytes 2441 128 = octets [41,150,141,68,88,182,49,25,43,159,145,85,39,21,46,103,76,19,93,90,102,59,0,90,51,166,117,45,59,121,100,59,100,237,217,49,70,241,246,110,69,106,241,82,210,158,55,117,4,92,155,21,253,110,93,55,89,17,251,109,128,150,84,110,57,43,92,11,24,22,201,120,23,210,201,117,206,73,35,60,250,174,213,106,73,108,18,111,207,189,57,87,63,147,174,45,86,129,130,40,93,34,17,64,201,98,55,59,85,152,42,22,141,178,221,10,221,58,66,119,190,203,197,11,7,91,212,10] := by
  rw [← slice_slice proofBytes 2096 1024 345 128 (by omega), segmentRead004]
  simp only [slice, segment004, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem sem20Part00_read : slice proofBytes 2441 128 = sem20Part00 := by
  rw [sem20Part00Part0]
  all_goals rfl
def sem20Part01 : Bytes := ([770404432,869635242,718870198,1272507825,1551838769,1565535422,1338886154,1662701808,1236830234,1108532344,1957168732,492556191,898647770,154163641,1941488179,2108153866,512857307,49993290,1105560529,1059292775,629577782,1011650797,1486958273,302434385,1632174621,56965432,1421684511,2032552766,366626260,292360600,1551052594,264315538] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem sem20Part01_canonical : canonical sem20Part01 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem sem20Part01_length : sem20Part01.length = 128 := by
  simp only [sem20Part01, List.flatMap_cons, List.flatMap_nil, List.length_append, ExactLeafFieldCodec.encodeM31_length, List.length_nil]
theorem sem20Part01Part0 : slice proofBytes 2569 128 = octets [80,112,235,45,170,148,213,51,182,22,217,42,177,237,216,75,49,46,127,92,190,44,80,93,10,200,205,79,240,208,26,99,26,136,184,73,120,220,18,66,92,6,168,116,159,207,91,29,218,70,144,53,185,89,48,9,51,194,184,115,10,224,167,125,219,148,145,30,74,214,250,2,209,131,229,65,103,134,35,63,54,152,134,37,237,144,76,60,193,46,161,88,81,200,6,18,29,2,73,97,56,57,101,3,31,47,189,84,62,75,38,121,212,69,218,21,152,17,109,17,50,47,115,92,146,34,193,15] := by
  rw [← slice_slice proofBytes 2096 1024 473 128 (by omega), segmentRead004]
  simp only [slice, segment004, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem sem20Part01_read : slice proofBytes 2569 128 = sem20Part01 := by
  rw [sem20Part01Part0]
  all_goals rfl
def sem20Part02 : Bytes := ([1877155295,138841220,517739387,510007870,1976626020,1426667652,343763314,833321768,1066991473,340849524,664080537,499350146,1082145414,631793012,956325765,1829555995,102421823,1293253536,1246182646,912884502,1903992966,692671239,1479340298,1472812781,1463569799,1977635415,1670193850,1584227714,1503817756,1373295290,39212576,561631953] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem sem20Part02_canonical : canonical sem20Part02 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem sem20Part02_length : sem20Part02.length = 128 := by
  simp only [sem20Part02, List.flatMap_cons, List.flatMap_nil, List.length_append, ExactLeafFieldCodec.encodeM31_length, List.length_nil]
theorem sem20Part02Part0 : slice proofBytes 2697 128 = octets [223,29,227,111,132,140,70,8,123,19,220,30,62,26,102,30,100,235,208,117,132,56,9,85,114,105,125,20,40,123,171,49,113,255,152,63,116,243,80,20,153,16,149,39,130,122,195,29,134,58,128,64,116,101,168,37,133,95,0,57,27,207,12,109,63,213,26,6,160,123,21,77,246,60,71,74,22,131,105,54,134,160,124,113,7,83,73,41,10,241,44,88,237,86,201,87,135,77,60,87,87,82,224,117,186,34,141,99,130,101,109,94,28,112,162,89,186,210,218,81,32,86,86,2,209,210,121,33] := by
  rw [← slice_slice proofBytes 2096 1024 601 128 (by omega), segmentRead004]
  simp only [slice, segment004, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem sem20Part02_read : slice proofBytes 2697 128 = sem20Part02 := by
  rw [sem20Part02Part0]
  all_goals rfl
def sem20Part03 : Bytes := ([1109272388,206741735,1843981346,119610519,29314966,1349929851,1184641815,609944675,724701857,663278495,589203447,473291775,46793097,338538807,2004575929,1996895335] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem sem20Part03_canonical : canonical sem20Part03 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem sem20Part03_length : sem20Part03.length = 64 := by
  simp only [sem20Part03, List.flatMap_cons, List.flatMap_nil, List.length_append, ExactLeafFieldCodec.encodeM31_length, List.length_nil]
theorem sem20Part03Part0 : slice proofBytes 2825 64 = octets [68,39,30,66,231,160,82,12,34,236,232,109,151,28,33,7,150,79,191,1,123,75,118,80,23,51,156,70,99,4,91,36,161,18,50,43,159,211,136,39,247,135,30,35,255,219,53,28,137,1,202,2,55,177,45,20,185,102,123,119,103,52,6,119] := by
  rw [← slice_slice proofBytes 2096 1024 729 64 (by omega), segmentRead004]
  simp only [slice, segment004, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem sem20Part03_read : slice proofBytes 2825 64 = sem20Part03 := by
  rw [sem20Part03Part0]
  all_goals rfl
def sem20Physical : Bytes := sem20Part00 ++ sem20Part01 ++ sem20Part02 ++ sem20Part03 ++ []
theorem sem20Physical_length : sem20Physical.length = 448 := by
  simp only [sem20Physical, List.length_append, List.length_nil, sem20Part00_length, sem20Part01_length, sem20Part02_length, sem20Part03_length]
theorem sem20Physical_canonical : canonical sem20Physical := by
  unfold sem20Physical
  apply HonestEncodingCanonical.append _ _ sem20Part00_canonical
  apply HonestEncodingCanonical.append _ _ sem20Part01_canonical
  apply HonestEncodingCanonical.append _ _ sem20Part02_canonical
  apply HonestEncodingCanonical.append _ _ sem20Part03_canonical
  simp [canonical]
attribute [local irreducible] sem20Part00 sem20Part01 sem20Part02 sem20Part03
theorem sem20Physical_read : slice proofBytes 2441 448 = sem20Physical := by
  rw [slice_join proofBytes 2441 128 320]
  rw [slice_join proofBytes 2569 128 192]
  rw [slice_join proofBytes 2697 128 64]
  rw [sem20Part00_read, sem20Part01_read, sem20Part02_read, sem20Part03_read]
  simp only [sem20Physical, List.append_nil, List.append_assoc]
theorem sem20HeaderPart0 : slice proofBytes 2436 5 = octets [2,128,3,0,0] := by
  rw [← slice_slice proofBytes 2096 1024 340 5 (by omega), segmentRead004]
  simp only [slice, segment004, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem sem20Header_read : slice proofBytes 2436 5 = header 20 := by
  rw [sem20HeaderPart0]
  all_goals rfl
def sem20Logical : Bytes := header 20 ++ expand 28 sem20Physical
#print axioms sem20Physical_read
end AspisRefine.Pinned
