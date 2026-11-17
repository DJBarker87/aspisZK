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
def sem21Part00 : Bytes := ([391152143,1397567122,2055481904,1062386297,1963783861,58445981,1018898779,447373385,1147895602,2012485033,1210014591,1297714130,1419387656,939908125,39938057,682841950,329490707,1775736654,1027043646,1591583014,48001381,1846658752,161511691,2009698352,1039545546,1552865186,1038511441,1431107307,1450642330,1488324658,770876595,482843699] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem sem21Part00_canonical : canonical sem21Part00 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem sem21Part00_length : sem21Part00.length = 128 := by
  simp only [sem21Part00, List.flatMap_cons, List.flatMap_nil, List.length_append, ExactLeafFieldCodec.encodeM31_length, List.length_nil]
theorem sem21Part00Part0 : slice proofBytes 2894 128 = octets [15,130,80,23,146,46,77,83,48,42,132,122,121,186,82,63,181,246,12,117,157,208,123,3,91,41,187,60,73,96,170,26,50,127,107,68,169,21,244,119,127,91,31,72,210,139,89,77,8,35,154,84,29,220,5,56,9,104,97,2,94,87,179,40,19,161,163,19,78,151,215,105,62,113,55,61,38,161,221,94,101,113,220,2,192,198,17,110,11,121,160,9,48,144,201,119,202,52,246,61,162,215,142,92,81,109,230,61,235,246,76,85,154,11,119,86,50,8,182,88,179,164,242,45,51,156,199,28] := by
  rw [← slice_slice proofBytes 2096 1024 798 128 (by omega), segmentRead004]
  simp only [slice, segment004, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem sem21Part00_read : slice proofBytes 2894 128 = sem21Part00 := by
  rw [sem21Part00Part0]
  all_goals rfl
def sem21Part01 : Bytes := ([704675914,153869050,1996024682,1667993874,1545797891,1682882720,679191319,2024069524,392241964,730198618,1135470605,590368190,1910742338,1894633241,1894491962,951819757,265268303,1948031231,65541844,899153068,151207376,1147480812,1170610640,1140852368,1912224755,826913355,1113207670,1522428180,1258428590,421556499,1467378936,980208521] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem sem21Part01_canonical : canonical sem21Part01 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem sem21Part01_length : sem21Part01.length = 128 := by
  simp only [sem21Part01, List.flatMap_cons, List.flatMap_nil, List.length_append, ExactLeafFieldCodec.encodeM31_length, List.length_nil]
theorem sem21Part01Part0 : slice proofBytes 3022 98 = octets [74,128,0,42,250,218,43,9,106,235,248,118,18,145,107,99,3,1,35,92,160,192,78,100,23,163,123,40,148,217,164,120,44,35,97,23,90,242,133,43,13,232,173,67,190,77,48,35,66,157,227,113,25,207,237,112,58,167,235,112,237,157,187,56,79,172,207,15,255,152,28,116,212,22,232,3,172,252,151,53,208,61,3,9,236,42,101,68,208,25,198,69,144,6,0,68,243,59] := by
  rw [← slice_slice proofBytes 2096 1024 926 98 (by omega), segmentRead004]
  simp only [slice, segment004, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem sem21Part01Part1 : slice proofBytes 3120 30 = octets [250,113,75,178,73,49,118,51,90,66,20,105,190,90,174,24,2,75,19,113,32,25,248,108,118,87,137,203,108,58] := by
  rw [← slice_slice proofBytes 3120 1024 0 30 (by omega), segmentRead005]
  simp only [slice, segment005, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem sem21Part01_read : slice proofBytes 3022 128 = sem21Part01 := by
  rw [slice_join proofBytes 3022 98 30]
  rw [sem21Part01Part0, sem21Part01Part1]
  all_goals rfl
def sem21Part02 : Bytes := ([1144368062,1726808512,225051905,2120856538,821048778,1277417843,807872646,1165200130,995380442,711231589,1773233907,1093988545,62737625,697336197,2130575728,1475381112,1363139668,204065153,133319646,1083752348,1998287698,738378455,152696736,702250127,1921076389,2054059328,1316400135,1603485558,716136882,656166798,384011535,1981780903] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem sem21Part02_canonical : canonical sem21Part02 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem sem21Part02_length : sem21Part02.length = 128 := by
  simp only [sem21Part02, List.flatMap_cons, List.flatMap_nil, List.length_append, ExactLeafFieldCodec.encodeM31_length, List.length_nil]
theorem sem21Part02Part0 : slice proofBytes 3150 128 = octets [190,171,53,68,192,1,237,102,1,5,106,13,218,179,105,126,202,53,240,48,115,217,35,76,134,40,39,48,2,139,115,69,218,76,84,59,101,136,100,42,243,102,177,105,193,240,52,65,217,76,189,3,133,129,144,41,112,1,254,126,120,135,240,87,84,220,63,81,129,201,41,12,222,75,242,7,156,191,152,64,82,115,27,119,215,194,2,44,160,247,25,9,143,124,219,41,165,76,129,114,64,117,110,122,7,172,118,78,118,63,147,95,178,97,175,42,142,79,28,39,15,141,227,22,167,147,31,118] := by
  rw [← slice_slice proofBytes 3120 1024 30 128 (by omega), segmentRead005]
  simp only [slice, segment005, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem sem21Part02_read : slice proofBytes 3150 128 = sem21Part02 := by
  rw [sem21Part02Part0]
  all_goals rfl
def sem21Part03 : Bytes := ([25779489,832541142,2033752665,329546701,1243292539,1102231832,1281127392,898211715,168030951,1461261854,2046426216,342965832,665605227,396170858,1364855223,531679693] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem sem21Part03_canonical : canonical sem21Part03 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem sem21Part03_length : sem21Part03.length = 64 := by
  simp only [sem21Part03, List.flatMap_cons, List.flatMap_nil, List.length_append, ExactLeafFieldCodec.encodeM31_length, List.length_nil]
theorem sem21Part03Part0 : slice proofBytes 3278 64 = octets [33,93,137,1,214,145,159,49,89,154,56,121,205,123,164,19,123,35,27,74,24,185,178,65,224,115,92,76,131,159,137,53,231,242,3,10,30,22,25,87,104,252,249,121,72,62,113,20,107,84,172,39,106,22,157,23,183,9,90,81,205,201,176,31] := by
  rw [← slice_slice proofBytes 3120 1024 158 64 (by omega), segmentRead005]
  simp only [slice, segment005, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem sem21Part03_read : slice proofBytes 3278 64 = sem21Part03 := by
  rw [sem21Part03Part0]
  all_goals rfl
def sem21Physical : Bytes := sem21Part00 ++ sem21Part01 ++ sem21Part02 ++ sem21Part03 ++ []
theorem sem21Physical_length : sem21Physical.length = 448 := by
  simp only [sem21Physical, List.length_append, List.length_nil, sem21Part00_length, sem21Part01_length, sem21Part02_length, sem21Part03_length]
theorem sem21Physical_canonical : canonical sem21Physical := by
  unfold sem21Physical
  apply HonestEncodingCanonical.append _ _ sem21Part00_canonical
  apply HonestEncodingCanonical.append _ _ sem21Part01_canonical
  apply HonestEncodingCanonical.append _ _ sem21Part02_canonical
  apply HonestEncodingCanonical.append _ _ sem21Part03_canonical
  simp [canonical]
attribute [local irreducible] sem21Part00 sem21Part01 sem21Part02 sem21Part03
theorem sem21Physical_read : slice proofBytes 2894 448 = sem21Physical := by
  rw [slice_join proofBytes 2894 128 320]
  rw [slice_join proofBytes 3022 128 192]
  rw [slice_join proofBytes 3150 128 64]
  rw [sem21Part00_read, sem21Part01_read, sem21Part02_read, sem21Part03_read]
  simp only [sem21Physical, List.append_nil, List.append_assoc]
theorem sem21HeaderPart0 : slice proofBytes 2889 5 = octets [2,128,3,0,0] := by
  rw [← slice_slice proofBytes 2096 1024 793 5 (by omega), segmentRead004]
  simp only [slice, segment004, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem sem21Header_read : slice proofBytes 2889 5 = header 21 := by
  rw [sem21HeaderPart0]
  all_goals rfl
def sem21Logical : Bytes := header 21 ++ expand 28 sem21Physical
#print axioms sem21Physical_read
end AspisRefine.Pinned
