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
def sem18Part00 : Bytes := ([1024496732,859156057,800323266,1631971321,446105812,1053650729,214437514,2133347894,2093294297,1247542528,1252915028,658301505,556474353,1675740624,1765174653,489457360,1265862292,37142123,1755203666,630915527,983028039,2069003245,86781295,1517597475,1641983974,1600710806,1564449812,551931195,636542638,962265025,434282886,2007367434] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem sem18Part00_canonical : canonical sem18Part00 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem sem18Part00_length : sem18Part00.length = 128 := by
  simp only [sem18Part00, List.flatMap_cons, List.flatMap_nil, List.length_append, ExactLeafFieldCodec.encodeM31_length, List.length_nil]
theorem sem18Part00Part0 : slice proofBytes 1535 128 = octets [92,148,16,61,89,174,53,51,194,246,179,47,249,231,69,97,212,8,151,26,41,111,205,62,138,14,200,12,54,78,40,127,217,34,197,124,0,253,91,74,84,247,173,74,65,226,60,39,241,31,43,33,208,197,225,99,125,109,54,105,208,134,44,29,148,134,115,75,107,190,54,2,82,72,158,104,199,1,155,37,71,209,151,58,237,123,82,123,111,45,44,5,35,179,116,90,230,175,222,97,150,232,104,95,20,156,63,93,59,205,229,32,174,222,240,37,193,255,90,57,134,161,226,25,10,255,165,119] := by
  rw [← slice_slice proofBytes 1072 1024 463 128 (by omega), segmentRead003]
  simp only [slice, segment003, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem sem18Part00_read : slice proofBytes 1535 128 = sem18Part00 := by
  rw [sem18Part00Part0]
  all_goals rfl
def sem18Part01 : Bytes := ([1570611207,2082191953,1196261361,2114686043,902506901,38046140,1948715536,1845240090,752708343,489016621,1006432858,902750673,111906912,2004747913,448932196,1922511118,208002207,906677749,1799587976,22131382,1421675571,299871648,630549961,413710412,832905847,1149195743,1264300885,1317681778,1236452339,1995019575,641048608,1656603727] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem sem18Part01_canonical : canonical sem18Part01 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem sem18Part01_length : sem18Part01.length = 128 := by
  simp only [sem18Part01, List.flatMap_cons, List.flatMap_nil, List.length_append, ExactLeafFieldCodec.encodeM31_length, List.length_nil]
theorem sem18Part01Part0 : slice proofBytes 1663 128 = octets [7,160,157,93,81,186,27,124,241,127,77,71,91,140,11,126,149,41,203,53,188,137,68,2,16,10,39,116,26,33,252,109,247,106,221,44,45,205,37,29,90,242,252,59,209,225,206,53,96,144,171,6,137,6,126,119,100,41,194,26,14,49,151,114,159,220,101,12,245,205,10,54,136,136,67,107,182,178,81,1,51,12,189,84,160,173,223,17,201,109,149,37,76,184,168,24,119,34,165,49,223,85,127,68,85,179,91,75,114,58,138,78,243,195,178,73,55,149,233,118,32,160,53,38,79,196,189,98] := by
  rw [← slice_slice proofBytes 1072 1024 591 128 (by omega), segmentRead003]
  simp only [slice, segment003, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem sem18Part01_read : slice proofBytes 1663 128 = sem18Part01 := by
  rw [sem18Part01Part0]
  all_goals rfl
def sem18Part02 : Bytes := ([1653663929,1432407006,376159084,37634509,209480413,1402296407,1080395064,976070990,241535470,758436762,1195113938,543277265,636415052,2094276975,1134485447,230937800,233215191,1005887356,1932071117,1311365002,1944884844,49351087,742651441,102398602,153339275,1694414372,858616371,1170142138,2107130700,744577103,845779937,1511767597] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem sem18Part02_canonical : canonical sem18Part02 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem sem18Part02_length : sem18Part02.length = 128 := by
  simp only [sem18Part02, List.flatMap_cons, List.flatMap_nil, List.length_append, ExactLeafFieldCodec.encodeM31_length, List.length_nil]
theorem sem18Part02Part0 : slice proofBytes 1791 128 = octets [185,232,144,98,222,203,96,85,108,187,107,22,205,65,62,2,221,106,124,12,87,88,149,83,56,133,101,64,78,169,45,58,238,137,101,14,154,211,52,45,210,253,59,71,209,192,97,32,76,236,238,37,111,33,212,124,199,223,158,67,200,212,195,13,215,148,230,13,124,159,244,59,205,16,41,115,138,215,41,78,108,150,236,115,175,9,241,2,49,246,67,44,138,122,26,6,139,197,35,9,36,182,254,100,51,114,45,51,186,243,190,69,76,67,152,125,79,88,97,44,225,147,105,50,45,190,27,90] := by
  rw [← slice_slice proofBytes 1072 1024 719 128 (by omega), segmentRead003]
  simp only [slice, segment003, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem sem18Part02_read : slice proofBytes 1791 128 = sem18Part02 := by
  rw [sem18Part02Part0]
  all_goals rfl
def sem18Part03 : Bytes := ([140340672,853675001,356858042,1910324232,1820834652,1282189164,643001489,991492948,1809846149,1397291878,1443979843,2128625286,706136675,419275297,1914141339,808888014] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem sem18Part03_canonical : canonical sem18Part03 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem sem18Part03_length : sem18Part03.length = 64 := by
  simp only [sem18Part03, List.flatMap_cons, List.flatMap_nil, List.length_append, ExactLeafFieldCodec.encodeM31_length, List.length_nil]
theorem sem18Part03Part0 : slice proofBytes 1919 64 = octets [192,109,93,8,249,11,226,50,186,56,69,21,8,60,221,113,92,187,135,108,108,167,108,76,145,108,83,38,84,251,24,59,133,15,224,107,102,251,72,83,67,98,17,86,134,62,224,126,99,202,22,42,33,162,253,24,155,122,23,114,206,166,54,48] := by
  rw [← slice_slice proofBytes 1072 1024 847 64 (by omega), segmentRead003]
  simp only [slice, segment003, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem sem18Part03_read : slice proofBytes 1919 64 = sem18Part03 := by
  rw [sem18Part03Part0]
  all_goals rfl
def sem18Physical : Bytes := sem18Part00 ++ sem18Part01 ++ sem18Part02 ++ sem18Part03 ++ []
theorem sem18Physical_length : sem18Physical.length = 448 := by
  simp only [sem18Physical, List.length_append, List.length_nil, sem18Part00_length, sem18Part01_length, sem18Part02_length, sem18Part03_length]
theorem sem18Physical_canonical : canonical sem18Physical := by
  unfold sem18Physical
  apply HonestEncodingCanonical.append _ _ sem18Part00_canonical
  apply HonestEncodingCanonical.append _ _ sem18Part01_canonical
  apply HonestEncodingCanonical.append _ _ sem18Part02_canonical
  apply HonestEncodingCanonical.append _ _ sem18Part03_canonical
  simp [canonical]
attribute [local irreducible] sem18Part00 sem18Part01 sem18Part02 sem18Part03
theorem sem18Physical_read : slice proofBytes 1535 448 = sem18Physical := by
  rw [slice_join proofBytes 1535 128 320]
  rw [slice_join proofBytes 1663 128 192]
  rw [slice_join proofBytes 1791 128 64]
  rw [sem18Part00_read, sem18Part01_read, sem18Part02_read, sem18Part03_read]
  simp only [sem18Physical, List.append_nil, List.append_assoc]
theorem sem18HeaderPart0 : slice proofBytes 1530 5 = octets [2,128,3,0,0] := by
  rw [← slice_slice proofBytes 1072 1024 458 5 (by omega), segmentRead003]
  simp only [slice, segment003, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem sem18Header_read : slice proofBytes 1530 5 = header 18 := by
  rw [sem18HeaderPart0]
  all_goals rfl
def sem18Logical : Bytes := header 18 ++ expand 28 sem18Physical
#print axioms sem18Physical_read
end AspisRefine.Pinned
