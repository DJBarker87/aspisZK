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
def sem17Part00 : Bytes := ([2032010881,32314180,2020836172,2133297085,2144698971,1952824182,933913017,818012128,1671093123,946327669,435196592,1573321103,1663973047,1931296247,1877818213,949504691,134726877,540183923,382035853,1101670701,794789036,1193087619,1826450559,469210407,1336736790,1544888177,1480388991,80671070,795645962,1497958549,1442498425,785807223] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem sem17Part00_canonical : canonical sem17Part00 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem sem17Part00_length : sem17Part00.length = 128 := by
  simp only [sem17Part00, List.flatMap_cons, List.flatMap_nil, List.length_append, ExactLeafFieldCodec.encodeM31_length, List.length_nil]
theorem sem17Part00Part0 : slice proofBytes 1082 128 = octets [129,6,30,121,68,19,237,1,76,131,115,120,189,135,39,127,91,130,213,127,118,187,101,116,185,97,170,55,224,223,193,48,131,219,154,99,117,208,103,56,176,146,240,25,143,249,198,93,183,54,46,99,247,61,29,115,101,59,237,111,179,74,152,56,221,196,7,8,115,141,50,32,141,103,197,22,45,41,170,65,172,132,95,47,131,18,29,71,127,108,221,108,39,149,247,27,22,252,172,79,113,31,21,92,127,241,60,88,94,241,206,4,10,152,108,47,149,8,73,89,121,199,250,85,119,119,214,46] := by
  rw [← slice_slice proofBytes 1072 1024 10 128 (by omega), segmentRead003]
  simp only [slice, segment003, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem sem17Part00_read : slice proofBytes 1082 128 = sem17Part00 := by
  rw [sem17Part00Part0]
  all_goals rfl
def sem17Part01 : Bytes := ([151512037,919911774,875983605,16003755,1509395433,199329791,195746734,952767393,812359723,594790513,1434030514,878300408,555544862,1008472987,866875179,1188497637,1215708652,745982501,248424731,1541486044,1505836505,1930363133,1914484044,1275192140,460017210,139522457,477127829,1535716938,941486193,97235843,1279717390,473587399] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem sem17Part01_canonical : canonical sem17Part01 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem sem17Part01_length : sem17Part01.length = 128 := by
  simp only [sem17Part01, List.flatMap_cons, List.flatMap_nil, List.length_append, ExactLeafFieldCodec.encodeM31_length, List.length_nil]
theorem sem17Part01Part0 : slice proofBytes 1210 128 = octets [229,227,7,9,94,189,212,54,245,114,54,52,171,50,244,0,233,139,247,89,255,135,225,11,174,219,170,11,161,19,202,56,43,160,107,48,113,200,115,35,178,145,121,85,248,204,89,52,30,241,28,33,155,19,28,60,43,119,171,51,229,8,215,70,236,61,118,72,37,202,118,44,27,169,206,14,220,53,225,91,217,61,193,89,253,0,15,115,76,181,28,114,76,227,1,76,58,78,107,27,153,241,80,8,149,100,112,28,74,46,137,91,113,240,29,56,131,179,203,5,14,240,70,76,199,94,58,28] := by
  rw [← slice_slice proofBytes 1072 1024 138 128 (by omega), segmentRead003]
  simp only [slice, segment003, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem sem17Part01_read : slice proofBytes 1210 128 = sem17Part01 := by
  rw [sem17Part01Part0]
  all_goals rfl
def sem17Part02 : Bytes := ([1976378207,1904813568,1121569095,1539544880,939752468,1333752398,1295763230,1606830033,2073985365,1704878687,836595277,1162212472,147027434,1783800244,515871938,1110739397,1110002974,215747466,1832461086,529524883,528371687,1250238868,4675918,798451675,2129939084,1284688800,160815360,1484075232,2025588543,468232331,1555093676,893143465] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem sem17Part02_canonical : canonical sem17Part02 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem sem17Part02_length : sem17Part02.length = 128 := by
  simp only [sem17Part02, List.flatMap_cons, List.flatMap_nil, List.length_append, ExactLeafFieldCodec.encodeM31_length, List.length_nil]
theorem sem17Part02Part0 : slice proofBytes 1338 128 = octets [95,35,205,117,0,38,137,113,71,201,217,66,48,151,195,91,20,124,3,56,78,114,127,79,30,199,59,77,209,71,198,95,85,129,158,123,95,98,158,101,77,110,221,49,120,244,69,69,234,117,195,8,180,161,82,106,194,148,191,30,197,137,52,66,30,77,41,66,138,11,220,12,30,35,57,109,147,232,143,31,231,79,126,31,148,33,133,74,78,89,71,0,219,103,151,47,140,74,244,126,160,203,146,76,0,217,149,9,224,48,117,88,63,7,188,120,139,168,232,27,172,216,176,92,169,73,60,53] := by
  rw [← slice_slice proofBytes 1072 1024 266 128 (by omega), segmentRead003]
  simp only [slice, segment003, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem sem17Part02_read : slice proofBytes 1338 128 = sem17Part02 := by
  rw [sem17Part02Part0]
  all_goals rfl
def sem17Part03 : Bytes := ([12904646,574013317,769273348,1085941069,71290859,204698371,1815766556,2120536967,905756517,1904263826,1770418282,1232318541,239968159,1769524247,799044181,500244097] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem sem17Part03_canonical : canonical sem17Part03 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem sem17Part03_length : sem17Part03.length = 64 := by
  simp only [sem17Part03, List.flatMap_cons, List.flatMap_nil, List.length_append, ExactLeafFieldCodec.encodeM31_length, List.length_nil]
theorem sem17Part03Part0 : slice proofBytes 1466 64 = octets [198,232,196,0,133,191,54,34,4,46,218,45,77,37,186,64,235,207,63,4,3,115,51,12,28,102,58,108,135,211,100,126,101,191,252,53,146,194,128,113,106,112,134,105,77,176,115,73,159,159,77,14,23,204,120,105,85,114,160,47,129,30,209,29] := by
  rw [← slice_slice proofBytes 1072 1024 394 64 (by omega), segmentRead003]
  simp only [slice, segment003, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem sem17Part03_read : slice proofBytes 1466 64 = sem17Part03 := by
  rw [sem17Part03Part0]
  all_goals rfl
def sem17Physical : Bytes := sem17Part00 ++ sem17Part01 ++ sem17Part02 ++ sem17Part03 ++ []
theorem sem17Physical_length : sem17Physical.length = 448 := by
  simp only [sem17Physical, List.length_append, List.length_nil, sem17Part00_length, sem17Part01_length, sem17Part02_length, sem17Part03_length]
theorem sem17Physical_canonical : canonical sem17Physical := by
  unfold sem17Physical
  apply HonestEncodingCanonical.append _ _ sem17Part00_canonical
  apply HonestEncodingCanonical.append _ _ sem17Part01_canonical
  apply HonestEncodingCanonical.append _ _ sem17Part02_canonical
  apply HonestEncodingCanonical.append _ _ sem17Part03_canonical
  simp [canonical]
attribute [local irreducible] sem17Part00 sem17Part01 sem17Part02 sem17Part03
theorem sem17Physical_read : slice proofBytes 1082 448 = sem17Physical := by
  rw [slice_join proofBytes 1082 128 320]
  rw [slice_join proofBytes 1210 128 192]
  rw [slice_join proofBytes 1338 128 64]
  rw [sem17Part00_read, sem17Part01_read, sem17Part02_read, sem17Part03_read]
  simp only [sem17Physical, List.append_nil, List.append_assoc]
theorem sem17HeaderPart0 : slice proofBytes 1077 5 = octets [2,128,3,0,0] := by
  rw [← slice_slice proofBytes 1072 1024 5 5 (by omega), segmentRead003]
  simp only [slice, segment003, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem sem17Header_read : slice proofBytes 1077 5 = header 17 := by
  rw [sem17HeaderPart0]
  all_goals rfl
def sem17Logical : Bytes := header 17 ++ expand 28 sem17Physical
#print axioms sem17Physical_read
end AspisRefine.Pinned
