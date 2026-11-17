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
def sem24Part00 : Bytes := ([1204971861,619811398,1714985798,791751704,1279433088,2019487548,1331002708,232263788,161451145,1634716265,246764577,1522595687,651079206,1653479438,1512036478,1215448552,1387454838,459938785,1126319639,2127323499,1350785350,1817016191,329544235,540156846,2034136131,714899234,1435285979,1026526817,1154155408,437245531,566648356,1036816860] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem sem24Part00_canonical : canonical sem24Part00 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem sem24Part00_length : sem24Part00.length = 128 := by
  simp only [sem24Part00, List.flatMap_cons, List.flatMap_nil, List.length_append, ExactLeafFieldCodec.encodeM31_length, List.length_nil]
theorem sem24Part00Part0 : slice proofBytes 4253 128 = octets [85,105,210,71,70,146,241,36,70,155,56,102,24,44,49,47,128,153,66,76,60,239,94,120,84,125,85,79,108,16,216,13,137,140,159,9,105,202,111,97,33,84,181,14,103,247,192,90,38,174,206,38,14,24,142,98,126,216,31,90,232,69,114,72,118,225,178,82,225,27,106,27,23,70,34,67,107,97,204,126,70,89,131,80,127,119,77,108,43,114,164,19,174,35,50,32,67,116,62,121,34,127,156,42,219,185,140,85,97,142,47,61,144,3,203,68,91,214,15,26,36,94,198,33,220,145,204,61] := by
  rw [← slice_slice proofBytes 4144 1024 109 128 (by omega), segmentRead006]
  simp only [slice, segment006, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem sem24Part00_read : slice proofBytes 4253 128 = sem24Part00 := by
  rw [sem24Part00Part0]
  all_goals rfl
def sem24Part01 : Bytes := ([722684876,899534393,427594024,1646897494,519815647,19799896,1679252480,103075898,481302999,66799110,1410695151,874790533,1780070487,2104498762,765657079,477090098,1963944352,884435894,854956785,328348139,1384718149,1922906414,276103203,2024609594,149429367,1880575459,645000214,1192864665,1143743729,436586263,880441910,1054971967] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem sem24Part01_canonical : canonical sem24Part01 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem sem24Part01_length : sem24Part01.length = 128 := by
  simp only [sem24Part01, List.flatMap_cons, List.flatMap_nil, List.length_append, ExactLeafFieldCodec.encodeM31_length, List.length_nil]
theorem sem24Part01Part0 : slice proofBytes 4381 128 = octets [204,75,19,43,57,206,157,53,40,145,124,25,86,169,41,98,223,193,251,30,88,31,46,1,0,92,23,100,58,208,36,6,215,25,176,28,6,70,251,3,239,127,21,84,133,62,36,52,87,184,25,106,74,26,112,125,247,255,162,45,50,209,111,28,160,105,15,117,182,107,183,52,241,154,245,50,235,49,146,19,69,31,137,82,46,57,157,114,35,0,117,16,58,23,173,120,119,28,232,8,227,77,23,112,22,236,113,38,153,171,25,71,241,36,44,68,23,199,5,26,54,122,122,52,63,152,225,62] := by
  rw [← slice_slice proofBytes 4144 1024 237 128 (by omega), segmentRead006]
  simp only [slice, segment006, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem sem24Part01_read : slice proofBytes 4381 128 = sem24Part01 := by
  rw [sem24Part01Part0]
  all_goals rfl
def sem24Part02 : Bytes := ([1856058109,1844567911,1994533648,442659794,259302084,234598335,1513435835,292081983,821684225,1511963216,1759576103,1077141523,810663596,332836677,1720465266,689692688,1839807800,1488315388,1730653279,751906593,1448617179,1209755125,1611257347,2007492605,1737251137,2125569277,2063989915,9747542,1801359371,1933469572,2078399968,765157258] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem sem24Part02_canonical : canonical sem24Part02 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem sem24Part02_length : sem24Part02.length = 128 := by
  simp only [sem24Part02, List.flatMap_cons, List.flatMap_nil, List.length_append, ExactLeafFieldCodec.encodeM31_length, List.length_nil]
theorem sem24Part02Part0 : slice proofBytes 4509 128 = octets [253,50,161,110,103,223,241,109,16,43,226,118,210,115,98,26,196,162,116,15,191,175,251,13,187,50,53,90,63,209,104,17,1,232,249,48,80,186,30,90,39,0,225,104,19,224,51,64,172,190,81,48,69,175,214,19,114,55,140,102,16,224,27,41,56,61,169,109,252,227,181,88,95,172,39,103,33,47,209,44,219,36,88,86,245,101,27,72,3,214,9,96,253,231,167,119,65,89,140,103,253,156,177,126,155,252,5,123,86,188,148,0,11,144,94,107,132,103,62,115,224,221,225,123,138,95,155,45] := by
  rw [← slice_slice proofBytes 4144 1024 365 128 (by omega), segmentRead006]
  simp only [slice, segment006, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem sem24Part02_read : slice proofBytes 4509 128 = sem24Part02 := by
  rw [sem24Part02Part0]
  all_goals rfl
def sem24Part03 : Bytes := ([1362268913,278465802,1326655420,1280166002,626805802,491133046,1094234916,1537105147,2095055796,1594110253,654213474,220717353,264061925,263513788,112402697,430847826] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem sem24Part03_canonical : canonical sem24Part03 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem sem24Part03_length : sem24Part03.length = 64 := by
  simp only [sem24Part03, List.flatMap_cons, List.flatMap_nil, List.length_append, ExactLeafFieldCodec.encodeM31_length, List.length_nil]
theorem sem24Part03Part0 : slice proofBytes 4637 64 = octets [241,146,50,81,10,13,153,16,188,39,19,79,114,200,77,76,42,76,92,37,118,24,70,29,36,179,56,65,251,92,158,91,180,3,224,124,45,49,4,95,98,129,254,38,41,225,39,13,229,67,189,15,188,230,180,15,9,33,179,6,82,55,174,25] := by
  rw [← slice_slice proofBytes 4144 1024 493 64 (by omega), segmentRead006]
  simp only [slice, segment006, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem sem24Part03_read : slice proofBytes 4637 64 = sem24Part03 := by
  rw [sem24Part03Part0]
  all_goals rfl
def sem24Physical : Bytes := sem24Part00 ++ sem24Part01 ++ sem24Part02 ++ sem24Part03 ++ []
theorem sem24Physical_length : sem24Physical.length = 448 := by
  simp only [sem24Physical, List.length_append, List.length_nil, sem24Part00_length, sem24Part01_length, sem24Part02_length, sem24Part03_length]
theorem sem24Physical_canonical : canonical sem24Physical := by
  unfold sem24Physical
  apply HonestEncodingCanonical.append _ _ sem24Part00_canonical
  apply HonestEncodingCanonical.append _ _ sem24Part01_canonical
  apply HonestEncodingCanonical.append _ _ sem24Part02_canonical
  apply HonestEncodingCanonical.append _ _ sem24Part03_canonical
  simp [canonical]
attribute [local irreducible] sem24Part00 sem24Part01 sem24Part02 sem24Part03
theorem sem24Physical_read : slice proofBytes 4253 448 = sem24Physical := by
  rw [slice_join proofBytes 4253 128 320]
  rw [slice_join proofBytes 4381 128 192]
  rw [slice_join proofBytes 4509 128 64]
  rw [sem24Part00_read, sem24Part01_read, sem24Part02_read, sem24Part03_read]
  simp only [sem24Physical, List.append_nil, List.append_assoc]
theorem sem24HeaderPart0 : slice proofBytes 4248 5 = octets [2,128,3,0,0] := by
  rw [← slice_slice proofBytes 4144 1024 104 5 (by omega), segmentRead006]
  simp only [slice, segment006, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem sem24Header_read : slice proofBytes 4248 5 = header 24 := by
  rw [sem24HeaderPart0]
  all_goals rfl
def sem24Logical : Bytes := header 24 ++ expand 28 sem24Physical
#print axioms sem24Physical_read
end AspisRefine.Pinned
