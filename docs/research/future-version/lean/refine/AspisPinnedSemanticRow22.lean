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
def sem22Part00 : Bytes := ([250022198,1018400792,836610175,604045997,1035988184,1506207174,905303758,1893339831,1112321710,2143024796,180337407,1056580247,2066104232,1015429532,214394845,1600842722,361157136,443751029,1816354781,693225757,1043612392,1626536415,437990583,1530936418,1717280443,356864862,2062724505,1603638330,576622255,1171868167,567844871,735599593] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem sem22Part00_canonical : canonical sem22Part00 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem sem22Part00_length : sem22Part00.length = 128 := by
  simp only [sem22Part00, List.flatMap_cons, List.flatMap_nil, List.length_append, ExactLeafFieldCodec.encodeM31_length, List.length_nil]
theorem sem22Part00Part0 : slice proofBytes 3347 128 = octets [54,9,231,14,24,144,179,60,127,168,221,49,173,2,1,36,216,236,191,61,198,229,198,89,206,214,245,53,183,18,218,112,174,174,76,66,156,246,187,127,255,186,191,10,151,34,250,62,168,63,38,123,156,57,134,60,221,103,199,12,226,235,106,95,16,210,134,21,117,26,115,26,221,95,67,108,29,201,81,41,232,66,52,62,223,249,242,96,183,52,27,26,98,60,64,91,187,158,91,102,94,83,69,21,153,173,242,122,58,148,149,95,175,142,94,34,7,74,217,69,7,160,216,33,233,91,216,43] := by
  rw [← slice_slice proofBytes 3120 1024 227 128 (by omega), segmentRead005]
  simp only [slice, segment005, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem sem22Part00_read : slice proofBytes 3347 128 = sem22Part00 := by
  rw [sem22Part00Part0]
  all_goals rfl
def sem22Part01 : Bytes := ([1078761486,550698427,1927682891,1968412750,992811421,1687478818,321727560,1782726519,1673383475,12545277,1901703027,1675230645,859840845,58542493,1766420563,366866474,428811946,166060799,782938927,974254465,2086688986,1987576476,1080110244,918811811,643674845,1665370124,1437512929,494563189,1644677153,1543832673,1612974658,1134692933] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem sem22Part01_canonical : canonical sem22Part01 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem sem22Part01_length : sem22Part01.length = 128 := by
  simp only [sem22Part01, List.flatMap_cons, List.flatMap_nil, List.length_append, ExactLeafFieldCodec.encodeM31_length, List.length_nil]
theorem sem22Part01Part0 : slice proofBytes 3475 128 = octets [14,152,76,64,187,253,210,32,75,27,230,114,78,152,83,117,157,25,45,59,34,226,148,100,72,44,45,19,119,63,66,106,51,206,189,99,253,108,191,0,115,175,89,113,181,253,217,99,77,33,64,51,157,73,125,3,83,112,73,105,42,240,221,21,170,38,143,25,255,226,229,9,47,179,170,46,129,241,17,58,218,88,96,124,156,2,120,118,164,44,97,64,163,244,195,54,221,178,93,38,12,136,67,99,225,180,174,85,117,111,122,29,33,200,7,98,97,4,5,92,66,10,36,96,69,10,162,67] := by
  rw [← slice_slice proofBytes 3120 1024 355 128 (by omega), segmentRead005]
  simp only [slice, segment005, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem sem22Part01_read : slice proofBytes 3475 128 = sem22Part01 := by
  rw [sem22Part01Part0]
  all_goals rfl
def sem22Part02 : Bytes := ([297599923,1037637049,1255194910,759558859,1636466547,1085092764,2043039656,551838052,2126126311,1985953020,1740592441,1944629575,1282330808,1661327974,1968839366,1502856270,267077678,1115348531,1683779904,285854876,351354606,1462844177,1186749758,627528681,1599576339,1807046506,1132561045,746036202,2003613167,1572957737,1504829318,1833295296] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem sem22Part02_canonical : canonical sem22Part02 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem sem22Part02_length : sem22Part02.length = 128 := by
  simp only [sem22Part02, List.flatMap_cons, List.flatMap_nil, List.length_append, ExactLeafFieldCodec.encodeM31_length, List.length_nil]
theorem sem22Part02Part0 : slice proofBytes 3603 128 = octets [179,3,189,17,185,21,217,61,30,193,208,74,203,242,69,45,115,127,138,97,156,51,173,64,168,79,198,121,100,97,228,32,231,28,186,126,252,60,95,118,57,85,191,103,71,177,232,115,184,208,110,76,102,218,5,99,198,26,90,117,78,196,147,89,46,72,235,15,51,222,122,66,64,113,92,100,156,204,9,17,238,62,241,20,17,59,49,87,62,93,188,70,233,83,103,37,19,153,87,95,106,87,181,107,149,130,129,67,234,155,119,44,239,181,108,119,41,110,193,93,134,223,177,89,192,221,69,109] := by
  rw [← slice_slice proofBytes 3120 1024 483 128 (by omega), segmentRead005]
  simp only [slice, segment005, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem sem22Part02_read : slice proofBytes 3603 128 = sem22Part02 := by
  rw [sem22Part02Part0]
  all_goals rfl
def sem22Part03 : Bytes := ([1295677263,1928114681,323872920,907080793,7573269,520954101,642012173,1779066710,1818394226,1833520017,851826522,843879552,1615242411,84417731,1298373659,1905429711] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem sem22Part03_canonical : canonical sem22Part03 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem sem22Part03_length : sem22Part03.length = 64 := by
  simp only [sem22Part03, List.flatMap_cons, List.flatMap_nil, List.length_append, ExactLeafFieldCodec.encodeM31_length, List.length_nil]
theorem sem22Part03Part0 : slice proofBytes 3731 64 = octets [79,119,58,77,249,177,236,114,152,232,77,19,89,244,16,54,21,143,115,0,245,32,13,31,13,84,68,38,86,103,10,106,114,126,98,108,145,75,73,109,90,215,197,50,128,148,76,50,171,164,70,96,195,28,8,5,27,156,99,77,207,140,146,113] := by
  rw [← slice_slice proofBytes 3120 1024 611 64 (by omega), segmentRead005]
  simp only [slice, segment005, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem sem22Part03_read : slice proofBytes 3731 64 = sem22Part03 := by
  rw [sem22Part03Part0]
  all_goals rfl
def sem22Physical : Bytes := sem22Part00 ++ sem22Part01 ++ sem22Part02 ++ sem22Part03 ++ []
theorem sem22Physical_length : sem22Physical.length = 448 := by
  simp only [sem22Physical, List.length_append, List.length_nil, sem22Part00_length, sem22Part01_length, sem22Part02_length, sem22Part03_length]
theorem sem22Physical_canonical : canonical sem22Physical := by
  unfold sem22Physical
  apply HonestEncodingCanonical.append _ _ sem22Part00_canonical
  apply HonestEncodingCanonical.append _ _ sem22Part01_canonical
  apply HonestEncodingCanonical.append _ _ sem22Part02_canonical
  apply HonestEncodingCanonical.append _ _ sem22Part03_canonical
  simp [canonical]
attribute [local irreducible] sem22Part00 sem22Part01 sem22Part02 sem22Part03
theorem sem22Physical_read : slice proofBytes 3347 448 = sem22Physical := by
  rw [slice_join proofBytes 3347 128 320]
  rw [slice_join proofBytes 3475 128 192]
  rw [slice_join proofBytes 3603 128 64]
  rw [sem22Part00_read, sem22Part01_read, sem22Part02_read, sem22Part03_read]
  simp only [sem22Physical, List.append_nil, List.append_assoc]
theorem sem22HeaderPart0 : slice proofBytes 3342 5 = octets [2,128,3,0,0] := by
  rw [← slice_slice proofBytes 3120 1024 222 5 (by omega), segmentRead005]
  simp only [slice, segment005, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem sem22Header_read : slice proofBytes 3342 5 = header 22 := by
  rw [sem22HeaderPart0]
  all_goals rfl
def sem22Logical : Bytes := header 22 ++ expand 28 sem22Physical
#print axioms sem22Physical_read
end AspisRefine.Pinned
