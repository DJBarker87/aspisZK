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
def sem19Part00 : Bytes := ([449195381,1807937781,1152496874,2116329999,715897534,1854047635,1070186212,813253182,2087196864,534830190,782848718,1953359382,876215078,1516514415,198078567,4392372,1486710674,69942807,1875430321,1947326346,1793401841,257630315,841695995,280613654,1534431485,911012636,696734689,1236214133,417249180,1333845681,933438905,919367549] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem sem19Part00_canonical : canonical sem19Part00 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem sem19Part00_length : sem19Part00.length = 128 := by
  simp only [sem19Part00, List.flatMap_cons, List.flatMap_nil, List.length_append, ExactLeafFieldCodec.encodeM31_length, List.length_nil]
theorem sem19Part00Part0 : slice proofBytes 1988 108 = octets [117,45,198,26,245,240,194,107,234,180,177,68,15,162,36,126,190,186,171,42,147,133,130,110,228,190,201,63,62,66,121,48,192,24,104,124,110,220,224,31,206,82,169,46,22,230,109,116,38,251,57,52,111,44,100,90,103,112,206,11,180,5,67,0,146,103,157,88,23,62,43,4,177,203,200,111,138,215,17,116,241,35,229,106,107,32,91,15,251,66,43,50,22,211,185,16,253,144,117,91,28,243,76,54,225,83,135,41] := by
  rw [← slice_slice proofBytes 1072 1024 916 108 (by omega), segmentRead003]
  simp only [slice, segment003, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem sem19Part00Part1 : slice proofBytes 2096 20 = octets [117,33,175,73,156,183,222,24,177,222,128,79,185,37,163,55,125,111,204,54] := by
  rw [← slice_slice proofBytes 2096 1024 0 20 (by omega), segmentRead004]
  simp only [slice, segment004, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem sem19Part00_read : slice proofBytes 1988 128 = sem19Part00 := by
  rw [slice_join proofBytes 1988 108 20]
  rw [sem19Part00Part0, sem19Part00Part1]
  all_goals rfl
def sem19Part01 : Bytes := ([857040850,892412825,2020187868,1867692670,1249549168,788412508,253617259,1605522124,1971594760,2124805847,1811414510,800923079,875834816,1352783357,1828783195,373720866,1601990381,2017146115,1401794773,900725543,756753254,1316349068,451973900,1492304640,1339798162,1790248177,332145325,1439404381,1328887277,1424088728,1784436900,723305180] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem sem19Part01_canonical : canonical sem19Part01 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem sem19Part01_length : sem19Part01.length = 128 := by
  simp only [sem19Part01, List.flatMap_cons, List.flatMap_nil, List.length_append, ExactLeafFieldCodec.encodeM31_length, List.length_nil]
theorem sem19Part01Part0 : slice proofBytes 2116 128 = octets [210,103,21,51,153,35,49,53,220,158,105,120,126,186,82,111,112,155,122,74,92,56,254,46,107,228,29,15,204,82,178,95,8,38,132,117,215,246,165,126,238,253,247,107,199,29,189,47,192,45,52,52,253,213,161,80,91,4,1,109,34,135,70,22,237,110,124,95,3,53,59,120,213,176,141,83,39,251,175,53,102,35,27,45,140,228,117,78,12,147,240,26,0,195,242,88,146,178,219,79,241,4,181,106,173,34,204,19,93,145,203,85,237,53,53,79,152,222,225,84,164,88,92,106,220,194,28,43] := by
  rw [← slice_slice proofBytes 2096 1024 20 128 (by omega), segmentRead004]
  simp only [slice, segment004, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem sem19Part01_read : slice proofBytes 2116 128 = sem19Part01 := by
  rw [sem19Part01Part0]
  all_goals rfl
def sem19Part02 : Bytes := ([985950513,52340097,769191191,1976534383,776112924,1198426589,260139441,2016459147,2042598075,1649464177,557474232,1559458361,199042403,534761888,552402984,212500121,681565097,447105191,1207703975,2060841509,865199319,1958255938,862002292,1903779954,1039086767,1099964242,1874076762,204483982,1802720946,957344679,594261563,2041155941] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem sem19Part02_canonical : canonical sem19Part02 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem sem19Part02_length : sem19Part02.length = 128 := by
  simp only [sem19Part02, List.flatMap_cons, List.flatMap_nil, List.length_append, ExactLeafFieldCodec.encodeM31_length, List.length_nil]
theorem sem19Part02Part0 : slice proofBytes 2244 128 = octets [49,105,196,58,129,165,30,3,23,237,216,45,111,133,207,117,28,139,66,46,221,137,110,71,177,105,129,15,139,185,48,120,187,146,191,121,113,211,80,98,184,97,58,33,57,114,243,92,99,37,221,11,160,209,223,31,40,0,237,32,153,126,170,12,169,219,159,40,167,72,166,26,167,25,252,71,37,242,213,122,215,228,145,51,66,157,184,116,116,28,97,51,114,96,121,113,175,52,239,61,82,31,144,65,90,36,180,111,142,45,48,12,178,86,115,107,167,235,15,57,59,182,107,35,101,145,169,121] := by
  rw [← slice_slice proofBytes 2096 1024 148 128 (by omega), segmentRead004]
  simp only [slice, segment004, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem sem19Part02_read : slice proofBytes 2244 128 = sem19Part02 := by
  rw [sem19Part02Part0]
  all_goals rfl
def sem19Part03 : Bytes := ([919819856,1827600624,2083589849,560575312,215245582,1935086619,2043539946,1399077897,1814044442,1087578646,2098396763,1460134061,88179801,1484652562,613197323,1074195174] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem sem19Part03_canonical : canonical sem19Part03 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem sem19Part03_length : sem19Part03.length = 64 := by
  simp only [sem19Part03, List.flatMap_cons, List.flatMap_nil, List.length_append, ExactLeafFieldCodec.encodeM31_length, List.length_nil]
theorem sem19Part03Part0 : slice proofBytes 2372 64 = octets [80,86,211,54,240,248,238,108,217,14,49,124,80,179,105,33,14,99,212,12,27,20,87,115,234,241,205,121,9,60,100,83,26,31,32,108,22,34,211,64,91,254,18,125,173,224,7,87,89,132,65,5,18,0,126,88,11,166,140,36,230,234,6,64] := by
  rw [← slice_slice proofBytes 2096 1024 276 64 (by omega), segmentRead004]
  simp only [slice, segment004, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem sem19Part03_read : slice proofBytes 2372 64 = sem19Part03 := by
  rw [sem19Part03Part0]
  all_goals rfl
def sem19Physical : Bytes := sem19Part00 ++ sem19Part01 ++ sem19Part02 ++ sem19Part03 ++ []
theorem sem19Physical_length : sem19Physical.length = 448 := by
  simp only [sem19Physical, List.length_append, List.length_nil, sem19Part00_length, sem19Part01_length, sem19Part02_length, sem19Part03_length]
theorem sem19Physical_canonical : canonical sem19Physical := by
  unfold sem19Physical
  apply HonestEncodingCanonical.append _ _ sem19Part00_canonical
  apply HonestEncodingCanonical.append _ _ sem19Part01_canonical
  apply HonestEncodingCanonical.append _ _ sem19Part02_canonical
  apply HonestEncodingCanonical.append _ _ sem19Part03_canonical
  simp [canonical]
attribute [local irreducible] sem19Part00 sem19Part01 sem19Part02 sem19Part03
theorem sem19Physical_read : slice proofBytes 1988 448 = sem19Physical := by
  rw [slice_join proofBytes 1988 128 320]
  rw [slice_join proofBytes 2116 128 192]
  rw [slice_join proofBytes 2244 128 64]
  rw [sem19Part00_read, sem19Part01_read, sem19Part02_read, sem19Part03_read]
  simp only [sem19Physical, List.append_nil, List.append_assoc]
theorem sem19HeaderPart0 : slice proofBytes 1983 5 = octets [2,128,3,0,0] := by
  rw [← slice_slice proofBytes 1072 1024 911 5 (by omega), segmentRead003]
  simp only [slice, segment003, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem sem19Header_read : slice proofBytes 1983 5 = header 19 := by
  rw [sem19HeaderPart0]
  all_goals rfl
def sem19Logical : Bytes := header 19 ++ expand 28 sem19Physical
#print axioms sem19Physical_read
end AspisRefine.Pinned
