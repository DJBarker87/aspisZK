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
def sem26Part00 : Bytes := ([1486457510,1904852402,2120503604,117789814,821613324,185910463,212766978,770425532,1984423823,1328771331,755383177,456042778,1131313772,870649319,261885975,2061885552,1362134316,1004833936,1233065603,1388013313,1412286109,1673953715,175549938,1349347910,545681703,1455677527,2115196660,462713595,242264233,760687187,905410990,811070889] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem sem26Part00_canonical : canonical sem26Part00 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem sem26Part00_length : sem26Part00.length = 128 := by
  simp only [sem26Part00, List.flatMap_cons, List.flatMap_nil, List.length_append, ExactLeafFieldCodec.encodeM31_length, List.length_nil]
theorem sem26Part00Part0 : slice proofBytes 6567 128 = octets [166,138,153,88,178,189,137,113,52,81,100,126,118,84,5,7,12,211,248,48,191,196,20,11,2,145,174,12,188,194,235,45,143,231,71,118,3,113,51,79,137,59,6,45,26,169,46,27,108,122,110,67,231,13,229,51,23,16,156,15,112,224,229,122,44,133,48,81,144,140,228,59,131,22,127,73,1,103,187,82,157,198,45,84,179,129,198,99,242,173,118,10,70,106,109,80,39,113,134,32,87,224,195,86,244,86,19,126,251,114,148,27,169,168,112,14,83,42,87,45,174,121,247,53,169,245,87,48] := by
  rw [← slice_slice proofBytes 6192 1024 375 128 (by omega), segmentRead008]
  simp only [slice, segment008, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem sem26Part00_read : slice proofBytes 6567 128 = sem26Part00 := by
  rw [sem26Part00Part0]
  all_goals rfl
def sem26Part01 : Bytes := ([1138486958,1892559940,1630807183,916489649,1054011620,353760142,676491422,521397192,909146538,465830307,2113475418,1383696694,1507770454,974438142,1644348656,292097028,1001845913,217757797,871571971,384312640,1290541723,63721072,789504369,899654040,805888598,2014899200,898410709,1514810846,929627748,1697419414,350511157,1182170864] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem sem26Part01_canonical : canonical sem26Part01 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem sem26Part01_length : sem26Part01.length = 128 := by
  simp only [sem26Part01, List.flatMap_cons, List.flatMap_nil, List.length_append, ExactLeafFieldCodec.encodeM31_length, List.length_nil]
theorem sem26Part01Part0 : slice proofBytes 6695 128 = octets [174,238,219,67,68,44,206,112,143,36,52,97,177,133,160,54,228,240,210,62,142,243,21,21,158,112,82,40,200,227,19,31,170,121,48,54,163,1,196,27,90,19,249,125,54,137,121,82,86,192,222,89,254,190,20,58,240,196,2,98,4,12,105,17,153,244,182,59,101,184,250,12,3,34,243,51,64,37,232,22,155,26,236,76,112,78,204,3,113,225,14,47,152,161,159,53,86,226,8,48,0,236,24,120,213,168,140,53,222,45,74,90,100,254,104,55,150,144,44,101,53,96,228,20,240,126,118,70] := by
  rw [← slice_slice proofBytes 6192 1024 503 128 (by omega), segmentRead008]
  simp only [slice, segment008, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem sem26Part01_read : slice proofBytes 6695 128 = sem26Part01 := by
  rw [sem26Part01Part0]
  all_goals rfl
def sem26Part02 : Bytes := ([1542281219,910829405,1829653516,284199569,863147121,1027359184,480019657,875055345,935930082,239021146,797341028,65092619,40242899,874924741,1072070728,1833300030,1341574040,1139129554,941407611,905947778,423561222,1472080809,2117508539,1195313672,730801596,1967517142,2116198602,703667139,1166973072,1093691406,1952823095,1614406189] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem sem26Part02_canonical : canonical sem26Part02 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem sem26Part02_length : sem26Part02.length = 128 := by
  simp only [sem26Part02, List.flatMap_cons, List.flatMap_nil, List.length_append, ExactLeafFieldCodec.encodeM31_length, List.length_nil]
theorem sem26Part02Part0 : slice proofBytes 6823 128 = octets [3,88,237,91,93,39,74,54,12,76,14,109,145,138,240,16,113,148,114,51,208,65,60,61,201,132,156,28,241,72,40,52,226,40,201,55,90,44,63,14,100,117,134,47,11,60,225,3,211,14,102,2,197,74,38,52,72,128,230,63,62,240,69,109,152,203,246,79,210,188,229,67,123,189,28,56,130,170,255,53,6,8,63,25,169,43,190,87,187,157,54,126,8,10,63,71,188,37,143,43,214,237,69,117,202,160,34,126,195,27,241,41,144,152,142,69,14,104,48,65,55,183,101,116,45,226,57,96] := by
  rw [← slice_slice proofBytes 6192 1024 631 128 (by omega), segmentRead008]
  simp only [slice, segment008, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem sem26Part02_read : slice proofBytes 6823 128 = sem26Part02 := by
  rw [sem26Part02Part0]
  all_goals rfl
def sem26Part03 : Bytes := ([870947876,2103923307,1399660802,2114686255,386544591,1285086979,511121995,412592321,106273103,724192376,2119290814,210268844,190698791,690823757,1457169943,1784548812,1370470590,265208200,566056602,1996920994] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem sem26Part03_canonical : canonical sem26Part03 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem sem26Part03_length : sem26Part03.length = 80 := by
  simp only [sem26Part03, List.flatMap_cons, List.flatMap_nil, List.length_append, ExactLeafFieldCodec.encodeM31_length, List.length_nil]
theorem sem26Part03Part0 : slice proofBytes 6951 80 = octets [36,156,233,51,107,82,103,125,2,33,109,83,47,141,11,126,207,51,10,23,3,223,152,76,75,26,119,30,193,168,151,24,79,153,85,6,120,76,42,43,190,207,81,126,172,114,136,12,39,213,93,11,77,34,45,41,23,166,218,86,204,13,94,106,190,184,175,81,136,193,206,15,154,86,189,33,162,152,6,119] := by
  rw [← slice_slice proofBytes 6192 1024 759 80 (by omega), segmentRead008]
  simp only [slice, segment008, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem sem26Part03_read : slice proofBytes 6951 80 = sem26Part03 := by
  rw [sem26Part03Part0]
  all_goals rfl
def sem26Physical : Bytes := sem26Part00 ++ sem26Part01 ++ sem26Part02 ++ sem26Part03 ++ []
theorem sem26Physical_length : sem26Physical.length = 464 := by
  simp only [sem26Physical, List.length_append, List.length_nil, sem26Part00_length, sem26Part01_length, sem26Part02_length, sem26Part03_length]
theorem sem26Physical_canonical : canonical sem26Physical := by
  unfold sem26Physical
  apply HonestEncodingCanonical.append _ _ sem26Part00_canonical
  apply HonestEncodingCanonical.append _ _ sem26Part01_canonical
  apply HonestEncodingCanonical.append _ _ sem26Part02_canonical
  apply HonestEncodingCanonical.append _ _ sem26Part03_canonical
  simp [canonical]
attribute [local irreducible] sem26Part00 sem26Part01 sem26Part02 sem26Part03
theorem sem26Physical_read : slice proofBytes 6567 464 = sem26Physical := by
  rw [slice_join proofBytes 6567 128 336]
  rw [slice_join proofBytes 6695 128 208]
  rw [slice_join proofBytes 6823 128 80]
  rw [sem26Part00_read, sem26Part01_read, sem26Part02_read, sem26Part03_read]
  simp only [sem26Physical, List.append_nil, List.append_assoc]
theorem sem26HeaderPart0 : slice proofBytes 6562 5 = octets [5,160,3,0,0] := by
  rw [← slice_slice proofBytes 6192 1024 370 5 (by omega), segmentRead008]
  simp only [slice, segment008, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem sem26Header_read : slice proofBytes 6562 5 = header 26 := by
  rw [sem26HeaderPart0]
  all_goals rfl
def sem26Logical : Bytes := header 26 ++ expand 29 sem26Physical
#print axioms sem26Physical_read
end AspisRefine.Pinned
