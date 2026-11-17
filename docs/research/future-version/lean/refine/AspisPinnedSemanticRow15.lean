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
def sem15Part00 : Bytes := ([1668003022,1154582513,1371722088,610473387,402295464,2002856025,491580438,28289043,1768380167,1273776360,1057000256,1318231264,1820864172,892287170,1060306486,257954212,1488601387,1706528791,921916185,1635754671,1478209893,1027204541,183291585,1926379303,1564295074,1697373369,15052495,1688849912,1927813184,1160709775,1319410836,228552207] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem sem15Part00_canonical : canonical sem15Part00 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem sem15Part00_length : sem15Part00.length = 128 := by
  simp only [sem15Part00, List.flatMap_cons, List.flatMap_nil, List.length_append, ExactLeafFieldCodec.encodeM31_length, List.length_nil]
theorem sem15Part00Part0 : slice proofBytes 176 128 = octets [206,180,107,99,241,135,209,68,104,209,194,81,171,21,99,36,168,138,250,23,89,40,97,119,22,236,76,29,19,168,175,1,7,87,103,105,232,72,236,75,64,139,0,63,224,156,146,78,172,46,136,108,194,56,47,53,54,254,50,63,164,17,96,15,43,65,186,88,23,144,183,101,25,83,243,54,175,162,127,97,101,177,27,88,189,229,57,61,193,206,236,10,39,55,210,114,162,63,61,93,185,220,43,101,207,174,229,0,248,205,169,100,64,24,232,114,143,6,47,69,148,156,164,78,15,110,159,13] := by
  rw [← slice_slice proofBytes 48 1024 128 128 (by omega), segmentRead002]
  simp only [slice, segment002, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem sem15Part00_read : slice proofBytes 176 128 = sem15Part00 := by
  rw [sem15Part00Part0]
  all_goals rfl
def sem15Part01 : Bytes := ([1471322616,1818048476,2062498390,1669633829,1895381986,1488853466,897688528,659412579,561669535,1202877345,567915256,1161350667,603245315,363365496,376718434,1799179859,87860272,373721697,924567899,1372412939,1191032223,1874228204,1282766213,362709468,1633354353,1327089124,682648315,1333968904,1595472194,1232378908,2019860475,65480290] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem sem15Part01_canonical : canonical sem15Part01 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem sem15Part01_length : sem15Part01.length = 128 := by
  simp only [sem15Part01, List.flatMap_cons, List.flatMap_nil, List.length_append, ExactLeafFieldCodec.encodeM31_length, List.length_nil]
theorem sem15Part01Part0 : slice proofBytes 304 128 = octets [248,153,178,87,220,55,93,108,86,58,239,122,37,151,132,99,226,59,249,112,218,25,190,88,208,163,129,53,99,214,77,39,159,101,122,33,161,115,178,71,248,178,217,33,11,206,56,69,3,203,244,35,120,132,168,21,98,68,116,22,83,78,61,107,48,164,60,5,97,138,70,22,91,201,27,55,11,92,205,81,159,181,253,70,236,115,182,111,133,117,117,76,220,129,158,21,113,2,91,97,228,197,25,79,251,98,176,40,8,192,130,79,66,249,24,95,28,156,116,73,251,159,100,120,98,38,231,3] := by
  rw [← slice_slice proofBytes 48 1024 256 128 (by omega), segmentRead002]
  simp only [slice, segment002, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem sem15Part01_read : slice proofBytes 304 128 = sem15Part01 := by
  rw [sem15Part01Part0]
  all_goals rfl
def sem15Part02 : Bytes := ([1726733127,1334049074,668365085,1502626212,739302785,75394183,419729176,1355073260,1842750942,124551756,1337272850,1153850514,791428807,1830481535,1451680612,1384137167,633144282,1697913764,788452391,278155246,257408204,1623706921,1765903991,1268697859,39995600,2137374714,808614323,580356236,858618618,238202700,133408158,811911841] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem sem15Part02_canonical : canonical sem15Part02 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem sem15Part02_length : sem15Part02.length = 128 := by
  simp only [sem15Part02, List.flatMap_cons, List.flatMap_nil, List.length_append, ExactLeafFieldCodec.encodeM31_length, List.length_nil]
theorem sem15Part02Part0 : slice proofBytes 432 128 = octets [71,219,235,102,50,249,131,79,29,113,214,39,164,65,144,89,129,221,16,44,135,108,126,4,24,143,4,25,236,198,196,80,222,37,214,109,76,130,108,7,18,42,181,79,146,92,198,68,199,62,44,47,127,238,26,109,100,227,134,86,207,65,128,82,218,3,189,37,164,27,52,101,39,212,254,46,238,79,148,16,204,188,87,15,41,205,199,96,119,142,65,105,3,203,158,75,208,72,98,2,250,191,101,127,179,121,50,48,140,136,151,34,250,122,45,51,76,175,50,14,158,165,243,7,161,202,100,48] := by
  rw [← slice_slice proofBytes 48 1024 384 128 (by omega), segmentRead002]
  simp only [slice, segment002, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem sem15Part02_read : slice proofBytes 432 128 = sem15Part02 := by
  rw [sem15Part02Part0]
  all_goals rfl
def sem15Part03 : Bytes := ([1972830880,1442221224,1363241722,830685272,500120444,2097597013,1321611142,1546298035,1510805991,1113548887,93591698,106765469,295882460,1615713507,1531959710,998092838] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem sem15Part03_canonical : canonical sem15Part03 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem sem15Part03_length : sem15Part03.length = 64 := by
  simp only [sem15Part03, List.flatMap_cons, List.flatMap_nil, List.length_append, ExactLeafFieldCodec.encodeM31_length, List.length_nil]
theorem sem15Part03Part0 : slice proofBytes 560 64 = octets [160,2,151,117,168,140,246,85,250,106,65,81,88,64,131,49,124,59,207,29,85,202,6,125,134,47,198,78,179,162,42,92,231,17,13,90,87,104,95,66,146,24,148,5,157,28,93,6,220,206,162,17,227,212,77,96,158,217,79,91,38,176,125,59] := by
  rw [← slice_slice proofBytes 48 1024 512 64 (by omega), segmentRead002]
  simp only [slice, segment002, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem sem15Part03_read : slice proofBytes 560 64 = sem15Part03 := by
  rw [sem15Part03Part0]
  all_goals rfl
def sem15Physical : Bytes := sem15Part00 ++ sem15Part01 ++ sem15Part02 ++ sem15Part03 ++ []
theorem sem15Physical_length : sem15Physical.length = 448 := by
  simp only [sem15Physical, List.length_append, List.length_nil, sem15Part00_length, sem15Part01_length, sem15Part02_length, sem15Part03_length]
theorem sem15Physical_canonical : canonical sem15Physical := by
  unfold sem15Physical
  apply HonestEncodingCanonical.append _ _ sem15Part00_canonical
  apply HonestEncodingCanonical.append _ _ sem15Part01_canonical
  apply HonestEncodingCanonical.append _ _ sem15Part02_canonical
  apply HonestEncodingCanonical.append _ _ sem15Part03_canonical
  simp [canonical]
attribute [local irreducible] sem15Part00 sem15Part01 sem15Part02 sem15Part03
theorem sem15Physical_read : slice proofBytes 176 448 = sem15Physical := by
  rw [slice_join proofBytes 176 128 320]
  rw [slice_join proofBytes 304 128 192]
  rw [slice_join proofBytes 432 128 64]
  rw [sem15Part00_read, sem15Part01_read, sem15Part02_read, sem15Part03_read]
  simp only [sem15Physical, List.append_nil, List.append_assoc]
theorem sem15HeaderPart0 : slice proofBytes 171 5 = octets [2,128,3,0,0] := by
  rw [← slice_slice proofBytes 48 1024 123 5 (by omega), segmentRead002]
  simp only [slice, segment002, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem sem15Header_read : slice proofBytes 171 5 = header 15 := by
  rw [sem15HeaderPart0]
  all_goals rfl
def sem15Logical : Bytes := header 15 ++ expand 28 sem15Physical
#print axioms sem15Physical_read
end AspisRefine.Pinned
