import AspisPinnedSegmentReads
import AspisHonestEncodingCanonical
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option autoImplicit false
noncomputable section
namespace AspisRefine.Pinned
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft
open PinnedCertificates
attribute [local instance] Classical.propDecidable
def scanOpen19BasePart00 : Bytes := ([1983801668,1620385370,245236172,574513339,309769849,1279281994,1537540470,2052184665,292840761,4725508,1495141490,926044248,1237111476,26606344,103595676,992855736,201354188,601461707,1175777297,608701472,428707663,1821627687,44150719,1281561477,432458308,1777492285,1801274406,354474017,482253957,410055169,23263407,1295622726] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem scanOpen19BasePart00_canonical : canonical scanOpen19BasePart00 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem scanOpen19BasePart00Part0 : slice proofBytes 25863 128 = octets [68,105,62,118,90,30,149,96,204,1,158,14,187,96,62,34,121,182,118,18,74,75,64,76,118,1,165,91,89,218,81,122,57,101,116,17,4,27,72,0,114,12,30,89,88,80,50,55,180,210,188,73,8,251,149,1,156,190,44,6,184,198,45,59,204,107,0,12,203,147,217,35,17,240,20,70,32,12,72,36,79,143,141,25,39,213,147,108,191,175,161,2,133,19,99,76,68,202,198,25,61,97,242,105,38,68,93,107,33,216,32,21,133,156,190,28,1,242,112,24,175,248,98,1,70,162,57,77] := by
  rw [← slice_slice proofBytes 25159 1024 704 128 (by omega), segmentRead029]
  simp only [slice, segment029, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem scanOpen19BasePart00_read : slice proofBytes 25863 128 = scanOpen19BasePart00 := by
  rw [scanOpen19BasePart00Part0]
  all_goals rfl
def scanOpen19BasePart01 : Bytes := ([924336311,654954050,2009527368,886382500,419226041,231191067,182413963,1018750352,1701462475,414730673,441597653,546927776,1163600936,1623375323,466899367,1986046164,1975814673,457129400,1762215597,27031745,525666059,1616822775,39789278,1052837203,1016589382,688146061,445895054,134761874,1220255078,121927031,1024506978,943216185] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem scanOpen19BasePart01_canonical : canonical scanOpen19BasePart01 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem scanOpen19BasePart01Part0 : slice proofBytes 25991 128 = octets [183,64,24,55,66,206,9,39,72,244,198,119,164,31,213,52,185,225,252,24,27,178,199,13,139,106,223,10,144,229,184,60,203,65,106,101,177,73,184,24,213,62,82,26,160,116,153,32,40,36,91,69,219,189,194,96,167,81,212,27,212,168,96,118,17,138,196,117,184,61,63,27,173,70,9,105,193,120,156,1,11,7,85,31,247,193,94,96,222,34,95,2,83,5,193,62,70,236,151,60,141,70,4,41,142,209,147,26,146,77,8,8,102,157,187,72,119,117,68,7,98,188,16,61,57,86,56,56] := by
  rw [← slice_slice proofBytes 25159 1024 832 128 (by omega), segmentRead029]
  simp only [slice, segment029, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem scanOpen19BasePart01_read : slice proofBytes 25991 128 = scanOpen19BasePart01 := by
  rw [scanOpen19BasePart01Part0]
  all_goals rfl
def scanOpen19BasePart02 : Bytes := ([2029987398,297824549,1661271991,461872345,1434809102,1491341789,38716480,975476381,980113307,919913180,1846830840,1691687637,1460241527,723380753,1216603233,1956624938,437597800,808931872,667480005,826830377,2090625984,360637392,1502668324,1248574791,1748138084,200383463,1585040679,369670302,1005060766,1132029593,392966825,220482461] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem scanOpen19BasePart02_canonical : canonical scanOpen19BasePart02 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem scanOpen19BasePart02Part0 : slice proofBytes 26119 64 = octets [70,38,255,120,37,113,192,17,183,255,4,99,217,156,135,27,14,115,133,85,221,17,228,88,64,196,78,2,157,150,36,58,155,87,107,58,220,194,212,54,248,102,20,110,213,26,213,100,119,132,9,87,17,234,29,43,97,228,131,72,42,186,159,116] := by
  rw [← slice_slice proofBytes 25159 1024 960 64 (by omega), segmentRead029]
  simp only [slice, segment029, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem scanOpen19BasePart02Part1 : slice proofBytes 26183 64 = octets [104,54,21,26,32,82,55,48,197,239,200,39,41,110,72,49,192,107,156,124,208,227,126,21,36,230,144,89,71,189,107,74,100,120,50,104,231,155,241,11,39,205,121,94,158,184,8,22,158,2,232,59,153,102,121,67,169,50,108,23,157,75,36,13] := by
  rw [← slice_slice proofBytes 26183 1024 0 64 (by omega), segmentRead030]
  simp only [slice, segment030, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem scanOpen19BasePart02_read : slice proofBytes 26119 128 = scanOpen19BasePart02 := by
  rw [slice_join proofBytes 26119 64 64]
  rw [scanOpen19BasePart02Part0, scanOpen19BasePart02Part1]
  all_goals rfl
def scanOpen19BasePart03 : Bytes := ([1913349802,1029168549,193478438,379085554,2092780921,17910298,396264273,1400972143,150157134,2043033276,267822185,94969571,1124236591,1952588466,1887333051,1091644542,385929983,217146829,1287509537,1972186995,985928603,103945987,1471946335,1584520987,1023876542,1534737528,791152525,877064648,1444324196,743644530,1096566307,454284240] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem scanOpen19BasePart03_canonical : canonical scanOpen19BasePart03 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem scanOpen19BasePart03Part0 : slice proofBytes 26247 128 = octets [170,102,11,114,165,221,87,61,38,63,136,11,242,98,152,22,121,77,189,124,26,74,17,1,81,131,158,23,111,35,129,83,78,55,243,8,188,54,198,121,105,164,246,15,227,30,169,5,47,125,2,67,178,34,98,116,187,106,126,112,126,44,17,65,255,210,0,23,205,101,241,12,33,214,189,76,115,47,141,117,155,19,196,58,3,23,50,6,95,30,188,87,27,223,113,94,190,29,7,61,120,60,122,91,141,7,40,47,200,241,70,52,100,163,22,86,114,29,83,44,35,70,92,65,208,211,19,27] := by
  rw [← slice_slice proofBytes 26183 1024 64 128 (by omega), segmentRead030]
  simp only [slice, segment030, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem scanOpen19BasePart03_read : slice proofBytes 26247 128 = scanOpen19BasePart03 := by
  rw [scanOpen19BasePart03Part0]
  all_goals rfl
def scanOpen19BasePart04 : Bytes := ([1375278277,2047814886,1772846432,2020446149,1629536940,1391964467,1891464043,1294415956,1890206571,2104374008,1976187615,246386569,100750986,1546355159,1794916907,2067865389,1586640092,458947903,290612818,871856393,1765646053,1097631150,260490721,2014728051] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem scanOpen19BasePart04_canonical : canonical scanOpen19BasePart04 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem scanOpen19BasePart04Part0 : slice proofBytes 26375 96 = octets [197,20,249,81,230,44,15,122,96,125,171,105,197,143,109,120,172,194,32,97,51,177,247,82,107,115,189,112,84,56,39,77,107,67,170,112,248,50,110,125,223,58,202,117,137,143,175,14,138,86,1,6,215,129,43,92,43,66,252,106,45,31,65,123,220,52,146,94,63,253,90,27,82,102,82,17,9,121,247,51,229,158,61,105,174,133,108,65,225,197,134,15,115,79,22,120] := by
  rw [← slice_slice proofBytes 26183 1024 192 96 (by omega), segmentRead030]
  simp only [slice, segment030, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem scanOpen19BasePart04_read : slice proofBytes 26375 96 = scanOpen19BasePart04 := by
  rw [scanOpen19BasePart04Part0]
  all_goals rfl
attribute [local irreducible] scanOpen19BasePart00 scanOpen19BasePart01 scanOpen19BasePart02 scanOpen19BasePart03 scanOpen19BasePart04
theorem scanOpen19Base_canonical : canonical (slice proofBytes 25863 608) := by
  rw [slice_join proofBytes 25863 128 480]
  rw [slice_join proofBytes 25991 128 352]
  rw [slice_join proofBytes 26119 128 224]
  rw [slice_join proofBytes 26247 128 96]
  rw [scanOpen19BasePart00_read, scanOpen19BasePart01_read, scanOpen19BasePart02_read, scanOpen19BasePart03_read, scanOpen19BasePart04_read]
  apply HonestEncodingCanonical.append _ _ scanOpen19BasePart00_canonical
  apply HonestEncodingCanonical.append _ _ scanOpen19BasePart01_canonical
  apply HonestEncodingCanonical.append _ _ scanOpen19BasePart02_canonical
  apply HonestEncodingCanonical.append _ _ scanOpen19BasePart03_canonical
  exact scanOpen19BasePart04_canonical
#print axioms scanOpen19Base_canonical
end AspisRefine.Pinned
