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
def scanOpen03BasePart00 : Bytes := ([1154089326,1894705351,363970006,1884076949,1193015304,1973833653,1831198308,148834519,1509303836,773758265,303168956,890251005,1826033196,1834717372,933545038,317259902,411444896,1279700315,1173756253,2082646343,71112613,958670552,478029705,1354379152,738068068,952489186,1247243048,722244880,1764242391,683325940,1670365361,1143105067] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem scanOpen03BasePart00_canonical : canonical scanOpen03BasePart00 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem scanOpen03BasePart00Part0 : slice proofBytes 12551 128 = octets [110,1,202,68,199,232,238,112,214,189,177,21,149,187,76,112,8,248,27,71,181,79,166,117,100,222,37,109,215,8,223,8,28,38,246,89,57,157,30,46,188,253,17,18,253,38,16,53,44,14,215,108,188,144,91,109,78,196,164,55,126,0,233,18,160,38,134,24,91,173,70,76,93,25,246,69,71,169,34,124,165,23,61,4,216,38,36,57,137,39,126,28,144,47,186,80,100,6,254,43,226,212,197,56,40,107,87,74,16,149,12,43,215,51,40,105,244,185,186,40,177,192,143,99,43,102,34,68] := by
  rw [← slice_slice proofBytes 12336 1024 215 128 (by omega), segmentRead014]
  simp only [slice, segment014, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem scanOpen03BasePart00_read : slice proofBytes 12551 128 = scanOpen03BasePart00 := by
  rw [scanOpen03BasePart00Part0]
  all_goals rfl
def scanOpen03BasePart01 : Bytes := ([756967886,376303014,1491943168,1770513597,1754612444,194065133,1482263684,1923173262,1768722213,116705199,1879758236,1795311800,670561434,1879160866,22412266,205514914,714326219,250581197,424985385,1095595796,838768012,86260422,1296282259,445088367,2062439985,2101159045,399280971,2059409907,1999641599,1580063602,1522197230,828127838] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem scanOpen03BasePart01_canonical : canonical scanOpen03BasePart01 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem scanOpen03BasePart01Part0 : slice proofBytes 12679 128 = octets [206,105,30,45,166,237,109,22,0,63,237,88,189,228,135,105,220,66,149,104,237,50,145,11,132,140,89,88,142,75,161,114,37,143,108,105,175,199,244,6,156,213,10,112,184,72,2,107,154,244,247,39,34,184,1,112,234,251,85,1,162,232,63,12,203,192,147,42,205,144,239,14,41,195,84,25,20,119,77,65,140,149,254,49,198,58,36,5,147,178,67,77,111,130,135,26,49,86,238,122,133,36,61,125,75,139,204,23,243,25,192,122,255,27,48,119,114,219,45,94,238,226,186,90,94,58,92,49] := by
  rw [← slice_slice proofBytes 12336 1024 343 128 (by omega), segmentRead014]
  simp only [slice, segment014, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem scanOpen03BasePart01_read : slice proofBytes 12679 128 = scanOpen03BasePart01 := by
  rw [scanOpen03BasePart01Part0]
  all_goals rfl
def scanOpen03BasePart02 : Bytes := ([371767664,879974884,953225446,1986493826,549190989,756947465,1132579836,1433509760,685607654,1565276835,1648617238,739398366,647702498,1482037267,700027338,106960991,1405543468,1432205013,1276490150,1815993087,1796564943,1850280561,2145589463,1888965991,1101181229,1900724085,1764395299,1447453990,1076759241,1483488762,1291423646,400993640] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem scanOpen03BasePart02_canonical : canonical scanOpen03BasePart02 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem scanOpen03BasePart02Part0 : slice proofBytes 12807 128 = octets [112,185,40,22,228,89,115,52,230,16,209,56,130,125,103,118,77,253,187,32,9,26,30,45,252,203,129,67,128,159,113,85,230,138,221,40,163,58,76,93,22,231,67,98,222,82,18,44,226,39,155,38,19,24,86,88,202,145,185,41,95,24,96,6,44,228,198,83,213,182,93,85,166,177,21,76,255,218,61,108,207,103,21,107,113,10,73,110,215,24,227,127,103,85,151,112,45,177,162,65,117,191,74,113,35,137,42,105,38,101,70,86,201,10,46,64,250,61,108,88,158,143,249,76,104,173,230,23] := by
  rw [← slice_slice proofBytes 12336 1024 471 128 (by omega), segmentRead014]
  simp only [slice, segment014, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem scanOpen03BasePart02_read : slice proofBytes 12807 128 = scanOpen03BasePart02 := by
  rw [scanOpen03BasePart02Part0]
  all_goals rfl
def scanOpen03BasePart03 : Bytes := ([2094321680,332668718,926249923,2001117741,848787952,608030150,72816783,543087964,1521163407,573147155,991523754,1171972430,656672971,1283994366,1886913395,455425441,1217567695,1338954941,2061188332,1710738076,306491134,1503769605,192076327,1351555324,263158958,1261294584,1117107576,1081601346,304725155,306422044,11030088,912015367] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem scanOpen03BasePart03_canonical : canonical scanOpen03BasePart03 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem scanOpen03BasePart03Part0 : slice proofBytes 12935 128 = octets [16,208,212,124,46,31,212,19,195,115,53,55,45,162,70,119,240,121,151,50,198,205,61,36,143,24,87,4,92,221,94,32,143,28,171,90,19,136,41,34,170,115,25,59,78,225,218,69,203,8,36,39,254,50,136,76,115,3,120,112,161,61,37,27,207,155,146,72,189,212,206,79,236,60,219,122,156,202,247,101,254,174,68,18,5,180,161,89,39,218,114,11,252,24,143,80,174,124,175,15,248,211,45,75,120,181,149,66,66,237,119,64,163,188,41,18,28,161,67,18,72,78,168,0,7,64,92,54] := by
  rw [← slice_slice proofBytes 12336 1024 599 128 (by omega), segmentRead014]
  simp only [slice, segment014, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem scanOpen03BasePart03_read : slice proofBytes 12935 128 = scanOpen03BasePart03 := by
  rw [scanOpen03BasePart03Part0]
  all_goals rfl
def scanOpen03BasePart04 : Bytes := ([439485074,1216486166,545920988,2130553832,344339513,1972355954,653749447,79855231,1699161832,2128729857,1069409232,1114131511,1531714375,1973647976,1570052412,538459207,1496851466,577591794,1608622039,1261554949,2039960141,117215001,1990840805,157555439] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem scanOpen03BasePart04_canonical : canonical scanOpen03BasePart04 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem scanOpen03BasePart04Part0 : slice proofBytes 13063 96 = octets [146,2,50,26,22,27,130,72,220,23,138,32,232,171,253,126,57,52,134,20,114,195,143,117,199,108,247,38,127,126,194,4,232,38,71,101,1,215,225,126,208,227,189,63,55,76,104,66,71,27,76,91,104,122,163,117,60,25,149,93,71,60,24,32,10,36,56,89,242,89,109,34,215,159,225,95,5,205,49,75,77,82,151,121,25,143,252,6,229,209,169,118,239,26,100,9] := by
  rw [← slice_slice proofBytes 12336 1024 727 96 (by omega), segmentRead014]
  simp only [slice, segment014, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem scanOpen03BasePart04_read : slice proofBytes 13063 96 = scanOpen03BasePart04 := by
  rw [scanOpen03BasePart04Part0]
  all_goals rfl
attribute [local irreducible] scanOpen03BasePart00 scanOpen03BasePart01 scanOpen03BasePart02 scanOpen03BasePart03 scanOpen03BasePart04
theorem scanOpen03Base_canonical : canonical (slice proofBytes 12551 608) := by
  rw [slice_join proofBytes 12551 128 480]
  rw [slice_join proofBytes 12679 128 352]
  rw [slice_join proofBytes 12807 128 224]
  rw [slice_join proofBytes 12935 128 96]
  rw [scanOpen03BasePart00_read, scanOpen03BasePart01_read, scanOpen03BasePart02_read, scanOpen03BasePart03_read, scanOpen03BasePart04_read]
  apply HonestEncodingCanonical.append _ _ scanOpen03BasePart00_canonical
  apply HonestEncodingCanonical.append _ _ scanOpen03BasePart01_canonical
  apply HonestEncodingCanonical.append _ _ scanOpen03BasePart02_canonical
  apply HonestEncodingCanonical.append _ _ scanOpen03BasePart03_canonical
  exact scanOpen03BasePart04_canonical
#print axioms scanOpen03Base_canonical
end AspisRefine.Pinned
