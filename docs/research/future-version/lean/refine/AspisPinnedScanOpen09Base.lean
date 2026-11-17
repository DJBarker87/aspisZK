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
def scanOpen09BasePart00 : Bytes := ([1708904764,1072723908,613368148,1777761211,891874541,15348177,22757098,1354959642,1946657582,1645963748,486026816,392013892,1321467057,598517798,593984408,1578041179,1822353660,2095467881,1267460654,1462994848,1533323050,1685348084,2017588415,817631593,698461779,210638712,827883603,960877199,1167319891,253197451,269179978,954663916] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem scanOpen09BasePart00_canonical : canonical scanOpen09BasePart00 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem scanOpen09BasePart00Part0 : slice proofBytes 17543 128 = octets [60,209,219,101,196,119,240,63,84,65,143,36,187,123,246,105,237,236,40,53,209,49,234,0,234,62,91,1,26,11,195,80,46,163,7,116,228,105,27,98,64,46,248,28,68,168,93,23,177,252,195,78,38,168,172,35,152,123,103,35,91,255,14,94,252,232,158,108,105,77,230,124,46,234,139,75,160,135,51,87,42,167,100,91,244,94,116,100,191,244,65,120,105,17,188,48,83,174,161,41,120,23,142,12,83,128,88,49,143,210,69,57,83,227,147,69,139,124,23,15,74,92,11,16,236,3,231,56] := by
  rw [← slice_slice proofBytes 17456 919 87 128 (by omega), segmentRead019]
  simp only [slice, segment019, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem scanOpen09BasePart00_read : slice proofBytes 17543 128 = scanOpen09BasePart00 := by
  rw [scanOpen09BasePart00Part0]
  all_goals rfl
def scanOpen09BasePart01 : Bytes := ([341597061,1018315152,1858419318,1476077460,1144529925,789489362,792073518,932720693,1096331550,356710875,1773699849,84371065,2127830544,970696729,1388911643,1163145299,687522048,52273516,1324217072,1300643303,22309150,303223925,226892355,1495023658,1042890526,1792551515,338417307,1484112534,1684312074,157569973,654391454,2099142543] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem scanOpen09BasePart01_canonical : canonical scanOpen09BasePart01 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem scanOpen09BasePart01Part0 : slice proofBytes 17671 128 = octets [133,91,92,20,144,65,178,60,118,58,197,110,148,39,251,87,5,36,56,68,210,166,14,47,46,21,54,47,53,48,152,55,30,177,88,65,219,249,66,21,9,131,184,105,121,102,7,5,16,30,212,126,25,168,219,57,27,28,201,82,83,48,84,69,0,193,250,40,108,161,29,3,240,242,237,78,231,61,134,77,30,105,84,1,117,212,18,18,67,26,134,13,42,64,28,89,30,63,41,62,91,42,216,106,155,214,43,20,150,194,117,88,10,144,100,100,181,83,100,9,158,56,1,39,143,95,30,125] := by
  rw [← slice_slice proofBytes 17456 919 215 128 (by omega), segmentRead019]
  simp only [slice, segment019, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem scanOpen09BasePart01_read : slice proofBytes 17671 128 = scanOpen09BasePart01 := by
  rw [scanOpen09BasePart01Part0]
  all_goals rfl
def scanOpen09BasePart02 : Bytes := ([1432362874,1253799924,1380565232,1440433620,218812445,1593031483,1903166436,856763986,1584373348,45738517,797465888,416491258,1040564462,620617510,2068830963,90126436,125692700,1509504019,1909401904,50119409,1556098555,998147160,2129578151,2113081146,842258628,1426462818,415327855,1496427774,1040976462,1425224195,1489653207,1216239352] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem scanOpen09BasePart02_canonical : canonical scanOpen09BasePart02 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem scanOpen09BasePart02Part0 : slice proofBytes 17799 128 = octets [122,31,96,85,244,119,187,74,240,192,73,82,212,69,219,85,29,208,10,13,59,187,243,94,228,3,112,113,82,46,17,51,100,158,111,94,21,234,185,2,32,93,136,47,250,38,211,24,238,192,5,62,38,223,253,36,243,218,79,123,100,56,95,5,28,235,125,7,19,52,249,89,48,41,207,113,241,194,252,2,251,45,192,92,88,132,126,59,167,200,238,126,58,15,243,125,196,216,51,50,98,24,6,85,111,102,193,24,254,172,49,89,78,10,12,62,3,50,243,84,215,77,202,88,248,86,126,72] := by
  rw [← slice_slice proofBytes 17456 919 343 128 (by omega), segmentRead019]
  simp only [slice, segment019, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem scanOpen09BasePart02_read : slice proofBytes 17799 128 = scanOpen09BasePart02 := by
  rw [scanOpen09BasePart02Part0]
  all_goals rfl
def scanOpen09BasePart03 : Bytes := ([586193309,436894225,1360404359,636523224,1827557573,2050715220,1607549840,631669738,1767854099,1268842697,832425191,1256887205,1291775558,585594327,177611462,1680433833,896311998,1572664035,2090517029,1534043770,1131366063,1978664099,245877548,1280097250,544870559,790671743,145762146,141680409,576693516,2104250200,1352162124,1170466242] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem scanOpen09BasePart03_canonical : canonical scanOpen09BasePart03 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem scanOpen09BasePart03Part0 : slice proofBytes 17927 128 = octets [157,153,240,34,17,122,10,26,135,31,22,81,216,146,240,37,197,80,238,108,84,110,59,122,144,67,209,95,234,131,166,37,19,80,95,105,201,0,161,75,231,204,157,49,165,147,234,74,70,238,254,76,215,117,231,34,198,34,150,10,169,98,41,100,190,162,108,53,227,242,188,93,37,194,154,124,122,166,111,91,175,70,111,67,163,4,240,117,44,203,167,14,226,187,76,76,159,16,122,32,127,177,32,47,98,39,176,8,25,223,113,8,12,165,95,34,88,79,108,125,76,91,152,80,194,229,195,69] := by
  rw [← slice_slice proofBytes 17456 919 471 128 (by omega), segmentRead019]
  simp only [slice, segment019, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem scanOpen09BasePart03_read : slice proofBytes 17927 128 = scanOpen09BasePart03 := by
  rw [scanOpen09BasePart03Part0]
  all_goals rfl
def scanOpen09BasePart04 : Bytes := ([123043420,504006802,1364801921,1404111395,1989856944,1309955295,482752086,1758827485,1493092429,1977070318,1456204889,1951666246,2102490049,1288569295,1325962268,1978281339,991082425,1370429656,1710592964,82421833,1753629552,283566130,489839188,332637150] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem scanOpen09BasePart04_canonical : canonical scanOpen09BasePart04 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem scanOpen09BasePart04Part0 : slice proofBytes 18055 96 = octets [92,126,85,7,146,136,10,30,129,57,89,81,35,10,177,83,176,206,154,118,223,84,20,78,86,54,198,28,221,147,213,104,77,200,254,88,238,178,215,117,89,236,203,86,70,16,84,116,193,115,81,125,207,1,206,76,28,148,8,79,123,45,234,117,185,183,18,59,216,24,175,81,196,147,245,101,73,168,233,4,112,67,134,104,50,224,230,16,84,90,50,29,222,163,211,19] := by
  rw [← slice_slice proofBytes 17456 919 599 96 (by omega), segmentRead019]
  simp only [slice, segment019, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem scanOpen09BasePart04_read : slice proofBytes 18055 96 = scanOpen09BasePart04 := by
  rw [scanOpen09BasePart04Part0]
  all_goals rfl
attribute [local irreducible] scanOpen09BasePart00 scanOpen09BasePart01 scanOpen09BasePart02 scanOpen09BasePart03 scanOpen09BasePart04
theorem scanOpen09Base_canonical : canonical (slice proofBytes 17543 608) := by
  rw [slice_join proofBytes 17543 128 480]
  rw [slice_join proofBytes 17671 128 352]
  rw [slice_join proofBytes 17799 128 224]
  rw [slice_join proofBytes 17927 128 96]
  rw [scanOpen09BasePart00_read, scanOpen09BasePart01_read, scanOpen09BasePart02_read, scanOpen09BasePart03_read, scanOpen09BasePart04_read]
  apply HonestEncodingCanonical.append _ _ scanOpen09BasePart00_canonical
  apply HonestEncodingCanonical.append _ _ scanOpen09BasePart01_canonical
  apply HonestEncodingCanonical.append _ _ scanOpen09BasePart02_canonical
  apply HonestEncodingCanonical.append _ _ scanOpen09BasePart03_canonical
  exact scanOpen09BasePart04_canonical
#print axioms scanOpen09Base_canonical
end AspisRefine.Pinned
