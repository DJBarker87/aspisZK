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
def scanOpen10BasePart00 : Bytes := ([1831227153,1951622945,54466046,1889451102,155835843,1814291695,64584726,830007931,1971135626,1124735015,432613668,908276276,1356583889,1520702360,1989744962,386450211,38690028,1935322921,4101151,1930950919,657527352,1512527107,1181523163,1544957901,1871430449,1375123240,1840328812,861842088,1641431403,1718220181,620049820,1909643819] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem scanOpen10BasePart00_canonical : canonical scanOpen10BasePart00 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem scanOpen10BasePart00Part0 : slice proofBytes 18375 128 = octets [17,79,38,109,33,103,83,116,254,21,63,3,94,188,158,112,195,221,73,9,239,228,35,108,22,124,217,3,123,234,120,49,138,36,125,117,39,24,10,67,36,41,201,25,52,50,35,54,209,211,219,80,152,19,164,90,66,25,153,118,35,195,8,23,236,92,78,2,41,175,90,115,31,148,62,0,7,249,23,115,56,18,49,39,3,85,39,90,219,156,108,70,205,47,22,92,49,195,139,111,40,183,246,81,108,48,177,109,168,170,94,51,107,65,214,97,149,245,105,102,156,53,245,36,43,218,210,113] := by
  rw [← slice_slice proofBytes 18375 480 0 128 (by omega), segmentRead020]
  simp only [slice, segment020, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem scanOpen10BasePart00_read : slice proofBytes 18375 128 = scanOpen10BasePart00 := by
  rw [scanOpen10BasePart00Part0]
  all_goals rfl
def scanOpen10BasePart01 : Bytes := ([398659573,819923917,706400316,2118091543,1486239607,1179561430,297653823,403046313,117890824,9637197,522714660,1307177689,24582311,1662741391,1646729747,1025966353,1352135603,1047934335,548375560,1668936619,189120345,1800407492,1596151457,896944535,276015046,1438503971,189821015,497840011,1313584019,1362591586,1620625228,1993907286] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem scanOpen10BasePart01_canonical : canonical scanOpen10BasePart01 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem scanOpen10BasePart01Part0 : slice proofBytes 18503 128 = octets [245,15,195,23,205,11,223,48,60,208,26,42,23,131,63,126,119,55,150,88,214,173,78,70,63,214,189,17,169,255,5,24,8,223,6,7,77,13,147,0,36,254,39,31,217,242,233,77,167,24,119,1,143,107,27,99,19,26,39,98,17,1,39,61,179,243,151,80,127,53,118,62,8,140,175,32,171,243,121,99,89,191,69,11,196,9,80,107,161,86,35,95,151,73,118,53,198,167,115,16,35,212,189,85,87,112,80,11,139,111,172,29,147,179,75,78,98,127,55,81,76,199,152,96,86,156,216,118] := by
  rw [← slice_slice proofBytes 18375 480 128 128 (by omega), segmentRead020]
  simp only [slice, segment020, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem scanOpen10BasePart01_read : slice proofBytes 18503 128 = scanOpen10BasePart01 := by
  rw [scanOpen10BasePart01Part0]
  all_goals rfl
def scanOpen10BasePart02 : Bytes := ([1608152433,713433581,1555186295,1030125,1478311474,1175839095,977536424,2092082407,705479849,1758604915,1809473274,1419849410,2092119141,1813211449,192887474,1205695459,1231996670,1219755612,481793867,1894774347,396806107,1739747023,1562404657,108337782,302479939,659914551,110250917,1443443981,1458091381,1755392830,1864438978,1280104918] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem scanOpen10BasePart02_canonical : canonical scanOpen10BasePart02 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem scanOpen10BasePart02Part0 : slice proofBytes 18631 128 = octets [113,117,218,95,237,33,134,42,119,66,178,92,237,183,15,0,50,62,29,88,119,225,21,70,168,5,68,58,231,164,178,124,169,196,12,42,115,46,210,104,250,94,218,107,194,46,161,84,101,52,179,124,57,105,19,108,178,58,127,11,227,115,221,71,254,198,110,73,92,254,179,72,75,151,183,28,75,246,239,112,219,199,166,23,207,110,178,103,49,103,32,93,118,26,117,6,67,122,7,18,55,127,85,39,165,75,146,6,13,53,9,86,117,181,232,86,62,43,161,104,194,20,33,111,214,217,76,76] := by
  rw [← slice_slice proofBytes 18375 480 256 128 (by omega), segmentRead020]
  simp only [slice, segment020, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem scanOpen10BasePart02_read : slice proofBytes 18631 128 = scanOpen10BasePart02 := by
  rw [scanOpen10BasePart02Part0]
  all_goals rfl
def scanOpen10BasePart03 : Bytes := ([967771522,1104075311,384105779,152093719,513482592,1575795822,2132183634,1447450749,485355333,1128399723,318407085,109286690,50714784,1271948297,268611475,747012535,683191679,2095330510,1351535876,1914315167,285196313,465443023,53574334,1144357293,1202084952,1969926380,569164840,557882691,305216091,2123866996,45105193,94653378] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem scanOpen10BasePart03_canonical : canonical scanOpen10BasePart03 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem scanOpen10BasePart03Part0 : slice proofBytes 18759 96 = octets [130,5,175,57,47,218,206,65,51,253,228,22,23,196,16,9,96,31,155,30,110,188,236,93,82,138,22,127,125,88,70,86,69,239,237,28,107,3,66,67,173,129,250,18,34,149,131,6,160,216,5,3,9,100,208,75,147,175,2,16,183,129,134,44,127,173,184,40,206,52,228,124,4,205,142,80,159,33,26,114,25,192,255,16,207,24,190,27,190,122,49,3,173,129,53,68] := by
  rw [← slice_slice proofBytes 18375 480 384 96 (by omega), segmentRead020]
  simp only [slice, segment020, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem scanOpen10BasePart03Part1 : slice proofBytes 18855 32 = octets [88,92,166,71,236,176,106,117,40,196,236,33,67,157,64,33,91,58,49,18,116,163,151,126,41,64,176,2,194,75,164,5] := by
  rw [← slice_slice proofBytes 18855 128 0 32 (by omega), segmentRead021]
  simp only [slice, segment021, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem scanOpen10BasePart03_read : slice proofBytes 18759 128 = scanOpen10BasePart03 := by
  rw [slice_join proofBytes 18759 96 32]
  rw [scanOpen10BasePart03Part0, scanOpen10BasePart03Part1]
  all_goals rfl
def scanOpen10BasePart04 : Bytes := ([911654610,1206566582,620099061,1859804154,393688820,445721177,1612215419,922411512,1859407999,1101766037,585567929,857937158,1039660346,334320917,1910686159,2105622838,2052811767,997060896,295915448,722437407,519271888,1508770890,1924734966,1481795814] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem scanOpen10BasePart04_canonical : canonical scanOpen10BasePart04 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem scanOpen10BasePart04Part0 : slice proofBytes 18887 96 = octets [210,190,86,54,182,190,234,71,245,245,245,36,250,91,218,110,244,54,119,23,89,42,145,26,123,116,24,96,248,225,250,54,127,80,212,110,149,157,171,65,185,14,231,34,6,21,35,51,58,245,247,61,21,85,237,19,207,193,226,113,54,65,129,125,247,107,91,122,32,241,109,59,184,79,163,17,31,133,15,43,208,117,243,30,74,4,238,89,246,31,185,114,230,104,82,88] := by
  rw [← slice_slice proofBytes 18855 128 32 96 (by omega), segmentRead021]
  simp only [slice, segment021, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem scanOpen10BasePart04_read : slice proofBytes 18887 96 = scanOpen10BasePart04 := by
  rw [scanOpen10BasePart04Part0]
  all_goals rfl
attribute [local irreducible] scanOpen10BasePart00 scanOpen10BasePart01 scanOpen10BasePart02 scanOpen10BasePart03 scanOpen10BasePart04
theorem scanOpen10Base_canonical : canonical (slice proofBytes 18375 608) := by
  rw [slice_join proofBytes 18375 128 480]
  rw [slice_join proofBytes 18503 128 352]
  rw [slice_join proofBytes 18631 128 224]
  rw [slice_join proofBytes 18759 128 96]
  rw [scanOpen10BasePart00_read, scanOpen10BasePart01_read, scanOpen10BasePart02_read, scanOpen10BasePart03_read, scanOpen10BasePart04_read]
  apply HonestEncodingCanonical.append _ _ scanOpen10BasePart00_canonical
  apply HonestEncodingCanonical.append _ _ scanOpen10BasePart01_canonical
  apply HonestEncodingCanonical.append _ _ scanOpen10BasePart02_canonical
  apply HonestEncodingCanonical.append _ _ scanOpen10BasePart03_canonical
  exact scanOpen10BasePart04_canonical
#print axioms scanOpen10Base_canonical
end AspisRefine.Pinned
