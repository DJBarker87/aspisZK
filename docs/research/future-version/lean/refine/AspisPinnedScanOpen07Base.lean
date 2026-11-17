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
def scanOpen07BasePart00 : Bytes := ([828838418,1469206739,1472993639,394586548,1078117572,1009632312,1540589070,1678277457,1046769610,1671987087,738887075,1665926145,1232266141,1007388951,1837459806,902868150,2115266004,1368180760,1094278875,856003992,1413058956,560531515,31006883,1565957295,1323105033,956549486,1223054067,643060026,800300810,608800777,1390674549,812838778] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem scanOpen07BasePart00_canonical : canonical scanOpen07BasePart00 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem scanOpen07BasePart00Part0 : slice proofBytes 15879 128 = octets [18,18,103,49,211,80,146,87,103,25,204,87,180,233,132,23,196,196,66,64,56,196,45,60,14,134,211,91,81,123,8,100,202,111,100,62,143,127,168,99,163,133,10,44,1,4,76,99,157,227,114,73,23,137,11,60,94,105,133,109,182,172,208,53,212,101,20,126,24,200,140,81,219,94,57,65,152,149,5,51,140,145,57,84,59,8,105,33,163,32,217,1,175,156,86,93,9,251,220,78,110,201,3,57,243,82,230,72,58,81,84,38,10,159,179,47,9,144,73,36,117,2,228,82,122,239,114,48] := by
  rw [← slice_slice proofBytes 15408 1024 471 128 (by omega), segmentRead017]
  simp only [slice, segment017, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem scanOpen07BasePart00_read : slice proofBytes 15879 128 = scanOpen07BasePart00 := by
  rw [scanOpen07BasePart00Part0]
  all_goals rfl
def scanOpen07BasePart01 : Bytes := ([661459082,1593374012,1242654004,1057956610,1094062268,302676143,1825886441,1687826713,1223206883,2064201175,1515648398,1784109150,133433617,202984801,391562152,1536173310,1381729662,2003607651,2101709402,1796405441,1670196266,1789599530,1478928886,694029352,1733085906,1302329632,2047323268,680812236,549511806,1462730708,1529263832,1284886348] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem scanOpen07BasePart01_canonical : canonical scanOpen07BasePart01 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem scanOpen07BasePart01Part0 : slice proofBytes 16007 128 = octets [138,16,109,39,60,245,248,94,52,101,17,74,2,35,15,63,188,16,54,65,175,120,10,18,233,208,212,108,25,49,154,100,227,167,232,72,215,53,9,123,142,245,86,90,94,88,87,106,17,9,244,7,97,77,25,12,168,195,86,23,254,36,144,91,126,133,91,82,99,160,108,119,90,138,69,125,193,248,18,107,42,44,141,99,42,31,171,106,246,169,38,88,40,12,94,41,210,202,76,103,32,249,159,77,132,172,7,122,204,94,148,40,126,226,192,32,212,127,47,87,216,182,38,91,76,207,149,76] := by
  rw [← slice_slice proofBytes 15408 1024 599 128 (by omega), segmentRead017]
  simp only [slice, segment017, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem scanOpen07BasePart01_read : slice proofBytes 16007 128 = scanOpen07BasePart01 := by
  rw [scanOpen07BasePart01Part0]
  all_goals rfl
def scanOpen07BasePart02 : Bytes := ([1699963546,1572059746,147422824,1582721178,1216040505,1217122210,275406382,1594366995,539421495,1174753529,1877050735,1048483554,1386540266,711382975,2055696768,1429650210,1481721343,567738346,908617965,260182856,1537678930,14503688,1892089872,397226743,1972519222,769009899,2113954916,1860031569,1418797189,1671948840,2050339711,1349000394] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem scanOpen07BasePart02_canonical : canonical scanOpen07BasePart02 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem scanOpen07BasePart02Part0 : slice proofBytes 16135 128 = octets [154,98,83,101,98,186,179,93,104,126,201,8,154,104,86,94,57,78,123,72,162,207,139,72,46,94,106,16,19,28,8,95,55,235,38,32,249,80,5,70,111,133,225,111,226,150,126,62,234,236,164,82,191,215,102,42,128,113,135,122,34,187,54,85,255,69,81,88,234,255,214,33,237,104,40,54,72,19,130,15,82,30,167,91,8,79,221,0,16,0,199,112,247,50,173,23,54,65,146,117,235,40,214,45,100,100,0,126,81,212,221,110,133,32,145,84,40,234,167,99,127,179,53,122,202,28,104,80] := by
  rw [← slice_slice proofBytes 15408 1024 727 128 (by omega), segmentRead017]
  simp only [slice, segment017, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem scanOpen07BasePart02_read : slice proofBytes 16135 128 = scanOpen07BasePart02 := by
  rw [scanOpen07BasePart02Part0]
  all_goals rfl
def scanOpen07BasePart03 : Bytes := ([2001182100,506863115,1747836013,1230153533,475233043,1500593224,731882537,1152938543,1171709530,1724833867,532547515,1815698699,387496641,2076686310,1344025244,635573451,2010369834,259857382,528840709,1103767941,1876584834,2055993379,1940528235,235043226,1103260462,1667007208,104314118,1462680127,972461124,1476501911,1641389186,653958404] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem scanOpen07BasePart03_canonical : canonical scanOpen07BasePart03 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem scanOpen07BasePart03Part0 : slice proofBytes 16263 128 = octets [148,157,71,119,11,30,54,30,109,220,45,104,61,167,82,73,19,123,83,28,72,60,113,89,41,164,159,43,47,114,184,68,90,222,214,69,75,224,206,102,187,7,190,31,11,93,57,108,193,186,24,23,230,183,199,123,156,50,28,80,203,20,226,37,42,207,211,119,230,27,125,15,5,120,133,31,133,41,202,65,130,105,218,111,35,248,139,122,107,28,170,115,154,121,2,14,46,107,194,65,232,130,92,99,6,181,55,6,63,186,46,87,68,148,246,57,151,161,1,88,130,156,213,97,4,157,250,38] := by
  rw [← slice_slice proofBytes 15408 1024 855 128 (by omega), segmentRead017]
  simp only [slice, segment017, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem scanOpen07BasePart03_read : slice proofBytes 16263 128 = scanOpen07BasePart03 := by
  rw [scanOpen07BasePart03Part0]
  all_goals rfl
def scanOpen07BasePart04 : Bytes := ([2012008267,1163804085,1835487455,1433745306,1331148002,1021013457,766546632,1682930582,392013790,305962221,750893099,652882107,485678923,2004970383,2138393975,1569796150,173554512,316031088,772224005,927712359,1188494642,1970827390,1357993428,1678685915] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem scanOpen07BasePart04_canonical : canonical scanOpen07BasePart04 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem scanOpen07BasePart04Part0 : slice proofBytes 16391 41 = octets [75,207,236,119,181,61,94,69,223,80,103,109,154,55,117,85,226,180,87,79,209,109,219,60,200,146,176,45,150,123,79,100,222,167,93,23,237,156,60,18,43] := by
  rw [← slice_slice proofBytes 15408 1024 983 41 (by omega), segmentRead017]
  simp only [slice, segment017, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem scanOpen07BasePart04Part1 : slice proofBytes 16432 55 = octets [184,193,44,187,48,234,38,75,223,242,28,143,107,129,119,119,77,117,127,54,48,145,93,80,59,88,10,112,64,214,18,5,52,7,46,103,196,75,55,50,253,214,70,126,112,120,117,212,85,241,80,219,182,14,100] := by
  rw [← slice_slice proofBytes 16432 1024 0 55 (by omega), segmentRead018]
  simp only [slice, segment018, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem scanOpen07BasePart04_read : slice proofBytes 16391 96 = scanOpen07BasePart04 := by
  rw [slice_join proofBytes 16391 41 55]
  rw [scanOpen07BasePart04Part0, scanOpen07BasePart04Part1]
  all_goals rfl
attribute [local irreducible] scanOpen07BasePart00 scanOpen07BasePart01 scanOpen07BasePart02 scanOpen07BasePart03 scanOpen07BasePart04
theorem scanOpen07Base_canonical : canonical (slice proofBytes 15879 608) := by
  rw [slice_join proofBytes 15879 128 480]
  rw [slice_join proofBytes 16007 128 352]
  rw [slice_join proofBytes 16135 128 224]
  rw [slice_join proofBytes 16263 128 96]
  rw [scanOpen07BasePart00_read, scanOpen07BasePart01_read, scanOpen07BasePart02_read, scanOpen07BasePart03_read, scanOpen07BasePart04_read]
  apply HonestEncodingCanonical.append _ _ scanOpen07BasePart00_canonical
  apply HonestEncodingCanonical.append _ _ scanOpen07BasePart01_canonical
  apply HonestEncodingCanonical.append _ _ scanOpen07BasePart02_canonical
  apply HonestEncodingCanonical.append _ _ scanOpen07BasePart03_canonical
  exact scanOpen07BasePart04_canonical
#print axioms scanOpen07Base_canonical
end AspisRefine.Pinned
