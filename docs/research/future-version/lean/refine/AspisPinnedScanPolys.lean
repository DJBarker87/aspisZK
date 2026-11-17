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
def scanPolysPart00 : Bytes := ([1149139813,993817140,1289251705,294433471,1101165186,1152899332,1444545812,674489647,649123668,96431614,631236611,1175431640,799150538,509074271,1573139600,349068507,1322076744,1346271735,1361397419,1231492343,1917487225,1287159890,115129920,5817998,652741334,950948763,1330758602,125128538,1518558381,2009980003,1634187385,1971556666] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem scanPolysPart00_canonical : canonical scanPolysPart00 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem scanPolysPart00Part0 : slice proofBytes 7783 128 = octets [101,123,126,68,52,114,60,59,121,107,216,76,191,178,140,17,130,114,162,65,4,217,183,68,20,5,26,86,47,229,51,40,84,215,176,38,254,109,191,5,3,232,159,37,216,169,15,70,202,17,162,47,95,219,87,30,144,52,196,93,219,92,206,20,72,74,205,78,247,121,62,80,171,70,37,81,247,20,103,73,121,136,74,114,82,128,184,76,64,190,220,6,142,198,88,0,214,10,232,38,155,83,174,56,202,195,81,79,90,79,117,7,173,92,131,90,99,220,205,119,121,184,103,97,58,145,131,117] := by
  rw [← slice_slice proofBytes 7216 1024 567 128 (by omega), segmentRead009]
  simp only [slice, segment009, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem scanPolysPart00_read : slice proofBytes 7783 128 = scanPolysPart00 := by
  rw [scanPolysPart00Part0]
  all_goals rfl
def scanPolysPart01 : Bytes := ([1008517000,88923538,1786430160,1356486103,1125181089,401558572,1732879017,171356471,1061531124,1627379759,2111513655,1659348454,1295048588,2074129916,403131554,960762825,1268461932,1260100224,1314548057,1023062711,535940467,529694980,1730028110,1537144353,1213667367,813612957,1407149891,1066313972,1402109752,1212378485,230946242,1892204200] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem scanPolysPart01_canonical : canonical scanPolysPart01 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem scanPolysPart01Part0 : slice proofBytes 7911 128 = octets [136,191,28,60,146,221,76,5,208,194,122,106,215,85,218,80,161,230,16,67,44,76,239,23,169,162,73,103,55,177,54,10,244,173,69,63,47,216,255,96,55,36,219,125,230,165,231,98,140,223,48,77,252,181,160,123,162,76,7,24,201,19,68,57,108,49,155,75,128,154,27,75,89,105,90,78,183,178,250,60,115,205,241,31,4,129,146,31,78,34,30,103,33,246,158,91,39,24,87,72,157,191,126,48,67,103,223,83,244,168,142,63,56,127,146,83,117,109,67,72,194,245,195,13,168,190,200,112] := by
  rw [← slice_slice proofBytes 7216 1024 695 128 (by omega), segmentRead009]
  simp only [slice, segment009, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem scanPolysPart01_read : slice proofBytes 7911 128 = scanPolysPart01 := by
  rw [scanPolysPart01Part0]
  all_goals rfl
def scanPolysPart02 : Bytes := ([2002895451,953660078,557004559,920382345,1892417994,1292801089,1711431510,1448758410,1880912690,660280061,1186833777,297197628,922682951,1337023565,545965685,366803473,1362666293,911857269,1552563394,149296628,952313246,2120128743,646266367,770823197,826798254,1904578664,1291927052,1994897758,289426841,727445281,869799204,1927009626] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem scanPolysPart02_canonical : canonical scanPolysPart02 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem scanPolysPart02Part0 : slice proofBytes 8039 128 = octets [91,194,97,119,174,178,215,56,15,55,51,33,137,235,219,54,202,1,204,112,65,148,14,77,86,95,2,102,138,76,90,86,50,115,28,112,253,18,91,39,113,165,189,70,60,224,182,17,71,6,255,54,77,92,177,79,117,198,138,32,17,250,220,21,53,163,56,81,117,214,89,54,194,60,138,92,244,21,230,8,158,37,195,56,231,152,94,126,255,61,133,38,29,212,241,45,174,240,71,49,104,144,133,113,12,62,1,77,94,185,231,118,153,77,64,17,33,239,91,43,36,21,216,51,90,213,219,114] := by
  rw [← slice_slice proofBytes 7216 1024 823 128 (by omega), segmentRead009]
  simp only [slice, segment009, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem scanPolysPart02_read : slice proofBytes 8039 128 = scanPolysPart02 := by
  rw [scanPolysPart02Part0]
  all_goals rfl
def scanPolysPart03 : Bytes := ([701766016,1786921711,929497062,45896138,1452004862,952601227,536486153,158584055,1734560868,546381972,1639882131,1252371562,893595628,1094481224,76206554,443509071,569767527,1427717573,1504072235,766459532,1136083084,527494939,376967863,1273957856,40985726,2077261552,815186184,1221210842,1266598038,1679999064,600855812,1700107522] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem scanPolysPart03_canonical : canonical scanPolysPart03 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem scanPolysPart03Part0 : slice proofBytes 8167 73 = octets [128,25,212,41,239,66,130,106,230,255,102,55,202,81,188,2,254,213,139,86,139,138,199,56,9,33,250,31,247,204,115,9,100,76,99,103,148,32,145,32,147,157,190,97,106,172,165,74,236,47,67,53,72,117,60,65,218,209,138,4,79,105,111,26,103,246,245,33,197,61,25,85,43] := by
  rw [← slice_slice proofBytes 7216 1024 951 73 (by omega), segmentRead009]
  simp only [slice, segment009, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem scanPolysPart03Part1 : slice proofBytes 8240 55 = octets [82,166,89,140,62,175,45,140,64,183,67,27,239,112,31,183,18,120,22,224,13,239,75,126,100,113,2,240,126,208,123,8,193,150,48,218,50,202,72,150,192,126,75,88,192,34,100,4,85,208,35,2,149,85,101] := by
  rw [← slice_slice proofBytes 8240 1024 0 55 (by omega), segmentRead010]
  simp only [slice, segment010, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem scanPolysPart03_read : slice proofBytes 8167 128 = scanPolysPart03 := by
  rw [slice_join proofBytes 8167 73 55]
  rw [scanPolysPart03Part0, scanPolysPart03Part1]
  all_goals rfl
def scanPolysPart04 : Bytes := ([1738068416,1038636041,1981653355,1620136026,1954754734,1932749779,1253966448,1154563041,81466254,1563301421,217830750,1781109876,1736384049,144298571,839653157,1077327547,1706684148,921988922,1154085551,662839737,1908473997,360723301,765506805,1449232563,791729310,1099013888,1545474896,546014370,1055382302,600854957,2017071000,1058194325] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem scanPolysPart04_canonical : canonical scanPolysPart04 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem scanPolysPart04Part0 : slice proofBytes 8295 128 = octets [192,209,152,103,9,84,232,61,107,161,29,118,90,80,145,96,174,48,131,116,211,107,51,115,112,2,190,74,225,59,209,68,142,19,219,4,45,22,46,93,94,213,251,12,116,148,41,106,49,30,127,103,75,210,153,8,37,23,12,50,187,182,54,64,244,238,185,101,58,111,244,54,175,242,201,68,185,33,130,39,141,0,193,113,101,51,128,21,245,180,160,45,179,136,97,86,158,212,48,47,0,159,129,65,80,19,30,92,162,132,139,32,30,219,231,62,173,81,208,35,152,15,58,120,149,195,18,63] := by
  rw [← slice_slice proofBytes 8240 1024 55 128 (by omega), segmentRead010]
  simp only [slice, segment010, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem scanPolysPart04_read : slice proofBytes 8295 128 = scanPolysPart04 := by
  rw [scanPolysPart04Part0]
  all_goals rfl
def scanPolysPart05 : Bytes := ([2040755468,716815140,1477303637,773613905,1592352310,281416948,631311106,1835926509,957752921,125264841,891846573,610486465,2109076135,49218582,372688874,8561597,1739234899,1697759587,959978287,1273913376,1086921205,2138272825,1925879882,1533915518,751593879,808070751,1584866399,35810466,1361495387,1063123509,215986458,1841095909] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem scanPolysPart05_canonical : canonical scanPolysPart05 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem scanPolysPart05Part0 : slice proofBytes 8423 128 = octets [12,117,163,121,36,187,185,42,85,221,13,88,81,105,28,46,54,94,233,94,244,20,198,16,2,11,161,37,237,3,110,109,89,38,22,57,201,99,119,7,173,127,40,53,193,72,99,36,167,242,181,125,22,4,239,2,234,199,54,22,189,163,130,0,83,158,170,103,99,193,49,101,47,27,56,57,32,96,238,75,245,25,201,64,57,116,115,127,74,152,202,114,126,177,109,91,151,105,204,44,95,46,42,48,95,36,119,94,162,108,34,2,91,197,38,81,53,250,93,63,26,177,223,12,229,228,188,109] := by
  rw [← slice_slice proofBytes 8240 1024 183 128 (by omega), segmentRead010]
  simp only [slice, segment010, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem scanPolysPart05_read : slice proofBytes 8423 128 = scanPolysPart05 := by
  rw [scanPolysPart05Part0]
  all_goals rfl
def scanPolysPart06 : Bytes := ([1240286347,673037698,1145852876,1041509897,748559103,1277064078,817980808,343424958,1211672466,2007098220,1990770429,1774169198,175930457,1287461035,641631008,1061682432,756028143,1888813554,1972575303,2070576874,666077865,1433541773,1072857355,967758545,1427230089,1648723266,2446663,1517011596,2000549500,628428508,932028528,208088860] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem scanPolysPart06_canonical : canonical scanPolysPart06 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem scanPolysPart06Part0 : slice proofBytes 8551 128 = octets [139,68,237,73,130,189,29,40,204,83,76,68,9,46,20,62,255,26,158,44,142,115,30,76,136,101,193,48,190,63,120,20,146,167,56,72,108,227,161,119,253,190,168,118,110,172,191,105,89,124,124,10,171,24,189,76,32,131,62,38,0,253,71,63,239,18,16,45,242,1,149,112,71,28,147,117,234,126,106,123,169,138,179,39,141,28,114,85,11,129,242,63,209,210,174,57,137,205,17,85,66,133,69,98,71,85,37,0,140,194,107,90,124,246,61,119,220,14,117,37,112,160,141,55,28,47,103,12] := by
  rw [← slice_slice proofBytes 8240 1024 311 128 (by omega), segmentRead010]
  simp only [slice, segment010, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem scanPolysPart06_read : slice proofBytes 8551 128 = scanPolysPart06 := by
  rw [scanPolysPart06Part0]
  all_goals rfl
def scanPolysPart07 : Bytes := ([1365805159,507202732,734531367,1262848629,1131543424,67322234,1552721576,1738479331,1400394723,422684986,1748176610,103254916,107062810,1179612014,1103261431,804441243,1353093512,731853579,67160740,1619860889,236269217,1263539210,832904608,769335086,2032020984,1186504707,368739285,347985122,1258351098,1129109443,119468654,1066674864] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem scanPolysPart07_canonical : canonical scanPolysPart07 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem scanPolysPart07Part0 : slice proofBytes 8679 128 = octets [103,136,104,81,172,76,59,30,39,15,200,43,117,138,69,75,128,251,113,67,122,65,3,4,168,166,140,92,227,22,159,103,227,83,120,83,58,169,49,25,226,14,51,104,132,139,39,6,26,166,97,6,110,115,79,70,247,110,194,65,155,204,242,47,136,145,166,80,11,51,159,43,164,202,0,4,153,29,141,96,161,46,21,14,10,20,80,75,160,29,165,49,46,31,219,45,248,45,30,121,3,160,184,70,213,131,250,21,226,212,189,20,250,233,0,75,195,215,76,67,110,242,30,7,176,42,148,63] := by
  rw [← slice_slice proofBytes 8240 1024 439 128 (by omega), segmentRead010]
  simp only [slice, segment010, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem scanPolysPart07_read : slice proofBytes 8679 128 = scanPolysPart07 := by
  rw [scanPolysPart07Part0]
  all_goals rfl
def scanPolysPart08 : Bytes := ([919343220,499620580,1936402594,675935549,1080748348,573538804,1303715547,1571772747,1077550674,1865434086,1617690904,189370635,1377716938,1338708756,227398819,1443889058,1339962493,1073833835,520806336,1910940601,598849932,1244099351,2020040453,2037057138,770888467,789102194,1194338439,133011904,1639320894,179525265,1889270345,1780791738] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem scanPolysPart08_canonical : canonical scanPolysPart08 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem scanPolysPart08Part0 : slice proofBytes 8807 128 = octets [116,16,204,54,228,154,199,29,162,40,107,115,61,245,73,40,60,233,106,64,244,129,47,34,219,30,181,77,75,89,175,93,82,30,58,64,230,67,48,111,24,1,108,96,11,145,73,11,202,74,30,82,20,19,203,79,163,212,141,13,162,255,15,86,125,52,222,79,107,103,1,64,192,223,10,31,185,163,230,113,140,185,177,35,23,115,39,74,5,95,103,120,114,6,107,121,19,211,242,45,114,190,8,47,135,40,48,71,192,153,237,7,62,13,182,97,145,86,179,10,73,250,155,112,186,185,36,106] := by
  rw [← slice_slice proofBytes 8240 1024 567 128 (by omega), segmentRead010]
  simp only [slice, segment010, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem scanPolysPart08_read : slice proofBytes 8807 128 = scanPolysPart08 := by
  rw [scanPolysPart08Part0]
  all_goals rfl
def scanPolysPart09 : Bytes := ([1958184019,1834450816,1665574902,1894693592,1896311131,662530775,324417899,1624795963,1004505928,1022597149,1565631316,1432639353,1457205385,158525068,1613242693,976766208,1773492390,1851153202,1624910221,909678176,2081799927,1049870639,1464528567,94345376,965491571,1577915901,90082722,1860944331,981936563,583530391,400888017,390354927] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem scanPolysPart09_canonical : canonical scanPolysPart09 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem scanPolysPart09Part0 : slice proofBytes 8935 128 = octets [83,132,183,116,128,127,87,109,246,167,70,99,216,186,238,112,91,105,7,113,215,106,125,39,107,57,86,19,59,107,216,96,72,139,223,59,29,152,243,60,84,163,81,93,121,87,100,85,137,48,219,86,140,230,114,9,69,33,40,96,0,69,56,58,166,88,181,105,50,91,86,110,141,41,218,96,96,150,56,54,247,190,21,124,47,193,147,62,183,238,74,87,160,152,159,5,115,59,140,57,253,21,13,94,162,141,94,5,203,193,235,110,179,41,135,58,151,247,199,34,209,16,229,23,239,87,68,23] := by
  rw [← slice_slice proofBytes 8240 1024 695 128 (by omega), segmentRead010]
  simp only [slice, segment010, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem scanPolysPart09_read : slice proofBytes 8935 128 = scanPolysPart09 := by
  rw [scanPolysPart09Part0]
  all_goals rfl
def scanPolysPart10 : Bytes := ([1472111981,135957766,700456534,1921974776,1274128909,1677442717,949319292,707987642,695333426,1459316988,1376598833,2061015321,1079705427,1111491005,1442601209,1057885874,773225407,536336896,1832688748,694768904,178865529,179821784,1259195074,2106577592,97059888,1029978200,684868367,976842103,2067396965,1332387641,1084141282,1404862811] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem scanPolysPart10_canonical : canonical scanPolysPart10 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem scanPolysPart10Part0 : slice proofBytes 9063 128 = octets [109,165,190,87,6,141,26,8,86,30,192,41,248,1,143,114,13,170,241,75,157,190,251,99,124,118,149,56,186,8,51,42,50,242,113,41,252,104,251,86,49,59,13,82,25,153,216,122,83,255,90,64,189,1,64,66,249,88,252,85,178,14,14,63,191,123,22,46,0,218,247,31,108,156,60,109,8,85,105,41,121,69,169,10,216,220,183,10,194,202,13,75,184,210,143,125,48,4,201,5,88,56,100,61,15,67,210,40,119,109,57,58,101,249,57,123,57,159,106,79,226,174,158,64,91,129,188,83] := by
  rw [← slice_slice proofBytes 8240 1024 823 128 (by omega), segmentRead010]
  simp only [slice, segment010, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem scanPolysPart10_read : slice proofBytes 9063 128 = scanPolysPart10 := by
  rw [scanPolysPart10Part0]
  all_goals rfl
def scanPolysPart11 : Bytes := ([1699573066,1829985965,1037842756,1048156995,495356252,1641777978,2106411162,827264285,654256867,1416688936,190582695,1719892130,2022121743,182689139,1423723770,1484067363,588560971,1983147768,828165522,132028568,1093531756,2016444521,874627610,1900437752,304505542,569595373,1126667917,1742760777,2052679802,970299213,2121408984,1852620772] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem scanPolysPart11_canonical : canonical scanPolysPart11 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem scanPolysPart11Part0 : slice proofBytes 9191 73 = octets [74,109,77,101,173,94,19,109,68,57,220,61,67,155,121,62,92,137,134,29,58,139,219,97,154,72,141,125,29,13,79,49,227,42,255,38,40,245,112,84,167,15,92,11,162,120,131,102,15,33,135,120,115,157,227,10,250,76,220,84,35,18,117,88,75,186,20,35,248,110,52,118,146] := by
  rw [← slice_slice proofBytes 8240 1024 951 73 (by omega), segmentRead010]
  simp only [slice, segment010, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem scanPolysPart11Part1 : slice proofBytes 9264 55 = octets [205,92,49,152,152,222,7,108,248,45,65,105,128,48,120,26,194,33,52,248,96,70,113,198,98,38,18,237,85,243,33,141,150,39,67,73,107,224,103,122,104,89,122,77,151,213,57,216,33,114,126,228,191,108,110] := by
  rw [← slice_slice proofBytes 9264 1024 0 55 (by omega), segmentRead011]
  simp only [slice, segment011, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem scanPolysPart11_read : slice proofBytes 9191 128 = scanPolysPart11 := by
  rw [slice_join proofBytes 9191 73 55]
  rw [scanPolysPart11Part0, scanPolysPart11Part1]
  all_goals rfl
def scanPolysPart12 : Bytes := ([3437992,831071894,2089413953,1804944823,557041174,557859801,1525194956,653704742,1327547215,1198723222,1626757231,1539824390,917129150,1477045477,1691691957,647484010,181495091,1917637105,1800899294,432504816,181186600,268396836,1557560603,1348734091,878102572,1824698862,588449883,976673936,1935660151,432607327,1589278674,1719400223] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem scanPolysPart12_canonical : canonical scanPolysPart12 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem scanPolysPart12Part0 : slice proofBytes 9319 128 = octets [168,117,52,0,150,38,137,49,65,237,137,124,183,69,149,107,22,198,51,33,217,67,64,33,204,160,232,90,38,190,246,38,79,195,32,79,150,16,115,71,111,88,246,96,6,219,199,91,190,71,170,54,229,236,9,88,181,43,213,100,106,210,151,38,51,101,209,10,241,209,76,114,222,138,87,107,240,127,199,25,40,176,204,10,36,105,255,15,27,125,214,92,139,12,100,80,44,200,86,52,238,177,194,108,91,8,19,35,144,220,54,58,119,212,95,115,95,16,201,25,210,119,186,94,31,247,123,102] := by
  rw [← slice_slice proofBytes 9264 1024 55 128 (by omega), segmentRead011]
  simp only [slice, segment011, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem scanPolysPart12_read : slice proofBytes 9319 128 = scanPolysPart12 := by
  rw [scanPolysPart12Part0]
  all_goals rfl
def scanPolysPart13 : Bytes := ([1897859934,1013484353,991383237,885856602,900455215,488174219,1228912004,1510512964,1592261697,61738824,1565083106,77946543,938268265,953093326,1649156379,497586824,1640131817,189315871,550290793,1859592344,626169717,439822314,1890981756,859698715,1302875526,934732730,698845500,1146617063,597313715,1779758593,1722077052,1102277409] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem scanPolysPart13_canonical : canonical scanPolysPart13 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem scanPolysPart13Part0 : slice proofBytes 9447 128 = octets [94,11,31,113,65,139,104,60,197,78,23,59,90,25,205,52,47,219,171,53,139,242,24,29,132,181,63,73,68,153,8,90,65,252,231,94,72,15,174,3,226,69,73,93,175,94,165,4,105,214,236,55,206,12,207,56,27,33,76,98,136,146,168,29,233,108,194,97,31,187,72,11,105,197,204,32,152,32,215,110,117,151,82,37,234,39,55,26,124,23,182,112,27,246,61,51,134,77,168,77,186,227,182,55,60,137,167,41,231,252,87,68,179,72,154,35,1,246,20,106,124,207,164,102,33,107,179,65] := by
  rw [← slice_slice proofBytes 9264 1024 183 128 (by omega), segmentRead011]
  simp only [slice, segment011, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem scanPolysPart13_read : slice proofBytes 9447 128 = scanPolysPart13 := by
  rw [scanPolysPart13Part0]
  all_goals rfl
def scanPolysPart14 : Bytes := ([586924800,1377695922,325141626,1964622932,1501305823,1360114342,938685863,1726292752,1729631629,1975984695,467054622,1860482885,712707596,907524256,642022818,1288910147,1233431217,770320347,296381319,130711738,1626102696,179322177,1006726690,1818054735,1258828241,1939959230,1850357758,1336006516,73321534,1793716322,799233515,500617635] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem scanPolysPart14_canonical : canonical scanPolysPart14 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem scanPolysPart14Part0 : slice proofBytes 9575 128 = octets [0,195,251,34,178,248,29,82,122,68,97,19,84,196,25,117,223,27,124,89,166,178,17,81,167,53,243,55,16,35,229,102,141,21,24,103,55,34,199,117,30,176,214,27,69,183,228,110,12,14,123,42,160,184,23,54,162,125,68,38,67,53,211,76,177,170,132,73,219,39,234,45,135,107,170,17,186,128,202,7,168,91,236,96,65,61,176,10,34,110,1,60,79,80,93,108,209,49,8,75,190,109,161,115,254,55,74,110,116,215,161,79,62,204,94,4,98,240,233,106,235,85,163,47,163,209,214,29] := by
  rw [← slice_slice proofBytes 9264 1024 311 128 (by omega), segmentRead011]
  simp only [slice, segment011, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem scanPolysPart14_read : slice proofBytes 9575 128 = scanPolysPart14 := by
  rw [scanPolysPart14Part0]
  all_goals rfl
def scanPolysPart15 : Bytes := ([1580943388,847150595,933493053,1665921149,192178774,494935171,1063671361,2136126097,2026615258,1349724939,646327374,191484995,1347318141,1997866085,2125028805,1540710641,903084279,1434180133,2016368744,570529293,939267574,739215321,923820497,911424067,750890526,2056811945,1172644005,256225607,1486534926,1124832238,110081123,294948549] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem scanPolysPart15_canonical : canonical scanPolysPart15 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem scanPolysPart15Part0 : slice proofBytes 9703 128 = octets [28,72,59,94,3,126,126,50,61,249,163,55,125,240,75,99,86,106,116,11,131,28,128,29,65,86,102,63,145,178,82,127,218,177,203,120,11,43,115,80,78,44,134,38,67,212,105,11,125,113,78,80,101,4,21,119,197,93,169,126,241,96,213,91,247,248,211,53,37,218,123,85,104,88,47,120,13,150,1,34,246,21,252,55,217,135,15,44,209,97,16,55,67,58,83,54,30,174,193,44,169,117,152,122,165,32,229,69,71,177,69,15,14,185,154,88,238,147,11,67,99,180,143,6,197,142,148,17] := by
  rw [← slice_slice proofBytes 9264 1024 439 128 (by omega), segmentRead011]
  simp only [slice, segment011, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem scanPolysPart15_read : slice proofBytes 9703 128 = scanPolysPart15 := by
  rw [scanPolysPart15Part0]
  all_goals rfl
def scanPolysPart16 : Bytes := ([1872533969,1705733611,332232435,260704632,1979911412,1286223411,2039816679,1787653285,922278865,1324991809,1249854805,904317839,2113865559,1300060568,100017089,2028993762,1392561343,462937713,362938346,1686835687,79801046,1812202781,437866733,131412183,1048225283,566912653,422006833,857647012,404532783,1625677519,1380713545,1934286288] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem scanPolysPart16_canonical : canonical scanPolysPart16 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem scanPolysPart16Part0 : slice proofBytes 9831 128 = octets [209,153,156,111,235,109,171,101,243,118,205,19,120,9,138,15,244,12,3,118,51,54,170,76,231,33,149,121,165,108,141,106,209,219,248,54,65,197,249,78,85,69,127,74,143,203,230,53,87,7,255,125,152,89,125,77,193,35,246,5,226,252,239,120,191,204,0,83,113,222,151,27,234,255,161,21,231,17,139,100,214,170,193,4,29,5,4,108,237,80,25,26,215,48,213,7,3,166,122,62,141,102,202,33,49,80,39,25,164,167,30,51,47,174,28,24,207,222,229,96,73,4,76,82,208,221,74,115] := by
  rw [← slice_slice proofBytes 9264 1024 567 128 (by omega), segmentRead011]
  simp only [slice, segment011, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem scanPolysPart16_read : slice proofBytes 9831 128 = scanPolysPart16 := by
  rw [scanPolysPart16Part0]
  all_goals rfl
def scanPolysPart17 : Bytes := ([379945446,565465623,1186479859,1113874840,2047470627,1185494922,238835888,1128623140,854945702,941065007,1023041188,1402387984,1060180522,960615987,1540585618,1851075825,32228253,2052381846,1573135816,1915509097,317914350,219372887,1175271043,1147703641] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem scanPolysPart17_canonical : canonical scanPolysPart17 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem scanPolysPart17Part0 : slice proofBytes 9959 96 = octets [230,129,165,22,23,82,180,33,243,62,184,70,152,97,100,66,35,236,9,122,138,55,169,70,176,88,60,14,36,108,69,67,166,111,245,50,47,131,23,56,164,94,250,60,16,190,150,83,42,18,49,63,51,214,65,57,146,120,211,91,241,44,85,110,157,195,235,1,150,220,84,122,200,37,196,93,105,89,44,114,238,252,242,18,87,93,19,13,131,54,13,70,89,145,104,68] := by
  rw [← slice_slice proofBytes 9264 1024 695 96 (by omega), segmentRead011]
  simp only [slice, segment011, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem scanPolysPart17_read : slice proofBytes 9959 96 = scanPolysPart17 := by
  rw [scanPolysPart17Part0]
  all_goals rfl
attribute [local irreducible] scanPolysPart00 scanPolysPart01 scanPolysPart02 scanPolysPart03 scanPolysPart04 scanPolysPart05 scanPolysPart06 scanPolysPart07 scanPolysPart08 scanPolysPart09 scanPolysPart10 scanPolysPart11 scanPolysPart12 scanPolysPart13 scanPolysPart14 scanPolysPart15 scanPolysPart16 scanPolysPart17
theorem scanPolys_canonical : canonical (slice proofBytes 7783 2272) := by
  rw [slice_join proofBytes 7783 128 2144]
  rw [slice_join proofBytes 7911 128 2016]
  rw [slice_join proofBytes 8039 128 1888]
  rw [slice_join proofBytes 8167 128 1760]
  rw [slice_join proofBytes 8295 128 1632]
  rw [slice_join proofBytes 8423 128 1504]
  rw [slice_join proofBytes 8551 128 1376]
  rw [slice_join proofBytes 8679 128 1248]
  rw [slice_join proofBytes 8807 128 1120]
  rw [slice_join proofBytes 8935 128 992]
  rw [slice_join proofBytes 9063 128 864]
  rw [slice_join proofBytes 9191 128 736]
  rw [slice_join proofBytes 9319 128 608]
  rw [slice_join proofBytes 9447 128 480]
  rw [slice_join proofBytes 9575 128 352]
  rw [slice_join proofBytes 9703 128 224]
  rw [slice_join proofBytes 9831 128 96]
  rw [scanPolysPart00_read, scanPolysPart01_read, scanPolysPart02_read, scanPolysPart03_read, scanPolysPart04_read, scanPolysPart05_read, scanPolysPart06_read, scanPolysPart07_read, scanPolysPart08_read, scanPolysPart09_read, scanPolysPart10_read, scanPolysPart11_read, scanPolysPart12_read, scanPolysPart13_read, scanPolysPart14_read, scanPolysPart15_read, scanPolysPart16_read, scanPolysPart17_read]
  apply HonestEncodingCanonical.append _ _ scanPolysPart00_canonical
  apply HonestEncodingCanonical.append _ _ scanPolysPart01_canonical
  apply HonestEncodingCanonical.append _ _ scanPolysPart02_canonical
  apply HonestEncodingCanonical.append _ _ scanPolysPart03_canonical
  apply HonestEncodingCanonical.append _ _ scanPolysPart04_canonical
  apply HonestEncodingCanonical.append _ _ scanPolysPart05_canonical
  apply HonestEncodingCanonical.append _ _ scanPolysPart06_canonical
  apply HonestEncodingCanonical.append _ _ scanPolysPart07_canonical
  apply HonestEncodingCanonical.append _ _ scanPolysPart08_canonical
  apply HonestEncodingCanonical.append _ _ scanPolysPart09_canonical
  apply HonestEncodingCanonical.append _ _ scanPolysPart10_canonical
  apply HonestEncodingCanonical.append _ _ scanPolysPart11_canonical
  apply HonestEncodingCanonical.append _ _ scanPolysPart12_canonical
  apply HonestEncodingCanonical.append _ _ scanPolysPart13_canonical
  apply HonestEncodingCanonical.append _ _ scanPolysPart14_canonical
  apply HonestEncodingCanonical.append _ _ scanPolysPart15_canonical
  apply HonestEncodingCanonical.append _ _ scanPolysPart16_canonical
  exact scanPolysPart17_canonical
#print axioms scanPolys_canonical
end AspisRefine.Pinned
