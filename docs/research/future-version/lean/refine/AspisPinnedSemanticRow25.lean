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
def sem25Part00 : Bytes := ([547196836,1434886937,1357199167,627796895,553864664,1965141462,255984205,355518061,472556444,1575876712,2144836306,525506356,1613982567,366832726,2121301842,108977022,1810978029,512702204,1959898906,574954518,920517993,5556121,1553393297,1547247936,753481638,1939730458,38507011,768779889,521516198,767075941,757923781,983187576] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem sem25Part00_canonical : canonical sem25Part00 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem sem25Part00_length : sem25Part00.length = 128 := by
  simp only [sem25Part00, List.flatMap_cons, List.flatMap_nil, List.length_append, ExactLeafFieldCodec.encodeM31_length, List.length_nil]
theorem sem25Part00Part0 : slice proofBytes 4706 128 = octets [164,143,157,32,25,163,134,85,63,55,229,80,159,107,107,37,216,77,3,33,214,173,33,117,77,2,66,15,109,198,48,21,156,163,42,28,104,248,237,93,210,154,215,127,52,151,82,31,103,107,51,96,86,108,221,21,82,127,112,126,126,219,126,6,237,84,241,107,252,54,143,30,26,175,209,116,22,28,69,34,105,253,221,54,153,199,84,0,145,230,150,92,64,33,57,92,166,55,233,44,26,240,157,115,3,146,75,2,113,166,210,45,166,180,21,31,101,166,184,45,197,255,44,45,120,64,154,58] := by
  rw [← slice_slice proofBytes 4144 1024 562 128 (by omega), segmentRead006]
  simp only [slice, segment006, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem sem25Part00_read : slice proofBytes 4706 128 = sem25Part00 := by
  rw [sem25Part00Part0]
  all_goals rfl
def sem25Part01 : Bytes := ([1883048881,5329262,604411174,235349188,1153790325,1133190550,733258935,1041626506,1493680896,1584282736,565389447,1211743258,277108840,1962536446,1155949280,184445304,1551862670,1184512664,441038692,1907174009,1698013225,447534046,2050751474,1811342771,543087224,1954245425,1629739940,866984216,780271156,1897715859,1798338315,1519993905] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem sem25Part01_canonical : canonical sem25Part01 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem sem25Part01_length : sem25Part01.length = 128 := by
  simp only [sem25Part01, List.flatMap_cons, List.flatMap_nil, List.length_append, ExactLeafFieldCodec.encodeM31_length, List.length_nil]
theorem sem25Part01Part0 : slice proofBytes 4834 128 = octets [177,11,61,112,110,81,81,0,38,149,6,36,196,36,7,14,117,113,197,68,150,29,139,67,183,164,180,43,138,245,21,62,0,195,7,89,112,60,110,94,135,40,179,33,26,188,57,72,104,88,132,16,254,237,249,116,224,98,230,68,120,105,254,10,142,139,127,92,152,58,154,70,100,183,73,26,121,42,173,113,41,160,53,101,222,211,172,26,242,251,59,122,179,229,246,107,120,218,94,32,49,107,123,116,164,219,35,97,24,33,173,51,52,254,129,46,147,216,28,113,11,119,48,107,49,68,153,90] := by
  rw [← slice_slice proofBytes 4144 1024 690 128 (by omega), segmentRead006]
  simp only [slice, segment006, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem sem25Part01_read : slice proofBytes 4834 128 = sem25Part01 := by
  rw [sem25Part01Part0]
  all_goals rfl
def sem25Part02 : Bytes := ([980122161,1184989019,1862261457,879105712,1893659109,1799162186,1566713831,2083159483,757435007,1183553824,1097231850,908375303,137001964,402694172,1601017790,2046137334,2024154440,1541739926,1054429501,1073586483,1950980998,1777445326,49042680,691734477,1169391929,468312380,1860204119,1921413030,881059397,1680694993,1121790973,2046641351] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem sem25Part02_canonical : canonical sem25Part02 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem sem25Part02_length : sem25Part02.length = 128 := by
  simp only [sem25Part02, List.flatMap_cons, List.flatMap_nil, List.length_append, ExactLeafFieldCodec.encodeM31_length, List.length_nil]
theorem sem25Part02Part0 : slice proofBytes 4962 128 = octets [49,122,107,58,91,127,161,70,209,218,255,110,176,22,102,52,229,241,222,112,74,9,61,107,231,39,98,93,187,125,42,124,127,138,37,45,32,153,139,70,234,109,102,65,7,181,36,54,236,123,42,8,28,160,0,24,190,151,109,95,246,147,245,121,72,37,166,120,150,21,229,91,61,81,217,62,51,161,253,63,134,155,73,116,206,169,241,105,248,84,236,2,205,7,59,41,57,129,179,69,60,225,233,27,87,118,224,110,166,111,134,114,69,230,131,52,209,94,45,100,253,43,221,66,199,68,253,121] := by
  rw [← slice_slice proofBytes 4144 1024 818 128 (by omega), segmentRead006]
  simp only [slice, segment006, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem sem25Part02_read : slice proofBytes 4962 128 = sem25Part02 := by
  rw [sem25Part02Part0]
  all_goals rfl
def sem25Part03 : Bytes := ([1702394309,1506846410,1187804153,174757213,1687022145,1424574667,1199287722,21959275,374701603,1569174101,1755877782,618597165,1665056724,582802028,1218745382,1192540752,523150227,1313043928,445447660,831602068,990304031,804878216,159556764,1355125418,851641442,960539392,1887191612,1747055978,1594117035,1975425198,1820869232,1451923374] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem sem25Part03_canonical : canonical sem25Part03 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem sem25Part03_length : sem25Part03.length = 128 := by
  simp only [sem25Part03, List.flatMap_cons, List.flatMap_nil, List.length_append, ExactLeafFieldCodec.encodeM31_length, List.length_nil]
theorem sem25Part03Part0 : slice proofBytes 5090 78 = octets [197,121,120,101,202,166,208,89,249,115,204,70,93,149,106,10,65,234,141,100,203,72,233,84,170,173,123,71,107,18,79,1,35,126,85,22,85,178,135,93,150,145,168,104,45,11,223,36,212,191,62,99,108,218,188,34,38,148,164,72,80,186,20,71,147,163,46,31,216,117,67,78,236,253,140,26,148,61] := by
  rw [← slice_slice proofBytes 4144 1024 946 78 (by omega), segmentRead006]
  simp only [slice, segment006, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem sem25Part03Part1 : slice proofBytes 5168 50 = octets [145,49,31,215,6,59,136,119,249,47,156,164,130,9,170,146,197,80,98,4,195,50,0,171,64,57,60,66,124,112,106,245,33,104,171,75,4,95,174,152,190,117,112,66,136,108,174,151,138,86] := by
  rw [← slice_slice proofBytes 5168 1024 0 50 (by omega), segmentRead007]
  simp only [slice, segment007, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem sem25Part03_read : slice proofBytes 5090 128 = sem25Part03 := by
  rw [slice_join proofBytes 5090 78 50]
  rw [sem25Part03Part0, sem25Part03Part1]
  all_goals rfl
def sem25Part04 : Bytes := ([1456077396,32217138,1382346386,1612716054,233046466,750844826,39092479,2011958685,1197265939,67240966,202513822,686902928,956091260,1736053633,1669160341,598874377,668023373,774044097,751952453,1510570544,1995642144,330722464,1521630187,369592016,1087456548,1240230625,1191780760,206404268,1603559176,1841171133,1086313796,1257477372] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem sem25Part04_canonical : canonical sem25Part04 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem sem25Part04_length : sem25Part04.length = 128 := by
  simp only [sem25Part04, List.flatMap_cons, List.flatMap_nil, List.length_append, ExactLeafFieldCodec.encodeM31_length, List.length_nil]
theorem sem25Part04Part0 : slice proofBytes 5218 128 = octets [84,250,201,86,50,152,235,1,146,238,100,82,22,24,32,96,194,1,228,13,154,251,192,44,255,128,84,2,157,13,236,119,19,212,92,71,6,4,2,4,158,29,18,12,144,78,241,40,124,203,252,56,129,19,122,103,149,93,125,99,9,25,178,35,77,58,209,39,193,249,34,46,69,226,209,44,48,122,9,90,32,21,243,118,160,108,182,19,235,59,178,90,208,134,7,22,36,69,209,64,225,106,236,73,152,33,9,71,172,122,77,12,8,95,148,95,189,10,190,109,68,213,191,64,252,148,243,74] := by
  rw [← slice_slice proofBytes 5168 1024 50 128 (by omega), segmentRead007]
  simp only [slice, segment007, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem sem25Part04_read : slice proofBytes 5218 128 = sem25Part04 := by
  rw [sem25Part04Part0]
  all_goals rfl
def sem25Part05 : Bytes := ([132771383,2146668017,626023748,786596195,659809604,610605800,1757654167,969358737,1495542775,58613527,1889381071,463440198,139369146,908651896,360962814,1878833451,1028240037,655798683,1437250259,1210672550,1196694305,928310490,672307396,688389634,1363072737,756857416,2082875296,336103721,666164299,1739365700,1208098575,1392998827] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem sem25Part05_canonical : canonical sem25Part05 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem sem25Part05_length : sem25Part05.length = 128 := by
  simp only [sem25Part05, List.flatMap_cons, List.flatMap_nil, List.length_append, ExactLeafFieldCodec.encodeM31_length, List.length_nil]
theorem sem25Part05Part0 : slice proofBytes 5346 128 = octets [55,238,233,7,241,141,243,127,68,93,80,37,99,129,226,46,68,229,83,39,232,26,101,36,151,172,195,104,145,61,199,57,247,43,36,89,23,95,126,3,207,170,157,112,70,137,159,27,186,154,78,8,120,237,40,54,254,218,131,21,43,185,252,111,165,178,73,61,155,177,22,39,211,178,170,85,166,101,41,72,33,27,84,71,218,228,84,55,196,152,18,40,2,254,7,41,225,214,62,81,72,186,28,45,160,39,38,124,41,137,8,20,75,220,180,39,68,157,172,103,15,31,2,72,171,121,7,83] := by
  rw [← slice_slice proofBytes 5168 1024 178 128 (by omega), segmentRead007]
  simp only [slice, segment007, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem sem25Part05_read : slice proofBytes 5346 128 = sem25Part05 := by
  rw [sem25Part05Part0]
  all_goals rfl
def sem25Part06 : Bytes := ([1877571188,435519910,1330387977,945075001,1212045305,121158573,1535738945,1948453861,2132905522,1915160092,1368164085,191398140,678078691,1359490881,129282203,71803565,1870085681,1458433521,168380329,243738882,2043977098,1853960505,1104568479,1457670417,1917513771,1308576698,739010360,712081189,1206035589,1102851957,1460362447,1816655941] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem sem25Part06_canonical : canonical sem25Part06 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem sem25Part06_length : sem25Part06.length = 128 := by
  simp only [sem25Part06, List.flatMap_cons, List.flatMap_nil, List.length_append, ExactLeafFieldCodec.encodeM31_length, List.length_nil]
theorem sem25Part06Part0 : slice proofBytes 5474 128 = octets [116,118,233,111,166,129,245,25,9,28,76,79,57,179,84,56,249,87,62,72,173,187,56,7,65,132,137,91,229,11,35,116,50,142,33,127,28,6,39,114,245,134,140,81,252,128,104,11,227,168,106,40,65,47,8,81,155,176,180,7,173,162,71,4,49,62,119,111,241,237,237,86,169,71,9,10,2,41,135,14,138,157,212,121,57,49,129,110,159,96,214,65,17,73,226,86,43,240,74,114,186,75,255,77,56,103,12,44,37,127,113,42,133,164,226,71,117,47,188,65,207,92,11,87,69,248,71,108] := by
  rw [← slice_slice proofBytes 5168 1024 306 128 (by omega), segmentRead007]
  simp only [slice, segment007, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem sem25Part06_read : slice proofBytes 5474 128 = sem25Part06 := by
  rw [sem25Part06Part0]
  all_goals rfl
def sem25Part07 : Bytes := ([900484428,1584573947,588155840,6061060,2105750651,816447454,1334330530,1236314179,2101471118,1084132104,1912544231,1532210289,1758645883,2101851399,1003575906,1982816445,1251533780,346858670,2123361625,2112542981,1139374394,773670672,1608776882,197773264,964787738,1918021524,1115208284,1695434417,455345343,329806724,1127852191,280512800] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem sem25Part07_canonical : canonical sem25Part07 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem sem25Part07_length : sem25Part07.length = 128 := by
  simp only [sem25Part07, List.flatMap_cons, List.flatMap_nil, List.length_append, ExactLeafFieldCodec.encodeM31_length, List.length_nil]
theorem sem25Part07Part0 : slice proofBytes 5602 128 = octets [76,77,172,53,251,173,114,94,192,139,14,35,4,124,92,0,123,52,131,125,222,255,169,48,162,68,136,79,67,168,176,73,142,231,65,125,8,139,158,64,231,27,255,113,113,172,83,91,123,206,210,104,7,181,71,125,98,90,209,59,189,96,47,118,212,227,152,74,174,164,172,20,89,237,143,126,5,217,234,125,58,121,233,67,16,71,29,46,178,252,227,95,208,199,201,11,26,126,129,57,148,175,82,114,92,186,120,66,177,70,14,101,191,4,36,27,132,115,168,19,159,168,57,67,32,73,184,16] := by
  rw [← slice_slice proofBytes 5168 1024 434 128 (by omega), segmentRead007]
  simp only [slice, segment007, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem sem25Part07_read : slice proofBytes 5602 128 = sem25Part07 := by
  rw [sem25Part07Part0]
  all_goals rfl
def sem25Part08 : Bytes := ([629043514,658188504,1008918201,1434380049,262126399,188381397,1262802469,2116870547,1403910873,1177890449,1265424007,1616130070,1462090427,2044544632,1565658723,117374461,249141395,862696845,633502889,1271690303,1228435525,491087960,1129691692,1945387899,2003288971,995280839,984327907,1695204425,1310265786,835171586,2038894877,484358033] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem sem25Part08_canonical : canonical sem25Part08 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem sem25Part08_length : sem25Part08.length = 128 := by
  simp only [sem25Part08, List.flatMap_cons, List.flatMap_nil, List.length_append, ExactLeafFieldCodec.encodeM31_length, List.length_nil]
theorem sem25Part08Part0 : slice proofBytes 5730 128 = octets [58,113,126,37,216,40,59,39,185,222,34,60,17,231,126,85,63,187,159,15,213,120,58,11,37,214,68,75,147,225,44,126,217,250,173,83,145,46,53,70,135,214,108,75,22,48,84,96,187,186,37,87,120,70,221,121,99,14,82,93,253,253,254,6,147,152,217,14,141,181,107,51,169,124,194,37,63,116,204,75,69,112,56,73,88,104,69,29,44,186,85,67,123,67,244,115,139,195,103,119,199,199,82,59,227,166,171,58,73,196,10,101,186,17,25,78,2,181,199,49,29,17,135,121,145,183,222,28] := by
  rw [← slice_slice proofBytes 5168 1024 562 128 (by omega), segmentRead007]
  simp only [slice, segment007, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem sem25Part08_read : slice proofBytes 5730 128 = sem25Part08 := by
  rw [sem25Part08Part0]
  all_goals rfl
def sem25Part09 : Bytes := ([639527152,1667563303,824993722,564919442,1376844396,1852490025,1660334624,903902718,686228735,312684573,71591858,1138047851,1399003430,7118575,325965628,1262147245,29210846,2076042972,1649358258,1198283643,1076540628,593670126,1408188035,246502029,1811485580,1585674380,1571999251,1155026254,2087464159,1882780524,1645911124,994017713] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem sem25Part09_canonical : canonical sem25Part09 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem sem25Part09_length : sem25Part09.length = 128 := by
  simp only [sem25Part09, List.flatMap_cons, List.flatMap_nil, List.length_append, ExactLeafFieldCodec.encodeM31_length, List.length_nil]
theorem sem25Part09Part0 : slice proofBytes 5858 128 = octets [240,104,30,38,39,255,100,99,186,103,44,49,146,252,171,33,108,250,16,82,41,193,106,110,32,178,246,98,254,117,224,53,255,4,231,40,29,48,163,18,178,103,68,4,107,59,213,67,38,25,99,83,239,158,108,0,60,215,109,19,173,214,58,75,222,184,189,1,220,230,189,123,178,53,79,98,123,91,108,71,212,180,42,64,238,175,98,35,131,62,239,83,141,82,177,14,140,19,249,107,140,120,131,94,19,206,178,93,78,77,216,68,223,44,108,124,108,243,56,112,84,156,26,98,177,129,63,59] := by
  rw [← slice_slice proofBytes 5168 1024 690 128 (by omega), segmentRead007]
  simp only [slice, segment007, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem sem25Part09_read : slice proofBytes 5858 128 = sem25Part09 := by
  rw [sem25Part09Part0]
  all_goals rfl
def sem25Part10 : Bytes := ([1451324340,1131642104,1605705539,97048795,1132344301,1028734743,1829651432,1413292969,1288022437,671177912,541384783,262302187,1948257555,496521106,111151358,345232263,11967370,505202129,495755471,230434949,437282277,1057115515,558603334,838434959,690949182,2090933665,2136603653,1503060243,481154429,1489308892,1820871983,699414569] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem sem25Part10_canonical : canonical sem25Part10 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem sem25Part10_length : sem25Part10.length = 128 := by
  simp only [sem25Part10, List.flatMap_cons, List.flatMap_nil, List.length_append, ExactLeafFieldCodec.encodeM31_length, List.length_nil]
theorem sem25Part10Part0 : slice proofBytes 5986 128 = octets [180,115,129,86,248,124,115,67,67,31,181,95,219,216,200,5,237,51,126,67,23,63,81,61,232,67,14,109,169,35,61,84,165,169,197,76,184,92,1,40,79,224,68,32,235,105,162,15,19,13,32,116,146,79,152,29,254,8,160,6,135,211,147,20,138,155,182,0,209,197,28,30,207,160,140,29,133,40,188,13,229,101,16,26,123,77,2,63,70,156,75,33,143,128,249,49,62,12,47,41,161,29,161,124,5,252,89,127,19,225,150,89,125,213,173,28,220,12,197,88,47,77,136,108,41,56,176,41] := by
  rw [← slice_slice proofBytes 5168 1024 818 128 (by omega), segmentRead007]
  simp only [slice, segment007, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem sem25Part10_read : slice proofBytes 5986 128 = sem25Part10 := by
  rw [sem25Part10Part0]
  all_goals rfl
def sem25Part11 : Bytes := ([1890306041,1188618921,107456801,171034763,766345514,10313235,1603124939,1719828520,1314544209,1761073030,1619064207,1759391223,171901796,1274910674,2121918255,1532423019,58014439,1142674344,734887333,1966594496,1398444248,2131875816,56946727,1436273919,873932773,1144347094,1582274019,1100308135,1966714552,218696448,1331558680,1204880028] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem sem25Part11_canonical : canonical sem25Part11 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem sem25Part11_length : sem25Part11.length = 128 := by
  simp only [sem25Part11, List.flatMap_cons, List.flatMap_nil, List.length_append, ExactLeafFieldCodec.encodeM31_length, List.length_nil]
theorem sem25Part11Part0 : slice proofBytes 6114 78 = octets [249,199,171,112,169,226,216,70,33,169,103,6,139,200,49,10,42,129,173,45,19,94,157,0,203,190,141,95,40,128,130,102,81,90,90,78,134,215,247,104,143,245,128,96,247,45,222,104,100,3,63,10,210,151,253,75,47,231,121,126,107,235,86,91,231,58,117,3,168,211,27,68,165,125,205,43,192,217] := by
  rw [← slice_slice proofBytes 5168 1024 946 78 (by omega), segmentRead007]
  simp only [slice, segment007, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem sem25Part11Part1 : slice proofBytes 6192 50 = octets [55,117,216,144,90,83,232,215,17,127,39,240,100,3,255,204,155,85,229,39,23,52,214,89,53,68,227,149,79,94,167,94,149,65,184,174,57,117,0,11,9,13,24,249,93,79,156,2,209,71] := by
  rw [← slice_slice proofBytes 6192 1024 0 50 (by omega), segmentRead008]
  simp only [slice, segment008, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem sem25Part11_read : slice proofBytes 6114 128 = sem25Part11 := by
  rw [slice_join proofBytes 6114 78 50]
  rw [sem25Part11Part0, sem25Part11Part1]
  all_goals rfl
def sem25Part12 : Bytes := ([1583258496,442008161,309708825,691292098,2029498988,1937543396,1607642042,1052966506,214786956,520852482,1098707762,1723657659,2047888084,1349374326,829663163,1674422700,1771912238,570760099,1611638841,558501042,178655351,1957859954,707157661,344983265,1320815013,158606710,1434393269,1103641165,506089262,765249123,1491823679,837423368] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem sem25Part12_canonical : canonical sem25Part12 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem sem25Part12_length : sem25Part12.length = 128 := by
  simp only [sem25Part12, List.flatMap_cons, List.flatMap_nil, List.length_append, ExactLeafFieldCodec.encodeM31_length, List.length_nil]
theorem sem25Part12Part0 : slice proofBytes 6242 128 = octets [128,155,94,94,97,130,88,26,25,200,117,18,194,71,52,41,108,178,247,120,228,144,124,115,186,171,210,95,106,254,194,62,140,99,205,12,2,148,11,31,50,243,124,65,187,237,188,102,212,74,16,122,118,209,109,80,187,167,115,49,172,169,205,99,46,60,157,105,163,27,5,34,57,168,15,96,178,12,74,33,119,16,166,10,114,146,178,116,157,94,38,42,225,6,144,20,165,9,186,78,118,37,116,9,181,26,127,85,77,58,200,65,46,79,42,30,99,198,156,45,63,108,235,88,8,17,234,49] := by
  rw [← slice_slice proofBytes 6192 1024 50 128 (by omega), segmentRead008]
  simp only [slice, segment008, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem sem25Part12_read : slice proofBytes 6242 128 = sem25Part12 := by
  rw [sem25Part12Part0]
  all_goals rfl
def sem25Part13 : Bytes := ([823980546,1041035269,1302663152,754071171,529557523,991063086,1116901479,578382121,1878971085,1362908645,1706265098,1036951411,835570771,217058413,1962596672,796981635,754279348,775561085,1996447771,1840346569,1985411798,1326648940,529147035,22471158,2056568063,1013834069,731292626,1242963375,53412422,1413312004,164368395,2114283802] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem sem25Part13_canonical : canonical sem25Part13 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem sem25Part13_length : sem25Part13.length = 128 := by
  simp only [sem25Part13, List.flatMap_cons, List.flatMap_nil, List.length_append, ExactLeafFieldCodec.encodeM31_length, List.length_nil]
theorem sem25Part13Part0 : slice proofBytes 6370 128 = octets [2,242,28,49,5,240,12,62,240,15,165,77,131,54,242,44,19,104,144,31,46,108,18,59,103,144,146,66,41,105,121,34,205,210,254,111,229,85,60,81,10,138,179,101,115,159,206,61,83,204,205,49,109,12,240,12,64,217,250,116,131,249,128,47,180,99,245,44,125,31,58,46,27,96,255,118,201,117,177,109,214,250,86,118,108,14,19,79,155,36,138,31,246,225,86,1,255,188,148,122,85,225,109,60,210,163,150,43,175,29,22,74,70,2,47,3,4,110,61,84,11,16,204,9,26,105,5,126] := by
  rw [← slice_slice proofBytes 6192 1024 178 128 (by omega), segmentRead008]
  simp only [slice, segment008, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem sem25Part13_read : slice proofBytes 6370 128 = sem25Part13 := by
  rw [sem25Part13Part0]
  all_goals rfl
def sem25Part14 : Bytes := ([726748365,1084175004,2088328003,1387765002,531503584,823057777,1307348383,583338766,827871504,1069671973,2128999111,1703774873,146815649,1764625327,840285672,2079370435] : List Nat).flatMap (fun (n : Nat) => ExactLeafFieldCodec.encodeM31 (n : ExactLeafFieldCodec.M31Exact))
theorem sem25Part14_canonical : canonical sem25Part14 := HonestEncodingCanonical.flatMap _ (fun (n : Nat) => HonestEncodingCanonical.m31 (n : ExactLeafFieldCodec.M31Exact)) _
theorem sem25Part14_length : sem25Part14.length = 64 := by
  simp only [sem25Part14, List.flatMap_cons, List.flatMap_nil, List.length_append, ExactLeafFieldCodec.encodeM31_length, List.length_nil]
theorem sem25Part14Part0 : slice proofBytes 6498 64 = octets [205,76,81,43,156,50,159,64,67,91,121,124,10,157,183,82,224,25,174,31,113,221,14,49,159,141,236,77,14,11,197,34,16,81,88,49,37,230,193,63,199,242,229,126,153,138,141,101,161,58,192,8,175,11,46,105,232,189,21,50,195,172,240,123] := by
  rw [← slice_slice proofBytes 6192 1024 306 64 (by omega), segmentRead008]
  simp only [slice, segment008, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem sem25Part14_read : slice proofBytes 6498 64 = sem25Part14 := by
  rw [sem25Part14Part0]
  all_goals rfl
def sem25Physical : Bytes := sem25Part00 ++ sem25Part01 ++ sem25Part02 ++ sem25Part03 ++ sem25Part04 ++ sem25Part05 ++ sem25Part06 ++ sem25Part07 ++ sem25Part08 ++ sem25Part09 ++ sem25Part10 ++ sem25Part11 ++ sem25Part12 ++ sem25Part13 ++ sem25Part14 ++ []
theorem sem25Physical_length : sem25Physical.length = 1856 := by
  simp only [sem25Physical, List.length_append, List.length_nil, sem25Part00_length, sem25Part01_length, sem25Part02_length, sem25Part03_length, sem25Part04_length, sem25Part05_length, sem25Part06_length, sem25Part07_length, sem25Part08_length, sem25Part09_length, sem25Part10_length, sem25Part11_length, sem25Part12_length, sem25Part13_length, sem25Part14_length]
theorem sem25Physical_canonical : canonical sem25Physical := by
  unfold sem25Physical
  apply HonestEncodingCanonical.append _ _ sem25Part00_canonical
  apply HonestEncodingCanonical.append _ _ sem25Part01_canonical
  apply HonestEncodingCanonical.append _ _ sem25Part02_canonical
  apply HonestEncodingCanonical.append _ _ sem25Part03_canonical
  apply HonestEncodingCanonical.append _ _ sem25Part04_canonical
  apply HonestEncodingCanonical.append _ _ sem25Part05_canonical
  apply HonestEncodingCanonical.append _ _ sem25Part06_canonical
  apply HonestEncodingCanonical.append _ _ sem25Part07_canonical
  apply HonestEncodingCanonical.append _ _ sem25Part08_canonical
  apply HonestEncodingCanonical.append _ _ sem25Part09_canonical
  apply HonestEncodingCanonical.append _ _ sem25Part10_canonical
  apply HonestEncodingCanonical.append _ _ sem25Part11_canonical
  apply HonestEncodingCanonical.append _ _ sem25Part12_canonical
  apply HonestEncodingCanonical.append _ _ sem25Part13_canonical
  apply HonestEncodingCanonical.append _ _ sem25Part14_canonical
  simp [canonical]
attribute [local irreducible] sem25Part00 sem25Part01 sem25Part02 sem25Part03 sem25Part04 sem25Part05 sem25Part06 sem25Part07 sem25Part08 sem25Part09 sem25Part10 sem25Part11 sem25Part12 sem25Part13 sem25Part14
theorem sem25Physical_read : slice proofBytes 4706 1856 = sem25Physical := by
  rw [slice_join proofBytes 4706 128 1728]
  rw [slice_join proofBytes 4834 128 1600]
  rw [slice_join proofBytes 4962 128 1472]
  rw [slice_join proofBytes 5090 128 1344]
  rw [slice_join proofBytes 5218 128 1216]
  rw [slice_join proofBytes 5346 128 1088]
  rw [slice_join proofBytes 5474 128 960]
  rw [slice_join proofBytes 5602 128 832]
  rw [slice_join proofBytes 5730 128 704]
  rw [slice_join proofBytes 5858 128 576]
  rw [slice_join proofBytes 5986 128 448]
  rw [slice_join proofBytes 6114 128 320]
  rw [slice_join proofBytes 6242 128 192]
  rw [slice_join proofBytes 6370 128 64]
  rw [sem25Part00_read, sem25Part01_read, sem25Part02_read, sem25Part03_read, sem25Part04_read, sem25Part05_read, sem25Part06_read, sem25Part07_read, sem25Part08_read, sem25Part09_read, sem25Part10_read, sem25Part11_read, sem25Part12_read, sem25Part13_read, sem25Part14_read]
  simp only [sem25Physical, List.append_nil, List.append_assoc]
theorem sem25HeaderPart0 : slice proofBytes 4701 5 = octets [4,128,14,0,0] := by
  rw [← slice_slice proofBytes 4144 1024 557 5 (by omega), segmentRead006]
  simp only [slice, segment006, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem sem25Header_read : slice proofBytes 4701 5 = header 25 := by
  rw [sem25HeaderPart0]
  all_goals rfl
def sem25Logical : Bytes := header 25 ++ expand 116 sem25Physical
#print axioms sem25Physical_read
end AspisRefine.Pinned
