import AspisPinnedByteCertificates
import R1SemanticPublicWireRoundTrip
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option autoImplicit false
noncomputable section
namespace AspisRefine.Pinned
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisR1 OraclePortCompactDraft
open PinnedCertificates
attribute [local instance] Classical.propDecidable
def pubAnchor : SemanticPublicWire.Digest := ![1798985423,3479579,2105703727,1821723372,669006785,1924608551,289234970,111402622]
theorem pubAnchor_bytes : PublicFieldBlockCodec.encodeDigest pubAnchor = octets [207,86,58,107,27,24,53,0,47,125,130,125,236,74,149,108,193,59,224,39,39,50,183,114,26,96,61,17,126,222,163,6] := by rfl
def pubNullifier : SemanticPublicWire.Digest := ![1124985674,478071871,1182831488,1127905362,2048066788,136887118,123724892,1624306935]
theorem pubNullifier_bytes : PublicFieldBlockCodec.encodeDigest pubNullifier = octets [74,235,13,67,63,204,126,28,128,147,128,70,82,120,58,67,228,4,19,122,78,187,40,8,92,228,95,7,247,244,208,96] := by rfl
def pubRecipient : SemanticPublicWire.Digest := ![1492314978,1048067362,600637157,1183354668,700790874,311423156,1489339096,785477787]
theorem pubRecipient_bytes : PublicFieldBlockCodec.encodeDigest pubRecipient = octets [98,235,242,88,34,61,120,62,229,254,204,35,44,143,136,70,90,56,197,41,180,240,143,18,216,130,197,88,155,112,209,46] := by rfl
def pubChange : SemanticPublicWire.Digest := ![718553647,1264441638,160087700,115075900,231264528,1687567203,1366968220,1314240616]
theorem pubChange_bytes : PublicFieldBlockCodec.encodeDigest pubChange = octets [47,66,212,42,38,217,93,75,148,190,138,9,60,235,219,6,16,209,200,13,99,59,150,100,156,71,122,81,104,184,85,78] := by rfl
def pubNextRoot : SemanticPublicWire.Digest := ![1121460312,1206573292,591983877,340202113,1191607212,1948984972,259096235,379236287]
theorem pubNextRoot_bytes : PublicFieldBlockCodec.encodeDigest pubNextRoot = octets [88,32,216,66,236,216,234,71,5,245,72,35,129,18,71,20,172,123,6,71,140,38,43,116,171,126,113,15,191,175,154,22] := by rfl
def pubSnapshot00 : SemanticPublicWire.Digest := ![718980907,690985542,1565239149,1633368761,1673216292,727237969,608008705,1854222876]
theorem pubSnapshot00_bytes : PublicFieldBlockCodec.encodeDigest pubSnapshot00 = octets [43,199,218,42,70,154,47,41,109,167,75,93,185,58,91,97,36,65,187,99,81,197,88,43,1,122,61,36,28,50,133,110] := by rfl
def pubSnapshot01 : SemanticPublicWire.Digest := ![141619947,1448060902,524379093,1944458907,1832113773,579270723,752346270,1038346536]
theorem pubSnapshot01_bytes : PublicFieldBlockCodec.encodeDigest pubSnapshot01 = octets [235,242,112,8,230,167,79,86,213,99,65,31,155,22,230,115,109,214,51,109,67,248,134,34,158,228,215,44,40,233,227,61] := by rfl
def pubSnapshot02 : SemanticPublicWire.Digest := ![1119858538,128294437,939091034,659145897,1933666768,903679201,1182639487,1398246146]
theorem pubSnapshot02_bytes : PublicFieldBlockCodec.encodeDigest pubSnapshot02 = octets [106,175,191,66,37,158,165,7,90,100,249,55,169,196,73,39,208,105,65,115,225,12,221,53,127,165,125,70,2,139,87,83] := by rfl
def pubSnapshot03 : SemanticPublicWire.Digest := ![1057897051,1132946363,794377079,1971564389,1255722275,926653737,2031728153,2024887573]
theorem pubSnapshot03_bytes : PublicFieldBlockCodec.encodeDigest pubSnapshot03 = octets [91,58,14,63,187,99,135,67,119,59,89,47,101,175,131,117,35,205,216,74,41,157,59,55,25,182,25,121,21,85,177,120] := by rfl
def pubSnapshot04 : SemanticPublicWire.Digest := ![1410054462,673771449,940847521,274330358,1719505495,1690439941,203201419,1855504616]
theorem pubSnapshot04_bytes : PublicFieldBlockCodec.encodeDigest pubSnapshot04 = octets [62,185,11,84,185,239,40,40,161,49,20,56,246,242,89,16,87,146,125,102,5,17,194,100,139,155,28,12,232,192,152,110] := by rfl
def pubSnapshot05 : SemanticPublicWire.Digest := ![1442759752,1540325866,188964047,101815282,1883549730,1774537487,1306717763,561084592]
theorem pubSnapshot05_bytes : PublicFieldBlockCodec.encodeDigest pubSnapshot05 = octets [72,196,254,85,234,129,207,91,207,92,67,11,242,147,17,6,34,176,68,112,15,75,197,105,67,238,226,77,176,120,113,33] := by rfl
def pubSnapshot06 : SemanticPublicWire.Digest := ![244193611,984304317,1467689208,2063463197,1766003332,1300835127,1578947755,745931587]
theorem pubSnapshot06_bytes : PublicFieldBlockCodec.encodeDigest pubSnapshot06 = octets [75,25,142,14,189,74,171,58,248,40,123,87,29,243,253,122,132,18,67,105,55,43,137,77,171,212,28,94,67,3,118,44] := by rfl
def pubSnapshot07 : SemanticPublicWire.Digest := ![673192756,38070812,1453532835,1340577407,368420458,1834405704,270061815,711700631]
theorem pubSnapshot07_bytes : PublicFieldBlockCodec.encodeDigest pubSnapshot07 = octets [52,27,32,40,28,234,68,2,163,38,163,86,127,150,231,79,106,166,245,21,72,207,86,109,247,208,24,16,151,176,107,42] := by rfl
def pubSnapshot08 : SemanticPublicWire.Digest := ![27092219,1272373356,998194489,1458413288,887470405,1204987730,864453460,553704718]
theorem pubSnapshot08_bytes : PublicFieldBlockCodec.encodeDigest pubSnapshot08 = octets [251,100,157,1,108,224,214,75,57,61,127,59,232,158,237,86,69,185,229,52,82,167,210,71,84,131,134,51,14,221,0,33] := by rfl
def pubSnapshot09 : SemanticPublicWire.Digest := ![1972918328,1234090299,977162835,1704494754,1617603773,1819200880,906453206,1653526885]
theorem pubSnapshot09_bytes : PublicFieldBlockCodec.encodeDigest pubSnapshot09 = octets [56,88,152,117,59,185,142,73,83,82,62,58,162,134,152,101,189,172,106,96,112,205,110,108,214,96,7,54,101,209,142,98] := by rfl
def pubSnapshot10 : SemanticPublicWire.Digest := ![418360492,472096212,871749117,98906847,2026788776,1504737042,407274798,1800828893]
theorem pubSnapshot10_bytes : PublicFieldBlockCodec.encodeDigest pubSnapshot10 = octets [172,172,239,24,212,157,35,28,253,213,245,51,223,50,229,5,168,87,206,120,18,119,176,89,46,133,70,24,221,119,86,107] := by rfl
def pubSnapshot11 : SemanticPublicWire.Digest := ![986339640,660349625,1012157959,454024326,987656904,622864739,1150440730,1280042062]
theorem pubSnapshot11_bytes : PublicFieldBlockCodec.encodeDigest pubSnapshot11 = octets [56,89,202,58,185,34,92,39,7,78,84,60,134,220,15,27,200,114,222,58,99,41,32,37,26,85,146,68,78,228,75,76] := by rfl
def pubSnapshot12 : SemanticPublicWire.Digest := ![2118470693,1706590589,2128512933,167263577,409542414,1323179656,1880070613,2053396184]
theorem pubSnapshot12_bytes : PublicFieldBlockCodec.encodeDigest pubSnapshot12 = octets [37,76,69,126,125,129,184,101,165,135,222,126,89,61,248,9,14,31,105,24,136,30,222,78,213,153,15,112,216,86,100,122] := by rfl
def pubSnapshot13 : SemanticPublicWire.Digest := ![260546973,1375125357,1584234519,1097072342,1685367984,1070989054,2113798037,958210542]
theorem pubSnapshot13_bytes : PublicFieldBlockCodec.encodeDigest pubSnapshot13 = octets [157,161,135,15,109,191,246,81,23,128,109,94,214,254,99,65,176,172,116,100,254,254,213,63,149,255,253,125,238,33,29,57] := by rfl
def pubSnapshot14 : SemanticPublicWire.Digest := ![1239966481,992485427,1397515674,466658549,2071909237,712995354,2047452742,1680224983]
theorem pubSnapshot14_bytes : PublicFieldBlockCodec.encodeDigest pubSnapshot14 = octets [17,99,232,73,51,32,40,59,154,101,76,83,245,164,208,27,117,211,126,123,26,114,127,42,70,166,9,122,215,50,38,100] := by rfl
def pubSnapshot15 : SemanticPublicWire.Digest := ![1796237568,1862343136,1954463912,1190686266,364700025,46960257,671215600,1214723477]
theorem pubSnapshot15_bytes : PublicFieldBlockCodec.encodeDigest pubSnapshot15 = octets [0,105,16,107,224,25,1,111,168,192,126,116,58,110,248,70,121,225,188,21,129,142,204,2,240,239,1,40,149,53,103,72] := by rfl
def pubSnapshot16 : SemanticPublicWire.Digest := ![1127845264,662862400,84021756,995080286,1419670571,1966281459,837284626,2083375353]
theorem pubSnapshot16_bytes : PublicFieldBlockCodec.encodeDigest pubSnapshot16 = octets [144,141,57,67,64,122,130,39,252,17,2,5,94,184,79,59,43,116,158,84,243,18,51,117,18,243,231,49,249,200,45,124] := by rfl
def pubSnapshot17 : SemanticPublicWire.Digest := ![1321679286,782621548,1415820264,74436574,776350425,323154748,429051705,1299980413]
theorem pubSnapshot17_bytes : PublicFieldBlockCodec.encodeDigest pubSnapshot17 = octets [182,57,199,78,108,219,165,46,232,179,99,84,222,207,111,4,217,42,70,46,60,243,66,19,57,207,146,25,125,32,124,77] := by rfl
def pubSnapshot18 : SemanticPublicWire.Digest := ![1519171444,1235587172,1671492368,1449613582,547369941,1621086153,266860322,450526803]
theorem pubSnapshot18_bytes : PublicFieldBlockCodec.encodeDigest pubSnapshot18 = octets [116,183,140,90,100,144,165,73,16,243,160,99,14,89,103,86,213,51,160,32,201,207,159,96,34,247,231,15,83,126,218,26] := by rfl
def pubSnapshot19 : SemanticPublicWire.Digest := ![19381883,1308966873,251977766,474343397,2069732268,1863820229,152153379,665567443]
theorem pubSnapshot19_bytes : PublicFieldBlockCodec.encodeDigest pubSnapshot19 = octets [123,190,39,1,217,63,5,78,38,224,4,15,229,231,69,28,172,155,93,123,197,163,23,111,35,173,17,9,211,192,171,39] := by rfl
def pubSnapshot : SemanticPublicWire.Frontier := ![pubSnapshot00,pubSnapshot01,pubSnapshot02,pubSnapshot03,pubSnapshot04,pubSnapshot05,pubSnapshot06,pubSnapshot07,pubSnapshot08,pubSnapshot09,pubSnapshot10,pubSnapshot11,pubSnapshot12,pubSnapshot13,pubSnapshot14,pubSnapshot15,pubSnapshot16,pubSnapshot17,pubSnapshot18,pubSnapshot19]
theorem pubSnapshot_bytes : PublicFieldBlockCodec.encodeFrontier pubSnapshot = octets [43,199,218,42,70,154,47,41,109,167,75,93,185,58,91,97,36,65,187,99,81,197,88,43,1,122,61,36,28,50,133,110] ++ octets [235,242,112,8,230,167,79,86,213,99,65,31,155,22,230,115,109,214,51,109,67,248,134,34,158,228,215,44,40,233,227,61] ++ octets [106,175,191,66,37,158,165,7,90,100,249,55,169,196,73,39,208,105,65,115,225,12,221,53,127,165,125,70,2,139,87,83] ++ octets [91,58,14,63,187,99,135,67,119,59,89,47,101,175,131,117,35,205,216,74,41,157,59,55,25,182,25,121,21,85,177,120] ++ octets [62,185,11,84,185,239,40,40,161,49,20,56,246,242,89,16,87,146,125,102,5,17,194,100,139,155,28,12,232,192,152,110] ++ octets [72,196,254,85,234,129,207,91,207,92,67,11,242,147,17,6,34,176,68,112,15,75,197,105,67,238,226,77,176,120,113,33] ++ octets [75,25,142,14,189,74,171,58,248,40,123,87,29,243,253,122,132,18,67,105,55,43,137,77,171,212,28,94,67,3,118,44] ++ octets [52,27,32,40,28,234,68,2,163,38,163,86,127,150,231,79,106,166,245,21,72,207,86,109,247,208,24,16,151,176,107,42] ++ octets [251,100,157,1,108,224,214,75,57,61,127,59,232,158,237,86,69,185,229,52,82,167,210,71,84,131,134,51,14,221,0,33] ++ octets [56,88,152,117,59,185,142,73,83,82,62,58,162,134,152,101,189,172,106,96,112,205,110,108,214,96,7,54,101,209,142,98] ++ octets [172,172,239,24,212,157,35,28,253,213,245,51,223,50,229,5,168,87,206,120,18,119,176,89,46,133,70,24,221,119,86,107] ++ octets [56,89,202,58,185,34,92,39,7,78,84,60,134,220,15,27,200,114,222,58,99,41,32,37,26,85,146,68,78,228,75,76] ++ octets [37,76,69,126,125,129,184,101,165,135,222,126,89,61,248,9,14,31,105,24,136,30,222,78,213,153,15,112,216,86,100,122] ++ octets [157,161,135,15,109,191,246,81,23,128,109,94,214,254,99,65,176,172,116,100,254,254,213,63,149,255,253,125,238,33,29,57] ++ octets [17,99,232,73,51,32,40,59,154,101,76,83,245,164,208,27,117,211,126,123,26,114,127,42,70,166,9,122,215,50,38,100] ++ octets [0,105,16,107,224,25,1,111,168,192,126,116,58,110,248,70,121,225,188,21,129,142,204,2,240,239,1,40,149,53,103,72] ++ octets [144,141,57,67,64,122,130,39,252,17,2,5,94,184,79,59,43,116,158,84,243,18,51,117,18,243,231,49,249,200,45,124] ++ octets [182,57,199,78,108,219,165,46,232,179,99,84,222,207,111,4,217,42,70,46,60,243,66,19,57,207,146,25,125,32,124,77] ++ octets [116,183,140,90,100,144,165,73,16,243,160,99,14,89,103,86,213,51,160,32,201,207,159,96,34,247,231,15,83,126,218,26] ++ octets [123,190,39,1,217,63,5,78,38,224,4,15,229,231,69,28,172,155,93,123,197,163,23,111,35,173,17,9,211,192,171,39] := by
  simp only [PublicFieldBlockCodec.encodeFrontier,FixedWidthDecoder.encode,pubSnapshot,List.ofFn_succ,List.ofFn_zero,List.flatMap_cons,List.flatMap_nil,Function.comp_apply,Matrix.cons_val_zero,Matrix.cons_val_succ]
  rw [pubSnapshot00_bytes, pubSnapshot01_bytes, pubSnapshot02_bytes, pubSnapshot03_bytes, pubSnapshot04_bytes, pubSnapshot05_bytes, pubSnapshot06_bytes, pubSnapshot07_bytes, pubSnapshot08_bytes, pubSnapshot09_bytes, pubSnapshot10_bytes, pubSnapshot11_bytes, pubSnapshot12_bytes, pubSnapshot13_bytes, pubSnapshot14_bytes, pubSnapshot15_bytes, pubSnapshot16_bytes, pubSnapshot17_bytes, pubSnapshot18_bytes, pubSnapshot19_bytes]
  simp only [List.append_nil,List.append_assoc]
def pubFrontier00 : SemanticPublicWire.Digest := ![1438900896,782233260,1544844157,891350894,986827501,300047813,266092546,1155026732]
theorem pubFrontier00_bytes : PublicFieldBlockCodec.encodeDigest pubFrontier00 = octets [160,226,195,85,172,238,159,46,125,115,20,92,110,239,32,53,237,202,209,58,197,93,226,17,2,64,220,15,44,79,216,68] := by rfl
def pubFrontier01 : SemanticPublicWire.Digest := ![877010632,437725171,1582474904,1542969869,891454940,821191341,529540894,37437382]
theorem pubFrontier01_bytes : PublicFieldBlockCodec.encodeDigest pubFrontier01 = octets [200,30,70,52,243,39,23,26,152,166,82,94,13,218,247,91,220,133,34,53,173,98,242,48,30,39,144,31,198,63,59,2] := by rfl
def pubFrontier02 : SemanticPublicWire.Digest := ![1119858538,128294437,939091034,659145897,1933666768,903679201,1182639487,1398246146]
theorem pubFrontier02_bytes : PublicFieldBlockCodec.encodeDigest pubFrontier02 = octets [106,175,191,66,37,158,165,7,90,100,249,55,169,196,73,39,208,105,65,115,225,12,221,53,127,165,125,70,2,139,87,83] := by rfl
def pubFrontier03 : SemanticPublicWire.Digest := ![1057897051,1132946363,794377079,1971564389,1255722275,926653737,2031728153,2024887573]
theorem pubFrontier03_bytes : PublicFieldBlockCodec.encodeDigest pubFrontier03 = octets [91,58,14,63,187,99,135,67,119,59,89,47,101,175,131,117,35,205,216,74,41,157,59,55,25,182,25,121,21,85,177,120] := by rfl
def pubFrontier04 : SemanticPublicWire.Digest := ![1410054462,673771449,940847521,274330358,1719505495,1690439941,203201419,1855504616]
theorem pubFrontier04_bytes : PublicFieldBlockCodec.encodeDigest pubFrontier04 = octets [62,185,11,84,185,239,40,40,161,49,20,56,246,242,89,16,87,146,125,102,5,17,194,100,139,155,28,12,232,192,152,110] := by rfl
def pubFrontier05 : SemanticPublicWire.Digest := ![1442759752,1540325866,188964047,101815282,1883549730,1774537487,1306717763,561084592]
theorem pubFrontier05_bytes : PublicFieldBlockCodec.encodeDigest pubFrontier05 = octets [72,196,254,85,234,129,207,91,207,92,67,11,242,147,17,6,34,176,68,112,15,75,197,105,67,238,226,77,176,120,113,33] := by rfl
def pubFrontier06 : SemanticPublicWire.Digest := ![244193611,984304317,1467689208,2063463197,1766003332,1300835127,1578947755,745931587]
theorem pubFrontier06_bytes : PublicFieldBlockCodec.encodeDigest pubFrontier06 = octets [75,25,142,14,189,74,171,58,248,40,123,87,29,243,253,122,132,18,67,105,55,43,137,77,171,212,28,94,67,3,118,44] := by rfl
def pubFrontier07 : SemanticPublicWire.Digest := ![673192756,38070812,1453532835,1340577407,368420458,1834405704,270061815,711700631]
theorem pubFrontier07_bytes : PublicFieldBlockCodec.encodeDigest pubFrontier07 = octets [52,27,32,40,28,234,68,2,163,38,163,86,127,150,231,79,106,166,245,21,72,207,86,109,247,208,24,16,151,176,107,42] := by rfl
def pubFrontier08 : SemanticPublicWire.Digest := ![27092219,1272373356,998194489,1458413288,887470405,1204987730,864453460,553704718]
theorem pubFrontier08_bytes : PublicFieldBlockCodec.encodeDigest pubFrontier08 = octets [251,100,157,1,108,224,214,75,57,61,127,59,232,158,237,86,69,185,229,52,82,167,210,71,84,131,134,51,14,221,0,33] := by rfl
def pubFrontier09 : SemanticPublicWire.Digest := ![1972918328,1234090299,977162835,1704494754,1617603773,1819200880,906453206,1653526885]
theorem pubFrontier09_bytes : PublicFieldBlockCodec.encodeDigest pubFrontier09 = octets [56,88,152,117,59,185,142,73,83,82,62,58,162,134,152,101,189,172,106,96,112,205,110,108,214,96,7,54,101,209,142,98] := by rfl
def pubFrontier10 : SemanticPublicWire.Digest := ![418360492,472096212,871749117,98906847,2026788776,1504737042,407274798,1800828893]
theorem pubFrontier10_bytes : PublicFieldBlockCodec.encodeDigest pubFrontier10 = octets [172,172,239,24,212,157,35,28,253,213,245,51,223,50,229,5,168,87,206,120,18,119,176,89,46,133,70,24,221,119,86,107] := by rfl
def pubFrontier11 : SemanticPublicWire.Digest := ![986339640,660349625,1012157959,454024326,987656904,622864739,1150440730,1280042062]
theorem pubFrontier11_bytes : PublicFieldBlockCodec.encodeDigest pubFrontier11 = octets [56,89,202,58,185,34,92,39,7,78,84,60,134,220,15,27,200,114,222,58,99,41,32,37,26,85,146,68,78,228,75,76] := by rfl
def pubFrontier12 : SemanticPublicWire.Digest := ![2118470693,1706590589,2128512933,167263577,409542414,1323179656,1880070613,2053396184]
theorem pubFrontier12_bytes : PublicFieldBlockCodec.encodeDigest pubFrontier12 = octets [37,76,69,126,125,129,184,101,165,135,222,126,89,61,248,9,14,31,105,24,136,30,222,78,213,153,15,112,216,86,100,122] := by rfl
def pubFrontier13 : SemanticPublicWire.Digest := ![260546973,1375125357,1584234519,1097072342,1685367984,1070989054,2113798037,958210542]
theorem pubFrontier13_bytes : PublicFieldBlockCodec.encodeDigest pubFrontier13 = octets [157,161,135,15,109,191,246,81,23,128,109,94,214,254,99,65,176,172,116,100,254,254,213,63,149,255,253,125,238,33,29,57] := by rfl
def pubFrontier14 : SemanticPublicWire.Digest := ![1239966481,992485427,1397515674,466658549,2071909237,712995354,2047452742,1680224983]
theorem pubFrontier14_bytes : PublicFieldBlockCodec.encodeDigest pubFrontier14 = octets [17,99,232,73,51,32,40,59,154,101,76,83,245,164,208,27,117,211,126,123,26,114,127,42,70,166,9,122,215,50,38,100] := by rfl
def pubFrontier15 : SemanticPublicWire.Digest := ![1796237568,1862343136,1954463912,1190686266,364700025,46960257,671215600,1214723477]
theorem pubFrontier15_bytes : PublicFieldBlockCodec.encodeDigest pubFrontier15 = octets [0,105,16,107,224,25,1,111,168,192,126,116,58,110,248,70,121,225,188,21,129,142,204,2,240,239,1,40,149,53,103,72] := by rfl
def pubFrontier16 : SemanticPublicWire.Digest := ![1127845264,662862400,84021756,995080286,1419670571,1966281459,837284626,2083375353]
theorem pubFrontier16_bytes : PublicFieldBlockCodec.encodeDigest pubFrontier16 = octets [144,141,57,67,64,122,130,39,252,17,2,5,94,184,79,59,43,116,158,84,243,18,51,117,18,243,231,49,249,200,45,124] := by rfl
def pubFrontier17 : SemanticPublicWire.Digest := ![1321679286,782621548,1415820264,74436574,776350425,323154748,429051705,1299980413]
theorem pubFrontier17_bytes : PublicFieldBlockCodec.encodeDigest pubFrontier17 = octets [182,57,199,78,108,219,165,46,232,179,99,84,222,207,111,4,217,42,70,46,60,243,66,19,57,207,146,25,125,32,124,77] := by rfl
def pubFrontier18 : SemanticPublicWire.Digest := ![1519171444,1235587172,1671492368,1449613582,547369941,1621086153,266860322,450526803]
theorem pubFrontier18_bytes : PublicFieldBlockCodec.encodeDigest pubFrontier18 = octets [116,183,140,90,100,144,165,73,16,243,160,99,14,89,103,86,213,51,160,32,201,207,159,96,34,247,231,15,83,126,218,26] := by rfl
def pubFrontier19 : SemanticPublicWire.Digest := ![19381883,1308966873,251977766,474343397,2069732268,1863820229,152153379,665567443]
theorem pubFrontier19_bytes : PublicFieldBlockCodec.encodeDigest pubFrontier19 = octets [123,190,39,1,217,63,5,78,38,224,4,15,229,231,69,28,172,155,93,123,197,163,23,111,35,173,17,9,211,192,171,39] := by rfl
def pubFrontier : SemanticPublicWire.Frontier := ![pubFrontier00,pubFrontier01,pubFrontier02,pubFrontier03,pubFrontier04,pubFrontier05,pubFrontier06,pubFrontier07,pubFrontier08,pubFrontier09,pubFrontier10,pubFrontier11,pubFrontier12,pubFrontier13,pubFrontier14,pubFrontier15,pubFrontier16,pubFrontier17,pubFrontier18,pubFrontier19]
theorem pubFrontier_bytes : PublicFieldBlockCodec.encodeFrontier pubFrontier = octets [160,226,195,85,172,238,159,46,125,115,20,92,110,239,32,53,237,202,209,58,197,93,226,17,2,64,220,15,44,79,216,68] ++ octets [200,30,70,52,243,39,23,26,152,166,82,94,13,218,247,91,220,133,34,53,173,98,242,48,30,39,144,31,198,63,59,2] ++ octets [106,175,191,66,37,158,165,7,90,100,249,55,169,196,73,39,208,105,65,115,225,12,221,53,127,165,125,70,2,139,87,83] ++ octets [91,58,14,63,187,99,135,67,119,59,89,47,101,175,131,117,35,205,216,74,41,157,59,55,25,182,25,121,21,85,177,120] ++ octets [62,185,11,84,185,239,40,40,161,49,20,56,246,242,89,16,87,146,125,102,5,17,194,100,139,155,28,12,232,192,152,110] ++ octets [72,196,254,85,234,129,207,91,207,92,67,11,242,147,17,6,34,176,68,112,15,75,197,105,67,238,226,77,176,120,113,33] ++ octets [75,25,142,14,189,74,171,58,248,40,123,87,29,243,253,122,132,18,67,105,55,43,137,77,171,212,28,94,67,3,118,44] ++ octets [52,27,32,40,28,234,68,2,163,38,163,86,127,150,231,79,106,166,245,21,72,207,86,109,247,208,24,16,151,176,107,42] ++ octets [251,100,157,1,108,224,214,75,57,61,127,59,232,158,237,86,69,185,229,52,82,167,210,71,84,131,134,51,14,221,0,33] ++ octets [56,88,152,117,59,185,142,73,83,82,62,58,162,134,152,101,189,172,106,96,112,205,110,108,214,96,7,54,101,209,142,98] ++ octets [172,172,239,24,212,157,35,28,253,213,245,51,223,50,229,5,168,87,206,120,18,119,176,89,46,133,70,24,221,119,86,107] ++ octets [56,89,202,58,185,34,92,39,7,78,84,60,134,220,15,27,200,114,222,58,99,41,32,37,26,85,146,68,78,228,75,76] ++ octets [37,76,69,126,125,129,184,101,165,135,222,126,89,61,248,9,14,31,105,24,136,30,222,78,213,153,15,112,216,86,100,122] ++ octets [157,161,135,15,109,191,246,81,23,128,109,94,214,254,99,65,176,172,116,100,254,254,213,63,149,255,253,125,238,33,29,57] ++ octets [17,99,232,73,51,32,40,59,154,101,76,83,245,164,208,27,117,211,126,123,26,114,127,42,70,166,9,122,215,50,38,100] ++ octets [0,105,16,107,224,25,1,111,168,192,126,116,58,110,248,70,121,225,188,21,129,142,204,2,240,239,1,40,149,53,103,72] ++ octets [144,141,57,67,64,122,130,39,252,17,2,5,94,184,79,59,43,116,158,84,243,18,51,117,18,243,231,49,249,200,45,124] ++ octets [182,57,199,78,108,219,165,46,232,179,99,84,222,207,111,4,217,42,70,46,60,243,66,19,57,207,146,25,125,32,124,77] ++ octets [116,183,140,90,100,144,165,73,16,243,160,99,14,89,103,86,213,51,160,32,201,207,159,96,34,247,231,15,83,126,218,26] ++ octets [123,190,39,1,217,63,5,78,38,224,4,15,229,231,69,28,172,155,93,123,197,163,23,111,35,173,17,9,211,192,171,39] := by
  simp only [PublicFieldBlockCodec.encodeFrontier,FixedWidthDecoder.encode,pubFrontier,List.ofFn_succ,List.ofFn_zero,List.flatMap_cons,List.flatMap_nil,Function.comp_apply,Matrix.cons_val_zero,Matrix.cons_val_succ]
  rw [pubFrontier00_bytes, pubFrontier01_bytes, pubFrontier02_bytes, pubFrontier03_bytes, pubFrontier04_bytes, pubFrontier05_bytes, pubFrontier06_bytes, pubFrontier07_bytes, pubFrontier08_bytes, pubFrontier09_bytes, pubFrontier10_bytes, pubFrontier11_bytes, pubFrontier12_bytes, pubFrontier13_bytes, pubFrontier14_bytes, pubFrontier15_bytes, pubFrontier16_bytes, pubFrontier17_bytes, pubFrontier18_bytes, pubFrontier19_bytes]
  simp only [List.append_nil,List.append_assoc]
def pubCommon : SemanticPublicWire.Common where
  anchor := pubAnchor
  nullifier := pubNullifier
  assetId := 77
  change := pubChange
  nextPairIndex := ⟨1, by omega⟩
  snapshotFrontier := pubSnapshot
  nextRoot := pubNextRoot
  nextFrontier := pubFrontier
  pool := ⟨octets [111,103,154,43,213,207,171,0,120,58,108,164,148,172,232,101,140,5,73,122,157,74,140,204,177,130,24,145,137,12,52,83],by rfl⟩
  deploymentDomain := ⟨octets [5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5],by rfl⟩
  destination := none

def pinnedPublicWire : SemanticPublicWire.Wire := .transfer pubCommon pubRecipient
def pinnedDecodedPublic := SemanticPublicWire.toPublic pinnedPublicWire

theorem pinned_public_shape : PublicOptionShape.canonical pinnedDecodedPublic := by
  simp only [pinnedDecodedPublic,pinnedPublicWire,SemanticPublicWire.toPublic,pubCommon,
    PublicOptionShape.canonical,PublicOptionShape.bindingLengths,Option.isSome_some,
    Option.map_none,octets_length,List.length_cons,List.length_nil,true_and,and_self]
  intro d hd
  contradiction
def publicEncodingAtom000 : Bytes := octets [0]
theorem publicEncodingAtom000_length : publicEncodingAtom000.length = 1 := by rfl
def publicEncodingAtom001 : Bytes := octets [207,86,58,107,27,24,53,0,47,125,130,125,236,74,149,108,193,59,224,39,39,50,183,114,26,96,61,17,126,222,163,6]
theorem publicEncodingAtom001_length : publicEncodingAtom001.length = 32 := by rfl
def publicEncodingAtom002 : Bytes := octets [74,235,13,67,63,204,126,28,128,147,128,70,82,120,58,67,228,4,19,122,78,187,40,8,92,228,95,7,247,244,208,96]
theorem publicEncodingAtom002_length : publicEncodingAtom002.length = 32 := by rfl
def publicEncodingAtom003 : Bytes := octets [77,0,0,0]
theorem publicEncodingAtom003_length : publicEncodingAtom003.length = 4 := by rfl
def publicEncodingAtom004 : Bytes := octets [1]
theorem publicEncodingAtom004_length : publicEncodingAtom004.length = 1 := by rfl
def publicEncodingAtom005 : Bytes := octets [98,235,242,88,34,61,120,62,229,254,204,35,44,143,136,70,90,56,197,41,180,240,143,18,216,130,197,88,155,112,209,46]
theorem publicEncodingAtom005_length : publicEncodingAtom005.length = 32 := by rfl
def publicEncodingAtom006 : Bytes := octets [47,66,212,42,38,217,93,75,148,190,138,9,60,235,219,6,16,209,200,13,99,59,150,100,156,71,122,81,104,184,85,78]
theorem publicEncodingAtom006_length : publicEncodingAtom006.length = 32 := by rfl
def publicEncodingAtom007 : Bytes := octets [1,0,0,0,0,0,0,0]
theorem publicEncodingAtom007_length : publicEncodingAtom007.length = 8 := by rfl
def publicEncodingAtom008 : Bytes := octets [43,199,218,42,70,154,47,41,109,167,75,93,185,58,91,97,36,65,187,99,81,197,88,43,1,122,61,36,28,50,133,110]
theorem publicEncodingAtom008_length : publicEncodingAtom008.length = 32 := by rfl
def publicEncodingAtom009 : Bytes := octets [235,242,112,8,230,167,79,86,213,99,65,31,155,22,230,115,109,214,51,109,67,248,134,34,158,228,215,44,40,233,227,61]
theorem publicEncodingAtom009_length : publicEncodingAtom009.length = 32 := by rfl
def publicEncodingAtom010 : Bytes := octets [106,175,191,66,37,158,165,7,90,100,249,55,169,196,73,39,208,105,65,115,225,12,221,53,127,165,125,70,2,139,87,83]
theorem publicEncodingAtom010_length : publicEncodingAtom010.length = 32 := by rfl
def publicEncodingAtom011 : Bytes := octets [91,58,14,63,187,99,135,67,119,59,89,47,101,175,131,117,35,205,216,74,41,157,59,55,25,182,25,121,21,85,177,120]
theorem publicEncodingAtom011_length : publicEncodingAtom011.length = 32 := by rfl
def publicEncodingAtom012 : Bytes := octets [62,185,11,84,185,239,40,40,161,49,20,56,246,242,89,16,87,146,125,102,5,17,194,100,139,155,28,12,232,192,152,110]
theorem publicEncodingAtom012_length : publicEncodingAtom012.length = 32 := by rfl
def publicEncodingAtom013 : Bytes := octets [72,196,254,85,234,129,207,91,207,92,67,11,242,147,17,6,34,176,68,112,15,75,197,105,67,238,226,77,176,120,113,33]
theorem publicEncodingAtom013_length : publicEncodingAtom013.length = 32 := by rfl
def publicEncodingAtom014 : Bytes := octets [75,25,142,14,189,74,171,58,248,40,123,87,29,243,253,122,132,18,67,105,55,43,137,77,171,212,28,94,67,3,118,44]
theorem publicEncodingAtom014_length : publicEncodingAtom014.length = 32 := by rfl
def publicEncodingAtom015 : Bytes := octets [52,27,32,40,28,234,68,2,163,38,163,86,127,150,231,79,106,166,245,21,72,207,86,109,247,208,24,16,151,176,107,42]
theorem publicEncodingAtom015_length : publicEncodingAtom015.length = 32 := by rfl
def publicEncodingAtom016 : Bytes := octets [251,100,157,1,108,224,214,75,57,61,127,59,232,158,237,86,69,185,229,52,82,167,210,71,84,131,134,51,14,221,0,33]
theorem publicEncodingAtom016_length : publicEncodingAtom016.length = 32 := by rfl
def publicEncodingAtom017 : Bytes := octets [56,88,152,117,59,185,142,73,83,82,62,58,162,134,152,101,189,172,106,96,112,205,110,108,214,96,7,54,101,209,142,98]
theorem publicEncodingAtom017_length : publicEncodingAtom017.length = 32 := by rfl
def publicEncodingAtom018 : Bytes := octets [172,172,239,24,212,157,35,28,253,213,245,51,223,50,229,5,168,87,206,120,18,119,176,89,46,133,70,24,221,119,86,107]
theorem publicEncodingAtom018_length : publicEncodingAtom018.length = 32 := by rfl
def publicEncodingAtom019 : Bytes := octets [56,89,202,58,185,34,92,39,7,78,84,60,134,220,15,27,200,114,222,58,99,41,32,37,26,85,146,68,78,228,75,76]
theorem publicEncodingAtom019_length : publicEncodingAtom019.length = 32 := by rfl
def publicEncodingAtom020 : Bytes := octets [37,76,69,126,125,129,184,101,165,135,222,126,89,61,248,9,14,31,105,24,136,30,222,78,213,153,15,112,216,86,100,122]
theorem publicEncodingAtom020_length : publicEncodingAtom020.length = 32 := by rfl
def publicEncodingAtom021 : Bytes := octets [157,161,135,15,109,191,246,81,23,128,109,94,214,254,99,65,176,172,116,100,254,254,213,63,149,255,253,125,238,33,29,57]
theorem publicEncodingAtom021_length : publicEncodingAtom021.length = 32 := by rfl
def publicEncodingAtom022 : Bytes := octets [17,99,232,73,51,32,40,59,154,101,76,83,245,164,208,27,117,211,126,123,26,114,127,42,70,166,9,122,215,50,38,100]
theorem publicEncodingAtom022_length : publicEncodingAtom022.length = 32 := by rfl
def publicEncodingAtom023 : Bytes := octets [0,105,16,107,224,25,1,111,168,192,126,116,58,110,248,70,121,225,188,21,129,142,204,2,240,239,1,40,149,53,103,72]
theorem publicEncodingAtom023_length : publicEncodingAtom023.length = 32 := by rfl
def publicEncodingAtom024 : Bytes := octets [144,141,57,67,64,122,130,39,252,17,2,5,94,184,79,59,43,116,158,84,243,18,51,117,18,243,231,49,249,200,45,124]
theorem publicEncodingAtom024_length : publicEncodingAtom024.length = 32 := by rfl
def publicEncodingAtom025 : Bytes := octets [182,57,199,78,108,219,165,46,232,179,99,84,222,207,111,4,217,42,70,46,60,243,66,19,57,207,146,25,125,32,124,77]
theorem publicEncodingAtom025_length : publicEncodingAtom025.length = 32 := by rfl
def publicEncodingAtom026 : Bytes := octets [116,183,140,90,100,144,165,73,16,243,160,99,14,89,103,86,213,51,160,32,201,207,159,96,34,247,231,15,83,126,218,26]
theorem publicEncodingAtom026_length : publicEncodingAtom026.length = 32 := by rfl
def publicEncodingAtom027 : Bytes := octets [123,190,39,1,217,63,5,78,38,224,4,15,229,231,69,28,172,155,93,123,197,163,23,111,35,173,17,9,211,192,171,39]
theorem publicEncodingAtom027_length : publicEncodingAtom027.length = 32 := by rfl
def publicEncodingAtom028 : Bytes := octets [88,32,216,66,236,216,234,71,5,245,72,35,129,18,71,20,172,123,6,71,140,38,43,116,171,126,113,15,191,175,154,22]
theorem publicEncodingAtom028_length : publicEncodingAtom028.length = 32 := by rfl
def publicEncodingAtom029 : Bytes := octets [160,226,195,85,172,238,159,46,125,115,20,92,110,239,32,53,237,202,209,58,197,93,226,17,2,64,220,15,44,79,216,68]
theorem publicEncodingAtom029_length : publicEncodingAtom029.length = 32 := by rfl
def publicEncodingAtom030 : Bytes := octets [200,30,70,52,243,39,23,26,152,166,82,94,13,218,247,91,220,133,34,53,173,98,242,48,30,39,144,31,198,63,59,2]
theorem publicEncodingAtom030_length : publicEncodingAtom030.length = 32 := by rfl
def publicEncodingAtom031 : Bytes := octets [111,103,154,43,213,207,171,0,120,58,108,164,148,172,232,101,140,5,73,122,157,74,140,204,177,130,24,145,137,12,52,83]
theorem publicEncodingAtom031_length : publicEncodingAtom031.length = 32 := by rfl
def publicEncodingAtom032 : Bytes := octets [5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5]
theorem publicEncodingAtom032_length : publicEncodingAtom032.length = 32 := by rfl
def publicEncodingAtom033 : Bytes := octets [0,207,86,58,107,27,24,53,0,47,125,130,125,236,74,149,108,193,59,224,39,39,50,183,114,26,96,61,17,126,222,163,6,74,235,13,67,63,204,126,28,128,147,128,70,82,120,58,67,228,4,19,122,78,187,40,8,92,228,95,7,247,244,208,96,77,0,0,0,1,98,235,242,88,34,61,120,62,229,254,204,35,44,143,136,70,90,56,197,41,180,240,143,18,216,130,197,88,155,112,209,46,47,66,212,42,38,217,93,75,148,190,138,9,60,235,219,6,16,209,200,13,99,59,150,100,156,71]
theorem publicEncodingAtom033_length : publicEncodingAtom033.length = 128 := by rfl
def publicEncodingAtom034 : Bytes := octets [122,81,104,184,85,78,0,1,0,0,0,0,0,0,0,43,199,218,42,70,154,47,41,109,167,75,93,185,58,91,97,36,65,187,99,81,197,88,43,1,122,61,36,28,50,133,110,235,242,112,8,230,167,79,86,213,99,65,31,155,22,230,115,109,214,51,109,67,248,134,34,158,228,215,44,40,233,227,61,106,175,191,66,37,158,165,7,90,100,249,55,169,196,73,39,208,105,65,115,225,12,221,53,127,165,125,70,2,139,87,83,91,58,14,63,187,99,135,67,119,59,89,47,101,175,131,117,35]
theorem publicEncodingAtom034_length : publicEncodingAtom034.length = 128 := by rfl
def publicEncodingAtom035 : Bytes := octets [205,216,74,41,157,59,55,25,182,25,121,21,85,177,120,62,185,11,84,185,239,40,40,161,49,20,56,246,242,89,16,87,146,125,102,5,17,194,100,139,155,28,12,232,192,152,110,72,196,254,85,234,129,207,91,207,92,67,11,242,147,17,6,34,176,68,112,15,75,197,105,67,238,226,77,176,120,113,33,75,25,142,14,189,74,171,58,248,40,123,87,29,243,253,122,132,18,67,105,55,43,137,77,171,212,28,94,67,3,118,44,52,27,32,40,28,234,68,2,163,38,163,86,127,150,231,79,106]
theorem publicEncodingAtom035_length : publicEncodingAtom035.length = 128 := by rfl
def publicEncodingAtom036 : Bytes := octets [166,245,21,72,207,86,109,247,208,24,16,151,176,107,42,251,100,157,1,108,224,214,75,57,61,127,59,232,158,237,86,69,185,229,52,82,167,210,71,84,131,134,51,14,221,0,33,56,88,152,117,59,185,142,73,83,82,62,58,162,134,152,101,189,172,106,96,112,205,110,108,214,96,7,54,101,209,142,98,172,172,239,24,212,157,35,28,253,213,245,51,223,50,229,5,168,87,206,120,18,119,176,89,46,133,70,24,221,119,86,107,56,89,202,58,185,34,92,39,7,78,84,60,134,220,15,27,200]
theorem publicEncodingAtom036_length : publicEncodingAtom036.length = 128 := by rfl
def publicEncodingAtom037 : Bytes := octets [114,222,58,99,41,32,37,26,85,146,68,78,228,75,76,37,76,69,126,125,129,184,101,165,135,222,126,89,61,248,9,14,31,105,24,136,30,222,78,213,153,15,112,216,86,100,122,157,161,135,15,109,191,246,81,23,128,109,94,214,254,99,65,176,172,116,100,254,254,213,63,149,255,253,125,238,33,29,57,17,99,232,73,51,32,40,59,154,101,76,83,245,164,208,27,117,211,126,123,26,114,127,42,70,166,9,122,215,50,38,100,0,105,16,107,224,25,1,111,168,192,126,116,58,110,248,70,121]
theorem publicEncodingAtom037_length : publicEncodingAtom037.length = 128 := by rfl
def publicEncodingAtom038 : Bytes := octets [225,188,21,129,142,204,2,240,239,1,40,149,53,103,72,144,141,57,67,64,122,130,39,252,17,2,5,94,184,79,59,43,116,158,84,243,18,51,117,18,243,231,49,249,200,45,124,182,57,199,78,108,219,165,46,232,179,99,84,222,207,111,4,217,42,70,46,60,243,66,19,57,207,146,25,125,32,124,77,116,183,140,90,100,144,165,73,16,243,160,99,14,89,103,86,213,51,160,32,201,207,159,96,34,247,231,15,83,126,218,26,123,190,39,1,217,63,5,78,38,224,4,15,229,231,69,28,172]
theorem publicEncodingAtom038_length : publicEncodingAtom038.length = 128 := by rfl
def publicEncodingAtom039 : Bytes := octets [155,93,123,197,163,23,111,35,173,17,9,211,192,171,39,88,32,216,66,236,216,234,71,5,245,72,35,129,18,71,20,172,123,6,71,140,38,43,116,171,126,113,15,191,175,154,22,160,226,195,85,172,238,159,46,125,115,20,92,110,239,32,53,237,202,209,58,197,93,226,17,2,64,220,15,44,79,216,68,200,30,70,52,243,39,23,26,152,166,82,94,13,218,247,91,220,133,34,53,173,98,242,48,30,39,144,31,198,63,59,2,106,175,191,66,37,158,165,7,90,100,249,55,169,196,73,39,208]
theorem publicEncodingAtom039_length : publicEncodingAtom039.length = 128 := by rfl
def publicEncodingAtom040 : Bytes := octets [105,65,115,225,12,221,53,127,165,125,70,2,139,87,83,91,58,14,63,187,99,135,67,119,59,89,47,101,175,131,117,35,205,216,74,41,157,59,55,25,182,25,121,21,85,177,120,62,185,11,84,185,239,40,40,161,49,20,56,246,242,89,16,87,146,125,102,5,17,194,100,139,155,28,12,232,192,152,110,72,196,254,85,234,129,207,91,207,92,67,11,242,147,17,6,34,176,68,112,15,75,197,105,67,238,226,77,176,120,113,33,75,25,142,14,189,74,171,58,248,40,123,87,29,243,253,122,132]
theorem publicEncodingAtom040_length : publicEncodingAtom040.length = 128 := by rfl
def publicEncodingAtom041 : Bytes := octets [18,67,105,55,43,137,77,171,212,28,94,67,3,118,44,52,27,32,40,28,234,68,2,163,38,163,86,127,150,231,79,106,166,245,21,72,207,86,109,247,208,24,16,151,176,107,42,251,100,157,1,108,224,214,75,57,61,127,59,232,158,237,86,69,185,229,52,82,167,210,71,84,131,134,51,14,221,0,33,56,88,152,117,59,185,142,73,83,82,62,58,162,134,152,101,189,172,106,96,112,205,110,108,214,96,7,54,101,209,142,98,172,172,239,24,212,157,35,28,253,213,245,51,223,50,229,5,168]
theorem publicEncodingAtom041_length : publicEncodingAtom041.length = 128 := by rfl
def publicEncodingAtom042 : Bytes := octets [87,206,120,18,119,176,89,46,133,70,24,221,119,86,107,56,89,202,58,185,34,92,39,7,78,84,60,134,220,15,27,200,114,222,58,99,41,32,37,26,85,146,68,78,228,75,76,37,76,69,126,125,129,184,101,165,135,222,126,89,61,248,9,14,31,105,24,136,30,222,78,213,153,15,112,216,86,100,122,157,161,135,15,109,191,246,81,23,128,109,94,214,254,99,65,176,172,116,100,254,254,213,63,149,255,253,125,238,33,29,57,17,99,232,73,51,32,40,59,154,101,76,83,245,164,208,27,117]
theorem publicEncodingAtom042_length : publicEncodingAtom042.length = 128 := by rfl
def publicEncodingAtom043 : Bytes := octets [211,126,123,26,114,127,42,70,166,9,122,215,50,38,100,0,105,16,107,224,25,1,111,168,192,126,116,58,110,248,70,121,225,188,21,129,142,204,2,240,239,1,40,149,53,103,72,144,141,57,67,64,122,130,39,252,17,2,5,94,184,79,59,43,116,158,84,243,18,51,117,18,243,231,49,249,200,45,124,182,57,199,78,108,219,165,46,232,179,99,84,222,207,111,4,217,42,70,46,60,243,66,19,57,207,146,25,125,32,124,77,116,183,140,90,100,144,165,73,16,243,160,99,14,89,103,86,213]
theorem publicEncodingAtom043_length : publicEncodingAtom043.length = 128 := by rfl
def publicEncodingAtom044 : Bytes := octets [51,160,32,201,207,159,96,34,247,231,15,83,126,218,26,123,190,39,1,217,63,5,78,38,224,4,15,229,231,69,28,172,155,93,123,197,163,23,111,35,173,17,9,211,192,171,39,111,103,154,43,213,207,171,0,120,58,108,164,148,172,232,101,140,5,73,122,157,74,140,204,177,130,24,145,137,12,52,83,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,0]
theorem publicEncodingAtom044_length : publicEncodingAtom044.length = 112 := by rfl
def publicEncoding : Bytes := publicEncodingAtom000 ++ publicEncodingAtom001 ++ publicEncodingAtom002 ++ publicEncodingAtom003 ++ publicEncodingAtom004 ++ publicEncodingAtom005 ++ publicEncodingAtom006 ++ publicEncodingAtom000 ++ publicEncodingAtom007 ++ publicEncodingAtom008 ++ publicEncodingAtom009 ++ publicEncodingAtom010 ++ publicEncodingAtom011 ++ publicEncodingAtom012 ++ publicEncodingAtom013 ++ publicEncodingAtom014 ++ publicEncodingAtom015 ++ publicEncodingAtom016 ++ publicEncodingAtom017 ++ publicEncodingAtom018 ++ publicEncodingAtom019 ++ publicEncodingAtom020 ++ publicEncodingAtom021 ++ publicEncodingAtom022 ++ publicEncodingAtom023 ++ publicEncodingAtom024 ++ publicEncodingAtom025 ++ publicEncodingAtom026 ++ publicEncodingAtom027 ++ publicEncodingAtom028 ++ publicEncodingAtom029 ++ publicEncodingAtom030 ++ publicEncodingAtom010 ++ publicEncodingAtom011 ++ publicEncodingAtom012 ++ publicEncodingAtom013 ++ publicEncodingAtom014 ++ publicEncodingAtom015 ++ publicEncodingAtom016 ++ publicEncodingAtom017 ++ publicEncodingAtom018 ++ publicEncodingAtom019 ++ publicEncodingAtom020 ++ publicEncodingAtom021 ++ publicEncodingAtom022 ++ publicEncodingAtom023 ++ publicEncodingAtom024 ++ publicEncodingAtom025 ++ publicEncodingAtom026 ++ publicEncodingAtom027 ++ publicEncodingAtom031 ++ publicEncodingAtom032 ++ publicEncodingAtom000
def publicEncodingRight : Bytes := (publicEncodingAtom033 ++ publicEncodingAtom034 ++ publicEncodingAtom035 ++ publicEncodingAtom036 ++ publicEncodingAtom037 ++ publicEncodingAtom038 ++ publicEncodingAtom039 ++ publicEncodingAtom040 ++ publicEncodingAtom041 ++ publicEncodingAtom042 ++ publicEncodingAtom043 ++ publicEncodingAtom044)
theorem publicEncodingRight_source : publicBytes = publicEncodingRight := by rfl
attribute [local irreducible] publicEncodingAtom000 publicEncodingAtom001 publicEncodingAtom002 publicEncodingAtom003 publicEncodingAtom004 publicEncodingAtom005 publicEncodingAtom006 publicEncodingAtom007 publicEncodingAtom008 publicEncodingAtom009 publicEncodingAtom010 publicEncodingAtom011 publicEncodingAtom012 publicEncodingAtom013 publicEncodingAtom014 publicEncodingAtom015 publicEncodingAtom016 publicEncodingAtom017 publicEncodingAtom018 publicEncodingAtom019 publicEncodingAtom020 publicEncodingAtom021 publicEncodingAtom022 publicEncodingAtom023 publicEncodingAtom024 publicEncodingAtom025 publicEncodingAtom026 publicEncodingAtom027 publicEncodingAtom028 publicEncodingAtom029 publicEncodingAtom030 publicEncodingAtom031 publicEncodingAtom032 publicEncodingAtom033 publicEncodingAtom034 publicEncodingAtom035 publicEncodingAtom036 publicEncodingAtom037 publicEncodingAtom038 publicEncodingAtom039 publicEncodingAtom040 publicEncodingAtom041 publicEncodingAtom042 publicEncodingAtom043 publicEncodingAtom044
theorem publicEncodingCell000 : slice publicEncoding 0 64 = slice publicEncodingRight 0 64 := by
  simp only [slice, publicEncoding, publicEncodingRight, publicEncodingAtom000, publicEncodingAtom001, publicEncodingAtom002, publicEncodingAtom033, publicEncodingAtom000_length, publicEncodingAtom001_length, publicEncodingAtom002_length, publicEncodingAtom003_length, publicEncodingAtom004_length, publicEncodingAtom005_length, publicEncodingAtom006_length, publicEncodingAtom007_length, publicEncodingAtom008_length, publicEncodingAtom009_length, publicEncodingAtom010_length, publicEncodingAtom011_length, publicEncodingAtom012_length, publicEncodingAtom013_length, publicEncodingAtom014_length, publicEncodingAtom015_length, publicEncodingAtom016_length, publicEncodingAtom017_length, publicEncodingAtom018_length, publicEncodingAtom019_length, publicEncodingAtom020_length, publicEncodingAtom021_length, publicEncodingAtom022_length, publicEncodingAtom023_length, publicEncodingAtom024_length, publicEncodingAtom025_length, publicEncodingAtom026_length, publicEncodingAtom027_length, publicEncodingAtom028_length, publicEncodingAtom029_length, publicEncodingAtom030_length, publicEncodingAtom031_length, publicEncodingAtom032_length, publicEncodingAtom033_length, publicEncodingAtom034_length, publicEncodingAtom035_length, publicEncodingAtom036_length, publicEncodingAtom037_length, publicEncodingAtom038_length, publicEncodingAtom039_length, publicEncodingAtom040_length, publicEncodingAtom041_length, publicEncodingAtom042_length, publicEncodingAtom043_length, publicEncodingAtom044_length, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem publicEncodingCell001 : slice publicEncoding 64 64 = slice publicEncodingRight 64 64 := by
  have dL0 : publicEncodingAtom000.drop 64 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom000_length] <;> omega)
  have dL1 : publicEncodingAtom001.drop 63 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom001_length] <;> omega)
  simp only [slice, publicEncoding, publicEncodingRight, publicEncodingAtom002, publicEncodingAtom003, publicEncodingAtom004, publicEncodingAtom005, publicEncodingAtom006, publicEncodingAtom033, publicEncodingAtom000_length, publicEncodingAtom001_length, publicEncodingAtom002_length, publicEncodingAtom003_length, publicEncodingAtom004_length, publicEncodingAtom005_length, publicEncodingAtom006_length, publicEncodingAtom007_length, publicEncodingAtom008_length, publicEncodingAtom009_length, publicEncodingAtom010_length, publicEncodingAtom011_length, publicEncodingAtom012_length, publicEncodingAtom013_length, publicEncodingAtom014_length, publicEncodingAtom015_length, publicEncodingAtom016_length, publicEncodingAtom017_length, publicEncodingAtom018_length, publicEncodingAtom019_length, publicEncodingAtom020_length, publicEncodingAtom021_length, publicEncodingAtom022_length, publicEncodingAtom023_length, publicEncodingAtom024_length, publicEncodingAtom025_length, publicEncodingAtom026_length, publicEncodingAtom027_length, publicEncodingAtom028_length, publicEncodingAtom029_length, publicEncodingAtom030_length, publicEncodingAtom031_length, publicEncodingAtom032_length, publicEncodingAtom033_length, publicEncodingAtom034_length, publicEncodingAtom035_length, publicEncodingAtom036_length, publicEncodingAtom037_length, publicEncodingAtom038_length, publicEncodingAtom039_length, publicEncodingAtom040_length, publicEncodingAtom041_length, publicEncodingAtom042_length, publicEncodingAtom043_length, publicEncodingAtom044_length, dL0, dL1, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem publicEncodingCell002 : slice publicEncoding 128 64 = slice publicEncodingRight 128 64 := by
  have dL0 : publicEncodingAtom000.drop 128 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom000_length] <;> omega)
  have dL1 : publicEncodingAtom001.drop 127 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom001_length] <;> omega)
  have dL2 : publicEncodingAtom002.drop 95 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom002_length] <;> omega)
  have dL3 : publicEncodingAtom003.drop 63 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom003_length] <;> omega)
  have dL4 : publicEncodingAtom004.drop 59 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom004_length] <;> omega)
  have dL5 : publicEncodingAtom005.drop 58 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom005_length] <;> omega)
  have dR0 : publicEncodingAtom033.drop 128 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom033_length] <;> omega)
  simp only [slice, publicEncoding, publicEncodingRight, publicEncodingAtom000, publicEncodingAtom006, publicEncodingAtom007, publicEncodingAtom008, publicEncodingAtom009, publicEncodingAtom034, publicEncodingAtom000_length, publicEncodingAtom001_length, publicEncodingAtom002_length, publicEncodingAtom003_length, publicEncodingAtom004_length, publicEncodingAtom005_length, publicEncodingAtom006_length, publicEncodingAtom007_length, publicEncodingAtom008_length, publicEncodingAtom009_length, publicEncodingAtom010_length, publicEncodingAtom011_length, publicEncodingAtom012_length, publicEncodingAtom013_length, publicEncodingAtom014_length, publicEncodingAtom015_length, publicEncodingAtom016_length, publicEncodingAtom017_length, publicEncodingAtom018_length, publicEncodingAtom019_length, publicEncodingAtom020_length, publicEncodingAtom021_length, publicEncodingAtom022_length, publicEncodingAtom023_length, publicEncodingAtom024_length, publicEncodingAtom025_length, publicEncodingAtom026_length, publicEncodingAtom027_length, publicEncodingAtom028_length, publicEncodingAtom029_length, publicEncodingAtom030_length, publicEncodingAtom031_length, publicEncodingAtom032_length, publicEncodingAtom033_length, publicEncodingAtom034_length, publicEncodingAtom035_length, publicEncodingAtom036_length, publicEncodingAtom037_length, publicEncodingAtom038_length, publicEncodingAtom039_length, publicEncodingAtom040_length, publicEncodingAtom041_length, publicEncodingAtom042_length, publicEncodingAtom043_length, publicEncodingAtom044_length, dL0, dL1, dL2, dL3, dL4, dL5, dR0, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem publicEncodingCell003 : slice publicEncoding 192 64 = slice publicEncodingRight 192 64 := by
  have dL0 : publicEncodingAtom000.drop 192 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom000_length] <;> omega)
  have dL1 : publicEncodingAtom001.drop 191 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom001_length] <;> omega)
  have dL2 : publicEncodingAtom002.drop 159 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom002_length] <;> omega)
  have dL3 : publicEncodingAtom003.drop 127 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom003_length] <;> omega)
  have dL4 : publicEncodingAtom004.drop 123 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom004_length] <;> omega)
  have dL5 : publicEncodingAtom005.drop 122 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom005_length] <;> omega)
  have dL6 : publicEncodingAtom006.drop 90 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom006_length] <;> omega)
  have dL7 : publicEncodingAtom000.drop 58 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom000_length] <;> omega)
  have dL8 : publicEncodingAtom007.drop 57 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom007_length] <;> omega)
  have dL9 : publicEncodingAtom008.drop 49 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom008_length] <;> omega)
  have dR0 : publicEncodingAtom033.drop 192 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom033_length] <;> omega)
  simp only [slice, publicEncoding, publicEncodingRight, publicEncodingAtom009, publicEncodingAtom010, publicEncodingAtom011, publicEncodingAtom034, publicEncodingAtom000_length, publicEncodingAtom001_length, publicEncodingAtom002_length, publicEncodingAtom003_length, publicEncodingAtom004_length, publicEncodingAtom005_length, publicEncodingAtom006_length, publicEncodingAtom007_length, publicEncodingAtom008_length, publicEncodingAtom009_length, publicEncodingAtom010_length, publicEncodingAtom011_length, publicEncodingAtom012_length, publicEncodingAtom013_length, publicEncodingAtom014_length, publicEncodingAtom015_length, publicEncodingAtom016_length, publicEncodingAtom017_length, publicEncodingAtom018_length, publicEncodingAtom019_length, publicEncodingAtom020_length, publicEncodingAtom021_length, publicEncodingAtom022_length, publicEncodingAtom023_length, publicEncodingAtom024_length, publicEncodingAtom025_length, publicEncodingAtom026_length, publicEncodingAtom027_length, publicEncodingAtom028_length, publicEncodingAtom029_length, publicEncodingAtom030_length, publicEncodingAtom031_length, publicEncodingAtom032_length, publicEncodingAtom033_length, publicEncodingAtom034_length, publicEncodingAtom035_length, publicEncodingAtom036_length, publicEncodingAtom037_length, publicEncodingAtom038_length, publicEncodingAtom039_length, publicEncodingAtom040_length, publicEncodingAtom041_length, publicEncodingAtom042_length, publicEncodingAtom043_length, publicEncodingAtom044_length, dL0, dL1, dL2, dL3, dL4, dL5, dL6, dL7, dL8, dL9, dR0, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem publicEncodingCell004 : slice publicEncoding 256 64 = slice publicEncodingRight 256 64 := by
  have dL0 : publicEncodingAtom000.drop 256 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom000_length] <;> omega)
  have dL1 : publicEncodingAtom001.drop 255 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom001_length] <;> omega)
  have dL2 : publicEncodingAtom002.drop 223 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom002_length] <;> omega)
  have dL3 : publicEncodingAtom003.drop 191 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom003_length] <;> omega)
  have dL4 : publicEncodingAtom004.drop 187 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom004_length] <;> omega)
  have dL5 : publicEncodingAtom005.drop 186 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom005_length] <;> omega)
  have dL6 : publicEncodingAtom006.drop 154 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom006_length] <;> omega)
  have dL7 : publicEncodingAtom000.drop 122 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom000_length] <;> omega)
  have dL8 : publicEncodingAtom007.drop 121 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom007_length] <;> omega)
  have dL9 : publicEncodingAtom008.drop 113 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom008_length] <;> omega)
  have dL10 : publicEncodingAtom009.drop 81 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom009_length] <;> omega)
  have dL11 : publicEncodingAtom010.drop 49 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom010_length] <;> omega)
  have dR0 : publicEncodingAtom033.drop 256 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom033_length] <;> omega)
  have dR1 : publicEncodingAtom034.drop 128 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom034_length] <;> omega)
  simp only [slice, publicEncoding, publicEncodingRight, publicEncodingAtom011, publicEncodingAtom012, publicEncodingAtom013, publicEncodingAtom035, publicEncodingAtom000_length, publicEncodingAtom001_length, publicEncodingAtom002_length, publicEncodingAtom003_length, publicEncodingAtom004_length, publicEncodingAtom005_length, publicEncodingAtom006_length, publicEncodingAtom007_length, publicEncodingAtom008_length, publicEncodingAtom009_length, publicEncodingAtom010_length, publicEncodingAtom011_length, publicEncodingAtom012_length, publicEncodingAtom013_length, publicEncodingAtom014_length, publicEncodingAtom015_length, publicEncodingAtom016_length, publicEncodingAtom017_length, publicEncodingAtom018_length, publicEncodingAtom019_length, publicEncodingAtom020_length, publicEncodingAtom021_length, publicEncodingAtom022_length, publicEncodingAtom023_length, publicEncodingAtom024_length, publicEncodingAtom025_length, publicEncodingAtom026_length, publicEncodingAtom027_length, publicEncodingAtom028_length, publicEncodingAtom029_length, publicEncodingAtom030_length, publicEncodingAtom031_length, publicEncodingAtom032_length, publicEncodingAtom033_length, publicEncodingAtom034_length, publicEncodingAtom035_length, publicEncodingAtom036_length, publicEncodingAtom037_length, publicEncodingAtom038_length, publicEncodingAtom039_length, publicEncodingAtom040_length, publicEncodingAtom041_length, publicEncodingAtom042_length, publicEncodingAtom043_length, publicEncodingAtom044_length, dL0, dL1, dL2, dL3, dL4, dL5, dL6, dL7, dL8, dL9, dL10, dL11, dR0, dR1, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem publicEncodingCell005 : slice publicEncoding 320 64 = slice publicEncodingRight 320 64 := by
  have dL0 : publicEncodingAtom000.drop 320 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom000_length] <;> omega)
  have dL1 : publicEncodingAtom001.drop 319 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom001_length] <;> omega)
  have dL2 : publicEncodingAtom002.drop 287 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom002_length] <;> omega)
  have dL3 : publicEncodingAtom003.drop 255 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom003_length] <;> omega)
  have dL4 : publicEncodingAtom004.drop 251 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom004_length] <;> omega)
  have dL5 : publicEncodingAtom005.drop 250 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom005_length] <;> omega)
  have dL6 : publicEncodingAtom006.drop 218 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom006_length] <;> omega)
  have dL7 : publicEncodingAtom000.drop 186 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom000_length] <;> omega)
  have dL8 : publicEncodingAtom007.drop 185 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom007_length] <;> omega)
  have dL9 : publicEncodingAtom008.drop 177 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom008_length] <;> omega)
  have dL10 : publicEncodingAtom009.drop 145 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom009_length] <;> omega)
  have dL11 : publicEncodingAtom010.drop 113 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom010_length] <;> omega)
  have dL12 : publicEncodingAtom011.drop 81 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom011_length] <;> omega)
  have dL13 : publicEncodingAtom012.drop 49 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom012_length] <;> omega)
  have dR0 : publicEncodingAtom033.drop 320 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom033_length] <;> omega)
  have dR1 : publicEncodingAtom034.drop 192 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom034_length] <;> omega)
  simp only [slice, publicEncoding, publicEncodingRight, publicEncodingAtom013, publicEncodingAtom014, publicEncodingAtom015, publicEncodingAtom035, publicEncodingAtom000_length, publicEncodingAtom001_length, publicEncodingAtom002_length, publicEncodingAtom003_length, publicEncodingAtom004_length, publicEncodingAtom005_length, publicEncodingAtom006_length, publicEncodingAtom007_length, publicEncodingAtom008_length, publicEncodingAtom009_length, publicEncodingAtom010_length, publicEncodingAtom011_length, publicEncodingAtom012_length, publicEncodingAtom013_length, publicEncodingAtom014_length, publicEncodingAtom015_length, publicEncodingAtom016_length, publicEncodingAtom017_length, publicEncodingAtom018_length, publicEncodingAtom019_length, publicEncodingAtom020_length, publicEncodingAtom021_length, publicEncodingAtom022_length, publicEncodingAtom023_length, publicEncodingAtom024_length, publicEncodingAtom025_length, publicEncodingAtom026_length, publicEncodingAtom027_length, publicEncodingAtom028_length, publicEncodingAtom029_length, publicEncodingAtom030_length, publicEncodingAtom031_length, publicEncodingAtom032_length, publicEncodingAtom033_length, publicEncodingAtom034_length, publicEncodingAtom035_length, publicEncodingAtom036_length, publicEncodingAtom037_length, publicEncodingAtom038_length, publicEncodingAtom039_length, publicEncodingAtom040_length, publicEncodingAtom041_length, publicEncodingAtom042_length, publicEncodingAtom043_length, publicEncodingAtom044_length, dL0, dL1, dL2, dL3, dL4, dL5, dL6, dL7, dL8, dL9, dL10, dL11, dL12, dL13, dR0, dR1, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem publicEncodingCell006 : slice publicEncoding 384 64 = slice publicEncodingRight 384 64 := by
  have dL0 : publicEncodingAtom000.drop 384 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom000_length] <;> omega)
  have dL1 : publicEncodingAtom001.drop 383 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom001_length] <;> omega)
  have dL2 : publicEncodingAtom002.drop 351 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom002_length] <;> omega)
  have dL3 : publicEncodingAtom003.drop 319 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom003_length] <;> omega)
  have dL4 : publicEncodingAtom004.drop 315 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom004_length] <;> omega)
  have dL5 : publicEncodingAtom005.drop 314 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom005_length] <;> omega)
  have dL6 : publicEncodingAtom006.drop 282 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom006_length] <;> omega)
  have dL7 : publicEncodingAtom000.drop 250 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom000_length] <;> omega)
  have dL8 : publicEncodingAtom007.drop 249 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom007_length] <;> omega)
  have dL9 : publicEncodingAtom008.drop 241 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom008_length] <;> omega)
  have dL10 : publicEncodingAtom009.drop 209 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom009_length] <;> omega)
  have dL11 : publicEncodingAtom010.drop 177 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom010_length] <;> omega)
  have dL12 : publicEncodingAtom011.drop 145 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom011_length] <;> omega)
  have dL13 : publicEncodingAtom012.drop 113 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom012_length] <;> omega)
  have dL14 : publicEncodingAtom013.drop 81 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom013_length] <;> omega)
  have dL15 : publicEncodingAtom014.drop 49 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom014_length] <;> omega)
  have dR0 : publicEncodingAtom033.drop 384 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom033_length] <;> omega)
  have dR1 : publicEncodingAtom034.drop 256 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom034_length] <;> omega)
  have dR2 : publicEncodingAtom035.drop 128 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom035_length] <;> omega)
  simp only [slice, publicEncoding, publicEncodingRight, publicEncodingAtom015, publicEncodingAtom016, publicEncodingAtom017, publicEncodingAtom036, publicEncodingAtom000_length, publicEncodingAtom001_length, publicEncodingAtom002_length, publicEncodingAtom003_length, publicEncodingAtom004_length, publicEncodingAtom005_length, publicEncodingAtom006_length, publicEncodingAtom007_length, publicEncodingAtom008_length, publicEncodingAtom009_length, publicEncodingAtom010_length, publicEncodingAtom011_length, publicEncodingAtom012_length, publicEncodingAtom013_length, publicEncodingAtom014_length, publicEncodingAtom015_length, publicEncodingAtom016_length, publicEncodingAtom017_length, publicEncodingAtom018_length, publicEncodingAtom019_length, publicEncodingAtom020_length, publicEncodingAtom021_length, publicEncodingAtom022_length, publicEncodingAtom023_length, publicEncodingAtom024_length, publicEncodingAtom025_length, publicEncodingAtom026_length, publicEncodingAtom027_length, publicEncodingAtom028_length, publicEncodingAtom029_length, publicEncodingAtom030_length, publicEncodingAtom031_length, publicEncodingAtom032_length, publicEncodingAtom033_length, publicEncodingAtom034_length, publicEncodingAtom035_length, publicEncodingAtom036_length, publicEncodingAtom037_length, publicEncodingAtom038_length, publicEncodingAtom039_length, publicEncodingAtom040_length, publicEncodingAtom041_length, publicEncodingAtom042_length, publicEncodingAtom043_length, publicEncodingAtom044_length, dL0, dL1, dL2, dL3, dL4, dL5, dL6, dL7, dL8, dL9, dL10, dL11, dL12, dL13, dL14, dL15, dR0, dR1, dR2, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem publicEncodingCell007 : slice publicEncoding 448 64 = slice publicEncodingRight 448 64 := by
  have dL0 : publicEncodingAtom000.drop 448 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom000_length] <;> omega)
  have dL1 : publicEncodingAtom001.drop 447 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom001_length] <;> omega)
  have dL2 : publicEncodingAtom002.drop 415 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom002_length] <;> omega)
  have dL3 : publicEncodingAtom003.drop 383 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom003_length] <;> omega)
  have dL4 : publicEncodingAtom004.drop 379 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom004_length] <;> omega)
  have dL5 : publicEncodingAtom005.drop 378 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom005_length] <;> omega)
  have dL6 : publicEncodingAtom006.drop 346 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom006_length] <;> omega)
  have dL7 : publicEncodingAtom000.drop 314 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom000_length] <;> omega)
  have dL8 : publicEncodingAtom007.drop 313 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom007_length] <;> omega)
  have dL9 : publicEncodingAtom008.drop 305 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom008_length] <;> omega)
  have dL10 : publicEncodingAtom009.drop 273 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom009_length] <;> omega)
  have dL11 : publicEncodingAtom010.drop 241 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom010_length] <;> omega)
  have dL12 : publicEncodingAtom011.drop 209 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom011_length] <;> omega)
  have dL13 : publicEncodingAtom012.drop 177 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom012_length] <;> omega)
  have dL14 : publicEncodingAtom013.drop 145 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom013_length] <;> omega)
  have dL15 : publicEncodingAtom014.drop 113 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom014_length] <;> omega)
  have dL16 : publicEncodingAtom015.drop 81 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom015_length] <;> omega)
  have dL17 : publicEncodingAtom016.drop 49 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom016_length] <;> omega)
  have dR0 : publicEncodingAtom033.drop 448 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom033_length] <;> omega)
  have dR1 : publicEncodingAtom034.drop 320 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom034_length] <;> omega)
  have dR2 : publicEncodingAtom035.drop 192 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom035_length] <;> omega)
  simp only [slice, publicEncoding, publicEncodingRight, publicEncodingAtom017, publicEncodingAtom018, publicEncodingAtom019, publicEncodingAtom036, publicEncodingAtom000_length, publicEncodingAtom001_length, publicEncodingAtom002_length, publicEncodingAtom003_length, publicEncodingAtom004_length, publicEncodingAtom005_length, publicEncodingAtom006_length, publicEncodingAtom007_length, publicEncodingAtom008_length, publicEncodingAtom009_length, publicEncodingAtom010_length, publicEncodingAtom011_length, publicEncodingAtom012_length, publicEncodingAtom013_length, publicEncodingAtom014_length, publicEncodingAtom015_length, publicEncodingAtom016_length, publicEncodingAtom017_length, publicEncodingAtom018_length, publicEncodingAtom019_length, publicEncodingAtom020_length, publicEncodingAtom021_length, publicEncodingAtom022_length, publicEncodingAtom023_length, publicEncodingAtom024_length, publicEncodingAtom025_length, publicEncodingAtom026_length, publicEncodingAtom027_length, publicEncodingAtom028_length, publicEncodingAtom029_length, publicEncodingAtom030_length, publicEncodingAtom031_length, publicEncodingAtom032_length, publicEncodingAtom033_length, publicEncodingAtom034_length, publicEncodingAtom035_length, publicEncodingAtom036_length, publicEncodingAtom037_length, publicEncodingAtom038_length, publicEncodingAtom039_length, publicEncodingAtom040_length, publicEncodingAtom041_length, publicEncodingAtom042_length, publicEncodingAtom043_length, publicEncodingAtom044_length, dL0, dL1, dL2, dL3, dL4, dL5, dL6, dL7, dL8, dL9, dL10, dL11, dL12, dL13, dL14, dL15, dL16, dL17, dR0, dR1, dR2, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem publicEncodingCell008 : slice publicEncoding 512 64 = slice publicEncodingRight 512 64 := by
  have dL0 : publicEncodingAtom000.drop 512 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom000_length] <;> omega)
  have dL1 : publicEncodingAtom001.drop 511 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom001_length] <;> omega)
  have dL2 : publicEncodingAtom002.drop 479 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom002_length] <;> omega)
  have dL3 : publicEncodingAtom003.drop 447 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom003_length] <;> omega)
  have dL4 : publicEncodingAtom004.drop 443 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom004_length] <;> omega)
  have dL5 : publicEncodingAtom005.drop 442 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom005_length] <;> omega)
  have dL6 : publicEncodingAtom006.drop 410 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom006_length] <;> omega)
  have dL7 : publicEncodingAtom000.drop 378 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom000_length] <;> omega)
  have dL8 : publicEncodingAtom007.drop 377 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom007_length] <;> omega)
  have dL9 : publicEncodingAtom008.drop 369 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom008_length] <;> omega)
  have dL10 : publicEncodingAtom009.drop 337 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom009_length] <;> omega)
  have dL11 : publicEncodingAtom010.drop 305 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom010_length] <;> omega)
  have dL12 : publicEncodingAtom011.drop 273 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom011_length] <;> omega)
  have dL13 : publicEncodingAtom012.drop 241 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom012_length] <;> omega)
  have dL14 : publicEncodingAtom013.drop 209 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom013_length] <;> omega)
  have dL15 : publicEncodingAtom014.drop 177 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom014_length] <;> omega)
  have dL16 : publicEncodingAtom015.drop 145 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom015_length] <;> omega)
  have dL17 : publicEncodingAtom016.drop 113 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom016_length] <;> omega)
  have dL18 : publicEncodingAtom017.drop 81 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom017_length] <;> omega)
  have dL19 : publicEncodingAtom018.drop 49 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom018_length] <;> omega)
  have dR0 : publicEncodingAtom033.drop 512 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom033_length] <;> omega)
  have dR1 : publicEncodingAtom034.drop 384 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom034_length] <;> omega)
  have dR2 : publicEncodingAtom035.drop 256 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom035_length] <;> omega)
  have dR3 : publicEncodingAtom036.drop 128 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom036_length] <;> omega)
  simp only [slice, publicEncoding, publicEncodingRight, publicEncodingAtom019, publicEncodingAtom020, publicEncodingAtom021, publicEncodingAtom037, publicEncodingAtom000_length, publicEncodingAtom001_length, publicEncodingAtom002_length, publicEncodingAtom003_length, publicEncodingAtom004_length, publicEncodingAtom005_length, publicEncodingAtom006_length, publicEncodingAtom007_length, publicEncodingAtom008_length, publicEncodingAtom009_length, publicEncodingAtom010_length, publicEncodingAtom011_length, publicEncodingAtom012_length, publicEncodingAtom013_length, publicEncodingAtom014_length, publicEncodingAtom015_length, publicEncodingAtom016_length, publicEncodingAtom017_length, publicEncodingAtom018_length, publicEncodingAtom019_length, publicEncodingAtom020_length, publicEncodingAtom021_length, publicEncodingAtom022_length, publicEncodingAtom023_length, publicEncodingAtom024_length, publicEncodingAtom025_length, publicEncodingAtom026_length, publicEncodingAtom027_length, publicEncodingAtom028_length, publicEncodingAtom029_length, publicEncodingAtom030_length, publicEncodingAtom031_length, publicEncodingAtom032_length, publicEncodingAtom033_length, publicEncodingAtom034_length, publicEncodingAtom035_length, publicEncodingAtom036_length, publicEncodingAtom037_length, publicEncodingAtom038_length, publicEncodingAtom039_length, publicEncodingAtom040_length, publicEncodingAtom041_length, publicEncodingAtom042_length, publicEncodingAtom043_length, publicEncodingAtom044_length, dL0, dL1, dL2, dL3, dL4, dL5, dL6, dL7, dL8, dL9, dL10, dL11, dL12, dL13, dL14, dL15, dL16, dL17, dL18, dL19, dR0, dR1, dR2, dR3, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem publicEncodingCell009 : slice publicEncoding 576 64 = slice publicEncodingRight 576 64 := by
  have dL0 : publicEncodingAtom000.drop 576 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom000_length] <;> omega)
  have dL1 : publicEncodingAtom001.drop 575 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom001_length] <;> omega)
  have dL2 : publicEncodingAtom002.drop 543 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom002_length] <;> omega)
  have dL3 : publicEncodingAtom003.drop 511 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom003_length] <;> omega)
  have dL4 : publicEncodingAtom004.drop 507 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom004_length] <;> omega)
  have dL5 : publicEncodingAtom005.drop 506 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom005_length] <;> omega)
  have dL6 : publicEncodingAtom006.drop 474 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom006_length] <;> omega)
  have dL7 : publicEncodingAtom000.drop 442 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom000_length] <;> omega)
  have dL8 : publicEncodingAtom007.drop 441 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom007_length] <;> omega)
  have dL9 : publicEncodingAtom008.drop 433 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom008_length] <;> omega)
  have dL10 : publicEncodingAtom009.drop 401 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom009_length] <;> omega)
  have dL11 : publicEncodingAtom010.drop 369 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom010_length] <;> omega)
  have dL12 : publicEncodingAtom011.drop 337 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom011_length] <;> omega)
  have dL13 : publicEncodingAtom012.drop 305 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom012_length] <;> omega)
  have dL14 : publicEncodingAtom013.drop 273 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom013_length] <;> omega)
  have dL15 : publicEncodingAtom014.drop 241 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom014_length] <;> omega)
  have dL16 : publicEncodingAtom015.drop 209 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom015_length] <;> omega)
  have dL17 : publicEncodingAtom016.drop 177 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom016_length] <;> omega)
  have dL18 : publicEncodingAtom017.drop 145 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom017_length] <;> omega)
  have dL19 : publicEncodingAtom018.drop 113 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom018_length] <;> omega)
  have dL20 : publicEncodingAtom019.drop 81 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom019_length] <;> omega)
  have dL21 : publicEncodingAtom020.drop 49 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom020_length] <;> omega)
  have dR0 : publicEncodingAtom033.drop 576 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom033_length] <;> omega)
  have dR1 : publicEncodingAtom034.drop 448 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom034_length] <;> omega)
  have dR2 : publicEncodingAtom035.drop 320 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom035_length] <;> omega)
  have dR3 : publicEncodingAtom036.drop 192 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom036_length] <;> omega)
  simp only [slice, publicEncoding, publicEncodingRight, publicEncodingAtom021, publicEncodingAtom022, publicEncodingAtom023, publicEncodingAtom037, publicEncodingAtom000_length, publicEncodingAtom001_length, publicEncodingAtom002_length, publicEncodingAtom003_length, publicEncodingAtom004_length, publicEncodingAtom005_length, publicEncodingAtom006_length, publicEncodingAtom007_length, publicEncodingAtom008_length, publicEncodingAtom009_length, publicEncodingAtom010_length, publicEncodingAtom011_length, publicEncodingAtom012_length, publicEncodingAtom013_length, publicEncodingAtom014_length, publicEncodingAtom015_length, publicEncodingAtom016_length, publicEncodingAtom017_length, publicEncodingAtom018_length, publicEncodingAtom019_length, publicEncodingAtom020_length, publicEncodingAtom021_length, publicEncodingAtom022_length, publicEncodingAtom023_length, publicEncodingAtom024_length, publicEncodingAtom025_length, publicEncodingAtom026_length, publicEncodingAtom027_length, publicEncodingAtom028_length, publicEncodingAtom029_length, publicEncodingAtom030_length, publicEncodingAtom031_length, publicEncodingAtom032_length, publicEncodingAtom033_length, publicEncodingAtom034_length, publicEncodingAtom035_length, publicEncodingAtom036_length, publicEncodingAtom037_length, publicEncodingAtom038_length, publicEncodingAtom039_length, publicEncodingAtom040_length, publicEncodingAtom041_length, publicEncodingAtom042_length, publicEncodingAtom043_length, publicEncodingAtom044_length, dL0, dL1, dL2, dL3, dL4, dL5, dL6, dL7, dL8, dL9, dL10, dL11, dL12, dL13, dL14, dL15, dL16, dL17, dL18, dL19, dL20, dL21, dR0, dR1, dR2, dR3, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem publicEncodingCell010 : slice publicEncoding 640 64 = slice publicEncodingRight 640 64 := by
  have dL0 : publicEncodingAtom000.drop 640 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom000_length] <;> omega)
  have dL1 : publicEncodingAtom001.drop 639 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom001_length] <;> omega)
  have dL2 : publicEncodingAtom002.drop 607 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom002_length] <;> omega)
  have dL3 : publicEncodingAtom003.drop 575 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom003_length] <;> omega)
  have dL4 : publicEncodingAtom004.drop 571 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom004_length] <;> omega)
  have dL5 : publicEncodingAtom005.drop 570 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom005_length] <;> omega)
  have dL6 : publicEncodingAtom006.drop 538 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom006_length] <;> omega)
  have dL7 : publicEncodingAtom000.drop 506 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom000_length] <;> omega)
  have dL8 : publicEncodingAtom007.drop 505 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom007_length] <;> omega)
  have dL9 : publicEncodingAtom008.drop 497 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom008_length] <;> omega)
  have dL10 : publicEncodingAtom009.drop 465 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom009_length] <;> omega)
  have dL11 : publicEncodingAtom010.drop 433 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom010_length] <;> omega)
  have dL12 : publicEncodingAtom011.drop 401 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom011_length] <;> omega)
  have dL13 : publicEncodingAtom012.drop 369 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom012_length] <;> omega)
  have dL14 : publicEncodingAtom013.drop 337 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom013_length] <;> omega)
  have dL15 : publicEncodingAtom014.drop 305 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom014_length] <;> omega)
  have dL16 : publicEncodingAtom015.drop 273 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom015_length] <;> omega)
  have dL17 : publicEncodingAtom016.drop 241 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom016_length] <;> omega)
  have dL18 : publicEncodingAtom017.drop 209 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom017_length] <;> omega)
  have dL19 : publicEncodingAtom018.drop 177 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom018_length] <;> omega)
  have dL20 : publicEncodingAtom019.drop 145 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom019_length] <;> omega)
  have dL21 : publicEncodingAtom020.drop 113 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom020_length] <;> omega)
  have dL22 : publicEncodingAtom021.drop 81 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom021_length] <;> omega)
  have dL23 : publicEncodingAtom022.drop 49 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom022_length] <;> omega)
  have dR0 : publicEncodingAtom033.drop 640 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom033_length] <;> omega)
  have dR1 : publicEncodingAtom034.drop 512 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom034_length] <;> omega)
  have dR2 : publicEncodingAtom035.drop 384 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom035_length] <;> omega)
  have dR3 : publicEncodingAtom036.drop 256 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom036_length] <;> omega)
  have dR4 : publicEncodingAtom037.drop 128 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom037_length] <;> omega)
  simp only [slice, publicEncoding, publicEncodingRight, publicEncodingAtom023, publicEncodingAtom024, publicEncodingAtom025, publicEncodingAtom038, publicEncodingAtom000_length, publicEncodingAtom001_length, publicEncodingAtom002_length, publicEncodingAtom003_length, publicEncodingAtom004_length, publicEncodingAtom005_length, publicEncodingAtom006_length, publicEncodingAtom007_length, publicEncodingAtom008_length, publicEncodingAtom009_length, publicEncodingAtom010_length, publicEncodingAtom011_length, publicEncodingAtom012_length, publicEncodingAtom013_length, publicEncodingAtom014_length, publicEncodingAtom015_length, publicEncodingAtom016_length, publicEncodingAtom017_length, publicEncodingAtom018_length, publicEncodingAtom019_length, publicEncodingAtom020_length, publicEncodingAtom021_length, publicEncodingAtom022_length, publicEncodingAtom023_length, publicEncodingAtom024_length, publicEncodingAtom025_length, publicEncodingAtom026_length, publicEncodingAtom027_length, publicEncodingAtom028_length, publicEncodingAtom029_length, publicEncodingAtom030_length, publicEncodingAtom031_length, publicEncodingAtom032_length, publicEncodingAtom033_length, publicEncodingAtom034_length, publicEncodingAtom035_length, publicEncodingAtom036_length, publicEncodingAtom037_length, publicEncodingAtom038_length, publicEncodingAtom039_length, publicEncodingAtom040_length, publicEncodingAtom041_length, publicEncodingAtom042_length, publicEncodingAtom043_length, publicEncodingAtom044_length, dL0, dL1, dL2, dL3, dL4, dL5, dL6, dL7, dL8, dL9, dL10, dL11, dL12, dL13, dL14, dL15, dL16, dL17, dL18, dL19, dL20, dL21, dL22, dL23, dR0, dR1, dR2, dR3, dR4, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem publicEncodingCell011 : slice publicEncoding 704 64 = slice publicEncodingRight 704 64 := by
  have dL0 : publicEncodingAtom000.drop 704 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom000_length] <;> omega)
  have dL1 : publicEncodingAtom001.drop 703 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom001_length] <;> omega)
  have dL2 : publicEncodingAtom002.drop 671 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom002_length] <;> omega)
  have dL3 : publicEncodingAtom003.drop 639 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom003_length] <;> omega)
  have dL4 : publicEncodingAtom004.drop 635 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom004_length] <;> omega)
  have dL5 : publicEncodingAtom005.drop 634 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom005_length] <;> omega)
  have dL6 : publicEncodingAtom006.drop 602 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom006_length] <;> omega)
  have dL7 : publicEncodingAtom000.drop 570 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom000_length] <;> omega)
  have dL8 : publicEncodingAtom007.drop 569 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom007_length] <;> omega)
  have dL9 : publicEncodingAtom008.drop 561 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom008_length] <;> omega)
  have dL10 : publicEncodingAtom009.drop 529 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom009_length] <;> omega)
  have dL11 : publicEncodingAtom010.drop 497 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom010_length] <;> omega)
  have dL12 : publicEncodingAtom011.drop 465 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom011_length] <;> omega)
  have dL13 : publicEncodingAtom012.drop 433 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom012_length] <;> omega)
  have dL14 : publicEncodingAtom013.drop 401 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom013_length] <;> omega)
  have dL15 : publicEncodingAtom014.drop 369 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom014_length] <;> omega)
  have dL16 : publicEncodingAtom015.drop 337 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom015_length] <;> omega)
  have dL17 : publicEncodingAtom016.drop 305 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom016_length] <;> omega)
  have dL18 : publicEncodingAtom017.drop 273 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom017_length] <;> omega)
  have dL19 : publicEncodingAtom018.drop 241 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom018_length] <;> omega)
  have dL20 : publicEncodingAtom019.drop 209 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom019_length] <;> omega)
  have dL21 : publicEncodingAtom020.drop 177 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom020_length] <;> omega)
  have dL22 : publicEncodingAtom021.drop 145 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom021_length] <;> omega)
  have dL23 : publicEncodingAtom022.drop 113 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom022_length] <;> omega)
  have dL24 : publicEncodingAtom023.drop 81 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom023_length] <;> omega)
  have dL25 : publicEncodingAtom024.drop 49 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom024_length] <;> omega)
  have dR0 : publicEncodingAtom033.drop 704 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom033_length] <;> omega)
  have dR1 : publicEncodingAtom034.drop 576 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom034_length] <;> omega)
  have dR2 : publicEncodingAtom035.drop 448 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom035_length] <;> omega)
  have dR3 : publicEncodingAtom036.drop 320 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom036_length] <;> omega)
  have dR4 : publicEncodingAtom037.drop 192 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom037_length] <;> omega)
  simp only [slice, publicEncoding, publicEncodingRight, publicEncodingAtom025, publicEncodingAtom026, publicEncodingAtom027, publicEncodingAtom038, publicEncodingAtom000_length, publicEncodingAtom001_length, publicEncodingAtom002_length, publicEncodingAtom003_length, publicEncodingAtom004_length, publicEncodingAtom005_length, publicEncodingAtom006_length, publicEncodingAtom007_length, publicEncodingAtom008_length, publicEncodingAtom009_length, publicEncodingAtom010_length, publicEncodingAtom011_length, publicEncodingAtom012_length, publicEncodingAtom013_length, publicEncodingAtom014_length, publicEncodingAtom015_length, publicEncodingAtom016_length, publicEncodingAtom017_length, publicEncodingAtom018_length, publicEncodingAtom019_length, publicEncodingAtom020_length, publicEncodingAtom021_length, publicEncodingAtom022_length, publicEncodingAtom023_length, publicEncodingAtom024_length, publicEncodingAtom025_length, publicEncodingAtom026_length, publicEncodingAtom027_length, publicEncodingAtom028_length, publicEncodingAtom029_length, publicEncodingAtom030_length, publicEncodingAtom031_length, publicEncodingAtom032_length, publicEncodingAtom033_length, publicEncodingAtom034_length, publicEncodingAtom035_length, publicEncodingAtom036_length, publicEncodingAtom037_length, publicEncodingAtom038_length, publicEncodingAtom039_length, publicEncodingAtom040_length, publicEncodingAtom041_length, publicEncodingAtom042_length, publicEncodingAtom043_length, publicEncodingAtom044_length, dL0, dL1, dL2, dL3, dL4, dL5, dL6, dL7, dL8, dL9, dL10, dL11, dL12, dL13, dL14, dL15, dL16, dL17, dL18, dL19, dL20, dL21, dL22, dL23, dL24, dL25, dR0, dR1, dR2, dR3, dR4, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem publicEncodingCell012 : slice publicEncoding 768 64 = slice publicEncodingRight 768 64 := by
  have dL0 : publicEncodingAtom000.drop 768 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom000_length] <;> omega)
  have dL1 : publicEncodingAtom001.drop 767 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom001_length] <;> omega)
  have dL2 : publicEncodingAtom002.drop 735 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom002_length] <;> omega)
  have dL3 : publicEncodingAtom003.drop 703 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom003_length] <;> omega)
  have dL4 : publicEncodingAtom004.drop 699 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom004_length] <;> omega)
  have dL5 : publicEncodingAtom005.drop 698 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom005_length] <;> omega)
  have dL6 : publicEncodingAtom006.drop 666 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom006_length] <;> omega)
  have dL7 : publicEncodingAtom000.drop 634 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom000_length] <;> omega)
  have dL8 : publicEncodingAtom007.drop 633 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom007_length] <;> omega)
  have dL9 : publicEncodingAtom008.drop 625 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom008_length] <;> omega)
  have dL10 : publicEncodingAtom009.drop 593 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom009_length] <;> omega)
  have dL11 : publicEncodingAtom010.drop 561 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom010_length] <;> omega)
  have dL12 : publicEncodingAtom011.drop 529 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom011_length] <;> omega)
  have dL13 : publicEncodingAtom012.drop 497 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom012_length] <;> omega)
  have dL14 : publicEncodingAtom013.drop 465 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom013_length] <;> omega)
  have dL15 : publicEncodingAtom014.drop 433 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom014_length] <;> omega)
  have dL16 : publicEncodingAtom015.drop 401 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom015_length] <;> omega)
  have dL17 : publicEncodingAtom016.drop 369 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom016_length] <;> omega)
  have dL18 : publicEncodingAtom017.drop 337 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom017_length] <;> omega)
  have dL19 : publicEncodingAtom018.drop 305 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom018_length] <;> omega)
  have dL20 : publicEncodingAtom019.drop 273 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom019_length] <;> omega)
  have dL21 : publicEncodingAtom020.drop 241 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom020_length] <;> omega)
  have dL22 : publicEncodingAtom021.drop 209 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom021_length] <;> omega)
  have dL23 : publicEncodingAtom022.drop 177 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom022_length] <;> omega)
  have dL24 : publicEncodingAtom023.drop 145 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom023_length] <;> omega)
  have dL25 : publicEncodingAtom024.drop 113 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom024_length] <;> omega)
  have dL26 : publicEncodingAtom025.drop 81 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom025_length] <;> omega)
  have dL27 : publicEncodingAtom026.drop 49 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom026_length] <;> omega)
  have dR0 : publicEncodingAtom033.drop 768 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom033_length] <;> omega)
  have dR1 : publicEncodingAtom034.drop 640 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom034_length] <;> omega)
  have dR2 : publicEncodingAtom035.drop 512 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom035_length] <;> omega)
  have dR3 : publicEncodingAtom036.drop 384 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom036_length] <;> omega)
  have dR4 : publicEncodingAtom037.drop 256 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom037_length] <;> omega)
  have dR5 : publicEncodingAtom038.drop 128 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom038_length] <;> omega)
  simp only [slice, publicEncoding, publicEncodingRight, publicEncodingAtom027, publicEncodingAtom028, publicEncodingAtom029, publicEncodingAtom039, publicEncodingAtom000_length, publicEncodingAtom001_length, publicEncodingAtom002_length, publicEncodingAtom003_length, publicEncodingAtom004_length, publicEncodingAtom005_length, publicEncodingAtom006_length, publicEncodingAtom007_length, publicEncodingAtom008_length, publicEncodingAtom009_length, publicEncodingAtom010_length, publicEncodingAtom011_length, publicEncodingAtom012_length, publicEncodingAtom013_length, publicEncodingAtom014_length, publicEncodingAtom015_length, publicEncodingAtom016_length, publicEncodingAtom017_length, publicEncodingAtom018_length, publicEncodingAtom019_length, publicEncodingAtom020_length, publicEncodingAtom021_length, publicEncodingAtom022_length, publicEncodingAtom023_length, publicEncodingAtom024_length, publicEncodingAtom025_length, publicEncodingAtom026_length, publicEncodingAtom027_length, publicEncodingAtom028_length, publicEncodingAtom029_length, publicEncodingAtom030_length, publicEncodingAtom031_length, publicEncodingAtom032_length, publicEncodingAtom033_length, publicEncodingAtom034_length, publicEncodingAtom035_length, publicEncodingAtom036_length, publicEncodingAtom037_length, publicEncodingAtom038_length, publicEncodingAtom039_length, publicEncodingAtom040_length, publicEncodingAtom041_length, publicEncodingAtom042_length, publicEncodingAtom043_length, publicEncodingAtom044_length, dL0, dL1, dL2, dL3, dL4, dL5, dL6, dL7, dL8, dL9, dL10, dL11, dL12, dL13, dL14, dL15, dL16, dL17, dL18, dL19, dL20, dL21, dL22, dL23, dL24, dL25, dL26, dL27, dR0, dR1, dR2, dR3, dR4, dR5, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem publicEncodingCell013 : slice publicEncoding 832 64 = slice publicEncodingRight 832 64 := by
  have dL0 : publicEncodingAtom000.drop 832 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom000_length] <;> omega)
  have dL1 : publicEncodingAtom001.drop 831 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom001_length] <;> omega)
  have dL2 : publicEncodingAtom002.drop 799 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom002_length] <;> omega)
  have dL3 : publicEncodingAtom003.drop 767 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom003_length] <;> omega)
  have dL4 : publicEncodingAtom004.drop 763 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom004_length] <;> omega)
  have dL5 : publicEncodingAtom005.drop 762 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom005_length] <;> omega)
  have dL6 : publicEncodingAtom006.drop 730 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom006_length] <;> omega)
  have dL7 : publicEncodingAtom000.drop 698 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom000_length] <;> omega)
  have dL8 : publicEncodingAtom007.drop 697 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom007_length] <;> omega)
  have dL9 : publicEncodingAtom008.drop 689 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom008_length] <;> omega)
  have dL10 : publicEncodingAtom009.drop 657 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom009_length] <;> omega)
  have dL11 : publicEncodingAtom010.drop 625 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom010_length] <;> omega)
  have dL12 : publicEncodingAtom011.drop 593 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom011_length] <;> omega)
  have dL13 : publicEncodingAtom012.drop 561 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom012_length] <;> omega)
  have dL14 : publicEncodingAtom013.drop 529 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom013_length] <;> omega)
  have dL15 : publicEncodingAtom014.drop 497 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom014_length] <;> omega)
  have dL16 : publicEncodingAtom015.drop 465 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom015_length] <;> omega)
  have dL17 : publicEncodingAtom016.drop 433 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom016_length] <;> omega)
  have dL18 : publicEncodingAtom017.drop 401 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom017_length] <;> omega)
  have dL19 : publicEncodingAtom018.drop 369 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom018_length] <;> omega)
  have dL20 : publicEncodingAtom019.drop 337 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom019_length] <;> omega)
  have dL21 : publicEncodingAtom020.drop 305 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom020_length] <;> omega)
  have dL22 : publicEncodingAtom021.drop 273 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom021_length] <;> omega)
  have dL23 : publicEncodingAtom022.drop 241 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom022_length] <;> omega)
  have dL24 : publicEncodingAtom023.drop 209 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom023_length] <;> omega)
  have dL25 : publicEncodingAtom024.drop 177 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom024_length] <;> omega)
  have dL26 : publicEncodingAtom025.drop 145 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom025_length] <;> omega)
  have dL27 : publicEncodingAtom026.drop 113 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom026_length] <;> omega)
  have dL28 : publicEncodingAtom027.drop 81 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom027_length] <;> omega)
  have dL29 : publicEncodingAtom028.drop 49 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom028_length] <;> omega)
  have dR0 : publicEncodingAtom033.drop 832 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom033_length] <;> omega)
  have dR1 : publicEncodingAtom034.drop 704 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom034_length] <;> omega)
  have dR2 : publicEncodingAtom035.drop 576 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom035_length] <;> omega)
  have dR3 : publicEncodingAtom036.drop 448 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom036_length] <;> omega)
  have dR4 : publicEncodingAtom037.drop 320 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom037_length] <;> omega)
  have dR5 : publicEncodingAtom038.drop 192 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom038_length] <;> omega)
  simp only [slice, publicEncoding, publicEncodingRight, publicEncodingAtom010, publicEncodingAtom029, publicEncodingAtom030, publicEncodingAtom039, publicEncodingAtom000_length, publicEncodingAtom001_length, publicEncodingAtom002_length, publicEncodingAtom003_length, publicEncodingAtom004_length, publicEncodingAtom005_length, publicEncodingAtom006_length, publicEncodingAtom007_length, publicEncodingAtom008_length, publicEncodingAtom009_length, publicEncodingAtom010_length, publicEncodingAtom011_length, publicEncodingAtom012_length, publicEncodingAtom013_length, publicEncodingAtom014_length, publicEncodingAtom015_length, publicEncodingAtom016_length, publicEncodingAtom017_length, publicEncodingAtom018_length, publicEncodingAtom019_length, publicEncodingAtom020_length, publicEncodingAtom021_length, publicEncodingAtom022_length, publicEncodingAtom023_length, publicEncodingAtom024_length, publicEncodingAtom025_length, publicEncodingAtom026_length, publicEncodingAtom027_length, publicEncodingAtom028_length, publicEncodingAtom029_length, publicEncodingAtom030_length, publicEncodingAtom031_length, publicEncodingAtom032_length, publicEncodingAtom033_length, publicEncodingAtom034_length, publicEncodingAtom035_length, publicEncodingAtom036_length, publicEncodingAtom037_length, publicEncodingAtom038_length, publicEncodingAtom039_length, publicEncodingAtom040_length, publicEncodingAtom041_length, publicEncodingAtom042_length, publicEncodingAtom043_length, publicEncodingAtom044_length, dL0, dL1, dL2, dL3, dL4, dL5, dL6, dL7, dL8, dL9, dL10, dL11, dL12, dL13, dL14, dL15, dL16, dL17, dL18, dL19, dL20, dL21, dL22, dL23, dL24, dL25, dL26, dL27, dL28, dL29, dR0, dR1, dR2, dR3, dR4, dR5, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem publicEncodingCell014 : slice publicEncoding 896 64 = slice publicEncodingRight 896 64 := by
  have dL0 : publicEncodingAtom000.drop 896 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom000_length] <;> omega)
  have dL1 : publicEncodingAtom001.drop 895 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom001_length] <;> omega)
  have dL2 : publicEncodingAtom002.drop 863 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom002_length] <;> omega)
  have dL3 : publicEncodingAtom003.drop 831 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom003_length] <;> omega)
  have dL4 : publicEncodingAtom004.drop 827 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom004_length] <;> omega)
  have dL5 : publicEncodingAtom005.drop 826 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom005_length] <;> omega)
  have dL6 : publicEncodingAtom006.drop 794 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom006_length] <;> omega)
  have dL7 : publicEncodingAtom000.drop 762 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom000_length] <;> omega)
  have dL8 : publicEncodingAtom007.drop 761 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom007_length] <;> omega)
  have dL9 : publicEncodingAtom008.drop 753 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom008_length] <;> omega)
  have dL10 : publicEncodingAtom009.drop 721 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom009_length] <;> omega)
  have dL11 : publicEncodingAtom010.drop 689 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom010_length] <;> omega)
  have dL12 : publicEncodingAtom011.drop 657 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom011_length] <;> omega)
  have dL13 : publicEncodingAtom012.drop 625 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom012_length] <;> omega)
  have dL14 : publicEncodingAtom013.drop 593 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom013_length] <;> omega)
  have dL15 : publicEncodingAtom014.drop 561 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom014_length] <;> omega)
  have dL16 : publicEncodingAtom015.drop 529 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom015_length] <;> omega)
  have dL17 : publicEncodingAtom016.drop 497 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom016_length] <;> omega)
  have dL18 : publicEncodingAtom017.drop 465 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom017_length] <;> omega)
  have dL19 : publicEncodingAtom018.drop 433 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom018_length] <;> omega)
  have dL20 : publicEncodingAtom019.drop 401 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom019_length] <;> omega)
  have dL21 : publicEncodingAtom020.drop 369 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom020_length] <;> omega)
  have dL22 : publicEncodingAtom021.drop 337 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom021_length] <;> omega)
  have dL23 : publicEncodingAtom022.drop 305 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom022_length] <;> omega)
  have dL24 : publicEncodingAtom023.drop 273 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom023_length] <;> omega)
  have dL25 : publicEncodingAtom024.drop 241 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom024_length] <;> omega)
  have dL26 : publicEncodingAtom025.drop 209 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom025_length] <;> omega)
  have dL27 : publicEncodingAtom026.drop 177 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom026_length] <;> omega)
  have dL28 : publicEncodingAtom027.drop 145 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom027_length] <;> omega)
  have dL29 : publicEncodingAtom028.drop 113 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom028_length] <;> omega)
  have dL30 : publicEncodingAtom029.drop 81 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom029_length] <;> omega)
  have dL31 : publicEncodingAtom030.drop 49 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom030_length] <;> omega)
  have dR0 : publicEncodingAtom033.drop 896 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom033_length] <;> omega)
  have dR1 : publicEncodingAtom034.drop 768 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom034_length] <;> omega)
  have dR2 : publicEncodingAtom035.drop 640 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom035_length] <;> omega)
  have dR3 : publicEncodingAtom036.drop 512 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom036_length] <;> omega)
  have dR4 : publicEncodingAtom037.drop 384 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom037_length] <;> omega)
  have dR5 : publicEncodingAtom038.drop 256 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom038_length] <;> omega)
  have dR6 : publicEncodingAtom039.drop 128 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom039_length] <;> omega)
  simp only [slice, publicEncoding, publicEncodingRight, publicEncodingAtom010, publicEncodingAtom011, publicEncodingAtom012, publicEncodingAtom040, publicEncodingAtom000_length, publicEncodingAtom001_length, publicEncodingAtom002_length, publicEncodingAtom003_length, publicEncodingAtom004_length, publicEncodingAtom005_length, publicEncodingAtom006_length, publicEncodingAtom007_length, publicEncodingAtom008_length, publicEncodingAtom009_length, publicEncodingAtom010_length, publicEncodingAtom011_length, publicEncodingAtom012_length, publicEncodingAtom013_length, publicEncodingAtom014_length, publicEncodingAtom015_length, publicEncodingAtom016_length, publicEncodingAtom017_length, publicEncodingAtom018_length, publicEncodingAtom019_length, publicEncodingAtom020_length, publicEncodingAtom021_length, publicEncodingAtom022_length, publicEncodingAtom023_length, publicEncodingAtom024_length, publicEncodingAtom025_length, publicEncodingAtom026_length, publicEncodingAtom027_length, publicEncodingAtom028_length, publicEncodingAtom029_length, publicEncodingAtom030_length, publicEncodingAtom031_length, publicEncodingAtom032_length, publicEncodingAtom033_length, publicEncodingAtom034_length, publicEncodingAtom035_length, publicEncodingAtom036_length, publicEncodingAtom037_length, publicEncodingAtom038_length, publicEncodingAtom039_length, publicEncodingAtom040_length, publicEncodingAtom041_length, publicEncodingAtom042_length, publicEncodingAtom043_length, publicEncodingAtom044_length, dL0, dL1, dL2, dL3, dL4, dL5, dL6, dL7, dL8, dL9, dL10, dL11, dL12, dL13, dL14, dL15, dL16, dL17, dL18, dL19, dL20, dL21, dL22, dL23, dL24, dL25, dL26, dL27, dL28, dL29, dL30, dL31, dR0, dR1, dR2, dR3, dR4, dR5, dR6, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem publicEncodingCell015 : slice publicEncoding 960 64 = slice publicEncodingRight 960 64 := by
  have dL0 : publicEncodingAtom000.drop 960 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom000_length] <;> omega)
  have dL1 : publicEncodingAtom001.drop 959 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom001_length] <;> omega)
  have dL2 : publicEncodingAtom002.drop 927 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom002_length] <;> omega)
  have dL3 : publicEncodingAtom003.drop 895 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom003_length] <;> omega)
  have dL4 : publicEncodingAtom004.drop 891 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom004_length] <;> omega)
  have dL5 : publicEncodingAtom005.drop 890 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom005_length] <;> omega)
  have dL6 : publicEncodingAtom006.drop 858 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom006_length] <;> omega)
  have dL7 : publicEncodingAtom000.drop 826 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom000_length] <;> omega)
  have dL8 : publicEncodingAtom007.drop 825 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom007_length] <;> omega)
  have dL9 : publicEncodingAtom008.drop 817 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom008_length] <;> omega)
  have dL10 : publicEncodingAtom009.drop 785 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom009_length] <;> omega)
  have dL11 : publicEncodingAtom010.drop 753 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom010_length] <;> omega)
  have dL12 : publicEncodingAtom011.drop 721 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom011_length] <;> omega)
  have dL13 : publicEncodingAtom012.drop 689 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom012_length] <;> omega)
  have dL14 : publicEncodingAtom013.drop 657 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom013_length] <;> omega)
  have dL15 : publicEncodingAtom014.drop 625 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom014_length] <;> omega)
  have dL16 : publicEncodingAtom015.drop 593 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom015_length] <;> omega)
  have dL17 : publicEncodingAtom016.drop 561 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom016_length] <;> omega)
  have dL18 : publicEncodingAtom017.drop 529 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom017_length] <;> omega)
  have dL19 : publicEncodingAtom018.drop 497 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom018_length] <;> omega)
  have dL20 : publicEncodingAtom019.drop 465 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom019_length] <;> omega)
  have dL21 : publicEncodingAtom020.drop 433 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom020_length] <;> omega)
  have dL22 : publicEncodingAtom021.drop 401 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom021_length] <;> omega)
  have dL23 : publicEncodingAtom022.drop 369 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom022_length] <;> omega)
  have dL24 : publicEncodingAtom023.drop 337 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom023_length] <;> omega)
  have dL25 : publicEncodingAtom024.drop 305 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom024_length] <;> omega)
  have dL26 : publicEncodingAtom025.drop 273 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom025_length] <;> omega)
  have dL27 : publicEncodingAtom026.drop 241 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom026_length] <;> omega)
  have dL28 : publicEncodingAtom027.drop 209 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom027_length] <;> omega)
  have dL29 : publicEncodingAtom028.drop 177 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom028_length] <;> omega)
  have dL30 : publicEncodingAtom029.drop 145 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom029_length] <;> omega)
  have dL31 : publicEncodingAtom030.drop 113 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom030_length] <;> omega)
  have dL32 : publicEncodingAtom010.drop 81 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom010_length] <;> omega)
  have dL33 : publicEncodingAtom011.drop 49 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom011_length] <;> omega)
  have dR0 : publicEncodingAtom033.drop 960 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom033_length] <;> omega)
  have dR1 : publicEncodingAtom034.drop 832 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom034_length] <;> omega)
  have dR2 : publicEncodingAtom035.drop 704 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom035_length] <;> omega)
  have dR3 : publicEncodingAtom036.drop 576 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom036_length] <;> omega)
  have dR4 : publicEncodingAtom037.drop 448 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom037_length] <;> omega)
  have dR5 : publicEncodingAtom038.drop 320 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom038_length] <;> omega)
  have dR6 : publicEncodingAtom039.drop 192 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom039_length] <;> omega)
  simp only [slice, publicEncoding, publicEncodingRight, publicEncodingAtom012, publicEncodingAtom013, publicEncodingAtom014, publicEncodingAtom040, publicEncodingAtom000_length, publicEncodingAtom001_length, publicEncodingAtom002_length, publicEncodingAtom003_length, publicEncodingAtom004_length, publicEncodingAtom005_length, publicEncodingAtom006_length, publicEncodingAtom007_length, publicEncodingAtom008_length, publicEncodingAtom009_length, publicEncodingAtom010_length, publicEncodingAtom011_length, publicEncodingAtom012_length, publicEncodingAtom013_length, publicEncodingAtom014_length, publicEncodingAtom015_length, publicEncodingAtom016_length, publicEncodingAtom017_length, publicEncodingAtom018_length, publicEncodingAtom019_length, publicEncodingAtom020_length, publicEncodingAtom021_length, publicEncodingAtom022_length, publicEncodingAtom023_length, publicEncodingAtom024_length, publicEncodingAtom025_length, publicEncodingAtom026_length, publicEncodingAtom027_length, publicEncodingAtom028_length, publicEncodingAtom029_length, publicEncodingAtom030_length, publicEncodingAtom031_length, publicEncodingAtom032_length, publicEncodingAtom033_length, publicEncodingAtom034_length, publicEncodingAtom035_length, publicEncodingAtom036_length, publicEncodingAtom037_length, publicEncodingAtom038_length, publicEncodingAtom039_length, publicEncodingAtom040_length, publicEncodingAtom041_length, publicEncodingAtom042_length, publicEncodingAtom043_length, publicEncodingAtom044_length, dL0, dL1, dL2, dL3, dL4, dL5, dL6, dL7, dL8, dL9, dL10, dL11, dL12, dL13, dL14, dL15, dL16, dL17, dL18, dL19, dL20, dL21, dL22, dL23, dL24, dL25, dL26, dL27, dL28, dL29, dL30, dL31, dL32, dL33, dR0, dR1, dR2, dR3, dR4, dR5, dR6, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem publicEncodingCell016 : slice publicEncoding 1024 64 = slice publicEncodingRight 1024 64 := by
  have dL0 : publicEncodingAtom000.drop 1024 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom000_length] <;> omega)
  have dL1 : publicEncodingAtom001.drop 1023 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom001_length] <;> omega)
  have dL2 : publicEncodingAtom002.drop 991 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom002_length] <;> omega)
  have dL3 : publicEncodingAtom003.drop 959 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom003_length] <;> omega)
  have dL4 : publicEncodingAtom004.drop 955 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom004_length] <;> omega)
  have dL5 : publicEncodingAtom005.drop 954 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom005_length] <;> omega)
  have dL6 : publicEncodingAtom006.drop 922 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom006_length] <;> omega)
  have dL7 : publicEncodingAtom000.drop 890 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom000_length] <;> omega)
  have dL8 : publicEncodingAtom007.drop 889 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom007_length] <;> omega)
  have dL9 : publicEncodingAtom008.drop 881 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom008_length] <;> omega)
  have dL10 : publicEncodingAtom009.drop 849 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom009_length] <;> omega)
  have dL11 : publicEncodingAtom010.drop 817 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom010_length] <;> omega)
  have dL12 : publicEncodingAtom011.drop 785 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom011_length] <;> omega)
  have dL13 : publicEncodingAtom012.drop 753 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom012_length] <;> omega)
  have dL14 : publicEncodingAtom013.drop 721 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom013_length] <;> omega)
  have dL15 : publicEncodingAtom014.drop 689 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom014_length] <;> omega)
  have dL16 : publicEncodingAtom015.drop 657 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom015_length] <;> omega)
  have dL17 : publicEncodingAtom016.drop 625 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom016_length] <;> omega)
  have dL18 : publicEncodingAtom017.drop 593 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom017_length] <;> omega)
  have dL19 : publicEncodingAtom018.drop 561 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom018_length] <;> omega)
  have dL20 : publicEncodingAtom019.drop 529 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom019_length] <;> omega)
  have dL21 : publicEncodingAtom020.drop 497 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom020_length] <;> omega)
  have dL22 : publicEncodingAtom021.drop 465 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom021_length] <;> omega)
  have dL23 : publicEncodingAtom022.drop 433 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom022_length] <;> omega)
  have dL24 : publicEncodingAtom023.drop 401 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom023_length] <;> omega)
  have dL25 : publicEncodingAtom024.drop 369 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom024_length] <;> omega)
  have dL26 : publicEncodingAtom025.drop 337 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom025_length] <;> omega)
  have dL27 : publicEncodingAtom026.drop 305 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom026_length] <;> omega)
  have dL28 : publicEncodingAtom027.drop 273 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom027_length] <;> omega)
  have dL29 : publicEncodingAtom028.drop 241 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom028_length] <;> omega)
  have dL30 : publicEncodingAtom029.drop 209 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom029_length] <;> omega)
  have dL31 : publicEncodingAtom030.drop 177 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom030_length] <;> omega)
  have dL32 : publicEncodingAtom010.drop 145 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom010_length] <;> omega)
  have dL33 : publicEncodingAtom011.drop 113 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom011_length] <;> omega)
  have dL34 : publicEncodingAtom012.drop 81 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom012_length] <;> omega)
  have dL35 : publicEncodingAtom013.drop 49 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom013_length] <;> omega)
  have dR0 : publicEncodingAtom033.drop 1024 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom033_length] <;> omega)
  have dR1 : publicEncodingAtom034.drop 896 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom034_length] <;> omega)
  have dR2 : publicEncodingAtom035.drop 768 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom035_length] <;> omega)
  have dR3 : publicEncodingAtom036.drop 640 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom036_length] <;> omega)
  have dR4 : publicEncodingAtom037.drop 512 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom037_length] <;> omega)
  have dR5 : publicEncodingAtom038.drop 384 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom038_length] <;> omega)
  have dR6 : publicEncodingAtom039.drop 256 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom039_length] <;> omega)
  have dR7 : publicEncodingAtom040.drop 128 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom040_length] <;> omega)
  simp only [slice, publicEncoding, publicEncodingRight, publicEncodingAtom014, publicEncodingAtom015, publicEncodingAtom016, publicEncodingAtom041, publicEncodingAtom000_length, publicEncodingAtom001_length, publicEncodingAtom002_length, publicEncodingAtom003_length, publicEncodingAtom004_length, publicEncodingAtom005_length, publicEncodingAtom006_length, publicEncodingAtom007_length, publicEncodingAtom008_length, publicEncodingAtom009_length, publicEncodingAtom010_length, publicEncodingAtom011_length, publicEncodingAtom012_length, publicEncodingAtom013_length, publicEncodingAtom014_length, publicEncodingAtom015_length, publicEncodingAtom016_length, publicEncodingAtom017_length, publicEncodingAtom018_length, publicEncodingAtom019_length, publicEncodingAtom020_length, publicEncodingAtom021_length, publicEncodingAtom022_length, publicEncodingAtom023_length, publicEncodingAtom024_length, publicEncodingAtom025_length, publicEncodingAtom026_length, publicEncodingAtom027_length, publicEncodingAtom028_length, publicEncodingAtom029_length, publicEncodingAtom030_length, publicEncodingAtom031_length, publicEncodingAtom032_length, publicEncodingAtom033_length, publicEncodingAtom034_length, publicEncodingAtom035_length, publicEncodingAtom036_length, publicEncodingAtom037_length, publicEncodingAtom038_length, publicEncodingAtom039_length, publicEncodingAtom040_length, publicEncodingAtom041_length, publicEncodingAtom042_length, publicEncodingAtom043_length, publicEncodingAtom044_length, dL0, dL1, dL2, dL3, dL4, dL5, dL6, dL7, dL8, dL9, dL10, dL11, dL12, dL13, dL14, dL15, dL16, dL17, dL18, dL19, dL20, dL21, dL22, dL23, dL24, dL25, dL26, dL27, dL28, dL29, dL30, dL31, dL32, dL33, dL34, dL35, dR0, dR1, dR2, dR3, dR4, dR5, dR6, dR7, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem publicEncodingCell017 : slice publicEncoding 1088 64 = slice publicEncodingRight 1088 64 := by
  have dL0 : publicEncodingAtom000.drop 1088 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom000_length] <;> omega)
  have dL1 : publicEncodingAtom001.drop 1087 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom001_length] <;> omega)
  have dL2 : publicEncodingAtom002.drop 1055 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom002_length] <;> omega)
  have dL3 : publicEncodingAtom003.drop 1023 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom003_length] <;> omega)
  have dL4 : publicEncodingAtom004.drop 1019 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom004_length] <;> omega)
  have dL5 : publicEncodingAtom005.drop 1018 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom005_length] <;> omega)
  have dL6 : publicEncodingAtom006.drop 986 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom006_length] <;> omega)
  have dL7 : publicEncodingAtom000.drop 954 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom000_length] <;> omega)
  have dL8 : publicEncodingAtom007.drop 953 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom007_length] <;> omega)
  have dL9 : publicEncodingAtom008.drop 945 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom008_length] <;> omega)
  have dL10 : publicEncodingAtom009.drop 913 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom009_length] <;> omega)
  have dL11 : publicEncodingAtom010.drop 881 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom010_length] <;> omega)
  have dL12 : publicEncodingAtom011.drop 849 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom011_length] <;> omega)
  have dL13 : publicEncodingAtom012.drop 817 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom012_length] <;> omega)
  have dL14 : publicEncodingAtom013.drop 785 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom013_length] <;> omega)
  have dL15 : publicEncodingAtom014.drop 753 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom014_length] <;> omega)
  have dL16 : publicEncodingAtom015.drop 721 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom015_length] <;> omega)
  have dL17 : publicEncodingAtom016.drop 689 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom016_length] <;> omega)
  have dL18 : publicEncodingAtom017.drop 657 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom017_length] <;> omega)
  have dL19 : publicEncodingAtom018.drop 625 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom018_length] <;> omega)
  have dL20 : publicEncodingAtom019.drop 593 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom019_length] <;> omega)
  have dL21 : publicEncodingAtom020.drop 561 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom020_length] <;> omega)
  have dL22 : publicEncodingAtom021.drop 529 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom021_length] <;> omega)
  have dL23 : publicEncodingAtom022.drop 497 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom022_length] <;> omega)
  have dL24 : publicEncodingAtom023.drop 465 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom023_length] <;> omega)
  have dL25 : publicEncodingAtom024.drop 433 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom024_length] <;> omega)
  have dL26 : publicEncodingAtom025.drop 401 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom025_length] <;> omega)
  have dL27 : publicEncodingAtom026.drop 369 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom026_length] <;> omega)
  have dL28 : publicEncodingAtom027.drop 337 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom027_length] <;> omega)
  have dL29 : publicEncodingAtom028.drop 305 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom028_length] <;> omega)
  have dL30 : publicEncodingAtom029.drop 273 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom029_length] <;> omega)
  have dL31 : publicEncodingAtom030.drop 241 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom030_length] <;> omega)
  have dL32 : publicEncodingAtom010.drop 209 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom010_length] <;> omega)
  have dL33 : publicEncodingAtom011.drop 177 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom011_length] <;> omega)
  have dL34 : publicEncodingAtom012.drop 145 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom012_length] <;> omega)
  have dL35 : publicEncodingAtom013.drop 113 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom013_length] <;> omega)
  have dL36 : publicEncodingAtom014.drop 81 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom014_length] <;> omega)
  have dL37 : publicEncodingAtom015.drop 49 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom015_length] <;> omega)
  have dR0 : publicEncodingAtom033.drop 1088 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom033_length] <;> omega)
  have dR1 : publicEncodingAtom034.drop 960 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom034_length] <;> omega)
  have dR2 : publicEncodingAtom035.drop 832 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom035_length] <;> omega)
  have dR3 : publicEncodingAtom036.drop 704 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom036_length] <;> omega)
  have dR4 : publicEncodingAtom037.drop 576 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom037_length] <;> omega)
  have dR5 : publicEncodingAtom038.drop 448 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom038_length] <;> omega)
  have dR6 : publicEncodingAtom039.drop 320 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom039_length] <;> omega)
  have dR7 : publicEncodingAtom040.drop 192 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom040_length] <;> omega)
  simp only [slice, publicEncoding, publicEncodingRight, publicEncodingAtom016, publicEncodingAtom017, publicEncodingAtom018, publicEncodingAtom041, publicEncodingAtom000_length, publicEncodingAtom001_length, publicEncodingAtom002_length, publicEncodingAtom003_length, publicEncodingAtom004_length, publicEncodingAtom005_length, publicEncodingAtom006_length, publicEncodingAtom007_length, publicEncodingAtom008_length, publicEncodingAtom009_length, publicEncodingAtom010_length, publicEncodingAtom011_length, publicEncodingAtom012_length, publicEncodingAtom013_length, publicEncodingAtom014_length, publicEncodingAtom015_length, publicEncodingAtom016_length, publicEncodingAtom017_length, publicEncodingAtom018_length, publicEncodingAtom019_length, publicEncodingAtom020_length, publicEncodingAtom021_length, publicEncodingAtom022_length, publicEncodingAtom023_length, publicEncodingAtom024_length, publicEncodingAtom025_length, publicEncodingAtom026_length, publicEncodingAtom027_length, publicEncodingAtom028_length, publicEncodingAtom029_length, publicEncodingAtom030_length, publicEncodingAtom031_length, publicEncodingAtom032_length, publicEncodingAtom033_length, publicEncodingAtom034_length, publicEncodingAtom035_length, publicEncodingAtom036_length, publicEncodingAtom037_length, publicEncodingAtom038_length, publicEncodingAtom039_length, publicEncodingAtom040_length, publicEncodingAtom041_length, publicEncodingAtom042_length, publicEncodingAtom043_length, publicEncodingAtom044_length, dL0, dL1, dL2, dL3, dL4, dL5, dL6, dL7, dL8, dL9, dL10, dL11, dL12, dL13, dL14, dL15, dL16, dL17, dL18, dL19, dL20, dL21, dL22, dL23, dL24, dL25, dL26, dL27, dL28, dL29, dL30, dL31, dL32, dL33, dL34, dL35, dL36, dL37, dR0, dR1, dR2, dR3, dR4, dR5, dR6, dR7, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem publicEncodingCell018 : slice publicEncoding 1152 64 = slice publicEncodingRight 1152 64 := by
  have dL0 : publicEncodingAtom000.drop 1152 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom000_length] <;> omega)
  have dL1 : publicEncodingAtom001.drop 1151 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom001_length] <;> omega)
  have dL2 : publicEncodingAtom002.drop 1119 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom002_length] <;> omega)
  have dL3 : publicEncodingAtom003.drop 1087 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom003_length] <;> omega)
  have dL4 : publicEncodingAtom004.drop 1083 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom004_length] <;> omega)
  have dL5 : publicEncodingAtom005.drop 1082 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom005_length] <;> omega)
  have dL6 : publicEncodingAtom006.drop 1050 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom006_length] <;> omega)
  have dL7 : publicEncodingAtom000.drop 1018 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom000_length] <;> omega)
  have dL8 : publicEncodingAtom007.drop 1017 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom007_length] <;> omega)
  have dL9 : publicEncodingAtom008.drop 1009 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom008_length] <;> omega)
  have dL10 : publicEncodingAtom009.drop 977 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom009_length] <;> omega)
  have dL11 : publicEncodingAtom010.drop 945 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom010_length] <;> omega)
  have dL12 : publicEncodingAtom011.drop 913 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom011_length] <;> omega)
  have dL13 : publicEncodingAtom012.drop 881 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom012_length] <;> omega)
  have dL14 : publicEncodingAtom013.drop 849 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom013_length] <;> omega)
  have dL15 : publicEncodingAtom014.drop 817 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom014_length] <;> omega)
  have dL16 : publicEncodingAtom015.drop 785 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom015_length] <;> omega)
  have dL17 : publicEncodingAtom016.drop 753 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom016_length] <;> omega)
  have dL18 : publicEncodingAtom017.drop 721 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom017_length] <;> omega)
  have dL19 : publicEncodingAtom018.drop 689 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom018_length] <;> omega)
  have dL20 : publicEncodingAtom019.drop 657 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom019_length] <;> omega)
  have dL21 : publicEncodingAtom020.drop 625 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom020_length] <;> omega)
  have dL22 : publicEncodingAtom021.drop 593 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom021_length] <;> omega)
  have dL23 : publicEncodingAtom022.drop 561 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom022_length] <;> omega)
  have dL24 : publicEncodingAtom023.drop 529 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom023_length] <;> omega)
  have dL25 : publicEncodingAtom024.drop 497 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom024_length] <;> omega)
  have dL26 : publicEncodingAtom025.drop 465 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom025_length] <;> omega)
  have dL27 : publicEncodingAtom026.drop 433 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom026_length] <;> omega)
  have dL28 : publicEncodingAtom027.drop 401 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom027_length] <;> omega)
  have dL29 : publicEncodingAtom028.drop 369 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom028_length] <;> omega)
  have dL30 : publicEncodingAtom029.drop 337 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom029_length] <;> omega)
  have dL31 : publicEncodingAtom030.drop 305 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom030_length] <;> omega)
  have dL32 : publicEncodingAtom010.drop 273 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom010_length] <;> omega)
  have dL33 : publicEncodingAtom011.drop 241 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom011_length] <;> omega)
  have dL34 : publicEncodingAtom012.drop 209 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom012_length] <;> omega)
  have dL35 : publicEncodingAtom013.drop 177 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom013_length] <;> omega)
  have dL36 : publicEncodingAtom014.drop 145 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom014_length] <;> omega)
  have dL37 : publicEncodingAtom015.drop 113 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom015_length] <;> omega)
  have dL38 : publicEncodingAtom016.drop 81 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom016_length] <;> omega)
  have dL39 : publicEncodingAtom017.drop 49 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom017_length] <;> omega)
  have dR0 : publicEncodingAtom033.drop 1152 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom033_length] <;> omega)
  have dR1 : publicEncodingAtom034.drop 1024 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom034_length] <;> omega)
  have dR2 : publicEncodingAtom035.drop 896 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom035_length] <;> omega)
  have dR3 : publicEncodingAtom036.drop 768 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom036_length] <;> omega)
  have dR4 : publicEncodingAtom037.drop 640 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom037_length] <;> omega)
  have dR5 : publicEncodingAtom038.drop 512 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom038_length] <;> omega)
  have dR6 : publicEncodingAtom039.drop 384 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom039_length] <;> omega)
  have dR7 : publicEncodingAtom040.drop 256 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom040_length] <;> omega)
  have dR8 : publicEncodingAtom041.drop 128 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom041_length] <;> omega)
  simp only [slice, publicEncoding, publicEncodingRight, publicEncodingAtom018, publicEncodingAtom019, publicEncodingAtom020, publicEncodingAtom042, publicEncodingAtom000_length, publicEncodingAtom001_length, publicEncodingAtom002_length, publicEncodingAtom003_length, publicEncodingAtom004_length, publicEncodingAtom005_length, publicEncodingAtom006_length, publicEncodingAtom007_length, publicEncodingAtom008_length, publicEncodingAtom009_length, publicEncodingAtom010_length, publicEncodingAtom011_length, publicEncodingAtom012_length, publicEncodingAtom013_length, publicEncodingAtom014_length, publicEncodingAtom015_length, publicEncodingAtom016_length, publicEncodingAtom017_length, publicEncodingAtom018_length, publicEncodingAtom019_length, publicEncodingAtom020_length, publicEncodingAtom021_length, publicEncodingAtom022_length, publicEncodingAtom023_length, publicEncodingAtom024_length, publicEncodingAtom025_length, publicEncodingAtom026_length, publicEncodingAtom027_length, publicEncodingAtom028_length, publicEncodingAtom029_length, publicEncodingAtom030_length, publicEncodingAtom031_length, publicEncodingAtom032_length, publicEncodingAtom033_length, publicEncodingAtom034_length, publicEncodingAtom035_length, publicEncodingAtom036_length, publicEncodingAtom037_length, publicEncodingAtom038_length, publicEncodingAtom039_length, publicEncodingAtom040_length, publicEncodingAtom041_length, publicEncodingAtom042_length, publicEncodingAtom043_length, publicEncodingAtom044_length, dL0, dL1, dL2, dL3, dL4, dL5, dL6, dL7, dL8, dL9, dL10, dL11, dL12, dL13, dL14, dL15, dL16, dL17, dL18, dL19, dL20, dL21, dL22, dL23, dL24, dL25, dL26, dL27, dL28, dL29, dL30, dL31, dL32, dL33, dL34, dL35, dL36, dL37, dL38, dL39, dR0, dR1, dR2, dR3, dR4, dR5, dR6, dR7, dR8, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem publicEncodingCell019 : slice publicEncoding 1216 64 = slice publicEncodingRight 1216 64 := by
  have dL0 : publicEncodingAtom000.drop 1216 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom000_length] <;> omega)
  have dL1 : publicEncodingAtom001.drop 1215 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom001_length] <;> omega)
  have dL2 : publicEncodingAtom002.drop 1183 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom002_length] <;> omega)
  have dL3 : publicEncodingAtom003.drop 1151 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom003_length] <;> omega)
  have dL4 : publicEncodingAtom004.drop 1147 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom004_length] <;> omega)
  have dL5 : publicEncodingAtom005.drop 1146 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom005_length] <;> omega)
  have dL6 : publicEncodingAtom006.drop 1114 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom006_length] <;> omega)
  have dL7 : publicEncodingAtom000.drop 1082 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom000_length] <;> omega)
  have dL8 : publicEncodingAtom007.drop 1081 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom007_length] <;> omega)
  have dL9 : publicEncodingAtom008.drop 1073 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom008_length] <;> omega)
  have dL10 : publicEncodingAtom009.drop 1041 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom009_length] <;> omega)
  have dL11 : publicEncodingAtom010.drop 1009 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom010_length] <;> omega)
  have dL12 : publicEncodingAtom011.drop 977 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom011_length] <;> omega)
  have dL13 : publicEncodingAtom012.drop 945 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom012_length] <;> omega)
  have dL14 : publicEncodingAtom013.drop 913 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom013_length] <;> omega)
  have dL15 : publicEncodingAtom014.drop 881 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom014_length] <;> omega)
  have dL16 : publicEncodingAtom015.drop 849 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom015_length] <;> omega)
  have dL17 : publicEncodingAtom016.drop 817 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom016_length] <;> omega)
  have dL18 : publicEncodingAtom017.drop 785 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom017_length] <;> omega)
  have dL19 : publicEncodingAtom018.drop 753 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom018_length] <;> omega)
  have dL20 : publicEncodingAtom019.drop 721 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom019_length] <;> omega)
  have dL21 : publicEncodingAtom020.drop 689 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom020_length] <;> omega)
  have dL22 : publicEncodingAtom021.drop 657 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom021_length] <;> omega)
  have dL23 : publicEncodingAtom022.drop 625 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom022_length] <;> omega)
  have dL24 : publicEncodingAtom023.drop 593 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom023_length] <;> omega)
  have dL25 : publicEncodingAtom024.drop 561 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom024_length] <;> omega)
  have dL26 : publicEncodingAtom025.drop 529 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom025_length] <;> omega)
  have dL27 : publicEncodingAtom026.drop 497 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom026_length] <;> omega)
  have dL28 : publicEncodingAtom027.drop 465 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom027_length] <;> omega)
  have dL29 : publicEncodingAtom028.drop 433 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom028_length] <;> omega)
  have dL30 : publicEncodingAtom029.drop 401 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom029_length] <;> omega)
  have dL31 : publicEncodingAtom030.drop 369 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom030_length] <;> omega)
  have dL32 : publicEncodingAtom010.drop 337 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom010_length] <;> omega)
  have dL33 : publicEncodingAtom011.drop 305 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom011_length] <;> omega)
  have dL34 : publicEncodingAtom012.drop 273 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom012_length] <;> omega)
  have dL35 : publicEncodingAtom013.drop 241 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom013_length] <;> omega)
  have dL36 : publicEncodingAtom014.drop 209 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom014_length] <;> omega)
  have dL37 : publicEncodingAtom015.drop 177 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom015_length] <;> omega)
  have dL38 : publicEncodingAtom016.drop 145 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom016_length] <;> omega)
  have dL39 : publicEncodingAtom017.drop 113 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom017_length] <;> omega)
  have dL40 : publicEncodingAtom018.drop 81 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom018_length] <;> omega)
  have dL41 : publicEncodingAtom019.drop 49 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom019_length] <;> omega)
  have dR0 : publicEncodingAtom033.drop 1216 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom033_length] <;> omega)
  have dR1 : publicEncodingAtom034.drop 1088 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom034_length] <;> omega)
  have dR2 : publicEncodingAtom035.drop 960 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom035_length] <;> omega)
  have dR3 : publicEncodingAtom036.drop 832 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom036_length] <;> omega)
  have dR4 : publicEncodingAtom037.drop 704 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom037_length] <;> omega)
  have dR5 : publicEncodingAtom038.drop 576 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom038_length] <;> omega)
  have dR6 : publicEncodingAtom039.drop 448 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom039_length] <;> omega)
  have dR7 : publicEncodingAtom040.drop 320 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom040_length] <;> omega)
  have dR8 : publicEncodingAtom041.drop 192 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom041_length] <;> omega)
  simp only [slice, publicEncoding, publicEncodingRight, publicEncodingAtom020, publicEncodingAtom021, publicEncodingAtom022, publicEncodingAtom042, publicEncodingAtom000_length, publicEncodingAtom001_length, publicEncodingAtom002_length, publicEncodingAtom003_length, publicEncodingAtom004_length, publicEncodingAtom005_length, publicEncodingAtom006_length, publicEncodingAtom007_length, publicEncodingAtom008_length, publicEncodingAtom009_length, publicEncodingAtom010_length, publicEncodingAtom011_length, publicEncodingAtom012_length, publicEncodingAtom013_length, publicEncodingAtom014_length, publicEncodingAtom015_length, publicEncodingAtom016_length, publicEncodingAtom017_length, publicEncodingAtom018_length, publicEncodingAtom019_length, publicEncodingAtom020_length, publicEncodingAtom021_length, publicEncodingAtom022_length, publicEncodingAtom023_length, publicEncodingAtom024_length, publicEncodingAtom025_length, publicEncodingAtom026_length, publicEncodingAtom027_length, publicEncodingAtom028_length, publicEncodingAtom029_length, publicEncodingAtom030_length, publicEncodingAtom031_length, publicEncodingAtom032_length, publicEncodingAtom033_length, publicEncodingAtom034_length, publicEncodingAtom035_length, publicEncodingAtom036_length, publicEncodingAtom037_length, publicEncodingAtom038_length, publicEncodingAtom039_length, publicEncodingAtom040_length, publicEncodingAtom041_length, publicEncodingAtom042_length, publicEncodingAtom043_length, publicEncodingAtom044_length, dL0, dL1, dL2, dL3, dL4, dL5, dL6, dL7, dL8, dL9, dL10, dL11, dL12, dL13, dL14, dL15, dL16, dL17, dL18, dL19, dL20, dL21, dL22, dL23, dL24, dL25, dL26, dL27, dL28, dL29, dL30, dL31, dL32, dL33, dL34, dL35, dL36, dL37, dL38, dL39, dL40, dL41, dR0, dR1, dR2, dR3, dR4, dR5, dR6, dR7, dR8, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem publicEncodingCell020 : slice publicEncoding 1280 64 = slice publicEncodingRight 1280 64 := by
  have dL0 : publicEncodingAtom000.drop 1280 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom000_length] <;> omega)
  have dL1 : publicEncodingAtom001.drop 1279 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom001_length] <;> omega)
  have dL2 : publicEncodingAtom002.drop 1247 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom002_length] <;> omega)
  have dL3 : publicEncodingAtom003.drop 1215 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom003_length] <;> omega)
  have dL4 : publicEncodingAtom004.drop 1211 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom004_length] <;> omega)
  have dL5 : publicEncodingAtom005.drop 1210 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom005_length] <;> omega)
  have dL6 : publicEncodingAtom006.drop 1178 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom006_length] <;> omega)
  have dL7 : publicEncodingAtom000.drop 1146 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom000_length] <;> omega)
  have dL8 : publicEncodingAtom007.drop 1145 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom007_length] <;> omega)
  have dL9 : publicEncodingAtom008.drop 1137 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom008_length] <;> omega)
  have dL10 : publicEncodingAtom009.drop 1105 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom009_length] <;> omega)
  have dL11 : publicEncodingAtom010.drop 1073 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom010_length] <;> omega)
  have dL12 : publicEncodingAtom011.drop 1041 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom011_length] <;> omega)
  have dL13 : publicEncodingAtom012.drop 1009 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom012_length] <;> omega)
  have dL14 : publicEncodingAtom013.drop 977 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom013_length] <;> omega)
  have dL15 : publicEncodingAtom014.drop 945 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom014_length] <;> omega)
  have dL16 : publicEncodingAtom015.drop 913 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom015_length] <;> omega)
  have dL17 : publicEncodingAtom016.drop 881 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom016_length] <;> omega)
  have dL18 : publicEncodingAtom017.drop 849 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom017_length] <;> omega)
  have dL19 : publicEncodingAtom018.drop 817 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom018_length] <;> omega)
  have dL20 : publicEncodingAtom019.drop 785 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom019_length] <;> omega)
  have dL21 : publicEncodingAtom020.drop 753 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom020_length] <;> omega)
  have dL22 : publicEncodingAtom021.drop 721 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom021_length] <;> omega)
  have dL23 : publicEncodingAtom022.drop 689 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom022_length] <;> omega)
  have dL24 : publicEncodingAtom023.drop 657 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom023_length] <;> omega)
  have dL25 : publicEncodingAtom024.drop 625 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom024_length] <;> omega)
  have dL26 : publicEncodingAtom025.drop 593 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom025_length] <;> omega)
  have dL27 : publicEncodingAtom026.drop 561 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom026_length] <;> omega)
  have dL28 : publicEncodingAtom027.drop 529 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom027_length] <;> omega)
  have dL29 : publicEncodingAtom028.drop 497 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom028_length] <;> omega)
  have dL30 : publicEncodingAtom029.drop 465 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom029_length] <;> omega)
  have dL31 : publicEncodingAtom030.drop 433 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom030_length] <;> omega)
  have dL32 : publicEncodingAtom010.drop 401 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom010_length] <;> omega)
  have dL33 : publicEncodingAtom011.drop 369 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom011_length] <;> omega)
  have dL34 : publicEncodingAtom012.drop 337 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom012_length] <;> omega)
  have dL35 : publicEncodingAtom013.drop 305 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom013_length] <;> omega)
  have dL36 : publicEncodingAtom014.drop 273 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom014_length] <;> omega)
  have dL37 : publicEncodingAtom015.drop 241 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom015_length] <;> omega)
  have dL38 : publicEncodingAtom016.drop 209 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom016_length] <;> omega)
  have dL39 : publicEncodingAtom017.drop 177 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom017_length] <;> omega)
  have dL40 : publicEncodingAtom018.drop 145 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom018_length] <;> omega)
  have dL41 : publicEncodingAtom019.drop 113 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom019_length] <;> omega)
  have dL42 : publicEncodingAtom020.drop 81 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom020_length] <;> omega)
  have dL43 : publicEncodingAtom021.drop 49 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom021_length] <;> omega)
  have dR0 : publicEncodingAtom033.drop 1280 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom033_length] <;> omega)
  have dR1 : publicEncodingAtom034.drop 1152 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom034_length] <;> omega)
  have dR2 : publicEncodingAtom035.drop 1024 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom035_length] <;> omega)
  have dR3 : publicEncodingAtom036.drop 896 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom036_length] <;> omega)
  have dR4 : publicEncodingAtom037.drop 768 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom037_length] <;> omega)
  have dR5 : publicEncodingAtom038.drop 640 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom038_length] <;> omega)
  have dR6 : publicEncodingAtom039.drop 512 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom039_length] <;> omega)
  have dR7 : publicEncodingAtom040.drop 384 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom040_length] <;> omega)
  have dR8 : publicEncodingAtom041.drop 256 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom041_length] <;> omega)
  have dR9 : publicEncodingAtom042.drop 128 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom042_length] <;> omega)
  simp only [slice, publicEncoding, publicEncodingRight, publicEncodingAtom022, publicEncodingAtom023, publicEncodingAtom024, publicEncodingAtom043, publicEncodingAtom000_length, publicEncodingAtom001_length, publicEncodingAtom002_length, publicEncodingAtom003_length, publicEncodingAtom004_length, publicEncodingAtom005_length, publicEncodingAtom006_length, publicEncodingAtom007_length, publicEncodingAtom008_length, publicEncodingAtom009_length, publicEncodingAtom010_length, publicEncodingAtom011_length, publicEncodingAtom012_length, publicEncodingAtom013_length, publicEncodingAtom014_length, publicEncodingAtom015_length, publicEncodingAtom016_length, publicEncodingAtom017_length, publicEncodingAtom018_length, publicEncodingAtom019_length, publicEncodingAtom020_length, publicEncodingAtom021_length, publicEncodingAtom022_length, publicEncodingAtom023_length, publicEncodingAtom024_length, publicEncodingAtom025_length, publicEncodingAtom026_length, publicEncodingAtom027_length, publicEncodingAtom028_length, publicEncodingAtom029_length, publicEncodingAtom030_length, publicEncodingAtom031_length, publicEncodingAtom032_length, publicEncodingAtom033_length, publicEncodingAtom034_length, publicEncodingAtom035_length, publicEncodingAtom036_length, publicEncodingAtom037_length, publicEncodingAtom038_length, publicEncodingAtom039_length, publicEncodingAtom040_length, publicEncodingAtom041_length, publicEncodingAtom042_length, publicEncodingAtom043_length, publicEncodingAtom044_length, dL0, dL1, dL2, dL3, dL4, dL5, dL6, dL7, dL8, dL9, dL10, dL11, dL12, dL13, dL14, dL15, dL16, dL17, dL18, dL19, dL20, dL21, dL22, dL23, dL24, dL25, dL26, dL27, dL28, dL29, dL30, dL31, dL32, dL33, dL34, dL35, dL36, dL37, dL38, dL39, dL40, dL41, dL42, dL43, dR0, dR1, dR2, dR3, dR4, dR5, dR6, dR7, dR8, dR9, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem publicEncodingCell021 : slice publicEncoding 1344 64 = slice publicEncodingRight 1344 64 := by
  have dL0 : publicEncodingAtom000.drop 1344 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom000_length] <;> omega)
  have dL1 : publicEncodingAtom001.drop 1343 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom001_length] <;> omega)
  have dL2 : publicEncodingAtom002.drop 1311 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom002_length] <;> omega)
  have dL3 : publicEncodingAtom003.drop 1279 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom003_length] <;> omega)
  have dL4 : publicEncodingAtom004.drop 1275 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom004_length] <;> omega)
  have dL5 : publicEncodingAtom005.drop 1274 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom005_length] <;> omega)
  have dL6 : publicEncodingAtom006.drop 1242 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom006_length] <;> omega)
  have dL7 : publicEncodingAtom000.drop 1210 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom000_length] <;> omega)
  have dL8 : publicEncodingAtom007.drop 1209 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom007_length] <;> omega)
  have dL9 : publicEncodingAtom008.drop 1201 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom008_length] <;> omega)
  have dL10 : publicEncodingAtom009.drop 1169 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom009_length] <;> omega)
  have dL11 : publicEncodingAtom010.drop 1137 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom010_length] <;> omega)
  have dL12 : publicEncodingAtom011.drop 1105 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom011_length] <;> omega)
  have dL13 : publicEncodingAtom012.drop 1073 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom012_length] <;> omega)
  have dL14 : publicEncodingAtom013.drop 1041 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom013_length] <;> omega)
  have dL15 : publicEncodingAtom014.drop 1009 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom014_length] <;> omega)
  have dL16 : publicEncodingAtom015.drop 977 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom015_length] <;> omega)
  have dL17 : publicEncodingAtom016.drop 945 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom016_length] <;> omega)
  have dL18 : publicEncodingAtom017.drop 913 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom017_length] <;> omega)
  have dL19 : publicEncodingAtom018.drop 881 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom018_length] <;> omega)
  have dL20 : publicEncodingAtom019.drop 849 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom019_length] <;> omega)
  have dL21 : publicEncodingAtom020.drop 817 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom020_length] <;> omega)
  have dL22 : publicEncodingAtom021.drop 785 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom021_length] <;> omega)
  have dL23 : publicEncodingAtom022.drop 753 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom022_length] <;> omega)
  have dL24 : publicEncodingAtom023.drop 721 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom023_length] <;> omega)
  have dL25 : publicEncodingAtom024.drop 689 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom024_length] <;> omega)
  have dL26 : publicEncodingAtom025.drop 657 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom025_length] <;> omega)
  have dL27 : publicEncodingAtom026.drop 625 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom026_length] <;> omega)
  have dL28 : publicEncodingAtom027.drop 593 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom027_length] <;> omega)
  have dL29 : publicEncodingAtom028.drop 561 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom028_length] <;> omega)
  have dL30 : publicEncodingAtom029.drop 529 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom029_length] <;> omega)
  have dL31 : publicEncodingAtom030.drop 497 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom030_length] <;> omega)
  have dL32 : publicEncodingAtom010.drop 465 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom010_length] <;> omega)
  have dL33 : publicEncodingAtom011.drop 433 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom011_length] <;> omega)
  have dL34 : publicEncodingAtom012.drop 401 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom012_length] <;> omega)
  have dL35 : publicEncodingAtom013.drop 369 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom013_length] <;> omega)
  have dL36 : publicEncodingAtom014.drop 337 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom014_length] <;> omega)
  have dL37 : publicEncodingAtom015.drop 305 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom015_length] <;> omega)
  have dL38 : publicEncodingAtom016.drop 273 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom016_length] <;> omega)
  have dL39 : publicEncodingAtom017.drop 241 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom017_length] <;> omega)
  have dL40 : publicEncodingAtom018.drop 209 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom018_length] <;> omega)
  have dL41 : publicEncodingAtom019.drop 177 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom019_length] <;> omega)
  have dL42 : publicEncodingAtom020.drop 145 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom020_length] <;> omega)
  have dL43 : publicEncodingAtom021.drop 113 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom021_length] <;> omega)
  have dL44 : publicEncodingAtom022.drop 81 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom022_length] <;> omega)
  have dL45 : publicEncodingAtom023.drop 49 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom023_length] <;> omega)
  have dR0 : publicEncodingAtom033.drop 1344 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom033_length] <;> omega)
  have dR1 : publicEncodingAtom034.drop 1216 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom034_length] <;> omega)
  have dR2 : publicEncodingAtom035.drop 1088 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom035_length] <;> omega)
  have dR3 : publicEncodingAtom036.drop 960 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom036_length] <;> omega)
  have dR4 : publicEncodingAtom037.drop 832 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom037_length] <;> omega)
  have dR5 : publicEncodingAtom038.drop 704 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom038_length] <;> omega)
  have dR6 : publicEncodingAtom039.drop 576 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom039_length] <;> omega)
  have dR7 : publicEncodingAtom040.drop 448 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom040_length] <;> omega)
  have dR8 : publicEncodingAtom041.drop 320 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom041_length] <;> omega)
  have dR9 : publicEncodingAtom042.drop 192 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom042_length] <;> omega)
  simp only [slice, publicEncoding, publicEncodingRight, publicEncodingAtom024, publicEncodingAtom025, publicEncodingAtom026, publicEncodingAtom043, publicEncodingAtom000_length, publicEncodingAtom001_length, publicEncodingAtom002_length, publicEncodingAtom003_length, publicEncodingAtom004_length, publicEncodingAtom005_length, publicEncodingAtom006_length, publicEncodingAtom007_length, publicEncodingAtom008_length, publicEncodingAtom009_length, publicEncodingAtom010_length, publicEncodingAtom011_length, publicEncodingAtom012_length, publicEncodingAtom013_length, publicEncodingAtom014_length, publicEncodingAtom015_length, publicEncodingAtom016_length, publicEncodingAtom017_length, publicEncodingAtom018_length, publicEncodingAtom019_length, publicEncodingAtom020_length, publicEncodingAtom021_length, publicEncodingAtom022_length, publicEncodingAtom023_length, publicEncodingAtom024_length, publicEncodingAtom025_length, publicEncodingAtom026_length, publicEncodingAtom027_length, publicEncodingAtom028_length, publicEncodingAtom029_length, publicEncodingAtom030_length, publicEncodingAtom031_length, publicEncodingAtom032_length, publicEncodingAtom033_length, publicEncodingAtom034_length, publicEncodingAtom035_length, publicEncodingAtom036_length, publicEncodingAtom037_length, publicEncodingAtom038_length, publicEncodingAtom039_length, publicEncodingAtom040_length, publicEncodingAtom041_length, publicEncodingAtom042_length, publicEncodingAtom043_length, publicEncodingAtom044_length, dL0, dL1, dL2, dL3, dL4, dL5, dL6, dL7, dL8, dL9, dL10, dL11, dL12, dL13, dL14, dL15, dL16, dL17, dL18, dL19, dL20, dL21, dL22, dL23, dL24, dL25, dL26, dL27, dL28, dL29, dL30, dL31, dL32, dL33, dL34, dL35, dL36, dL37, dL38, dL39, dL40, dL41, dL42, dL43, dL44, dL45, dR0, dR1, dR2, dR3, dR4, dR5, dR6, dR7, dR8, dR9, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem publicEncodingCell022 : slice publicEncoding 1408 64 = slice publicEncodingRight 1408 64 := by
  have dL0 : publicEncodingAtom000.drop 1408 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom000_length] <;> omega)
  have dL1 : publicEncodingAtom001.drop 1407 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom001_length] <;> omega)
  have dL2 : publicEncodingAtom002.drop 1375 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom002_length] <;> omega)
  have dL3 : publicEncodingAtom003.drop 1343 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom003_length] <;> omega)
  have dL4 : publicEncodingAtom004.drop 1339 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom004_length] <;> omega)
  have dL5 : publicEncodingAtom005.drop 1338 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom005_length] <;> omega)
  have dL6 : publicEncodingAtom006.drop 1306 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom006_length] <;> omega)
  have dL7 : publicEncodingAtom000.drop 1274 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom000_length] <;> omega)
  have dL8 : publicEncodingAtom007.drop 1273 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom007_length] <;> omega)
  have dL9 : publicEncodingAtom008.drop 1265 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom008_length] <;> omega)
  have dL10 : publicEncodingAtom009.drop 1233 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom009_length] <;> omega)
  have dL11 : publicEncodingAtom010.drop 1201 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom010_length] <;> omega)
  have dL12 : publicEncodingAtom011.drop 1169 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom011_length] <;> omega)
  have dL13 : publicEncodingAtom012.drop 1137 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom012_length] <;> omega)
  have dL14 : publicEncodingAtom013.drop 1105 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom013_length] <;> omega)
  have dL15 : publicEncodingAtom014.drop 1073 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom014_length] <;> omega)
  have dL16 : publicEncodingAtom015.drop 1041 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom015_length] <;> omega)
  have dL17 : publicEncodingAtom016.drop 1009 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom016_length] <;> omega)
  have dL18 : publicEncodingAtom017.drop 977 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom017_length] <;> omega)
  have dL19 : publicEncodingAtom018.drop 945 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom018_length] <;> omega)
  have dL20 : publicEncodingAtom019.drop 913 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom019_length] <;> omega)
  have dL21 : publicEncodingAtom020.drop 881 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom020_length] <;> omega)
  have dL22 : publicEncodingAtom021.drop 849 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom021_length] <;> omega)
  have dL23 : publicEncodingAtom022.drop 817 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom022_length] <;> omega)
  have dL24 : publicEncodingAtom023.drop 785 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom023_length] <;> omega)
  have dL25 : publicEncodingAtom024.drop 753 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom024_length] <;> omega)
  have dL26 : publicEncodingAtom025.drop 721 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom025_length] <;> omega)
  have dL27 : publicEncodingAtom026.drop 689 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom026_length] <;> omega)
  have dL28 : publicEncodingAtom027.drop 657 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom027_length] <;> omega)
  have dL29 : publicEncodingAtom028.drop 625 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom028_length] <;> omega)
  have dL30 : publicEncodingAtom029.drop 593 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom029_length] <;> omega)
  have dL31 : publicEncodingAtom030.drop 561 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom030_length] <;> omega)
  have dL32 : publicEncodingAtom010.drop 529 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom010_length] <;> omega)
  have dL33 : publicEncodingAtom011.drop 497 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom011_length] <;> omega)
  have dL34 : publicEncodingAtom012.drop 465 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom012_length] <;> omega)
  have dL35 : publicEncodingAtom013.drop 433 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom013_length] <;> omega)
  have dL36 : publicEncodingAtom014.drop 401 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom014_length] <;> omega)
  have dL37 : publicEncodingAtom015.drop 369 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom015_length] <;> omega)
  have dL38 : publicEncodingAtom016.drop 337 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom016_length] <;> omega)
  have dL39 : publicEncodingAtom017.drop 305 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom017_length] <;> omega)
  have dL40 : publicEncodingAtom018.drop 273 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom018_length] <;> omega)
  have dL41 : publicEncodingAtom019.drop 241 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom019_length] <;> omega)
  have dL42 : publicEncodingAtom020.drop 209 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom020_length] <;> omega)
  have dL43 : publicEncodingAtom021.drop 177 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom021_length] <;> omega)
  have dL44 : publicEncodingAtom022.drop 145 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom022_length] <;> omega)
  have dL45 : publicEncodingAtom023.drop 113 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom023_length] <;> omega)
  have dL46 : publicEncodingAtom024.drop 81 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom024_length] <;> omega)
  have dL47 : publicEncodingAtom025.drop 49 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom025_length] <;> omega)
  have dR0 : publicEncodingAtom033.drop 1408 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom033_length] <;> omega)
  have dR1 : publicEncodingAtom034.drop 1280 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom034_length] <;> omega)
  have dR2 : publicEncodingAtom035.drop 1152 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom035_length] <;> omega)
  have dR3 : publicEncodingAtom036.drop 1024 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom036_length] <;> omega)
  have dR4 : publicEncodingAtom037.drop 896 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom037_length] <;> omega)
  have dR5 : publicEncodingAtom038.drop 768 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom038_length] <;> omega)
  have dR6 : publicEncodingAtom039.drop 640 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom039_length] <;> omega)
  have dR7 : publicEncodingAtom040.drop 512 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom040_length] <;> omega)
  have dR8 : publicEncodingAtom041.drop 384 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom041_length] <;> omega)
  have dR9 : publicEncodingAtom042.drop 256 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom042_length] <;> omega)
  have dR10 : publicEncodingAtom043.drop 128 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom043_length] <;> omega)
  simp only [slice, publicEncoding, publicEncodingRight, publicEncodingAtom026, publicEncodingAtom027, publicEncodingAtom031, publicEncodingAtom044, publicEncodingAtom000_length, publicEncodingAtom001_length, publicEncodingAtom002_length, publicEncodingAtom003_length, publicEncodingAtom004_length, publicEncodingAtom005_length, publicEncodingAtom006_length, publicEncodingAtom007_length, publicEncodingAtom008_length, publicEncodingAtom009_length, publicEncodingAtom010_length, publicEncodingAtom011_length, publicEncodingAtom012_length, publicEncodingAtom013_length, publicEncodingAtom014_length, publicEncodingAtom015_length, publicEncodingAtom016_length, publicEncodingAtom017_length, publicEncodingAtom018_length, publicEncodingAtom019_length, publicEncodingAtom020_length, publicEncodingAtom021_length, publicEncodingAtom022_length, publicEncodingAtom023_length, publicEncodingAtom024_length, publicEncodingAtom025_length, publicEncodingAtom026_length, publicEncodingAtom027_length, publicEncodingAtom028_length, publicEncodingAtom029_length, publicEncodingAtom030_length, publicEncodingAtom031_length, publicEncodingAtom032_length, publicEncodingAtom033_length, publicEncodingAtom034_length, publicEncodingAtom035_length, publicEncodingAtom036_length, publicEncodingAtom037_length, publicEncodingAtom038_length, publicEncodingAtom039_length, publicEncodingAtom040_length, publicEncodingAtom041_length, publicEncodingAtom042_length, publicEncodingAtom043_length, publicEncodingAtom044_length, dL0, dL1, dL2, dL3, dL4, dL5, dL6, dL7, dL8, dL9, dL10, dL11, dL12, dL13, dL14, dL15, dL16, dL17, dL18, dL19, dL20, dL21, dL22, dL23, dL24, dL25, dL26, dL27, dL28, dL29, dL30, dL31, dL32, dL33, dL34, dL35, dL36, dL37, dL38, dL39, dL40, dL41, dL42, dL43, dL44, dL45, dL46, dL47, dR0, dR1, dR2, dR3, dR4, dR5, dR6, dR7, dR8, dR9, dR10, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem publicEncodingCell023 : slice publicEncoding 1472 64 = slice publicEncodingRight 1472 64 := by
  have dL0 : publicEncodingAtom000.drop 1472 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom000_length] <;> omega)
  have dL1 : publicEncodingAtom001.drop 1471 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom001_length] <;> omega)
  have dL2 : publicEncodingAtom002.drop 1439 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom002_length] <;> omega)
  have dL3 : publicEncodingAtom003.drop 1407 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom003_length] <;> omega)
  have dL4 : publicEncodingAtom004.drop 1403 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom004_length] <;> omega)
  have dL5 : publicEncodingAtom005.drop 1402 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom005_length] <;> omega)
  have dL6 : publicEncodingAtom006.drop 1370 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom006_length] <;> omega)
  have dL7 : publicEncodingAtom000.drop 1338 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom000_length] <;> omega)
  have dL8 : publicEncodingAtom007.drop 1337 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom007_length] <;> omega)
  have dL9 : publicEncodingAtom008.drop 1329 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom008_length] <;> omega)
  have dL10 : publicEncodingAtom009.drop 1297 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom009_length] <;> omega)
  have dL11 : publicEncodingAtom010.drop 1265 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom010_length] <;> omega)
  have dL12 : publicEncodingAtom011.drop 1233 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom011_length] <;> omega)
  have dL13 : publicEncodingAtom012.drop 1201 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom012_length] <;> omega)
  have dL14 : publicEncodingAtom013.drop 1169 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom013_length] <;> omega)
  have dL15 : publicEncodingAtom014.drop 1137 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom014_length] <;> omega)
  have dL16 : publicEncodingAtom015.drop 1105 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom015_length] <;> omega)
  have dL17 : publicEncodingAtom016.drop 1073 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom016_length] <;> omega)
  have dL18 : publicEncodingAtom017.drop 1041 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom017_length] <;> omega)
  have dL19 : publicEncodingAtom018.drop 1009 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom018_length] <;> omega)
  have dL20 : publicEncodingAtom019.drop 977 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom019_length] <;> omega)
  have dL21 : publicEncodingAtom020.drop 945 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom020_length] <;> omega)
  have dL22 : publicEncodingAtom021.drop 913 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom021_length] <;> omega)
  have dL23 : publicEncodingAtom022.drop 881 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom022_length] <;> omega)
  have dL24 : publicEncodingAtom023.drop 849 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom023_length] <;> omega)
  have dL25 : publicEncodingAtom024.drop 817 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom024_length] <;> omega)
  have dL26 : publicEncodingAtom025.drop 785 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom025_length] <;> omega)
  have dL27 : publicEncodingAtom026.drop 753 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom026_length] <;> omega)
  have dL28 : publicEncodingAtom027.drop 721 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom027_length] <;> omega)
  have dL29 : publicEncodingAtom028.drop 689 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom028_length] <;> omega)
  have dL30 : publicEncodingAtom029.drop 657 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom029_length] <;> omega)
  have dL31 : publicEncodingAtom030.drop 625 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom030_length] <;> omega)
  have dL32 : publicEncodingAtom010.drop 593 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom010_length] <;> omega)
  have dL33 : publicEncodingAtom011.drop 561 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom011_length] <;> omega)
  have dL34 : publicEncodingAtom012.drop 529 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom012_length] <;> omega)
  have dL35 : publicEncodingAtom013.drop 497 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom013_length] <;> omega)
  have dL36 : publicEncodingAtom014.drop 465 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom014_length] <;> omega)
  have dL37 : publicEncodingAtom015.drop 433 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom015_length] <;> omega)
  have dL38 : publicEncodingAtom016.drop 401 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom016_length] <;> omega)
  have dL39 : publicEncodingAtom017.drop 369 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom017_length] <;> omega)
  have dL40 : publicEncodingAtom018.drop 337 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom018_length] <;> omega)
  have dL41 : publicEncodingAtom019.drop 305 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom019_length] <;> omega)
  have dL42 : publicEncodingAtom020.drop 273 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom020_length] <;> omega)
  have dL43 : publicEncodingAtom021.drop 241 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom021_length] <;> omega)
  have dL44 : publicEncodingAtom022.drop 209 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom022_length] <;> omega)
  have dL45 : publicEncodingAtom023.drop 177 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom023_length] <;> omega)
  have dL46 : publicEncodingAtom024.drop 145 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom024_length] <;> omega)
  have dL47 : publicEncodingAtom025.drop 113 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom025_length] <;> omega)
  have dL48 : publicEncodingAtom026.drop 81 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom026_length] <;> omega)
  have dL49 : publicEncodingAtom027.drop 49 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom027_length] <;> omega)
  have dR0 : publicEncodingAtom033.drop 1472 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom033_length] <;> omega)
  have dR1 : publicEncodingAtom034.drop 1344 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom034_length] <;> omega)
  have dR2 : publicEncodingAtom035.drop 1216 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom035_length] <;> omega)
  have dR3 : publicEncodingAtom036.drop 1088 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom036_length] <;> omega)
  have dR4 : publicEncodingAtom037.drop 960 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom037_length] <;> omega)
  have dR5 : publicEncodingAtom038.drop 832 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom038_length] <;> omega)
  have dR6 : publicEncodingAtom039.drop 704 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom039_length] <;> omega)
  have dR7 : publicEncodingAtom040.drop 576 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom040_length] <;> omega)
  have dR8 : publicEncodingAtom041.drop 448 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom041_length] <;> omega)
  have dR9 : publicEncodingAtom042.drop 320 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom042_length] <;> omega)
  have dR10 : publicEncodingAtom043.drop 192 = [] := List.drop_eq_nil_of_le (by rw [publicEncodingAtom043_length] <;> omega)
  simp only [slice, publicEncoding, publicEncodingRight, publicEncodingAtom000, publicEncodingAtom031, publicEncodingAtom032, publicEncodingAtom044, publicEncodingAtom000_length, publicEncodingAtom001_length, publicEncodingAtom002_length, publicEncodingAtom003_length, publicEncodingAtom004_length, publicEncodingAtom005_length, publicEncodingAtom006_length, publicEncodingAtom007_length, publicEncodingAtom008_length, publicEncodingAtom009_length, publicEncodingAtom010_length, publicEncodingAtom011_length, publicEncodingAtom012_length, publicEncodingAtom013_length, publicEncodingAtom014_length, publicEncodingAtom015_length, publicEncodingAtom016_length, publicEncodingAtom017_length, publicEncodingAtom018_length, publicEncodingAtom019_length, publicEncodingAtom020_length, publicEncodingAtom021_length, publicEncodingAtom022_length, publicEncodingAtom023_length, publicEncodingAtom024_length, publicEncodingAtom025_length, publicEncodingAtom026_length, publicEncodingAtom027_length, publicEncodingAtom028_length, publicEncodingAtom029_length, publicEncodingAtom030_length, publicEncodingAtom031_length, publicEncodingAtom032_length, publicEncodingAtom033_length, publicEncodingAtom034_length, publicEncodingAtom035_length, publicEncodingAtom036_length, publicEncodingAtom037_length, publicEncodingAtom038_length, publicEncodingAtom039_length, publicEncodingAtom040_length, publicEncodingAtom041_length, publicEncodingAtom042_length, publicEncodingAtom043_length, publicEncodingAtom044_length, dL0, dL1, dL2, dL3, dL4, dL5, dL6, dL7, dL8, dL9, dL10, dL11, dL12, dL13, dL14, dL15, dL16, dL17, dL18, dL19, dL20, dL21, dL22, dL23, dL24, dL25, dL26, dL27, dL28, dL29, dL30, dL31, dL32, dL33, dL34, dL35, dL36, dL37, dL38, dL39, dL40, dL41, dL42, dL43, dL44, dL45, dL46, dL47, dL48, dL49, dR0, dR1, dR2, dR3, dR4, dR5, dR6, dR7, dR8, dR9, dR10, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem publicEncoding_eq : publicEncoding = publicBytes := by
  rw [publicEncodingRight_source]
  apply eq_from_slices 24 64 _ _ (by simp only [publicEncoding, publicEncodingAtom000_length, publicEncodingAtom001_length, publicEncodingAtom002_length, publicEncodingAtom003_length, publicEncodingAtom004_length, publicEncodingAtom005_length, publicEncodingAtom006_length, publicEncodingAtom007_length, publicEncodingAtom008_length, publicEncodingAtom009_length, publicEncodingAtom010_length, publicEncodingAtom011_length, publicEncodingAtom012_length, publicEncodingAtom013_length, publicEncodingAtom014_length, publicEncodingAtom015_length, publicEncodingAtom016_length, publicEncodingAtom017_length, publicEncodingAtom018_length, publicEncodingAtom019_length, publicEncodingAtom020_length, publicEncodingAtom021_length, publicEncodingAtom022_length, publicEncodingAtom023_length, publicEncodingAtom024_length, publicEncodingAtom025_length, publicEncodingAtom026_length, publicEncodingAtom027_length, publicEncodingAtom028_length, publicEncodingAtom029_length, publicEncodingAtom030_length, publicEncodingAtom031_length, publicEncodingAtom032_length, publicEncodingAtom033_length, publicEncodingAtom034_length, publicEncodingAtom035_length, publicEncodingAtom036_length, publicEncodingAtom037_length, publicEncodingAtom038_length, publicEncodingAtom039_length, publicEncodingAtom040_length, publicEncodingAtom041_length, publicEncodingAtom042_length, publicEncodingAtom043_length, publicEncodingAtom044_length, List.length_append, List.length_cons, List.length_nil] <;> omega) (by simp only [publicEncodingRight, publicEncodingAtom000_length, publicEncodingAtom001_length, publicEncodingAtom002_length, publicEncodingAtom003_length, publicEncodingAtom004_length, publicEncodingAtom005_length, publicEncodingAtom006_length, publicEncodingAtom007_length, publicEncodingAtom008_length, publicEncodingAtom009_length, publicEncodingAtom010_length, publicEncodingAtom011_length, publicEncodingAtom012_length, publicEncodingAtom013_length, publicEncodingAtom014_length, publicEncodingAtom015_length, publicEncodingAtom016_length, publicEncodingAtom017_length, publicEncodingAtom018_length, publicEncodingAtom019_length, publicEncodingAtom020_length, publicEncodingAtom021_length, publicEncodingAtom022_length, publicEncodingAtom023_length, publicEncodingAtom024_length, publicEncodingAtom025_length, publicEncodingAtom026_length, publicEncodingAtom027_length, publicEncodingAtom028_length, publicEncodingAtom029_length, publicEncodingAtom030_length, publicEncodingAtom031_length, publicEncodingAtom032_length, publicEncodingAtom033_length, publicEncodingAtom034_length, publicEncodingAtom035_length, publicEncodingAtom036_length, publicEncodingAtom037_length, publicEncodingAtom038_length, publicEncodingAtom039_length, publicEncodingAtom040_length, publicEncodingAtom041_length, publicEncodingAtom042_length, publicEncodingAtom043_length, publicEncodingAtom044_length, List.length_append, List.length_cons, List.length_nil] <;> omega)
  intro i hi
  interval_cases i
  · exact publicEncodingCell000
  · exact publicEncodingCell001
  · exact publicEncodingCell002
  · exact publicEncodingCell003
  · exact publicEncodingCell004
  · exact publicEncodingCell005
  · exact publicEncodingCell006
  · exact publicEncodingCell007
  · exact publicEncodingCell008
  · exact publicEncodingCell009
  · exact publicEncodingCell010
  · exact publicEncodingCell011
  · exact publicEncodingCell012
  · exact publicEncodingCell013
  · exact publicEncodingCell014
  · exact publicEncodingCell015
  · exact publicEncodingCell016
  · exact publicEncodingCell017
  · exact publicEncodingCell018
  · exact publicEncodingCell019
  · exact publicEncodingCell020
  · exact publicEncodingCell021
  · exact publicEncodingCell022
  · exact publicEncodingCell023
theorem publicAsset_bytes : ExactLeafFieldCodec.encodeM31 (77 : SemanticPublicWire.M31) = octets [77,0,0,0] := by rfl
theorem publicIndex_bytes : PublicIndexListCodec.encode pubCommon.nextPairIndex = octets [1,0,0,0,0,0,0,0] := by rfl
theorem pinned_public_encoding : SemanticPublicWire.encode pinnedPublicWire = publicBytes := by
  have hi := publicIndex_bytes
  change PublicIndexListCodec.encode ⟨1, _⟩ = _ at hi
  unfold pinnedPublicWire
  rw [SemanticPublicWire.encode,SemanticPublicWire.header,SemanticPublicWire.afterBytes,
    SemanticPublicWire.bindingBytes]
  simp only [pinnedPublicWire,pubCommon,SemanticPublicWire.encodeBytes32,
    SemanticPublicWire.encodeDestination]
  rw [pubAnchor_bytes, pubNullifier_bytes, pubRecipient_bytes, pubChange_bytes, pubSnapshot_bytes, pubNextRoot_bytes, pubFrontier_bytes]
  rw [publicAsset_bytes,hi,← publicEncoding_eq]
  simp only [publicEncoding,publicEncodingAtom000,publicEncodingAtom001,publicEncodingAtom002,publicEncodingAtom003,publicEncodingAtom004,publicEncodingAtom005,publicEncodingAtom006,publicEncodingAtom007,publicEncodingAtom008,publicEncodingAtom009,publicEncodingAtom010,publicEncodingAtom011,publicEncodingAtom012,publicEncodingAtom013,publicEncodingAtom014,publicEncodingAtom015,publicEncodingAtom016,publicEncodingAtom017,publicEncodingAtom018,publicEncodingAtom019,publicEncodingAtom020,publicEncodingAtom021,publicEncodingAtom022,publicEncodingAtom023,publicEncodingAtom024,publicEncodingAtom025,publicEncodingAtom026,publicEncodingAtom027,publicEncodingAtom028,publicEncodingAtom029,publicEncodingAtom030,publicEncodingAtom031,publicEncodingAtom032,publicEncodingAtom033,publicEncodingAtom034,publicEncodingAtom035,publicEncodingAtom036,publicEncodingAtom037,publicEncodingAtom038,publicEncodingAtom039,publicEncodingAtom040,publicEncodingAtom041,publicEncodingAtom042,publicEncodingAtom043,publicEncodingAtom044,List.append_assoc]
  repeat first | rfl | apply congrArg₂ List.append

theorem pinned_public_parse : SemanticPublicWire.parsePublic publicBytes = some pinnedDecodedPublic := by
  rw [← pinned_public_encoding]
  exact SemanticPublicWireRoundTrip.parsePublic_encode pinnedPublicWire pinned_public_shape
#print axioms pinned_public_shape
#print axioms pinned_public_encoding
#print axioms pinned_public_parse
end AspisRefine.Pinned
