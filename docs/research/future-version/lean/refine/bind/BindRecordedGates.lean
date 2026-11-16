import PIN2_PublicWireTeeth
import R1PublicSourceRawMap

set_option autoImplicit false
namespace AspisR1.BindRecordedGates
open SemanticPublicWire

namespace transfer

def anchor : Digest := ![1798985423, 3479579, 2105703727, 1821723372, 669006785, 1924608551, 289234970, 111402622]
def anchorBytes : List Byte := [207, 86, 58, 107, 27, 24, 53, 0, 47, 125, 130, 125, 236, 74, 149, 108, 193, 59, 224, 39, 39, 50, 183, 114, 26, 96, 61, 17, 126, 222, 163, 6]
theorem anchor_bytes : PublicFieldBlockCodec.encodeDigest anchor = anchorBytes := by rfl

def nullifier : Digest := ![1124985674, 478071871, 1182831488, 1127905362, 2048066788, 136887118, 123724892, 1624306935]
def nullifierBytes : List Byte := [74, 235, 13, 67, 63, 204, 126, 28, 128, 147, 128, 70, 82, 120, 58, 67, 228, 4, 19, 122, 78, 187, 40, 8, 92, 228, 95, 7, 247, 244, 208, 96]
theorem nullifier_bytes : PublicFieldBlockCodec.encodeDigest nullifier = nullifierBytes := by rfl

def change : Digest := ![718553647, 1264441638, 160087700, 115075900, 231264528, 1687567203, 1366968220, 1314240616]
def changeBytes : List Byte := [47, 66, 212, 42, 38, 217, 93, 75, 148, 190, 138, 9, 60, 235, 219, 6, 16, 209, 200, 13, 99, 59, 150, 100, 156, 71, 122, 81, 104, 184, 85, 78]
theorem change_bytes : PublicFieldBlockCodec.encodeDigest change = changeBytes := by rfl

def recipient : Digest := ![1492314978, 1048067362, 600637157, 1183354668, 700790874, 311423156, 1489339096, 785477787]
def recipientBytes : List Byte := [98, 235, 242, 88, 34, 61, 120, 62, 229, 254, 204, 35, 44, 143, 136, 70, 90, 56, 197, 41, 180, 240, 143, 18, 216, 130, 197, 88, 155, 112, 209, 46]
theorem recipient_bytes : PublicFieldBlockCodec.encodeDigest recipient = recipientBytes := by rfl

def next_root : Digest := ![1121460312, 1206573292, 591983877, 340202113, 1191607212, 1948984972, 259096235, 379236287]
def next_rootBytes : List Byte := [88, 32, 216, 66, 236, 216, 234, 71, 5, 245, 72, 35, 129, 18, 71, 20, 172, 123, 6, 71, 140, 38, 43, 116, 171, 126, 113, 15, 191, 175, 154, 22]
theorem next_root_bytes : PublicFieldBlockCodec.encodeDigest next_root = next_rootBytes := by rfl

def snapshot_frontier0 : Digest := ![718980907, 690985542, 1565239149, 1633368761, 1673216292, 727237969, 608008705, 1854222876]
def snapshot_frontier0Bytes : List Byte := [43, 199, 218, 42, 70, 154, 47, 41, 109, 167, 75, 93, 185, 58, 91, 97, 36, 65, 187, 99, 81, 197, 88, 43, 1, 122, 61, 36, 28, 50, 133, 110]
theorem snapshot_frontier0_bytes : PublicFieldBlockCodec.encodeDigest snapshot_frontier0 = snapshot_frontier0Bytes := by rfl

def snapshot_frontier1 : Digest := ![141619947, 1448060902, 524379093, 1944458907, 1832113773, 579270723, 752346270, 1038346536]
def snapshot_frontier1Bytes : List Byte := [235, 242, 112, 8, 230, 167, 79, 86, 213, 99, 65, 31, 155, 22, 230, 115, 109, 214, 51, 109, 67, 248, 134, 34, 158, 228, 215, 44, 40, 233, 227, 61]
theorem snapshot_frontier1_bytes : PublicFieldBlockCodec.encodeDigest snapshot_frontier1 = snapshot_frontier1Bytes := by rfl

def snapshot_frontier2 : Digest := ![1119858538, 128294437, 939091034, 659145897, 1933666768, 903679201, 1182639487, 1398246146]
def snapshot_frontier2Bytes : List Byte := [106, 175, 191, 66, 37, 158, 165, 7, 90, 100, 249, 55, 169, 196, 73, 39, 208, 105, 65, 115, 225, 12, 221, 53, 127, 165, 125, 70, 2, 139, 87, 83]
theorem snapshot_frontier2_bytes : PublicFieldBlockCodec.encodeDigest snapshot_frontier2 = snapshot_frontier2Bytes := by rfl

def snapshot_frontier3 : Digest := ![1057897051, 1132946363, 794377079, 1971564389, 1255722275, 926653737, 2031728153, 2024887573]
def snapshot_frontier3Bytes : List Byte := [91, 58, 14, 63, 187, 99, 135, 67, 119, 59, 89, 47, 101, 175, 131, 117, 35, 205, 216, 74, 41, 157, 59, 55, 25, 182, 25, 121, 21, 85, 177, 120]
theorem snapshot_frontier3_bytes : PublicFieldBlockCodec.encodeDigest snapshot_frontier3 = snapshot_frontier3Bytes := by rfl

def snapshot_frontier4 : Digest := ![1410054462, 673771449, 940847521, 274330358, 1719505495, 1690439941, 203201419, 1855504616]
def snapshot_frontier4Bytes : List Byte := [62, 185, 11, 84, 185, 239, 40, 40, 161, 49, 20, 56, 246, 242, 89, 16, 87, 146, 125, 102, 5, 17, 194, 100, 139, 155, 28, 12, 232, 192, 152, 110]
theorem snapshot_frontier4_bytes : PublicFieldBlockCodec.encodeDigest snapshot_frontier4 = snapshot_frontier4Bytes := by rfl

def snapshot_frontier5 : Digest := ![1442759752, 1540325866, 188964047, 101815282, 1883549730, 1774537487, 1306717763, 561084592]
def snapshot_frontier5Bytes : List Byte := [72, 196, 254, 85, 234, 129, 207, 91, 207, 92, 67, 11, 242, 147, 17, 6, 34, 176, 68, 112, 15, 75, 197, 105, 67, 238, 226, 77, 176, 120, 113, 33]
theorem snapshot_frontier5_bytes : PublicFieldBlockCodec.encodeDigest snapshot_frontier5 = snapshot_frontier5Bytes := by rfl

def snapshot_frontier6 : Digest := ![244193611, 984304317, 1467689208, 2063463197, 1766003332, 1300835127, 1578947755, 745931587]
def snapshot_frontier6Bytes : List Byte := [75, 25, 142, 14, 189, 74, 171, 58, 248, 40, 123, 87, 29, 243, 253, 122, 132, 18, 67, 105, 55, 43, 137, 77, 171, 212, 28, 94, 67, 3, 118, 44]
theorem snapshot_frontier6_bytes : PublicFieldBlockCodec.encodeDigest snapshot_frontier6 = snapshot_frontier6Bytes := by rfl

def snapshot_frontier7 : Digest := ![673192756, 38070812, 1453532835, 1340577407, 368420458, 1834405704, 270061815, 711700631]
def snapshot_frontier7Bytes : List Byte := [52, 27, 32, 40, 28, 234, 68, 2, 163, 38, 163, 86, 127, 150, 231, 79, 106, 166, 245, 21, 72, 207, 86, 109, 247, 208, 24, 16, 151, 176, 107, 42]
theorem snapshot_frontier7_bytes : PublicFieldBlockCodec.encodeDigest snapshot_frontier7 = snapshot_frontier7Bytes := by rfl

def snapshot_frontier8 : Digest := ![27092219, 1272373356, 998194489, 1458413288, 887470405, 1204987730, 864453460, 553704718]
def snapshot_frontier8Bytes : List Byte := [251, 100, 157, 1, 108, 224, 214, 75, 57, 61, 127, 59, 232, 158, 237, 86, 69, 185, 229, 52, 82, 167, 210, 71, 84, 131, 134, 51, 14, 221, 0, 33]
theorem snapshot_frontier8_bytes : PublicFieldBlockCodec.encodeDigest snapshot_frontier8 = snapshot_frontier8Bytes := by rfl

def snapshot_frontier9 : Digest := ![1972918328, 1234090299, 977162835, 1704494754, 1617603773, 1819200880, 906453206, 1653526885]
def snapshot_frontier9Bytes : List Byte := [56, 88, 152, 117, 59, 185, 142, 73, 83, 82, 62, 58, 162, 134, 152, 101, 189, 172, 106, 96, 112, 205, 110, 108, 214, 96, 7, 54, 101, 209, 142, 98]
theorem snapshot_frontier9_bytes : PublicFieldBlockCodec.encodeDigest snapshot_frontier9 = snapshot_frontier9Bytes := by rfl

def snapshot_frontier10 : Digest := ![418360492, 472096212, 871749117, 98906847, 2026788776, 1504737042, 407274798, 1800828893]
def snapshot_frontier10Bytes : List Byte := [172, 172, 239, 24, 212, 157, 35, 28, 253, 213, 245, 51, 223, 50, 229, 5, 168, 87, 206, 120, 18, 119, 176, 89, 46, 133, 70, 24, 221, 119, 86, 107]
theorem snapshot_frontier10_bytes : PublicFieldBlockCodec.encodeDigest snapshot_frontier10 = snapshot_frontier10Bytes := by rfl

def snapshot_frontier11 : Digest := ![986339640, 660349625, 1012157959, 454024326, 987656904, 622864739, 1150440730, 1280042062]
def snapshot_frontier11Bytes : List Byte := [56, 89, 202, 58, 185, 34, 92, 39, 7, 78, 84, 60, 134, 220, 15, 27, 200, 114, 222, 58, 99, 41, 32, 37, 26, 85, 146, 68, 78, 228, 75, 76]
theorem snapshot_frontier11_bytes : PublicFieldBlockCodec.encodeDigest snapshot_frontier11 = snapshot_frontier11Bytes := by rfl

def snapshot_frontier12 : Digest := ![2118470693, 1706590589, 2128512933, 167263577, 409542414, 1323179656, 1880070613, 2053396184]
def snapshot_frontier12Bytes : List Byte := [37, 76, 69, 126, 125, 129, 184, 101, 165, 135, 222, 126, 89, 61, 248, 9, 14, 31, 105, 24, 136, 30, 222, 78, 213, 153, 15, 112, 216, 86, 100, 122]
theorem snapshot_frontier12_bytes : PublicFieldBlockCodec.encodeDigest snapshot_frontier12 = snapshot_frontier12Bytes := by rfl

def snapshot_frontier13 : Digest := ![260546973, 1375125357, 1584234519, 1097072342, 1685367984, 1070989054, 2113798037, 958210542]
def snapshot_frontier13Bytes : List Byte := [157, 161, 135, 15, 109, 191, 246, 81, 23, 128, 109, 94, 214, 254, 99, 65, 176, 172, 116, 100, 254, 254, 213, 63, 149, 255, 253, 125, 238, 33, 29, 57]
theorem snapshot_frontier13_bytes : PublicFieldBlockCodec.encodeDigest snapshot_frontier13 = snapshot_frontier13Bytes := by rfl

def snapshot_frontier14 : Digest := ![1239966481, 992485427, 1397515674, 466658549, 2071909237, 712995354, 2047452742, 1680224983]
def snapshot_frontier14Bytes : List Byte := [17, 99, 232, 73, 51, 32, 40, 59, 154, 101, 76, 83, 245, 164, 208, 27, 117, 211, 126, 123, 26, 114, 127, 42, 70, 166, 9, 122, 215, 50, 38, 100]
theorem snapshot_frontier14_bytes : PublicFieldBlockCodec.encodeDigest snapshot_frontier14 = snapshot_frontier14Bytes := by rfl

def snapshot_frontier15 : Digest := ![1796237568, 1862343136, 1954463912, 1190686266, 364700025, 46960257, 671215600, 1214723477]
def snapshot_frontier15Bytes : List Byte := [0, 105, 16, 107, 224, 25, 1, 111, 168, 192, 126, 116, 58, 110, 248, 70, 121, 225, 188, 21, 129, 142, 204, 2, 240, 239, 1, 40, 149, 53, 103, 72]
theorem snapshot_frontier15_bytes : PublicFieldBlockCodec.encodeDigest snapshot_frontier15 = snapshot_frontier15Bytes := by rfl

def snapshot_frontier16 : Digest := ![1127845264, 662862400, 84021756, 995080286, 1419670571, 1966281459, 837284626, 2083375353]
def snapshot_frontier16Bytes : List Byte := [144, 141, 57, 67, 64, 122, 130, 39, 252, 17, 2, 5, 94, 184, 79, 59, 43, 116, 158, 84, 243, 18, 51, 117, 18, 243, 231, 49, 249, 200, 45, 124]
theorem snapshot_frontier16_bytes : PublicFieldBlockCodec.encodeDigest snapshot_frontier16 = snapshot_frontier16Bytes := by rfl

def snapshot_frontier17 : Digest := ![1321679286, 782621548, 1415820264, 74436574, 776350425, 323154748, 429051705, 1299980413]
def snapshot_frontier17Bytes : List Byte := [182, 57, 199, 78, 108, 219, 165, 46, 232, 179, 99, 84, 222, 207, 111, 4, 217, 42, 70, 46, 60, 243, 66, 19, 57, 207, 146, 25, 125, 32, 124, 77]
theorem snapshot_frontier17_bytes : PublicFieldBlockCodec.encodeDigest snapshot_frontier17 = snapshot_frontier17Bytes := by rfl

def snapshot_frontier18 : Digest := ![1519171444, 1235587172, 1671492368, 1449613582, 547369941, 1621086153, 266860322, 450526803]
def snapshot_frontier18Bytes : List Byte := [116, 183, 140, 90, 100, 144, 165, 73, 16, 243, 160, 99, 14, 89, 103, 86, 213, 51, 160, 32, 201, 207, 159, 96, 34, 247, 231, 15, 83, 126, 218, 26]
theorem snapshot_frontier18_bytes : PublicFieldBlockCodec.encodeDigest snapshot_frontier18 = snapshot_frontier18Bytes := by rfl

def snapshot_frontier19 : Digest := ![19381883, 1308966873, 251977766, 474343397, 2069732268, 1863820229, 152153379, 665567443]
def snapshot_frontier19Bytes : List Byte := [123, 190, 39, 1, 217, 63, 5, 78, 38, 224, 4, 15, 229, 231, 69, 28, 172, 155, 93, 123, 197, 163, 23, 111, 35, 173, 17, 9, 211, 192, 171, 39]
theorem snapshot_frontier19_bytes : PublicFieldBlockCodec.encodeDigest snapshot_frontier19 = snapshot_frontier19Bytes := by rfl

def snapshot_frontier : Frontier := ![snapshot_frontier0, snapshot_frontier1, snapshot_frontier2, snapshot_frontier3, snapshot_frontier4, snapshot_frontier5, snapshot_frontier6, snapshot_frontier7, snapshot_frontier8, snapshot_frontier9, snapshot_frontier10, snapshot_frontier11, snapshot_frontier12, snapshot_frontier13, snapshot_frontier14, snapshot_frontier15, snapshot_frontier16, snapshot_frontier17, snapshot_frontier18, snapshot_frontier19]

def snapshot_frontierBytes : List Byte := snapshot_frontier0Bytes ++ snapshot_frontier1Bytes ++ snapshot_frontier2Bytes ++ snapshot_frontier3Bytes ++ snapshot_frontier4Bytes ++ snapshot_frontier5Bytes ++ snapshot_frontier6Bytes ++ snapshot_frontier7Bytes ++ snapshot_frontier8Bytes ++ snapshot_frontier9Bytes ++ snapshot_frontier10Bytes ++ snapshot_frontier11Bytes ++ snapshot_frontier12Bytes ++ snapshot_frontier13Bytes ++ snapshot_frontier14Bytes ++ snapshot_frontier15Bytes ++ snapshot_frontier16Bytes ++ snapshot_frontier17Bytes ++ snapshot_frontier18Bytes ++ snapshot_frontier19Bytes

theorem snapshot_frontier_bytes : PublicFieldBlockCodec.encodeFrontier snapshot_frontier = snapshot_frontierBytes := by
  have hs : List.ofFn snapshot_frontier = [snapshot_frontier0, snapshot_frontier1, snapshot_frontier2, snapshot_frontier3, snapshot_frontier4, snapshot_frontier5, snapshot_frontier6, snapshot_frontier7, snapshot_frontier8, snapshot_frontier9, snapshot_frontier10, snapshot_frontier11, snapshot_frontier12, snapshot_frontier13, snapshot_frontier14, snapshot_frontier15, snapshot_frontier16, snapshot_frontier17, snapshot_frontier18, snapshot_frontier19] := by rfl
  change (List.ofFn snapshot_frontier).flatMap PublicFieldBlockCodec.encodeDigest = _
  rw [hs]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, snapshot_frontier0_bytes, snapshot_frontier1_bytes, snapshot_frontier2_bytes, snapshot_frontier3_bytes, snapshot_frontier4_bytes, snapshot_frontier5_bytes, snapshot_frontier6_bytes, snapshot_frontier7_bytes, snapshot_frontier8_bytes, snapshot_frontier9_bytes, snapshot_frontier10_bytes, snapshot_frontier11_bytes, snapshot_frontier12_bytes, snapshot_frontier13_bytes, snapshot_frontier14_bytes, snapshot_frontier15_bytes, snapshot_frontier16_bytes, snapshot_frontier17_bytes, snapshot_frontier18_bytes, snapshot_frontier19_bytes, snapshot_frontierBytes, List.append_assoc]

def next_frontier0 : Digest := ![1438900896, 782233260, 1544844157, 891350894, 986827501, 300047813, 266092546, 1155026732]
def next_frontier0Bytes : List Byte := [160, 226, 195, 85, 172, 238, 159, 46, 125, 115, 20, 92, 110, 239, 32, 53, 237, 202, 209, 58, 197, 93, 226, 17, 2, 64, 220, 15, 44, 79, 216, 68]
theorem next_frontier0_bytes : PublicFieldBlockCodec.encodeDigest next_frontier0 = next_frontier0Bytes := by rfl

def next_frontier1 : Digest := ![877010632, 437725171, 1582474904, 1542969869, 891454940, 821191341, 529540894, 37437382]
def next_frontier1Bytes : List Byte := [200, 30, 70, 52, 243, 39, 23, 26, 152, 166, 82, 94, 13, 218, 247, 91, 220, 133, 34, 53, 173, 98, 242, 48, 30, 39, 144, 31, 198, 63, 59, 2]
theorem next_frontier1_bytes : PublicFieldBlockCodec.encodeDigest next_frontier1 = next_frontier1Bytes := by rfl

def next_frontier2 : Digest := ![1119858538, 128294437, 939091034, 659145897, 1933666768, 903679201, 1182639487, 1398246146]
def next_frontier2Bytes : List Byte := [106, 175, 191, 66, 37, 158, 165, 7, 90, 100, 249, 55, 169, 196, 73, 39, 208, 105, 65, 115, 225, 12, 221, 53, 127, 165, 125, 70, 2, 139, 87, 83]
theorem next_frontier2_bytes : PublicFieldBlockCodec.encodeDigest next_frontier2 = next_frontier2Bytes := by rfl

def next_frontier3 : Digest := ![1057897051, 1132946363, 794377079, 1971564389, 1255722275, 926653737, 2031728153, 2024887573]
def next_frontier3Bytes : List Byte := [91, 58, 14, 63, 187, 99, 135, 67, 119, 59, 89, 47, 101, 175, 131, 117, 35, 205, 216, 74, 41, 157, 59, 55, 25, 182, 25, 121, 21, 85, 177, 120]
theorem next_frontier3_bytes : PublicFieldBlockCodec.encodeDigest next_frontier3 = next_frontier3Bytes := by rfl

def next_frontier4 : Digest := ![1410054462, 673771449, 940847521, 274330358, 1719505495, 1690439941, 203201419, 1855504616]
def next_frontier4Bytes : List Byte := [62, 185, 11, 84, 185, 239, 40, 40, 161, 49, 20, 56, 246, 242, 89, 16, 87, 146, 125, 102, 5, 17, 194, 100, 139, 155, 28, 12, 232, 192, 152, 110]
theorem next_frontier4_bytes : PublicFieldBlockCodec.encodeDigest next_frontier4 = next_frontier4Bytes := by rfl

def next_frontier5 : Digest := ![1442759752, 1540325866, 188964047, 101815282, 1883549730, 1774537487, 1306717763, 561084592]
def next_frontier5Bytes : List Byte := [72, 196, 254, 85, 234, 129, 207, 91, 207, 92, 67, 11, 242, 147, 17, 6, 34, 176, 68, 112, 15, 75, 197, 105, 67, 238, 226, 77, 176, 120, 113, 33]
theorem next_frontier5_bytes : PublicFieldBlockCodec.encodeDigest next_frontier5 = next_frontier5Bytes := by rfl

def next_frontier6 : Digest := ![244193611, 984304317, 1467689208, 2063463197, 1766003332, 1300835127, 1578947755, 745931587]
def next_frontier6Bytes : List Byte := [75, 25, 142, 14, 189, 74, 171, 58, 248, 40, 123, 87, 29, 243, 253, 122, 132, 18, 67, 105, 55, 43, 137, 77, 171, 212, 28, 94, 67, 3, 118, 44]
theorem next_frontier6_bytes : PublicFieldBlockCodec.encodeDigest next_frontier6 = next_frontier6Bytes := by rfl

def next_frontier7 : Digest := ![673192756, 38070812, 1453532835, 1340577407, 368420458, 1834405704, 270061815, 711700631]
def next_frontier7Bytes : List Byte := [52, 27, 32, 40, 28, 234, 68, 2, 163, 38, 163, 86, 127, 150, 231, 79, 106, 166, 245, 21, 72, 207, 86, 109, 247, 208, 24, 16, 151, 176, 107, 42]
theorem next_frontier7_bytes : PublicFieldBlockCodec.encodeDigest next_frontier7 = next_frontier7Bytes := by rfl

def next_frontier8 : Digest := ![27092219, 1272373356, 998194489, 1458413288, 887470405, 1204987730, 864453460, 553704718]
def next_frontier8Bytes : List Byte := [251, 100, 157, 1, 108, 224, 214, 75, 57, 61, 127, 59, 232, 158, 237, 86, 69, 185, 229, 52, 82, 167, 210, 71, 84, 131, 134, 51, 14, 221, 0, 33]
theorem next_frontier8_bytes : PublicFieldBlockCodec.encodeDigest next_frontier8 = next_frontier8Bytes := by rfl

def next_frontier9 : Digest := ![1972918328, 1234090299, 977162835, 1704494754, 1617603773, 1819200880, 906453206, 1653526885]
def next_frontier9Bytes : List Byte := [56, 88, 152, 117, 59, 185, 142, 73, 83, 82, 62, 58, 162, 134, 152, 101, 189, 172, 106, 96, 112, 205, 110, 108, 214, 96, 7, 54, 101, 209, 142, 98]
theorem next_frontier9_bytes : PublicFieldBlockCodec.encodeDigest next_frontier9 = next_frontier9Bytes := by rfl

def next_frontier10 : Digest := ![418360492, 472096212, 871749117, 98906847, 2026788776, 1504737042, 407274798, 1800828893]
def next_frontier10Bytes : List Byte := [172, 172, 239, 24, 212, 157, 35, 28, 253, 213, 245, 51, 223, 50, 229, 5, 168, 87, 206, 120, 18, 119, 176, 89, 46, 133, 70, 24, 221, 119, 86, 107]
theorem next_frontier10_bytes : PublicFieldBlockCodec.encodeDigest next_frontier10 = next_frontier10Bytes := by rfl

def next_frontier11 : Digest := ![986339640, 660349625, 1012157959, 454024326, 987656904, 622864739, 1150440730, 1280042062]
def next_frontier11Bytes : List Byte := [56, 89, 202, 58, 185, 34, 92, 39, 7, 78, 84, 60, 134, 220, 15, 27, 200, 114, 222, 58, 99, 41, 32, 37, 26, 85, 146, 68, 78, 228, 75, 76]
theorem next_frontier11_bytes : PublicFieldBlockCodec.encodeDigest next_frontier11 = next_frontier11Bytes := by rfl

def next_frontier12 : Digest := ![2118470693, 1706590589, 2128512933, 167263577, 409542414, 1323179656, 1880070613, 2053396184]
def next_frontier12Bytes : List Byte := [37, 76, 69, 126, 125, 129, 184, 101, 165, 135, 222, 126, 89, 61, 248, 9, 14, 31, 105, 24, 136, 30, 222, 78, 213, 153, 15, 112, 216, 86, 100, 122]
theorem next_frontier12_bytes : PublicFieldBlockCodec.encodeDigest next_frontier12 = next_frontier12Bytes := by rfl

def next_frontier13 : Digest := ![260546973, 1375125357, 1584234519, 1097072342, 1685367984, 1070989054, 2113798037, 958210542]
def next_frontier13Bytes : List Byte := [157, 161, 135, 15, 109, 191, 246, 81, 23, 128, 109, 94, 214, 254, 99, 65, 176, 172, 116, 100, 254, 254, 213, 63, 149, 255, 253, 125, 238, 33, 29, 57]
theorem next_frontier13_bytes : PublicFieldBlockCodec.encodeDigest next_frontier13 = next_frontier13Bytes := by rfl

def next_frontier14 : Digest := ![1239966481, 992485427, 1397515674, 466658549, 2071909237, 712995354, 2047452742, 1680224983]
def next_frontier14Bytes : List Byte := [17, 99, 232, 73, 51, 32, 40, 59, 154, 101, 76, 83, 245, 164, 208, 27, 117, 211, 126, 123, 26, 114, 127, 42, 70, 166, 9, 122, 215, 50, 38, 100]
theorem next_frontier14_bytes : PublicFieldBlockCodec.encodeDigest next_frontier14 = next_frontier14Bytes := by rfl

def next_frontier15 : Digest := ![1796237568, 1862343136, 1954463912, 1190686266, 364700025, 46960257, 671215600, 1214723477]
def next_frontier15Bytes : List Byte := [0, 105, 16, 107, 224, 25, 1, 111, 168, 192, 126, 116, 58, 110, 248, 70, 121, 225, 188, 21, 129, 142, 204, 2, 240, 239, 1, 40, 149, 53, 103, 72]
theorem next_frontier15_bytes : PublicFieldBlockCodec.encodeDigest next_frontier15 = next_frontier15Bytes := by rfl

def next_frontier16 : Digest := ![1127845264, 662862400, 84021756, 995080286, 1419670571, 1966281459, 837284626, 2083375353]
def next_frontier16Bytes : List Byte := [144, 141, 57, 67, 64, 122, 130, 39, 252, 17, 2, 5, 94, 184, 79, 59, 43, 116, 158, 84, 243, 18, 51, 117, 18, 243, 231, 49, 249, 200, 45, 124]
theorem next_frontier16_bytes : PublicFieldBlockCodec.encodeDigest next_frontier16 = next_frontier16Bytes := by rfl

def next_frontier17 : Digest := ![1321679286, 782621548, 1415820264, 74436574, 776350425, 323154748, 429051705, 1299980413]
def next_frontier17Bytes : List Byte := [182, 57, 199, 78, 108, 219, 165, 46, 232, 179, 99, 84, 222, 207, 111, 4, 217, 42, 70, 46, 60, 243, 66, 19, 57, 207, 146, 25, 125, 32, 124, 77]
theorem next_frontier17_bytes : PublicFieldBlockCodec.encodeDigest next_frontier17 = next_frontier17Bytes := by rfl

def next_frontier18 : Digest := ![1519171444, 1235587172, 1671492368, 1449613582, 547369941, 1621086153, 266860322, 450526803]
def next_frontier18Bytes : List Byte := [116, 183, 140, 90, 100, 144, 165, 73, 16, 243, 160, 99, 14, 89, 103, 86, 213, 51, 160, 32, 201, 207, 159, 96, 34, 247, 231, 15, 83, 126, 218, 26]
theorem next_frontier18_bytes : PublicFieldBlockCodec.encodeDigest next_frontier18 = next_frontier18Bytes := by rfl

def next_frontier19 : Digest := ![19381883, 1308966873, 251977766, 474343397, 2069732268, 1863820229, 152153379, 665567443]
def next_frontier19Bytes : List Byte := [123, 190, 39, 1, 217, 63, 5, 78, 38, 224, 4, 15, 229, 231, 69, 28, 172, 155, 93, 123, 197, 163, 23, 111, 35, 173, 17, 9, 211, 192, 171, 39]
theorem next_frontier19_bytes : PublicFieldBlockCodec.encodeDigest next_frontier19 = next_frontier19Bytes := by rfl

def next_frontier : Frontier := ![next_frontier0, next_frontier1, next_frontier2, next_frontier3, next_frontier4, next_frontier5, next_frontier6, next_frontier7, next_frontier8, next_frontier9, next_frontier10, next_frontier11, next_frontier12, next_frontier13, next_frontier14, next_frontier15, next_frontier16, next_frontier17, next_frontier18, next_frontier19]

def next_frontierBytes : List Byte := next_frontier0Bytes ++ next_frontier1Bytes ++ next_frontier2Bytes ++ next_frontier3Bytes ++ next_frontier4Bytes ++ next_frontier5Bytes ++ next_frontier6Bytes ++ next_frontier7Bytes ++ next_frontier8Bytes ++ next_frontier9Bytes ++ next_frontier10Bytes ++ next_frontier11Bytes ++ next_frontier12Bytes ++ next_frontier13Bytes ++ next_frontier14Bytes ++ next_frontier15Bytes ++ next_frontier16Bytes ++ next_frontier17Bytes ++ next_frontier18Bytes ++ next_frontier19Bytes

theorem next_frontier_bytes : PublicFieldBlockCodec.encodeFrontier next_frontier = next_frontierBytes := by
  have hs : List.ofFn next_frontier = [next_frontier0, next_frontier1, next_frontier2, next_frontier3, next_frontier4, next_frontier5, next_frontier6, next_frontier7, next_frontier8, next_frontier9, next_frontier10, next_frontier11, next_frontier12, next_frontier13, next_frontier14, next_frontier15, next_frontier16, next_frontier17, next_frontier18, next_frontier19] := by rfl
  change (List.ofFn next_frontier).flatMap PublicFieldBlockCodec.encodeDigest = _
  rw [hs]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, next_frontier0_bytes, next_frontier1_bytes, next_frontier2_bytes, next_frontier3_bytes, next_frontier4_bytes, next_frontier5_bytes, next_frontier6_bytes, next_frontier7_bytes, next_frontier8_bytes, next_frontier9_bytes, next_frontier10_bytes, next_frontier11_bytes, next_frontier12_bytes, next_frontier13_bytes, next_frontier14_bytes, next_frontier15_bytes, next_frontier16_bytes, next_frontier17_bytes, next_frontier18_bytes, next_frontier19_bytes, next_frontierBytes, List.append_assoc]

def asset : M31 := 77
def assetBytes : List Byte := [77, 0, 0, 0]
theorem asset_bytes : ExactLeafFieldCodec.encodeM31 asset = assetBytes := by rfl

def pairIndex : PublicIndexCodec.Index := 1
def indexBytes : List Byte := [1, 0, 0, 0, 0, 0, 0, 0]
theorem index_bytes : PublicIndexListCodec.encode pairIndex = indexBytes := by rfl

def pool : Bytes32 := ⟨[111, 103, 154, 43, 213, 207, 171, 0, 120, 58, 108, 164, 148, 172, 232, 101, 140, 5, 73, 122, 157, 74, 140, 204, 177, 130, 24, 145, 137, 12, 52, 83], by decide⟩

def deployment_domain : Bytes32 := ⟨[5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], by decide⟩

def common : Common :=
  { anchor := anchor, nullifier := nullifier, assetId := asset, change := change,
    nextPairIndex := pairIndex, snapshotFrontier := snapshot_frontier,
    nextRoot := next_root, nextFrontier := next_frontier, pool := pool,
    deploymentDomain := deployment_domain, destination := none }

def expectedWire : Wire := .transfer common recipient
def expectedPublic : R0P.Public M31 := toPublic expectedWire

def recordedPrefix : List Byte := [0] ++ anchorBytes ++ nullifierBytes ++ assetBytes ++ [1] ++ recipientBytes ++ changeBytes ++ [0] ++ indexBytes ++ snapshot_frontierBytes ++ next_rootBytes ++ next_frontierBytes ++ pool.val ++ deployment_domain.val

def recordedPublicBytes : List Byte := recordedPrefix ++ [0]

theorem encoded_recorded : encode expectedWire = recordedPublicBytes := by
  simp only [expectedWire, encode, header, afterBytes, bindingBytes, common,
    encodeBytes32, encodeDestination, anchor_bytes, nullifier_bytes, change_bytes, recipient_bytes, asset_bytes, snapshot_frontier_bytes, next_root_bytes, next_frontier_bytes, index_bytes]
  simp only [recordedPublicBytes, recordedPrefix, List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]

theorem canonical : PublicOptionShape.canonical expectedPublic := by
  simp [expectedPublic, expectedWire, toPublic, common, PublicOptionShape.canonical,
    PublicOptionShape.bindingLengths, pool, deployment_domain]

theorem accepted : parsePublic recordedPublicBytes = some expectedPublic := by
  rw [← encoded_recorded]
  exact SemanticPublicWireRoundTrip.parsePublic_encode expectedWire canonical

theorem binding : expectedPublic.pool = pool.val ∧
    expectedPublic.deploymentDomain = deployment_domain.val ∧
    expectedPublic.destination = none := ⟨rfl, rfl, rfl⟩

#print axioms accepted
#print axioms binding
end transfer

namespace withdrawal

def anchor : Digest := ![1798985423, 3479579, 2105703727, 1821723372, 669006785, 1924608551, 289234970, 111402622]
def anchorBytes : List Byte := [207, 86, 58, 107, 27, 24, 53, 0, 47, 125, 130, 125, 236, 74, 149, 108, 193, 59, 224, 39, 39, 50, 183, 114, 26, 96, 61, 17, 126, 222, 163, 6]
theorem anchor_bytes : PublicFieldBlockCodec.encodeDigest anchor = anchorBytes := by rfl

def nullifier : Digest := ![394329219, 1965157892, 1959318098, 1057485145, 210122221, 1412785554, 1744307698, 419515202]
def nullifierBytes : List Byte := [131, 252, 128, 23, 4, 238, 33, 117, 82, 210, 200, 116, 89, 241, 7, 63, 237, 53, 134, 12, 146, 101, 53, 84, 242, 5, 248, 103, 66, 75, 1, 25]
theorem nullifier_bytes : PublicFieldBlockCodec.encodeDigest nullifier = nullifierBytes := by rfl

def change : Digest := ![1691233047, 388579818, 536161157, 1948669368, 1687885813, 1875589517, 1848474047, 1301575506]
def changeBytes : List Byte := [23, 43, 206, 100, 234, 65, 41, 23, 133, 43, 245, 31, 184, 85, 38, 116, 245, 23, 155, 100, 141, 57, 203, 111, 191, 121, 45, 110, 82, 119, 148, 77]
theorem change_bytes : PublicFieldBlockCodec.encodeDigest change = changeBytes := by rfl

def next_root : Digest := ![1547838250, 1087165413, 1071849265, 1179208442, 1560389045, 1740161119, 1896695132, 1488433837]
def next_rootBytes : List Byte := [42, 35, 66, 92, 229, 211, 204, 64, 49, 31, 227, 63, 250, 74, 73, 70, 181, 165, 1, 93, 95, 192, 184, 103, 92, 69, 13, 113, 173, 178, 183, 88]
theorem next_root_bytes : PublicFieldBlockCodec.encodeDigest next_root = next_rootBytes := by rfl

def snapshot_frontier0 : Digest := ![1331550070, 1272281349, 494667092, 2039379733, 1585955760, 751563812, 210022647, 350208877]
def snapshot_frontier0Bytes : List Byte := [118, 215, 93, 79, 5, 121, 213, 75, 84, 5, 124, 29, 21, 119, 142, 121, 176, 195, 135, 94, 36, 244, 203, 44, 247, 176, 132, 12, 109, 195, 223, 20]
theorem snapshot_frontier0_bytes : PublicFieldBlockCodec.encodeDigest snapshot_frontier0 = snapshot_frontier0Bytes := by rfl

def snapshot_frontier1 : Digest := ![141619947, 1448060902, 524379093, 1944458907, 1832113773, 579270723, 752346270, 1038346536]
def snapshot_frontier1Bytes : List Byte := [235, 242, 112, 8, 230, 167, 79, 86, 213, 99, 65, 31, 155, 22, 230, 115, 109, 214, 51, 109, 67, 248, 134, 34, 158, 228, 215, 44, 40, 233, 227, 61]
theorem snapshot_frontier1_bytes : PublicFieldBlockCodec.encodeDigest snapshot_frontier1 = snapshot_frontier1Bytes := by rfl

def snapshot_frontier2 : Digest := ![1119858538, 128294437, 939091034, 659145897, 1933666768, 903679201, 1182639487, 1398246146]
def snapshot_frontier2Bytes : List Byte := [106, 175, 191, 66, 37, 158, 165, 7, 90, 100, 249, 55, 169, 196, 73, 39, 208, 105, 65, 115, 225, 12, 221, 53, 127, 165, 125, 70, 2, 139, 87, 83]
theorem snapshot_frontier2_bytes : PublicFieldBlockCodec.encodeDigest snapshot_frontier2 = snapshot_frontier2Bytes := by rfl

def snapshot_frontier3 : Digest := ![1057897051, 1132946363, 794377079, 1971564389, 1255722275, 926653737, 2031728153, 2024887573]
def snapshot_frontier3Bytes : List Byte := [91, 58, 14, 63, 187, 99, 135, 67, 119, 59, 89, 47, 101, 175, 131, 117, 35, 205, 216, 74, 41, 157, 59, 55, 25, 182, 25, 121, 21, 85, 177, 120]
theorem snapshot_frontier3_bytes : PublicFieldBlockCodec.encodeDigest snapshot_frontier3 = snapshot_frontier3Bytes := by rfl

def snapshot_frontier4 : Digest := ![1410054462, 673771449, 940847521, 274330358, 1719505495, 1690439941, 203201419, 1855504616]
def snapshot_frontier4Bytes : List Byte := [62, 185, 11, 84, 185, 239, 40, 40, 161, 49, 20, 56, 246, 242, 89, 16, 87, 146, 125, 102, 5, 17, 194, 100, 139, 155, 28, 12, 232, 192, 152, 110]
theorem snapshot_frontier4_bytes : PublicFieldBlockCodec.encodeDigest snapshot_frontier4 = snapshot_frontier4Bytes := by rfl

def snapshot_frontier5 : Digest := ![1442759752, 1540325866, 188964047, 101815282, 1883549730, 1774537487, 1306717763, 561084592]
def snapshot_frontier5Bytes : List Byte := [72, 196, 254, 85, 234, 129, 207, 91, 207, 92, 67, 11, 242, 147, 17, 6, 34, 176, 68, 112, 15, 75, 197, 105, 67, 238, 226, 77, 176, 120, 113, 33]
theorem snapshot_frontier5_bytes : PublicFieldBlockCodec.encodeDigest snapshot_frontier5 = snapshot_frontier5Bytes := by rfl

def snapshot_frontier6 : Digest := ![244193611, 984304317, 1467689208, 2063463197, 1766003332, 1300835127, 1578947755, 745931587]
def snapshot_frontier6Bytes : List Byte := [75, 25, 142, 14, 189, 74, 171, 58, 248, 40, 123, 87, 29, 243, 253, 122, 132, 18, 67, 105, 55, 43, 137, 77, 171, 212, 28, 94, 67, 3, 118, 44]
theorem snapshot_frontier6_bytes : PublicFieldBlockCodec.encodeDigest snapshot_frontier6 = snapshot_frontier6Bytes := by rfl

def snapshot_frontier7 : Digest := ![673192756, 38070812, 1453532835, 1340577407, 368420458, 1834405704, 270061815, 711700631]
def snapshot_frontier7Bytes : List Byte := [52, 27, 32, 40, 28, 234, 68, 2, 163, 38, 163, 86, 127, 150, 231, 79, 106, 166, 245, 21, 72, 207, 86, 109, 247, 208, 24, 16, 151, 176, 107, 42]
theorem snapshot_frontier7_bytes : PublicFieldBlockCodec.encodeDigest snapshot_frontier7 = snapshot_frontier7Bytes := by rfl

def snapshot_frontier8 : Digest := ![27092219, 1272373356, 998194489, 1458413288, 887470405, 1204987730, 864453460, 553704718]
def snapshot_frontier8Bytes : List Byte := [251, 100, 157, 1, 108, 224, 214, 75, 57, 61, 127, 59, 232, 158, 237, 86, 69, 185, 229, 52, 82, 167, 210, 71, 84, 131, 134, 51, 14, 221, 0, 33]
theorem snapshot_frontier8_bytes : PublicFieldBlockCodec.encodeDigest snapshot_frontier8 = snapshot_frontier8Bytes := by rfl

def snapshot_frontier9 : Digest := ![1972918328, 1234090299, 977162835, 1704494754, 1617603773, 1819200880, 906453206, 1653526885]
def snapshot_frontier9Bytes : List Byte := [56, 88, 152, 117, 59, 185, 142, 73, 83, 82, 62, 58, 162, 134, 152, 101, 189, 172, 106, 96, 112, 205, 110, 108, 214, 96, 7, 54, 101, 209, 142, 98]
theorem snapshot_frontier9_bytes : PublicFieldBlockCodec.encodeDigest snapshot_frontier9 = snapshot_frontier9Bytes := by rfl

def snapshot_frontier10 : Digest := ![418360492, 472096212, 871749117, 98906847, 2026788776, 1504737042, 407274798, 1800828893]
def snapshot_frontier10Bytes : List Byte := [172, 172, 239, 24, 212, 157, 35, 28, 253, 213, 245, 51, 223, 50, 229, 5, 168, 87, 206, 120, 18, 119, 176, 89, 46, 133, 70, 24, 221, 119, 86, 107]
theorem snapshot_frontier10_bytes : PublicFieldBlockCodec.encodeDigest snapshot_frontier10 = snapshot_frontier10Bytes := by rfl

def snapshot_frontier11 : Digest := ![986339640, 660349625, 1012157959, 454024326, 987656904, 622864739, 1150440730, 1280042062]
def snapshot_frontier11Bytes : List Byte := [56, 89, 202, 58, 185, 34, 92, 39, 7, 78, 84, 60, 134, 220, 15, 27, 200, 114, 222, 58, 99, 41, 32, 37, 26, 85, 146, 68, 78, 228, 75, 76]
theorem snapshot_frontier11_bytes : PublicFieldBlockCodec.encodeDigest snapshot_frontier11 = snapshot_frontier11Bytes := by rfl

def snapshot_frontier12 : Digest := ![2118470693, 1706590589, 2128512933, 167263577, 409542414, 1323179656, 1880070613, 2053396184]
def snapshot_frontier12Bytes : List Byte := [37, 76, 69, 126, 125, 129, 184, 101, 165, 135, 222, 126, 89, 61, 248, 9, 14, 31, 105, 24, 136, 30, 222, 78, 213, 153, 15, 112, 216, 86, 100, 122]
theorem snapshot_frontier12_bytes : PublicFieldBlockCodec.encodeDigest snapshot_frontier12 = snapshot_frontier12Bytes := by rfl

def snapshot_frontier13 : Digest := ![260546973, 1375125357, 1584234519, 1097072342, 1685367984, 1070989054, 2113798037, 958210542]
def snapshot_frontier13Bytes : List Byte := [157, 161, 135, 15, 109, 191, 246, 81, 23, 128, 109, 94, 214, 254, 99, 65, 176, 172, 116, 100, 254, 254, 213, 63, 149, 255, 253, 125, 238, 33, 29, 57]
theorem snapshot_frontier13_bytes : PublicFieldBlockCodec.encodeDigest snapshot_frontier13 = snapshot_frontier13Bytes := by rfl

def snapshot_frontier14 : Digest := ![1239966481, 992485427, 1397515674, 466658549, 2071909237, 712995354, 2047452742, 1680224983]
def snapshot_frontier14Bytes : List Byte := [17, 99, 232, 73, 51, 32, 40, 59, 154, 101, 76, 83, 245, 164, 208, 27, 117, 211, 126, 123, 26, 114, 127, 42, 70, 166, 9, 122, 215, 50, 38, 100]
theorem snapshot_frontier14_bytes : PublicFieldBlockCodec.encodeDigest snapshot_frontier14 = snapshot_frontier14Bytes := by rfl

def snapshot_frontier15 : Digest := ![1796237568, 1862343136, 1954463912, 1190686266, 364700025, 46960257, 671215600, 1214723477]
def snapshot_frontier15Bytes : List Byte := [0, 105, 16, 107, 224, 25, 1, 111, 168, 192, 126, 116, 58, 110, 248, 70, 121, 225, 188, 21, 129, 142, 204, 2, 240, 239, 1, 40, 149, 53, 103, 72]
theorem snapshot_frontier15_bytes : PublicFieldBlockCodec.encodeDigest snapshot_frontier15 = snapshot_frontier15Bytes := by rfl

def snapshot_frontier16 : Digest := ![1127845264, 662862400, 84021756, 995080286, 1419670571, 1966281459, 837284626, 2083375353]
def snapshot_frontier16Bytes : List Byte := [144, 141, 57, 67, 64, 122, 130, 39, 252, 17, 2, 5, 94, 184, 79, 59, 43, 116, 158, 84, 243, 18, 51, 117, 18, 243, 231, 49, 249, 200, 45, 124]
theorem snapshot_frontier16_bytes : PublicFieldBlockCodec.encodeDigest snapshot_frontier16 = snapshot_frontier16Bytes := by rfl

def snapshot_frontier17 : Digest := ![1321679286, 782621548, 1415820264, 74436574, 776350425, 323154748, 429051705, 1299980413]
def snapshot_frontier17Bytes : List Byte := [182, 57, 199, 78, 108, 219, 165, 46, 232, 179, 99, 84, 222, 207, 111, 4, 217, 42, 70, 46, 60, 243, 66, 19, 57, 207, 146, 25, 125, 32, 124, 77]
theorem snapshot_frontier17_bytes : PublicFieldBlockCodec.encodeDigest snapshot_frontier17 = snapshot_frontier17Bytes := by rfl

def snapshot_frontier18 : Digest := ![1519171444, 1235587172, 1671492368, 1449613582, 547369941, 1621086153, 266860322, 450526803]
def snapshot_frontier18Bytes : List Byte := [116, 183, 140, 90, 100, 144, 165, 73, 16, 243, 160, 99, 14, 89, 103, 86, 213, 51, 160, 32, 201, 207, 159, 96, 34, 247, 231, 15, 83, 126, 218, 26]
theorem snapshot_frontier18_bytes : PublicFieldBlockCodec.encodeDigest snapshot_frontier18 = snapshot_frontier18Bytes := by rfl

def snapshot_frontier19 : Digest := ![19381883, 1308966873, 251977766, 474343397, 2069732268, 1863820229, 152153379, 665567443]
def snapshot_frontier19Bytes : List Byte := [123, 190, 39, 1, 217, 63, 5, 78, 38, 224, 4, 15, 229, 231, 69, 28, 172, 155, 93, 123, 197, 163, 23, 111, 35, 173, 17, 9, 211, 192, 171, 39]
theorem snapshot_frontier19_bytes : PublicFieldBlockCodec.encodeDigest snapshot_frontier19 = snapshot_frontier19Bytes := by rfl

def snapshot_frontier : Frontier := ![snapshot_frontier0, snapshot_frontier1, snapshot_frontier2, snapshot_frontier3, snapshot_frontier4, snapshot_frontier5, snapshot_frontier6, snapshot_frontier7, snapshot_frontier8, snapshot_frontier9, snapshot_frontier10, snapshot_frontier11, snapshot_frontier12, snapshot_frontier13, snapshot_frontier14, snapshot_frontier15, snapshot_frontier16, snapshot_frontier17, snapshot_frontier18, snapshot_frontier19]

def snapshot_frontierBytes : List Byte := snapshot_frontier0Bytes ++ snapshot_frontier1Bytes ++ snapshot_frontier2Bytes ++ snapshot_frontier3Bytes ++ snapshot_frontier4Bytes ++ snapshot_frontier5Bytes ++ snapshot_frontier6Bytes ++ snapshot_frontier7Bytes ++ snapshot_frontier8Bytes ++ snapshot_frontier9Bytes ++ snapshot_frontier10Bytes ++ snapshot_frontier11Bytes ++ snapshot_frontier12Bytes ++ snapshot_frontier13Bytes ++ snapshot_frontier14Bytes ++ snapshot_frontier15Bytes ++ snapshot_frontier16Bytes ++ snapshot_frontier17Bytes ++ snapshot_frontier18Bytes ++ snapshot_frontier19Bytes

theorem snapshot_frontier_bytes : PublicFieldBlockCodec.encodeFrontier snapshot_frontier = snapshot_frontierBytes := by
  have hs : List.ofFn snapshot_frontier = [snapshot_frontier0, snapshot_frontier1, snapshot_frontier2, snapshot_frontier3, snapshot_frontier4, snapshot_frontier5, snapshot_frontier6, snapshot_frontier7, snapshot_frontier8, snapshot_frontier9, snapshot_frontier10, snapshot_frontier11, snapshot_frontier12, snapshot_frontier13, snapshot_frontier14, snapshot_frontier15, snapshot_frontier16, snapshot_frontier17, snapshot_frontier18, snapshot_frontier19] := by rfl
  change (List.ofFn snapshot_frontier).flatMap PublicFieldBlockCodec.encodeDigest = _
  rw [hs]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, snapshot_frontier0_bytes, snapshot_frontier1_bytes, snapshot_frontier2_bytes, snapshot_frontier3_bytes, snapshot_frontier4_bytes, snapshot_frontier5_bytes, snapshot_frontier6_bytes, snapshot_frontier7_bytes, snapshot_frontier8_bytes, snapshot_frontier9_bytes, snapshot_frontier10_bytes, snapshot_frontier11_bytes, snapshot_frontier12_bytes, snapshot_frontier13_bytes, snapshot_frontier14_bytes, snapshot_frontier15_bytes, snapshot_frontier16_bytes, snapshot_frontier17_bytes, snapshot_frontier18_bytes, snapshot_frontier19_bytes, snapshot_frontierBytes, List.append_assoc]

def next_frontier0 : Digest := ![1438900896, 782233260, 1544844157, 891350894, 986827501, 300047813, 266092546, 1155026732]
def next_frontier0Bytes : List Byte := [160, 226, 195, 85, 172, 238, 159, 46, 125, 115, 20, 92, 110, 239, 32, 53, 237, 202, 209, 58, 197, 93, 226, 17, 2, 64, 220, 15, 44, 79, 216, 68]
theorem next_frontier0_bytes : PublicFieldBlockCodec.encodeDigest next_frontier0 = next_frontier0Bytes := by rfl

def next_frontier1 : Digest := ![885349001, 1340093885, 287880814, 3801439, 1692844261, 24955605, 2129200334, 1847940823]
def next_frontier1Bytes : List Byte := [137, 90, 197, 52, 189, 53, 224, 79, 110, 182, 40, 17, 95, 1, 58, 0, 229, 192, 230, 100, 213, 202, 124, 1, 206, 4, 233, 126, 215, 86, 37, 110]
theorem next_frontier1_bytes : PublicFieldBlockCodec.encodeDigest next_frontier1 = next_frontier1Bytes := by rfl

def next_frontier2 : Digest := ![1119858538, 128294437, 939091034, 659145897, 1933666768, 903679201, 1182639487, 1398246146]
def next_frontier2Bytes : List Byte := [106, 175, 191, 66, 37, 158, 165, 7, 90, 100, 249, 55, 169, 196, 73, 39, 208, 105, 65, 115, 225, 12, 221, 53, 127, 165, 125, 70, 2, 139, 87, 83]
theorem next_frontier2_bytes : PublicFieldBlockCodec.encodeDigest next_frontier2 = next_frontier2Bytes := by rfl

def next_frontier3 : Digest := ![1057897051, 1132946363, 794377079, 1971564389, 1255722275, 926653737, 2031728153, 2024887573]
def next_frontier3Bytes : List Byte := [91, 58, 14, 63, 187, 99, 135, 67, 119, 59, 89, 47, 101, 175, 131, 117, 35, 205, 216, 74, 41, 157, 59, 55, 25, 182, 25, 121, 21, 85, 177, 120]
theorem next_frontier3_bytes : PublicFieldBlockCodec.encodeDigest next_frontier3 = next_frontier3Bytes := by rfl

def next_frontier4 : Digest := ![1410054462, 673771449, 940847521, 274330358, 1719505495, 1690439941, 203201419, 1855504616]
def next_frontier4Bytes : List Byte := [62, 185, 11, 84, 185, 239, 40, 40, 161, 49, 20, 56, 246, 242, 89, 16, 87, 146, 125, 102, 5, 17, 194, 100, 139, 155, 28, 12, 232, 192, 152, 110]
theorem next_frontier4_bytes : PublicFieldBlockCodec.encodeDigest next_frontier4 = next_frontier4Bytes := by rfl

def next_frontier5 : Digest := ![1442759752, 1540325866, 188964047, 101815282, 1883549730, 1774537487, 1306717763, 561084592]
def next_frontier5Bytes : List Byte := [72, 196, 254, 85, 234, 129, 207, 91, 207, 92, 67, 11, 242, 147, 17, 6, 34, 176, 68, 112, 15, 75, 197, 105, 67, 238, 226, 77, 176, 120, 113, 33]
theorem next_frontier5_bytes : PublicFieldBlockCodec.encodeDigest next_frontier5 = next_frontier5Bytes := by rfl

def next_frontier6 : Digest := ![244193611, 984304317, 1467689208, 2063463197, 1766003332, 1300835127, 1578947755, 745931587]
def next_frontier6Bytes : List Byte := [75, 25, 142, 14, 189, 74, 171, 58, 248, 40, 123, 87, 29, 243, 253, 122, 132, 18, 67, 105, 55, 43, 137, 77, 171, 212, 28, 94, 67, 3, 118, 44]
theorem next_frontier6_bytes : PublicFieldBlockCodec.encodeDigest next_frontier6 = next_frontier6Bytes := by rfl

def next_frontier7 : Digest := ![673192756, 38070812, 1453532835, 1340577407, 368420458, 1834405704, 270061815, 711700631]
def next_frontier7Bytes : List Byte := [52, 27, 32, 40, 28, 234, 68, 2, 163, 38, 163, 86, 127, 150, 231, 79, 106, 166, 245, 21, 72, 207, 86, 109, 247, 208, 24, 16, 151, 176, 107, 42]
theorem next_frontier7_bytes : PublicFieldBlockCodec.encodeDigest next_frontier7 = next_frontier7Bytes := by rfl

def next_frontier8 : Digest := ![27092219, 1272373356, 998194489, 1458413288, 887470405, 1204987730, 864453460, 553704718]
def next_frontier8Bytes : List Byte := [251, 100, 157, 1, 108, 224, 214, 75, 57, 61, 127, 59, 232, 158, 237, 86, 69, 185, 229, 52, 82, 167, 210, 71, 84, 131, 134, 51, 14, 221, 0, 33]
theorem next_frontier8_bytes : PublicFieldBlockCodec.encodeDigest next_frontier8 = next_frontier8Bytes := by rfl

def next_frontier9 : Digest := ![1972918328, 1234090299, 977162835, 1704494754, 1617603773, 1819200880, 906453206, 1653526885]
def next_frontier9Bytes : List Byte := [56, 88, 152, 117, 59, 185, 142, 73, 83, 82, 62, 58, 162, 134, 152, 101, 189, 172, 106, 96, 112, 205, 110, 108, 214, 96, 7, 54, 101, 209, 142, 98]
theorem next_frontier9_bytes : PublicFieldBlockCodec.encodeDigest next_frontier9 = next_frontier9Bytes := by rfl

def next_frontier10 : Digest := ![418360492, 472096212, 871749117, 98906847, 2026788776, 1504737042, 407274798, 1800828893]
def next_frontier10Bytes : List Byte := [172, 172, 239, 24, 212, 157, 35, 28, 253, 213, 245, 51, 223, 50, 229, 5, 168, 87, 206, 120, 18, 119, 176, 89, 46, 133, 70, 24, 221, 119, 86, 107]
theorem next_frontier10_bytes : PublicFieldBlockCodec.encodeDigest next_frontier10 = next_frontier10Bytes := by rfl

def next_frontier11 : Digest := ![986339640, 660349625, 1012157959, 454024326, 987656904, 622864739, 1150440730, 1280042062]
def next_frontier11Bytes : List Byte := [56, 89, 202, 58, 185, 34, 92, 39, 7, 78, 84, 60, 134, 220, 15, 27, 200, 114, 222, 58, 99, 41, 32, 37, 26, 85, 146, 68, 78, 228, 75, 76]
theorem next_frontier11_bytes : PublicFieldBlockCodec.encodeDigest next_frontier11 = next_frontier11Bytes := by rfl

def next_frontier12 : Digest := ![2118470693, 1706590589, 2128512933, 167263577, 409542414, 1323179656, 1880070613, 2053396184]
def next_frontier12Bytes : List Byte := [37, 76, 69, 126, 125, 129, 184, 101, 165, 135, 222, 126, 89, 61, 248, 9, 14, 31, 105, 24, 136, 30, 222, 78, 213, 153, 15, 112, 216, 86, 100, 122]
theorem next_frontier12_bytes : PublicFieldBlockCodec.encodeDigest next_frontier12 = next_frontier12Bytes := by rfl

def next_frontier13 : Digest := ![260546973, 1375125357, 1584234519, 1097072342, 1685367984, 1070989054, 2113798037, 958210542]
def next_frontier13Bytes : List Byte := [157, 161, 135, 15, 109, 191, 246, 81, 23, 128, 109, 94, 214, 254, 99, 65, 176, 172, 116, 100, 254, 254, 213, 63, 149, 255, 253, 125, 238, 33, 29, 57]
theorem next_frontier13_bytes : PublicFieldBlockCodec.encodeDigest next_frontier13 = next_frontier13Bytes := by rfl

def next_frontier14 : Digest := ![1239966481, 992485427, 1397515674, 466658549, 2071909237, 712995354, 2047452742, 1680224983]
def next_frontier14Bytes : List Byte := [17, 99, 232, 73, 51, 32, 40, 59, 154, 101, 76, 83, 245, 164, 208, 27, 117, 211, 126, 123, 26, 114, 127, 42, 70, 166, 9, 122, 215, 50, 38, 100]
theorem next_frontier14_bytes : PublicFieldBlockCodec.encodeDigest next_frontier14 = next_frontier14Bytes := by rfl

def next_frontier15 : Digest := ![1796237568, 1862343136, 1954463912, 1190686266, 364700025, 46960257, 671215600, 1214723477]
def next_frontier15Bytes : List Byte := [0, 105, 16, 107, 224, 25, 1, 111, 168, 192, 126, 116, 58, 110, 248, 70, 121, 225, 188, 21, 129, 142, 204, 2, 240, 239, 1, 40, 149, 53, 103, 72]
theorem next_frontier15_bytes : PublicFieldBlockCodec.encodeDigest next_frontier15 = next_frontier15Bytes := by rfl

def next_frontier16 : Digest := ![1127845264, 662862400, 84021756, 995080286, 1419670571, 1966281459, 837284626, 2083375353]
def next_frontier16Bytes : List Byte := [144, 141, 57, 67, 64, 122, 130, 39, 252, 17, 2, 5, 94, 184, 79, 59, 43, 116, 158, 84, 243, 18, 51, 117, 18, 243, 231, 49, 249, 200, 45, 124]
theorem next_frontier16_bytes : PublicFieldBlockCodec.encodeDigest next_frontier16 = next_frontier16Bytes := by rfl

def next_frontier17 : Digest := ![1321679286, 782621548, 1415820264, 74436574, 776350425, 323154748, 429051705, 1299980413]
def next_frontier17Bytes : List Byte := [182, 57, 199, 78, 108, 219, 165, 46, 232, 179, 99, 84, 222, 207, 111, 4, 217, 42, 70, 46, 60, 243, 66, 19, 57, 207, 146, 25, 125, 32, 124, 77]
theorem next_frontier17_bytes : PublicFieldBlockCodec.encodeDigest next_frontier17 = next_frontier17Bytes := by rfl

def next_frontier18 : Digest := ![1519171444, 1235587172, 1671492368, 1449613582, 547369941, 1621086153, 266860322, 450526803]
def next_frontier18Bytes : List Byte := [116, 183, 140, 90, 100, 144, 165, 73, 16, 243, 160, 99, 14, 89, 103, 86, 213, 51, 160, 32, 201, 207, 159, 96, 34, 247, 231, 15, 83, 126, 218, 26]
theorem next_frontier18_bytes : PublicFieldBlockCodec.encodeDigest next_frontier18 = next_frontier18Bytes := by rfl

def next_frontier19 : Digest := ![19381883, 1308966873, 251977766, 474343397, 2069732268, 1863820229, 152153379, 665567443]
def next_frontier19Bytes : List Byte := [123, 190, 39, 1, 217, 63, 5, 78, 38, 224, 4, 15, 229, 231, 69, 28, 172, 155, 93, 123, 197, 163, 23, 111, 35, 173, 17, 9, 211, 192, 171, 39]
theorem next_frontier19_bytes : PublicFieldBlockCodec.encodeDigest next_frontier19 = next_frontier19Bytes := by rfl

def next_frontier : Frontier := ![next_frontier0, next_frontier1, next_frontier2, next_frontier3, next_frontier4, next_frontier5, next_frontier6, next_frontier7, next_frontier8, next_frontier9, next_frontier10, next_frontier11, next_frontier12, next_frontier13, next_frontier14, next_frontier15, next_frontier16, next_frontier17, next_frontier18, next_frontier19]

def next_frontierBytes : List Byte := next_frontier0Bytes ++ next_frontier1Bytes ++ next_frontier2Bytes ++ next_frontier3Bytes ++ next_frontier4Bytes ++ next_frontier5Bytes ++ next_frontier6Bytes ++ next_frontier7Bytes ++ next_frontier8Bytes ++ next_frontier9Bytes ++ next_frontier10Bytes ++ next_frontier11Bytes ++ next_frontier12Bytes ++ next_frontier13Bytes ++ next_frontier14Bytes ++ next_frontier15Bytes ++ next_frontier16Bytes ++ next_frontier17Bytes ++ next_frontier18Bytes ++ next_frontier19Bytes

theorem next_frontier_bytes : PublicFieldBlockCodec.encodeFrontier next_frontier = next_frontierBytes := by
  have hs : List.ofFn next_frontier = [next_frontier0, next_frontier1, next_frontier2, next_frontier3, next_frontier4, next_frontier5, next_frontier6, next_frontier7, next_frontier8, next_frontier9, next_frontier10, next_frontier11, next_frontier12, next_frontier13, next_frontier14, next_frontier15, next_frontier16, next_frontier17, next_frontier18, next_frontier19] := by rfl
  change (List.ofFn next_frontier).flatMap PublicFieldBlockCodec.encodeDigest = _
  rw [hs]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, next_frontier0_bytes, next_frontier1_bytes, next_frontier2_bytes, next_frontier3_bytes, next_frontier4_bytes, next_frontier5_bytes, next_frontier6_bytes, next_frontier7_bytes, next_frontier8_bytes, next_frontier9_bytes, next_frontier10_bytes, next_frontier11_bytes, next_frontier12_bytes, next_frontier13_bytes, next_frontier14_bytes, next_frontier15_bytes, next_frontier16_bytes, next_frontier17_bytes, next_frontier18_bytes, next_frontier19_bytes, next_frontierBytes, List.append_assoc]

def asset : M31 := 77
def assetBytes : List Byte := [77, 0, 0, 0]
theorem asset_bytes : ExactLeafFieldCodec.encodeM31 asset = assetBytes := by rfl

def amount : M31 := 250
def amountBytes : List Byte := [250, 0, 0, 0]
theorem amount_bytes : ExactLeafFieldCodec.encodeM31 amount = amountBytes := by rfl

def pairIndex : PublicIndexCodec.Index := 1
def indexBytes : List Byte := [1, 0, 0, 0, 0, 0, 0, 0]
theorem index_bytes : PublicIndexListCodec.encode pairIndex = indexBytes := by rfl

def pool : Bytes32 := ⟨[111, 103, 154, 43, 213, 207, 171, 0, 120, 58, 108, 164, 148, 172, 232, 101, 140, 5, 73, 122, 157, 74, 140, 204, 177, 130, 24, 145, 137, 12, 52, 83], by decide⟩

def deployment_domain : Bytes32 := ⟨[5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], by decide⟩

def destination : Bytes32 := ⟨[184, 186, 90, 239, 242, 33, 221, 91, 64, 211, 170, 96, 78, 48, 51, 236, 192, 142, 77, 82, 172, 38, 243, 48, 79, 193, 50, 215, 14, 245, 192, 168], by decide⟩

def common : Common :=
  { anchor := anchor, nullifier := nullifier, assetId := asset, change := change,
    nextPairIndex := pairIndex, snapshotFrontier := snapshot_frontier,
    nextRoot := next_root, nextFrontier := next_frontier, pool := pool,
    deploymentDomain := deployment_domain, destination := some destination }

def expectedWire : Wire := .withdrawal common amount
def expectedPublic : R0P.Public M31 := toPublic expectedWire

def recordedPrefix : List Byte := [1] ++ anchorBytes ++ nullifierBytes ++ assetBytes ++ [0] ++ changeBytes ++ [1] ++ amountBytes ++ indexBytes ++ snapshot_frontierBytes ++ next_rootBytes ++ next_frontierBytes ++ pool.val ++ deployment_domain.val

def recordedPublicBytes : List Byte := recordedPrefix ++ (1 :: destination.val)

theorem encoded_recorded : encode expectedWire = recordedPublicBytes := by
  simp only [expectedWire, encode, header, afterBytes, bindingBytes, common,
    encodeBytes32, encodeDestination, anchor_bytes, nullifier_bytes, change_bytes, asset_bytes, amount_bytes, snapshot_frontier_bytes, next_root_bytes, next_frontier_bytes, index_bytes]
  simp only [recordedPublicBytes, recordedPrefix, List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]

theorem canonical : PublicOptionShape.canonical expectedPublic := by
  simp [expectedPublic, expectedWire, toPublic, common, PublicOptionShape.canonical,
    PublicOptionShape.bindingLengths, amount, pool, deployment_domain, destination]
  change (250 : ZMod 2147483647) ≠ 0
  decide

theorem accepted : parsePublic recordedPublicBytes = some expectedPublic := by
  rw [← encoded_recorded]
  exact SemanticPublicWireRoundTrip.parsePublic_encode expectedWire canonical

theorem binding : expectedPublic.pool = pool.val ∧
    expectedPublic.deploymentDomain = deployment_domain.val ∧
    expectedPublic.destination = some destination.val := ⟨rfl, rfl, rfl⟩

#print axioms accepted
#print axioms binding
end withdrawal

end AspisR1.BindRecordedGates
