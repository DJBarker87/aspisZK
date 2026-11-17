import AspisPinnedSecondGeometry12
import AspisPinnedQueryDecode
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
open AspisCircleGroupOrder
theorem CirclePower535 : (g^(535:Nat)).val = (1426415563,15727219) := by
  exact circle_power_odd 534 542553737 457499144 1426415563 15727219 CirclePower534 (by norm_num) (by norm_num)
theorem CirclePower1070 : (g^(1070:Nat)).val = (1350491352,1077238057) := by
  exact circle_power_even 535 1426415563 15727219 1350491352 1077238057 CirclePower535 (by norm_num) (by norm_num)
theorem CirclePower2140 : (g^(2140:Nat)).val = (730206228,1080222523) := by
  exact circle_power_even 1070 1350491352 1077238057 730206228 1080222523 CirclePower1070 (by norm_num) (by norm_num)
theorem CirclePower4280 : (g^(4280:Nat)).val = (964575629,1265119516) := by
  exact circle_power_even 2140 730206228 1080222523 964575629 1265119516 CirclePower2140 (by norm_num) (by norm_num)
theorem CirclePower4281 : (g^(4281:Nat)).val = (238615734,1790295005) := by
  exact circle_power_odd 4280 964575629 1265119516 238615734 1790295005 CirclePower4280 (by norm_num) (by norm_num)
theorem CirclePower8562 : (g^(8562:Nat)).val = (1700185108,2024340403) := by
  exact circle_power_even 4281 238615734 1790295005 1700185108 2024340403 CirclePower4281 (by norm_num) (by norm_num)
theorem CirclePower17124 : (g^(17124:Nat)).val = (1471386528,891530733) := by
  exact circle_power_even 8562 1700185108 2024340403 1471386528 891530733 CirclePower8562 (by norm_num) (by norm_num)
theorem CirclePower17125 : (g^(17125:Nat)).val = (1091692043,694497116) := by
  exact circle_power_odd 17124 1471386528 891530733 1091692043 694497116 CirclePower17124 (by norm_num) (by norm_num)
theorem CirclePower34250 : (g^(34250:Nat)).val = (646179129,203012525) := by
  exact circle_power_even 17125 1091692043 694497116 646179129 203012525 CirclePower17125 (by norm_num) (by norm_num)
theorem CirclePower34251 : (g^(34251:Nat)).val = (787647560,230337542) := by
  exact circle_power_odd 34250 646179129 203012525 787647560 230337542 CirclePower34250 (by norm_num) (by norm_num)
theorem CirclePower68502 : (g^(68502:Nat)).val = (1819142492,1385268982) := by
  exact circle_power_even 34251 787647560 230337542 1819142492 1385268982 CirclePower34251 (by norm_num) (by norm_num)
theorem CirclePower137004 : (g^(137004:Nat)).val = (299164281,1235496314) := by
  exact circle_power_even 68502 1819142492 1385268982 299164281 1235496314 CirclePower68502 (by norm_num) (by norm_num)
theorem CirclePower137005 : (g^(137005:Nat)).val = (801330486,1246138523) := by
  exact circle_power_odd 137004 299164281 1235496314 801330486 1246138523 CirclePower137004 (by norm_num) (by norm_num)
theorem CirclePower274010 : (g^(274010:Nat)).val = (619120666,526152571) := by
  exact circle_power_even 137005 801330486 1246138523 619120666 526152571 CirclePower137005 (by norm_num) (by norm_num)
theorem CirclePower548020 : (g^(548020:Nat)).val = (1940025442,940465050) := by
  exact circle_power_even 274010 619120666 526152571 1940025442 940465050 CirclePower274010 (by norm_num) (by norm_num)
theorem CirclePower1096040 : (g^(1096040:Nat)).val = (1135160114,726988104) := by
  exact circle_power_even 548020 1940025442 940465050 1135160114 726988104 CirclePower548020 (by norm_num) (by norm_num)
theorem CirclePower2192080 : (g^(2192080:Nat)).val = (1042521376,779451006) := by
  exact circle_power_even 1096040 1135160114 726988104 1042521376 779451006 CirclePower1096040 (by norm_num) (by norm_num)
theorem CirclePower4384160 : (g^(4384160:Nat)).val = (1790286910,1764545656) := by
  exact circle_power_even 2192080 1042521376 779451006 1790286910 1764545656 CirclePower2192080 (by norm_num) (by norm_num)
theorem CirclePower8768320 : (g^(8768320:Nat)).val = (2147145454,364240276) := by
  exact circle_power_even 4384160 1790286910 1764545656 2147145454 364240276 CirclePower4384160 (by norm_num) (by norm_num)
theorem CirclePower17536640 : (g^(17536640:Nat)).val = (1115743915,890595892) := by
  exact circle_power_even 8768320 2147145454 364240276 1115743915 890595892 CirclePower8768320 (by norm_num) (by norm_num)
theorem CirclePower35073280 : (g^(35073280:Nat)).val = (315247568,546984229) := by
  exact circle_power_even 17536640 1115743915 890595892 315247568 546984229 CirclePower17536640 (by norm_num) (by norm_num)
theorem CirclePower70146560 : (g^(70146560:Nat)).val = (2062244882,843447969) := by
  exact circle_power_even 35073280 315247568 546984229 2062244882 843447969 CirclePower35073280 (by norm_num) (by norm_num)
theorem CirclePower140293120 : (g^(140293120:Nat)).val = (275157782,822072669) := by
  exact circle_power_even 70146560 2062244882 843447969 275157782 822072669 CirclePower70146560 (by norm_num) (by norm_num)
theorem CirclePower280586240 : (g^(280586240:Nat)).val = (407402936,1839986603) := by
  exact circle_power_even 140293120 275157782 822072669 407402936 1839986603 CirclePower140293120 (by norm_num) (by norm_num)
theorem CirclePower96 : (g^(96:Nat)).val = (1827909629,1836816527) := by
  exact circle_power_even 48 1179671875 1031913030 1827909629 1836816527 CirclePower48 (by norm_num) (by norm_num)
theorem CirclePower97 : (g^(97:Nat)).val = (1433319239,2069664066) := by
  exact circle_power_odd 96 1827909629 1836816527 1433319239 2069664066 CirclePower96 (by norm_num) (by norm_num)
theorem CirclePower194 : (g^(194:Nat)).val = (1182794174,308889576) := by
  exact circle_power_even 97 1433319239 2069664066 1182794174 308889576 CirclePower97 (by norm_num) (by norm_num)
theorem CirclePower388 : (g^(388:Nat)).val = (430904798,52332054) := by
  exact circle_power_even 194 1182794174 308889576 430904798 52332054 CirclePower194 (by norm_num) (by norm_num)
theorem CirclePower389 : (g^(389:Nat)).val = (1119546319,1056662496) := by
  exact circle_power_odd 388 430904798 52332054 1119546319 1056662496 CirclePower388 (by norm_num) (by norm_num)
theorem CirclePower778 : (g^(778:Nat)).val = (1100417802,1192490472) := by
  exact circle_power_even 389 1119546319 1056662496 1100417802 1192490472 CirclePower389 (by norm_num) (by norm_num)
theorem CirclePower779 : (g^(779:Nat)).val = (833726753,133804644) := by
  exact circle_power_odd 778 1100417802 1192490472 833726753 133804644 CirclePower778 (by norm_num) (by norm_num)
theorem CirclePower1558 : (g^(1558:Nat)).val = (156443817,945903105) := by
  exact circle_power_even 779 833726753 133804644 156443817 945903105 CirclePower779 (by norm_num) (by norm_num)
theorem CirclePower1559 : (g^(1559:Nat)).val = (84332175,1444853686) := by
  exact circle_power_odd 1558 156443817 945903105 84332175 1444853686 CirclePower1558 (by norm_num) (by norm_num)
theorem CirclePower3118 : (g^(3118:Nat)).val = (1461844160,1699067010) := by
  exact circle_power_even 1559 84332175 1444853686 1461844160 1699067010 CirclePower1559 (by norm_num) (by norm_num)
theorem CirclePower6236 : (g^(6236:Nat)).val = (487165522,1705977328) := by
  exact circle_power_even 3118 1461844160 1699067010 487165522 1705977328 CirclePower3118 (by norm_num) (by norm_num)
theorem CirclePower12472 : (g^(12472:Nat)).val = (1458753262,726473137) := by
  exact circle_power_even 6236 487165522 1705977328 1458753262 726473137 CirclePower6236 (by norm_num) (by norm_num)
theorem CirclePower12473 : (g^(12473:Nat)).val = (1820600582,355754389) := by
  exact circle_power_odd 12472 1458753262 726473137 1820600582 355754389 CirclePower12472 (by norm_num) (by norm_num)
theorem CirclePower24946 : (g^(24946:Nat)).val = (25490342,1129478984) := by
  exact circle_power_even 12473 1820600582 355754389 25490342 1129478984 CirclePower12473 (by norm_num) (by norm_num)
theorem CirclePower49892 : (g^(49892:Nat)).val = (1848793876,417052087) := by
  exact circle_power_even 24946 25490342 1129478984 1848793876 417052087 CirclePower24946 (by norm_num) (by norm_num)
theorem CirclePower49893 : (g^(49893:Nat)).val = (1454012901,85906255) := by
  exact circle_power_odd 49892 1848793876 417052087 1454012901 85906255 CirclePower49892 (by norm_num) (by norm_num)
theorem CirclePower99786 : (g^(99786:Nat)).val = (1773697889,214026474) := by
  exact circle_power_even 49893 1454012901 85906255 1773697889 214026474 CirclePower49893 (by norm_num) (by norm_num)
theorem CirclePower99787 : (g^(99787:Nat)).val = (1793647033,1340294641) := by
  exact circle_power_odd 99786 1773697889 214026474 1793647033 1340294641 CirclePower99786 (by norm_num) (by norm_num)
theorem CirclePower199574 : (g^(199574:Nat)).val = (1732520574,1437586889) := by
  exact circle_power_even 99787 1793647033 1340294641 1732520574 1437586889 CirclePower99787 (by norm_num) (by norm_num)
theorem CirclePower399148 : (g^(399148:Nat)).val = (580574568,1715905955) := by
  exact circle_power_even 199574 1732520574 1437586889 580574568 1715905955 CirclePower199574 (by norm_num) (by norm_num)
theorem CirclePower399149 : (g^(399149:Nat)).val = (1458147246,1767080103) := by
  exact circle_power_odd 399148 580574568 1715905955 1458147246 1767080103 CirclePower399148 (by norm_num) (by norm_num)
theorem CirclePower798298 : (g^(798298:Nat)).val = (2093398790,1782843994) := by
  exact circle_power_even 399149 1458147246 1767080103 2093398790 1782843994 CirclePower399149 (by norm_num) (by norm_num)
theorem CirclePower1596596 : (g^(1596596:Nat)).val = (1058539031,1689634128) := by
  exact circle_power_even 798298 2093398790 1782843994 1058539031 1689634128 CirclePower798298 (by norm_num) (by norm_num)
theorem CirclePower3193192 : (g^(3193192:Nat)).val = (723353891,1613885530) := by
  exact circle_power_even 1596596 1058539031 1689634128 723353891 1613885530 CirclePower1596596 (by norm_num) (by norm_num)
theorem CirclePower6386384 : (g^(6386384:Nat)).val = (657475762,320099027) := by
  exact circle_power_even 3193192 723353891 1613885530 657475762 320099027 CirclePower3193192 (by norm_num) (by norm_num)
theorem CirclePower12772768 : (g^(12772768:Nat)).val = (1053308045,1537778894) := by
  exact circle_power_even 6386384 657475762 320099027 1053308045 1537778894 CirclePower6386384 (by norm_num) (by norm_num)
theorem CirclePower25545536 : (g^(25545536:Nat)).val = (600408939,511923418) := by
  exact circle_power_even 12772768 1053308045 1537778894 600408939 511923418 CirclePower12772768 (by norm_num) (by norm_num)
theorem CirclePower51091072 : (g^(51091072:Nat)).val = (1526480812,1443098561) := by
  exact circle_power_even 25545536 600408939 511923418 1526480812 1443098561 CirclePower25545536 (by norm_num) (by norm_num)
theorem CirclePower102182144 : (g^(102182144:Nat)).val = (910527593,931903379) := by
  exact circle_power_even 51091072 1526480812 1443098561 910527593 931903379 CirclePower51091072 (by norm_num) (by norm_num)
theorem CirclePower204364288 : (g^(204364288:Nat)).val = (1094692518,163421689) := by
  exact circle_power_even 102182144 910527593 931903379 1094692518 163421689 CirclePower102182144 (by norm_num) (by norm_num)
theorem CirclePower408728576 : (g^(408728576:Nat)).val = (876200294,555983001) := by
  exact circle_power_even 204364288 1094692518 163421689 876200294 555983001 CirclePower204364288 (by norm_num) (by norm_num)
theorem CirclePower817457152 : (g^(817457152:Nat)).val = (1839986603,1740080711) := by
  exact circle_power_even 408728576 876200294 555983001 1839986603 1740080711 CirclePower408728576 (by norm_num) (by norm_num)
theorem CirclePower561172480 : (g^(561172480:Nat)).val = (1811256795,1092639419) := by
  exact circle_power_even 280586240 407402936 1839986603 1811256795 1092639419 CirclePower280586240 (by norm_num) (by norm_num)
theorem SecondGeometry13X0 : AspisV7ExactOneFoldDomains.storedFirstLineX18 ⟨216708,by omega⟩ = (407402936 : ZMod P) := by
  unfold AspisV7ExactOneFoldDomains.storedFirstLineX18 AspisV7ExactOneFoldDomains.line18X AspisV7ExactOneFoldDomains.line18Point AspisCircleGroupOrder.X
  change (g^(280586240:Int)).val.1 = _
  rw [zpow_natCast]
  exact congrArg Prod.fst CirclePower280586240
#print axioms SecondGeometry13X0
theorem SecondGeometry13X1 : AspisV7ExactOneFoldDomains.storedFirstLineX18 ⟨216710,by omega⟩ = (1839986603 : ZMod P) := by
  unfold AspisV7ExactOneFoldDomains.storedFirstLineX18 AspisV7ExactOneFoldDomains.line18X AspisV7ExactOneFoldDomains.line18Point AspisCircleGroupOrder.X
  change (g^(817457152:Int)).val.1 = _
  rw [zpow_natCast]
  exact congrArg Prod.fst CirclePower817457152
#print axioms SecondGeometry13X1
theorem SecondGeometry13X2 : AspisV5FriReleasedLineGeometry.storedLine17X ⟨108354,by omega⟩ = (1811256795 : ZMod P) := by
  unfold AspisV5FriReleasedLineGeometry.storedLine17X AspisV5FriReleasedLineGeometry.storedLine17Point AspisV5FriExactLineDomains.line17Point AspisCircleGroupOrder.X
  change (g^(561172480:Int)).val.1 = _
  rw [zpow_natCast]
  exact congrArg Prod.fst CirclePower561172480
#print axioms SecondGeometry13X2
end AspisRefine.PinnedArithmetic
