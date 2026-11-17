import AspisPinnedSecondGeometry12
import AspisPinnedQueryDecode
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AspisCircleGroupOrder
theorem CirclePower535 : (g^(535:Nat)).val = (1426415563,15727219) := by
  exact circle_power_odd 534 542553737 457499144 1426415563 15727219 CirclePower534 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-580114322519272038) 1426415563 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (687964554043830839) 15727219 2147483647).mpr (by norm_num))
theorem CirclePower1070 : (g^(1070:Nat)).val = (1350491352,1077238057) := by
  exact circle_power_even 535 1426415563 15727219 1350491352 1077238057 CirclePower535 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2034414012951133008) 1350491352 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (44867099888618594) 1077238057 2147483647).mpr (by norm_num))
theorem CirclePower2140 : (g^(2140:Nat)).val = (730206228,1080222523) := by
  exact circle_power_even 1070 1350491352 1077238057 730206228 1080222523 CirclePower1070 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (663385060377652655) 730206228 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2909601360047566128) 1080222523 2147483647).mpr (by norm_num))
theorem CirclePower4280 : (g^(4280:Nat)).val = (964575629,1265119516) := by
  exact circle_power_even 2140 730206228 1080222523 964575629 1265119516 CirclePower2140 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-633679563786497545) 964575629 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1577570427840946488) 1265119516 2147483647).mpr (by norm_num))
theorem CirclePower4281 : (g^(4281:Nat)).val = (238615734,1790295005) := by
  exact circle_power_odd 4280 964575629 1265119516 238615734 1790295005 CirclePower4280 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1604186501866886410) 238615734 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1223093304279900699) 1790295005 2147483647).mpr (by norm_num))
theorem CirclePower8562 : (g^(8562:Nat)).val = (1700185108,2024340403) := by
  exact circle_power_even 4281 238615734 1790295005 1700185108 2024340403 CirclePower4281 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-3148218736415591269) 1700185108 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (854385113389217340) 2024340403 2147483647).mpr (by norm_num))
theorem CirclePower17124 : (g^(17124:Nat)).val = (1471386528,891530733) := by
  exact circle_power_even 8562 1700185108 2024340403 1471386528 891530733 CirclePower8562 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1207324665753230745) 1471386528 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (6883506813406637048) 891530733 2147483647).mpr (by norm_num))
theorem CirclePower17125 : (g^(17125:Nat)).val = (1091692043,694497116) := by
  exact circle_power_odd 17124 1471386528 891530733 1091692043 694497116 CirclePower17124 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1130471507069083203) 1091692043 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1865735515489982010) 694497116 2147483647).mpr (by norm_num))
theorem CirclePower34250 : (g^(34250:Nat)).val = (646179129,203012525) := by
  exact circle_power_even 17125 1091692043 694497116 646179129 203012525 CirclePower17125 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (709465272617196393) 646179129 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1516353950847295976) 203012525 2147483647).mpr (by norm_num))
theorem CirclePower34251 : (g^(34251:Nat)).val = (787647560,230337542) := by
  exact circle_power_odd 34250 646179129 203012525 787647560 230337542 CirclePower34250 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-257422280624724817) 787647560 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (819362775753867217) 230337542 2147483647).mpr (by norm_num))
theorem CirclePower68502 : (g^(68502:Nat)).val = (1819142492,1385268982) := by
  exact circle_power_even 34251 787647560 230337542 1819142492 1385268982 CirclePower34251 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (567333295519351836) 1819142492 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (362849605865395040) 1385268982 2147483647).mpr (by norm_num))
theorem CirclePower137004 : (g^(137004:Nat)).val = (299164281,1235496314) := by
  exact circle_power_even 68502 1819142492 1385268982 299164281 1235496314 CirclePower68502 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1390309253708653740) 299164281 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (5040003336011566288) 1235496314 2147483647).mpr (by norm_num))
theorem CirclePower137005 : (g^(137005:Nat)).val = (801330486,1246138523) := by
  exact circle_power_odd 137004 299164281 1235496314 801330486 1246138523 CirclePower137004 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1566623932826591860) 801330486 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (379343847798286891) 1246138523 2147483647).mpr (by norm_num))
theorem CirclePower274010 : (g^(274010:Nat)).val = (619120666,526152571) := by
  exact circle_power_even 137005 801330486 1246138523 619120666 526152571 CirclePower137005 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-910730670711625333) 619120666 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1997137576517824356) 526152571 2147483647).mpr (by norm_num))
theorem CirclePower548020 : (g^(548020:Nat)).val = (1940025442,940465050) := by
  exact circle_power_even 274010 619120666 526152571 1940025442 940465050 CirclePower274010 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (106473871098373515) 1940025442 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (651503860350264572) 940465050 2147483647).mpr (by norm_num))
theorem CirclePower1096040 : (g^(1096040:Nat)).val = (1135160114,726988104) := by
  exact circle_power_even 548020 1940025442 940465050 1135160114 726988104 CirclePower548020 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2879224205335792864) 1135160114 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3649052248623604200) 726988104 2147483647).mpr (by norm_num))
theorem CirclePower2192080 : (g^(2192080:Nat)).val = (1042521376,779451006) := by
  exact circle_power_even 1096040 1135160114 726988104 1042521376 779451006 CirclePower1096040 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (760076781058978180) 1042521376 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1650495798026567712) 779451006 2147483647).mpr (by norm_num))
theorem CirclePower4384160 : (g^(4384160:Nat)).val = (1790286910,1764545656) := by
  exact circle_power_even 2192080 1042521376 779451006 1790286910 1764545656 CirclePower2192080 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (479306948662521340) 1790286910 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1625188670599408512) 1764545656 2147483647).mpr (by norm_num))
theorem CirclePower8768320 : (g^(8768320:Nat)).val = (2147145454,364240276) := by
  exact circle_power_even 4384160 1790286910 1764545656 2147145454 364240276 CirclePower4384160 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (91505848008877764) 2147145454 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (6318085980068325920) 364240276 2147483647).mpr (by norm_num))
theorem CirclePower17536640 : (g^(17536640:Nat)).val = (1115743915,890595892) := by
  exact circle_power_even 8768320 2147145454 364240276 1115743915 890595892 CirclePower8768320 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (4477562621972309940) 1115743915 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1564153705554210608) 890595892 2147483647).mpr (by norm_num))
theorem CirclePower35073280 : (g^(35073280:Nat)).val = (315247568,546984229) := by
  exact circle_power_even 17536640 1115743915 890595892 315247568 546984229 CirclePower17536640 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (451723441012251561) 315247568 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1987353894445994360) 546984229 2147483647).mpr (by norm_num))
theorem CirclePower70146560 : (g^(70146560:Nat)).val = (2062244882,843447969) := by
  exact circle_power_even 35073280 315247568 546984229 2062244882 843447969 CirclePower35073280 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-199810717644809817) 2062244882 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (344870895853210144) 843447969 2147483647).mpr (by norm_num))
theorem CirclePower140293120 : (g^(140293120:Nat)).val = (275157782,822072669) := by
  exact circle_power_even 70146560 2062244882 843447969 275157782 822072669 CirclePower70146560 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3541449476924968963) 275157782 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3478792514607089316) 822072669 2147483647).mpr (by norm_num))
theorem CirclePower280586240 : (g^(280586240:Nat)).val = (407402936,1839986603) := by
  exact circle_power_even 140293120 275157782 822072669 407402936 1839986603 CirclePower140293120 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-600091668121624037) 407402936 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (452399384489720316) 1839986603 2147483647).mpr (by norm_num))
theorem CirclePower96 : (g^(96:Nat)).val = (1827909629,1836816527) := by
  exact circle_power_even 48 1179671875 1031913030 1827909629 1836816527 CirclePower48 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (326781231182234725) 1827909629 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2434637557874062500) 1836816527 2147483647).mpr (by norm_num))
theorem CirclePower97 : (g^(97:Nat)).val = (1433319239,2069664066) := by
  exact circle_power_odd 96 1827909629 1836816527 1433319239 2069664066 CirclePower96 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-2329105069261979463) 1433319239 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2317811024621176721) 2069664066 2147483647).mpr (by norm_num))
theorem CirclePower194 : (g^(194:Nat)).val = (1182794174,308889576) := by
  exact circle_power_even 97 1433319239 2069664066 1182794174 308889576 CirclePower97 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-2229105305204113235) 1182794174 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (5932978648129531548) 308889576 2147483647).mpr (by norm_num))
theorem CirclePower388 : (g^(388:Nat)).val = (430904798,52332054) := by
  exact circle_power_even 194 1182794174 308889576 430904798 52332054 CirclePower194 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1303589287886882500) 430904798 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (730705581804260448) 52332054 2147483647).mpr (by norm_num))
theorem CirclePower389 : (g^(389:Nat)).val = (1119546319,1056662496) := by
  exact circle_power_odd 388 430904798 52332054 1119546319 1056662496 CirclePower388 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-66357662332064846) 1119546319 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (546392378556090862) 1056662496 2147483647).mpr (by norm_num))
theorem CirclePower778 : (g^(778:Nat)).val = (1100417802,1192490472) := by
  exact circle_power_even 389 1119546319 1056662496 1100417802 1192490472 CirclePower389 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (136848329933499745) 1100417802 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2365965215644304448) 1192490472 2147483647).mpr (by norm_num))
theorem CirclePower779 : (g^(779:Nat)).val = (833726753,133804644) := by
  exact circle_power_odd 778 1100417802 1192490472 833726753 133804644 CirclePower778 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1512092015110014852) 833726753 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1395342785560653990) 133804644 2147483647).mpr (by norm_num))
theorem CirclePower1558 : (g^(1558:Nat)).val = (156443817,945903105) := by
  exact circle_power_even 779 833726753 133804644 156443817 945903105 CirclePower779 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (677196615911956273) 156443817 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (223113022756881864) 945903105 2147483647).mpr (by norm_num))
theorem CirclePower1559 : (g^(1559:Nat)).val = (84332175,1444853686) := by
  exact circle_power_odd 1558 156443817 945903105 84332175 1444853686 CirclePower1558 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1199416320239522781) 84332175 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (198372611483054601) 1444853686 2147483647).mpr (by norm_num))
theorem CirclePower3118 : (g^(3118:Nat)).val = (1461844160,1699067010) := by
  exact circle_power_even 1559 84332175 1444853686 1461844160 1699067010 CirclePower1559 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-2080490258207555971) 1461844160 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (243695307794294100) 1699067010 2147483647).mpr (by norm_num))
theorem CirclePower6236 : (g^(6236:Nat)).val = (487165522,1705977328) := by
  exact circle_power_even 3118 1461844160 1699067010 487165522 1705977328 CirclePower3118 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-749840356344234500) 487165522 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (4967542372034323200) 1705977328 2147483647).mpr (by norm_num))
theorem CirclePower12472 : (g^(12472:Nat)).val = (1458753262,726473137) := by
  exact circle_power_even 6236 487165522 1705977328 1458753262 726473137 CirclePower6236 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-2673028397824487100) 1458753262 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1662186671030570432) 726473137 2147483647).mpr (by norm_num))
theorem CirclePower12473 : (g^(12473:Nat)).val = (1820600582,355754389) := by
  exact circle_power_odd 12472 1458753262 726473137 1820600582 355754389 CirclePower12472 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-921176523890392227) 1820600582 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1849716384508762900) 355754389 2147483647).mpr (by norm_num))
theorem CirclePower24946 : (g^(24946:Nat)).val = (25490342,1129478984) := by
  exact circle_power_even 12473 1820600582 355754389 25490342 1129478984 CirclePower12473 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3188025293885975403) 25490342 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1295373295324908796) 1129478984 2147483647).mpr (by norm_num))
theorem CirclePower49892 : (g^(49892:Nat)).val = (1848793876,417052087) := by
  exact circle_power_even 24946 25490342 1129478984 1848793876 417052087 CirclePower24946 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1275073017762395292) 1848793876 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (57581611167945056) 417052087 2147483647).mpr (by norm_num))
theorem CirclePower49893 : (g^(49893:Nat)).val = (1454012901,85906255) := by
  exact circle_power_odd 49892 1848793876 417052087 1454012901 85906255 CirclePower49892 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-528826973425236849) 1454012901 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2344292493892100122) 85906255 2147483647).mpr (by norm_num))
theorem CirclePower99786 : (g^(99786:Nat)).val = (1773697889,214026474) := by
  exact circle_power_even 49893 1454012901 85906255 1773697889 214026474 CirclePower49893 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2106773631626310776) 1773697889 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (249817606093191510) 214026474 2147483647).mpr (by norm_num))
theorem CirclePower99787 : (g^(99787:Nat)).val = (1793647033,1340294641) := by
  exact circle_power_odd 99786 1773697889 214026474 1793647033 1340294641 CirclePower99786 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-271388095919606324) 1793647033 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2249069894110194595) 1340294641 2147483647).mpr (by norm_num))
theorem CirclePower199574 : (g^(199574:Nat)).val = (1732520574,1437586889) := by
  exact circle_power_even 99787 1793647033 1340294641 1732520574 1437586889 CirclePower99787 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1420779954296384208) 1732520574 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (4808031012350900306) 1437586889 2147483647).mpr (by norm_num))
theorem CirclePower399148 : (g^(399148:Nat)).val = (580574568,1715905955) := by
  exact circle_power_even 199574 1732520574 1437586889 580574568 1715905955 CirclePower199574 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (934971475908591155) 580574568 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (4981297724210308572) 1715905955 2147483647).mpr (by norm_num))
theorem CirclePower399149 : (g^(399149:Nat)).val = (1458147246,1767080103) := by
  exact circle_power_odd 399148 580574568 1715905955 1458147246 1767080103 CirclePower399148 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-2175789036934956829) 1458147246 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (736175419788929374) 1767080103 2147483647).mpr (by norm_num))
theorem CirclePower798298 : (g^(798298:Nat)).val = (2093398790,1782843994) := by
  exact circle_power_even 399149 1458147246 1767080103 2093398790 1782843994 CirclePower399149 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-996378699401106093) 2093398790 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (5153325971301692676) 1782843994 2147483647).mpr (by norm_num))
theorem CirclePower1596596 : (g^(1596596:Nat)).val = (1058539031,1689634128) := by
  exact circle_power_even 798298 2093398790 1782843994 1058539031 1689634128 CirclePower798298 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1203785787031592064) 1058539031 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (7464406919596734520) 1689634128 2147483647).mpr (by norm_num))
theorem CirclePower3193192 : (g^(3193192:Nat)).val = (723353891,1613885530) := by
  exact circle_power_even 1596596 1058539031 1689634128 723353891 1613885530 CirclePower1596596 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1734358606351901423) 723353891 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3577087345195299936) 1613885530 2147483647).mpr (by norm_num))
theorem CirclePower6386384 : (g^(6386384:Nat)).val = (657475762,320099027) := by
  exact circle_power_even 3193192 723353891 1613885530 657475762 320099027 CirclePower3193192 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-2081385652318541019) 657475762 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2334820755508194460) 320099027 2147483647).mpr (by norm_num))
theorem CirclePower12772768 : (g^(12772768:Nat)).val = (1053308045,1537778894) := by
  exact circle_power_even 6386384 657475762 320099027 1053308045 1537778894 CirclePower6386384 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (329810990531133915) 1053308045 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (420914703384567148) 1537778894 2147483647).mpr (by norm_num))
theorem CirclePower25545536 : (g^(25545536:Nat)).val = (600408939,511923418) := by
  exact circle_power_even 12772768 1053308045 1537778894 600408939 511923418 CirclePower12772768 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1255306089170141211) 600408939 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3239509760962804460) 511923418 2147483647).mpr (by norm_num))
theorem CirclePower51091072 : (g^(51091072:Nat)).val = (1526480812,1443098561) := by
  exact circle_power_even 25545536 600408939 511923418 1526480812 1443098561 CirclePower25545536 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (98425308134302997) 1526480812 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (614726792501267004) 1443098561 2147483647).mpr (by norm_num))
theorem CirclePower102182144 : (g^(102182144:Nat)).val = (910527593,931903379) := by
  exact circle_power_even 51091072 1526480812 1443098561 910527593 931903379 CirclePower51091072 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (247610212643908623) 910527593 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (4405724526382623064) 931903379 2147483647).mpr (by norm_num))
theorem CirclePower204364288 : (g^(204364288:Nat)).val = (1094692518,163421689) := by
  exact circle_power_even 102182144 910527593 931903379 1094692518 163421689 CirclePower102182144 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-39383410177243992) 1094692518 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1697047481178873494) 163421689 2147483647).mpr (by norm_num))
theorem CirclePower408728576 : (g^(408728576:Nat)).val = (876200294,555983001) := by
  exact circle_power_even 204364288 1094692518 163421689 876200294 555983001 CirclePower204364288 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1171645060529567603) 876200294 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (357793000454445804) 555983001 2147483647).mpr (by norm_num))
theorem CirclePower817457152 : (g^(817457152:Nat)).val = (1839986603,1740080711) := by
  exact circle_power_even 408728576 876200294 555983001 1839986603 1740080711 CirclePower408728576 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (458609857804720435) 1839986603 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (974304937870404588) 1740080711 2147483647).mpr (by norm_num))
theorem CirclePower561172480 : (g^(561172480:Nat)).val = (1811256795,1092639419) := by
  exact circle_power_even 280586240 407402936 1839986603 1811256795 1092639419 CirclePower280586240 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-3219573546958059513) 1811256795 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1499231888525732816) 1092639419 2147483647).mpr (by norm_num))
theorem SecondGeometry13X0 : AspisV7ExactOneFoldDomains.storedFirstLineX18 ⟨216708,by omega⟩ = (407402936 : ZMod AspisCircleGroupOrder.P) := by
  unfold AspisV7ExactOneFoldDomains.storedFirstLineX18 AspisV7ExactOneFoldDomains.line18X AspisV7ExactOneFoldDomains.line18Point
  change AspisCircleGroupOrder.X (g^(280586240:Int)) = _
  exact circle_nat_coordinate 280586240 _ _ CirclePower280586240
#print axioms SecondGeometry13X0
theorem SecondGeometry13X1 : AspisV7ExactOneFoldDomains.storedFirstLineX18 ⟨216710,by omega⟩ = (1839986603 : ZMod AspisCircleGroupOrder.P) := by
  unfold AspisV7ExactOneFoldDomains.storedFirstLineX18 AspisV7ExactOneFoldDomains.line18X AspisV7ExactOneFoldDomains.line18Point
  change AspisCircleGroupOrder.X (g^(817457152:Int)) = _
  exact circle_nat_coordinate 817457152 _ _ CirclePower817457152
#print axioms SecondGeometry13X1
theorem SecondGeometry13X2 : AspisV5FriReleasedLineGeometry.storedLine17X ⟨108354,by omega⟩ = (1811256795 : ZMod AspisCircleGroupOrder.P) := by
  unfold AspisV5FriReleasedLineGeometry.storedLine17X AspisV5FriReleasedLineGeometry.storedLine17Point AspisV5FriExactLineDomains.line17Point
  change AspisCircleGroupOrder.X (g^(561172480:Int)) = _
  exact circle_nat_coordinate 561172480 _ _ CirclePower561172480
#print axioms SecondGeometry13X2
end AspisRefine.PinnedArithmetic
