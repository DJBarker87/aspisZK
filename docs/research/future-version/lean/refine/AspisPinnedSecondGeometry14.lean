import AspisPinnedSecondGeometry13
import AspisPinnedQueryDecode
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AspisCircleGroupOrder
theorem CirclePower60 : (g^(60:Nat)).val = (1978400158,1658303135) := by
  exact circle_power_even 30 1662541195 209556625 1978400158 1658303135 CirclePower30 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2720129245990637400) 1978400158 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (696793043495333750) 1658303135 2147483647).mpr (by norm_num))
theorem CirclePower120 : (g^(120:Nat)).val = (1743886464,1431800964) := by
  exact circle_power_even 60 1978400158 1658303135 1743886464 1431800964 CirclePower60 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1164097897623596739) 1743886464 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (6561574368591790660) 1431800964 2147483647).mpr (by norm_num))
theorem CirclePower240 : (g^(240:Nat)).val = (545370846,562844461) := by
  exact circle_power_even 120 1743886464 1431800964 545370846 562844461 CirclePower120 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (991085998811094000) 545370846 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (4993796640523502592) 562844461 2147483647).mpr (by norm_num))
theorem CirclePower241 : (g^(241:Nat)).val = (1081438383,1299194113) := by
  exact circle_power_odd 240 545370846 562844461 1081438383 1299194113 CirclePower240 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-713693429967320711) 1081438383 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (691536681773201180) 1299194113 2147483647).mpr (by norm_num))
theorem CirclePower482 : (g^(482:Nat)).val = (604694560,1964390835) := by
  exact circle_power_even 241 1081438383 1299194113 604694560 1964390835 CirclePower241 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-518396367028202080) 604694560 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2809996761531678558) 1964390835 2147483647).mpr (by norm_num))
theorem CirclePower964 : (g^(964:Nat)).val = (2118143742,705646937) := by
  exact circle_power_even 482 604694560 1964390835 2118143742 705646937 CirclePower482 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-3493175841738403625) 2118143742 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2375712903276715200) 705646937 2147483647).mpr (by norm_num))
theorem CirclePower965 : (g^(965:Nat)).val = (419896561,988641285) := by
  exact circle_power_odd 964 2118143742 705646937 419896561 988641285 CirclePower964 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-894768654743448667) 419896561 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2685831309080755540) 988641285 2147483647).mpr (by norm_num))
theorem CirclePower1930 : (g^(1930:Nat)).val = (1588643111,112091371) := by
  exact circle_power_even 965 419896561 988641285 1588643111 112091371 CirclePower965 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-801098468466824504) 1588643111 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (830254151268241770) 112091371 2147483647).mpr (by norm_num))
theorem CirclePower1931 : (g^(1931:Nat)).val = (354657129,1597105777) := by
  exact circle_power_odd 1930 1588643111 112091371 354657129 1597105777 CirclePower1930 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-142133180506993111) 354657129 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2014418247499684095) 1597105777 2147483647).mpr (by norm_num))
theorem CirclePower3862 : (g^(3862:Nat)).val = (688208182,1320833192) := by
  exact circle_power_even 1931 354657129 1597105777 688208182 1320833192 CirclePower1931 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-2424965183776251088) 688208182 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1132849899160268466) 1320833192 2147483647).mpr (by norm_num))
theorem CirclePower7724 : (g^(7724:Nat)).val = (1142218881,1468702586) := by
  exact circle_power_even 3862 688208182 1320833192 1142218881 1468702586 CirclePower3862 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1270969819317163740) 1142218881 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1818016419583153888) 1468702586 2147483647).mpr (by norm_num))
theorem CirclePower7725 : (g^(7725:Nat)).val = (1607024894,830171538) := by
  exact circle_power_odd 7724 1142218881 1468702586 1607024894 830171538 CirclePower7724 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1862332241234236516) 1607024894 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1448347048499235235) 830171538 2147483647).mpr (by norm_num))
theorem CirclePower15450 : (g^(15450:Nat)).val = (1444145622,1392592964) := by
  exact circle_power_even 7725 1607024894 830171538 1444145622 1392592964 CirclePower7725 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1893344227430425792) 1444145622 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2668212655712533944) 1392592964 2147483647).mpr (by norm_num))
theorem CirclePower30900 : (g^(30900:Nat)).val = (444336233,1970022003) := by
  exact circle_power_even 15450 1444145622 1392592964 444336233 1970022003 CirclePower15450 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (146241414159461588) 444336233 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (4022214064377207216) 1970022003 2147483647).mpr (by norm_num))
theorem CirclePower61800 : (g^(61800:Nat)).val = (2129866070,1629371117) := by
  exact circle_power_even 30900 444336233 1970022003 2129866070 1629371117 CirclePower30900 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-3683552004347501720) 2129866070 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1750704311480269398) 1629371117 2147483647).mpr (by norm_num))
theorem CirclePower123600 : (g^(123600:Nat)).val = (2120732743,1268347091) := by
  exact circle_power_even 61800 2129866070 1629371117 2120732743 1268347091 CirclePower61800 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1881479239223417211) 2120732743 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (6940684515072600380) 1268347091 2147483647).mpr (by norm_num))
theorem CirclePower247200 : (g^(247200:Nat)).val = (1188320223,1502489634) := by
  exact circle_power_even 123600 2120732743 1268347091 1188320223 1502489634 CirclePower123600 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2888803023984141768) 1188320223 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (5379650410745001226) 1502489634 2147483647).mpr (by norm_num))
theorem CirclePower494400 : (g^(494400:Nat)).val = (1074262117,1237027792) := by
  exact circle_power_even 247200 1188320223 1502489634 1074262117 1237027792 CirclePower247200 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-845370147886684227) 1074262117 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3570877633860136764) 1237027792 2147483647).mpr (by norm_num))
theorem CirclePower988800 : (g^(988800:Nat)).val = (1318515063,1128727399) := by
  exact circle_power_even 494400 1074262117 1237027792 1318515063 1128727399 CirclePower494400 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-376198662159073575) 1318515063 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2657784189243511328) 1128727399 2147483647).mpr (by norm_num))
theorem CirclePower1977600 : (g^(1977600:Nat)).val = (518773555,1404981292) := by
  exact circle_power_even 988800 1318515063 1128727399 518773555 1404981292 CirclePower988800 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (464456430104588768) 518773555 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2976488155204622274) 1404981292 2147483647).mpr (by norm_num))
theorem CirclePower3955200 : (g^(3955200:Nat)).val = (1301617409,607980733) := by
  exact circle_power_even 1977600 518773555 1404981292 1301617409 607980733 CirclePower1977600 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1704846429502651239) 1301617409 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1457734279118666120) 607980733 2147483647).mpr (by norm_num))
theorem CirclePower7910400 : (g^(7910400:Nat)).val = (1980928093,1528420409) := by
  exact circle_power_even 3955200 1301617409 607980733 1980928093 1528420409 CirclePower3955200 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1324567307712655992) 1980928093 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1582716612818761594) 1528420409 2147483647).mpr (by norm_num))
theorem CirclePower15820800 : (g^(15820800:Nat)).val = (248380748,1612532951) := by
  exact circle_power_even 7910400 1980928093 1528420409 248380748 1612532951 CirclePower7910400 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1588007162988889368) 248380748 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (6055381852205300074) 1612532951 2147483647).mpr (by norm_num))
theorem CirclePower64 : (g^(64:Nat)).val = (2042371533,1362265296) := by
  exact circle_power_even 32 334835419 1444967316 2042371533 1362265296 CirclePower32 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1975815786491338295) 2042371533 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (967652473388330808) 1362265296 2147483647).mpr (by norm_num))
theorem CirclePower65 : (g^(65:Nat)).val = (1106294891,184370010) := by
  exact circle_power_odd 64 2042371533 1362265296 1106294891 184370010 CirclePower64 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1727368497305851542) 1106294891 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2589751253527165251) 184370010 2147483647).mpr (by norm_num))
theorem CirclePower130 : (g^(130:Nat)).val = (182745460,1218067210) := by
  exact circle_power_even 65 1106294891 184370010 182745460 1218067210 CirclePower65 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1189896085265301781) 182745460 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (407935200233237820) 1218067210 2147483647).mpr (by norm_num))
theorem CirclePower131 : (g^(131:Nat)).val = (95247863,1577442507) := by
  exact circle_power_odd 130 182745460 1218067210 95247863 1577442507 CirclePower130 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1544523623123132910) 95247863 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (231723406315708000) 1577442507 2147483647).mpr (by norm_num))
theorem CirclePower262 : (g^(262:Nat)).val = (287814896,309376222) := by
  exact circle_power_even 131 95247863 1577442507 287814896 309376222 CirclePower131 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-2479252707484378280) 287814896 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (300496055594225082) 309376222 2147483647).mpr (by norm_num))
theorem CirclePower263 : (g^(263:Nat)).val = (264164055,532059872) := by
  exact circle_power_odd 262 287814896 309376222 264164055 532059872 CirclePower262 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-392292706675442914) 264164055 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (364952691582267852) 532059872 2147483647).mpr (by norm_num))
theorem CirclePower526 : (g^(526:Nat)).val = (829590764,277235238) := by
  exact circle_power_even 263 264164055 532059872 829590764 277235238 CirclePower263 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-213305059438613359) 829590764 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (281102186580601920) 277235238 2147483647).mpr (by norm_num))
theorem CirclePower527 : (g^(527:Nat)).val = (398857158,308763336) := by
  exact circle_power_odd 526 829590764 277235238 398857158 308763336 CirclePower526 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-351537557877037346) 398857158 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1051930897558073248) 308763336 2147483647).mpr (by norm_num))
theorem CirclePower1054 : (g^(1054:Nat)).val = (1618132359,865089392) := by
  exact circle_power_even 527 398857158 308763336 1618132359 865089392 CirclePower527 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (63752234829988068) 1618132359 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (246304933383118176) 865089392 2147483647).mpr (by norm_num))
theorem CirclePower2108 : (g^(2108:Nat)).val = (1114783916,23764190) := by
  exact circle_power_even 1054 1618132359 865089392 1114783916 23764190 CirclePower1054 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1869972675091975217) 1114783916 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2799658277245671456) 23764190 2147483647).mpr (by norm_num))
theorem CirclePower4216 : (g^(4216:Nat)).val = (2013878392,1692549994) := by
  exact circle_power_even 2108 1114783916 23764190 2013878392 1692549994 CirclePower2108 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1242178442645938956) 2013878392 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (52983873577536080) 1692549994 2147483647).mpr (by norm_num))
theorem CirclePower8432 : (g^(8432:Nat)).val = (254311840,2099449101) := by
  exact circle_power_even 4216 2013878392 1692549994 254311840 2099449101 CirclePower4216 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1190980695575105628) 254311840 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (6817179720592659296) 2099449101 2147483647).mpr (by norm_num))
theorem CirclePower8433 : (g^(8433:Nat)).val = (591319901,1826837698) := by
  exact circle_power_odd 8432 254311840 2099449101 591319901 1826837698 CirclePower8432 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-2662126281346097443) 591319901 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (322470424047782522) 1826837698 2147483647).mpr (by norm_num))
theorem CirclePower16866 : (g^(16866:Nat)).val = (243651691,819107620) := by
  exact circle_power_even 8433 591319901 1826837698 243651691 819107620 CirclePower8433 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-2987676749515289403) 243651691 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2160490973448855796) 819107620 2147483647).mpr (by norm_num))
theorem CirclePower33732 : (g^(33732:Nat)).val = (975859257,551166165) := by
  exact circle_power_even 16866 243651691 819107620 975859257 551166165 CirclePower16866 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-611571146614904919) 975859257 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (399153913447970840) 551166165 2147483647).mpr (by norm_num))
theorem CirclePower33733 : (g^(33733:Nat)).val = (1041884555,1065827475) := by
  exact circle_power_odd 33732 975859257 551166165 1041884555 1065827475 CirclePower33732 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-698885211705850281) 1041884555 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1237401076562327841) 1065827475 2147483647).mpr (by norm_num))
theorem CirclePower67466 : (g^(67466:Nat)).val = (707930665,898989310) := by
  exact circle_power_even 33733 1041884555 1065827475 707930665 898989310 CirclePower33733 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-50464780517327600) 707930665 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2220938368994297250) 898989310 2147483647).mpr (by norm_num))
theorem CirclePower67467 : (g^(67467:Nat)).val = (972052680,1772768420) := by
  exact circle_power_odd 67466 707930665 898989310 972052680 1772768420 CirclePower67466 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1139929072414750800) 972052680 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (897664454882230915) 1772768420 2147483647).mpr (by norm_num))
theorem CirclePower134934 : (g^(134934:Nat)).val = (515390,1240530358) := by
  exact circle_power_even 67467 972052680 1772768420 515390 1240530358 CirclePower67467 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-2197821458254114000) 515390 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3446448587360731200) 1240530358 2147483647).mpr (by norm_num))
theorem CirclePower269868 : (g^(269868:Nat)).val = (825243390,1187264031) := by
  exact circle_power_even 134934 515390 1240530358 825243390 1187264031 CirclePower134934 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1538915303492756064) 825243390 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1278713882419240) 1187264031 2147483647).mpr (by norm_num))
theorem CirclePower269869 : (g^(269869:Nat)).val = (1041856697,152706769) := by
  exact circle_power_odd 269868 825243390 1187264031 1041856697 152706769 CirclePower269868 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1505464826680151733) 1041856697 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1046418377747128032) 152706769 2147483647).mpr (by norm_num))
theorem CirclePower539738 : (g^(539738:Nat)).val = (241258347,1850435403) := by
  exact circle_power_even 269869 1041856697 152706769 241258347 1850435403 CirclePower269869 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1062146019785330448) 241258347 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (318197139919763986) 1850435403 2147483647).mpr (by norm_num))
theorem CirclePower1079476 : (g^(1079476:Nat)).val = (2058196004,1348916336) := by
  exact circle_power_even 539738 241258347 1850435403 2058196004 1348916336 CirclePower539738 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-3365905590678600000) 2058196004 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (892865973116117682) 1348916336 2147483647).mpr (by norm_num))
theorem CirclePower2158952 : (g^(2158952:Nat)).val = (669705648,2081117319) := by
  exact circle_power_even 1079476 2058196004 1348916336 669705648 2081117319 CirclePower1079476 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2416595509353903120) 669705648 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (5552668424971042688) 2081117319 2147483647).mpr (by norm_num))
theorem CirclePower4317904 : (g^(4317904:Nat)).val = (1083070480,1257762237) := by
  exact circle_power_even 2158952 669705648 2081117319 1083070480 1257762237 CirclePower2158952 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-3882543640478647857) 1083070480 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2787472045369835424) 1257762237 2147483647).mpr (by norm_num))
theorem CirclePower8635808 : (g^(8635808:Nat)).val = (1630793398,1538937500) := by
  exact circle_power_even 4317904 1083070480 1257762237 1630793398 1538937500 CirclePower4317904 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-408924180175813769) 1630793398 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2724490299506927520) 1538937500 2147483647).mpr (by norm_num))
theorem CirclePower17271616 : (g^(17271616:Nat)).val = (1641506947,201349537) := by
  exact circle_power_even 8635808 1630793398 1538937500 1641506947 201349537 CirclePower8635808 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (291158478054136404) 1641506947 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (5019378229869250000) 201349537 2147483647).mpr (by norm_num))
theorem CirclePower34543232 : (g^(34543232:Nat)).val = (251473890,838170468) := by
  exact circle_power_even 17271616 1641506947 201349537 251473890 838170468 CirclePower17271616 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2654003420999146440) 251473890 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (661033327521467078) 838170468 2147483647).mpr (by norm_num))
theorem CirclePower69086464 : (g^(69086464:Nat)).val = (1322530200,1318640234) := by
  exact circle_power_even 34543232 251473890 838170468 1322530200 1318640234 CirclePower34543232 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-639290616075606924) 1322530200 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (421555976142161040) 1318640234 2147483647).mpr (by norm_num))
theorem CirclePower138172928 : (g^(138172928:Nat)).val = (1057527493,1481779254) := by
  exact circle_power_even 69086464 1322530200 1318640234 1057527493 1481779254 CirclePower69086464 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (10274063188465244) 1057527493 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3487883064800133600) 1481779254 2147483647).mpr (by norm_num))
theorem CirclePower276345856 : (g^(276345856:Nat)).val = (877383980,602793223) := by
  exact circle_power_even 138172928 1057527493 1481779254 877383980 602793223 CirclePower138172928 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1077305359133931467) 877383980 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3134044599324060444) 602793223 2147483647).mpr (by norm_num))
theorem CirclePower552691712 : (g^(552691712:Nat)).val = (1612532951,1899102899) := by
  exact circle_power_even 276345856 877383980 602793223 1612532951 1899102899 CirclePower276345856 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (406442978665912671) 1612532951 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1057762234225535080) 1899102899 2147483647).mpr (by norm_num))
theorem CirclePower31641600 : (g^(31641600:Nat)).val = (1880838894,634935479) := by
  exact circle_power_even 15820800 248380748 1612532951 1880838894 634935479 CirclePower15820800 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-2538569522083728897) 1880838894 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (801044281088054696) 634935479 2147483647).mpr (by norm_num))
theorem SecondGeometry14X0 : AspisV7ExactOneFoldDomains.storedFirstLineX18 ⟨214912,by omega⟩ = (248380748 : ZMod AspisCircleGroupOrder.P) := by
  unfold AspisV7ExactOneFoldDomains.storedFirstLineX18 AspisV7ExactOneFoldDomains.line18X AspisV7ExactOneFoldDomains.line18Point
  change AspisCircleGroupOrder.X (g^(15820800:Int)) = _
  exact circle_nat_coordinate 15820800 _ _ CirclePower15820800
#print axioms SecondGeometry14X0
theorem SecondGeometry14X1 : AspisV7ExactOneFoldDomains.storedFirstLineX18 ⟨214914,by omega⟩ = (1612532951 : ZMod AspisCircleGroupOrder.P) := by
  unfold AspisV7ExactOneFoldDomains.storedFirstLineX18 AspisV7ExactOneFoldDomains.line18X AspisV7ExactOneFoldDomains.line18Point
  change AspisCircleGroupOrder.X (g^(552691712:Int)) = _
  exact circle_nat_coordinate 552691712 _ _ CirclePower552691712
#print axioms SecondGeometry14X1
theorem SecondGeometry14X2 : AspisV5FriReleasedLineGeometry.storedLine17X ⟨107456,by omega⟩ = (1880838894 : ZMod AspisCircleGroupOrder.P) := by
  unfold AspisV5FriReleasedLineGeometry.storedLine17X AspisV5FriReleasedLineGeometry.storedLine17Point AspisV5FriExactLineDomains.line17Point
  change AspisCircleGroupOrder.X (g^(31641600:Int)) = _
  exact circle_nat_coordinate 31641600 _ _ CirclePower31641600
#print axioms SecondGeometry14X2
end AspisRefine.PinnedArithmetic
