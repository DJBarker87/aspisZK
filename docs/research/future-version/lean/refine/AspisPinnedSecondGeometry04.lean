import AspisPinnedSecondGeometry03
import AspisPinnedQueryDecode
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AspisCircleGroupOrder
theorem CirclePower24 : (g^(24:Nat)).val = (582862331,1771841829) := by
  exact circle_power_even 12 3650401 742976494 582862331 1771841829 CirclePower12 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-552000745209071235) 582862331 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (5424324273348188) 1771841829 2147483647).mpr (by norm_num))
theorem CirclePower48 : (g^(48:Nat)).val = (1179671875,1031913030) := by
  exact circle_power_even 24 582862331 1771841829 1179671875 1031913030 CirclePower24 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-2799694970095311680) 1179671875 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2065479717228486798) 1031913030 2147483647).mpr (by norm_num))
theorem CirclePower49 : (g^(49:Nat)).val = (173329971,658630173) := by
  exact circle_power_odd 48 1179671875 1031913030 173329971 658630173 CirclePower48 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1308477919988409940) 173329971 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1495837886824404185) 658630173 2147483647).mpr (by norm_num))
theorem CirclePower98 : (g^(98:Nat)).val = (1757883680,2146872443) := by
  exact circle_power_even 49 173329971 658630173 1757883680 2146872443 CirclePower49 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-403750425939149088) 1757883680 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (228320697571629966) 2146872443 2147483647).mpr (by norm_num))
theorem CirclePower196 : (g^(196:Nat)).val = (183649925,520581699) := by
  exact circle_power_even 98 1757883680 2146872443 183649925 520581699 CirclePower98 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1518906254102445849) 183649925 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (7547904061182860480) 520581699 2147483647).mpr (by norm_num))
theorem CirclePower197 : (g^(197:Nat)).val = (929859587,264346242) := by
  exact circle_power_odd 196 183649925 520581699 929859587 264346242 CirclePower196 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-660103748802127427) 929859587 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (232870277234226673) 264346242 2147483647).mpr (by norm_num))
theorem CirclePower394 : (g^(394:Nat)).val = (1502978530,1510529028) := by
  exact circle_power_even 197 929859587 264346242 1502978530 1510529028 CirclePower197 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (794759915876288005) 1502978530 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (491609774822244108) 1510529028 2147483647).mpr (by norm_num))
theorem CirclePower395 : (g^(395:Nat)).val = (168348602,731130525) := by
  exact circle_power_odd 394 1502978530 1510529028 168348602 731130525 CirclePower394 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1915368663482740984) 168348602 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1905794548776218246) 731130525 2147483647).mpr (by norm_num))
theorem CirclePower790 : (g^(790:Nat)).val = (1293141798,1132989962) := by
  exact circle_power_even 395 168348602 731130525 1293141798 1132989962 CirclePower395 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-506210592791421221) 1293141798 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (246169603526552100) 1132989962 2147483647).mpr (by norm_num))
theorem CirclePower1580 : (g^(1580:Nat)).val = (1777586327,2097694307) := by
  exact circle_power_even 790 1293141798 1132989962 1777586327 2097694307 CirclePower790 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (388549455741911360) 1777586327 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2930233353153263352) 2097694307 2147483647).mpr (by norm_num))
theorem CirclePower1581 : (g^(1581:Nat)).val = (880861169,223375486) := by
  exact circle_power_odd 1580 1777586327 2097694307 880861169 223375486 CirclePower1580 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-2659901178760619007) 880861169 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2254000483234532735) 223375486 2147483647).mpr (by norm_num))
theorem CirclePower3162 : (g^(3162:Nat)).val = (1692266795,1851489305) := by
  exact circle_power_even 1581 880861169 223375486 1692266795 1851489305 CirclePower1581 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (726019791306310365) 1692266795 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (393525583447806268) 1851489305 2147483647).mpr (by norm_num))
theorem CirclePower6324 : (g^(6324:Nat)).val = (1574473153,1266313233) := by
  exact circle_power_even 3162 1692266795 1851489305 1574473153 1266313233 CirclePower3162 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-564245741069811000) 1574473153 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (6266427744298254950) 1266313233 2147483647).mpr (by norm_num))
theorem CirclePower12648 : (g^(12648:Nat)).val = (100175801,177268520) := by
  exact circle_power_even 6324 1574473153 1266313233 100175801 177268520 CirclePower6324 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (875416505446849120) 100175801 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3987552377294267298) 177268520 2147483647).mpr (by norm_num))
theorem CirclePower12649 : (g^(12649:Nat)).val = (1057460543,299350981) := by
  exact circle_power_odd 12648 100175801 177268520 1057460543 299350981 CirclePower12648 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-224778579005360358) 1057460543 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (127024100401032263) 299350981 2147483647).mpr (by norm_num))
theorem CirclePower25298 : (g^(25298:Nat)).val = (1237828058,2000424418) := by
  exact circle_power_even 12649 1057460543 299350981 1237828058 2000424418 CirclePower12649 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1028611790176192488) 1237828058 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (633103701831685366) 2000424418 2147483647).mpr (by norm_num))
theorem CirclePower25299 : (g^(25299:Nat)).val = (871978535,1503062860) := by
  exact circle_power_odd 25298 1237828058 2000424418 871978535 1503062860 CirclePower25298 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-2536561810566237898) 871978535 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1569580616385978570) 1503062860 2147483647).mpr (by norm_num))
theorem CirclePower50598 : (g^(50598:Nat)).val = (669884562,2091650157) := by
  exact circle_power_even 25299 871978535 1503062860 669884562 2091650157 CirclePower25299 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1498851395610633375) 669884562 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2621277101351420200) 2091650157 2147483647).mpr (by norm_num))
theorem CirclePower101196 : (g^(101196:Nat)).val = (1996403843,1231038927) := by
  exact circle_power_even 50598 669884562 2091650157 1996403843 1231038927 CirclePower50598 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-3926255052872192805) 1996403843 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2802328298558352468) 1231038927 2147483647).mpr (by norm_num))
theorem CirclePower101197 : (g^(101197:Nat)).val = (1271414695,50926151) := by
  exact circle_power_odd 101196 1996403843 1231038927 1271414695 50926151 CirclePower101196 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1560971910016426235) 1271414695 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2531463678868713643) 50926151 2147483647).mpr (by norm_num))
theorem CirclePower202394 : (g^(202394:Nat)).val = (390268319,425519979) := by
  exact circle_power_even 101197 1271414695 50926151 390268319 425519979 CirclePower101197 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1613901853806268224) 390268319 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (129496513482377890) 425519979 2147483647).mpr (by norm_num))
theorem CirclePower404788 : (g^(404788:Nat)).val = (254256059,534286597) := by
  exact circle_power_even 202394 390268319 425519979 254256059 534286597 CirclePower202394 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-28757891713074680) 254256059 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (332133933810490602) 534286597 2147483647).mpr (by norm_num))
theorem CirclePower809576 : (g^(809576:Nat)).val = (1861878397,471905980) := by
  exact circle_power_even 404788 254256059 534286597 1861878397 471905980 CirclePower404788 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-220816024195628928) 1861878397 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (271691209059482446) 471905980 2147483647).mpr (by norm_num))
theorem CirclePower1619152 : (g^(1619152:Nat)).val = (1354996547,583237261) := by
  exact circle_power_even 809576 1861878397 471905980 1354996547 583237261 CirclePower809576 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3243895911255529209) 1354996547 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1757263099154228120) 583237261 2147483647).mpr (by norm_num))
theorem CirclePower3238304 : (g^(3238304:Nat)).val = (1919140112,71277050) := by
  exact circle_power_even 1619152 1354996547 583237261 1919140112 71277050 CirclePower1619152 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1495849939763141088) 1919140112 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1580568949473475534) 71277050 2147483647).mpr (by norm_num))
theorem CirclePower6476608 : (g^(6476608:Nat)).val = (342244677,890379448) := by
  exact circle_power_even 3238304 1919140112 71277050 342244677 890379448 CirclePower3238304 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3678018351630670044) 342244677 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (273581291440059200) 890379448 2147483647).mpr (by norm_num))
theorem CirclePower12953216 : (g^(12953216:Nat)).val = (1506570959,1895668693) := by
  exact circle_power_even 6476608 342244677 890379448 1506570959 1895668693 CirclePower6476608 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-675644142485950375) 1506570959 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (609455253176396592) 1895668693 2147483647).mpr (by norm_num))
theorem CirclePower25906432 : (g^(25906432:Nat)).val = (885601070,753751613) := by
  exact circle_power_even 12953216 1506570959 1895668693 885601070 753751613 CirclePower12953216 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1323803739118148568) 885601070 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (5711918801518573174) 753751613 2147483647).mpr (by norm_num))
theorem CirclePower51812864 : (g^(51812864:Nat)).val = (1551377463,243228494) := by
  exact circle_power_even 25906432 885601070 753751613 1551377463 243228494 CirclePower25906432 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (216147761085043131) 1551377463 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1335046469974051820) 243228494 2147483647).mpr (by norm_num))
theorem CirclePower103625728 : (g^(103625728:Nat)).val = (117002568,194720651) := by
  exact circle_power_even 51812864 1551377463 243228494 117002568 194720651 CirclePower51812864 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2347611932410808333) 117002568 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (754678407902061444) 194720651 2147483647).mpr (by norm_num))
theorem CirclePower207251456 : (g^(207251456:Nat)).val = (813683449,127186839) := by
  exact circle_power_even 103625728 117002568 194720651 813683449 127186839 CirclePower103625728 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-24226531007269177) 813683449 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (45565632419263536) 127186839 2147483647).mpr (by norm_num))
theorem CirclePower88 : (g^(88:Nat)).val = (611478089,464063968) := by
  exact circle_power_even 44 621742329 545390881 611478089 464063968 CirclePower44 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (89112310592388080) 611478089 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (678185193136603698) 464063968 2147483647).mpr (by norm_num))
theorem CirclePower176 : (g^(176:Nat)).val = (1326093758,824702110) := by
  exact circle_power_even 88 611478089 464063968 1326093758 824702110 CirclePower88 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (158550086931186897) 1326093758 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (567529896652794304) 824702110 2147483647).mpr (by norm_num))
theorem CirclePower177 : (g^(177:Nat)).val = (1360111873,1045548151) := by
  exact circle_power_odd 176 1326093758 824702110 1360111873 1045548151 CirclePower176 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1045732023280859014) 1360111873 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1681502565199905054) 1045548151 2147483647).mpr (by norm_num))
theorem CirclePower354 : (g^(354:Nat)).val = (1847155883,1096249344) := by
  exact circle_power_even 177 1360111873 1045548151 1847155883 1096249344 CirclePower177 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (756733371016049328) 1847155883 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2844124907936593646) 1096249344 2147483647).mpr (by norm_num))
theorem CirclePower708 : (g^(708:Nat)).val = (457829643,1941425476) := by
  exact circle_power_even 354 1847155883 1096249344 457829643 1941425476 CirclePower354 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2210222231881079353) 457829643 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (4049886850008981504) 1941425476 2147483647).mpr (by norm_num))
theorem CirclePower709 : (g^(709:Nat)).val = (77878427,894804137) := by
  exact circle_power_odd 708 457829643 1941425476 77878427 894804137 CirclePower708 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-2461750456125743462) 77878427 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (580533404126720141) 894804137 2147483647).mpr (by norm_num))
theorem CirclePower1418 : (g^(1418:Nat)).val = (896687158,1803927709) := by
  exact circle_power_even 709 77878427 894804137 896687158 1803927709 CirclePower709 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-794609394200320440) 896687158 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (139371877325304998) 1803927709 2147483647).mpr (by norm_num))
theorem CirclePower1419 : (g^(1419:Nat)).val = (916618550,2075583011) := by
  exact circle_power_odd 1418 896687158 1803927709 916618550 2075583011 CirclePower1418 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-2287401661055929191) 916618550 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1137009921484124452) 2075583011 2147483647).mpr (by norm_num))
theorem CirclePower2838 : (g^(2838:Nat)).val = (701456029,736492680) := by
  exact circle_power_even 1419 916618550 2075583011 701456029 736492680 CirclePower1419 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-3467855269347723621) 701456029 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3805035779894908100) 736492680 2147483647).mpr (by norm_num))
theorem CirclePower5676 : (g^(5676:Nat)).val = (2030807474,1311322457) := by
  exact circle_power_even 2838 701456029 736492680 2030807474 1311322457 CirclePower2838 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-50380907073133559) 2030807474 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1033234461400735440) 1311322457 2147483647).mpr (by norm_num))
theorem CirclePower5677 : (g^(5677:Nat)).val = (1961669559,635197942) := by
  exact circle_power_odd 5676 2030807474 1311322457 1961669559 635197942 CirclePower5676 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1662772375179794163) 1961669559 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2575087889891410016) 635197942 2147483647).mpr (by norm_num))
theorem CirclePower11354 : (g^(11354:Nat)).val = (885018761,1502743454) := by
  exact circle_power_even 5677 1961669559 635197942 885018761 1502743454 CirclePower5677 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3444671033186219117) 885018761 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2492096933521695156) 1502743454 2147483647).mpr (by norm_num))
theorem CirclePower22708 : (g^(22708:Nat)).val = (1227265891,208076646) := by
  exact circle_power_even 11354 885018761 1502743454 1227265891 208076646 CirclePower11354 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1474979681217874995) 1227265891 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2659912299519880988) 208076646 2147483647).mpr (by norm_num))
theorem CirclePower45416 : (g^(45416:Nat)).val = (1433403696,627626674) := by
  exact circle_power_even 22708 1227265891 208076646 1433403696 627626674 CirclePower22708 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1462885676601414565) 1433403696 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (510730740698963172) 627626674 2147483647).mpr (by norm_num))
theorem CirclePower45417 : (g^(45417:Nat)).val = (1163057339,1022824174) := by
  exact circle_power_odd 45416 1433403696 627626674 1163057339 1022824174 CirclePower45416 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-795838040195359310) 1163057339 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1817572834915151156) 1022824174 2147483647).mpr (by norm_num))
theorem CirclePower90834 : (g^(90834:Nat)).val = (94846915,413316812) := by
  exact circle_power_even 45417 1163057339 1022824174 94846915 413316812 CirclePower45417 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (306533082882978645) 94846915 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2379206324154625972) 413316812 2147483647).mpr (by norm_num))
theorem CirclePower90835 : (g^(90835:Nat)).val = (1135536336,1975052239) := by
  exact circle_power_odd 90834 94846915 413316812 1135536336 1975052239 CirclePower90834 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-524090604070974446) 1135536336 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (120267010421709669) 1975052239 2147483647).mpr (by norm_num))
theorem CirclePower181670 : (g^(181670:Nat)).val = (612853624,1686318592) := by
  exact circle_power_even 90835 1135536336 1975052239 612853624 1686318592 CirclePower90835 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-2611388576402608225) 612853624 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (4485487165765312608) 1686318592 2147483647).mpr (by norm_num))
theorem CirclePower363340 : (g^(363340:Nat)).val = (698155871,123572501) := by
  exact circle_power_even 181670 612853624 1686318592 698155871 123572501 CirclePower181670 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-2468080829274929088) 698155871 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2066932920651554816) 123572501 2147483647).mpr (by norm_num))
theorem CirclePower363341 : (g^(363341:Nat)).val = (394606824,2066007595) := by
  exact circle_power_odd 363340 698155871 123572501 394606824 2066007595 CirclePower363340 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-156691390869367581) 394606824 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (885269898972007835) 2066007595 2147483647).mpr (by norm_num))
theorem CirclePower726682 : (g^(726682:Nat)).val = (1141996214,424250130) := by
  exact circle_power_even 363341 394606824 2066007595 1141996214 424250130 CirclePower363341 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-4112672837050317049) 1141996214 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1630521390845656560) 424250130 2147483647).mpr (by norm_num))
theorem CirclePower1453364 : (g^(1453364:Nat)).val = (912333904,812118368) := by
  exact circle_power_even 726682 1141996214 424250130 912333904 812118368 CirclePower726682 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1124167179985316896) 912333904 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (968984084498015640) 812118368 2147483647).mpr (by norm_num))
theorem CirclePower2906728 : (g^(2906728:Nat)).val = (498574624,296026781) := by
  exact circle_power_even 1453364 912333904 812118368 498574624 296026781 CirclePower1453364 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (172816908744897792) 498574624 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1481846242375097344) 296026781 2147483647).mpr (by norm_num))
theorem CirclePower5813456 : (g^(5813456:Nat)).val = (173081754,1967550408) := by
  exact circle_power_even 2906728 498574624 296026781 173081754 1967550408 CirclePower2906728 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (160944800627519415) 173081754 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (295182882062010688) 1967550408 2147483647).mpr (by norm_num))
theorem CirclePower11626912 : (g^(11626912:Nat)).val = (1690046790,1001665451) := by
  exact circle_power_even 5813456 173081754 1967550408 1690046790 1001665451 CirclePower5813456 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-3841297314453249948) 1690046790 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (681094151400111264) 1001665451 2147483647).mpr (by norm_num))
theorem CirclePower23253824 : (g^(23253824:Nat)).val = (1048747240,1854536116) := by
  exact circle_power_even 11626912 1690046790 1001665451 1048747240 1854536116 CirclePower11626912 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1852924476662270699) 1048747240 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3385722960232904580) 1854536116 2147483647).mpr (by norm_num))
theorem CirclePower46507648 : (g^(46507648:Nat)).val = (1956986639,959395691) := by
  exact circle_power_even 23253824 1048747240 1854536116 1956986639 959395691 CirclePower23253824 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-2339433432140747856) 1956986639 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3889879266270639680) 959395691 2147483647).mpr (by norm_num))
theorem CirclePower93015296 : (g^(93015296:Nat)).val = (911570178,1089889039) := by
  exact circle_power_even 46507648 1956986639 959395691 911570178 1089889039 CirclePower46507648 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2909356613315148840) 911570178 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3755049097602345098) 1089889039 2147483647).mpr (by norm_num))
theorem CirclePower186030592 : (g^(186030592:Nat)).val = (801001366,226616273) := by
  exact circle_power_even 93015296 911570178 1089889039 801001366 226616273 CirclePower93015296 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-356897927913391837) 801001366 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1987020690562957884) 226616273 2147483647).mpr (by norm_num))
theorem CirclePower372061184 : (g^(372061184:Nat)).val = (1114215060,1898022049) := by
  exact circle_power_even 186030592 801001366 226616273 1114215060 1898022049 CirclePower186030592 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (590248253145455427) 1114215060 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (363039888461657836) 1898022049 2147483647).mpr (by norm_num))
theorem CirclePower744122368 : (g^(744122368:Nat)).val = (127186839,1333800198) := by
  exact circle_power_even 372061184 1114215060 1898022049 127186839 1333800198 CirclePower372061184 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-2361012498559354801) 127186839 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (4229609502415715880) 1333800198 2147483647).mpr (by norm_num))
theorem CirclePower414502912 : (g^(414502912:Nat)).val = (1721215010,168922505) := by
  exact circle_power_even 207251456 813683449 127186839 1721215010 168922505 CirclePower207251456 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (645904263161723680) 1721215010 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (206979651649855422) 168922505 2147483647).mpr (by norm_num))
theorem SecondGeometry04X0 : AspisV7ExactOneFoldDomains.storedFirstLineX18 ⟨208152,by omega⟩ = (813683449 : ZMod AspisCircleGroupOrder.P) := by
  unfold AspisV7ExactOneFoldDomains.storedFirstLineX18 AspisV7ExactOneFoldDomains.line18X AspisV7ExactOneFoldDomains.line18Point
  change AspisCircleGroupOrder.X (g^(207251456:Int)) = _
  exact circle_nat_coordinate 207251456 _ _ CirclePower207251456
#print axioms SecondGeometry04X0
theorem SecondGeometry04X1 : AspisV7ExactOneFoldDomains.storedFirstLineX18 ⟨208154,by omega⟩ = (127186839 : ZMod AspisCircleGroupOrder.P) := by
  unfold AspisV7ExactOneFoldDomains.storedFirstLineX18 AspisV7ExactOneFoldDomains.line18X AspisV7ExactOneFoldDomains.line18Point
  change AspisCircleGroupOrder.X (g^(744122368:Int)) = _
  exact circle_nat_coordinate 744122368 _ _ CirclePower744122368
#print axioms SecondGeometry04X1
theorem SecondGeometry04X2 : AspisV5FriReleasedLineGeometry.storedLine17X ⟨104076,by omega⟩ = (1721215010 : ZMod AspisCircleGroupOrder.P) := by
  unfold AspisV5FriReleasedLineGeometry.storedLine17X AspisV5FriReleasedLineGeometry.storedLine17Point AspisV5FriExactLineDomains.line17Point
  change AspisCircleGroupOrder.X (g^(414502912:Int)) = _
  exact circle_nat_coordinate 414502912 _ _ CirclePower414502912
#print axioms SecondGeometry04X2
end AspisRefine.PinnedArithmetic
