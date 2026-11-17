import AspisPinnedArithmeticSemantic05
import AspisPinnedBoundaryCertificates
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
theorem Semantic05Add27 : (word 46793097 338538807 2004575929 1996895335 0 0 0 0) + (word 0 0 0 0 0 0 0 0) = (word 46793097 338538807 2004575929 1996895335 0 0 0 0) := by
  ext <;> norm_num [word]
theorem Semantic05Add26 : (word 724701857 663278495 589203447 473291775 0 0 0 0) + (word 46793097 338538807 2004575929 1996895335 0 0 0 0) = (word 771494954 1001817302 446295729 322703463 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (2593779376) 446295729 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2470187110) 322703463 2147483647).mpr (by norm_num)
theorem Semantic05Add25 : (word 29314966 1349929851 1184641815 609944675 0 0 0 0) + (word 771494954 1001817302 446295729 322703463 0 0 0 0) = (word 800809920 204263506 1630937544 932648138 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (2351747153) 204263506 2147483647).mpr (by norm_num)
theorem Semantic05Add24 : (word 1109272388 206741735 1843981346 119610519 0 0 0 0) + (word 800809920 204263506 1630937544 932648138 0 0 0 0) = (word 1910082308 411005241 1327435243 1052258657 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (3474918890) 1327435243 2147483647).mpr (by norm_num)
theorem Semantic05Add23 : (word 1503817756 1373295290 39212576 561631953 0 0 0 0) + (word 1910082308 411005241 1327435243 1052258657 0 0 0 0) = (word 1266416417 1784300531 1366647819 1613890610 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (3413900064) 1266416417 2147483647).mpr (by norm_num)
theorem Semantic05Add22 : (word 1463569799 1977635415 1670193850 1584227714 0 0 0 0) + (word 1266416417 1784300531 1366647819 1613890610 0 0 0 0) = (word 582502569 1614452299 889358022 1050634677 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (2729986216) 582502569 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3761935946) 1614452299 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3036841669) 889358022 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3198118324) 1050634677 2147483647).mpr (by norm_num)
theorem Semantic05Add21 : (word 1903992966 692671239 1479340298 1472812781 0 0 0 0) + (word 582502569 1614452299 889358022 1050634677 0 0 0 0) = (word 339011888 159639891 221214673 375963811 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (2486495535) 339011888 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2307123538) 159639891 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2368698320) 221214673 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2523447458) 375963811 2147483647).mpr (by norm_num)
theorem Semantic05Add20 : (word 102421823 1293253536 1246182646 912884502 0 0 0 0) + (word 339011888 159639891 221214673 375963811 0 0 0 0) = (word 441433711 1452893427 1467397319 1288848313 0 0 0 0) := by
  ext <;> norm_num [word]
theorem Semantic05Add19 : (word 1082145414 631793012 956325765 1829555995 0 0 0 0) + (word 441433711 1452893427 1467397319 1288848313 0 0 0 0) = (word 1523579125 2084686439 276239437 970920661 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (2423723084) 276239437 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3118404308) 970920661 2147483647).mpr (by norm_num)
theorem Semantic05Add18 : (word 1066991473 340849524 664080537 499350146 0 0 0 0) + (word 1523579125 2084686439 276239437 970920661 0 0 0 0) = (word 443086951 278052316 940319974 1470270807 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (2590570598) 443086951 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2425535963) 278052316 2147483647).mpr (by norm_num)
theorem Semantic05Add17 : (word 1976626020 1426667652 343763314 833321768 0 0 0 0) + (word 443086951 278052316 940319974 1470270807 0 0 0 0) = (word 272229324 1704719968 1284083288 156108928 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (2419712971) 272229324 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2303592575) 156108928 2147483647).mpr (by norm_num)
theorem Semantic05Add16 : (word 1877155295 138841220 517739387 510007870 0 0 0 0) + (word 272229324 1704719968 1284083288 156108928 0 0 0 0) = (word 1900972 1843561188 1801822675 666116798 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (2149384619) 1900972 2147483647).mpr (by norm_num)
theorem Semantic05Add15 : (word 366626260 292360600 1551052594 264315538 0 0 0 0) + (word 1900972 1843561188 1801822675 666116798 0 0 0 0) = (word 368527232 2135921788 1205391622 930432336 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (3352875269) 1205391622 2147483647).mpr (by norm_num)
theorem Semantic05Add14 : (word 1632174621 56965432 1421684511 2032552766 0 0 0 0) + (word 368527232 2135921788 1205391622 930432336 0 0 0 0) = (word 2000701853 45403573 479592486 815501455 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (2192887220) 45403573 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2627076133) 479592486 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2962985102) 815501455 2147483647).mpr (by norm_num)
theorem Semantic05Add13 : (word 629577782 1011650797 1486958273 302434385 0 0 0 0) + (word 2000701853 45403573 479592486 815501455 0 0 0 0) = (word 482795988 1057054370 1966550759 1117935840 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (2630279635) 482795988 2147483647).mpr (by norm_num)
theorem Semantic05Add12 : (word 512857307 49993290 1105560529 1059292775 0 0 0 0) + (word 482795988 1057054370 1966550759 1117935840 0 0 0 0) = (word 995653295 1107047660 924627641 29744968 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (3072111288) 924627641 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2177228615) 29744968 2147483647).mpr (by norm_num)
theorem Semantic05Add11 : (word 898647770 154163641 1941488179 2108153866 0 0 0 0) + (word 995653295 1107047660 924627641 29744968 0 0 0 0) = (word 1894301065 1261211301 718632173 2137898834 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (2866115820) 718632173 2147483647).mpr (by norm_num)
theorem Semantic05Add10 : (word 1236830234 1108532344 1957168732 492556191 0 0 0 0) + (word 1894301065 1261211301 718632173 2137898834 0 0 0 0) = (word 983647652 222259998 528317258 482971378 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (3131131299) 983647652 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2369743645) 222259998 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2675800905) 528317258 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2630455025) 482971378 2147483647).mpr (by norm_num)
theorem Semantic05Add09 : (word 1551838769 1565535422 1338886154 1662701808 0 0 0 0) + (word 983647652 222259998 528317258 482971378 0 0 0 0) = (word 388002774 1787795420 1867203412 2145673186 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (2535486421) 388002774 2147483647).mpr (by norm_num)
theorem Semantic05Add08 : (word 770404432 869635242 718870198 1272507825 0 0 0 0) + (word 388002774 1787795420 1867203412 2145673186 0 0 0 0) = (word 1158407206 509947015 438589963 1270697364 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (2657430662) 509947015 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2586073610) 438589963 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3418181011) 1270697364 2147483647).mpr (by norm_num)
theorem Semantic05Add07 : (word 182301325 2000829149 197512126 181689095 0 0 0 0) + (word 1158407206 509947015 438589963 1270697364 0 0 0 0) = (word 1340708531 363292517 636102089 1452386459 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (2510776164) 363292517 2147483647).mpr (by norm_num)
theorem Semantic05Add06 : (word 679641430 1074864733 993485513 371890261 0 0 0 0) + (word 1340708531 363292517 636102089 1452386459 0 0 0 0) = (word 2020349961 1438157250 1629587602 1824276720 0 0 0 0) := by
  ext <;> norm_num [word]
theorem Semantic05Add05 : (word 1792388858 1863478345 1463401935 766415679 0 0 0 0) + (word 2020349961 1438157250 1629587602 1824276720 0 0 0 0) = (word 1665255172 1154151948 945505890 443208752 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (3812738819) 1665255172 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3301635595) 1154151948 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3092989537) 945505890 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2590692399) 443208752 2147483647).mpr (by norm_num)
theorem Semantic05Add04 : (word 190589753 2026444312 1976160791 1008945614 0 0 0 0) + (word 1665255172 1154151948 945505890 443208752 0 0 0 0) = (word 1855844925 1033112613 774183034 1452154366 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (3180596260) 1033112613 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2921666681) 774183034 2147483647).mpr (by norm_num)
theorem Semantic05Add03 : (word 362503172 928870141 1845170521 1851037312 0 0 0 0) + (word 1855844925 1033112613 774183034 1452154366 0 0 0 0) = (word 70864450 1961982754 471869908 1155708031 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (2218348097) 70864450 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2619353555) 471869908 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3303191678) 1155708031 2147483647).mpr (by norm_num)
theorem Semantic05Add02 : (word 836365668 1861677382 1391553093 1966579410 0 0 0 0) + (word 70864450 1961982754 471869908 1155708031 0 0 0 0) = (word 907230118 1676176489 1863423001 974803794 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (3823660136) 1676176489 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3122287441) 974803794 2147483647).mpr (by norm_num)
theorem Semantic05Add01 : (word 1516049228 1509964646 762684979 996440379 0 0 0 0) + (word 907230118 1676176489 1863423001 974803794 0 0 0 0) = (word 275795699 1038657488 478624333 1971244173 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (2423279346) 275795699 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3186141135) 1038657488 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2626107980) 478624333 2147483647).mpr (by norm_num)
theorem Semantic05Add00 : (word 1150129705 422688344 1435606827 1731073319 0 0 0 0) + (word 275795699 1038657488 478624333 1971244173 0 0 0 0) = (word 1425925404 1461345832 1914231160 1554833845 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (3702317492) 1554833845 2147483647).mpr (by norm_num)
theorem Semantic05BoundaryCell : (word 1150129705 422688344 1435606827 1731073319 0 0 0 0) + (word 1425925404 1461345832 1914231160 1554833845 0 0 0 0) = (word 428571462 1884034176 1202354340 1138423517 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (2576055109) 428571462 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3349837987) 1202354340 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3285907164) 1138423517 2147483647).mpr (by norm_num)
attribute [local irreducible] word
theorem Semantic05Sum28 : Semantic05Tail28.sum = (word 0 0 0 0 0 0 0 0) := by rw [Semantic05Tail28,List.sum_nil,word]; rfl
theorem Semantic05Sum27 : Semantic05Tail27.sum = (word 46793097 338538807 2004575929 1996895335 0 0 0 0) := by
  rw [Semantic05Tail27]
  exact sum_step _ _ _ _ Semantic05Sum28 Semantic05Add27
theorem Semantic05Sum26 : Semantic05Tail26.sum = (word 771494954 1001817302 446295729 322703463 0 0 0 0) := by
  rw [Semantic05Tail26]
  exact sum_step _ _ _ _ Semantic05Sum27 Semantic05Add26
theorem Semantic05Sum25 : Semantic05Tail25.sum = (word 800809920 204263506 1630937544 932648138 0 0 0 0) := by
  rw [Semantic05Tail25]
  exact sum_step _ _ _ _ Semantic05Sum26 Semantic05Add25
theorem Semantic05Sum24 : Semantic05Tail24.sum = (word 1910082308 411005241 1327435243 1052258657 0 0 0 0) := by
  rw [Semantic05Tail24]
  exact sum_step _ _ _ _ Semantic05Sum25 Semantic05Add24
theorem Semantic05Sum23 : Semantic05Tail23.sum = (word 1266416417 1784300531 1366647819 1613890610 0 0 0 0) := by
  rw [Semantic05Tail23]
  exact sum_step _ _ _ _ Semantic05Sum24 Semantic05Add23
theorem Semantic05Sum22 : Semantic05Tail22.sum = (word 582502569 1614452299 889358022 1050634677 0 0 0 0) := by
  rw [Semantic05Tail22]
  exact sum_step _ _ _ _ Semantic05Sum23 Semantic05Add22
theorem Semantic05Sum21 : Semantic05Tail21.sum = (word 339011888 159639891 221214673 375963811 0 0 0 0) := by
  rw [Semantic05Tail21]
  exact sum_step _ _ _ _ Semantic05Sum22 Semantic05Add21
theorem Semantic05Sum20 : Semantic05Tail20.sum = (word 441433711 1452893427 1467397319 1288848313 0 0 0 0) := by
  rw [Semantic05Tail20]
  exact sum_step _ _ _ _ Semantic05Sum21 Semantic05Add20
theorem Semantic05Sum19 : Semantic05Tail19.sum = (word 1523579125 2084686439 276239437 970920661 0 0 0 0) := by
  rw [Semantic05Tail19]
  exact sum_step _ _ _ _ Semantic05Sum20 Semantic05Add19
theorem Semantic05Sum18 : Semantic05Tail18.sum = (word 443086951 278052316 940319974 1470270807 0 0 0 0) := by
  rw [Semantic05Tail18]
  exact sum_step _ _ _ _ Semantic05Sum19 Semantic05Add18
theorem Semantic05Sum17 : Semantic05Tail17.sum = (word 272229324 1704719968 1284083288 156108928 0 0 0 0) := by
  rw [Semantic05Tail17]
  exact sum_step _ _ _ _ Semantic05Sum18 Semantic05Add17
theorem Semantic05Sum16 : Semantic05Tail16.sum = (word 1900972 1843561188 1801822675 666116798 0 0 0 0) := by
  rw [Semantic05Tail16]
  exact sum_step _ _ _ _ Semantic05Sum17 Semantic05Add16
theorem Semantic05Sum15 : Semantic05Tail15.sum = (word 368527232 2135921788 1205391622 930432336 0 0 0 0) := by
  rw [Semantic05Tail15]
  exact sum_step _ _ _ _ Semantic05Sum16 Semantic05Add15
theorem Semantic05Sum14 : Semantic05Tail14.sum = (word 2000701853 45403573 479592486 815501455 0 0 0 0) := by
  rw [Semantic05Tail14]
  exact sum_step _ _ _ _ Semantic05Sum15 Semantic05Add14
theorem Semantic05Sum13 : Semantic05Tail13.sum = (word 482795988 1057054370 1966550759 1117935840 0 0 0 0) := by
  rw [Semantic05Tail13]
  exact sum_step _ _ _ _ Semantic05Sum14 Semantic05Add13
theorem Semantic05Sum12 : Semantic05Tail12.sum = (word 995653295 1107047660 924627641 29744968 0 0 0 0) := by
  rw [Semantic05Tail12]
  exact sum_step _ _ _ _ Semantic05Sum13 Semantic05Add12
theorem Semantic05Sum11 : Semantic05Tail11.sum = (word 1894301065 1261211301 718632173 2137898834 0 0 0 0) := by
  rw [Semantic05Tail11]
  exact sum_step _ _ _ _ Semantic05Sum12 Semantic05Add11
theorem Semantic05Sum10 : Semantic05Tail10.sum = (word 983647652 222259998 528317258 482971378 0 0 0 0) := by
  rw [Semantic05Tail10]
  exact sum_step _ _ _ _ Semantic05Sum11 Semantic05Add10
theorem Semantic05Sum9 : Semantic05Tail9.sum = (word 388002774 1787795420 1867203412 2145673186 0 0 0 0) := by
  rw [Semantic05Tail9]
  exact sum_step _ _ _ _ Semantic05Sum10 Semantic05Add09
theorem Semantic05Sum8 : Semantic05Tail8.sum = (word 1158407206 509947015 438589963 1270697364 0 0 0 0) := by
  rw [Semantic05Tail8]
  exact sum_step _ _ _ _ Semantic05Sum9 Semantic05Add08
theorem Semantic05Sum7 : Semantic05Tail7.sum = (word 1340708531 363292517 636102089 1452386459 0 0 0 0) := by
  rw [Semantic05Tail7]
  exact sum_step _ _ _ _ Semantic05Sum8 Semantic05Add07
theorem Semantic05Sum6 : Semantic05Tail6.sum = (word 2020349961 1438157250 1629587602 1824276720 0 0 0 0) := by
  rw [Semantic05Tail6]
  exact sum_step _ _ _ _ Semantic05Sum7 Semantic05Add06
theorem Semantic05Sum5 : Semantic05Tail5.sum = (word 1665255172 1154151948 945505890 443208752 0 0 0 0) := by
  rw [Semantic05Tail5]
  exact sum_step _ _ _ _ Semantic05Sum6 Semantic05Add05
theorem Semantic05Sum4 : Semantic05Tail4.sum = (word 1855844925 1033112613 774183034 1452154366 0 0 0 0) := by
  rw [Semantic05Tail4]
  exact sum_step _ _ _ _ Semantic05Sum5 Semantic05Add04
theorem Semantic05Sum3 : Semantic05Tail3.sum = (word 70864450 1961982754 471869908 1155708031 0 0 0 0) := by
  rw [Semantic05Tail3]
  exact sum_step _ _ _ _ Semantic05Sum4 Semantic05Add03
theorem Semantic05Sum2 : Semantic05Tail2.sum = (word 907230118 1676176489 1863423001 974803794 0 0 0 0) := by
  rw [Semantic05Tail2]
  exact sum_step _ _ _ _ Semantic05Sum3 Semantic05Add02
theorem Semantic05Sum1 : Semantic05Tail1.sum = (word 275795699 1038657488 478624333 1971244173 0 0 0 0) := by
  rw [Semantic05Tail1]
  exact sum_step _ _ _ _ Semantic05Sum2 Semantic05Add01
theorem Semantic05Sum0 : Semantic05Tail0.sum = (word 1425925404 1461345832 1914231160 1554833845 0 0 0 0) := by
  rw [Semantic05Tail0]
  exact sum_step _ _ _ _ Semantic05Sum1 Semantic05Add00
theorem Semantic05Boundary : (AspisR1.OpeningPolynomialView.polynomial Semantic05Coefficients).eval 0 +
    (AspisR1.OpeningPolynomialView.polynomial Semantic05Coefficients).eval 1 = (word 428571462 1884034176 1202354340 1138423517 0 0 0 0) := by
  rw [polynomial_zero,polynomial_one,Semantic05Spine,Semantic05Sum0]
  exact Semantic05BoundaryCell
#print axioms Semantic05Boundary
end AspisRefine.PinnedArithmetic
