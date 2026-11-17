import AspisPinnedArithmeticSemantic07
import AspisPinnedBoundaryCertificates
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
theorem Semantic07Add27 : (word 1615242411 84417731 1298373659 1905429711 0 0 0 0) + (word 0 0 0 0 0 0 0 0) = (word 1615242411 84417731 1298373659 1905429711 0 0 0 0) := by
  ext <;> norm_num [word]
theorem Semantic07Add26 : (word 1818394226 1833520017 851826522 843879552 0 0 0 0) + (word 1615242411 84417731 1298373659 1905429711 0 0 0 0) = (word 1286152990 1917937748 2716534 601825616 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (3433636637) 1286152990 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2150200181) 2716534 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2749309263) 601825616 2147483647).mpr (by norm_num)
theorem Semantic07Add25 : (word 7573269 520954101 642012173 1779066710 0 0 0 0) + (word 1286152990 1917937748 2716534 601825616 0 0 0 0) = (word 1293726259 291408202 644728707 233408679 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (2438891849) 291408202 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2380892326) 233408679 2147483647).mpr (by norm_num)
theorem Semantic07Add24 : (word 1295677263 1928114681 323872920 907080793 0 0 0 0) + (word 1293726259 291408202 644728707 233408679 0 0 0 0) = (word 441919875 72039236 968601627 1140489472 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (2589403522) 441919875 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2219522883) 72039236 2147483647).mpr (by norm_num)
theorem Semantic07Add23 : (word 2003613167 1572957737 1504829318 1833295296 0 0 0 0) + (word 441919875 72039236 968601627 1140489472 0 0 0 0) = (word 298049395 1644996973 325947298 826301121 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (2445533042) 298049395 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2473430945) 325947298 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2973784768) 826301121 2147483647).mpr (by norm_num)
theorem Semantic07Add22 : (word 1599576339 1807046506 1132561045 746036202 0 0 0 0) + (word 298049395 1644996973 325947298 826301121 0 0 0 0) = (word 1897625734 1304559832 1458508343 1572337323 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (3452043479) 1304559832 2147483647).mpr (by norm_num)
theorem Semantic07Add21 : (word 351354606 1462844177 1186749758 627528681 0 0 0 0) + (word 1897625734 1304559832 1458508343 1572337323 0 0 0 0) = (word 101496693 619920362 497774454 52382357 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (2248980340) 101496693 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2767404009) 619920362 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2645258101) 497774454 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2199866004) 52382357 2147483647).mpr (by norm_num)
theorem Semantic07Add20 : (word 267077678 1115348531 1683779904 285854876 0 0 0 0) + (word 101496693 619920362 497774454 52382357 0 0 0 0) = (word 368574371 1735268893 34070711 338237233 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (2181554358) 34070711 2147483647).mpr (by norm_num)
theorem Semantic07Add19 : (word 1282330808 1661327974 1968839366 1502856270 0 0 0 0) + (word 368574371 1735268893 34070711 338237233 0 0 0 0) = (word 1650905179 1249113220 2002910077 1841093503 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (3396596867) 1249113220 2147483647).mpr (by norm_num)
theorem Semantic07Add18 : (word 2126126311 1985953020 1740592441 1944629575 0 0 0 0) + (word 1650905179 1249113220 2002910077 1841093503 0 0 0 0) = (word 1629547843 1087582593 1596018871 1638239431 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (3777031490) 1629547843 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3235066240) 1087582593 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3743502518) 1596018871 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3785723078) 1638239431 2147483647).mpr (by norm_num)
theorem Semantic07Add17 : (word 1636466547 1085092764 2043039656 551838052 0 0 0 0) + (word 1629547843 1087582593 1596018871 1638239431 0 0 0 0) = (word 1118530743 25191710 1491574880 42593836 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (3266014390) 1118530743 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2172675357) 25191710 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3639058527) 1491574880 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2190077483) 42593836 2147483647).mpr (by norm_num)
theorem Semantic07Add16 : (word 297599923 1037637049 1255194910 759558859 0 0 0 0) + (word 1118530743 25191710 1491574880 42593836 0 0 0 0) = (word 1416130666 1062828759 599286143 802152695 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (2746769790) 599286143 2147483647).mpr (by norm_num)
theorem Semantic07Add15 : (word 1644677153 1543832673 1612974658 1134692933 0 0 0 0) + (word 1416130666 1062828759 599286143 802152695 0 0 0 0) = (word 913324172 459177785 64777154 1936845628 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (3060807819) 913324172 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2606661432) 459177785 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2212260801) 64777154 2147483647).mpr (by norm_num)
theorem Semantic07Add14 : (word 643674845 1665370124 1437512929 494563189 0 0 0 0) + (word 913324172 459177785 64777154 1936845628 0 0 0 0) = (word 1556999017 2124547909 1502290083 283925170 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (2431408817) 283925170 2147483647).mpr (by norm_num)
theorem Semantic07Add13 : (word 2086688986 1987576476 1080110244 918811811 0 0 0 0) + (word 1556999017 2124547909 1502290083 283925170 0 0 0 0) = (word 1496204356 1964640738 434916680 1202736981 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (3643688003) 1496204356 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4112124385) 1964640738 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2582400327) 434916680 2147483647).mpr (by norm_num)
theorem Semantic07Add12 : (word 428811946 166060799 782938927 974254465 0 0 0 0) + (word 1496204356 1964640738 434916680 1202736981 0 0 0 0) = (word 1925016302 2130701537 1217855607 29507799 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (2176991446) 29507799 2147483647).mpr (by norm_num)
theorem Semantic07Add11 : (word 859840845 58542493 1766420563 366866474 0 0 0 0) + (word 1925016302 2130701537 1217855607 29507799 0 0 0 0) = (word 637373500 41760383 836792523 396374273 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (2784857147) 637373500 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2189244030) 41760383 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2984276170) 836792523 2147483647).mpr (by norm_num)
theorem Semantic07Add10 : (word 1673383475 12545277 1901703027 1675230645 0 0 0 0) + (word 637373500 41760383 836792523 396374273 0 0 0 0) = (word 163273328 54305660 591011903 2071604918 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (2310756975) 163273328 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2738495550) 591011903 2147483647).mpr (by norm_num)
theorem Semantic07Add09 : (word 992811421 1687478818 321727560 1782726519 0 0 0 0) + (word 163273328 54305660 591011903 2071604918 0 0 0 0) = (word 1156084749 1741784478 912739463 1706847790 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (3854331437) 1706847790 2147483647).mpr (by norm_num)
theorem Semantic07Add08 : (word 1078761486 550698427 1927682891 1968412750 0 0 0 0) + (word 1156084749 1741784478 912739463 1706847790 0 0 0 0) = (word 87362588 144999258 692938707 1527776893 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (2234846235) 87362588 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2292482905) 144999258 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2840422354) 692938707 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3675260540) 1527776893 2147483647).mpr (by norm_num)
theorem Semantic07Add07 : (word 576622255 1171868167 567844871 735599593 0 0 0 0) + (word 87362588 144999258 692938707 1527776893 0 0 0 0) = (word 663984843 1316867425 1260783578 115892839 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (2263376486) 115892839 2147483647).mpr (by norm_num)
theorem Semantic07Add06 : (word 1717280443 356864862 2062724505 1603638330 0 0 0 0) + (word 663984843 1316867425 1260783578 115892839 0 0 0 0) = (word 233781639 1673732287 1176024436 1719531169 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (2381265286) 233781639 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3323508083) 1176024436 2147483647).mpr (by norm_num)
theorem Semantic07Add05 : (word 1043612392 1626536415 437990583 1530936418 0 0 0 0) + (word 233781639 1673732287 1176024436 1719531169 0 0 0 0) = (word 1277394031 1152785055 1614015019 1102983940 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (3300268702) 1152785055 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3250467587) 1102983940 2147483647).mpr (by norm_num)
theorem Semantic07Add04 : (word 361157136 443751029 1816354781 693225757 0 0 0 0) + (word 1277394031 1152785055 1614015019 1102983940 0 0 0 0) = (word 1638551167 1596536084 1282886153 1796209697 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (3430369800) 1282886153 2147483647).mpr (by norm_num)
theorem Semantic07Add03 : (word 2066104232 1015429532 214394845 1600842722 0 0 0 0) + (word 1638551167 1596536084 1282886153 1796209697 0 0 0 0) = (word 1557171752 464481969 1497280998 1249568772 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (3704655399) 1557171752 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2611965616) 464481969 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3397052419) 1249568772 2147483647).mpr (by norm_num)
theorem Semantic07Add02 : (word 1112321710 2143024796 180337407 1056580247 0 0 0 0) + (word 1557171752 464481969 1497280998 1249568772 0 0 0 0) = (word 522009815 460023118 1677618405 158665372 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (2669493462) 522009815 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2607506765) 460023118 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2306149019) 158665372 2147483647).mpr (by norm_num)
theorem Semantic07Add01 : (word 1035988184 1506207174 905303758 1893339831 0 0 0 0) + (word 522009815 460023118 1677618405 158665372 0 0 0 0) = (word 1557997999 1966230292 435438516 2052005203 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (2582922163) 435438516 2147483647).mpr (by norm_num)
theorem Semantic07Add00 : (word 250022198 1018400792 836610175 604045997 0 0 0 0) + (word 1557997999 1966230292 435438516 2052005203 0 0 0 0) = (word 1808020197 837147437 1272048691 508567553 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (2984631084) 837147437 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2656051200) 508567553 2147483647).mpr (by norm_num)
theorem Semantic07BoundaryCell : (word 250022198 1018400792 836610175 604045997 0 0 0 0) + (word 1808020197 837147437 1272048691 508567553 0 0 0 0) = (word 2058042395 1855548229 2108658866 1112613550 0 0 0 0) := by
  ext <;> norm_num [word]
attribute [local irreducible] word
theorem Semantic07Sum28 : Semantic07Tail28.sum = (word 0 0 0 0 0 0 0 0) := by rw [Semantic07Tail28,List.sum_nil,word]; rfl
theorem Semantic07Sum27 : Semantic07Tail27.sum = (word 1615242411 84417731 1298373659 1905429711 0 0 0 0) := by
  rw [Semantic07Tail27]
  exact sum_step _ _ _ _ Semantic07Sum28 Semantic07Add27
theorem Semantic07Sum26 : Semantic07Tail26.sum = (word 1286152990 1917937748 2716534 601825616 0 0 0 0) := by
  rw [Semantic07Tail26]
  exact sum_step _ _ _ _ Semantic07Sum27 Semantic07Add26
theorem Semantic07Sum25 : Semantic07Tail25.sum = (word 1293726259 291408202 644728707 233408679 0 0 0 0) := by
  rw [Semantic07Tail25]
  exact sum_step _ _ _ _ Semantic07Sum26 Semantic07Add25
theorem Semantic07Sum24 : Semantic07Tail24.sum = (word 441919875 72039236 968601627 1140489472 0 0 0 0) := by
  rw [Semantic07Tail24]
  exact sum_step _ _ _ _ Semantic07Sum25 Semantic07Add24
theorem Semantic07Sum23 : Semantic07Tail23.sum = (word 298049395 1644996973 325947298 826301121 0 0 0 0) := by
  rw [Semantic07Tail23]
  exact sum_step _ _ _ _ Semantic07Sum24 Semantic07Add23
theorem Semantic07Sum22 : Semantic07Tail22.sum = (word 1897625734 1304559832 1458508343 1572337323 0 0 0 0) := by
  rw [Semantic07Tail22]
  exact sum_step _ _ _ _ Semantic07Sum23 Semantic07Add22
theorem Semantic07Sum21 : Semantic07Tail21.sum = (word 101496693 619920362 497774454 52382357 0 0 0 0) := by
  rw [Semantic07Tail21]
  exact sum_step _ _ _ _ Semantic07Sum22 Semantic07Add21
theorem Semantic07Sum20 : Semantic07Tail20.sum = (word 368574371 1735268893 34070711 338237233 0 0 0 0) := by
  rw [Semantic07Tail20]
  exact sum_step _ _ _ _ Semantic07Sum21 Semantic07Add20
theorem Semantic07Sum19 : Semantic07Tail19.sum = (word 1650905179 1249113220 2002910077 1841093503 0 0 0 0) := by
  rw [Semantic07Tail19]
  exact sum_step _ _ _ _ Semantic07Sum20 Semantic07Add19
theorem Semantic07Sum18 : Semantic07Tail18.sum = (word 1629547843 1087582593 1596018871 1638239431 0 0 0 0) := by
  rw [Semantic07Tail18]
  exact sum_step _ _ _ _ Semantic07Sum19 Semantic07Add18
theorem Semantic07Sum17 : Semantic07Tail17.sum = (word 1118530743 25191710 1491574880 42593836 0 0 0 0) := by
  rw [Semantic07Tail17]
  exact sum_step _ _ _ _ Semantic07Sum18 Semantic07Add17
theorem Semantic07Sum16 : Semantic07Tail16.sum = (word 1416130666 1062828759 599286143 802152695 0 0 0 0) := by
  rw [Semantic07Tail16]
  exact sum_step _ _ _ _ Semantic07Sum17 Semantic07Add16
theorem Semantic07Sum15 : Semantic07Tail15.sum = (word 913324172 459177785 64777154 1936845628 0 0 0 0) := by
  rw [Semantic07Tail15]
  exact sum_step _ _ _ _ Semantic07Sum16 Semantic07Add15
theorem Semantic07Sum14 : Semantic07Tail14.sum = (word 1556999017 2124547909 1502290083 283925170 0 0 0 0) := by
  rw [Semantic07Tail14]
  exact sum_step _ _ _ _ Semantic07Sum15 Semantic07Add14
theorem Semantic07Sum13 : Semantic07Tail13.sum = (word 1496204356 1964640738 434916680 1202736981 0 0 0 0) := by
  rw [Semantic07Tail13]
  exact sum_step _ _ _ _ Semantic07Sum14 Semantic07Add13
theorem Semantic07Sum12 : Semantic07Tail12.sum = (word 1925016302 2130701537 1217855607 29507799 0 0 0 0) := by
  rw [Semantic07Tail12]
  exact sum_step _ _ _ _ Semantic07Sum13 Semantic07Add12
theorem Semantic07Sum11 : Semantic07Tail11.sum = (word 637373500 41760383 836792523 396374273 0 0 0 0) := by
  rw [Semantic07Tail11]
  exact sum_step _ _ _ _ Semantic07Sum12 Semantic07Add11
theorem Semantic07Sum10 : Semantic07Tail10.sum = (word 163273328 54305660 591011903 2071604918 0 0 0 0) := by
  rw [Semantic07Tail10]
  exact sum_step _ _ _ _ Semantic07Sum11 Semantic07Add10
theorem Semantic07Sum9 : Semantic07Tail9.sum = (word 1156084749 1741784478 912739463 1706847790 0 0 0 0) := by
  rw [Semantic07Tail9]
  exact sum_step _ _ _ _ Semantic07Sum10 Semantic07Add09
theorem Semantic07Sum8 : Semantic07Tail8.sum = (word 87362588 144999258 692938707 1527776893 0 0 0 0) := by
  rw [Semantic07Tail8]
  exact sum_step _ _ _ _ Semantic07Sum9 Semantic07Add08
theorem Semantic07Sum7 : Semantic07Tail7.sum = (word 663984843 1316867425 1260783578 115892839 0 0 0 0) := by
  rw [Semantic07Tail7]
  exact sum_step _ _ _ _ Semantic07Sum8 Semantic07Add07
theorem Semantic07Sum6 : Semantic07Tail6.sum = (word 233781639 1673732287 1176024436 1719531169 0 0 0 0) := by
  rw [Semantic07Tail6]
  exact sum_step _ _ _ _ Semantic07Sum7 Semantic07Add06
theorem Semantic07Sum5 : Semantic07Tail5.sum = (word 1277394031 1152785055 1614015019 1102983940 0 0 0 0) := by
  rw [Semantic07Tail5]
  exact sum_step _ _ _ _ Semantic07Sum6 Semantic07Add05
theorem Semantic07Sum4 : Semantic07Tail4.sum = (word 1638551167 1596536084 1282886153 1796209697 0 0 0 0) := by
  rw [Semantic07Tail4]
  exact sum_step _ _ _ _ Semantic07Sum5 Semantic07Add04
theorem Semantic07Sum3 : Semantic07Tail3.sum = (word 1557171752 464481969 1497280998 1249568772 0 0 0 0) := by
  rw [Semantic07Tail3]
  exact sum_step _ _ _ _ Semantic07Sum4 Semantic07Add03
theorem Semantic07Sum2 : Semantic07Tail2.sum = (word 522009815 460023118 1677618405 158665372 0 0 0 0) := by
  rw [Semantic07Tail2]
  exact sum_step _ _ _ _ Semantic07Sum3 Semantic07Add02
theorem Semantic07Sum1 : Semantic07Tail1.sum = (word 1557997999 1966230292 435438516 2052005203 0 0 0 0) := by
  rw [Semantic07Tail1]
  exact sum_step _ _ _ _ Semantic07Sum2 Semantic07Add01
theorem Semantic07Sum0 : Semantic07Tail0.sum = (word 1808020197 837147437 1272048691 508567553 0 0 0 0) := by
  rw [Semantic07Tail0]
  exact sum_step _ _ _ _ Semantic07Sum1 Semantic07Add00
theorem Semantic07Boundary : (AspisR1.OpeningPolynomialView.polynomial Semantic07Coefficients).eval 0 +
    (AspisR1.OpeningPolynomialView.polynomial Semantic07Coefficients).eval 1 = (word 2058042395 1855548229 2108658866 1112613550 0 0 0 0) := by
  rw [polynomial_zero,polynomial_one,Semantic07Spine,Semantic07Sum0]
  exact Semantic07BoundaryCell
#print axioms Semantic07Boundary
end AspisRefine.PinnedArithmetic
