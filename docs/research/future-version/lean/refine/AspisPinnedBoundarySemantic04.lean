import AspisPinnedArithmeticSemantic04
import AspisPinnedBoundaryCertificates
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
theorem Semantic04Add27 : (word 88179801 1484652562 613197323 1074195174 0 0 0 0) + (word 0 0 0 0 0 0 0 0) = (word 88179801 1484652562 613197323 1074195174 0 0 0 0) := by
  ext <;> norm_num [word]
theorem Semantic04Add26 : (word 1814044442 1087578646 2098396763 1460134061 0 0 0 0) + (word 88179801 1484652562 613197323 1074195174 0 0 0 0) = (word 1902224243 424747561 564110439 386845588 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (2572231208) 424747561 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2711594086) 564110439 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2534329235) 386845588 2147483647).mpr (by norm_num)
theorem Semantic04Add25 : (word 215245582 1935086619 2043539946 1399077897 0 0 0 0) + (word 1902224243 424747561 564110439 386845588 0 0 0 0) = (word 2117469825 212350533 460166738 1785923485 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (2359834180) 212350533 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2607650385) 460166738 2147483647).mpr (by norm_num)
theorem Semantic04Add24 : (word 919819856 1827600624 2083589849 560575312 0 0 0 0) + (word 2117469825 212350533 460166738 1785923485 0 0 0 0) = (word 889806034 2039951157 396272940 199015150 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (3037289681) 889806034 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2543756587) 396272940 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2346498797) 199015150 2147483647).mpr (by norm_num)
theorem Semantic04Add23 : (word 1802720946 957344679 594261563 2041155941 0 0 0 0) + (word 889806034 2039951157 396272940 199015150 0 0 0 0) = (word 545043333 849812189 990534503 92687444 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (2692526980) 545043333 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2997295836) 849812189 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2240171091) 92687444 2147483647).mpr (by norm_num)
theorem Semantic04Add22 : (word 1039086767 1099964242 1874076762 204483982 0 0 0 0) + (word 545043333 849812189 990534503 92687444 0 0 0 0) = (word 1584130100 1949776431 717127618 297171426 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (2864611265) 717127618 2147483647).mpr (by norm_num)
theorem Semantic04Add21 : (word 865199319 1958255938 862002292 1903779954 0 0 0 0) + (word 1584130100 1949776431 717127618 297171426 0 0 0 0) = (word 301845772 1760548722 1579129910 53467733 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (2449329419) 301845772 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3908032369) 1760548722 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2200951380) 53467733 2147483647).mpr (by norm_num)
theorem Semantic04Add20 : (word 681565097 447105191 1207703975 2060841509 0 0 0 0) + (word 301845772 1760548722 1579129910 53467733 0 0 0 0) = (word 983410869 60170266 639350238 2114309242 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (2207653913) 60170266 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2786833885) 639350238 2147483647).mpr (by norm_num)
theorem Semantic04Add19 : (word 199042403 534761888 552402984 212500121 0 0 0 0) + (word 983410869 60170266 639350238 2114309242 0 0 0 0) = (word 1182453272 594932154 1191753222 179325716 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (2326809363) 179325716 2147483647).mpr (by norm_num)
theorem Semantic04Add18 : (word 2042598075 1649464177 557474232 1559458361 0 0 0 0) + (word 1182453272 594932154 1191753222 179325716 0 0 0 0) = (word 1077567700 96912684 1749227454 1738784077 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (3225051347) 1077567700 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2244396331) 96912684 2147483647).mpr (by norm_num)
theorem Semantic04Add17 : (word 776112924 1198426589 260139441 2016459147 0 0 0 0) + (word 1077567700 96912684 1749227454 1738784077 0 0 0 0) = (word 1853680624 1295339273 2009366895 1607759577 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (3755243224) 1607759577 2147483647).mpr (by norm_num)
theorem Semantic04Add16 : (word 985950513 52340097 769191191 1976534383 0 0 0 0) + (word 1853680624 1295339273 2009366895 1607759577 0 0 0 0) = (word 692147490 1347679370 631074439 1436810313 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (2839631137) 692147490 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2778558086) 631074439 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3584293960) 1436810313 2147483647).mpr (by norm_num)
theorem Semantic04Add15 : (word 1328887277 1424088728 1784436900 723305180 0 0 0 0) + (word 692147490 1347679370 631074439 1436810313 0 0 0 0) = (word 2021034767 624284451 268027692 12631846 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (2771768098) 624284451 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2415511339) 268027692 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2160115493) 12631846 2147483647).mpr (by norm_num)
theorem Semantic04Add14 : (word 1339798162 1790248177 332145325 1439404381 0 0 0 0) + (word 2021034767 624284451 268027692 12631846 0 0 0 0) = (word 1213349282 267048981 600173017 1452036227 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (3360832929) 1213349282 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2414532628) 267048981 2147483647).mpr (by norm_num)
theorem Semantic04Add13 : (word 756753254 1316349068 451973900 1492304640 0 0 0 0) + (word 1213349282 267048981 600173017 1452036227 0 0 0 0) = (word 1970102536 1583398049 1052146917 796857220 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (2944340867) 796857220 2147483647).mpr (by norm_num)
theorem Semantic04Add12 : (word 1601990381 2017146115 1401794773 900725543 0 0 0 0) + (word 1970102536 1583398049 1052146917 796857220 0 0 0 0) = (word 1424609270 1453060517 306458043 1697582763 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (3572092917) 1424609270 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3600544164) 1453060517 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2453941690) 306458043 2147483647).mpr (by norm_num)
theorem Semantic04Add11 : (word 875834816 1352783357 1828783195 373720866 0 0 0 0) + (word 1424609270 1453060517 306458043 1697582763 0 0 0 0) = (word 152960439 658360227 2135241238 2071303629 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (2300444086) 152960439 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2805843874) 658360227 2147483647).mpr (by norm_num)
theorem Semantic04Add10 : (word 1971594760 2124805847 1811414510 800923079 0 0 0 0) + (word 152960439 658360227 2135241238 2071303629 0 0 0 0) = (word 2124555199 635682427 1799172101 724743061 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (2783166074) 635682427 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3946655748) 1799172101 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2872226708) 724743061 2147483647).mpr (by norm_num)
theorem Semantic04Add09 : (word 1249549168 788412508 253617259 1605522124 0 0 0 0) + (word 2124555199 635682427 1799172101 724743061 0 0 0 0) = (word 1226620720 1424094935 2052789360 182781538 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (3374104367) 1226620720 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2330265185) 182781538 2147483647).mpr (by norm_num)
theorem Semantic04Add08 : (word 857040850 892412825 2020187868 1867692670 0 0 0 0) + (word 1226620720 1424094935 2052789360 182781538 0 0 0 0) = (word 2083661570 169024113 1925493581 2050474208 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (2316507760) 169024113 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4072977228) 1925493581 2147483647).mpr (by norm_num)
theorem Semantic04Add07 : (word 417249180 1333845681 933438905 919367549 0 0 0 0) + (word 2083661570 169024113 1925493581 2050474208 0 0 0 0) = (word 353427103 1502869794 711448839 822358110 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (2500910750) 353427103 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2858932486) 711448839 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2969841757) 822358110 2147483647).mpr (by norm_num)
theorem Semantic04Add06 : (word 1534431485 911012636 696734689 1236214133 0 0 0 0) + (word 353427103 1502869794 711448839 822358110 0 0 0 0) = (word 1887858588 266398783 1408183528 2058572243 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (2413882430) 266398783 2147483647).mpr (by norm_num)
theorem Semantic04Add05 : (word 1793401841 257630315 841695995 280613654 0 0 0 0) + (word 1887858588 266398783 1408183528 2058572243 0 0 0 0) = (word 1533776782 524029098 102395876 191702250 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (3681260429) 1533776782 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2249879523) 102395876 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2339185897) 191702250 2147483647).mpr (by norm_num)
theorem Semantic04Add04 : (word 1486710674 69942807 1875430321 1947326346 0 0 0 0) + (word 1533776782 524029098 102395876 191702250 0 0 0 0) = (word 873003809 593971905 1977826197 2139028596 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (3020487456) 873003809 2147483647).mpr (by norm_num)
theorem Semantic04Add03 : (word 876215078 1516514415 198078567 4392372 0 0 0 0) + (word 873003809 593971905 1977826197 2139028596 0 0 0 0) = (word 1749218887 2110486320 28421117 2143420968 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (2175904764) 28421117 2147483647).mpr (by norm_num)
theorem Semantic04Add02 : (word 2087196864 534830190 782848718 1953359382 0 0 0 0) + (word 1749218887 2110486320 28421117 2143420968 0 0 0 0) = (word 1688932104 497832863 811269835 1949296703 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (3836415751) 1688932104 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2645316510) 497832863 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4096780350) 1949296703 2147483647).mpr (by norm_num)
theorem Semantic04Add01 : (word 715897534 1854047635 1070186212 813253182 0 0 0 0) + (word 1688932104 497832863 811269835 1949296703 0 0 0 0) = (word 257345991 204396851 1881456047 615066238 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (2404829638) 257345991 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2351880498) 204396851 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2762549885) 615066238 2147483647).mpr (by norm_num)
theorem Semantic04Add00 : (word 449195381 1807937781 1152496874 2116329999 0 0 0 0) + (word 257345991 204396851 1881456047 615066238 0 0 0 0) = (word 706541372 2012334632 886469274 583912590 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (3033952921) 886469274 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2731396237) 583912590 2147483647).mpr (by norm_num)
theorem Semantic04BoundaryCell : (word 449195381 1807937781 1152496874 2116329999 0 0 0 0) + (word 706541372 2012334632 886469274 583912590 0 0 0 0) = (word 1155736753 1672788766 2038966148 552758942 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (3820272413) 1672788766 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2700242589) 552758942 2147483647).mpr (by norm_num)
attribute [local irreducible] word
theorem Semantic04Sum28 : Semantic04Tail28.sum = (word 0 0 0 0 0 0 0 0) := by rw [Semantic04Tail28,List.sum_nil,word]; rfl
theorem Semantic04Sum27 : Semantic04Tail27.sum = (word 88179801 1484652562 613197323 1074195174 0 0 0 0) := by
  rw [Semantic04Tail27]
  exact sum_step _ _ _ _ Semantic04Sum28 Semantic04Add27
theorem Semantic04Sum26 : Semantic04Tail26.sum = (word 1902224243 424747561 564110439 386845588 0 0 0 0) := by
  rw [Semantic04Tail26]
  exact sum_step _ _ _ _ Semantic04Sum27 Semantic04Add26
theorem Semantic04Sum25 : Semantic04Tail25.sum = (word 2117469825 212350533 460166738 1785923485 0 0 0 0) := by
  rw [Semantic04Tail25]
  exact sum_step _ _ _ _ Semantic04Sum26 Semantic04Add25
theorem Semantic04Sum24 : Semantic04Tail24.sum = (word 889806034 2039951157 396272940 199015150 0 0 0 0) := by
  rw [Semantic04Tail24]
  exact sum_step _ _ _ _ Semantic04Sum25 Semantic04Add24
theorem Semantic04Sum23 : Semantic04Tail23.sum = (word 545043333 849812189 990534503 92687444 0 0 0 0) := by
  rw [Semantic04Tail23]
  exact sum_step _ _ _ _ Semantic04Sum24 Semantic04Add23
theorem Semantic04Sum22 : Semantic04Tail22.sum = (word 1584130100 1949776431 717127618 297171426 0 0 0 0) := by
  rw [Semantic04Tail22]
  exact sum_step _ _ _ _ Semantic04Sum23 Semantic04Add22
theorem Semantic04Sum21 : Semantic04Tail21.sum = (word 301845772 1760548722 1579129910 53467733 0 0 0 0) := by
  rw [Semantic04Tail21]
  exact sum_step _ _ _ _ Semantic04Sum22 Semantic04Add21
theorem Semantic04Sum20 : Semantic04Tail20.sum = (word 983410869 60170266 639350238 2114309242 0 0 0 0) := by
  rw [Semantic04Tail20]
  exact sum_step _ _ _ _ Semantic04Sum21 Semantic04Add20
theorem Semantic04Sum19 : Semantic04Tail19.sum = (word 1182453272 594932154 1191753222 179325716 0 0 0 0) := by
  rw [Semantic04Tail19]
  exact sum_step _ _ _ _ Semantic04Sum20 Semantic04Add19
theorem Semantic04Sum18 : Semantic04Tail18.sum = (word 1077567700 96912684 1749227454 1738784077 0 0 0 0) := by
  rw [Semantic04Tail18]
  exact sum_step _ _ _ _ Semantic04Sum19 Semantic04Add18
theorem Semantic04Sum17 : Semantic04Tail17.sum = (word 1853680624 1295339273 2009366895 1607759577 0 0 0 0) := by
  rw [Semantic04Tail17]
  exact sum_step _ _ _ _ Semantic04Sum18 Semantic04Add17
theorem Semantic04Sum16 : Semantic04Tail16.sum = (word 692147490 1347679370 631074439 1436810313 0 0 0 0) := by
  rw [Semantic04Tail16]
  exact sum_step _ _ _ _ Semantic04Sum17 Semantic04Add16
theorem Semantic04Sum15 : Semantic04Tail15.sum = (word 2021034767 624284451 268027692 12631846 0 0 0 0) := by
  rw [Semantic04Tail15]
  exact sum_step _ _ _ _ Semantic04Sum16 Semantic04Add15
theorem Semantic04Sum14 : Semantic04Tail14.sum = (word 1213349282 267048981 600173017 1452036227 0 0 0 0) := by
  rw [Semantic04Tail14]
  exact sum_step _ _ _ _ Semantic04Sum15 Semantic04Add14
theorem Semantic04Sum13 : Semantic04Tail13.sum = (word 1970102536 1583398049 1052146917 796857220 0 0 0 0) := by
  rw [Semantic04Tail13]
  exact sum_step _ _ _ _ Semantic04Sum14 Semantic04Add13
theorem Semantic04Sum12 : Semantic04Tail12.sum = (word 1424609270 1453060517 306458043 1697582763 0 0 0 0) := by
  rw [Semantic04Tail12]
  exact sum_step _ _ _ _ Semantic04Sum13 Semantic04Add12
theorem Semantic04Sum11 : Semantic04Tail11.sum = (word 152960439 658360227 2135241238 2071303629 0 0 0 0) := by
  rw [Semantic04Tail11]
  exact sum_step _ _ _ _ Semantic04Sum12 Semantic04Add11
theorem Semantic04Sum10 : Semantic04Tail10.sum = (word 2124555199 635682427 1799172101 724743061 0 0 0 0) := by
  rw [Semantic04Tail10]
  exact sum_step _ _ _ _ Semantic04Sum11 Semantic04Add10
theorem Semantic04Sum9 : Semantic04Tail9.sum = (word 1226620720 1424094935 2052789360 182781538 0 0 0 0) := by
  rw [Semantic04Tail9]
  exact sum_step _ _ _ _ Semantic04Sum10 Semantic04Add09
theorem Semantic04Sum8 : Semantic04Tail8.sum = (word 2083661570 169024113 1925493581 2050474208 0 0 0 0) := by
  rw [Semantic04Tail8]
  exact sum_step _ _ _ _ Semantic04Sum9 Semantic04Add08
theorem Semantic04Sum7 : Semantic04Tail7.sum = (word 353427103 1502869794 711448839 822358110 0 0 0 0) := by
  rw [Semantic04Tail7]
  exact sum_step _ _ _ _ Semantic04Sum8 Semantic04Add07
theorem Semantic04Sum6 : Semantic04Tail6.sum = (word 1887858588 266398783 1408183528 2058572243 0 0 0 0) := by
  rw [Semantic04Tail6]
  exact sum_step _ _ _ _ Semantic04Sum7 Semantic04Add06
theorem Semantic04Sum5 : Semantic04Tail5.sum = (word 1533776782 524029098 102395876 191702250 0 0 0 0) := by
  rw [Semantic04Tail5]
  exact sum_step _ _ _ _ Semantic04Sum6 Semantic04Add05
theorem Semantic04Sum4 : Semantic04Tail4.sum = (word 873003809 593971905 1977826197 2139028596 0 0 0 0) := by
  rw [Semantic04Tail4]
  exact sum_step _ _ _ _ Semantic04Sum5 Semantic04Add04
theorem Semantic04Sum3 : Semantic04Tail3.sum = (word 1749218887 2110486320 28421117 2143420968 0 0 0 0) := by
  rw [Semantic04Tail3]
  exact sum_step _ _ _ _ Semantic04Sum4 Semantic04Add03
theorem Semantic04Sum2 : Semantic04Tail2.sum = (word 1688932104 497832863 811269835 1949296703 0 0 0 0) := by
  rw [Semantic04Tail2]
  exact sum_step _ _ _ _ Semantic04Sum3 Semantic04Add02
theorem Semantic04Sum1 : Semantic04Tail1.sum = (word 257345991 204396851 1881456047 615066238 0 0 0 0) := by
  rw [Semantic04Tail1]
  exact sum_step _ _ _ _ Semantic04Sum2 Semantic04Add01
theorem Semantic04Sum0 : Semantic04Tail0.sum = (word 706541372 2012334632 886469274 583912590 0 0 0 0) := by
  rw [Semantic04Tail0]
  exact sum_step _ _ _ _ Semantic04Sum1 Semantic04Add00
theorem Semantic04Boundary : (AspisR1.OpeningPolynomialView.polynomial Semantic04Coefficients).eval 0 +
    (AspisR1.OpeningPolynomialView.polynomial Semantic04Coefficients).eval 1 = (word 1155736753 1672788766 2038966148 552758942 0 0 0 0) := by
  rw [polynomial_zero,polynomial_one,Semantic04Spine,Semantic04Sum0]
  exact Semantic04BoundaryCell
#print axioms Semantic04Boundary
end AspisRefine.PinnedArithmetic
