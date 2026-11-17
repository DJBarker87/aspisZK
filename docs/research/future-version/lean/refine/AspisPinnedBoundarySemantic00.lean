import AspisPinnedArithmeticSemantic00
import AspisPinnedBoundaryCertificates
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
theorem Semantic00Add27 : (word 295882460 1615713507 1531959710 998092838 0 0 0 0) + (word 0 0 0 0 0 0 0 0) = (word 295882460 1615713507 1531959710 998092838 0 0 0 0) := by
  ext <;> norm_num [word]
theorem Semantic00Add26 : (word 1510805991 1113548887 93591698 106765469 0 0 0 0) + (word 295882460 1615713507 1531959710 998092838 0 0 0 0) = (word 1806688451 581778747 1625551408 1104858307 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (2729262394) 581778747 2147483647).mpr (by norm_num)
theorem Semantic00Add25 : (word 500120444 2097597013 1321611142 1546298035 0 0 0 0) + (word 1806688451 581778747 1625551408 1104858307 0 0 0 0) = (word 159325248 531892113 799678903 503672695 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (2306808895) 159325248 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2679375760) 531892113 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2947162550) 799678903 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2651156342) 503672695 2147483647).mpr (by norm_num)
theorem Semantic00Add24 : (word 1972830880 1442221224 1363241722 830685272 0 0 0 0) + (word 159325248 531892113 799678903 503672695 0 0 0 0) = (word 2132156128 1974113337 15436978 1334357967 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (2162920625) 15436978 2147483647).mpr (by norm_num)
theorem Semantic00Add23 : (word 858618618 238202700 133408158 811911841 0 0 0 0) + (word 2132156128 1974113337 15436978 1334357967 0 0 0 0) = (word 843291099 64832390 148845136 2146269808 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (2990774746) 843291099 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2212316037) 64832390 2147483647).mpr (by norm_num)
theorem Semantic00Add22 : (word 39995600 2137374714 808614323 580356236 0 0 0 0) + (word 843291099 64832390 148845136 2146269808 0 0 0 0) = (word 883286699 54723457 957459459 579142397 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (2202207104) 54723457 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2726626044) 579142397 2147483647).mpr (by norm_num)
theorem Semantic00Add21 : (word 257408204 1623706921 1765903991 1268697859 0 0 0 0) + (word 883286699 54723457 957459459 579142397 0 0 0 0) = (word 1140694903 1678430378 575879803 1847840256 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (2723363450) 575879803 2147483647).mpr (by norm_num)
theorem Semantic00Add20 : (word 633144282 1697913764 788452391 278155246 0 0 0 0) + (word 1140694903 1678430378 575879803 1847840256 0 0 0 0) = (word 1773839185 1228860495 1364332194 2125995502 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (3376344142) 1228860495 2147483647).mpr (by norm_num)
theorem Semantic00Add19 : (word 791428807 1830481535 1451680612 1384137167 0 0 0 0) + (word 1773839185 1228860495 1364332194 2125995502 0 0 0 0) = (word 417784345 911858383 668529159 1362649022 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (2565267992) 417784345 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3059342030) 911858383 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2816012806) 668529159 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3510132669) 1362649022 2147483647).mpr (by norm_num)
theorem Semantic00Add18 : (word 1842750942 124551756 1337272850 1153850514 0 0 0 0) + (word 417784345 911858383 668529159 1362649022 0 0 0 0) = (word 113051640 1036410139 2005802009 369015889 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (2260535287) 113051640 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2516499536) 369015889 2147483647).mpr (by norm_num)
theorem Semantic00Add17 : (word 739302785 75394183 419729176 1355073260 0 0 0 0) + (word 113051640 1036410139 2005802009 369015889 0 0 0 0) = (word 852354425 1111804322 278047538 1724089149 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (2425531185) 278047538 2147483647).mpr (by norm_num)
theorem Semantic00Add16 : (word 1726733127 1334049074 668365085 1502626212 0 0 0 0) + (word 852354425 1111804322 278047538 1724089149 0 0 0 0) = (word 431603905 298369749 946412623 1079231714 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (2579087552) 431603905 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2445853396) 298369749 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3226715361) 1079231714 2147483647).mpr (by norm_num)
theorem Semantic00Add15 : (word 1595472194 1232378908 2019860475 65480290 0 0 0 0) + (word 431603905 298369749 946412623 1079231714 0 0 0 0) = (word 2027076099 1530748657 818789451 1144712004 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (2966273098) 818789451 2147483647).mpr (by norm_num)
theorem Semantic00Add14 : (word 1633354353 1327089124 682648315 1333968904 0 0 0 0) + (word 2027076099 1530748657 818789451 1144712004 0 0 0 0) = (word 1512946805 710354134 1501437766 331197261 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (3660430452) 1512946805 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2857837781) 710354134 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2478680908) 331197261 2147483647).mpr (by norm_num)
theorem Semantic00Add13 : (word 1191032223 1874228204 1282766213 362709468 0 0 0 0) + (word 1512946805 710354134 1501437766 331197261 0 0 0 0) = (word 556495381 437098691 636720332 693906729 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (2703979028) 556495381 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2584582338) 437098691 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2784203979) 636720332 2147483647).mpr (by norm_num)
theorem Semantic00Add12 : (word 87860272 373721697 924567899 1372412939 0 0 0 0) + (word 556495381 437098691 636720332 693906729 0 0 0 0) = (word 644355653 810820388 1561288231 2066319668 0 0 0 0) := by
  ext <;> norm_num [word]
theorem Semantic00Add11 : (word 603245315 363365496 376718434 1799179859 0 0 0 0) + (word 644355653 810820388 1561288231 2066319668 0 0 0 0) = (word 1247600968 1174185884 1938006665 1718015880 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (3865499527) 1718015880 2147483647).mpr (by norm_num)
theorem Semantic00Add10 : (word 561669535 1202877345 567915256 1161350667 0 0 0 0) + (word 1247600968 1174185884 1938006665 1718015880 0 0 0 0) = (word 1809270503 229579582 358438274 731882900 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (2377063229) 229579582 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2505921921) 358438274 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2879366547) 731882900 2147483647).mpr (by norm_num)
theorem Semantic00Add09 : (word 1895381986 1488853466 897688528 659412579 0 0 0 0) + (word 1809270503 229579582 358438274 731882900 0 0 0 0) = (word 1557168842 1718433048 1256126802 1391295479 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (3704652489) 1557168842 2147483647).mpr (by norm_num)
theorem Semantic00Add08 : (word 1471322616 1818048476 2062498390 1669633829 0 0 0 0) + (word 1557168842 1718433048 1256126802 1391295479 0 0 0 0) = (word 881007811 1388997877 1171141545 913445661 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (3028491458) 881007811 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3536481524) 1388997877 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3318625192) 1171141545 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3060929308) 913445661 2147483647).mpr (by norm_num)
theorem Semantic00Add07 : (word 1927813184 1160709775 1319410836 228552207 0 0 0 0) + (word 881007811 1388997877 1171141545 913445661 0 0 0 0) = (word 661337348 402224005 343068734 1141997868 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (2808820995) 661337348 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2549707652) 402224005 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2490552381) 343068734 2147483647).mpr (by norm_num)
theorem Semantic00Add06 : (word 1564295074 1697373369 15052495 1688849912 0 0 0 0) + (word 661337348 402224005 343068734 1141997868 0 0 0 0) = (word 78148775 2099597374 358121229 683364133 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (2225632422) 78148775 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2830847780) 683364133 2147483647).mpr (by norm_num)
theorem Semantic00Add05 : (word 1478209893 1027204541 183291585 1926379303 0 0 0 0) + (word 78148775 2099597374 358121229 683364133 0 0 0 0) = (word 1556358668 979318268 541412814 462259789 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (3126801915) 979318268 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2609743436) 462259789 2147483647).mpr (by norm_num)
theorem Semantic00Add04 : (word 1488601387 1706528791 921916185 1635754671 0 0 0 0) + (word 1556358668 979318268 541412814 462259789 0 0 0 0) = (word 897476408 538363412 1463328999 2098014460 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (3044960055) 897476408 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2685847059) 538363412 2147483647).mpr (by norm_num)
theorem Semantic00Add03 : (word 1820864172 892287170 1060306486 257954212 0 0 0 0) + (word 897476408 538363412 1463328999 2098014460 0 0 0 0) = (word 570856933 1430650582 376151838 208485025 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (2718340580) 570856933 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2523635485) 376151838 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2355968672) 208485025 2147483647).mpr (by norm_num)
theorem Semantic00Add02 : (word 1768380167 1273776360 1057000256 1318231264 0 0 0 0) + (word 570856933 1430650582 376151838 208485025 0 0 0 0) = (word 191753453 556943295 1433152094 1526716289 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (2339237100) 191753453 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2704426942) 556943295 2147483647).mpr (by norm_num)
theorem Semantic00Add01 : (word 402295464 2002856025 491580438 28289043 0 0 0 0) + (word 191753453 556943295 1433152094 1526716289 0 0 0 0) = (word 594048917 412315673 1924732532 1555005332 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (2559799320) 412315673 2147483647).mpr (by norm_num)
theorem Semantic00Add00 : (word 1668003022 1154582513 1371722088 610473387 0 0 0 0) + (word 594048917 412315673 1924732532 1555005332 0 0 0 0) = (word 114568292 1566898186 1148970973 17995072 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (2262051939) 114568292 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3296454620) 1148970973 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2165478719) 17995072 2147483647).mpr (by norm_num)
theorem Semantic00BoundaryCell : (word 1668003022 1154582513 1371722088 610473387 0 0 0 0) + (word 114568292 1566898186 1148970973 17995072 0 0 0 0) = (word 1782571314 573997052 373209414 628468459 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (2721480699) 573997052 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2520693061) 373209414 2147483647).mpr (by norm_num)
attribute [local irreducible] word
theorem Semantic00Sum28 : Semantic00Tail28.sum = (word 0 0 0 0 0 0 0 0) := by rw [Semantic00Tail28,List.sum_nil,word]; rfl
theorem Semantic00Sum27 : Semantic00Tail27.sum = (word 295882460 1615713507 1531959710 998092838 0 0 0 0) := by
  rw [Semantic00Tail27]
  exact sum_step _ _ _ _ Semantic00Sum28 Semantic00Add27
theorem Semantic00Sum26 : Semantic00Tail26.sum = (word 1806688451 581778747 1625551408 1104858307 0 0 0 0) := by
  rw [Semantic00Tail26]
  exact sum_step _ _ _ _ Semantic00Sum27 Semantic00Add26
theorem Semantic00Sum25 : Semantic00Tail25.sum = (word 159325248 531892113 799678903 503672695 0 0 0 0) := by
  rw [Semantic00Tail25]
  exact sum_step _ _ _ _ Semantic00Sum26 Semantic00Add25
theorem Semantic00Sum24 : Semantic00Tail24.sum = (word 2132156128 1974113337 15436978 1334357967 0 0 0 0) := by
  rw [Semantic00Tail24]
  exact sum_step _ _ _ _ Semantic00Sum25 Semantic00Add24
theorem Semantic00Sum23 : Semantic00Tail23.sum = (word 843291099 64832390 148845136 2146269808 0 0 0 0) := by
  rw [Semantic00Tail23]
  exact sum_step _ _ _ _ Semantic00Sum24 Semantic00Add23
theorem Semantic00Sum22 : Semantic00Tail22.sum = (word 883286699 54723457 957459459 579142397 0 0 0 0) := by
  rw [Semantic00Tail22]
  exact sum_step _ _ _ _ Semantic00Sum23 Semantic00Add22
theorem Semantic00Sum21 : Semantic00Tail21.sum = (word 1140694903 1678430378 575879803 1847840256 0 0 0 0) := by
  rw [Semantic00Tail21]
  exact sum_step _ _ _ _ Semantic00Sum22 Semantic00Add21
theorem Semantic00Sum20 : Semantic00Tail20.sum = (word 1773839185 1228860495 1364332194 2125995502 0 0 0 0) := by
  rw [Semantic00Tail20]
  exact sum_step _ _ _ _ Semantic00Sum21 Semantic00Add20
theorem Semantic00Sum19 : Semantic00Tail19.sum = (word 417784345 911858383 668529159 1362649022 0 0 0 0) := by
  rw [Semantic00Tail19]
  exact sum_step _ _ _ _ Semantic00Sum20 Semantic00Add19
theorem Semantic00Sum18 : Semantic00Tail18.sum = (word 113051640 1036410139 2005802009 369015889 0 0 0 0) := by
  rw [Semantic00Tail18]
  exact sum_step _ _ _ _ Semantic00Sum19 Semantic00Add18
theorem Semantic00Sum17 : Semantic00Tail17.sum = (word 852354425 1111804322 278047538 1724089149 0 0 0 0) := by
  rw [Semantic00Tail17]
  exact sum_step _ _ _ _ Semantic00Sum18 Semantic00Add17
theorem Semantic00Sum16 : Semantic00Tail16.sum = (word 431603905 298369749 946412623 1079231714 0 0 0 0) := by
  rw [Semantic00Tail16]
  exact sum_step _ _ _ _ Semantic00Sum17 Semantic00Add16
theorem Semantic00Sum15 : Semantic00Tail15.sum = (word 2027076099 1530748657 818789451 1144712004 0 0 0 0) := by
  rw [Semantic00Tail15]
  exact sum_step _ _ _ _ Semantic00Sum16 Semantic00Add15
theorem Semantic00Sum14 : Semantic00Tail14.sum = (word 1512946805 710354134 1501437766 331197261 0 0 0 0) := by
  rw [Semantic00Tail14]
  exact sum_step _ _ _ _ Semantic00Sum15 Semantic00Add14
theorem Semantic00Sum13 : Semantic00Tail13.sum = (word 556495381 437098691 636720332 693906729 0 0 0 0) := by
  rw [Semantic00Tail13]
  exact sum_step _ _ _ _ Semantic00Sum14 Semantic00Add13
theorem Semantic00Sum12 : Semantic00Tail12.sum = (word 644355653 810820388 1561288231 2066319668 0 0 0 0) := by
  rw [Semantic00Tail12]
  exact sum_step _ _ _ _ Semantic00Sum13 Semantic00Add12
theorem Semantic00Sum11 : Semantic00Tail11.sum = (word 1247600968 1174185884 1938006665 1718015880 0 0 0 0) := by
  rw [Semantic00Tail11]
  exact sum_step _ _ _ _ Semantic00Sum12 Semantic00Add11
theorem Semantic00Sum10 : Semantic00Tail10.sum = (word 1809270503 229579582 358438274 731882900 0 0 0 0) := by
  rw [Semantic00Tail10]
  exact sum_step _ _ _ _ Semantic00Sum11 Semantic00Add10
theorem Semantic00Sum9 : Semantic00Tail9.sum = (word 1557168842 1718433048 1256126802 1391295479 0 0 0 0) := by
  rw [Semantic00Tail9]
  exact sum_step _ _ _ _ Semantic00Sum10 Semantic00Add09
theorem Semantic00Sum8 : Semantic00Tail8.sum = (word 881007811 1388997877 1171141545 913445661 0 0 0 0) := by
  rw [Semantic00Tail8]
  exact sum_step _ _ _ _ Semantic00Sum9 Semantic00Add08
theorem Semantic00Sum7 : Semantic00Tail7.sum = (word 661337348 402224005 343068734 1141997868 0 0 0 0) := by
  rw [Semantic00Tail7]
  exact sum_step _ _ _ _ Semantic00Sum8 Semantic00Add07
theorem Semantic00Sum6 : Semantic00Tail6.sum = (word 78148775 2099597374 358121229 683364133 0 0 0 0) := by
  rw [Semantic00Tail6]
  exact sum_step _ _ _ _ Semantic00Sum7 Semantic00Add06
theorem Semantic00Sum5 : Semantic00Tail5.sum = (word 1556358668 979318268 541412814 462259789 0 0 0 0) := by
  rw [Semantic00Tail5]
  exact sum_step _ _ _ _ Semantic00Sum6 Semantic00Add05
theorem Semantic00Sum4 : Semantic00Tail4.sum = (word 897476408 538363412 1463328999 2098014460 0 0 0 0) := by
  rw [Semantic00Tail4]
  exact sum_step _ _ _ _ Semantic00Sum5 Semantic00Add04
theorem Semantic00Sum3 : Semantic00Tail3.sum = (word 570856933 1430650582 376151838 208485025 0 0 0 0) := by
  rw [Semantic00Tail3]
  exact sum_step _ _ _ _ Semantic00Sum4 Semantic00Add03
theorem Semantic00Sum2 : Semantic00Tail2.sum = (word 191753453 556943295 1433152094 1526716289 0 0 0 0) := by
  rw [Semantic00Tail2]
  exact sum_step _ _ _ _ Semantic00Sum3 Semantic00Add02
theorem Semantic00Sum1 : Semantic00Tail1.sum = (word 594048917 412315673 1924732532 1555005332 0 0 0 0) := by
  rw [Semantic00Tail1]
  exact sum_step _ _ _ _ Semantic00Sum2 Semantic00Add01
theorem Semantic00Sum0 : Semantic00Tail0.sum = (word 114568292 1566898186 1148970973 17995072 0 0 0 0) := by
  rw [Semantic00Tail0]
  exact sum_step _ _ _ _ Semantic00Sum1 Semantic00Add00
theorem Semantic00Boundary : (AspisR1.OpeningPolynomialView.polynomial Semantic00Coefficients).eval 0 +
    (AspisR1.OpeningPolynomialView.polynomial Semantic00Coefficients).eval 1 = (word 1782571314 573997052 373209414 628468459 0 0 0 0) := by
  rw [polynomial_zero,polynomial_one,Semantic00Spine,Semantic00Sum0]
  exact Semantic00BoundaryCell
#print axioms Semantic00Boundary
end AspisRefine.PinnedArithmetic
