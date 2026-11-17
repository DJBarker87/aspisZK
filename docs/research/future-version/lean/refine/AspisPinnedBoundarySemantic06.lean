import AspisPinnedArithmeticSemantic06
import AspisPinnedBoundaryCertificates
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
theorem Semantic06Add27 : (word 665605227 396170858 1364855223 531679693 0 0 0 0) + (word 0 0 0 0 0 0 0 0) = (word 665605227 396170858 1364855223 531679693 0 0 0 0) := by
  ext <;> norm_num [word]
theorem Semantic06Add26 : (word 168030951 1461261854 2046426216 342965832 0 0 0 0) + (word 665605227 396170858 1364855223 531679693 0 0 0 0) = (word 833636178 1857432712 1263797792 874645525 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (3411281439) 1263797792 2147483647).mpr (by norm_num)
theorem Semantic06Add25 : (word 1243292539 1102231832 1281127392 898211715 0 0 0 0) + (word 833636178 1857432712 1263797792 874645525 0 0 0 0) = (word 2076928717 812180897 397441537 1772857240 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (2959664544) 812180897 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2544925184) 397441537 2147483647).mpr (by norm_num)
theorem Semantic06Add24 : (word 25779489 832541142 2033752665 329546701 0 0 0 0) + (word 2076928717 812180897 397441537 1772857240 0 0 0 0) = (word 2102708206 1644722039 283710555 2102403941 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (2431194202) 283710555 2147483647).mpr (by norm_num)
theorem Semantic06Add23 : (word 716136882 656166798 384011535 1981780903 0 0 0 0) + (word 2102708206 1644722039 283710555 2102403941 0 0 0 0) = (word 671361441 153405190 667722090 1936701197 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (2818845088) 671361441 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2300888837) 153405190 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4084184844) 1936701197 2147483647).mpr (by norm_num)
theorem Semantic06Add22 : (word 1921076389 2054059328 1316400135 1603485558 0 0 0 0) + (word 671361441 153405190 667722090 1936701197 0 0 0 0) = (word 444954183 59980871 1984122225 1392703108 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (2592437830) 444954183 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2207464518) 59980871 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3540186755) 1392703108 2147483647).mpr (by norm_num)
theorem Semantic06Add21 : (word 1998287698 738378455 152696736 702250127 0 0 0 0) + (word 444954183 59980871 1984122225 1392703108 0 0 0 0) = (word 295758234 798359326 2136818961 2094953235 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (2443241881) 295758234 2147483647).mpr (by norm_num)
theorem Semantic06Add20 : (word 1363139668 204065153 133319646 1083752348 0 0 0 0) + (word 295758234 798359326 2136818961 2094953235 0 0 0 0) = (word 1658897902 1002424479 122654960 1031221936 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (2270138607) 122654960 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3178705583) 1031221936 2147483647).mpr (by norm_num)
theorem Semantic06Add19 : (word 62737625 697336197 2130575728 1475381112 0 0 0 0) + (word 1658897902 1002424479 122654960 1031221936 0 0 0 0) = (word 1721635527 1699760676 105747041 359119401 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (2253230688) 105747041 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2506603048) 359119401 2147483647).mpr (by norm_num)
theorem Semantic06Add18 : (word 995380442 711231589 1773233907 1093988545 0 0 0 0) + (word 1721635527 1699760676 105747041 359119401 0 0 0 0) = (word 569532322 263508618 1878980948 1453107946 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (2717015969) 569532322 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2410992265) 263508618 2147483647).mpr (by norm_num)
theorem Semantic06Add17 : (word 821048778 1277417843 807872646 1165200130 0 0 0 0) + (word 569532322 263508618 1878980948 1453107946 0 0 0 0) = (word 1390581100 1540926461 539369947 470824429 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (2686853594) 539369947 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2618308076) 470824429 2147483647).mpr (by norm_num)
theorem Semantic06Add16 : (word 1144368062 1726808512 225051905 2120856538 0 0 0 0) + (word 1390581100 1540926461 539369947 470824429 0 0 0 0) = (word 387465515 1120251326 764421852 444197320 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (2534949162) 387465515 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3267734973) 1120251326 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2591680967) 444197320 2147483647).mpr (by norm_num)
theorem Semantic06Add15 : (word 1258428590 421556499 1467378936 980208521 0 0 0 0) + (word 387465515 1120251326 764421852 444197320 0 0 0 0) = (word 1645894105 1541807825 84317141 1424405841 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (2231800788) 84317141 2147483647).mpr (by norm_num)
theorem Semantic06Add14 : (word 1912224755 826913355 1113207670 1522428180 0 0 0 0) + (word 1645894105 1541807825 84317141 1424405841 0 0 0 0) = (word 1410635213 221237533 1197524811 799350374 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (3558118860) 1410635213 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2368721180) 221237533 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2946834021) 799350374 2147483647).mpr (by norm_num)
theorem Semantic06Add13 : (word 151207376 1147480812 1170610640 1140852368 0 0 0 0) + (word 1410635213 221237533 1197524811 799350374 0 0 0 0) = (word 1561842589 1368718345 220651804 1940202742 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (2368135451) 220651804 2147483647).mpr (by norm_num)
theorem Semantic06Add12 : (word 265268303 1948031231 65541844 899153068 0 0 0 0) + (word 1561842589 1368718345 220651804 1940202742 0 0 0 0) = (word 1827110892 1169265929 286193648 691872163 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (3316749576) 1169265929 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2839355810) 691872163 2147483647).mpr (by norm_num)
theorem Semantic06Add11 : (word 1910742338 1894633241 1894491962 951819757 0 0 0 0) + (word 1827110892 1169265929 286193648 691872163 0 0 0 0) = (word 1590369583 916415523 33201963 1643691920 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (3737853230) 1590369583 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3063899170) 916415523 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2180685610) 33201963 2147483647).mpr (by norm_num)
theorem Semantic06Add10 : (word 392241964 730198618 1135470605 590368190 0 0 0 0) + (word 1590369583 916415523 33201963 1643691920 0 0 0 0) = (word 1982611547 1646614141 1168672568 86576463 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (2234060110) 86576463 2147483647).mpr (by norm_num)
theorem Semantic06Add09 : (word 1545797891 1682882720 679191319 2024069524 0 0 0 0) + (word 1982611547 1646614141 1168672568 86576463 0 0 0 0) = (word 1380925791 1182013214 1847863887 2110645987 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (3528409438) 1380925791 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3329496861) 1182013214 2147483647).mpr (by norm_num)
theorem Semantic06Add08 : (word 704675914 153869050 1996024682 1667993874 0 0 0 0) + (word 1380925791 1182013214 1847863887 2110645987 0 0 0 0) = (word 2085601705 1335882264 1696404922 1631156214 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (3843888569) 1696404922 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3778639861) 1631156214 2147483647).mpr (by norm_num)
theorem Semantic06Add07 : (word 1450642330 1488324658 770876595 482843699 0 0 0 0) + (word 2085601705 1335882264 1696404922 1631156214 0 0 0 0) = (word 1388760388 676723275 319797870 2113999913 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (3536244035) 1388760388 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2824206922) 676723275 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2467281517) 319797870 2147483647).mpr (by norm_num)
theorem Semantic06Add06 : (word 1039545546 1552865186 1038511441 1431107307 0 0 0 0) + (word 1388760388 676723275 319797870 2113999913 0 0 0 0) = (word 280822287 82104814 1358309311 1397623573 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (2428305934) 280822287 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2229588461) 82104814 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3545107220) 1397623573 2147483647).mpr (by norm_num)
theorem Semantic06Add05 : (word 48001381 1846658752 161511691 2009698352 0 0 0 0) + (word 280822287 82104814 1358309311 1397623573 0 0 0 0) = (word 328823668 1928763566 1519821002 1259838278 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (3407321925) 1259838278 2147483647).mpr (by norm_num)
theorem Semantic06Add04 : (word 329490707 1775736654 1027043646 1591583014 0 0 0 0) + (word 328823668 1928763566 1519821002 1259838278 0 0 0 0) = (word 658314375 1557016573 399381001 703937645 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (3704500220) 1557016573 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2546864648) 399381001 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2851421292) 703937645 2147483647).mpr (by norm_num)
theorem Semantic06Add03 : (word 1419387656 939908125 39938057 682841950 0 0 0 0) + (word 658314375 1557016573 399381001 703937645 0 0 0 0) = (word 2077702031 349441051 439319058 1386779595 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (2496924698) 349441051 2147483647).mpr (by norm_num)
theorem Semantic06Add02 : (word 1147895602 2012485033 1210014591 1297714130 0 0 0 0) + (word 2077702031 349441051 439319058 1386779595 0 0 0 0) = (word 1078113986 214442437 1649333649 537010078 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (3225597633) 1078113986 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2361926084) 214442437 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2684493725) 537010078 2147483647).mpr (by norm_num)
theorem Semantic06Add01 : (word 1963783861 58445981 1018898779 447373385 0 0 0 0) + (word 1078113986 214442437 1649333649 537010078 0 0 0 0) = (word 894414200 272888418 520748781 984383463 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (3041897847) 894414200 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2668232428) 520748781 2147483647).mpr (by norm_num)
theorem Semantic06Add00 : (word 391152143 1397567122 2055481904 1062386297 0 0 0 0) + (word 894414200 272888418 520748781 984383463 0 0 0 0) = (word 1285566343 1670455540 428747038 2046769760 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (2576230685) 428747038 2147483647).mpr (by norm_num)
theorem Semantic06BoundaryCell : (word 391152143 1397567122 2055481904 1062386297 0 0 0 0) + (word 1285566343 1670455540 428747038 2046769760 0 0 0 0) = (word 1676718486 920539015 336745295 961672410 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (3068022662) 920539015 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2484228942) 336745295 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3109156057) 961672410 2147483647).mpr (by norm_num)
attribute [local irreducible] word
theorem Semantic06Sum28 : Semantic06Tail28.sum = (word 0 0 0 0 0 0 0 0) := by rw [Semantic06Tail28,List.sum_nil,word]; rfl
theorem Semantic06Sum27 : Semantic06Tail27.sum = (word 665605227 396170858 1364855223 531679693 0 0 0 0) := by
  rw [Semantic06Tail27]
  exact sum_step _ _ _ _ Semantic06Sum28 Semantic06Add27
theorem Semantic06Sum26 : Semantic06Tail26.sum = (word 833636178 1857432712 1263797792 874645525 0 0 0 0) := by
  rw [Semantic06Tail26]
  exact sum_step _ _ _ _ Semantic06Sum27 Semantic06Add26
theorem Semantic06Sum25 : Semantic06Tail25.sum = (word 2076928717 812180897 397441537 1772857240 0 0 0 0) := by
  rw [Semantic06Tail25]
  exact sum_step _ _ _ _ Semantic06Sum26 Semantic06Add25
theorem Semantic06Sum24 : Semantic06Tail24.sum = (word 2102708206 1644722039 283710555 2102403941 0 0 0 0) := by
  rw [Semantic06Tail24]
  exact sum_step _ _ _ _ Semantic06Sum25 Semantic06Add24
theorem Semantic06Sum23 : Semantic06Tail23.sum = (word 671361441 153405190 667722090 1936701197 0 0 0 0) := by
  rw [Semantic06Tail23]
  exact sum_step _ _ _ _ Semantic06Sum24 Semantic06Add23
theorem Semantic06Sum22 : Semantic06Tail22.sum = (word 444954183 59980871 1984122225 1392703108 0 0 0 0) := by
  rw [Semantic06Tail22]
  exact sum_step _ _ _ _ Semantic06Sum23 Semantic06Add22
theorem Semantic06Sum21 : Semantic06Tail21.sum = (word 295758234 798359326 2136818961 2094953235 0 0 0 0) := by
  rw [Semantic06Tail21]
  exact sum_step _ _ _ _ Semantic06Sum22 Semantic06Add21
theorem Semantic06Sum20 : Semantic06Tail20.sum = (word 1658897902 1002424479 122654960 1031221936 0 0 0 0) := by
  rw [Semantic06Tail20]
  exact sum_step _ _ _ _ Semantic06Sum21 Semantic06Add20
theorem Semantic06Sum19 : Semantic06Tail19.sum = (word 1721635527 1699760676 105747041 359119401 0 0 0 0) := by
  rw [Semantic06Tail19]
  exact sum_step _ _ _ _ Semantic06Sum20 Semantic06Add19
theorem Semantic06Sum18 : Semantic06Tail18.sum = (word 569532322 263508618 1878980948 1453107946 0 0 0 0) := by
  rw [Semantic06Tail18]
  exact sum_step _ _ _ _ Semantic06Sum19 Semantic06Add18
theorem Semantic06Sum17 : Semantic06Tail17.sum = (word 1390581100 1540926461 539369947 470824429 0 0 0 0) := by
  rw [Semantic06Tail17]
  exact sum_step _ _ _ _ Semantic06Sum18 Semantic06Add17
theorem Semantic06Sum16 : Semantic06Tail16.sum = (word 387465515 1120251326 764421852 444197320 0 0 0 0) := by
  rw [Semantic06Tail16]
  exact sum_step _ _ _ _ Semantic06Sum17 Semantic06Add16
theorem Semantic06Sum15 : Semantic06Tail15.sum = (word 1645894105 1541807825 84317141 1424405841 0 0 0 0) := by
  rw [Semantic06Tail15]
  exact sum_step _ _ _ _ Semantic06Sum16 Semantic06Add15
theorem Semantic06Sum14 : Semantic06Tail14.sum = (word 1410635213 221237533 1197524811 799350374 0 0 0 0) := by
  rw [Semantic06Tail14]
  exact sum_step _ _ _ _ Semantic06Sum15 Semantic06Add14
theorem Semantic06Sum13 : Semantic06Tail13.sum = (word 1561842589 1368718345 220651804 1940202742 0 0 0 0) := by
  rw [Semantic06Tail13]
  exact sum_step _ _ _ _ Semantic06Sum14 Semantic06Add13
theorem Semantic06Sum12 : Semantic06Tail12.sum = (word 1827110892 1169265929 286193648 691872163 0 0 0 0) := by
  rw [Semantic06Tail12]
  exact sum_step _ _ _ _ Semantic06Sum13 Semantic06Add12
theorem Semantic06Sum11 : Semantic06Tail11.sum = (word 1590369583 916415523 33201963 1643691920 0 0 0 0) := by
  rw [Semantic06Tail11]
  exact sum_step _ _ _ _ Semantic06Sum12 Semantic06Add11
theorem Semantic06Sum10 : Semantic06Tail10.sum = (word 1982611547 1646614141 1168672568 86576463 0 0 0 0) := by
  rw [Semantic06Tail10]
  exact sum_step _ _ _ _ Semantic06Sum11 Semantic06Add10
theorem Semantic06Sum9 : Semantic06Tail9.sum = (word 1380925791 1182013214 1847863887 2110645987 0 0 0 0) := by
  rw [Semantic06Tail9]
  exact sum_step _ _ _ _ Semantic06Sum10 Semantic06Add09
theorem Semantic06Sum8 : Semantic06Tail8.sum = (word 2085601705 1335882264 1696404922 1631156214 0 0 0 0) := by
  rw [Semantic06Tail8]
  exact sum_step _ _ _ _ Semantic06Sum9 Semantic06Add08
theorem Semantic06Sum7 : Semantic06Tail7.sum = (word 1388760388 676723275 319797870 2113999913 0 0 0 0) := by
  rw [Semantic06Tail7]
  exact sum_step _ _ _ _ Semantic06Sum8 Semantic06Add07
theorem Semantic06Sum6 : Semantic06Tail6.sum = (word 280822287 82104814 1358309311 1397623573 0 0 0 0) := by
  rw [Semantic06Tail6]
  exact sum_step _ _ _ _ Semantic06Sum7 Semantic06Add06
theorem Semantic06Sum5 : Semantic06Tail5.sum = (word 328823668 1928763566 1519821002 1259838278 0 0 0 0) := by
  rw [Semantic06Tail5]
  exact sum_step _ _ _ _ Semantic06Sum6 Semantic06Add05
theorem Semantic06Sum4 : Semantic06Tail4.sum = (word 658314375 1557016573 399381001 703937645 0 0 0 0) := by
  rw [Semantic06Tail4]
  exact sum_step _ _ _ _ Semantic06Sum5 Semantic06Add04
theorem Semantic06Sum3 : Semantic06Tail3.sum = (word 2077702031 349441051 439319058 1386779595 0 0 0 0) := by
  rw [Semantic06Tail3]
  exact sum_step _ _ _ _ Semantic06Sum4 Semantic06Add03
theorem Semantic06Sum2 : Semantic06Tail2.sum = (word 1078113986 214442437 1649333649 537010078 0 0 0 0) := by
  rw [Semantic06Tail2]
  exact sum_step _ _ _ _ Semantic06Sum3 Semantic06Add02
theorem Semantic06Sum1 : Semantic06Tail1.sum = (word 894414200 272888418 520748781 984383463 0 0 0 0) := by
  rw [Semantic06Tail1]
  exact sum_step _ _ _ _ Semantic06Sum2 Semantic06Add01
theorem Semantic06Sum0 : Semantic06Tail0.sum = (word 1285566343 1670455540 428747038 2046769760 0 0 0 0) := by
  rw [Semantic06Tail0]
  exact sum_step _ _ _ _ Semantic06Sum1 Semantic06Add00
theorem Semantic06Boundary : (AspisR1.OpeningPolynomialView.polynomial Semantic06Coefficients).eval 0 +
    (AspisR1.OpeningPolynomialView.polynomial Semantic06Coefficients).eval 1 = (word 1676718486 920539015 336745295 961672410 0 0 0 0) := by
  rw [polynomial_zero,polynomial_one,Semantic06Spine,Semantic06Sum0]
  exact Semantic06BoundaryCell
#print axioms Semantic06Boundary
end AspisRefine.PinnedArithmetic
