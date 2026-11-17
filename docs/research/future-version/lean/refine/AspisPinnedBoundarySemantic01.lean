import AspisPinnedArithmeticSemantic01
import AspisPinnedBoundaryCertificates
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
theorem Semantic01Add27 : (word 1072199687 47755270 1756636756 338743889 0 0 0 0) + (word 0 0 0 0 0 0 0 0) = (word 1072199687 47755270 1756636756 338743889 0 0 0 0) := by
  ext <;> norm_num [word]
theorem Semantic01Add26 : (word 2103669001 2040899728 830714437 1168884858 0 0 0 0) + (word 1072199687 47755270 1756636756 338743889 0 0 0 0) = (word 1028385041 2088654998 439867546 1507628747 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (3175868688) 1028385041 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2587351193) 439867546 2147483647).mpr (by norm_num)
theorem Semantic01Add25 : (word 1387849572 376756593 1236411625 1413910481 0 0 0 0) + (word 1028385041 2088654998 439867546 1507628747 0 0 0 0) = (word 268750966 317927944 1676279171 774055581 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (2416234613) 268750966 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2465411591) 317927944 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2921539228) 774055581 2147483647).mpr (by norm_num)
theorem Semantic01Add24 : (word 1350588663 474295663 1595823627 1174030948 0 0 0 0) + (word 268750966 317927944 1676279171 774055581 0 0 0 0) = (word 1619339629 792223607 1124619151 1948086529 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (3272102798) 1124619151 2147483647).mpr (by norm_num)
theorem Semantic01Add23 : (word 479286461 514507044 161395747 1825026731 0 0 0 0) + (word 1619339629 792223607 1124619151 1948086529 0 0 0 0) = (word 2098626090 1306730651 1286014898 1625629613 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (3773113260) 1625629613 2147483647).mpr (by norm_num)
theorem Semantic01Add22 : (word 1925651660 718679104 483473110 2079592519 0 0 0 0) + (word 2098626090 1306730651 1286014898 1625629613 0 0 0 0) = (word 1876794103 2025409755 1769488008 1557738485 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (4024277750) 1876794103 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3705222132) 1557738485 2147483647).mpr (by norm_num)
theorem Semantic01Add21 : (word 1234872565 1956441685 1552811584 1786408319 0 0 0 0) + (word 1876794103 2025409755 1769488008 1557738485 0 0 0 0) = (word 964183021 1834367793 1174815945 1196663157 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (3111666668) 964183021 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3981851440) 1834367793 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3322299592) 1174815945 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3344146804) 1196663157 2147483647).mpr (by norm_num)
theorem Semantic01Add20 : (word 703987096 1051080509 588392373 1413959181 0 0 0 0) + (word 964183021 1834367793 1174815945 1196663157 0 0 0 0) = (word 1668170117 737964655 1763208318 463138691 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (2885448302) 737964655 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2610622338) 463138691 2147483647).mpr (by norm_num)
theorem Semantic01Add19 : (word 1852504597 800973757 789525879 659417789 0 0 0 0) + (word 1668170117 737964655 1763208318 463138691 0 0 0 0) = (word 1373191067 1538938412 405250550 1122556480 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (3520674714) 1373191067 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2552734197) 405250550 2147483647).mpr (by norm_num)
theorem Semantic01Add18 : (word 1399727221 395294099 1340353252 1638169151 0 0 0 0) + (word 1373191067 1538938412 405250550 1122556480 0 0 0 0) = (word 625434641 1934232511 1745603802 613241984 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (2772918288) 625434641 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2760725631) 613241984 2147483647).mpr (by norm_num)
theorem Semantic01Add17 : (word 1280388455 422352588 1148380158 703288104 0 0 0 0) + (word 625434641 1934232511 1745603802 613241984 0 0 0 0) = (word 1905823096 209101452 746500313 1316530088 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (2356585099) 209101452 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2893983960) 746500313 2147483647).mpr (by norm_num)
theorem Semantic01Add16 : (word 1101128229 709498862 125490548 209578281 0 0 0 0) + (word 1905823096 209101452 746500313 1316530088 0 0 0 0) = (word 859467678 918600314 871990861 1526108369 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (3006951325) 859467678 2147483647).mpr (by norm_num)
theorem Semantic01Add15 : (word 1681916170 1380871884 1696625811 524906478 0 0 0 0) + (word 859467678 918600314 871990861 1526108369 0 0 0 0) = (word 393900201 151988551 421133025 2051014847 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (2541383848) 393900201 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2299472198) 151988551 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2568616672) 421133025 2147483647).mpr (by norm_num)
theorem Semantic01Add14 : (word 3161644 1995329494 1363126954 1596073555 0 0 0 0) + (word 393900201 151988551 421133025 2051014847 0 0 0 0) = (word 397061845 2147318045 1784259979 1499604755 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (3647088402) 1499604755 2147483647).mpr (by norm_num)
theorem Semantic01Add13 : (word 528828454 1752875914 1846403362 2092432981 0 0 0 0) + (word 397061845 2147318045 1784259979 1499604755 0 0 0 0) = (word 925890299 1752710312 1483179694 1444554089 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (3900193959) 1752710312 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3630663341) 1483179694 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3592037736) 1444554089 2147483647).mpr (by norm_num)
theorem Semantic01Add12 : (word 972581484 1238166564 442483686 2113109927 0 0 0 0) + (word 925890299 1752710312 1483179694 1444554089 0 0 0 0) = (word 1898471783 843393229 1925663380 1410180369 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (2990876876) 843393229 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3557664016) 1410180369 2147483647).mpr (by norm_num)
theorem Semantic01Add11 : (word 708810414 677265885 1849126611 1689000650 0 0 0 0) + (word 1898471783 843393229 1925663380 1410180369 0 0 0 0) = (word 459798550 1520659114 1627306344 951697372 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (2607282197) 459798550 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3774789991) 1627306344 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3099181019) 951697372 2147483647).mpr (by norm_num)
theorem Semantic01Add10 : (word 781334293 592601227 2117143487 839508013 0 0 0 0) + (word 459798550 1520659114 1627306344 951697372 0 0 0 0) = (word 1241132843 2113260341 1596966184 1791205385 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (3744449831) 1596966184 2147483647).mpr (by norm_num)
theorem Semantic01Add09 : (word 49754650 733096831 1706547120 1468737940 0 0 0 0) + (word 1241132843 2113260341 1596966184 1791205385 0 0 0 0) = (word 1290887493 698873525 1156029657 1112459678 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (2846357172) 698873525 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3303513304) 1156029657 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3259943325) 1112459678 2147483647).mpr (by norm_num)
theorem Semantic01Add08 : (word 75920257 130849734 1151142087 376224061 0 0 0 0) + (word 1290887493 698873525 1156029657 1112459678 0 0 0 0) = (word 1366807750 829723259 159688097 1488683739 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (2307171744) 159688097 2147483647).mpr (by norm_num)
theorem Semantic01Add07 : (word 472671189 1528316495 1905197980 477153731 0 0 0 0) + (word 1366807750 829723259 159688097 1488683739 0 0 0 0) = (word 1839478939 210556107 2064886077 1965837470 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (2358039754) 210556107 2147483647).mpr (by norm_num)
theorem Semantic01Add06 : (word 1919804718 552279878 1403377725 1902067212 0 0 0 0) + (word 1839478939 210556107 2064886077 1965837470 0 0 0 0) = (word 1611800010 762835985 1320780155 1720421035 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (3759283657) 1611800010 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3468263802) 1320780155 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3867904682) 1720421035 2147483647).mpr (by norm_num)
theorem Semantic01Add05 : (word 382080170 483885871 409553525 119154566 0 0 0 0) + (word 1611800010 762835985 1320780155 1720421035 0 0 0 0) = (word 1993880180 1246721856 1730333680 1839575601 0 0 0 0) := by
  ext <;> norm_num [word]
theorem Semantic01Add04 : (word 1193906534 1072935093 832811202 1285307964 0 0 0 0) + (word 1993880180 1246721856 1730333680 1839575601 0 0 0 0) = (word 1040303067 172173302 415661235 977399918 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (3187786714) 1040303067 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2319656949) 172173302 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2563144882) 415661235 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3124883565) 977399918 2147483647).mpr (by norm_num)
theorem Semantic01Add03 : (word 591058704 521345766 216024108 438339675 0 0 0 0) + (word 1040303067 172173302 415661235 977399918 0 0 0 0) = (word 1631361771 693519068 631685343 1415739593 0 0 0 0) := by
  ext <;> norm_num [word]
theorem Semantic01Add02 : (word 977505640 974207271 430207535 1622259496 0 0 0 0) + (word 1631361771 693519068 631685343 1415739593 0 0 0 0) = (word 461383764 1667726339 1061892878 890515442 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (2608867411) 461383764 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3037999089) 890515442 2147483647).mpr (by norm_num)
theorem Semantic01Add01 : (word 988917877 1861063755 1276975763 1577331384 0 0 0 0) + (word 461383764 1667726339 1061892878 890515442 0 0 0 0) = (word 1450301641 1381306447 191384994 320363179 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (3528790094) 1381306447 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2338868641) 191384994 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2467846826) 320363179 2147483647).mpr (by norm_num)
theorem Semantic01Add00 : (word 1590618916 1579218560 355396973 907345019 0 0 0 0) + (word 1450301641 1381306447 191384994 320363179 0 0 0 0) = (word 893436910 813041360 546781967 1227708198 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (3040920557) 893436910 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2960525007) 813041360 2147483647).mpr (by norm_num)
theorem Semantic01BoundaryCell : (word 1590618916 1579218560 355396973 907345019 0 0 0 0) + (word 893436910 813041360 546781967 1227708198 0 0 0 0) = (word 336572179 244776273 902178940 2135053217 0 0 0 0) := by
  ext <;> norm_num [word]
  · exact (ZMod.intCast_eq_intCast_iff' (2484055826) 336572179 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2392259920) 244776273 2147483647).mpr (by norm_num)
attribute [local irreducible] word
theorem Semantic01Sum28 : Semantic01Tail28.sum = (word 0 0 0 0 0 0 0 0) := by rw [Semantic01Tail28,List.sum_nil,word]; rfl
theorem Semantic01Sum27 : Semantic01Tail27.sum = (word 1072199687 47755270 1756636756 338743889 0 0 0 0) := by
  rw [Semantic01Tail27]
  exact sum_step _ _ _ _ Semantic01Sum28 Semantic01Add27
theorem Semantic01Sum26 : Semantic01Tail26.sum = (word 1028385041 2088654998 439867546 1507628747 0 0 0 0) := by
  rw [Semantic01Tail26]
  exact sum_step _ _ _ _ Semantic01Sum27 Semantic01Add26
theorem Semantic01Sum25 : Semantic01Tail25.sum = (word 268750966 317927944 1676279171 774055581 0 0 0 0) := by
  rw [Semantic01Tail25]
  exact sum_step _ _ _ _ Semantic01Sum26 Semantic01Add25
theorem Semantic01Sum24 : Semantic01Tail24.sum = (word 1619339629 792223607 1124619151 1948086529 0 0 0 0) := by
  rw [Semantic01Tail24]
  exact sum_step _ _ _ _ Semantic01Sum25 Semantic01Add24
theorem Semantic01Sum23 : Semantic01Tail23.sum = (word 2098626090 1306730651 1286014898 1625629613 0 0 0 0) := by
  rw [Semantic01Tail23]
  exact sum_step _ _ _ _ Semantic01Sum24 Semantic01Add23
theorem Semantic01Sum22 : Semantic01Tail22.sum = (word 1876794103 2025409755 1769488008 1557738485 0 0 0 0) := by
  rw [Semantic01Tail22]
  exact sum_step _ _ _ _ Semantic01Sum23 Semantic01Add22
theorem Semantic01Sum21 : Semantic01Tail21.sum = (word 964183021 1834367793 1174815945 1196663157 0 0 0 0) := by
  rw [Semantic01Tail21]
  exact sum_step _ _ _ _ Semantic01Sum22 Semantic01Add21
theorem Semantic01Sum20 : Semantic01Tail20.sum = (word 1668170117 737964655 1763208318 463138691 0 0 0 0) := by
  rw [Semantic01Tail20]
  exact sum_step _ _ _ _ Semantic01Sum21 Semantic01Add20
theorem Semantic01Sum19 : Semantic01Tail19.sum = (word 1373191067 1538938412 405250550 1122556480 0 0 0 0) := by
  rw [Semantic01Tail19]
  exact sum_step _ _ _ _ Semantic01Sum20 Semantic01Add19
theorem Semantic01Sum18 : Semantic01Tail18.sum = (word 625434641 1934232511 1745603802 613241984 0 0 0 0) := by
  rw [Semantic01Tail18]
  exact sum_step _ _ _ _ Semantic01Sum19 Semantic01Add18
theorem Semantic01Sum17 : Semantic01Tail17.sum = (word 1905823096 209101452 746500313 1316530088 0 0 0 0) := by
  rw [Semantic01Tail17]
  exact sum_step _ _ _ _ Semantic01Sum18 Semantic01Add17
theorem Semantic01Sum16 : Semantic01Tail16.sum = (word 859467678 918600314 871990861 1526108369 0 0 0 0) := by
  rw [Semantic01Tail16]
  exact sum_step _ _ _ _ Semantic01Sum17 Semantic01Add16
theorem Semantic01Sum15 : Semantic01Tail15.sum = (word 393900201 151988551 421133025 2051014847 0 0 0 0) := by
  rw [Semantic01Tail15]
  exact sum_step _ _ _ _ Semantic01Sum16 Semantic01Add15
theorem Semantic01Sum14 : Semantic01Tail14.sum = (word 397061845 2147318045 1784259979 1499604755 0 0 0 0) := by
  rw [Semantic01Tail14]
  exact sum_step _ _ _ _ Semantic01Sum15 Semantic01Add14
theorem Semantic01Sum13 : Semantic01Tail13.sum = (word 925890299 1752710312 1483179694 1444554089 0 0 0 0) := by
  rw [Semantic01Tail13]
  exact sum_step _ _ _ _ Semantic01Sum14 Semantic01Add13
theorem Semantic01Sum12 : Semantic01Tail12.sum = (word 1898471783 843393229 1925663380 1410180369 0 0 0 0) := by
  rw [Semantic01Tail12]
  exact sum_step _ _ _ _ Semantic01Sum13 Semantic01Add12
theorem Semantic01Sum11 : Semantic01Tail11.sum = (word 459798550 1520659114 1627306344 951697372 0 0 0 0) := by
  rw [Semantic01Tail11]
  exact sum_step _ _ _ _ Semantic01Sum12 Semantic01Add11
theorem Semantic01Sum10 : Semantic01Tail10.sum = (word 1241132843 2113260341 1596966184 1791205385 0 0 0 0) := by
  rw [Semantic01Tail10]
  exact sum_step _ _ _ _ Semantic01Sum11 Semantic01Add10
theorem Semantic01Sum9 : Semantic01Tail9.sum = (word 1290887493 698873525 1156029657 1112459678 0 0 0 0) := by
  rw [Semantic01Tail9]
  exact sum_step _ _ _ _ Semantic01Sum10 Semantic01Add09
theorem Semantic01Sum8 : Semantic01Tail8.sum = (word 1366807750 829723259 159688097 1488683739 0 0 0 0) := by
  rw [Semantic01Tail8]
  exact sum_step _ _ _ _ Semantic01Sum9 Semantic01Add08
theorem Semantic01Sum7 : Semantic01Tail7.sum = (word 1839478939 210556107 2064886077 1965837470 0 0 0 0) := by
  rw [Semantic01Tail7]
  exact sum_step _ _ _ _ Semantic01Sum8 Semantic01Add07
theorem Semantic01Sum6 : Semantic01Tail6.sum = (word 1611800010 762835985 1320780155 1720421035 0 0 0 0) := by
  rw [Semantic01Tail6]
  exact sum_step _ _ _ _ Semantic01Sum7 Semantic01Add06
theorem Semantic01Sum5 : Semantic01Tail5.sum = (word 1993880180 1246721856 1730333680 1839575601 0 0 0 0) := by
  rw [Semantic01Tail5]
  exact sum_step _ _ _ _ Semantic01Sum6 Semantic01Add05
theorem Semantic01Sum4 : Semantic01Tail4.sum = (word 1040303067 172173302 415661235 977399918 0 0 0 0) := by
  rw [Semantic01Tail4]
  exact sum_step _ _ _ _ Semantic01Sum5 Semantic01Add04
theorem Semantic01Sum3 : Semantic01Tail3.sum = (word 1631361771 693519068 631685343 1415739593 0 0 0 0) := by
  rw [Semantic01Tail3]
  exact sum_step _ _ _ _ Semantic01Sum4 Semantic01Add03
theorem Semantic01Sum2 : Semantic01Tail2.sum = (word 461383764 1667726339 1061892878 890515442 0 0 0 0) := by
  rw [Semantic01Tail2]
  exact sum_step _ _ _ _ Semantic01Sum3 Semantic01Add02
theorem Semantic01Sum1 : Semantic01Tail1.sum = (word 1450301641 1381306447 191384994 320363179 0 0 0 0) := by
  rw [Semantic01Tail1]
  exact sum_step _ _ _ _ Semantic01Sum2 Semantic01Add01
theorem Semantic01Sum0 : Semantic01Tail0.sum = (word 893436910 813041360 546781967 1227708198 0 0 0 0) := by
  rw [Semantic01Tail0]
  exact sum_step _ _ _ _ Semantic01Sum1 Semantic01Add00
theorem Semantic01Boundary : (AspisR1.OpeningPolynomialView.polynomial Semantic01Coefficients).eval 0 +
    (AspisR1.OpeningPolynomialView.polynomial Semantic01Coefficients).eval 1 = (word 336572179 244776273 902178940 2135053217 0 0 0 0) := by
  rw [polynomial_zero,polynomial_one,Semantic01Spine,Semantic01Sum0]
  exact Semantic01BoundaryCell
#print axioms Semantic01Boundary
end AspisRefine.PinnedArithmetic
