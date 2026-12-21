import d1replay.WCoins
import d1replay.WOpenData0
import d1replay.WOpenData1

/-!
# W circle geometry points (`fibrePt`, `lineX/Y/Z`, `zNode`) and `Run.hints`
-/

namespace V2Model.D1Replay
open V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run V2.Sound.Concrete V2.Sound.Geom
open scoped Classical V2.Sound.Concrete

set_option autoImplicit false
set_option maxRecDepth 4096

private theorem wFact_lo_0 : V2.ZK.Honest.Trial.Domain.factored 2065716 = point 58056717 1975431449 := by
  have hp_0 : PowerAt 1 2 1268011823 := seed
  have hp_1 : PowerAt 2 7 777079998 := doubleAt hp_0 7 777079998 (by decide)
  have hp_2 : PowerAt 5 362 873982426 := oddAt hp_1 362 873982426 (by decide)
  have hp_3 : PowerAt 11 978122 536515175 := oddAt hp_2 978122 536515175 (by decide)
  have hp_4 : PowerAt 22 37364290 2024302508 := doubleAt hp_3 37364290 2024302508 (by decide)
  have hp_5 : PowerAt 44 621742329 545390881 := doubleAt hp_4 621742329 545390881 (by decide)
  have hp_6 : PowerAt 89 797347039 1803718760 := oddAt hp_5 797347039 1803718760 (by decide)
  have hp_7 : PowerAt 178 1966870087 1210006847 := doubleAt hp_6 1966870087 1210006847 (by decide)
  have hp_8 : PowerAt 357 2120071580 258855831 := oddAt hp_7 2120071580 258855831 (by decide)
  have hp_9 : PowerAt 714 1565999672 131526384 := doubleAt hp_8 1565999672 131526384 (by decide)
  have hp_10 : PowerAt 1428 243525611 332090494 := doubleAt hp_9 243525611 332090494 (by decide)
  have hp_11 : PowerAt 2856 1149413572 1354438634 := doubleAt hp_10 1149413572 1354438634 (by decide)
  have hp_12 : PowerAt 5712 905600383 502487204 := doubleAt hp_11 905600383 502487204 (by decide)
  have hp_13 : PowerAt 11425 698533264 1226354548 := oddAt hp_12 698533264 1226354548 (by decide)
  have hp_14 : PowerAt 22851 1394544136 1292904786 := oddAt hp_13 1394544136 1292904786 (by decide)
  have hp_15 : PowerAt 45703 960675365 1514807939 := oddAt hp_14 960675365 1514807939 (by decide)
  have hp_16 : PowerAt 91407 1813114951 1518681741 := oddAt hp_15 1813114951 1518681741 (by decide)
  have hp_17 : PowerAt 182815 1083998990 1159642153 := oddAt hp_16 1083998990 1159642153 (by decide)
  have hp_18 : PowerAt 365631 1896624926 902514833 := oddAt hp_17 1896624926 902514833 (by decide)
  have hp_19 : PowerAt 731262 1773733341 1227617585 := doubleAt hp_18 1773733341 1227617585 (by decide)
  have hp_20 : PowerAt 1462525 1233237766 832098782 := oddAt hp_19 1233237766 832098782 (by decide)
  have hp_21 : PowerAt 2925050 439883957 635965350 := doubleAt hp_20 439883957 635965350 (by decide)
  have hp_22 : PowerAt 5850100 904045871 1027391687 := doubleAt hp_21 904045871 1027391687 (by decide)
  have hp_23 : PowerAt 11700200 1015136631 1169849165 := doubleAt hp_22 1015136631 1169849165 (by decide)
  have hp_24 : PowerAt 23400400 1635359858 516877783 := doubleAt hp_23 1635359858 516877783 (by decide)
  have hp_25 : PowerAt 46800800 1664339670 341051007 := doubleAt hp_24 1664339670 341051007 (by decide)
  have hp_26 : PowerAt 93601600 1116120990 655077128 := doubleAt hp_25 1116120990 655077128 (by decide)
  have hp_27 : PowerAt 187203200 58056717 1975431449 := doubleAt hp_26 58056717 1975431449 (by decide)
  exact fibre 2065716 hp_27 (by decide)
private theorem wFact_hi_0 : V2.ZK.Honest.Trial.Domain.factored 2065719 = point 1753641544 929859275 := by
  have hp_0 : PowerAt 1 2 1268011823 := seed
  have hp_1 : PowerAt 3 26 1840308169 := oddAt hp_0 26 1840308169 (by decide)
  have hp_2 : PowerAt 7 5042 1805511207 := oddAt hp_1 5042 1805511207 (by decide)
  have hp_3 : PowerAt 14 50843527 408652122 := doubleAt hp_2 50843527 408652122 (by decide)
  have hp_4 : PowerAt 29 782111509 2035208250 := oddAt hp_3 782111509 2035208250 (by decide)
  have hp_5 : PowerAt 59 329531323 1831382818 := oddAt hp_4 329531323 1831382818 (by decide)
  have hp_6 : PowerAt 118 2029146254 280154270 := doubleAt hp_5 2029146254 280154270 (by decide)
  have hp_7 : PowerAt 236 1882349838 1929949081 := doubleAt hp_6 1882349838 1929949081 (by decide)
  have hp_8 : PowerAt 473 1754927637 1983922795 := oddAt hp_7 1754927637 1983922795 (by decide)
  have hp_9 : PowerAt 946 1342970141 165874054 := doubleAt hp_8 1342970141 165874054 (by decide)
  have hp_10 : PowerAt 1893 1309480428 1805734622 := oddAt hp_9 1309480428 1805734622 (by decide)
  have hp_11 : PowerAt 3786 1994459963 517460978 := doubleAt hp_10 1994459963 517460978 (by decide)
  have hp_12 : PowerAt 7572 557395951 610328705 := doubleAt hp_11 557395951 610328705 (by decide)
  have hp_13 : PowerAt 15144 269381321 1302791207 := doubleAt hp_12 269381321 1302791207 (by decide)
  have hp_14 : PowerAt 30288 1608642118 1603620155 := doubleAt hp_13 1608642118 1603620155 (by decide)
  have hp_15 : PowerAt 60577 2057003588 1906350215 := oddAt hp_14 2057003588 1906350215 (by decide)
  have hp_16 : PowerAt 121155 1162360035 887498248 := oddAt hp_15 1162360035 887498248 (by decide)
  have hp_17 : PowerAt 242311 408855389 1382984688 := oddAt hp_16 408855389 1382984688 (by decide)
  have hp_18 : PowerAt 484623 1671414658 1389987162 := oddAt hp_17 1671414658 1389987162 (by decide)
  have hp_19 : PowerAt 969247 1773453642 2071026779 := oddAt hp_18 1773453642 2071026779 (by decide)
  have hp_20 : PowerAt 1938495 472495357 1341146854 := oddAt hp_19 472495357 1341146854 (by decide)
  have hp_21 : PowerAt 3876990 778182044 226019742 := doubleAt hp_20 778182044 226019742 (by decide)
  have hp_22 : PowerAt 7753981 1631398544 1437106426 := oddAt hp_21 1631398544 1437106426 (by decide)
  have hp_23 : PowerAt 15507962 1931789689 355230286 := doubleAt hp_22 1931789689 355230286 (by decide)
  have hp_24 : PowerAt 31015924 2145329453 860415148 := doubleAt hp_23 2145329453 860415148 (by decide)
  have hp_25 : PowerAt 62031848 1826740584 1152659152 := doubleAt hp_24 1826740584 1152659152 (by decide)
  have hp_26 : PowerAt 124063696 2082492222 138750679 := doubleAt hp_25 2082492222 138750679 (by decide)
  have hp_27 : PowerAt 248127392 1623976296 1069261303 := doubleAt hp_26 1623976296 1069261303 (by decide)
  have hp_28 : PowerAt 496254784 300104296 1399175479 := doubleAt hp_27 300104296 1399175479 (by decide)
  have hp_29 : PowerAt 992509568 1753641544 929859275 := doubleAt hp_28 1753641544 929859275 (by decide)
  exact fibre 2065719 hp_29 (by decide)
theorem wGeom_0 :
    fibrePt (withdrawalOrd ⟨0, by decide⟩) = ((58056717 : M), (1975431449 : M)) ∧
    lineX (withdrawalOrd ⟨0, by decide⟩).1 = (1008822124 : M) ∧
    lineY (withdrawalOrd ⟨0, by decide⟩).1 = (1467905625 : M) ∧
    lineZ (withdrawalOrd ⟨0, by decide⟩).1 = (532602489 : M) ∧
    zNode (withdrawalOrd ⟨0, by decide⟩).1 = (631458594 : M) := by
  have hu : (Exchange.line (withdrawalOrd ⟨0, by decide⟩)).val = 2065716 := by decide
  have hlo : (Exchange.line ((withdrawalOrd ⟨0, by decide⟩).1, 0)).val = 2065716 := by decide
  have hhi : (Exchange.line ((withdrawalOrd ⟨0, by decide⟩).1, 3)).val = 2065719 := by decide
  have hpt : fibrePt (withdrawalOrd ⟨0, by decide⟩) = ((58056717 : M), (1975431449 : M)) :=
    fibrePt_of_factored _ (by rw [hu]; exact wFact_lo_0)
  have hlx : lineX (withdrawalOrd ⟨0, by decide⟩).1 = (1008822124 : M) :=
    (lineX_of_factored _ (by rw [hlo]; exact wFact_lo_0)).trans (by decide)
  have hly : lineY (withdrawalOrd ⟨0, by decide⟩).1 = (1467905625 : M) :=
    (lineY_of_factored _ (by rw [hhi]; exact wFact_hi_0)).trans (by decide)
  have hlz : lineZ (withdrawalOrd ⟨0, by decide⟩).1 = (532602489 : M) :=
    (lineZ_of_lineX _ hlx).trans (by decide)
  have hzn : zNode (withdrawalOrd ⟨0, by decide⟩).1 = (631458594 : M) :=
    (zNode_of_lineZ _ hlz).trans (by decide)
  exact ⟨hpt, hlx, hly, hlz, hzn⟩

private theorem wGoodRow_0 :
    GoodRow (withdrawalOrd ⟨0, by decide⟩) (fun k => Run.hint wProof ⟨0, by decide⟩ k) := by
  have hu : (Exchange.line (withdrawalOrd ⟨0, by decide⟩)).val = 2065716 := by decide
  have hlo : (Exchange.line ((withdrawalOrd ⟨0, by decide⟩).1, 0)).val = 2065716 := by decide
  have hhi : (Exchange.line ((withdrawalOrd ⟨0, by decide⟩).1, 3)).val = 2065719 := by decide
  have hw : (fun k => Run.hint wProof ⟨0, by decide⟩ k) = row 1377981654 1655035666 1095451596 1166921182 179906642 := by
    funext k; fin_cases k
    · exact wHints_0.1
    · exact wHints_0.2.1
    · exact wHints_0.2.2.1
    · exact wHints_0.2.2.2.1
    · exact wHints_0.2.2.2.2
  rw [hw]
  refine verifyRow (withdrawalOrd ⟨0, by decide⟩) _ (by rw [hu]; exact wFact_lo_0)
    (by rw [hlo]; exact wFact_lo_0) (by rw [hhi]; exact wFact_hi_0) ?_
  intro k; fin_cases k <;> exact ⟨by decide, by decide⟩

private theorem wFact_lo_1 : V2.ZK.Honest.Trial.Domain.factored 1206644 = point 1084532949 736326461 := by
  have hp_0 : PowerAt 1 2 1268011823 := seed
  have hp_1 : PowerAt 2 7 777079998 := doubleAt hp_0 7 777079998 (by decide)
  have hp_2 : PowerAt 5 362 873982426 := oddAt hp_1 362 873982426 (by decide)
  have hp_3 : PowerAt 11 978122 536515175 := oddAt hp_2 978122 536515175 (by decide)
  have hp_4 : PowerAt 23 691927567 1485906996 := oddAt hp_3 691927567 1485906996 (by decide)
  have hp_5 : PowerAt 46 1969372712 2106756523 := doubleAt hp_4 1969372712 2106756523 (by decide)
  have hp_6 : PowerAt 93 1406255700 949804171 := oddAt hp_5 1406255700 949804171 (by decide)
  have hp_7 : PowerAt 186 522032805 1817076066 := doubleAt hp_6 522032805 1817076066 (by decide)
  have hp_8 : PowerAt 372 1865434190 2013555186 := doubleAt hp_7 1865434190 2013555186 (by decide)
  have hp_9 : PowerAt 745 456945516 1283218984 := oddAt hp_8 456945516 1283218984 (by decide)
  have hp_10 : PowerAt 1490 1909776947 367186746 := doubleAt hp_9 1909776947 367186746 (by decide)
  have hp_11 : PowerAt 2981 818347550 1487973754 := oddAt hp_10 818347550 1487973754 (by decide)
  have hp_12 : PowerAt 5963 566700455 214127456 := oddAt hp_11 566700455 214127456 (by decide)
  have hp_13 : PowerAt 11926 1051042972 495449571 := doubleAt hp_12 1051042972 495449571 (by decide)
  have hp_14 : PowerAt 23852 322116036 944023894 := doubleAt hp_13 322116036 944023894 (by decide)
  have hp_15 : PowerAt 47705 481462529 193585007 := oddAt hp_14 481462529 193585007 (by decide)
  have hp_16 : PowerAt 95410 441077229 734072519 := doubleAt hp_15 441077229 734072519 (by decide)
  have hp_17 : PowerAt 190820 474320998 794709238 := doubleAt hp_16 474320998 794709238 (by decide)
  have hp_18 : PowerAt 381641 1422791354 241355360 := oddAt hp_17 1422791354 241355360 (by decide)
  have hp_19 : PowerAt 763282 1506600696 294883151 := doubleAt hp_18 1506600696 294883151 (by decide)
  have hp_20 : PowerAt 1526565 1085170427 959505008 := oddAt hp_19 1085170427 959505008 (by decide)
  have hp_21 : PowerAt 3053130 676390226 491159403 := doubleAt hp_20 676390226 491159403 (by decide)
  have hp_22 : PowerAt 6106260 448602478 108011316 := doubleAt hp_21 448602478 108011316 (by decide)
  have hp_23 : PowerAt 12212520 2092888217 366922710 := doubleAt hp_22 2092888217 366922710 (by decide)
  have hp_24 : PowerAt 24425040 1838978267 1858719839 := doubleAt hp_23 1838978267 1858719839 (by decide)
  have hp_25 : PowerAt 48850080 984006867 2109677318 := doubleAt hp_24 984006867 2109677318 (by decide)
  have hp_26 : PowerAt 97700160 864177098 1587214998 := doubleAt hp_25 864177098 1587214998 (by decide)
  have hp_27 : PowerAt 195400320 1084532949 736326461 := doubleAt hp_26 1084532949 736326461 (by decide)
  exact fibre 1206644 hp_27 (by decide)
private theorem wFact_hi_1 : V2.ZK.Honest.Trial.Domain.factored 1206647 = point 1697901374 1911985015 := by
  have hp_0 : PowerAt 1 2 1268011823 := seed
  have hp_1 : PowerAt 3 26 1840308169 := oddAt hp_0 26 1840308169 (by decide)
  have hp_2 : PowerAt 7 5042 1805511207 := oddAt hp_1 5042 1805511207 (by decide)
  have hp_3 : PowerAt 14 50843527 408652122 := doubleAt hp_2 50843527 408652122 (by decide)
  have hp_4 : PowerAt 29 782111509 2035208250 := oddAt hp_3 782111509 2035208250 (by decide)
  have hp_5 : PowerAt 59 329531323 1831382818 := oddAt hp_4 329531323 1831382818 (by decide)
  have hp_6 : PowerAt 119 2017000003 1501730632 := oddAt hp_5 2017000003 1501730632 (by decide)
  have hp_7 : PowerAt 238 1707325511 1098406816 := doubleAt hp_6 1707325511 1098406816 (by decide)
  have hp_8 : PowerAt 477 563688045 156476173 := oddAt hp_7 563688045 156476173 (by decide)
  have hp_9 : PowerAt 954 1712648070 1633247343 := doubleAt hp_8 1712648070 1633247343 (by decide)
  have hp_10 : PowerAt 1908 1290385052 1816035369 := doubleAt hp_9 1290385052 1816035369 (by decide)
  have hp_11 : PowerAt 3817 127648165 1370525612 := oddAt hp_10 127648165 1370525612 (by decide)
  have hp_12 : PowerAt 7634 762836509 1916316213 := doubleAt hp_11 762836509 1916316213 (by decide)
  have hp_13 : PowerAt 15269 452825834 1482950408 := oddAt hp_12 452825834 1482950408 (by decide)
  have hp_14 : PowerAt 30539 1585456269 869592024 := oddAt hp_13 1585456269 869592024 (by decide)
  have hp_15 : PowerAt 61078 1207523138 1063849415 := doubleAt hp_14 1207523138 1063849415 (by decide)
  have hp_16 : PowerAt 122156 1093984013 267776787 := doubleAt hp_15 1093984013 267776787 (by decide)
  have hp_17 : PowerAt 244313 1449691511 780303319 := oddAt hp_16 1449691511 780303319 (by decide)
  have hp_18 : PowerAt 488626 1370146513 928419386 := doubleAt hp_17 1370146513 928419386 (by decide)
  have hp_19 : PowerAt 977252 1009646645 519776392 := doubleAt hp_18 1009646645 519776392 (by decide)
  have hp_20 : PowerAt 1954505 1598311243 564520673 := oddAt hp_19 1598311243 564520673 (by decide)
  have hp_21 : PowerAt 3909010 231282777 1142638695 := doubleAt hp_20 231282777 1142638695 (by decide)
  have hp_22 : PowerAt 7818021 930225881 1930242664 := oddAt hp_21 930225881 1930242664 (by decide)
  have hp_23 : PowerAt 15636042 637540452 2056174505 := doubleAt hp_22 637540452 2056174505 (by decide)
  have hp_24 : PowerAt 31272084 2067131157 2004302377 := doubleAt hp_23 2067131157 2004302377 (by decide)
  have hp_25 : PowerAt 62544168 643206264 1598986767 := doubleAt hp_24 643206264 1598986767 (by decide)
  have hp_26 : PowerAt 125088336 845032536 22832215 := doubleAt hp_25 845032536 22832215 (by decide)
  have hp_27 : PowerAt 250176672 406875227 1593381592 := doubleAt hp_26 406875227 1593381592 (by decide)
  have hp_28 : PowerAt 500353344 1609196238 1022797439 := doubleAt hp_27 1609196238 1022797439 (by decide)
  have hp_29 : PowerAt 1000706688 1697901374 1911985015 := doubleAt hp_28 1697901374 1911985015 (by decide)
  exact fibre 1206647 hp_29 (by decide)
private theorem wFact_u_1 : V2.ZK.Honest.Trial.Domain.factored 1206646 = point 235498632 1697901374 := by
  have hp_0 : PowerAt 1 2 1268011823 := seed
  have hp_1 : PowerAt 3 26 1840308169 := oddAt hp_0 26 1840308169 (by decide)
  have hp_2 : PowerAt 6 1351 1206744320 := doubleAt hp_1 1351 1206744320 (by decide)
  have hp_3 : PowerAt 13 13623482 287907154 := oddAt hp_2 13623482 287907154 (by decide)
  have hp_4 : PowerAt 27 786540561 1772609839 := oddAt hp_3 786540561 1772609839 (by decide)
  have hp_5 : PowerAt 55 1031310599 2131224704 := oddAt hp_4 1031310599 2131224704 (by decide)
  have hp_6 : PowerAt 110 1871453256 445548378 := doubleAt hp_5 1871453256 445548378 (by decide)
  have hp_7 : PowerAt 221 1818458494 2013272533 := oddAt hp_6 1818458494 2013272533 (by decide)
  have hp_8 : PowerAt 442 969476270 914192185 := doubleAt hp_7 969476270 914192185 (by decide)
  have hp_9 : PowerAt 884 1866152823 884377881 := doubleAt hp_8 1866152823 884377881 (by decide)
  have hp_10 : PowerAt 1769 1666330017 1137808913 := oddAt hp_9 1666330017 1137808913 (by decide)
  have hp_11 : PowerAt 3538 749643057 780403815 := doubleAt hp_10 749643057 780403815 (by decide)
  have hp_12 : PowerAt 7077 278498387 672564253 := oddAt hp_11 278498387 672564253 (by decide)
  have hp_13 : PowerAt 14155 1536835866 1071287726 := oddAt hp_12 1536835866 1071287726 (by decide)
  have hp_14 : PowerAt 28310 1120438835 2031340452 := doubleAt hp_13 1120438835 2031340452 (by decide)
  have hp_15 : PowerAt 56620 1380326843 1409794217 := doubleAt hp_14 1380326843 1409794217 (by decide)
  have hp_16 : PowerAt 113241 983000094 458144327 := oddAt hp_15 983000094 458144327 (by decide)
  have hp_17 : PowerAt 226482 1790620314 1824330219 := doubleAt hp_16 1790620314 1824330219 (by decide)
  have hp_18 : PowerAt 452964 1254201734 456570202 := doubleAt hp_17 1254201734 456570202 (by decide)
  have hp_19 : PowerAt 905929 2114277427 942945480 := oddAt hp_18 2114277427 942945480 (by decide)
  have hp_20 : PowerAt 1811858 1449181324 1682274844 := doubleAt hp_19 1449181324 1682274844 (by decide)
  have hp_21 : PowerAt 3623717 1082268586 1683707824 := oddAt hp_20 1082268586 1683707824 (by decide)
  have hp_22 : PowerAt 7247434 2018498971 28766812 := doubleAt hp_21 2018498971 28766812 (by decide)
  have hp_23 : PowerAt 14494868 259005272 308977020 := doubleAt hp_22 259005272 308977020 (by decide)
  have hp_24 : PowerAt 28989736 59813296 2138418330 := doubleAt hp_23 59813296 2138418330 (by decide)
  have hp_25 : PowerAt 57979472 2011269462 493821572 := doubleAt hp_24 2011269462 493821572 (by decide)
  have hp_26 : PowerAt 115958944 775955275 1216094014 := doubleAt hp_25 775955275 1216094014 (by decide)
  have hp_27 : PowerAt 231917888 1579655923 78060769 := doubleAt hp_26 1579655923 78060769 (by decide)
  have hp_28 : PowerAt 463835776 235498632 1697901374 := doubleAt hp_27 235498632 1697901374 (by decide)
  exact fibre 1206646 hp_28 (by decide)
theorem wGeom_1 :
    fibrePt (withdrawalOrd ⟨1, by decide⟩) = ((235498632 : M), (1697901374 : M)) ∧
    lineX (withdrawalOrd ⟨1, by decide⟩).1 = (1103854526 : M) ∧
    lineY (withdrawalOrd ⟨1, by decide⟩).1 = (499502754 : M) ∧
    lineZ (withdrawalOrd ⟨1, by decide⟩).1 = (837557335 : M) ∧
    zNode (withdrawalOrd ⟨1, by decide⟩).1 = (1241988503 : M) := by
  have hu : (Exchange.line (withdrawalOrd ⟨1, by decide⟩)).val = 1206646 := by decide
  have hlo : (Exchange.line ((withdrawalOrd ⟨1, by decide⟩).1, 0)).val = 1206644 := by decide
  have hhi : (Exchange.line ((withdrawalOrd ⟨1, by decide⟩).1, 3)).val = 1206647 := by decide
  have hpt : fibrePt (withdrawalOrd ⟨1, by decide⟩) = ((235498632 : M), (1697901374 : M)) :=
    fibrePt_of_factored _ (by rw [hu]; exact wFact_u_1)
  have hlx : lineX (withdrawalOrd ⟨1, by decide⟩).1 = (1103854526 : M) :=
    (lineX_of_factored _ (by rw [hlo]; exact wFact_lo_1)).trans (by decide)
  have hly : lineY (withdrawalOrd ⟨1, by decide⟩).1 = (499502754 : M) :=
    (lineY_of_factored _ (by rw [hhi]; exact wFact_hi_1)).trans (by decide)
  have hlz : lineZ (withdrawalOrd ⟨1, by decide⟩).1 = (837557335 : M) :=
    (lineZ_of_lineX _ hlx).trans (by decide)
  have hzn : zNode (withdrawalOrd ⟨1, by decide⟩).1 = (1241988503 : M) :=
    (zNode_of_lineZ _ hlz).trans (by decide)
  exact ⟨hpt, hlx, hly, hlz, hzn⟩

private theorem wGoodRow_1 :
    GoodRow (withdrawalOrd ⟨1, by decide⟩) (fun k => Run.hint wProof ⟨1, by decide⟩ k) := by
  have hu : (Exchange.line (withdrawalOrd ⟨1, by decide⟩)).val = 1206646 := by decide
  have hlo : (Exchange.line ((withdrawalOrd ⟨1, by decide⟩).1, 0)).val = 1206644 := by decide
  have hhi : (Exchange.line ((withdrawalOrd ⟨1, by decide⟩).1, 3)).val = 1206647 := by decide
  have hw : (fun k => Run.hint wProof ⟨1, by decide⟩ k) = row 1510950413 195454769 220331018 1591385642 1152263244 := by
    funext k; fin_cases k
    · exact wHints_1.1
    · exact wHints_1.2.1
    · exact wHints_1.2.2.1
    · exact wHints_1.2.2.2.1
    · exact wHints_1.2.2.2.2
  rw [hw]
  refine verifyRow (withdrawalOrd ⟨1, by decide⟩) _ (by rw [hu]; exact wFact_u_1)
    (by rw [hlo]; exact wFact_lo_1) (by rw [hhi]; exact wFact_hi_1) ?_
  intro k; fin_cases k <;> exact ⟨by decide, by decide⟩

private theorem wFact_lo_2 : V2.ZK.Honest.Trial.Domain.factored 684636 = point 1415469523 697307928 := by
  have hp_0 : PowerAt 1 2 1268011823 := seed
  have hp_1 : PowerAt 3 26 1840308169 := oddAt hp_0 26 1840308169 (by decide)
  have hp_2 : PowerAt 7 5042 1805511207 := oddAt hp_1 5042 1805511207 (by decide)
  have hp_3 : PowerAt 14 50843527 408652122 := doubleAt hp_2 50843527 408652122 (by decide)
  have hp_4 : PowerAt 29 782111509 2035208250 := oddAt hp_3 782111509 2035208250 (by decide)
  have hp_5 : PowerAt 58 1487208781 1372260843 := doubleAt hp_4 1487208781 1372260843 (by decide)
  have hp_6 : PowerAt 116 894357328 342875169 := doubleAt hp_5 894357328 342875169 (by decide)
  have hp_7 : PowerAt 233 145382460 620920719 := oddAt hp_6 145382460 620920719 (by decide)
  have hp_8 : PowerAt 466 1124251816 63530739 := doubleAt hp_7 1124251816 63530739 (by decide)
  have hp_9 : PowerAt 932 1976405820 1310158830 := doubleAt hp_8 1976405820 1310158830 (by decide)
  have hp_10 : PowerAt 1865 23835306 937547952 := oddAt hp_9 23835306 937547952 (by decide)
  have hp_11 : PowerAt 3731 994924554 1570260494 := oddAt hp_10 994924554 1570260494 (by decide)
  have hp_12 : PowerAt 7463 1244207318 212321688 := oddAt hp_11 1244207318 212321688 (by decide)
  have hp_13 : PowerAt 14926 869845402 1457846011 := doubleAt hp_12 869845402 1457846011 (by decide)
  have hp_14 : PowerAt 29852 122077416 658773830 := doubleAt hp_13 122077416 658773830 (by decide)
  have hp_15 : PowerAt 59705 1010531664 532140453 := oddAt hp_14 1010531664 532140453 (by decide)
  have hp_16 : PowerAt 119410 958280769 1837496634 := doubleAt hp_15 958280769 1837496634 (by decide)
  have hp_17 : PowerAt 238821 115297017 284669560 := oddAt hp_16 115297017 284669560 (by decide)
  have hp_18 : PowerAt 477642 1078113662 1044431243 := doubleAt hp_17 1078113662 1044431243 (by decide)
  have hp_19 : PowerAt 955284 1808565387 1671083952 := doubleAt hp_18 1808565387 1671083952 (by decide)
  have hp_20 : PowerAt 1910569 1939418266 650797352 := oddAt hp_19 1939418266 650797352 (by decide)
  have hp_21 : PowerAt 3821138 947814443 348332429 := doubleAt hp_20 947814443 348332429 (by decide)
  have hp_22 : PowerAt 7642276 651978950 1681525879 := doubleAt hp_21 651978950 1681525879 (by decide)
  have hp_23 : PowerAt 15284552 637248963 827300634 := doubleAt hp_22 637248963 827300634 (by decide)
  have hp_24 : PowerAt 30569104 1106819636 58046259 := doubleAt hp_23 1106819636 58046259 (by decide)
  have hp_25 : PowerAt 61138208 744502782 1382648062 := doubleAt hp_24 744502782 1382648062 (by decide)
  have hp_26 : PowerAt 122276416 1384852198 63534603 := doubleAt hp_25 1384852198 63534603 (by decide)
  have hp_27 : PowerAt 244552832 1415469523 697307928 := doubleAt hp_26 1415469523 697307928 (by decide)
  exact fibre 684636 hp_27 (by decide)
private theorem wFact_hi_2 : V2.ZK.Honest.Trial.Domain.factored 684639 = point 1554142513 1233781265 := by
  have hp_0 : PowerAt 1 2 1268011823 := seed
  have hp_1 : PowerAt 3 26 1840308169 := oddAt hp_0 26 1840308169 (by decide)
  have hp_2 : PowerAt 7 5042 1805511207 := oddAt hp_1 5042 1805511207 (by decide)
  have hp_3 : PowerAt 15 189750626 1346701334 := oddAt hp_2 189750626 1346701334 (by decide)
  have hp_4 : PowerAt 31 1573085977 950501897 := oddAt hp_3 1573085977 950501897 (by decide)
  have hp_5 : PowerAt 62 440589667 369146577 := doubleAt hp_4 440589667 369146577 (by decide)
  have hp_6 : PowerAt 125 228087554 1931649501 := oddAt hp_5 228087554 1931649501 (by decide)
  have hp_7 : PowerAt 250 1254622717 393467164 := doubleAt hp_6 1254622717 393467164 (by decide)
  have hp_8 : PowerAt 500 373864208 678267884 := doubleAt hp_7 373864208 678267884 (by decide)
  have hp_9 : PowerAt 1001 915586425 437148780 := oddAt hp_8 915586425 437148780 (by decide)
  have hp_10 : PowerAt 2002 453555856 1735569913 := doubleAt hp_9 453555856 1735569913 (by decide)
  have hp_11 : PowerAt 4004 567115064 1196997794 := doubleAt hp_10 567115064 1196997794 (by decide)
  have hp_12 : PowerAt 8009 819318180 475999554 := oddAt hp_11 819318180 475999554 (by decide)
  have hp_13 : PowerAt 16019 1520147240 1379122494 := oddAt hp_12 1520147240 1379122494 (by decide)
  have hp_14 : PowerAt 32039 38982970 218333691 := oddAt hp_13 38982970 218333691 (by decide)
  have hp_15 : PowerAt 64078 1704508111 1831307173 := doubleAt hp_14 1704508111 1831307173 (by decide)
  have hp_16 : PowerAt 128156 160063705 1782579045 := doubleAt hp_15 160063705 1782579045 (by decide)
  have hp_17 : PowerAt 256313 1828492968 230420470 := oddAt hp_16 1828492968 230420470 (by decide)
  have hp_18 : PowerAt 512626 543882715 1469223972 := doubleAt hp_17 543882715 1469223972 (by decide)
  have hp_19 : PowerAt 1025253 1591852221 467188064 := oddAt hp_18 1591852221 467188064 (by decide)
  have hp_20 : PowerAt 2050506 1131052466 1917796367 := doubleAt hp_19 1131052466 1917796367 (by decide)
  have hp_21 : PowerAt 4101012 1229080549 966321583 := doubleAt hp_20 1229080549 966321583 (by decide)
  have hp_22 : PowerAt 8202025 621730534 2119448728 := oddAt hp_21 621730534 2119448728 (by decide)
  have hp_23 : PowerAt 16404050 1713257939 1501467737 := doubleAt hp_22 1713257939 1501467737 (by decide)
  have hp_24 : PowerAt 32808100 62188333 419625710 := doubleAt hp_23 62188333 419625710 (by decide)
  have hp_25 : PowerAt 65616200 987644235 937427897 := doubleAt hp_24 987644235 937427897 (by decide)
  have hp_26 : PowerAt 131232400 1268527646 2070359507 := doubleAt hp_25 1268527646 2070359507 (by decide)
  have hp_27 : PowerAt 262464800 1041435058 1191657290 := doubleAt hp_26 1041435058 1191657290 (by decide)
  have hp_28 : PowerAt 524929600 231270394 1248288033 := doubleAt hp_27 231270394 1248288033 (by decide)
  have hp_29 : PowerAt 1049859200 1554142513 1233781265 := doubleAt hp_28 1554142513 1233781265 (by decide)
  exact fibre 684639 hp_29 (by decide)
private theorem wFact_u_2 : V2.ZK.Honest.Trial.Domain.factored 684638 = point 913702382 1554142513 := by
  have hp_0 : PowerAt 1 2 1268011823 := seed
  have hp_1 : PowerAt 3 26 1840308169 := oddAt hp_0 26 1840308169 (by decide)
  have hp_2 : PowerAt 7 5042 1805511207 := oddAt hp_1 5042 1805511207 (by decide)
  have hp_3 : PowerAt 15 189750626 1346701334 := oddAt hp_2 189750626 1346701334 (by decide)
  have hp_4 : PowerAt 30 1662541195 209556625 := doubleAt hp_3 1662541195 209556625 (by decide)
  have hp_5 : PowerAt 61 1141618368 506862428 := oddAt hp_4 1141618368 506862428 (by decide)
  have hp_6 : PowerAt 122 910427772 437706403 := doubleAt hp_5 910427772 437706403 (by decide)
  have hp_7 : PowerAt 244 840379230 2035177650 := doubleAt hp_6 840379230 2035177650 (by decide)
  have hp_8 : PowerAt 489 561470423 1602268084 := oddAt hp_7 561470423 1602268084 (by decide)
  have hp_9 : PowerAt 978 1932071536 528143660 := doubleAt hp_8 1932071536 528143660 (by decide)
  have hp_10 : PowerAt 1956 1637848734 1513201997 := doubleAt hp_9 1637848734 1513201997 (by decide)
  have hp_11 : PowerAt 3913 1878357543 809840262 := oddAt hp_10 1878357543 809840262 (by decide)
  have hp_12 : PowerAt 7827 109167567 1490795324 := oddAt hp_11 109167567 1490795324 (by decide)
  have hp_13 : PowerAt 15655 615943617 2145978722 := oddAt hp_12 615943617 2145978722 (by decide)
  have hp_14 : PowerAt 31310 1591983921 1114507533 := doubleAt hp_13 1591983921 1114507533 (by decide)
  have hp_15 : PowerAt 62620 1141930708 455925505 := doubleAt hp_14 1141930708 455925505 (by decide)
  have hp_16 : PowerAt 125241 1648076717 43864422 := oddAt hp_15 1648076717 43864422 (by decide)
  have hp_17 : PowerAt 250482 1844002542 1775922272 := doubleAt hp_16 1844002542 1775922272 (by decide)
  have hp_18 : PowerAt 500965 738728668 323348797 := oddAt hp_17 738728668 323348797 (by decide)
  have hp_19 : PowerAt 1001930 1064173588 1822148101 := doubleAt hp_18 1064173588 1822148101 (by decide)
  have hp_20 : PowerAt 2003860 289230935 105313172 := doubleAt hp_19 289230935 105313172 (by decide)
  have hp_21 : PowerAt 4007721 943898339 1747185287 := oddAt hp_20 943898339 1747185287 (by decide)
  have hp_22 : PowerAt 8015442 1211665978 1861317578 := doubleAt hp_21 1211665978 1861317578 (by decide)
  have hp_23 : PowerAt 16030884 575159364 1735277469 := doubleAt hp_22 575159364 1735277469 (by decide)
  have hp_24 : PowerAt 32061768 456979887 305696892 := doubleAt hp_23 456979887 305696892 (by decide)
  have hp_25 : PowerAt 64123536 188253341 398727542 := doubleAt hp_24 188253341 398727542 (by decide)
  have hp_26 : PowerAt 128247072 280768528 747871217 := doubleAt hp_25 280768528 747871217 (by decide)
  have hp_27 : PowerAt 256494144 1164723041 579721264 := doubleAt hp_26 1164723041 579721264 (by decide)
  have hp_28 : PowerAt 512988288 913702382 1554142513 := doubleAt hp_27 913702382 1554142513 (by decide)
  exact fibre 684638 hp_28 (by decide)
theorem wGeom_2 :
    fibrePt (withdrawalOrd ⟨2, by decide⟩) = ((913702382 : M), (1554142513 : M)) ∧
    lineX (withdrawalOrd ⟨2, by decide⟩).1 = (204013236 : M) ∧
    lineY (withdrawalOrd ⟨2, by decide⟩).1 = (1389328238 : M) ∧
    lineZ (withdrawalOrd ⟨2, by decide⟩).1 = (1839388388 : M) ∧
    zNode (withdrawalOrd ⟨2, by decide⟩).1 = (1706311787 : M) := by
  have hu : (Exchange.line (withdrawalOrd ⟨2, by decide⟩)).val = 684638 := by decide
  have hlo : (Exchange.line ((withdrawalOrd ⟨2, by decide⟩).1, 0)).val = 684636 := by decide
  have hhi : (Exchange.line ((withdrawalOrd ⟨2, by decide⟩).1, 3)).val = 684639 := by decide
  have hpt : fibrePt (withdrawalOrd ⟨2, by decide⟩) = ((913702382 : M), (1554142513 : M)) :=
    fibrePt_of_factored _ (by rw [hu]; exact wFact_u_2)
  have hlx : lineX (withdrawalOrd ⟨2, by decide⟩).1 = (204013236 : M) :=
    (lineX_of_factored _ (by rw [hlo]; exact wFact_lo_2)).trans (by decide)
  have hly : lineY (withdrawalOrd ⟨2, by decide⟩).1 = (1389328238 : M) :=
    (lineY_of_factored _ (by rw [hhi]; exact wFact_hi_2)).trans (by decide)
  have hlz : lineZ (withdrawalOrd ⟨2, by decide⟩).1 = (1839388388 : M) :=
    (lineZ_of_lineX _ hlx).trans (by decide)
  have hzn : zNode (withdrawalOrd ⟨2, by decide⟩).1 = (1706311787 : M) :=
    (zNode_of_lineZ _ hlz).trans (by decide)
  exact ⟨hpt, hlx, hly, hlz, hzn⟩

private theorem wGoodRow_2 :
    GoodRow (withdrawalOrd ⟨2, by decide⟩) (fun k => Run.hint wProof ⟨2, by decide⟩ k) := by
  have hu : (Exchange.line (withdrawalOrd ⟨2, by decide⟩)).val = 684638 := by decide
  have hlo : (Exchange.line ((withdrawalOrd ⟨2, by decide⟩).1, 0)).val = 684636 := by decide
  have hhi : (Exchange.line ((withdrawalOrd ⟨2, by decide⟩).1, 3)).val = 684639 := by decide
  have hw : (fun k => Run.hint wProof ⟨2, by decide⟩ k) = row 231382167 1560626982 1732447389 1896748446 803277894 := by
    funext k; fin_cases k
    · exact wHints_2.1
    · exact wHints_2.2.1
    · exact wHints_2.2.2.1
    · exact wHints_2.2.2.2.1
    · exact wHints_2.2.2.2.2
  rw [hw]
  refine verifyRow (withdrawalOrd ⟨2, by decide⟩) _ (by rw [hu]; exact wFact_u_2)
    (by rw [hlo]; exact wFact_lo_2) (by rw [hhi]; exact wFact_hi_2) ?_
  intro k; fin_cases k <;> exact ⟨by decide, by decide⟩

private theorem wFact_lo_3 : V2.ZK.Honest.Trial.Domain.factored 418824 = point 247525196 1725769494 := by
  have hp_0 : PowerAt 1 2 1268011823 := seed
  have hp_1 : PowerAt 2 7 777079998 := doubleAt hp_0 7 777079998 (by decide)
  have hp_2 : PowerAt 4 97 141701737 := doubleAt hp_1 97 141701737 (by decide)
  have hp_3 : PowerAt 8 18817 1720333214 := doubleAt hp_2 18817 1720333214 (by decide)
  have hp_4 : PowerAt 16 708158977 683185920 := doubleAt hp_3 708158977 683185920 (by decide)
  have hp_5 : PowerAt 32 334835419 1444967316 := doubleAt hp_4 334835419 1444967316 (by decide)
  have hp_6 : PowerAt 64 2042371533 1362265296 := doubleAt hp_5 2042371533 1362265296 (by decide)
  have hp_7 : PowerAt 129 635733977 1147342686 := oddAt hp_6 635733977 1147342686 (by decide)
  have hp_8 : PowerAt 258 262969597 504539214 := doubleAt hp_7 262969597 504539214 (by decide)
  have hp_9 : PowerAt 516 782339391 1827324837 := doubleAt hp_8 782339391 1827324837 (by decide)
  have hp_10 : PowerAt 1033 2064183764 1276892506 := oddAt hp_9 2064183764 1276892506 (by decide)
  have hp_11 : PowerAt 2067 1273737370 1276129250 := oddAt hp_10 1273737370 1276129250 (by decide)
  have hp_12 : PowerAt 4134 993002279 1953984856 := doubleAt hp_11 993002279 1953984856 (by decide)
  have hp_13 : PowerAt 8268 135301558 1170347167 := doubleAt hp_12 135301558 1170347167 (by decide)
  have hp_14 : PowerAt 16537 1910908535 1841046117 := oddAt hp_13 1910908535 1841046117 (by decide)
  have hp_15 : PowerAt 33075 532629117 837815006 := oddAt hp_14 532629117 837815006 (by decide)
  have hp_16 : PowerAt 66150 530364931 509970800 := doubleAt hp_15 530364931 509970800 (by decide)
  have hp_17 : PowerAt 132300 2034109456 1906022153 := doubleAt hp_16 2034109456 1906022153 (by decide)
  have hp_18 : PowerAt 264600 1448205252 1261438674 := doubleAt hp_17 1448205252 1261438674 (by decide)
  have hp_19 : PowerAt 529201 447128035 1464312859 := oddAt hp_18 447128035 1464312859 (by decide)
  have hp_20 : PowerAt 1058402 1956623346 1490245412 := doubleAt hp_19 1956623346 1490245412 (by decide)
  have hp_21 : PowerAt 2116804 2125798489 2080492749 := doubleAt hp_20 2125798489 2080492749 (by decide)
  have hp_22 : PowerAt 4233608 1691766277 2037495235 := doubleAt hp_21 1691766277 2037495235 (by decide)
  have hp_23 : PowerAt 8467216 2133236123 43008484 := doubleAt hp_22 2133236123 43008484 (by decide)
  have hp_24 : PowerAt 16934432 2096795801 1446650022 := doubleAt hp_23 2096795801 1446650022 (by decide)
  have hp_25 : PowerAt 33868864 1561312302 852491151 := doubleAt hp_24 1561312302 852491151 (by decide)
  have hp_26 : PowerAt 67737728 247525196 1725769494 := doubleAt hp_25 247525196 1725769494 (by decide)
  exact fibre 418824 hp_26 (by decide)
private theorem wFact_hi_3 : V2.ZK.Honest.Trial.Domain.factored 418827 = point 468015132 1959692897 := by
  have hp_0 : PowerAt 1 2 1268011823 := seed
  have hp_1 : PowerAt 3 26 1840308169 := oddAt hp_0 26 1840308169 (by decide)
  have hp_2 : PowerAt 6 1351 1206744320 := doubleAt hp_1 1351 1206744320 (by decide)
  have hp_3 : PowerAt 13 13623482 287907154 := oddAt hp_2 13623482 287907154 (by decide)
  have hp_4 : PowerAt 26 1680257403 1306646628 := doubleAt hp_3 1680257403 1306646628 (by decide)
  have hp_5 : PowerAt 52 601334839 2077241415 := doubleAt hp_4 601334839 2077241415 (by decide)
  have hp_6 : PowerAt 104 595835346 937999867 := doubleAt hp_5 595835346 937999867 (by decide)
  have hp_7 : PowerAt 208 1397719779 1280626794 := doubleAt hp_6 1397719779 1280626794 (by decide)
  have hp_8 : PowerAt 416 1719486678 1121851154 := doubleAt hp_7 1719486678 1121851154 (by decide)
  have hp_9 : PowerAt 832 529167155 49384636 := doubleAt hp_8 529167155 49384636 (by decide)
  have hp_10 : PowerAt 1665 1386513541 509016859 := oddAt hp_9 1386513541 509016859 (by decide)
  have hp_11 : PowerAt 3330 1891243182 1729769854 := doubleAt hp_10 1891243182 1729769854 (by decide)
  have hp_12 : PowerAt 6660 1670689265 537432918 := doubleAt hp_11 1670689265 537432918 (by decide)
  have hp_13 : PowerAt 13321 2136647736 2071322772 := oddAt hp_12 2136647736 2071322772 (by decide)
  have hp_14 : PowerAt 26643 1775890877 865904871 := oddAt hp_13 1775890877 865904871 (by decide)
  have hp_15 : PowerAt 53286 812700277 1448024656 := doubleAt hp_14 812700277 1448024656 (by decide)
  have hp_16 : PowerAt 106572 192042372 1926022939 := doubleAt hp_15 192042372 1926022939 (by decide)
  have hp_17 : PowerAt 213145 1883572956 190002402 := oddAt hp_16 1883572956 190002402 (by decide)
  have hp_18 : PowerAt 426291 501128749 340953007 := oddAt hp_17 501128749 340953007 (by decide)
  have hp_19 : PowerAt 852582 1635773828 125816194 := doubleAt hp_18 1635773828 125816194 (by decide)
  have hp_20 : PowerAt 1705164 791945166 1421300473 := doubleAt hp_19 791945166 1421300473 (by decide)
  have hp_21 : PowerAt 3410328 1243073713 516257464 := doubleAt hp_20 1243073713 516257464 (by decide)
  have hp_22 : PowerAt 6820657 1284197828 1889511737 := oddAt hp_21 1284197828 1889511737 (by decide)
  have hp_23 : PowerAt 13641314 813368327 585115097 := doubleAt hp_22 813368327 585115097 (by decide)
  have hp_24 : PowerAt 27282628 575529695 1113718587 := doubleAt hp_23 575529695 1113718587 (by decide)
  have hp_25 : PowerAt 54565256 281812055 108113306 := doubleAt hp_24 281812055 108113306 (by decide)
  have hp_26 : PowerAt 109130512 536798273 777955142 := doubleAt hp_25 536798273 777955142 (by decide)
  have hp_27 : PowerAt 218261024 83793223 538716058 := doubleAt hp_26 83793223 538716058 (by decide)
  have hp_28 : PowerAt 436522048 272841404 2110830727 := doubleAt hp_27 272841404 2110830727 (by decide)
  have hp_29 : PowerAt 873044096 468015132 1959692897 := doubleAt hp_28 468015132 1959692897 (by decide)
  exact fibre 418827 hp_29 (by decide)
theorem wGeom_3 :
    fibrePt (withdrawalOrd ⟨3, by decide⟩) = ((468015132 : M), (1959692897 : M)) ∧
    lineX (withdrawalOrd ⟨3, by decide⟩).1 = (1187294063 : M) ∧
    lineY (withdrawalOrd ⟨3, by decide⟩).1 = (1560231505 : M) ∧
    lineZ (withdrawalOrd ⟨3, by decide⟩).1 = (533432224 : M) ∧
    zNode (withdrawalOrd ⟨3, by decide⟩).1 = (1325398691 : M) := by
  have hu : (Exchange.line (withdrawalOrd ⟨3, by decide⟩)).val = 418827 := by decide
  have hlo : (Exchange.line ((withdrawalOrd ⟨3, by decide⟩).1, 0)).val = 418824 := by decide
  have hhi : (Exchange.line ((withdrawalOrd ⟨3, by decide⟩).1, 3)).val = 418827 := by decide
  have hpt : fibrePt (withdrawalOrd ⟨3, by decide⟩) = ((468015132 : M), (1959692897 : M)) :=
    fibrePt_of_factored _ (by rw [hu]; exact wFact_hi_3)
  have hlx : lineX (withdrawalOrd ⟨3, by decide⟩).1 = (1187294063 : M) :=
    (lineX_of_factored _ (by rw [hlo]; exact wFact_lo_3)).trans (by decide)
  have hly : lineY (withdrawalOrd ⟨3, by decide⟩).1 = (1560231505 : M) :=
    (lineY_of_factored _ (by rw [hhi]; exact wFact_hi_3)).trans (by decide)
  have hlz : lineZ (withdrawalOrd ⟨3, by decide⟩).1 = (533432224 : M) :=
    (lineZ_of_lineX _ hlx).trans (by decide)
  have hzn : zNode (withdrawalOrd ⟨3, by decide⟩).1 = (1325398691 : M) :=
    (zNode_of_lineZ _ hlz).trans (by decide)
  exact ⟨hpt, hlx, hly, hlz, hzn⟩

private theorem wGoodRow_3 :
    GoodRow (withdrawalOrd ⟨3, by decide⟩) (fun k => Run.hint wProof ⟨3, by decide⟩ k) := by
  have hu : (Exchange.line (withdrawalOrd ⟨3, by decide⟩)).val = 418827 := by decide
  have hlo : (Exchange.line ((withdrawalOrd ⟨3, by decide⟩).1, 0)).val = 418824 := by decide
  have hhi : (Exchange.line ((withdrawalOrd ⟨3, by decide⟩).1, 3)).val = 418827 := by decide
  have hw : (fun k => Run.hint wProof ⟨3, by decide⟩ k) = row 686846660 1202223911 1135113535 1218383522 918603969 := by
    funext k; fin_cases k
    · exact wHints_3.1
    · exact wHints_3.2.1
    · exact wHints_3.2.2.1
    · exact wHints_3.2.2.2.1
    · exact wHints_3.2.2.2.2
  rw [hw]
  refine verifyRow (withdrawalOrd ⟨3, by decide⟩) _ (by rw [hu]; exact wFact_hi_3)
    (by rw [hlo]; exact wFact_lo_3) (by rw [hhi]; exact wFact_hi_3) ?_
  intro k; fin_cases k <;> exact ⟨by decide, by decide⟩

private theorem wFact_lo_4 : V2.ZK.Honest.Trial.Domain.factored 111804 = point 1275573526 457364714 := by
  have hp_0 : PowerAt 1 2 1268011823 := seed
  have hp_1 : PowerAt 3 26 1840308169 := oddAt hp_0 26 1840308169 (by decide)
  have hp_2 : PowerAt 7 5042 1805511207 := oddAt hp_1 5042 1805511207 (by decide)
  have hp_3 : PowerAt 15 189750626 1346701334 := oddAt hp_2 189750626 1346701334 (by decide)
  have hp_4 : PowerAt 30 1662541195 209556625 := doubleAt hp_3 1662541195 209556625 (by decide)
  have hp_5 : PowerAt 61 1141618368 506862428 := oddAt hp_4 1141618368 506862428 (by decide)
  have hp_6 : PowerAt 122 910427772 437706403 := doubleAt hp_5 910427772 437706403 (by decide)
  have hp_7 : PowerAt 244 840379230 2035177650 := doubleAt hp_6 840379230 2035177650 (by decide)
  have hp_8 : PowerAt 489 561470423 1602268084 := oddAt hp_7 561470423 1602268084 (by decide)
  have hp_9 : PowerAt 978 1932071536 528143660 := doubleAt hp_8 1932071536 528143660 (by decide)
  have hp_10 : PowerAt 1957 403767447 1971439061 := oddAt hp_9 403767447 1971439061 (by decide)
  have hp_11 : PowerAt 3915 1420846642 1442831753 := oddAt hp_10 1420846642 1442831753 (by decide)
  have hp_12 : PowerAt 7830 1797830141 1923649852 := doubleAt hp_11 1797830141 1923649852 (by decide)
  have hp_13 : PowerAt 15661 411156335 1290280102 := oddAt hp_12 411156335 1290280102 (by decide)
  have hp_14 : PowerAt 31323 985305517 2080004811 := oddAt hp_13 985305517 2080004811 (by decide)
  have hp_15 : PowerAt 62646 41362875 133757041 := doubleAt hp_14 41362875 133757041 (by decide)
  have hp_16 : PowerAt 125292 183205213 1525169786 := doubleAt hp_15 183205213 1525169786 (by decide)
  have hp_17 : PowerAt 250584 1444995387 624906558 := doubleAt hp_16 1444995387 624906558 (by decide)
  have hp_18 : PowerAt 501168 1706685796 564045437 := doubleAt hp_17 1706685796 564045437 (by decide)
  have hp_19 : PowerAt 1002336 489826550 1723294182 := doubleAt hp_18 489826550 1723294182 (by decide)
  have hp_20 : PowerAt 2004673 1853901552 46806211 := oddAt hp_19 1853901552 46806211 (by decide)
  have hp_21 : PowerAt 4009346 1252607173 2104806396 := doubleAt hp_20 1252607173 2104806396 (by decide)
  have hp_22 : PowerAt 8018692 1547677160 926067949 := doubleAt hp_21 1547677160 926067949 (by decide)
  have hp_23 : PowerAt 16037384 564008919 1304921092 := doubleAt hp_22 564008919 1304921092 (by decide)
  have hp_24 : PowerAt 32074768 1289829436 614692945 := doubleAt hp_23 1289829436 614692945 (by decide)
  have hp_25 : PowerAt 64149536 2074239961 258698759 := doubleAt hp_24 2074239961 258698759 (by decide)
  have hp_26 : PowerAt 128299072 100722615 1407158608 := doubleAt hp_25 100722615 1407158608 (by decide)
  have hp_27 : PowerAt 256598144 1275573526 457364714 := doubleAt hp_26 1275573526 457364714 (by decide)
  exact fibre 111804 hp_27 (by decide)
private theorem wFact_hi_4 : V2.ZK.Honest.Trial.Domain.factored 111807 = point 266981179 989829301 := by
  have hp_0 : PowerAt 1 2 1268011823 := seed
  have hp_1 : PowerAt 3 26 1840308169 := oddAt hp_0 26 1840308169 (by decide)
  have hp_2 : PowerAt 7 5042 1805511207 := oddAt hp_1 5042 1805511207 (by decide)
  have hp_3 : PowerAt 15 189750626 1346701334 := oddAt hp_2 189750626 1346701334 (by decide)
  have hp_4 : PowerAt 31 1573085977 950501897 := oddAt hp_3 1573085977 950501897 (by decide)
  have hp_5 : PowerAt 63 620740300 969723880 := oddAt hp_4 620740300 969723880 (by decide)
  have hp_6 : PowerAt 126 647666107 883025679 := doubleAt hp_5 647666107 883025679 (by decide)
  have hp_7 : PowerAt 253 1147263237 1829594721 := oddAt hp_6 1147263237 1829594721 (by decide)
  have hp_8 : PowerAt 506 1956083444 203253931 := doubleAt hp_7 1956083444 203253931 (by decide)
  have hp_9 : PowerAt 1012 715269835 1012474773 := doubleAt hp_8 715269835 1012474773 (by decide)
  have hp_10 : PowerAt 2025 1591796161 770008481 := oddAt hp_9 1591796161 770008481 (by decide)
  have hp_11 : PowerAt 4050 911299672 1246916815 := doubleAt hp_10 911299672 1246916815 (by decide)
  have hp_12 : PowerAt 8101 1998898883 1653038463 := oddAt hp_11 1998898883 1653038463 (by decide)
  have hp_13 : PowerAt 16203 2071790833 65326133 := oddAt hp_12 2071790833 65326133 (by decide)
  have hp_14 : PowerAt 32406 1093293304 1550808939 := doubleAt hp_13 1093293304 1550808939 (by decide)
  have hp_15 : PowerAt 64813 627943682 2011143933 := oddAt hp_14 627943682 2011143933 (by decide)
  have hp_16 : PowerAt 129627 353211027 1152487235 := oddAt hp_15 353211027 1152487235 (by decide)
  have hp_17 : PowerAt 259254 815852514 213501784 := doubleAt hp_16 815852514 213501784 (by decide)
  have hp_18 : PowerAt 518508 212098425 1135270971 := doubleAt hp_17 212098425 1135270971 (by decide)
  have hp_19 : PowerAt 1037016 2094108557 1551687609 := doubleAt hp_18 2094108557 1551687609 (by decide)
  have hp_20 : PowerAt 2074032 216031684 468838527 := doubleAt hp_19 216031684 468838527 (by decide)
  have hp_21 : PowerAt 4148064 994276213 1752929645 := doubleAt hp_20 994276213 1752929645 (by decide)
  have hp_22 : PowerAt 8296129 2107621913 1198800247 := oddAt hp_21 2107621913 1198800247 (by decide)
  have hp_23 : PowerAt 16592258 654666207 1039123144 := doubleAt hp_22 654666207 1039123144 (by decide)
  have hp_24 : PowerAt 33184516 415758846 1192280146 := doubleAt hp_23 415758846 1192280146 (by decide)
  have hp_25 : PowerAt 66369032 60857440 375225476 := doubleAt hp_24 60857440 375225476 (by decide)
  have hp_26 : PowerAt 132738064 792652215 1948435762 := doubleAt hp_25 792652215 1948435762 (by decide)
  have hp_27 : PowerAt 265476128 451274430 178168855 := doubleAt hp_26 451274430 178168855 (by decide)
  have hp_28 : PowerAt 530952256 2065297243 334593722 := doubleAt hp_27 2065297243 334593722 (by decide)
  have hp_29 : PowerAt 1061904512 266981179 989829301 := doubleAt hp_28 266981179 989829301 (by decide)
  exact fibre 111807 hp_29 (by decide)
theorem wGeom_4 :
    fibrePt (withdrawalOrd ⟨4, by decide⟩) = ((1275573526 : M), (457364714 : M)) ∧
    lineX (withdrawalOrd ⟨4, by decide⟩).1 = (1223330505 : M) ∧
    lineY (withdrawalOrd ⟨4, by decide⟩).1 = (440524416 : M) ∧
    lineZ (withdrawalOrd ⟨4, by decide⟩).1 = (2020980589 : M) ∧
    zNode (withdrawalOrd ⟨4, by decide⟩).1 = (483938608 : M) := by
  have hu : (Exchange.line (withdrawalOrd ⟨4, by decide⟩)).val = 111804 := by decide
  have hlo : (Exchange.line ((withdrawalOrd ⟨4, by decide⟩).1, 0)).val = 111804 := by decide
  have hhi : (Exchange.line ((withdrawalOrd ⟨4, by decide⟩).1, 3)).val = 111807 := by decide
  have hpt : fibrePt (withdrawalOrd ⟨4, by decide⟩) = ((1275573526 : M), (457364714 : M)) :=
    fibrePt_of_factored _ (by rw [hu]; exact wFact_lo_4)
  have hlx : lineX (withdrawalOrd ⟨4, by decide⟩).1 = (1223330505 : M) :=
    (lineX_of_factored _ (by rw [hlo]; exact wFact_lo_4)).trans (by decide)
  have hly : lineY (withdrawalOrd ⟨4, by decide⟩).1 = (440524416 : M) :=
    (lineY_of_factored _ (by rw [hhi]; exact wFact_hi_4)).trans (by decide)
  have hlz : lineZ (withdrawalOrd ⟨4, by decide⟩).1 = (2020980589 : M) :=
    (lineZ_of_lineX _ hlx).trans (by decide)
  have hzn : zNode (withdrawalOrd ⟨4, by decide⟩).1 = (483938608 : M) :=
    (zNode_of_lineZ _ hlz).trans (by decide)
  exact ⟨hpt, hlx, hly, hlz, hzn⟩

private theorem wGoodRow_4 :
    GoodRow (withdrawalOrd ⟨4, by decide⟩) (fun k => Run.hint wProof ⟨4, by decide⟩ k) := by
  have hu : (Exchange.line (withdrawalOrd ⟨4, by decide⟩)).val = 111804 := by decide
  have hlo : (Exchange.line ((withdrawalOrd ⟨4, by decide⟩).1, 0)).val = 111804 := by decide
  have hhi : (Exchange.line ((withdrawalOrd ⟨4, by decide⟩).1, 3)).val = 111807 := by decide
  have hw : (fun k => Run.hint wProof ⟨4, by decide⟩ k) = row 1028833968 138391419 901251216 1148271419 455209235 := by
    funext k; fin_cases k
    · exact wHints_4.1
    · exact wHints_4.2.1
    · exact wHints_4.2.2.1
    · exact wHints_4.2.2.2.1
    · exact wHints_4.2.2.2.2
  rw [hw]
  refine verifyRow (withdrawalOrd ⟨4, by decide⟩) _ (by rw [hu]; exact wFact_lo_4)
    (by rw [hlo]; exact wFact_lo_4) (by rw [hhi]; exact wFact_hi_4) ?_
  intro k; fin_cases k <;> exact ⟨by decide, by decide⟩

private theorem wFact_lo_5 : V2.ZK.Honest.Trial.Domain.factored 1001700 = point 219696835 737865027 := by
  have hp_0 : PowerAt 1 2 1268011823 := seed
  have hp_1 : PowerAt 2 7 777079998 := doubleAt hp_0 7 777079998 (by decide)
  have hp_2 : PowerAt 4 97 141701737 := doubleAt hp_1 97 141701737 (by decide)
  have hp_3 : PowerAt 9 70226 780854355 := oddAt hp_2 70226 780854355 (by decide)
  have hp_4 : PowerAt 19 303421323 878022334 := oddAt hp_3 303421323 878022334 (by decide)
  have hp_5 : PowerAt 39 1144034002 1214860270 := oddAt hp_4 1144034002 1214860270 (by decide)
  have hp_6 : PowerAt 78 781174115 499310652 := doubleAt hp_5 781174115 499310652 (by decide)
  have hp_7 : PowerAt 156 58128200 444904138 := doubleAt hp_6 58128200 444904138 (by decide)
  have hp_8 : PowerAt 312 715656401 189653281 := doubleAt hp_7 715656401 189653281 (by decide)
  have hp_9 : PowerAt 625 1566520203 736493158 := oddAt hp_8 1566520203 736493158 (by decide)
  have hp_10 : PowerAt 1250 458135131 2061396272 := doubleAt hp_9 458135131 2061396272 (by decide)
  have hp_11 : PowerAt 2500 1596733453 1796193336 := doubleAt hp_10 1596733453 1796193336 (by decide)
  have hp_12 : PowerAt 5001 412279612 1679742032 := oddAt hp_11 412279612 1679742032 (by decide)
  have hp_13 : PowerAt 10002 2109106091 1823129325 := doubleAt hp_12 2109106091 1823129325 (by decide)
  have hp_14 : PowerAt 20005 767987047 1350982424 := oddAt hp_13 767987047 1350982424 (by decide)
  have hp_15 : PowerAt 40011 1318019640 1401823694 := oddAt hp_14 1318019640 1401823694 (by decide)
  have hp_16 : PowerAt 80023 1578270770 689390330 := oddAt hp_15 1578270770 689390330 (by decide)
  have hp_17 : PowerAt 160047 1643605641 1148663239 := oddAt hp_16 1643605641 1148663239 (by decide)
  have hp_18 : PowerAt 320094 841338443 916320979 := doubleAt hp_17 841338443 916320979 (by decide)
  have hp_19 : PowerAt 640188 1327545499 2065794227 := doubleAt hp_18 1327545499 2065794227 (by decide)
  have hp_20 : PowerAt 1280377 1772591896 551906422 := oddAt hp_19 1772591896 551906422 (by decide)
  have hp_21 : PowerAt 2560754 2096615509 10339953 := doubleAt hp_20 2096615509 10339953 (by decide)
  have hp_22 : PowerAt 5121508 2133098314 847215216 := doubleAt hp_21 2133098314 847215216 (by decide)
  have hp_23 : PowerAt 10243016 1825173702 553626587 := doubleAt hp_22 1825173702 553626587 (by decide)
  have hp_24 : PowerAt 20486032 1269546004 1270220770 := doubleAt hp_23 1269546004 1270220770 (by decide)
  have hp_25 : PowerAt 40972064 1665339585 2104862056 := doubleAt hp_24 1665339585 2104862056 (by decide)
  have hp_26 : PowerAt 81944128 842081566 655743663 := doubleAt hp_25 842081566 655743663 (by decide)
  have hp_27 : PowerAt 163888256 219696835 737865027 := doubleAt hp_26 219696835 737865027 (by decide)
  exact fibre 1001700 hp_27 (by decide)
private theorem wFact_hi_5 : V2.ZK.Honest.Trial.Domain.factored 1001703 = point 1329602274 1643955948 := by
  have hp_0 : PowerAt 1 2 1268011823 := seed
  have hp_1 : PowerAt 3 26 1840308169 := oddAt hp_0 26 1840308169 (by decide)
  have hp_2 : PowerAt 7 5042 1805511207 := oddAt hp_1 5042 1805511207 (by decide)
  have hp_3 : PowerAt 14 50843527 408652122 := doubleAt hp_2 50843527 408652122 (by decide)
  have hp_4 : PowerAt 28 1465904841 1488825434 := doubleAt hp_3 1465904841 1488825434 (by decide)
  have hp_5 : PowerAt 57 1324336507 1510176907 := oddAt hp_4 1324336507 1510176907 (by decide)
  have hp_6 : PowerAt 115 1772811593 1752614228 := oddAt hp_5 1772811593 1752614228 (by decide)
  have hp_7 : PowerAt 231 235212131 119569981 := oddAt hp_6 235212131 119569981 (by decide)
  have hp_8 : PowerAt 462 942972626 1810202834 := doubleAt hp_7 942972626 1810202834 (by decide)
  have hp_9 : PowerAt 924 1091307962 1671174009 := doubleAt hp_8 1091307962 1671174009 (by decide)
  have hp_10 : PowerAt 1848 2109320268 1124983315 := doubleAt hp_9 2109320268 1124983315 (by decide)
  have hp_11 : PowerAt 3697 1373945965 763134331 := oddAt hp_10 1373945965 763134331 (by decide)
  have hp_12 : PowerAt 7394 39949699 831187694 := doubleAt hp_11 39949699 831187694 (by decide)
  have hp_13 : PowerAt 14788 1631989811 735665460 := doubleAt hp_12 1631989811 735665460 (by decide)
  have hp_14 : PowerAt 29577 1007373812 2143348007 := oddAt hp_13 1007373812 2143348007 (by decide)
  have hp_15 : PowerAt 59154 230593864 46378992 := doubleAt hp_14 230593864 46378992 (by decide)
  have hp_16 : PowerAt 118309 1784403336 1545492034 := oddAt hp_15 1784403336 1545492034 (by decide)
  have hp_17 : PowerAt 236619 133917585 221093250 := oddAt hp_16 133917585 221093250 (by decide)
  have hp_18 : PowerAt 473239 1254061427 216055990 := oddAt hp_17 1254061427 216055990 (by decide)
  have hp_19 : PowerAt 946479 2073028969 1455039930 := oddAt hp_18 2073028969 1455039930 (by decide)
  have hp_20 : PowerAt 1892958 1791690472 110906191 := doubleAt hp_19 1791690472 110906191 (by decide)
  have hp_21 : PowerAt 3785916 1517449072 891422816 := doubleAt hp_20 1517449072 891422816 (by decide)
  have hp_22 : PowerAt 7571833 1617318304 891714313 := oddAt hp_21 1617318304 891714313 (by decide)
  have hp_23 : PowerAt 15143666 1547755636 1697656555 := doubleAt hp_22 1547755636 1697656555 (by decide)
  have hp_24 : PowerAt 30287332 1116811313 1965136761 := doubleAt hp_23 1116811313 1965136761 (by decide)
  have hp_25 : PowerAt 60574664 241536901 1846625534 := doubleAt hp_24 241536901 1846625534 (by decide)
  have hp_26 : PowerAt 121149328 973915685 2050221335 := doubleAt hp_25 973915685 2050221335 (by decide)
  have hp_27 : PowerAt 242298656 374451297 1851734101 := doubleAt hp_26 374451297 1851734101 (by decide)
  have hp_28 : PowerAt 484597312 1924237373 2260370 := doubleAt hp_27 1924237373 2260370 (by decide)
  have hp_29 : PowerAt 969194624 1329602274 1643955948 := doubleAt hp_28 1329602274 1643955948 (by decide)
  exact fibre 1001703 hp_29 (by decide)
theorem wGeom_5 :
    fibrePt (withdrawalOrd ⟨5, by decide⟩) = ((219696835 : M), (737865027 : M)) ∧
    lineX (withdrawalOrd ⟨5, by decide⟩).1 = (1480899147 : M) ∧
    lineY (withdrawalOrd ⟨5, by decide⟩).1 = (1133906819 : M) ∧
    lineZ (withdrawalOrd ⟨5, by decide⟩).1 = (412053006 : M) ∧
    zNode (withdrawalOrd ⟨5, by decide⟩).1 = (257222018 : M) := by
  have hu : (Exchange.line (withdrawalOrd ⟨5, by decide⟩)).val = 1001700 := by decide
  have hlo : (Exchange.line ((withdrawalOrd ⟨5, by decide⟩).1, 0)).val = 1001700 := by decide
  have hhi : (Exchange.line ((withdrawalOrd ⟨5, by decide⟩).1, 3)).val = 1001703 := by decide
  have hpt : fibrePt (withdrawalOrd ⟨5, by decide⟩) = ((219696835 : M), (737865027 : M)) :=
    fibrePt_of_factored _ (by rw [hu]; exact wFact_lo_5)
  have hlx : lineX (withdrawalOrd ⟨5, by decide⟩).1 = (1480899147 : M) :=
    (lineX_of_factored _ (by rw [hlo]; exact wFact_lo_5)).trans (by decide)
  have hly : lineY (withdrawalOrd ⟨5, by decide⟩).1 = (1133906819 : M) :=
    (lineY_of_factored _ (by rw [hhi]; exact wFact_hi_5)).trans (by decide)
  have hlz : lineZ (withdrawalOrd ⟨5, by decide⟩).1 = (412053006 : M) :=
    (lineZ_of_lineX _ hlx).trans (by decide)
  have hzn : zNode (withdrawalOrd ⟨5, by decide⟩).1 = (257222018 : M) :=
    (zNode_of_lineZ _ hlz).trans (by decide)
  exact ⟨hpt, hlx, hly, hlz, hzn⟩

private theorem wGoodRow_5 :
    GoodRow (withdrawalOrd ⟨5, by decide⟩) (fun k => Run.hint wProof ⟨5, by decide⟩ k) := by
  have hu : (Exchange.line (withdrawalOrd ⟨5, by decide⟩)).val = 1001700 := by decide
  have hlo : (Exchange.line ((withdrawalOrd ⟨5, by decide⟩).1, 0)).val = 1001700 := by decide
  have hhi : (Exchange.line ((withdrawalOrd ⟨5, by decide⟩).1, 3)).val = 1001703 := by decide
  have hw : (fun k => Run.hint wProof ⟨5, by decide⟩ k) = row 663421329 2073718258 391728305 1447182235 963467516 := by
    funext k; fin_cases k
    · exact wHints_5.1
    · exact wHints_5.2.1
    · exact wHints_5.2.2.1
    · exact wHints_5.2.2.2.1
    · exact wHints_5.2.2.2.2
  rw [hw]
  refine verifyRow (withdrawalOrd ⟨5, by decide⟩) _ (by rw [hu]; exact wFact_lo_5)
    (by rw [hlo]; exact wFact_lo_5) (by rw [hhi]; exact wFact_hi_5) ?_
  intro k; fin_cases k <;> exact ⟨by decide, by decide⟩

private theorem wFact_lo_6 : V2.ZK.Honest.Trial.Domain.factored 283332 = point 1148620339 985888958 := by
  have hp_0 : PowerAt 1 2 1268011823 := seed
  have hp_1 : PowerAt 2 7 777079998 := doubleAt hp_0 7 777079998 (by decide)
  have hp_2 : PowerAt 4 97 141701737 := doubleAt hp_1 97 141701737 (by decide)
  have hp_3 : PowerAt 8 18817 1720333214 := doubleAt hp_2 18817 1720333214 (by decide)
  have hp_4 : PowerAt 17 495401635 1386042346 := oddAt hp_3 495401635 1386042346 (by decide)
  have hp_5 : PowerAt 35 1596944750 88648184 := oddAt hp_4 1596944750 88648184 (by decide)
  have hp_6 : PowerAt 70 115184242 829081638 := doubleAt hp_5 115184242 829081638 (by decide)
  have hp_7 : PowerAt 141 1089936147 199619290 := oddAt hp_6 1089936147 199619290 (by decide)
  have hp_8 : PowerAt 282 1157625612 1914432435 := doubleAt hp_7 1157625612 1914432435 (by decide)
  have hp_9 : PowerAt 564 990133713 890342639 := doubleAt hp_8 990133713 890342639 (by decide)
  have hp_10 : PowerAt 1129 2055988297 1665016329 := oddAt hp_9 2055988297 1665016329 (by decide)
  have hp_11 : PowerAt 2258 2018951615 232574709 := doubleAt hp_10 2018951615 232574709 (by decide)
  have hp_12 : PowerAt 4517 1594515328 437888067 := oddAt hp_11 1594515328 437888067 (by decide)
  have hp_13 : PowerAt 9034 1080249650 1468811207 := doubleAt hp_12 1080249650 1468811207 (by decide)
  have hp_14 : PowerAt 18068 1487761406 1912069659 := doubleAt hp_13 1487761406 1912069659 (by decide)
  have hp_15 : PowerAt 36136 1467173380 2027934316 := doubleAt hp_14 1467173380 2027934316 (by decide)
  have hp_16 : PowerAt 72273 2143200275 1622770619 := oddAt hp_15 2143200275 1622770619 (by decide)
  have hp_17 : PowerAt 144546 498304478 1626695137 := doubleAt hp_16 498304478 1626695137 (by decide)
  have hp_18 : PowerAt 289092 447840746 1159571341 := doubleAt hp_17 447840746 1159571341 (by decide)
  have hp_19 : PowerAt 578184 1780840872 786441765 := doubleAt hp_18 1780840872 786441765 (by decide)
  have hp_20 : PowerAt 1156369 1325508252 1357723129 := oddAt hp_19 1325508252 1357723129 (by decide)
  have hp_21 : PowerAt 2312738 1691709819 1089575033 := doubleAt hp_20 1691709819 1089575033 (by decide)
  have hp_22 : PowerAt 4625476 1624599722 1483697082 := doubleAt hp_21 1624599722 1483697082 (by decide)
  have hp_23 : PowerAt 9250952 344641406 1077022105 := doubleAt hp_22 344641406 1077022105 (by decide)
  have hp_24 : PowerAt 18501904 513929927 1221701865 := doubleAt hp_23 513929927 1221701865 (by decide)
  have hp_25 : PowerAt 37003808 1606359752 1818631399 := doubleAt hp_24 1606359752 1818631399 (by decide)
  have hp_26 : PowerAt 74007616 1639451301 1380537842 := doubleAt hp_25 1639451301 1380537842 (by decide)
  have hp_27 : PowerAt 148015232 1148620339 985888958 := doubleAt hp_26 1148620339 985888958 (by decide)
  exact fibre 283332 hp_27 (by decide)
private theorem wFact_hi_6 : V2.ZK.Honest.Trial.Domain.factored 283335 = point 1967486540 2089222341 := by
  have hp_0 : PowerAt 1 2 1268011823 := seed
  have hp_1 : PowerAt 3 26 1840308169 := oddAt hp_0 26 1840308169 (by decide)
  have hp_2 : PowerAt 7 5042 1805511207 := oddAt hp_1 5042 1805511207 (by decide)
  have hp_3 : PowerAt 14 50843527 408652122 := doubleAt hp_2 50843527 408652122 (by decide)
  have hp_4 : PowerAt 28 1465904841 1488825434 := doubleAt hp_3 1465904841 1488825434 (by decide)
  have hp_5 : PowerAt 56 1662653600 373479491 := doubleAt hp_4 1662653600 373479491 (by decide)
  have hp_6 : PowerAt 113 1539908113 1295392627 := oddAt hp_5 1539908113 1295392627 (by decide)
  have hp_7 : PowerAt 227 881338165 1738354347 := oddAt hp_6 881338165 1738354347 (by decide)
  have hp_8 : PowerAt 454 398508878 772378678 := doubleAt hp_7 398508878 772378678 (by decide)
  have hp_9 : PowerAt 909 478395502 1898503598 := oddAt hp_8 478395502 1898503598 (by decide)
  have hp_10 : PowerAt 1818 1933562512 1731518292 := doubleAt hp_9 1933562512 1731518292 (by decide)
  have hp_11 : PowerAt 3636 799719003 1997732709 := doubleAt hp_10 799719003 1997732709 (by decide)
  have hp_12 : PowerAt 7273 1405730029 614599415 := oddAt hp_11 1405730029 614599415 (by decide)
  have hp_13 : PowerAt 14546 954180801 1710666908 := doubleAt hp_12 954180801 1710666908 (by decide)
  have hp_14 : PowerAt 29093 224762658 371619799 := oddAt hp_13 224762658 371619799 (by decide)
  have hp_15 : PowerAt 58186 2021280091 1637820889 := doubleAt hp_14 2021280091 1637820889 (by decide)
  have hp_16 : PowerAt 116372 38635888 933132298 := doubleAt hp_15 38635888 933132298 (by decide)
  have hp_17 : PowerAt 232744 1852266629 656937625 := doubleAt hp_16 1852266629 656937625 (by decide)
  have hp_18 : PowerAt 465489 15671737 1823931957 := oddAt hp_17 15671737 1823931957 (by decide)
  have hp_19 : PowerAt 930978 2009197792 1989232447 := doubleAt hp_18 2009197792 1989232447 (by decide)
  have hp_20 : PowerAt 1861956 1777532029 913587116 := doubleAt hp_19 1777532029 913587116 (by decide)
  have hp_21 : PowerAt 3723912 1847169301 1179801140 := doubleAt hp_20 1847169301 1179801140 (by decide)
  have hp_22 : PowerAt 7447825 179916107 76027207 := oddAt hp_21 179916107 76027207 (by decide)
  have hp_23 : PowerAt 14895650 1430546587 1374261187 := doubleAt hp_22 1430546587 1374261187 (by decide)
  have hp_24 : PowerAt 29791300 1204198060 1079789340 := doubleAt hp_23 1204198060 1079789340 (by decide)
  have hp_25 : PowerAt 59582600 1602606747 1359697290 := doubleAt hp_24 1602606747 1359697290 (by decide)
  have hp_26 : PowerAt 119165200 75329713 1561762661 := doubleAt hp_25 75329713 1561762661 (by decide)
  have hp_27 : PowerAt 238330400 221993140 1885675376 := doubleAt hp_26 221993140 1885675376 (by decide)
  have hp_28 : PowerAt 476660800 371511344 145619171 := doubleAt hp_27 371511344 145619171 (by decide)
  have hp_29 : PowerAt 953321600 1967486540 2089222341 := doubleAt hp_28 1967486540 2089222341 (by decide)
  exact fibre 283335 hp_29 (by decide)
private theorem wFact_u_6 : V2.ZK.Honest.Trial.Domain.factored 283334 = point 58261306 1967486540 := by
  have hp_0 : PowerAt 1 2 1268011823 := seed
  have hp_1 : PowerAt 3 26 1840308169 := oddAt hp_0 26 1840308169 (by decide)
  have hp_2 : PowerAt 6 1351 1206744320 := doubleAt hp_1 1351 1206744320 (by decide)
  have hp_3 : PowerAt 12 3650401 742976494 := doubleAt hp_2 3650401 742976494 (by decide)
  have hp_4 : PowerAt 24 582862331 1771841829 := doubleAt hp_3 582862331 1771841829 (by decide)
  have hp_5 : PowerAt 49 173329971 658630173 := oddAt hp_4 173329971 658630173 (by decide)
  have hp_6 : PowerAt 99 1303248187 75374765 := oddAt hp_5 1303248187 75374765 (by decide)
  have hp_7 : PowerAt 198 1388304776 536803269 := doubleAt hp_6 1388304776 536803269 (by decide)
  have hp_8 : PowerAt 397 808282204 629874469 := oddAt hp_7 808282204 629874469 (by decide)
  have hp_9 : PowerAt 794 1510604512 1955687677 := doubleAt hp_8 1510604512 1955687677 (by decide)
  have hp_10 : PowerAt 1588 1370400357 1150123185 := doubleAt hp_9 1370400357 1150123185 (by decide)
  have hp_11 : PowerAt 3177 739404481 772148902 := oddAt hp_10 739404481 772148902 (by decide)
  have hp_12 : PowerAt 6354 766124823 676132567 := doubleAt hp_11 766124823 676132567 (by decide)
  have hp_13 : PowerAt 12709 2069246219 1648669093 := oddAt hp_12 2069246219 1648669093 (by decide)
  have hp_14 : PowerAt 25418 188886409 1680132916 := doubleAt hp_13 188886409 1680132916 (by decide)
  have hp_15 : PowerAt 50836 326494902 1866442182 := doubleAt hp_14 326494902 1866442182 (by decide)
  have hp_16 : PowerAt 101672 1359302500 375229207 := doubleAt hp_15 1359302500 375229207 (by decide)
  have hp_17 : PowerAt 203345 281788480 820346874 := oddAt hp_16 281788480 820346874 (by decide)
  have hp_18 : PowerAt 406690 1881704648 1980237777 := doubleAt hp_17 1881704648 1980237777 (by decide)
  have hp_19 : PowerAt 813380 1404580072 352523654 := doubleAt hp_18 1404580072 352523654 (by decide)
  have hp_20 : PowerAt 1626760 2066969970 767933366 := doubleAt hp_19 2066969970 767933366 (by decide)
  have hp_21 : PowerAt 3253521 789390224 614786619 := oddAt hp_20 789390224 614786619 (by decide)
  have hp_22 : PowerAt 6507042 632860909 2003157838 := doubleAt hp_21 632860909 2003157838 (by decide)
  have hp_23 : PowerAt 13014084 942217310 292962809 := doubleAt hp_22 942217310 292962809 (by decide)
  have hp_24 : PowerAt 26028168 304318991 541840126 := doubleAt hp_23 304318991 541840126 (by decide)
  have hp_25 : PowerAt 52056336 1379953445 2063062077 := doubleAt hp_24 1379953445 2063062077 (by decide)
  have hp_26 : PowerAt 104112672 1348811287 127378755 := doubleAt hp_25 1348811287 127378755 (by decide)
  have hp_27 : PowerAt 208225344 1806077302 1686740690 := doubleAt hp_26 1806077302 1686740690 (by decide)
  have hp_28 : PowerAt 416450688 58261306 1967486540 := doubleAt hp_27 58261306 1967486540 (by decide)
  exact fibre 283334 hp_28 (by decide)
theorem wGeom_6 :
    fibrePt (withdrawalOrd ⟨6, by decide⟩) = ((58261306 : M), (1967486540 : M)) ∧
    lineX (withdrawalOrd ⟨6, by decide⟩).1 = (1161692699 : M) ∧
    lineY (withdrawalOrd ⟨6, by decide⟩).1 = (1042714890 : M) ∧
    lineZ (withdrawalOrd ⟨6, by decide⟩).1 = (1365018359 : M) ∧
    zNode (withdrawalOrd ⟨6, by decide⟩).1 = (349028360 : M) := by
  have hu : (Exchange.line (withdrawalOrd ⟨6, by decide⟩)).val = 283334 := by decide
  have hlo : (Exchange.line ((withdrawalOrd ⟨6, by decide⟩).1, 0)).val = 283332 := by decide
  have hhi : (Exchange.line ((withdrawalOrd ⟨6, by decide⟩).1, 3)).val = 283335 := by decide
  have hpt : fibrePt (withdrawalOrd ⟨6, by decide⟩) = ((58261306 : M), (1967486540 : M)) :=
    fibrePt_of_factored _ (by rw [hu]; exact wFact_u_6)
  have hlx : lineX (withdrawalOrd ⟨6, by decide⟩).1 = (1161692699 : M) :=
    (lineX_of_factored _ (by rw [hlo]; exact wFact_lo_6)).trans (by decide)
  have hly : lineY (withdrawalOrd ⟨6, by decide⟩).1 = (1042714890 : M) :=
    (lineY_of_factored _ (by rw [hhi]; exact wFact_hi_6)).trans (by decide)
  have hlz : lineZ (withdrawalOrd ⟨6, by decide⟩).1 = (1365018359 : M) :=
    (lineZ_of_lineX _ hlx).trans (by decide)
  have hzn : zNode (withdrawalOrd ⟨6, by decide⟩).1 = (349028360 : M) :=
    (zNode_of_lineZ _ hlz).trans (by decide)
  exact ⟨hpt, hlx, hly, hlz, hzn⟩

private theorem wGoodRow_6 :
    GoodRow (withdrawalOrd ⟨6, by decide⟩) (fun k => Run.hint wProof ⟨6, by decide⟩ k) := by
  have hu : (Exchange.line (withdrawalOrd ⟨6, by decide⟩)).val = 283334 := by decide
  have hlo : (Exchange.line ((withdrawalOrd ⟨6, by decide⟩).1, 0)).val = 283332 := by decide
  have hhi : (Exchange.line ((withdrawalOrd ⟨6, by decide⟩).1, 3)).val = 283335 := by decide
  have hw : (fun k => Run.hint wProof ⟨6, by decide⟩ k) = row 955374043 1635120818 612739304 1108404462 1914028198 := by
    funext k; fin_cases k
    · exact wHints_6.1
    · exact wHints_6.2.1
    · exact wHints_6.2.2.1
    · exact wHints_6.2.2.2.1
    · exact wHints_6.2.2.2.2
  rw [hw]
  refine verifyRow (withdrawalOrd ⟨6, by decide⟩) _ (by rw [hu]; exact wFact_u_6)
    (by rw [hlo]; exact wFact_lo_6) (by rw [hhi]; exact wFact_hi_6) ?_
  intro k; fin_cases k <;> exact ⟨by decide, by decide⟩

private theorem wFact_lo_7 : V2.ZK.Honest.Trial.Domain.factored 1071420 = point 705871704 2056261970 := by
  have hp_0 : PowerAt 1 2 1268011823 := seed
  have hp_1 : PowerAt 3 26 1840308169 := oddAt hp_0 26 1840308169 (by decide)
  have hp_2 : PowerAt 7 5042 1805511207 := oddAt hp_1 5042 1805511207 (by decide)
  have hp_3 : PowerAt 15 189750626 1346701334 := oddAt hp_2 189750626 1346701334 (by decide)
  have hp_4 : PowerAt 30 1662541195 209556625 := doubleAt hp_3 1662541195 209556625 (by decide)
  have hp_5 : PowerAt 60 1978400158 1658303135 := doubleAt hp_4 1978400158 1658303135 (by decide)
  have hp_6 : PowerAt 121 663578559 2077989577 := oddAt hp_5 663578559 2077989577 (by decide)
  have hp_7 : PowerAt 242 1632899039 338964697 := doubleAt hp_6 1632899039 338964697 (by decide)
  have hp_8 : PowerAt 484 1722484487 1875389337 := doubleAt hp_7 1722484487 1875389337 (by decide)
  have hp_9 : PowerAt 969 1354586402 1753559274 := oddAt hp_8 1354586402 1753559274 (by decide)
  have hp_10 : PowerAt 1939 330108028 1441893779 := oddAt hp_9 330108028 1441893779 (by decide)
  have hp_11 : PowerAt 3878 376720240 744556070 := doubleAt hp_10 376720240 744556070 (by decide)
  have hp_12 : PowerAt 7757 1267499607 1690030903 := oddAt hp_11 1267499607 1690030903 (by decide)
  have hp_13 : PowerAt 15514 1882683672 1866378987 := doubleAt hp_12 1882683672 1866378987 (by decide)
  have hp_14 : PowerAt 31028 1207024745 690163847 := doubleAt hp_13 1207024745 690163847 (by decide)
  have hp_15 : PowerAt 62056 1570287931 1836457528 := doubleAt hp_14 1570287931 1836457528 (by decide)
  have hp_16 : PowerAt 124112 644249233 2094016865 := doubleAt hp_15 644249233 2094016865 (by decide)
  have hp_17 : PowerAt 248224 334908696 1512290160 := doubleAt hp_16 334908696 1512290160 (by decide)
  have hp_18 : PowerAt 496449 1761424680 1562378984 := oddAt hp_17 1761424680 1562378984 (by decide)
  have hp_19 : PowerAt 992898 1684931338 847867166 := doubleAt hp_18 1684931338 847867166 (by decide)
  have hp_20 : PowerAt 1985797 847036091 151324874 := oddAt hp_19 847036091 151324874 (by decide)
  have hp_21 : PowerAt 3971594 1717048922 422851228 := doubleAt hp_20 1717048922 422851228 (by decide)
  have hp_22 : PowerAt 7943188 1397780420 1962165995 := doubleAt hp_21 1397780420 1962165995 (by decide)
  have hp_23 : PowerAt 15886376 856433436 950807400 := doubleAt hp_22 856433436 950807400 (by decide)
  have hp_24 : PowerAt 31772752 395882593 679207094 := doubleAt hp_23 395882593 679207094 (by decide)
  have hp_25 : PowerAt 63545504 1042166926 501720181 := doubleAt hp_24 1042166926 501720181 (by decide)
  have hp_26 : PowerAt 127091008 74355100 473726529 := doubleAt hp_25 74355100 473726529 (by decide)
  have hp_27 : PowerAt 254182016 705871704 2056261970 := doubleAt hp_26 705871704 2056261970 (by decide)
  exact fibre 1071420 hp_27 (by decide)
private theorem wFact_hi_7 : V2.ZK.Honest.Trial.Domain.factored 1071423 = point 687689853 397040477 := by
  have hp_0 : PowerAt 1 2 1268011823 := seed
  have hp_1 : PowerAt 3 26 1840308169 := oddAt hp_0 26 1840308169 (by decide)
  have hp_2 : PowerAt 7 5042 1805511207 := oddAt hp_1 5042 1805511207 (by decide)
  have hp_3 : PowerAt 15 189750626 1346701334 := oddAt hp_2 189750626 1346701334 (by decide)
  have hp_4 : PowerAt 31 1573085977 950501897 := oddAt hp_3 1573085977 950501897 (by decide)
  have hp_5 : PowerAt 63 620740300 969723880 := oddAt hp_4 620740300 969723880 (by decide)
  have hp_6 : PowerAt 126 647666107 883025679 := doubleAt hp_5 647666107 883025679 (by decide)
  have hp_7 : PowerAt 252 1105406260 2088944411 := doubleAt hp_6 1105406260 2088944411 (by decide)
  have hp_8 : PowerAt 505 1317526403 250807280 := oddAt hp_7 1317526403 250807280 (by decide)
  have hp_9 : PowerAt 1010 153293190 250253391 := doubleAt hp_8 153293190 250253391 (by decide)
  have hp_10 : PowerAt 2020 1895568491 1249163611 := doubleAt hp_9 1895568491 1249163611 (by decide)
  have hp_11 : PowerAt 4041 337829301 611937323 := oddAt hp_10 337829301 611937323 (by decide)
  have hp_12 : PowerAt 8083 313725419 2054720295 := oddAt hp_11 313725419 2054720295 (by decide)
  have hp_13 : PowerAt 16166 1027394189 337459756 := doubleAt hp_12 1027394189 337459756 (by decide)
  have hp_14 : PowerAt 32333 1775774418 1361829548 := oddAt hp_13 1775774418 1361829548 (by decide)
  have hp_15 : PowerAt 64666 1243565866 1904731617 := doubleAt hp_14 1243565866 1904731617 (by decide)
  have hp_16 : PowerAt 129332 1864784937 1685256162 := doubleAt hp_15 1864784937 1685256162 (by decide)
  have hp_17 : PowerAt 258664 1471947726 277442874 := doubleAt hp_16 1471947726 277442874 (by decide)
  have hp_18 : PowerAt 517328 929668594 33785920 := doubleAt hp_17 929668594 33785920 (by decide)
  have hp_19 : PowerAt 1034656 199731019 1779070170 := doubleAt hp_18 199731019 1779070170 (by decide)
  have hp_20 : PowerAt 2069313 754314988 1781140434 := oddAt hp_19 754314988 1781140434 (by decide)
  have hp_21 : PowerAt 4138626 1023225008 101261466 := doubleAt hp_20 1023225008 101261466 (by decide)
  have hp_22 : PowerAt 8277253 942079468 226303910 := oddAt hp_21 942079468 226303910 (by decide)
  have hp_23 : PowerAt 16554506 1830614845 1079912848 := doubleAt hp_22 1830614845 1079912848 (by decide)
  have hp_24 : PowerAt 33109012 642007126 105983813 := doubleAt hp_23 642007126 105983813 (by decide)
  have hp_25 : PowerAt 66218024 580357878 1922904840 := doubleAt hp_24 580357878 1922904840 (by decide)
  have hp_26 : PowerAt 132436048 784734100 1008591206 := doubleAt hp_25 784734100 1008591206 (by decide)
  have hp_27 : PowerAt 264872096 2020016677 1589935752 := doubleAt hp_26 2020016677 1589935752 (by decide)
  have hp_28 : PowerAt 529744192 907550856 2055186424 := doubleAt hp_27 907550856 2055186424 (by decide)
  have hp_29 : PowerAt 1059488384 687689853 397040477 := doubleAt hp_28 687689853 397040477 (by decide)
  exact fibre 1071423 hp_29 (by decide)
private theorem wFact_u_7 : V2.ZK.Honest.Trial.Domain.factored 1071422 = point 1750443170 687689853 := by
  have hp_0 : PowerAt 1 2 1268011823 := seed
  have hp_1 : PowerAt 3 26 1840308169 := oddAt hp_0 26 1840308169 (by decide)
  have hp_2 : PowerAt 7 5042 1805511207 := oddAt hp_1 5042 1805511207 (by decide)
  have hp_3 : PowerAt 15 189750626 1346701334 := oddAt hp_2 189750626 1346701334 (by decide)
  have hp_4 : PowerAt 31 1573085977 950501897 := oddAt hp_3 1573085977 950501897 (by decide)
  have hp_5 : PowerAt 62 440589667 369146577 := doubleAt hp_4 440589667 369146577 (by decide)
  have hp_6 : PowerAt 124 264684109 401121384 := doubleAt hp_5 264684109 401121384 (by decide)
  have hp_7 : PowerAt 249 1744129065 1490136674 := oddAt hp_6 1744129065 1490136674 (by decide)
  have hp_8 : PowerAt 498 1596061297 646835308 := doubleAt hp_7 1596061297 646835308 (by decide)
  have hp_9 : PowerAt 996 908566887 550594540 := doubleAt hp_8 908566887 550594540 (by decide)
  have hp_10 : PowerAt 1993 12174320 190478732 := oddAt hp_9 12174320 190478732 (by decide)
  have hp_11 : PowerAt 3987 976563142 361331852 := oddAt hp_10 976563142 361331852 (by decide)
  have hp_12 : PowerAt 7974 1944110538 370290181 := doubleAt hp_11 1944110538 370290181 (by decide)
  have hp_13 : PowerAt 15949 1998255217 1711991291 := oddAt hp_12 1998255217 1711991291 (by decide)
  have hp_14 : PowerAt 31898 442465313 42749139 := doubleAt hp_13 442465313 42749139 (by decide)
  have hp_15 : PowerAt 63796 742005713 1950286542 := doubleAt hp_14 742005713 1950286542 (by decide)
  have hp_16 : PowerAt 127592 168008771 2133255658 := doubleAt hp_15 168008771 2133255658 (by decide)
  have hp_17 : PowerAt 255184 192451610 905103535 := doubleAt hp_16 192451610 905103535 (by decide)
  have hp_18 : PowerAt 510368 1445624668 1695971865 := doubleAt hp_17 1445624668 1695971865 (by decide)
  have hp_19 : PowerAt 1020737 51398154 1963532968 := oddAt hp_18 51398154 1963532968 (by decide)
  have hp_20 : PowerAt 2041474 553155451 1850000668 := doubleAt hp_19 553155451 1850000668 (by decide)
  have hp_21 : PowerAt 4082949 54787639 857143742 := oddAt hp_20 54787639 857143742 (by decide)
  have hp_22 : PowerAt 8165898 782305202 998486613 := doubleAt hp_21 782305202 998486613 (by decide)
  have hp_23 : PowerAt 16331796 1849130945 2099972821 := doubleAt hp_22 1849130945 2099972821 (by decide)
  have hp_24 : PowerAt 32663592 1059919434 2059022497 := doubleAt hp_23 1059919434 2059022497 (by decide)
  have hp_25 : PowerAt 65327184 1179025004 1136625307 := doubleAt hp_24 1179025004 1136625307 (by decide)
  have hp_26 : PowerAt 130654368 807894353 1564623184 := doubleAt hp_25 807894353 1564623184 (by decide)
  have hp_27 : PowerAt 261308736 1011334040 1681961111 := doubleAt hp_26 1011334040 1681961111 (by decide)
  have hp_28 : PowerAt 522617472 1750443170 687689853 := doubleAt hp_27 1750443170 687689853 (by decide)
  exact fibre 1071422 hp_28 (by decide)
theorem wGeom_7 :
    fibrePt (withdrawalOrd ⟨7, by decide⟩) = ((1750443170 : M), (687689853 : M)) ∧
    lineX (withdrawalOrd ⟨7, by decide⟩).1 = (1248951584 : M) ∧
    lineY (withdrawalOrd ⟨7, by decide⟩).1 = (453069134 : M) ∧
    lineZ (withdrawalOrd ⟨7, by decide⟩).1 = (1030210200 : M) ∧
    zNode (withdrawalOrd ⟨7, by decide⟩).1 = (1868556201 : M) := by
  have hu : (Exchange.line (withdrawalOrd ⟨7, by decide⟩)).val = 1071422 := by decide
  have hlo : (Exchange.line ((withdrawalOrd ⟨7, by decide⟩).1, 0)).val = 1071420 := by decide
  have hhi : (Exchange.line ((withdrawalOrd ⟨7, by decide⟩).1, 3)).val = 1071423 := by decide
  have hpt : fibrePt (withdrawalOrd ⟨7, by decide⟩) = ((1750443170 : M), (687689853 : M)) :=
    fibrePt_of_factored _ (by rw [hu]; exact wFact_u_7)
  have hlx : lineX (withdrawalOrd ⟨7, by decide⟩).1 = (1248951584 : M) :=
    (lineX_of_factored _ (by rw [hlo]; exact wFact_lo_7)).trans (by decide)
  have hly : lineY (withdrawalOrd ⟨7, by decide⟩).1 = (453069134 : M) :=
    (lineY_of_factored _ (by rw [hhi]; exact wFact_hi_7)).trans (by decide)
  have hlz : lineZ (withdrawalOrd ⟨7, by decide⟩).1 = (1030210200 : M) :=
    (lineZ_of_lineX _ hlx).trans (by decide)
  have hzn : zNode (withdrawalOrd ⟨7, by decide⟩).1 = (1868556201 : M) :=
    (zNode_of_lineZ _ hlz).trans (by decide)
  exact ⟨hpt, hlx, hly, hlz, hzn⟩

private theorem wGoodRow_7 :
    GoodRow (withdrawalOrd ⟨7, by decide⟩) (fun k => Run.hint wProof ⟨7, by decide⟩ k) := by
  have hu : (Exchange.line (withdrawalOrd ⟨7, by decide⟩)).val = 1071422 := by decide
  have hlo : (Exchange.line ((withdrawalOrd ⟨7, by decide⟩).1, 0)).val = 1071420 := by decide
  have hhi : (Exchange.line ((withdrawalOrd ⟨7, by decide⟩).1, 3)).val = 1071423 := by decide
  have hw : (fun k => Run.hint wProof ⟨7, by decide⟩ k) = row 488140582 476069896 257943247 260479647 1219776180 := by
    funext k; fin_cases k
    · exact wHints_7.1
    · exact wHints_7.2.1
    · exact wHints_7.2.2.1
    · exact wHints_7.2.2.2.1
    · exact wHints_7.2.2.2.2
  rw [hw]
  refine verifyRow (withdrawalOrd ⟨7, by decide⟩) _ (by rw [hu]; exact wFact_u_7)
    (by rw [hlo]; exact wFact_lo_7) (by rw [hhi]; exact wFact_hi_7) ?_
  intro k; fin_cases k <;> exact ⟨by decide, by decide⟩

private theorem wFact_lo_8 : V2.ZK.Honest.Trial.Domain.factored 406140 = point 716855574 76941529 := by
  have hp_0 : PowerAt 1 2 1268011823 := seed
  have hp_1 : PowerAt 3 26 1840308169 := oddAt hp_0 26 1840308169 (by decide)
  have hp_2 : PowerAt 7 5042 1805511207 := oddAt hp_1 5042 1805511207 (by decide)
  have hp_3 : PowerAt 15 189750626 1346701334 := oddAt hp_2 189750626 1346701334 (by decide)
  have hp_4 : PowerAt 31 1573085977 950501897 := oddAt hp_3 1573085977 950501897 (by decide)
  have hp_5 : PowerAt 62 440589667 369146577 := doubleAt hp_4 440589667 369146577 (by decide)
  have hp_6 : PowerAt 124 264684109 401121384 := doubleAt hp_5 264684109 401121384 (by decide)
  have hp_7 : PowerAt 249 1744129065 1490136674 := oddAt hp_6 1744129065 1490136674 (by decide)
  have hp_8 : PowerAt 498 1596061297 646835308 := doubleAt hp_7 1596061297 646835308 (by decide)
  have hp_9 : PowerAt 996 908566887 550594540 := doubleAt hp_8 908566887 550594540 (by decide)
  have hp_10 : PowerAt 1993 12174320 190478732 := oddAt hp_9 12174320 190478732 (by decide)
  have hp_11 : PowerAt 3987 976563142 361331852 := oddAt hp_10 976563142 361331852 (by decide)
  have hp_12 : PowerAt 7974 1944110538 370290181 := doubleAt hp_11 1944110538 370290181 (by decide)
  have hp_13 : PowerAt 15948 1047520001 2117763179 := doubleAt hp_12 1047520001 2117763179 (by decide)
  have hp_14 : PowerAt 31896 2101024621 1747065966 := doubleAt hp_13 2101024621 1747065966 (by decide)
  have hp_15 : PowerAt 63793 772784965 871680513 := oddAt hp_14 772784965 871680513 (by decide)
  have hp_16 : PowerAt 127587 994199760 1386003408 := oddAt hp_15 994199760 1386003408 (by decide)
  have hp_17 : PowerAt 255174 919194853 1813266114 := doubleAt hp_16 919194853 1813266114 (by decide)
  have hp_18 : PowerAt 510348 773230529 1634162080 := doubleAt hp_17 773230529 1634162080 (by decide)
  have hp_19 : PowerAt 1020696 1694160282 1293711129 := doubleAt hp_18 1694160282 1293711129 (by decide)
  have hp_20 : PowerAt 2041393 1001946181 505350570 := oddAt hp_19 1001946181 505350570 (by decide)
  have hp_21 : PowerAt 4082786 314576412 714298949 := doubleAt hp_20 314576412 714298949 (by decide)
  have hp_22 : PowerAt 8165572 990670435 363044545 := doubleAt hp_21 990670435 363044545 (by decide)
  have hp_23 : PowerAt 16331144 205349506 1158262688 := doubleAt hp_22 205349506 1158262688 (by decide)
  have hp_24 : PowerAt 32662288 302961624 1203824364 := doubleAt hp_23 302961624 1203824364 (by decide)
  have hp_25 : PowerAt 65324576 2062804759 406689511 := doubleAt hp_24 2062804759 406689511 (by decide)
  have hp_26 : PowerAt 130649152 1354664620 1451346058 := doubleAt hp_25 1354664620 1451346058 (by decide)
  have hp_27 : PowerAt 261298304 716855574 76941529 := doubleAt hp_26 716855574 76941529 (by decide)
  exact fibre 406140 hp_27 (by decide)
private theorem wFact_hi_8 : V2.ZK.Honest.Trial.Domain.factored 406143 = point 1474386395 1325945007 := by
  have hp_0 : PowerAt 1 2 1268011823 := seed
  have hp_1 : PowerAt 3 26 1840308169 := oddAt hp_0 26 1840308169 (by decide)
  have hp_2 : PowerAt 7 5042 1805511207 := oddAt hp_1 5042 1805511207 (by decide)
  have hp_3 : PowerAt 15 189750626 1346701334 := oddAt hp_2 189750626 1346701334 (by decide)
  have hp_4 : PowerAt 31 1573085977 950501897 := oddAt hp_3 1573085977 950501897 (by decide)
  have hp_5 : PowerAt 63 620740300 969723880 := oddAt hp_4 620740300 969723880 (by decide)
  have hp_6 : PowerAt 127 215093227 1600453215 := oddAt hp_5 215093227 1600453215 (by decide)
  have hp_7 : PowerAt 254 1336163041 934467179 := doubleAt hp_6 1336163041 934467179 (by decide)
  have hp_8 : PowerAt 508 448825931 2045579845 := doubleAt hp_7 448825931 2045579845 (by decide)
  have hp_9 : PowerAt 1017 890074346 50787332 := oddAt hp_8 890074346 50787332 (by decide)
  have hp_10 : PowerAt 2034 508303423 1220811860 := doubleAt hp_9 508303423 1220811860 (by decide)
  have hp_11 : PowerAt 4068 1707044917 975708946 := doubleAt hp_10 1707044917 975708946 (by decide)
  have hp_12 : PowerAt 8137 2135770467 928684474 := oddAt hp_11 2135770467 928684474 (by decide)
  have hp_13 : PowerAt 16275 344493542 1317903044 := oddAt hp_12 344493542 1317903044 (by decide)
  have hp_14 : PowerAt 32550 212128083 1281481632 := doubleAt hp_13 212128083 1281481632 (by decide)
  have hp_15 : PowerAt 65100 1300281539 1143388035 := doubleAt hp_14 1300281539 1143388035 (by decide)
  have hp_16 : PowerAt 130200 176982156 508528778 := doubleAt hp_15 176982156 508528778 (by decide)
  have hp_17 : PowerAt 260401 956445723 1380470656 := oddAt hp_16 956445723 1380470656 (by decide)
  have hp_18 : PowerAt 520803 1042023367 1878478151 := oddAt hp_17 1042023367 1878478151 (by decide)
  have hp_19 : PowerAt 1041606 728947958 377119757 := doubleAt hp_18 728947958 377119757 (by decide)
  have hp_20 : PowerAt 2083212 2032050135 402994130 := doubleAt hp_19 2032050135 402994130 (by decide)
  have hp_21 : PowerAt 4166424 362375215 633944867 := doubleAt hp_20 362375215 633944867 (by decide)
  have hp_22 : PowerAt 8332849 1242220785 836367156 := oddAt hp_21 1242220785 836367156 (by decide)
  have hp_23 : PowerAt 16665698 516151360 840535983 := doubleAt hp_22 516151360 840535983 (by decide)
  have hp_24 : PowerAt 33331396 1596068359 804155908 := doubleAt hp_23 1596068359 804155908 (by decide)
  have hp_25 : PowerAt 66662792 128659466 794968483 := doubleAt hp_24 128659466 794968483 (by decide)
  have hp_26 : PowerAt 133325584 95075630 733593090 := doubleAt hp_25 95075630 733593090 (by decide)
  have hp_27 : PowerAt 266651168 843734421 1809212976 := doubleAt hp_26 843734421 1809212976 (by decide)
  have hp_28 : PowerAt 533302336 137869843 1984864586 := doubleAt hp_27 137869843 1984864586 (by decide)
  have hp_29 : PowerAt 1066604672 1474386395 1325945007 := doubleAt hp_28 1474386395 1325945007 (by decide)
  exact fibre 406143 hp_29 (by decide)
theorem wGeom_8 :
    fibrePt (withdrawalOrd ⟨8, by decide⟩) = ((1474386395 : M), (1325945007 : M)) ∧
    lineX (withdrawalOrd ⟨8, by decide⟩).1 = (846679882 : M) ∧
    lineY (withdrawalOrd ⟨8, by decide⟩).1 = (1370212473 : M) ∧
    lineZ (withdrawalOrd ⟨8, by decide⟩).1 = (377539862 : M) ∧
    zNode (withdrawalOrd ⟨8, by decide⟩).1 = (209849341 : M) := by
  have hu : (Exchange.line (withdrawalOrd ⟨8, by decide⟩)).val = 406143 := by decide
  have hlo : (Exchange.line ((withdrawalOrd ⟨8, by decide⟩).1, 0)).val = 406140 := by decide
  have hhi : (Exchange.line ((withdrawalOrd ⟨8, by decide⟩).1, 3)).val = 406143 := by decide
  have hpt : fibrePt (withdrawalOrd ⟨8, by decide⟩) = ((1474386395 : M), (1325945007 : M)) :=
    fibrePt_of_factored _ (by rw [hu]; exact wFact_hi_8)
  have hlx : lineX (withdrawalOrd ⟨8, by decide⟩).1 = (846679882 : M) :=
    (lineX_of_factored _ (by rw [hlo]; exact wFact_lo_8)).trans (by decide)
  have hly : lineY (withdrawalOrd ⟨8, by decide⟩).1 = (1370212473 : M) :=
    (lineY_of_factored _ (by rw [hhi]; exact wFact_hi_8)).trans (by decide)
  have hlz : lineZ (withdrawalOrd ⟨8, by decide⟩).1 = (377539862 : M) :=
    (lineZ_of_lineX _ hlx).trans (by decide)
  have hzn : zNode (withdrawalOrd ⟨8, by decide⟩).1 = (209849341 : M) :=
    (zNode_of_lineZ _ hlz).trans (by decide)
  exact ⟨hpt, hlx, hly, hlz, hzn⟩

private theorem wGoodRow_8 :
    GoodRow (withdrawalOrd ⟨8, by decide⟩) (fun k => Run.hint wProof ⟨8, by decide⟩ k) := by
  have hu : (Exchange.line (withdrawalOrd ⟨8, by decide⟩)).val = 406143 := by decide
  have hlo : (Exchange.line ((withdrawalOrd ⟨8, by decide⟩).1, 0)).val = 406140 := by decide
  have hhi : (Exchange.line ((withdrawalOrd ⟨8, by decide⟩).1, 3)).val = 406143 := by decide
  have hw : (fun k => Run.hint wProof ⟨8, by decide⟩ k) = row 981676584 113516013 820896250 1250764142 2108810731 := by
    funext k; fin_cases k
    · exact wHints_8.1
    · exact wHints_8.2.1
    · exact wHints_8.2.2.1
    · exact wHints_8.2.2.2.1
    · exact wHints_8.2.2.2.2
  rw [hw]
  refine verifyRow (withdrawalOrd ⟨8, by decide⟩) _ (by rw [hu]; exact wFact_hi_8)
    (by rw [hlo]; exact wFact_lo_8) (by rw [hhi]; exact wFact_hi_8) ?_
  intro k; fin_cases k <;> exact ⟨by decide, by decide⟩

private theorem wFact_lo_9 : V2.ZK.Honest.Trial.Domain.factored 2003284 = point 1836815930 1676499121 := by
  have hp_0 : PowerAt 1 2 1268011823 := seed
  have hp_1 : PowerAt 2 7 777079998 := doubleAt hp_0 7 777079998 (by decide)
  have hp_2 : PowerAt 5 362 873982426 := oddAt hp_1 362 873982426 (by decide)
  have hp_3 : PowerAt 10 262087 1403084206 := doubleAt hp_2 262087 1403084206 (by decide)
  have hp_4 : PowerAt 21 1605013240 168852095 := oddAt hp_3 1605013240 168852095 (by decide)
  have hp_5 : PowerAt 42 292568953 1233748517 := doubleAt hp_4 292568953 1233748517 (by decide)
  have hp_6 : PowerAt 85 807730929 1079284455 := oddAt hp_5 807730929 1079284455 (by decide)
  have hp_7 : PowerAt 170 1200476557 337352944 := doubleAt hp_6 1200476557 337352944 (by decide)
  have hp_8 : PowerAt 340 1035137668 1694074029 := doubleAt hp_7 1035137668 1694074029 (by decide)
  have hp_9 : PowerAt 680 1444330179 873729398 := doubleAt hp_8 1444330179 873729398 (by decide)
  have hp_10 : PowerAt 1361 765775155 718604868 := oddAt hp_9 765775155 718604868 (by decide)
  have hp_11 : PowerAt 2722 405985599 1895765390 := doubleAt hp_10 405985599 1895765390 (by decide)
  have hp_12 : PowerAt 5444 1393952342 1179174610 := doubleAt hp_11 1393952342 1179174610 (by decide)
  have hp_13 : PowerAt 10889 1693901178 521194688 := oddAt hp_12 1693901178 521194688 (by decide)
  have hp_14 : PowerAt 21778 2036766013 1441709297 := doubleAt hp_13 2036766013 1441709297 (by decide)
  have hp_15 : PowerAt 43557 1441089719 721002378 := oddAt hp_14 1441089719 721002378 (by decide)
  have hp_16 : PowerAt 87115 1772118014 1476150931 := oddAt hp_15 1772118014 1476150931 (by decide)
  have hp_17 : PowerAt 174231 779035144 1899439133 := oddAt hp_16 779035144 1899439133 (by decide)
  have hp_18 : PowerAt 348463 889479703 12899306 := oddAt hp_17 889479703 12899306 (by decide)
  have hp_19 : PowerAt 696926 612794084 1502628100 := doubleAt hp_18 612794084 1502628100 (by decide)
  have hp_20 : PowerAt 1393853 120642461 2075084612 := oddAt hp_19 120642461 2075084612 (by decide)
  have hp_21 : PowerAt 2787706 1532678631 407984404 := doubleAt hp_20 1532678631 407984404 (by decide)
  have hp_22 : PowerAt 5575412 2071249579 856135399 := doubleAt hp_21 2071249579 856135399 (by decide)
  have hp_23 : PowerAt 11150824 270851512 1252090775 := doubleAt hp_22 270851512 1252090775 (by decide)
  have hp_24 : PowerAt 22301648 1000402071 1664955721 := doubleAt hp_23 1000402071 1664955721 (by decide)
  have hp_25 : PowerAt 44603296 442223354 170486047 := doubleAt hp_24 442223354 170486047 (by decide)
  have hp_26 : PowerAt 89206592 2016547033 1056940636 := doubleAt hp_25 2016547033 1056940636 (by decide)
  have hp_27 : PowerAt 178413184 1836815930 1676499121 := doubleAt hp_26 1836815930 1676499121 (by decide)
  exact fibre 2003284 hp_27 (by decide)
private theorem wFact_hi_9 : V2.ZK.Honest.Trial.Domain.factored 2003287 = point 1631286897 143240855 := by
  have hp_0 : PowerAt 1 2 1268011823 := seed
  have hp_1 : PowerAt 3 26 1840308169 := oddAt hp_0 26 1840308169 (by decide)
  have hp_2 : PowerAt 7 5042 1805511207 := oddAt hp_1 5042 1805511207 (by decide)
  have hp_3 : PowerAt 14 50843527 408652122 := doubleAt hp_2 50843527 408652122 (by decide)
  have hp_4 : PowerAt 29 782111509 2035208250 := oddAt hp_3 782111509 2035208250 (by decide)
  have hp_5 : PowerAt 58 1487208781 1372260843 := doubleAt hp_4 1487208781 1372260843 (by decide)
  have hp_6 : PowerAt 117 1804617719 1766370095 := oddAt hp_5 1804617719 1766370095 (by decide)
  have hp_7 : PowerAt 234 1023252104 151076554 := doubleAt hp_6 1023252104 151076554 (by decide)
  have hp_8 : PowerAt 469 589857307 324973244 := oddAt hp_7 589857307 324973244 (by decide)
  have hp_9 : PowerAt 938 745489826 283422711 := doubleAt hp_8 745489826 283422711 (by decide)
  have hp_10 : PowerAt 1876 1773352507 875983512 := doubleAt hp_9 1773352507 875983512 (by decide)
  have hp_11 : PowerAt 3752 1049617143 1346140824 := doubleAt hp_10 1049617143 1346140824 (by decide)
  have hp_12 : PowerAt 7505 605019926 1658096805 := oddAt hp_11 605019926 1658096805 (by decide)
  have hp_13 : PowerAt 15010 1112050351 1687532488 := doubleAt hp_12 1112050351 1687532488 (by decide)
  have hp_14 : PowerAt 30020 1472739203 321638199 := doubleAt hp_13 1472739203 321638199 (by decide)
  have hp_15 : PowerAt 60041 101757132 469848549 := oddAt hp_14 101757132 469848549 (by decide)
  have hp_16 : PowerAt 120082 1204120223 1845285462 := doubleAt hp_15 1204120223 1845285462 (by decide)
  have hp_17 : PowerAt 240165 1899906235 340826473 := oddAt hp_16 1899906235 340826473 (by decide)
  have hp_18 : PowerAt 480331 2117439557 1267317800 := oddAt hp_17 2117439557 1267317800 (by decide)
  have hp_19 : PowerAt 960663 1858356796 2032943799 := oddAt hp_18 1858356796 2032943799 (by decide)
  have hp_20 : PowerAt 1921327 458846466 532956128 := oddAt hp_19 458846466 532956128 (by decide)
  have hp_21 : PowerAt 3842654 1849523295 1112539432 := doubleAt hp_20 1849523295 1112539432 (by decide)
  have hp_22 : PowerAt 7685309 1750976405 935122093 := oddAt hp_21 1750976405 935122093 (by decide)
  have hp_23 : PowerAt 15370618 99044225 1695223089 := doubleAt hp_22 99044225 1695223089 (by decide)
  have hp_24 : PowerAt 30741236 1186010546 278792578 := doubleAt hp_23 1186010546 278792578 (by decide)
  have hp_25 : PowerAt 61482472 34253049 1500733922 := doubleAt hp_24 34253049 1500733922 (by decide)
  have hp_26 : PowerAt 122964944 235417783 594512613 := doubleAt hp_25 235417783 594512613 (by decide)
  have hp_27 : PowerAt 245929888 880663549 1067672242 := doubleAt hp_26 880663549 1067672242 (by decide)
  have hp_28 : PowerAt 491859776 1598500110 970163680 := doubleAt hp_27 1598500110 970163680 (by decide)
  have hp_29 : PowerAt 983719552 1631286897 143240855 := doubleAt hp_28 1631286897 143240855 (by decide)
  exact fibre 2003287 hp_29 (by decide)
private theorem wFact_u_9 : V2.ZK.Honest.Trial.Domain.factored 2003285 = point 1676499121 310667717 := by
  have hp_0 : PowerAt 1 2 1268011823 := seed
  have hp_1 : PowerAt 2 7 777079998 := doubleAt hp_0 7 777079998 (by decide)
  have hp_2 : PowerAt 5 362 873982426 := oddAt hp_1 362 873982426 (by decide)
  have hp_3 : PowerAt 10 262087 1403084206 := doubleAt hp_2 262087 1403084206 (by decide)
  have hp_4 : PowerAt 21 1605013240 168852095 := oddAt hp_3 1605013240 168852095 (by decide)
  have hp_5 : PowerAt 42 292568953 1233748517 := doubleAt hp_4 292568953 1233748517 (by decide)
  have hp_6 : PowerAt 85 807730929 1079284455 := oddAt hp_5 807730929 1079284455 (by decide)
  have hp_7 : PowerAt 170 1200476557 337352944 := doubleAt hp_6 1200476557 337352944 (by decide)
  have hp_8 : PowerAt 341 1827617895 657241266 := oddAt hp_7 1827617895 657241266 (by decide)
  have hp_9 : PowerAt 682 915393797 1370929172 := doubleAt hp_8 915393797 1370929172 (by decide)
  have hp_10 : PowerAt 1364 1175580996 804584992 := doubleAt hp_9 1175580996 804584992 (by decide)
  have hp_11 : PowerAt 2728 160004332 895527120 := doubleAt hp_10 160004332 895527120 (by decide)
  have hp_12 : PowerAt 5457 783880932 1674034212 := oddAt hp_11 783880932 1674034212 (by decide)
  have hp_13 : PowerAt 10914 536205432 1998342697 := doubleAt hp_12 536205432 1998342697 (by decide)
  have hp_14 : PowerAt 21828 1231768211 60814727 := doubleAt hp_13 1231768211 60814727 (by decide)
  have hp_15 : PowerAt 43657 57737927 1244750952 := oddAt hp_14 57737927 1244750952 (by decide)
  have hp_16 : PowerAt 87314 1000000817 908659922 := doubleAt hp_15 1000000817 908659922 (by decide)
  have hp_17 : PowerAt 174629 1458357929 1470130089 := oddAt hp_16 1458357929 1470130089 (by decide)
  have hp_18 : PowerAt 349259 926182147 984754388 := oddAt hp_17 926182147 984754388 (by decide)
  have hp_19 : PowerAt 698519 1407334252 1724098090 := oddAt hp_18 1407334252 1724098090 (by decide)
  have hp_20 : PowerAt 1397039 1401604057 120631617 := oddAt hp_19 1401604057 120631617 (by decide)
  have hp_21 : PowerAt 2794078 2096844588 764824452 := doubleAt hp_20 2096844588 764824452 (by decide)
  have hp_22 : PowerAt 5588157 937738786 1046383915 := oddAt hp_21 937738786 1046383915 (by decide)
  have hp_23 : PowerAt 11176314 677345371 69393092 := doubleAt hp_22 677345371 69393092 (by decide)
  have hp_24 : PowerAt 22352628 297190797 1039350678 := doubleAt hp_23 297190797 1039350678 (by decide)
  have hp_25 : PowerAt 44705256 1925431865 1309804026 := doubleAt hp_24 1925431865 1309804026 (by decide)
  have hp_26 : PowerAt 89410512 1110219795 1676703696 := doubleAt hp_25 1110219795 1676703696 (by decide)
  have hp_27 : PowerAt 178821024 1741321168 1049423225 := doubleAt hp_26 1741321168 1049423225 (by decide)
  have hp_28 : PowerAt 357642048 1503344433 1220626125 := doubleAt hp_27 1503344433 1220626125 (by decide)
  have hp_29 : PowerAt 715284096 1676499121 310667717 := doubleAt hp_28 1676499121 310667717 (by decide)
  exact fibre 2003285 hp_29 (by decide)
theorem wGeom_9 :
    fibrePt (withdrawalOrd ⟨9, by decide⟩) = ((1676499121 : M), (310667717 : M)) ∧
    lineX (withdrawalOrd ⟨9, by decide⟩).1 = (1796337828 : M) ∧
    lineY (withdrawalOrd ⟨9, by decide⟩).1 = (1971139079 : M) ∧
    lineZ (withdrawalOrd ⟨9, by decide⟩).1 = (320328652 : M) ∧
    zNode (withdrawalOrd ⟨9, by decide⟩).1 = (292946879 : M) := by
  have hu : (Exchange.line (withdrawalOrd ⟨9, by decide⟩)).val = 2003285 := by decide
  have hlo : (Exchange.line ((withdrawalOrd ⟨9, by decide⟩).1, 0)).val = 2003284 := by decide
  have hhi : (Exchange.line ((withdrawalOrd ⟨9, by decide⟩).1, 3)).val = 2003287 := by decide
  have hpt : fibrePt (withdrawalOrd ⟨9, by decide⟩) = ((1676499121 : M), (310667717 : M)) :=
    fibrePt_of_factored _ (by rw [hu]; exact wFact_u_9)
  have hlx : lineX (withdrawalOrd ⟨9, by decide⟩).1 = (1796337828 : M) :=
    (lineX_of_factored _ (by rw [hlo]; exact wFact_lo_9)).trans (by decide)
  have hly : lineY (withdrawalOrd ⟨9, by decide⟩).1 = (1971139079 : M) :=
    (lineY_of_factored _ (by rw [hhi]; exact wFact_hi_9)).trans (by decide)
  have hlz : lineZ (withdrawalOrd ⟨9, by decide⟩).1 = (320328652 : M) :=
    (lineZ_of_lineX _ hlx).trans (by decide)
  have hzn : zNode (withdrawalOrd ⟨9, by decide⟩).1 = (292946879 : M) :=
    (zNode_of_lineZ _ hlz).trans (by decide)
  exact ⟨hpt, hlx, hly, hlz, hzn⟩

private theorem wGoodRow_9 :
    GoodRow (withdrawalOrd ⟨9, by decide⟩) (fun k => Run.hint wProof ⟨9, by decide⟩ k) := by
  have hu : (Exchange.line (withdrawalOrd ⟨9, by decide⟩)).val = 2003285 := by decide
  have hlo : (Exchange.line ((withdrawalOrd ⟨9, by decide⟩).1, 0)).val = 2003284 := by decide
  have hhi : (Exchange.line ((withdrawalOrd ⟨9, by decide⟩).1, 3)).val = 2003287 := by decide
  have hw : (fun k => Run.hint wProof ⟨9, by decide⟩ k) = row 1730085865 1628933782 323367981 1220510199 305043777 := by
    funext k; fin_cases k
    · exact wHints_9.1
    · exact wHints_9.2.1
    · exact wHints_9.2.2.1
    · exact wHints_9.2.2.2.1
    · exact wHints_9.2.2.2.2
  rw [hw]
  refine verifyRow (withdrawalOrd ⟨9, by decide⟩) _ (by rw [hu]; exact wFact_u_9)
    (by rw [hlo]; exact wFact_lo_9) (by rw [hhi]; exact wFact_hi_9) ?_
  intro k; fin_cases k <;> exact ⟨by decide, by decide⟩

private theorem wFact_lo_10 : V2.ZK.Honest.Trial.Domain.factored 908420 = point 864263103 1535603025 := by
  have hp_0 : PowerAt 1 2 1268011823 := seed
  have hp_1 : PowerAt 2 7 777079998 := doubleAt hp_0 7 777079998 (by decide)
  have hp_2 : PowerAt 4 97 141701737 := doubleAt hp_1 97 141701737 (by decide)
  have hp_3 : PowerAt 8 18817 1720333214 := doubleAt hp_2 18817 1720333214 (by decide)
  have hp_4 : PowerAt 16 708158977 683185920 := doubleAt hp_3 708158977 683185920 (by decide)
  have hp_5 : PowerAt 33 1913739346 534400073 := oddAt hp_4 1913739346 534400073 (by decide)
  have hp_6 : PowerAt 66 235324384 1522698391 := doubleAt hp_5 235324384 1522698391 (by decide)
  have hp_7 : PowerAt 132 198245992 796735524 := doubleAt hp_6 198245992 796735524 (by decide)
  have hp_8 : PowerAt 265 663717594 300942251 := oddAt hp_7 663717594 300942251 (by decide)
  have hp_9 : PowerAt 531 396841239 1761723662 := oddAt hp_8 396841239 1761723662 (by decide)
  have hp_10 : PowerAt 1063 1968865598 1700766466 := oddAt hp_9 1968865598 1700766466 (by decide)
  have hp_11 : PowerAt 2126 1893629583 669329965 := doubleAt hp_10 1893629583 669329965 (by decide)
  have hp_12 : PowerAt 4253 1664064606 1646597411 := oddAt hp_11 1664064606 1646597411 (by decide)
  have hp_13 : PowerAt 8507 212163234 1105731799 := oddAt hp_12 212163234 1105731799 (by decide)
  have hp_14 : PowerAt 17015 487945863 231844993 := oddAt hp_13 487945863 231844993 (by decide)
  have hp_15 : PowerAt 34030 189067518 1805418652 := doubleAt hp_14 189067518 1805418652 (by decide)
  have hp_16 : PowerAt 68061 193579062 367129241 := oddAt hp_15 193579062 367129241 (by decide)
  have hp_17 : PowerAt 136123 2128755685 531404742 := oddAt hp_16 2128755685 531404742 (by decide)
  have hp_18 : PowerAt 272246 1883021631 1495305766 := doubleAt hp_17 1883021631 1495305766 (by decide)
  have hp_19 : PowerAt 544492 2063927502 1324296842 := doubleAt hp_18 2063927502 1324296842 (by decide)
  have hp_20 : PowerAt 1088985 808547750 1051367464 := oddAt hp_19 808547750 1051367464 (by decide)
  have hp_21 : PowerAt 2177970 595895801 584205261 := doubleAt hp_20 595895801 584205261 (by decide)
  have hp_22 : PowerAt 4355940 1752957143 1428770775 := doubleAt hp_21 1752957143 1428770775 (by decide)
  have hp_23 : PowerAt 8711880 723868704 515128841 := doubleAt hp_22 723868704 515128841 (by decide)
  have hp_24 : PowerAt 17423760 568611225 1123221588 := doubleAt hp_23 568611225 1123221588 (by decide)
  have hp_25 : PowerAt 34847520 1527184780 767537056 := doubleAt hp_24 1527184780 767537056 (by decide)
  have hp_26 : PowerAt 69695040 1288956649 660333550 := doubleAt hp_25 1288956649 660333550 (by decide)
  have hp_27 : PowerAt 139390080 864263103 1535603025 := doubleAt hp_26 864263103 1535603025 (by decide)
  exact fibre 908420 hp_27 (by decide)
private theorem wFact_hi_10 : V2.ZK.Honest.Trial.Domain.factored 908423 = point 1791567875 2037870836 := by
  have hp_0 : PowerAt 1 2 1268011823 := seed
  have hp_1 : PowerAt 3 26 1840308169 := oddAt hp_0 26 1840308169 (by decide)
  have hp_2 : PowerAt 7 5042 1805511207 := oddAt hp_1 5042 1805511207 (by decide)
  have hp_3 : PowerAt 14 50843527 408652122 := doubleAt hp_2 50843527 408652122 (by decide)
  have hp_4 : PowerAt 28 1465904841 1488825434 := doubleAt hp_3 1465904841 1488825434 (by decide)
  have hp_5 : PowerAt 56 1662653600 373479491 := doubleAt hp_4 1662653600 373479491 (by decide)
  have hp_6 : PowerAt 112 2110227055 661472412 := doubleAt hp_5 2110227055 661472412 (by decide)
  have hp_7 : PowerAt 225 601212348 1809065373 := oddAt hp_6 601212348 1809065373 (by decide)
  have hp_8 : PowerAt 450 724983407 589107293 := doubleAt hp_7 724983407 589107293 (by decide)
  have hp_9 : PowerAt 900 612410710 136959994 := doubleAt hp_8 612410710 136959994 (by decide)
  have hp_10 : PowerAt 1801 1740308957 2081459140 := oddAt hp_9 1740308957 2081459140 (by decide)
  have hp_11 : PowerAt 3603 1314201659 1304647597 := oddAt hp_10 1314201659 1304647597 (by decide)
  have hp_12 : PowerAt 7207 1488560333 1922162220 := oddAt hp_11 1488560333 1922162220 (by decide)
  have hp_13 : PowerAt 14414 1972788460 1304539511 := doubleAt hp_12 1972788460 1304539511 (by decide)
  have hp_14 : PowerAt 28829 1871985069 442936084 := oddAt hp_13 1871985069 442936084 (by decide)
  have hp_15 : PowerAt 57659 556799761 669670498 := oddAt hp_14 556799761 669670498 (by decide)
  have hp_16 : PowerAt 115319 364746923 1662434304 := oddAt hp_15 364746923 1662434304 (by decide)
  have hp_17 : PowerAt 230638 846570060 424159538 := doubleAt hp_16 846570060 424159538 (by decide)
  have hp_18 : PowerAt 461277 1560753905 226618130 := oddAt hp_17 1560753905 226618130 (by decide)
  have hp_19 : PowerAt 922555 1217906515 14583550 := oddAt hp_18 1217906515 14583550 (by decide)
  have hp_20 : PowerAt 1845110 814690879 650826829 := doubleAt hp_19 814690879 650826829 (by decide)
  have hp_21 : PowerAt 3690220 1029006020 2117565638 := doubleAt hp_20 1029006020 2117565638 (by decide)
  have hp_22 : PowerAt 7380441 1556750456 324952276 := oddAt hp_21 1556750456 324952276 (by decide)
  have hp_23 : PowerAt 14760882 159648822 190094758 := doubleAt hp_22 159648822 190094758 (by decide)
  have hp_24 : PowerAt 29521764 1240754856 2002344161 := doubleAt hp_23 1240754856 2002344161 (by decide)
  have hp_25 : PowerAt 59043528 1859409212 1806741561 := doubleAt hp_24 1859409212 1806741561 (by decide)
  have hp_26 : PowerAt 118087056 1869509011 1690135630 := doubleAt hp_25 1869509011 1690135630 (by decide)
  have hp_27 : PowerAt 236174112 1332874591 1368759748 := doubleAt hp_26 1332874591 1368759748 (by decide)
  have hp_28 : PowerAt 472348224 2033970883 518459843 := doubleAt hp_27 2033970883 518459843 (by decide)
  have hp_29 : PowerAt 944696448 1791567875 2037870836 := doubleAt hp_28 1791567875 2037870836 (by decide)
  exact fibre 908423 hp_29 (by decide)
private theorem wFact_u_10 : V2.ZK.Honest.Trial.Domain.factored 908421 = point 1535603025 1283220544 := by
  have hp_0 : PowerAt 1 2 1268011823 := seed
  have hp_1 : PowerAt 2 7 777079998 := doubleAt hp_0 7 777079998 (by decide)
  have hp_2 : PowerAt 5 362 873982426 := oddAt hp_1 362 873982426 (by decide)
  have hp_3 : PowerAt 10 262087 1403084206 := doubleAt hp_2 262087 1403084206 (by decide)
  have hp_4 : PowerAt 20 2087721376 798589519 := doubleAt hp_3 2087721376 798589519 (by decide)
  have hp_5 : PowerAt 40 1326739366 1694702828 := doubleAt hp_4 1326739366 1694702828 (by decide)
  have hp_6 : PowerAt 80 251214192 1557021428 := doubleAt hp_5 251214192 1557021428 (by decide)
  have hp_7 : PowerAt 161 1737405672 316991337 := oddAt hp_6 1737405672 316991337 (by decide)
  have hp_8 : PowerAt 322 1778301183 2036177926 := doubleAt hp_7 1778301183 2036177926 (by decide)
  have hp_9 : PowerAt 644 1257431253 699273795 := doubleAt hp_8 1257431253 699273795 (by decide)
  have hp_10 : PowerAt 1289 1443516464 415665776 := oddAt hp_9 1443516464 415665776 (by decide)
  have hp_11 : PowerAt 2579 1018375214 622381109 := oddAt hp_10 1018375214 622381109 (by decide)
  have hp_12 : PowerAt 5159 1861649585 924058631 := oddAt hp_11 1861649585 924058631 (by decide)
  have hp_13 : PowerAt 10318 172565104 1858557883 := doubleAt hp_12 172565104 1858557883 (by decide)
  have hp_14 : PowerAt 20637 1415751608 292526884 := oddAt hp_13 1415751608 292526884 (by decide)
  have hp_15 : PowerAt 41275 1620434582 736741885 := oddAt hp_14 1620434582 736741885 (by decide)
  have hp_16 : PowerAt 82551 1915924275 999055273 := oddAt hp_15 1915924275 999055273 (by decide)
  have hp_17 : PowerAt 165102 1936343195 1895587433 := doubleAt hp_16 1936343195 1895587433 (by decide)
  have hp_18 : PowerAt 330205 1408705550 2101870 := oddAt hp_17 1408705550 2101870 (by decide)
  have hp_19 : PowerAt 660411 1744744169 1532573197 := oddAt hp_18 1744744169 1532573197 (by decide)
  have hp_20 : PowerAt 1320822 1085724830 1511597661 := doubleAt hp_19 1085724830 1511597661 (by decide)
  have hp_21 : PowerAt 2641644 827702950 253680034 := doubleAt hp_20 827702950 253680034 (by decide)
  have hp_22 : PowerAt 5283289 1708835712 796760182 := oddAt hp_21 1708835712 796760182 (by decide)
  have hp_23 : PowerAt 10566578 951182546 1684587387 := doubleAt hp_22 951182546 1684587387 (by decide)
  have hp_24 : PowerAt 21133156 1611577199 1360826771 := doubleAt hp_23 1611577199 1360826771 (by decide)
  have hp_25 : PowerAt 42266312 928247281 1421338769 := doubleAt hp_24 928247281 1421338769 (by decide)
  have hp_26 : PowerAt 84532624 447801544 1814265944 := doubleAt hp_25 447801544 1814265944 (by decide)
  have hp_27 : PowerAt 169065248 410508965 1446076567 := doubleAt hp_26 410508965 1446076567 (by decide)
  have hp_28 : PowerAt 338130496 1735128111 2088917639 := doubleAt hp_27 1735128111 2088917639 (by decide)
  have hp_29 : PowerAt 676260992 1535603025 1283220544 := doubleAt hp_28 1535603025 1283220544 (by decide)
  exact fibre 908421 hp_29 (by decide)
theorem wGeom_10 :
    fibrePt (withdrawalOrd ⟨10, by decide⟩) = ((1535603025 : M), (1283220544 : M)) ∧
    lineX (withdrawalOrd ⟨10, by decide⟩).1 = (1709998044 : M) ∧
    lineY (withdrawalOrd ⟨10, by decide⟩).1 = (1612360923 : M) ∧
    lineZ (withdrawalOrd ⟨10, by decide⟩).1 = (1296689054 : M) ∧
    zNode (withdrawalOrd ⟨10, by decide⟩).1 = (1219179955 : M) := by
  have hu : (Exchange.line (withdrawalOrd ⟨10, by decide⟩)).val = 908421 := by decide
  have hlo : (Exchange.line ((withdrawalOrd ⟨10, by decide⟩).1, 0)).val = 908420 := by decide
  have hhi : (Exchange.line ((withdrawalOrd ⟨10, by decide⟩).1, 3)).val = 908423 := by decide
  have hpt : fibrePt (withdrawalOrd ⟨10, by decide⟩) = ((1535603025 : M), (1283220544 : M)) :=
    fibrePt_of_factored _ (by rw [hu]; exact wFact_u_10)
  have hlx : lineX (withdrawalOrd ⟨10, by decide⟩).1 = (1709998044 : M) :=
    (lineX_of_factored _ (by rw [hlo]; exact wFact_lo_10)).trans (by decide)
  have hly : lineY (withdrawalOrd ⟨10, by decide⟩).1 = (1612360923 : M) :=
    (lineY_of_factored _ (by rw [hhi]; exact wFact_hi_10)).trans (by decide)
  have hlz : lineZ (withdrawalOrd ⟨10, by decide⟩).1 = (1296689054 : M) :=
    (lineZ_of_lineX _ hlx).trans (by decide)
  have hzn : zNode (withdrawalOrd ⟨10, by decide⟩).1 = (1219179955 : M) :=
    (zNode_of_lineZ _ hlz).trans (by decide)
  exact ⟨hpt, hlx, hly, hlz, hzn⟩

private theorem wGoodRow_10 :
    GoodRow (withdrawalOrd ⟨10, by decide⟩) (fun k => Run.hint wProof ⟨10, by decide⟩ k) := by
  have hu : (Exchange.line (withdrawalOrd ⟨10, by decide⟩)).val = 908421 := by decide
  have hlo : (Exchange.line ((withdrawalOrd ⟨10, by decide⟩).1, 0)).val = 908420 := by decide
  have hhi : (Exchange.line ((withdrawalOrd ⟨10, by decide⟩).1, 3)).val = 908423 := by decide
  have hw : (fun k => Run.hint wProof ⟨10, by decide⟩ k) = row 2039561083 156706390 1570984167 2082806863 1915873103 := by
    funext k; fin_cases k
    · exact wHints_10.1
    · exact wHints_10.2.1
    · exact wHints_10.2.2.1
    · exact wHints_10.2.2.2.1
    · exact wHints_10.2.2.2.2
  rw [hw]
  refine verifyRow (withdrawalOrd ⟨10, by decide⟩) _ (by rw [hu]; exact wFact_u_10)
    (by rw [hlo]; exact wFact_lo_10) (by rw [hhi]; exact wFact_hi_10) ?_
  intro k; fin_cases k <;> exact ⟨by decide, by decide⟩

private theorem wFact_lo_11 : V2.ZK.Honest.Trial.Domain.factored 940756 = point 1637973249 151322127 := by
  have hp_0 : PowerAt 1 2 1268011823 := seed
  have hp_1 : PowerAt 2 7 777079998 := doubleAt hp_0 7 777079998 (by decide)
  have hp_2 : PowerAt 5 362 873982426 := oddAt hp_1 362 873982426 (by decide)
  have hp_3 : PowerAt 10 262087 1403084206 := doubleAt hp_2 262087 1403084206 (by decide)
  have hp_4 : PowerAt 21 1605013240 168852095 := oddAt hp_3 1605013240 168852095 (by decide)
  have hp_5 : PowerAt 43 1302319644 1518526673 := oddAt hp_4 1302319644 1518526673 (by decide)
  have hp_6 : PowerAt 86 1687815885 1893568127 := doubleAt hp_5 1687815885 1893568127 (by decide)
  have hp_7 : PowerAt 173 172481178 435324837 := oddAt hp_6 172481178 435324837 (by decide)
  have hp_8 : PowerAt 346 164892227 1820409188 := doubleAt hp_7 164892227 1820409188 (by decide)
  have hp_9 : PowerAt 693 2069041060 1397567708 := oddAt hp_8 2069041060 1397567708 (by decide)
  have hp_10 : PowerAt 1387 1436698981 1177301387 := oddAt hp_9 1436698981 1177301387 (by decide)
  have hp_11 : PowerAt 2774 139604522 1928396753 := doubleAt hp_10 139604522 1928396753 (by decide)
  have hp_12 : PowerAt 5549 675833911 1472246462 := oddAt hp_11 675833911 1472246462 (by decide)
  have hp_13 : PowerAt 11098 202656721 1747117320 := doubleAt hp_12 202656721 1747117320 (by decide)
  have hp_14 : PowerAt 22196 276816927 403978310 := doubleAt hp_13 276816927 403978310 (by decide)
  have hp_15 : PowerAt 44393 2037376592 1929084788 := oddAt hp_14 2037376592 1929084788 (by decide)
  have hp_16 : PowerAt 88787 1557860372 535134742 := oddAt hp_15 1557860372 535134742 (by decide)
  have hp_17 : PowerAt 177575 250005362 1138990734 := oddAt hp_16 250005362 1138990734 (by decide)
  have hp_18 : PowerAt 355150 1810699508 1446023865 := doubleAt hp_17 1810699508 1446023865 (by decide)
  have hp_19 : PowerAt 710300 1090403695 1164383757 := doubleAt hp_18 1090403695 1164383757 (by decide)
  have hp_20 : PowerAt 1420601 1743160469 1501371541 := oddAt hp_19 1743160469 1501371541 (by decide)
  have hp_21 : PowerAt 2841202 1970878075 69245556 := doubleAt hp_20 1970878075 69245556 (by decide)
  have hp_22 : PowerAt 5682404 1264341750 1236846331 := doubleAt hp_21 1264341750 1236846331 (by decide)
  have hp_23 : PowerAt 11364808 404877415 2077104320 := doubleAt hp_22 404877415 2077104320 (by decide)
  have hp_24 : PowerAt 22729616 1639455021 510581529 := doubleAt hp_23 1639455021 510581529 (by decide)
  have hp_25 : PowerAt 45459232 797426099 1848342410 := doubleAt hp_24 797426099 1848342410 (by decide)
  have hp_26 : PowerAt 90918464 1375685319 744807397 := doubleAt hp_25 1375685319 744807397 (by decide)
  have hp_27 : PowerAt 181836928 1637973249 151322127 := doubleAt hp_26 1637973249 151322127 (by decide)
  exact fibre 940756 hp_27 (by decide)
private theorem wFact_hi_11 : V2.ZK.Honest.Trial.Domain.factored 940759 = point 1082566499 1115133273 := by
  have hp_0 : PowerAt 1 2 1268011823 := seed
  have hp_1 : PowerAt 3 26 1840308169 := oddAt hp_0 26 1840308169 (by decide)
  have hp_2 : PowerAt 7 5042 1805511207 := oddAt hp_1 5042 1805511207 (by decide)
  have hp_3 : PowerAt 14 50843527 408652122 := doubleAt hp_2 50843527 408652122 (by decide)
  have hp_4 : PowerAt 29 782111509 2035208250 := oddAt hp_3 782111509 2035208250 (by decide)
  have hp_5 : PowerAt 58 1487208781 1372260843 := doubleAt hp_4 1487208781 1372260843 (by decide)
  have hp_6 : PowerAt 117 1804617719 1766370095 := oddAt hp_5 1804617719 1766370095 (by decide)
  have hp_7 : PowerAt 235 1800142309 2130869144 := oddAt hp_6 1800142309 2130869144 (by decide)
  have hp_8 : PowerAt 470 266031331 1924825944 := doubleAt hp_7 266031331 1924825944 (by decide)
  have hp_9 : PowerAt 941 1462545082 129225031 := oddAt hp_8 1462545082 129225031 (by decide)
  have hp_10 : PowerAt 1882 307539358 1076115412 := doubleAt hp_9 307539358 1076115412 (by decide)
  have hp_11 : PowerAt 3765 249911109 2019509194 := oddAt hp_10 249911109 2019509194 (by decide)
  have hp_12 : PowerAt 7531 847269071 1407481843 := oddAt hp_11 847269071 1407481843 (by decide)
  have hp_13 : PowerAt 15062 737187832 1944383054 := doubleAt hp_12 737187832 1944383054 (by decide)
  have hp_14 : PowerAt 30125 1609092433 396483789 := oddAt hp_13 1609092433 396483789 (by decide)
  have hp_15 : PowerAt 60250 1521489821 755516939 := doubleAt hp_14 1521489821 755516939 (by decide)
  have hp_16 : PowerAt 120500 1016877949 61566300 := doubleAt hp_15 1016877949 61566300 (by decide)
  have hp_17 : PowerAt 241001 1008712684 885961883 := oddAt hp_16 1008712684 885961883 (by decide)
  have hp_18 : PowerAt 482003 787306092 460152277 := oddAt hp_17 787306092 460152277 (by decide)
  have hp_19 : PowerAt 964007 2013100179 1596160625 := oddAt hp_18 2013100179 1596160625 (by decide)
  have hp_20 : PowerAt 1928014 1269222675 1229017326 := doubleAt hp_19 1269222675 1229017326 (by decide)
  have hp_21 : PowerAt 3856028 1329824304 982427216 := doubleAt hp_20 1329824304 982427216 (by decide)
  have hp_22 : PowerAt 7712057 857858584 1681026692 := oddAt hp_21 857858584 1681026692 (by decide)
  have hp_23 : PowerAt 15424114 1821824709 984286410 := doubleAt hp_22 1821824709 984286410 (by decide)
  have hp_24 : PowerAt 30848228 1850892172 662303917 := doubleAt hp_23 1850892172 662303917 (by decide)
  have hp_25 : PowerAt 61696456 282983319 1608281842 := doubleAt hp_24 282983319 1608281842 (by decide)
  have hp_26 : PowerAt 123392912 2019616221 1051789118 := doubleAt hp_25 2019616221 1051789118 (by decide)
  have hp_27 : PowerAt 246785824 716583492 2030454101 := doubleAt hp_26 716583492 2030454101 (by decide)
  have hp_28 : PowerAt 493571648 1100901574 134918027 := doubleAt hp_27 1100901574 134918027 (by decide)
  have hp_29 : PowerAt 987143296 1082566499 1115133273 := doubleAt hp_28 1082566499 1115133273 (by decide)
  exact fibre 940759 hp_29 (by decide)
theorem wGeom_11 :
    fibrePt (withdrawalOrd ⟨11, by decide⟩) = ((1637973249 : M), (151322127 : M)) ∧
    lineX (withdrawalOrd ⟨11, by decide⟩).1 = (159845991 : M) ∧
    lineY (withdrawalOrd ⟨11, by decide⟩).1 = (322636454 : M) ∧
    lineZ (withdrawalOrd ⟨11, by decide⟩).1 = (1615721454 : M) ∧
    zNode (withdrawalOrd ⟨11, by decide⟩).1 = (1545444676 : M) := by
  have hu : (Exchange.line (withdrawalOrd ⟨11, by decide⟩)).val = 940756 := by decide
  have hlo : (Exchange.line ((withdrawalOrd ⟨11, by decide⟩).1, 0)).val = 940756 := by decide
  have hhi : (Exchange.line ((withdrawalOrd ⟨11, by decide⟩).1, 3)).val = 940759 := by decide
  have hpt : fibrePt (withdrawalOrd ⟨11, by decide⟩) = ((1637973249 : M), (151322127 : M)) :=
    fibrePt_of_factored _ (by rw [hu]; exact wFact_lo_11)
  have hlx : lineX (withdrawalOrd ⟨11, by decide⟩).1 = (159845991 : M) :=
    (lineX_of_factored _ (by rw [hlo]; exact wFact_lo_11)).trans (by decide)
  have hly : lineY (withdrawalOrd ⟨11, by decide⟩).1 = (322636454 : M) :=
    (lineY_of_factored _ (by rw [hhi]; exact wFact_hi_11)).trans (by decide)
  have hlz : lineZ (withdrawalOrd ⟨11, by decide⟩).1 = (1615721454 : M) :=
    (lineZ_of_lineX _ hlx).trans (by decide)
  have hzn : zNode (withdrawalOrd ⟨11, by decide⟩).1 = (1545444676 : M) :=
    (zNode_of_lineZ _ hlz).trans (by decide)
  exact ⟨hpt, hlx, hly, hlz, hzn⟩

private theorem wGoodRow_11 :
    GoodRow (withdrawalOrd ⟨11, by decide⟩) (fun k => Run.hint wProof ⟨11, by decide⟩ k) := by
  have hu : (Exchange.line (withdrawalOrd ⟨11, by decide⟩)).val = 940756 := by decide
  have hlo : (Exchange.line ((withdrawalOrd ⟨11, by decide⟩).1, 0)).val = 940756 := by decide
  have hhi : (Exchange.line ((withdrawalOrd ⟨11, by decide⟩).1, 3)).val = 940759 := by decide
  have hw : (fun k => Run.hint wProof ⟨11, by decide⟩ k) = row 824035911 660254222 1187013518 166291296 1804479807 := by
    funext k; fin_cases k
    · exact wHints_11.1
    · exact wHints_11.2.1
    · exact wHints_11.2.2.1
    · exact wHints_11.2.2.2.1
    · exact wHints_11.2.2.2.2
  rw [hw]
  refine verifyRow (withdrawalOrd ⟨11, by decide⟩) _ (by rw [hu]; exact wFact_lo_11)
    (by rw [hlo]; exact wFact_lo_11) (by rw [hhi]; exact wFact_hi_11) ?_
  intro k; fin_cases k <;> exact ⟨by decide, by decide⟩

private theorem wFact_lo_12 : V2.ZK.Honest.Trial.Domain.factored 259968 = point 1681911304 1916177750 := by
  have hp_0 : PowerAt 1 2 1268011823 := seed
  have hp_1 : PowerAt 3 26 1840308169 := oddAt hp_0 26 1840308169 (by decide)
  have hp_2 : PowerAt 7 5042 1805511207 := oddAt hp_1 5042 1805511207 (by decide)
  have hp_3 : PowerAt 15 189750626 1346701334 := oddAt hp_2 189750626 1346701334 (by decide)
  have hp_4 : PowerAt 30 1662541195 209556625 := doubleAt hp_3 1662541195 209556625 (by decide)
  have hp_5 : PowerAt 61 1141618368 506862428 := oddAt hp_4 1141618368 506862428 (by decide)
  have hp_6 : PowerAt 123 830648882 1820319682 := oddAt hp_5 830648882 1820319682 (by decide)
  have hp_7 : PowerAt 247 1816092284 1450828631 := oddAt hp_6 1816092284 1450828631 (by decide)
  have hp_8 : PowerAt 495 924704314 1188869220 := oddAt hp_7 924704314 1188869220 (by decide)
  have hp_9 : PowerAt 991 1904327428 908823485 := oddAt hp_8 1904327428 908823485 (by decide)
  have hp_10 : PowerAt 1983 1484839282 1513131588 := oddAt hp_9 1484839282 1513131588 (by decide)
  have hp_11 : PowerAt 3966 264783594 623268792 := doubleAt hp_10 264783594 623268792 (by decide)
  have hp_12 : PowerAt 7932 510521280 1216538862 := doubleAt hp_11 510521280 1216538862 (by decide)
  have hp_13 : PowerAt 15864 579333531 2020586694 := doubleAt hp_12 579333531 2020586694 (by decide)
  have hp_14 : PowerAt 31728 1453737175 768255632 := doubleAt hp_13 1453737175 768255632 (by decide)
  have hp_15 : PowerAt 63457 1770787483 598133950 := oddAt hp_14 1770787483 598133950 (by decide)
  have hp_16 : PowerAt 126914 802497360 660755769 := doubleAt hp_15 802497360 660755769 (by decide)
  have hp_17 : PowerAt 253828 1941816235 1561082164 := doubleAt hp_16 1941816235 1561082164 (by decide)
  have hp_18 : PowerAt 507656 359141963 1149730517 := doubleAt hp_17 359141963 1149730517 (by decide)
  have hp_19 : PowerAt 1015312 1604729133 1261840944 := doubleAt hp_18 1604729133 1261840944 (by decide)
  have hp_20 : PowerAt 2030624 1094012232 1450963758 := doubleAt hp_19 1094012232 1450963758 (by decide)
  have hp_21 : PowerAt 4061248 280574430 455892975 := doubleAt hp_20 280574430 455892975 (by decide)
  have hp_22 : PowerAt 8122496 1681911304 1916177750 := doubleAt hp_21 1681911304 1916177750 (by decide)
  exact fibre 259968 hp_22 (by decide)
private theorem wFact_hi_12 : V2.ZK.Honest.Trial.Domain.factored 259971 = point 1336348150 1112549769 := by
  have hp_0 : PowerAt 1 2 1268011823 := seed
  have hp_1 : PowerAt 3 26 1840308169 := oddAt hp_0 26 1840308169 (by decide)
  have hp_2 : PowerAt 6 1351 1206744320 := doubleAt hp_1 1351 1206744320 (by decide)
  have hp_3 : PowerAt 12 3650401 742976494 := doubleAt hp_2 3650401 742976494 (by decide)
  have hp_4 : PowerAt 24 582862331 1771841829 := doubleAt hp_3 582862331 1771841829 (by decide)
  have hp_5 : PowerAt 48 1179671875 1031913030 := doubleAt hp_4 1179671875 1031913030 (by decide)
  have hp_6 : PowerAt 96 1827909629 1836816527 := doubleAt hp_5 1827909629 1836816527 (by decide)
  have hp_7 : PowerAt 193 631469289 1565061397 := oddAt hp_6 631469289 1565061397 (by decide)
  have hp_8 : PowerAt 387 604072873 1300149367 := oddAt hp_7 604072873 1300149367 (by decide)
  have hp_9 : PowerAt 775 1872855383 347887362 := oddAt hp_8 1872855383 347887362 (by decide)
  have hp_10 : PowerAt 1551 268237444 1533466352 := oddAt hp_9 268237444 1533466352 (by decide)
  have hp_11 : PowerAt 3102 1175102853 2100284564 := doubleAt hp_10 1175102853 2100284564 (by decide)
  have hp_12 : PowerAt 6205 1085392973 1444883056 := oddAt hp_11 1085392973 1444883056 (by decide)
  have hp_13 : PowerAt 12411 77897690 99083724 := oddAt hp_12 77897690 99083724 (by decide)
  have hp_14 : PowerAt 24823 1576104689 483165390 := oddAt hp_13 1576104689 483165390 (by decide)
  have hp_15 : PowerAt 49647 444103177 1988098222 := oddAt hp_14 444103177 1988098222 (by decide)
  have hp_16 : PowerAt 99295 1274160494 1008199632 := oddAt hp_15 1274160494 1008199632 (by decide)
  have hp_17 : PowerAt 198591 883615810 1694889726 := oddAt hp_16 883615810 1694889726 (by decide)
  have hp_18 : PowerAt 397182 1612112855 1933203996 := doubleAt hp_17 1612112855 1933203996 (by decide)
  have hp_19 : PowerAt 794364 2008723670 832684152 := doubleAt hp_18 2008723670 832684152 (by decide)
  have hp_20 : PowerAt 1588728 708462586 2118930873 := doubleAt hp_19 708462586 2118930873 (by decide)
  have hp_21 : PowerAt 3177456 249951186 294474794 := doubleAt hp_20 249951186 294474794 (by decide)
  have hp_22 : PowerAt 6354913 1172924705 1939196268 := oddAt hp_21 1172924705 1939196268 (by decide)
  have hp_23 : PowerAt 12709826 1926941298 145985072 := doubleAt hp_22 1926941298 145985072 (by decide)
  have hp_24 : PowerAt 25419652 849253044 363591464 := doubleAt hp_23 849253044 363591464 (by decide)
  have hp_25 : PowerAt 50839304 478997310 1715551118 := doubleAt hp_24 478997310 1715551118 (by decide)
  have hp_26 : PowerAt 101678608 1957841445 735919459 := doubleAt hp_25 1957841445 735919459 (by decide)
  have hp_27 : PowerAt 203357216 1185091621 2065181701 := doubleAt hp_26 1185091621 2065181701 (by decide)
  have hp_28 : PowerAt 406714432 1715182968 1823959605 := doubleAt hp_27 1715182968 1823959605 (by decide)
  have hp_29 : PowerAt 813428864 1336348150 1112549769 := doubleAt hp_28 1336348150 1112549769 (by decide)
  exact fibre 259971 hp_29 (by decide)
private theorem wFact_u_12 : V2.ZK.Honest.Trial.Domain.factored 259970 = point 1034933878 1336348150 := by
  have hp_0 : PowerAt 1 2 1268011823 := seed
  have hp_1 : PowerAt 2 7 777079998 := doubleAt hp_0 7 777079998 (by decide)
  have hp_2 : PowerAt 4 97 141701737 := doubleAt hp_1 97 141701737 (by decide)
  have hp_3 : PowerAt 8 18817 1720333214 := doubleAt hp_2 18817 1720333214 (by decide)
  have hp_4 : PowerAt 16 708158977 683185920 := doubleAt hp_3 708158977 683185920 (by decide)
  have hp_5 : PowerAt 32 334835419 1444967316 := doubleAt hp_4 334835419 1444967316 (by decide)
  have hp_6 : PowerAt 65 1106294891 184370010 := oddAt hp_5 1106294891 184370010 (by decide)
  have hp_7 : PowerAt 131 95247863 1577442507 := oddAt hp_6 95247863 1577442507 (by decide)
  have hp_8 : PowerAt 263 264164055 532059872 := oddAt hp_7 264164055 532059872 (by decide)
  have hp_9 : PowerAt 527 398857158 308763336 := oddAt hp_8 398857158 308763336 (by decide)
  have hp_10 : PowerAt 1054 1618132359 865089392 := doubleAt hp_9 1618132359 865089392 (by decide)
  have hp_11 : PowerAt 2109 1984405115 796053118 := oddAt hp_10 1984405115 796053118 (by decide)
  have hp_12 : PowerAt 4219 289317672 1941941021 := oddAt hp_11 289317672 1941941021 (by decide)
  have hp_13 : PowerAt 8439 403090888 1714752787 := oddAt hp_12 403090888 1714752787 (by decide)
  have hp_14 : PowerAt 16879 1272145772 1706046493 := oddAt hp_13 1272145772 1706046493 (by decide)
  have hp_15 : PowerAt 33759 1184187118 1914810899 := oddAt hp_14 1184187118 1914810899 (by decide)
  have hp_16 : PowerAt 67519 799343503 1222339840 := oddAt hp_15 799343503 1222339840 (by decide)
  have hp_17 : PowerAt 135038 1413306993 1106166734 := doubleAt hp_16 1413306993 1106166734 (by decide)
  have hp_18 : PowerAt 270076 847025147 1835682201 := doubleAt hp_17 847025147 1835682201 (by decide)
  have hp_19 : PowerAt 540152 557320680 91884658 := doubleAt hp_18 557320680 91884658 (by decide)
  have hp_20 : PowerAt 1080304 1560428487 1523469486 := doubleAt hp_19 1560428487 1523469486 (by decide)
  have hp_21 : PowerAt 2160609 1357641157 1491758140 := oddAt hp_20 1357641157 1491758140 (by decide)
  have hp_22 : PowerAt 4321218 1838325650 847922652 := doubleAt hp_21 1838325650 847922652 (by decide)
  have hp_23 : PowerAt 8642436 798367227 1173765981 := doubleAt hp_22 798367227 1173765981 (by decide)
  have hp_24 : PowerAt 17284872 1118798934 373048017 := doubleAt hp_23 1118798934 373048017 (by decide)
  have hp_25 : PowerAt 34569744 1500871697 1246596116 := doubleAt hp_24 1500871697 1246596116 (by decide)
  have hp_26 : PowerAt 69139488 1751157499 1478768450 := doubleAt hp_25 1751157499 1478768450 (by decide)
  have hp_27 : PowerAt 138278976 430012804 64443123 := doubleAt hp_26 430012804 64443123 (by decide)
  have hp_28 : PowerAt 276557952 1034933878 1336348150 := doubleAt hp_27 1034933878 1336348150 (by decide)
  exact fibre 259970 hp_28 (by decide)
theorem wGeom_12 :
    fibrePt (withdrawalOrd ⟨12, by decide⟩) = ((1034933878 : M), (1336348150 : M)) ∧
    lineX (withdrawalOrd ⟨12, by decide⟩).1 = (663603253 : M) ∧
    lineY (withdrawalOrd ⟨12, by decide⟩).1 = (2056253259 : M) ∧
    lineZ (withdrawalOrd ⟨12, by decide⟩).1 = (844872714 : M) ∧
    zNode (withdrawalOrd ⟨12, by decide⟩).1 = (1779776019 : M) := by
  have hu : (Exchange.line (withdrawalOrd ⟨12, by decide⟩)).val = 259970 := by decide
  have hlo : (Exchange.line ((withdrawalOrd ⟨12, by decide⟩).1, 0)).val = 259968 := by decide
  have hhi : (Exchange.line ((withdrawalOrd ⟨12, by decide⟩).1, 3)).val = 259971 := by decide
  have hpt : fibrePt (withdrawalOrd ⟨12, by decide⟩) = ((1034933878 : M), (1336348150 : M)) :=
    fibrePt_of_factored _ (by rw [hu]; exact wFact_u_12)
  have hlx : lineX (withdrawalOrd ⟨12, by decide⟩).1 = (663603253 : M) :=
    (lineX_of_factored _ (by rw [hlo]; exact wFact_lo_12)).trans (by decide)
  have hly : lineY (withdrawalOrd ⟨12, by decide⟩).1 = (2056253259 : M) :=
    (lineY_of_factored _ (by rw [hhi]; exact wFact_hi_12)).trans (by decide)
  have hlz : lineZ (withdrawalOrd ⟨12, by decide⟩).1 = (844872714 : M) :=
    (lineZ_of_lineX _ hlx).trans (by decide)
  have hzn : zNode (withdrawalOrd ⟨12, by decide⟩).1 = (1779776019 : M) :=
    (zNode_of_lineZ _ hlz).trans (by decide)
  exact ⟨hpt, hlx, hly, hlz, hzn⟩

private theorem wGoodRow_12 :
    GoodRow (withdrawalOrd ⟨12, by decide⟩) (fun k => Run.hint wProof ⟨12, by decide⟩ k) := by
  have hu : (Exchange.line (withdrawalOrd ⟨12, by decide⟩)).val = 259970 := by decide
  have hlo : (Exchange.line ((withdrawalOrd ⟨12, by decide⟩).1, 0)).val = 259968 := by decide
  have hhi : (Exchange.line ((withdrawalOrd ⟨12, by decide⟩).1, 3)).val = 259971 := by decide
  have hw : (fun k => Run.hint wProof ⟨12, by decide⟩ k) = row 197485077 1360695743 608913890 885690684 1663594689 := by
    funext k; fin_cases k
    · exact wHints_12.1
    · exact wHints_12.2.1
    · exact wHints_12.2.2.1
    · exact wHints_12.2.2.2.1
    · exact wHints_12.2.2.2.2
  rw [hw]
  refine verifyRow (withdrawalOrd ⟨12, by decide⟩) _ (by rw [hu]; exact wFact_u_12)
    (by rw [hlo]; exact wFact_lo_12) (by rw [hhi]; exact wFact_hi_12) ?_
  intro k; fin_cases k <;> exact ⟨by decide, by decide⟩

private theorem wFact_lo_13 : V2.ZK.Honest.Trial.Domain.factored 57504 = point 1624894327 718630127 := by
  have hp_0 : PowerAt 1 2 1268011823 := seed
  have hp_1 : PowerAt 2 7 777079998 := doubleAt hp_0 7 777079998 (by decide)
  have hp_2 : PowerAt 5 362 873982426 := oddAt hp_1 362 873982426 (by decide)
  have hp_3 : PowerAt 10 262087 1403084206 := doubleAt hp_2 262087 1403084206 (by decide)
  have hp_4 : PowerAt 20 2087721376 798589519 := doubleAt hp_3 2087721376 798589519 (by decide)
  have hp_5 : PowerAt 40 1326739366 1694702828 := doubleAt hp_4 1326739366 1694702828 (by decide)
  have hp_6 : PowerAt 80 251214192 1557021428 := doubleAt hp_5 251214192 1557021428 (by decide)
  have hp_7 : PowerAt 160 352777635 313115116 := doubleAt hp_6 352777635 313115116 (by decide)
  have hp_8 : PowerAt 321 853837217 2147123310 := oddAt hp_7 853837217 2147123310 (by decide)
  have hp_9 : PowerAt 643 1964974086 1132111141 := oddAt hp_8 1964974086 1132111141 (by decide)
  have hp_10 : PowerAt 1287 1784037413 598066819 := oddAt hp_9 1784037413 598066819 (by decide)
  have hp_11 : PowerAt 2574 1250636649 1215003940 := doubleAt hp_10 1250636649 1215003940 (by decide)
  have hp_12 : PowerAt 5148 2072319943 1165675482 := doubleAt hp_11 2072319943 1165675482 (by decide)
  have hp_13 : PowerAt 10296 1348166030 1747359155 := doubleAt hp_12 1348166030 1747359155 (by decide)
  have hp_14 : PowerAt 20592 1697041380 407284051 := doubleAt hp_13 1697041380 407284051 (by decide)
  have hp_15 : PowerAt 41184 1141199148 929658970 := doubleAt hp_14 1141199148 929658970 (by decide)
  have hp_16 : PowerAt 82368 322243598 148045141 := doubleAt hp_15 322243598 148045141 (by decide)
  have hp_17 : PowerAt 164737 468975642 537180162 := oddAt hp_16 468975642 537180162 (by decide)
  have hp_18 : PowerAt 329474 1733658525 1052864531 := doubleAt hp_17 1733658525 1052864531 (by decide)
  have hp_19 : PowerAt 658948 2131340128 426291088 := doubleAt hp_18 2131340128 426291088 (by decide)
  have hp_20 : PowerAt 1317896 2065508763 1402838820 := doubleAt hp_19 2065508763 1402838820 (by decide)
  have hp_21 : PowerAt 2635792 949365992 81347898 := doubleAt hp_20 949365992 81347898 (by decide)
  have hp_22 : PowerAt 5271584 25777016 2111497811 := doubleAt hp_21 25777016 2111497811 (by decide)
  have hp_23 : PowerAt 10543168 1129808324 476919842 := doubleAt hp_22 1129808324 476919842 (by decide)
  have hp_24 : PowerAt 21086336 1624894327 718630127 := doubleAt hp_23 1624894327 718630127 (by decide)
  exact fibre 57504 hp_24 (by decide)
private theorem wFact_hi_13 : V2.ZK.Honest.Trial.Domain.factored 57507 = point 1086048763 1405908048 := by
  have hp_0 : PowerAt 1 2 1268011823 := seed
  have hp_1 : PowerAt 3 26 1840308169 := oddAt hp_0 26 1840308169 (by decide)
  have hp_2 : PowerAt 6 1351 1206744320 := doubleAt hp_1 1351 1206744320 (by decide)
  have hp_3 : PowerAt 12 3650401 742976494 := doubleAt hp_2 3650401 742976494 (by decide)
  have hp_4 : PowerAt 24 582862331 1771841829 := doubleAt hp_3 582862331 1771841829 (by decide)
  have hp_5 : PowerAt 49 173329971 658630173 := oddAt hp_4 173329971 658630173 (by decide)
  have hp_6 : PowerAt 98 1757883680 2146872443 := doubleAt hp_5 1757883680 2146872443 (by decide)
  have hp_7 : PowerAt 197 929859587 264346242 := oddAt hp_6 929859587 264346242 (by decide)
  have hp_8 : PowerAt 394 1502978530 1510529028 := doubleAt hp_7 1502978530 1510529028 (by decide)
  have hp_9 : PowerAt 788 1950981915 1375812553 := doubleAt hp_8 1950981915 1375812553 (by decide)
  have hp_10 : PowerAt 1576 64769829 707320841 := doubleAt hp_9 64769829 707320841 (by decide)
  have hp_11 : PowerAt 3152 2086360188 1335899009 := doubleAt hp_10 2086360188 1335899009 (by decide)
  have hp_12 : PowerAt 6304 162898390 1970049448 := doubleAt hp_11 162898390 1970049448 (by decide)
  have hp_13 : PowerAt 12609 495815300 1851842763 := oddAt hp_12 495815300 1851842763 (by decide)
  have hp_14 : PowerAt 25219 1776716582 216313143 := oddAt hp_13 1776716582 216313143 (by decide)
  have hp_15 : PowerAt 50439 1500817527 1743201654 := oddAt hp_14 1500817527 1743201654 (by decide)
  have hp_16 : PowerAt 100878 779229137 171608129 := doubleAt hp_15 779229137 171608129 (by decide)
  have hp_17 : PowerAt 201756 1248542434 1969124897 := doubleAt hp_16 1248542434 1969124897 (by decide)
  have hp_18 : PowerAt 403512 1732588584 1477473306 := doubleAt hp_17 1732588584 1477473306 (by decide)
  have hp_19 : PowerAt 807024 1459853109 1147964540 := doubleAt hp_18 1459853109 1147964540 (by decide)
  have hp_20 : PowerAt 1614048 1265165629 1385945360 := doubleAt hp_19 1265165629 1385945360 (by decide)
  have hp_21 : PowerAt 3228096 1921443396 1324488996 := doubleAt hp_20 1921443396 1324488996 (by decide)
  have hp_22 : PowerAt 6456193 1634896781 1359611682 := oddAt hp_21 1634896781 1359611682 (by decide)
  have hp_23 : PowerAt 12912386 1940708183 1115096277 := doubleAt hp_22 1940708183 1115096277 (by decide)
  have hp_24 : PowerAt 25824772 381613633 595793692 := doubleAt hp_23 381613633 595793692 (by decide)
  have hp_25 : PowerAt 51649544 1255111703 589992442 := doubleAt hp_24 1255111703 589992442 (by decide)
  have hp_26 : PowerAt 103299088 1109590974 1383572884 := doubleAt hp_25 1109590974 1383572884 (by decide)
  have hp_27 : PowerAt 206598176 1079790823 590069938 := doubleAt hp_26 1079790823 590069938 (by decide)
  have hp_28 : PowerAt 413196352 2063405004 380496662 := doubleAt hp_27 2063405004 380496662 (by decide)
  have hp_29 : PowerAt 826392704 1086048763 1405908048 := doubleAt hp_28 1086048763 1405908048 (by decide)
  exact fibre 57507 hp_29 (by decide)
private theorem wFact_u_13 : V2.ZK.Honest.Trial.Domain.factored 57505 = point 718630127 522589320 := by
  have hp_0 : PowerAt 1 2 1268011823 := seed
  have hp_1 : PowerAt 2 7 777079998 := doubleAt hp_0 7 777079998 (by decide)
  have hp_2 : PowerAt 4 97 141701737 := doubleAt hp_1 97 141701737 (by decide)
  have hp_3 : PowerAt 8 18817 1720333214 := doubleAt hp_2 18817 1720333214 (by decide)
  have hp_4 : PowerAt 16 708158977 683185920 := doubleAt hp_3 708158977 683185920 (by decide)
  have hp_5 : PowerAt 33 1913739346 534400073 := oddAt hp_4 1913739346 534400073 (by decide)
  have hp_6 : PowerAt 66 235324384 1522698391 := doubleAt hp_5 235324384 1522698391 (by decide)
  have hp_7 : PowerAt 133 697736105 1609499589 := oddAt hp_6 697736105 1609499589 (by decide)
  have hp_8 : PowerAt 266 1886029052 1532389385 := doubleAt hp_7 1886029052 1532389385 (by decide)
  have hp_9 : PowerAt 532 285160156 357127343 := doubleAt hp_8 285160156 357127343 (by decide)
  have hp_10 : PowerAt 1064 1028189478 1432821515 := doubleAt hp_9 1028189478 1432821515 (by decide)
  have hp_11 : PowerAt 2128 1959664240 1343172434 := doubleAt hp_10 1959664240 1343172434 (by decide)
  have hp_12 : PowerAt 4256 1931712912 754673528 := doubleAt hp_11 1931712912 754673528 (by decide)
  have hp_13 : PowerAt 8513 2022376496 1065781591 := oddAt hp_12 2022376496 1065781591 (by decide)
  have hp_14 : PowerAt 17027 1991719037 966239301 := oddAt hp_13 1991719037 966239301 (by decide)
  have hp_15 : PowerAt 34055 1348867198 579949838 := oddAt hp_14 1348867198 579949838 (by decide)
  have hp_16 : PowerAt 68110 286765588 1861138122 := doubleAt hp_15 286765588 1861138122 (by decide)
  have hp_17 : PowerAt 136220 1266696831 359264914 := doubleAt hp_16 1266696831 359264914 (by decide)
  have hp_18 : PowerAt 272440 1302139621 393545540 := doubleAt hp_17 1302139621 393545540 (by decide)
  have hp_19 : PowerAt 544880 1051556009 1514073704 := doubleAt hp_18 1051556009 1514073704 (by decide)
  have hp_20 : PowerAt 1089760 267628314 394909830 := doubleAt hp_19 267628314 394909830 (by decide)
  have hp_21 : PowerAt 2179520 1648031538 105455040 := doubleAt hp_20 1648031538 105455040 (by decide)
  have hp_22 : PowerAt 4359041 1257188947 300130781 := oddAt hp_21 1257188947 300130781 (by decide)
  have hp_23 : PowerAt 8718082 1584690895 2069786488 := doubleAt hp_22 1584690895 2069786488 (by decide)
  have hp_24 : PowerAt 17436164 1490937777 1817057272 := doubleAt hp_23 1490937777 1817057272 (by decide)
  have hp_25 : PowerAt 34872328 234557264 735157158 := doubleAt hp_24 234557264 735157158 (by decide)
  have hp_26 : PowerAt 69744656 1386400019 274019304 := doubleAt hp_25 1386400019 274019304 (by decide)
  have hp_27 : PowerAt 139489312 1990750238 517913069 := doubleAt hp_26 1990750238 517913069 (by decide)
  have hp_28 : PowerAt 278978624 1559453636 1529796885 := doubleAt hp_27 1559453636 1529796885 (by decide)
  have hp_29 : PowerAt 557957248 718630127 522589320 := doubleAt hp_28 718630127 522589320 (by decide)
  exact fibre 57505 hp_29 (by decide)
theorem wGeom_13 :
    fibrePt (withdrawalOrd ⟨13, by decide⟩) = ((718630127 : M), (522589320 : M)) ∧
    lineX (withdrawalOrd ⟨13, by decide⟩).1 = (590613259 : M) ∧
    lineY (withdrawalOrd ⟨13, by decide⟩).1 = (697692970 : M) ∧
    lineZ (withdrawalOrd ⟨13, by decide⟩).1 = (289471319 : M) ∧
    zNode (withdrawalOrd ⟨13, by decide⟩).1 = (1697527457 : M) := by
  have hu : (Exchange.line (withdrawalOrd ⟨13, by decide⟩)).val = 57505 := by decide
  have hlo : (Exchange.line ((withdrawalOrd ⟨13, by decide⟩).1, 0)).val = 57504 := by decide
  have hhi : (Exchange.line ((withdrawalOrd ⟨13, by decide⟩).1, 3)).val = 57507 := by decide
  have hpt : fibrePt (withdrawalOrd ⟨13, by decide⟩) = ((718630127 : M), (522589320 : M)) :=
    fibrePt_of_factored _ (by rw [hu]; exact wFact_u_13)
  have hlx : lineX (withdrawalOrd ⟨13, by decide⟩).1 = (590613259 : M) :=
    (lineX_of_factored _ (by rw [hlo]; exact wFact_lo_13)).trans (by decide)
  have hly : lineY (withdrawalOrd ⟨13, by decide⟩).1 = (697692970 : M) :=
    (lineY_of_factored _ (by rw [hhi]; exact wFact_hi_13)).trans (by decide)
  have hlz : lineZ (withdrawalOrd ⟨13, by decide⟩).1 = (289471319 : M) :=
    (lineZ_of_lineX _ hlx).trans (by decide)
  have hzn : zNode (withdrawalOrd ⟨13, by decide⟩).1 = (1697527457 : M) :=
    (zNode_of_lineZ _ hlz).trans (by decide)
  exact ⟨hpt, hlx, hly, hlz, hzn⟩

private theorem wGoodRow_13 :
    GoodRow (withdrawalOrd ⟨13, by decide⟩) (fun k => Run.hint wProof ⟨13, by decide⟩ k) := by
  have hu : (Exchange.line (withdrawalOrd ⟨13, by decide⟩)).val = 57505 := by decide
  have hlo : (Exchange.line ((withdrawalOrd ⟨13, by decide⟩).1, 0)).val = 57504 := by decide
  have hhi : (Exchange.line ((withdrawalOrd ⟨13, by decide⟩).1, 3)).val = 57507 := by decide
  have hw : (fun k => Run.hint wProof ⟨13, by decide⟩ k) = row 813007551 349615580 1041366480 2096989808 1948637041 := by
    funext k; fin_cases k
    · exact wHints_13.1
    · exact wHints_13.2.1
    · exact wHints_13.2.2.1
    · exact wHints_13.2.2.2.1
    · exact wHints_13.2.2.2.2
  rw [hw]
  refine verifyRow (withdrawalOrd ⟨13, by decide⟩) _ (by rw [hu]; exact wFact_u_13)
    (by rw [hlo]; exact wFact_lo_13) (by rw [hhi]; exact wFact_hi_13) ?_
  intro k; fin_cases k <;> exact ⟨by decide, by decide⟩

private theorem wFact_lo_14 : V2.ZK.Honest.Trial.Domain.factored 876124 = point 676143497 51086140 := by
  have hp_0 : PowerAt 1 2 1268011823 := seed
  have hp_1 : PowerAt 3 26 1840308169 := oddAt hp_0 26 1840308169 (by decide)
  have hp_2 : PowerAt 7 5042 1805511207 := oddAt hp_1 5042 1805511207 (by decide)
  have hp_3 : PowerAt 14 50843527 408652122 := doubleAt hp_2 50843527 408652122 (by decide)
  have hp_4 : PowerAt 29 782111509 2035208250 := oddAt hp_3 782111509 2035208250 (by decide)
  have hp_5 : PowerAt 58 1487208781 1372260843 := doubleAt hp_4 1487208781 1372260843 (by decide)
  have hp_6 : PowerAt 116 894357328 342875169 := doubleAt hp_5 894357328 342875169 (by decide)
  have hp_7 : PowerAt 233 145382460 620920719 := oddAt hp_6 145382460 620920719 (by decide)
  have hp_8 : PowerAt 467 1341283340 1470262178 := oddAt hp_7 1341283340 1470262178 (by decide)
  have hp_9 : PowerAt 935 795703871 1723854059 := oddAt hp_8 795703871 1723854059 (by decide)
  have hp_10 : PowerAt 1871 1023180227 800365805 := oddAt hp_9 1023180227 800365805 (by decide)
  have hp_11 : PowerAt 3742 897406206 1182010132 := doubleAt hp_10 897406206 1182010132 (by decide)
  have hp_12 : PowerAt 7485 1757695029 1058693825 := oddAt hp_11 1757695029 1058693825 (by decide)
  have hp_13 : PowerAt 14970 1529829297 979626070 := doubleAt hp_12 1529829297 979626070 (by decide)
  have hp_14 : PowerAt 29941 654097832 1030767768 := oddAt hp_13 654097832 1030767768 (by decide)
  have hp_15 : PowerAt 59882 910361550 961527897 := doubleAt hp_14 910361550 961527897 (by decide)
  have hp_16 : PowerAt 119765 1471843050 380871614 := oddAt hp_15 1471843050 380871614 (by decide)
  have hp_17 : PowerAt 239531 417251401 581135881 := oddAt hp_16 417251401 581135881 (by decide)
  have hp_18 : PowerAt 479062 129843488 2069109084 := doubleAt hp_17 129843488 2069109084 (by decide)
  have hp_19 : PowerAt 958124 1955732962 313062304 := doubleAt hp_18 1955732962 313062304 (by decide)
  have hp_20 : PowerAt 1916249 1270030637 548162332 := oddAt hp_19 1270030637 548162332 (by decide)
  have hp_21 : PowerAt 3832498 1744768752 2143091374 := doubleAt hp_20 1744768752 2143091374 (by decide)
  have hp_22 : PowerAt 7664996 1861956239 1744192632 := doubleAt hp_21 1861956239 1744192632 (by decide)
  have hp_23 : PowerAt 15329992 1698672510 1870049204 := doubleAt hp_22 1698672510 1870049204 (by decide)
  have hp_24 : PowerAt 30659984 684737869 804996338 := doubleAt hp_23 684737869 804996338 (by decide)
  have hp_25 : PowerAt 61319968 432811700 405478720 := doubleAt hp_24 432811700 405478720 (by decide)
  have hp_26 : PowerAt 122639936 1227910405 585241725 := doubleAt hp_25 1227910405 585241725 (by decide)
  have hp_27 : PowerAt 245279872 676143497 51086140 := doubleAt hp_26 676143497 51086140 (by decide)
  exact fibre 876124 hp_27 (by decide)
private theorem wFact_hi_14 : V2.ZK.Honest.Trial.Domain.factored 876127 = point 819550910 765285543 := by
  have hp_0 : PowerAt 1 2 1268011823 := seed
  have hp_1 : PowerAt 3 26 1840308169 := oddAt hp_0 26 1840308169 (by decide)
  have hp_2 : PowerAt 7 5042 1805511207 := oddAt hp_1 5042 1805511207 (by decide)
  have hp_3 : PowerAt 15 189750626 1346701334 := oddAt hp_2 189750626 1346701334 (by decide)
  have hp_4 : PowerAt 31 1573085977 950501897 := oddAt hp_3 1573085977 950501897 (by decide)
  have hp_5 : PowerAt 62 440589667 369146577 := doubleAt hp_4 440589667 369146577 (by decide)
  have hp_6 : PowerAt 125 228087554 1931649501 := oddAt hp_5 228087554 1931649501 (by decide)
  have hp_7 : PowerAt 250 1254622717 393467164 := doubleAt hp_6 1254622717 393467164 (by decide)
  have hp_8 : PowerAt 500 373864208 678267884 := doubleAt hp_7 373864208 678267884 (by decide)
  have hp_9 : PowerAt 1001 915586425 437148780 := oddAt hp_8 915586425 437148780 (by decide)
  have hp_10 : PowerAt 2003 1950740808 1676019456 := oddAt hp_9 1950740808 1676019456 (by decide)
  have hp_11 : PowerAt 4007 928864034 1424356289 := oddAt hp_10 928864034 1424356289 (by decide)
  have hp_12 : PowerAt 8015 1955964731 1770585356 := oddAt hp_11 1955964731 1770585356 (by decide)
  have hp_13 : PowerAt 16030 1949821784 260136159 := doubleAt hp_12 1949821784 260136159 (by decide)
  have hp_14 : PowerAt 32061 876039116 1056251720 := oddAt hp_13 876039116 1056251720 (by decide)
  have hp_15 : PowerAt 64122 986472465 1531681121 := doubleAt hp_14 986472465 1531681121 (by decide)
  have hp_16 : PowerAt 128245 493973135 245544220 := oddAt hp_15 493973135 245544220 (by decide)
  have hp_17 : PowerAt 256490 1837497597 1860046824 := doubleAt hp_16 1837497597 1860046824 (by decide)
  have hp_18 : PowerAt 512981 1799230501 433417018 := oddAt hp_17 1799230501 433417018 (by decide)
  have hp_19 : PowerAt 1025963 622852671 655787675 := oddAt hp_18 622852671 655787675 (by decide)
  have hp_20 : PowerAt 2051926 558579796 976456155 := doubleAt hp_19 558579796 976456155 (by decide)
  have hp_21 : PowerAt 4103852 1679174128 1364785586 := doubleAt hp_20 1679174128 1364785586 (by decide)
  have hp_22 : PowerAt 8207705 123531310 717173147 := oddAt hp_21 123531310 717173147 (by decide)
  have hp_23 : PowerAt 16415410 228944903 749668 := doubleAt hp_22 228944903 749668 (by decide)
  have hp_24 : PowerAt 32830820 1277210581 811529693 := doubleAt hp_23 1277210581 811529693 (by decide)
  have hp_25 : PowerAt 65661640 647463101 988987416 := doubleAt hp_24 647463101 988987416 (by decide)
  have hp_26 : PowerAt 131323280 246179478 711151823 := doubleAt hp_25 246179478 711151823 (by decide)
  have hp_27 : PowerAt 262646560 1488256272 346525468 := doubleAt hp_26 1488256272 346525468 (by decide)
  have hp_28 : PowerAt 525293120 742717887 1641023796 := doubleAt hp_27 742717887 1641023796 (by decide)
  have hp_29 : PowerAt 1050586240 819550910 765285543 := doubleAt hp_28 819550910 765285543 (by decide)
  exact fibre 876127 hp_29 (by decide)
private theorem wFact_u_14 : V2.ZK.Honest.Trial.Domain.factored 876126 = point 1382198104 819550910 := by
  have hp_0 : PowerAt 1 2 1268011823 := seed
  have hp_1 : PowerAt 3 26 1840308169 := oddAt hp_0 26 1840308169 (by decide)
  have hp_2 : PowerAt 7 5042 1805511207 := oddAt hp_1 5042 1805511207 (by decide)
  have hp_3 : PowerAt 15 189750626 1346701334 := oddAt hp_2 189750626 1346701334 (by decide)
  have hp_4 : PowerAt 30 1662541195 209556625 := doubleAt hp_3 1662541195 209556625 (by decide)
  have hp_5 : PowerAt 61 1141618368 506862428 := oddAt hp_4 1141618368 506862428 (by decide)
  have hp_6 : PowerAt 122 910427772 437706403 := doubleAt hp_5 910427772 437706403 (by decide)
  have hp_7 : PowerAt 244 840379230 2035177650 := doubleAt hp_6 840379230 2035177650 (by decide)
  have hp_8 : PowerAt 489 561470423 1602268084 := oddAt hp_7 561470423 1602268084 (by decide)
  have hp_9 : PowerAt 979 396446314 1899618314 := oddAt hp_8 396446314 1899618314 (by decide)
  have hp_10 : PowerAt 1959 1652600416 2043941457 := oddAt hp_9 1652600416 2043941457 (by decide)
  have hp_11 : PowerAt 3919 1659986536 1578972292 := oddAt hp_10 1659986536 1578972292 (by decide)
  have hp_12 : PowerAt 7838 876503112 1442277978 := doubleAt hp_11 876503112 1442277978 (by decide)
  have hp_13 : PowerAt 15677 302397034 313819685 := oddAt hp_12 302397034 313819685 (by decide)
  have hp_14 : PowerAt 31354 103106301 2003040273 := doubleAt hp_13 103106301 2003040273 (by decide)
  have hp_15 : PowerAt 62709 365176033 1245983479 := oddAt hp_14 365176033 1245983479 (by decide)
  have hp_16 : PowerAt 125418 1461136598 1672546958 := doubleAt hp_15 1461136598 1672546958 (by decide)
  have hp_17 : PowerAt 250837 1102014938 1326521827 := oddAt hp_16 1102014938 1326521827 (by decide)
  have hp_18 : PowerAt 501675 1312194203 998351362 := oddAt hp_17 1312194203 998351362 (by decide)
  have hp_19 : PowerAt 1003350 395765426 67423991 := doubleAt hp_18 395765426 67423991 (by decide)
  have hp_20 : PowerAt 2006700 1370128675 662886302 := doubleAt hp_19 1370128675 662886302 (by decide)
  have hp_21 : PowerAt 4013401 798348461 1668616052 := oddAt hp_20 798348461 1668616052 (by decide)
  have hp_22 : PowerAt 8026802 864250100 751423786 := doubleAt hp_21 864250100 751423786 (by decide)
  have hp_23 : PowerAt 16053604 1123339830 1269932360 := doubleAt hp_22 1123339830 1269932360 (by decide)
  have hp_24 : PowerAt 32107208 1881307261 787521997 := doubleAt hp_23 1881307261 787521997 (by decide)
  have hp_25 : PowerAt 64214416 2018218584 459314574 := doubleAt hp_24 2018218584 459314574 (by decide)
  have hp_26 : PowerAt 128428832 143440519 1906718163 := doubleAt hp_25 143440519 1906718163 (by decide)
  have hp_27 : PowerAt 256857664 2017806964 24776213 := doubleAt hp_26 2017806964 24776213 (by decide)
  have hp_28 : PowerAt 513715328 1382198104 819550910 := doubleAt hp_27 1382198104 819550910 (by decide)
  exact fibre 876126 hp_28 (by decide)
theorem wGeom_14 :
    fibrePt (withdrawalOrd ⟨14, by decide⟩) = ((1382198104 : M), (819550910 : M)) ∧
    lineX (withdrawalOrd ⟨14, by decide⟩).1 = (452853121 : M) ∧
    lineY (withdrawalOrd ⟨14, by decide⟩).1 = (299185232 : M) ∧
    lineZ (withdrawalOrd ⟨14, by decide⟩).1 = (191284214 : M) ∧
    zNode (withdrawalOrd ⟨14, by decide⟩).1 = (1176066342 : M) := by
  have hu : (Exchange.line (withdrawalOrd ⟨14, by decide⟩)).val = 876126 := by decide
  have hlo : (Exchange.line ((withdrawalOrd ⟨14, by decide⟩).1, 0)).val = 876124 := by decide
  have hhi : (Exchange.line ((withdrawalOrd ⟨14, by decide⟩).1, 3)).val = 876127 := by decide
  have hpt : fibrePt (withdrawalOrd ⟨14, by decide⟩) = ((1382198104 : M), (819550910 : M)) :=
    fibrePt_of_factored _ (by rw [hu]; exact wFact_u_14)
  have hlx : lineX (withdrawalOrd ⟨14, by decide⟩).1 = (452853121 : M) :=
    (lineX_of_factored _ (by rw [hlo]; exact wFact_lo_14)).trans (by decide)
  have hly : lineY (withdrawalOrd ⟨14, by decide⟩).1 = (299185232 : M) :=
    (lineY_of_factored _ (by rw [hhi]; exact wFact_hi_14)).trans (by decide)
  have hlz : lineZ (withdrawalOrd ⟨14, by decide⟩).1 = (191284214 : M) :=
    (lineZ_of_lineX _ hlx).trans (by decide)
  have hzn : zNode (withdrawalOrd ⟨14, by decide⟩).1 = (1176066342 : M) :=
    (zNode_of_lineZ _ hlz).trans (by decide)
  exact ⟨hpt, hlx, hly, hlz, hzn⟩

private theorem wGoodRow_14 :
    GoodRow (withdrawalOrd ⟨14, by decide⟩) (fun k => Run.hint wProof ⟨14, by decide⟩ k) := by
  have hu : (Exchange.line (withdrawalOrd ⟨14, by decide⟩)).val = 876126 := by decide
  have hlo : (Exchange.line ((withdrawalOrd ⟨14, by decide⟩).1, 0)).val = 876124 := by decide
  have hhi : (Exchange.line ((withdrawalOrd ⟨14, by decide⟩).1, 3)).val = 876127 := by decide
  have hw : (fun k => Run.hint wProof ⟨14, by decide⟩ k) = row 334696728 1898480704 746863147 900709212 589856383 := by
    funext k; fin_cases k
    · exact wHints_14.1
    · exact wHints_14.2.1
    · exact wHints_14.2.2.1
    · exact wHints_14.2.2.2.1
    · exact wHints_14.2.2.2.2
  rw [hw]
  refine verifyRow (withdrawalOrd ⟨14, by decide⟩) _ (by rw [hu]; exact wFact_u_14)
    (by rw [hlo]; exact wFact_lo_14) (by rw [hhi]; exact wFact_hi_14) ?_
  intro k; fin_cases k <;> exact ⟨by decide, by decide⟩

private theorem wFact_lo_15 : V2.ZK.Honest.Trial.Domain.factored 503928 = point 1252712963 1893560200 := by
  have hp_0 : PowerAt 1 2 1268011823 := seed
  have hp_1 : PowerAt 3 26 1840308169 := oddAt hp_0 26 1840308169 (by decide)
  have hp_2 : PowerAt 7 5042 1805511207 := oddAt hp_1 5042 1805511207 (by decide)
  have hp_3 : PowerAt 15 189750626 1346701334 := oddAt hp_2 189750626 1346701334 (by decide)
  have hp_4 : PowerAt 30 1662541195 209556625 := doubleAt hp_3 1662541195 209556625 (by decide)
  have hp_5 : PowerAt 60 1978400158 1658303135 := doubleAt hp_4 1978400158 1658303135 (by decide)
  have hp_6 : PowerAt 120 1743886464 1431800964 := doubleAt hp_5 1743886464 1431800964 (by decide)
  have hp_7 : PowerAt 240 545370846 562844461 := doubleAt hp_6 545370846 562844461 (by decide)
  have hp_8 : PowerAt 480 300788412 2003762236 := doubleAt hp_7 300788412 2003762236 (by decide)
  have hp_9 : PowerAt 961 648451493 1064289080 := oddAt hp_8 648451493 1064289080 (by decide)
  have hp_10 : PowerAt 1923 225418653 264605603 := oddAt hp_9 225418653 264605603 (by decide)
  have hp_11 : PowerAt 3846 87162689 1261026967 := doubleAt hp_10 87162689 1261026967 (by decide)
  have hp_12 : PowerAt 7693 573484053 1799190677 := oddAt hp_11 573484053 1799190677 (by decide)
  have hp_13 : PowerAt 15387 515546355 2094773548 := oddAt hp_12 515546355 2094773548 (by decide)
  have hp_14 : PowerAt 30775 1114395137 612907113 := oddAt hp_13 1114395137 612907113 (by decide)
  have hp_15 : PowerAt 61551 2068924200 1221740778 := oddAt hp_14 2068924200 1221740778 (by decide)
  have hp_16 : PowerAt 123102 63651131 1921856605 := doubleAt hp_15 63651131 1921856605 (by decide)
  have hp_17 : PowerAt 246204 413657687 1481824460 := doubleAt hp_16 413657687 1481824460 (by decide)
  have hp_18 : PowerAt 492408 1367997296 953358217 := doubleAt hp_17 1367997296 953358217 (by decide)
  have hp_19 : PowerAt 984817 1891390945 1962528695 := oddAt hp_18 1891390945 1962528695 (by decide)
  have hp_20 : PowerAt 1969634 86226511 98831353 := doubleAt hp_19 86226511 98831353 (by decide)
  have hp_21 : PowerAt 3939268 1665564970 1683261979 := doubleAt hp_20 1665564970 1683261979 (by decide)
  have hp_22 : PowerAt 7878536 1514480397 592565106 := doubleAt hp_21 1514480397 592565106 (by decide)
  have hp_23 : PowerAt 15757072 451926678 1264967292 := doubleAt hp_22 451926678 1264967292 (by decide)
  have hp_24 : PowerAt 31514144 952501320 361749921 := doubleAt hp_23 952501320 361749921 (by decide)
  have hp_25 : PowerAt 63028288 1900123303 2013678339 := doubleAt hp_24 1900123303 2013678339 (by decide)
  have hp_26 : PowerAt 126056576 1252712963 1893560200 := doubleAt hp_25 1252712963 1893560200 (by decide)
  exact fibre 503928 hp_26 (by decide)
private theorem wFact_hi_15 : V2.ZK.Honest.Trial.Domain.factored 503931 = point 1187161650 1463403639 := by
  have hp_0 : PowerAt 1 2 1268011823 := seed
  have hp_1 : PowerAt 3 26 1840308169 := oddAt hp_0 26 1840308169 (by decide)
  have hp_2 : PowerAt 6 1351 1206744320 := doubleAt hp_1 1351 1206744320 (by decide)
  have hp_3 : PowerAt 13 13623482 287907154 := oddAt hp_2 13623482 287907154 (by decide)
  have hp_4 : PowerAt 27 786540561 1772609839 := oddAt hp_3 786540561 1772609839 (by decide)
  have hp_5 : PowerAt 55 1031310599 2131224704 := oddAt hp_4 1031310599 2131224704 (by decide)
  have hp_6 : PowerAt 111 458549166 1350497021 := oddAt hp_5 458549166 1350497021 (by decide)
  have hp_7 : PowerAt 222 727910565 2105491058 := doubleAt hp_6 727910565 2105491058 (by decide)
  have hp_8 : PowerAt 444 1497047437 657280689 := doubleAt hp_7 1497047437 657280689 (by decide)
  have hp_9 : PowerAt 888 120585028 1684505782 := doubleAt hp_8 120585028 1684505782 (by decide)
  have hp_10 : PowerAt 1776 1677424398 257293674 := doubleAt hp_9 1677424398 257293674 (by decide)
  have hp_11 : PowerAt 3552 500555238 550603101 := doubleAt hp_10 500555238 550603101 (by decide)
  have hp_12 : PowerAt 7105 1178883385 313347274 := oddAt hp_11 1178883385 313347274 (by decide)
  have hp_13 : PowerAt 14211 458875707 263554128 := oddAt hp_12 458875707 263554128 (by decide)
  have hp_14 : PowerAt 28422 18855210 212304100 := doubleAt hp_13 18855210 212304100 (by decide)
  have hp_15 : PowerAt 56845 665254656 1351498328 := oddAt hp_14 665254656 1351498328 (by decide)
  have hp_16 : PowerAt 113691 213669294 1098175689 := oddAt hp_15 213669294 1098175689 (by decide)
  have hp_17 : PowerAt 227383 1771698135 659654310 := oddAt hp_16 1771698135 659654310 (by decide)
  have hp_18 : PowerAt 454767 479755794 1394419580 := oddAt hp_17 479755794 1394419580 (by decide)
  have hp_19 : PowerAt 909534 1404193838 190474157 := doubleAt hp_18 1404193838 190474157 (by decide)
  have hp_20 : PowerAt 1819068 582686423 729340308 := doubleAt hp_19 582686423 729340308 (by decide)
  have hp_21 : PowerAt 3638136 186661967 271724238 := doubleAt hp_20 186661967 271724238 (by decide)
  have hp_22 : PowerAt 7276273 382955466 1153846071 := oddAt hp_21 382955466 1153846071 (by decide)
  have hp_23 : PowerAt 14552546 1740484135 123323528 := doubleAt hp_22 1740484135 123323528 (by decide)
  have hp_24 : PowerAt 29105092 608620186 1899823827 := doubleAt hp_23 608620186 1899823827 (by decide)
  have hp_25 : PowerAt 58210184 2054709258 294032315 := doubleAt hp_24 2054709258 294032315 (by decide)
  have hp_26 : PowerAt 116420368 1428869463 707349210 := doubleAt hp_25 1428869463 707349210 (by decide)
  have hp_27 : PowerAt 232840736 885796822 535552151 := doubleAt hp_26 885796822 535552151 (by decide)
  have hp_28 : PowerAt 465681472 395241204 1573940390 := doubleAt hp_27 395241204 1573940390 (by decide)
  have hp_29 : PowerAt 931362944 1187161650 1463403639 := doubleAt hp_28 1187161650 1463403639 (by decide)
  exact fibre 503931 hp_29 (by decide)
theorem wGeom_15 :
    fibrePt (withdrawalOrd ⟨15, by decide⟩) = ((1187161650 : M), (1463403639 : M)) ∧
    lineX (withdrawalOrd ⟨15, by decide⟩).1 = (908561148 : M) ∧
    lineY (withdrawalOrd ⟨15, by decide⟩).1 = (496361238 : M) ∧
    lineZ (withdrawalOrd ⟨15, by decide⟩).1 = (374088471 : M) ∧
    zNode (withdrawalOrd ⟨15, by decide⟩).1 = (615729876 : M) := by
  have hu : (Exchange.line (withdrawalOrd ⟨15, by decide⟩)).val = 503931 := by decide
  have hlo : (Exchange.line ((withdrawalOrd ⟨15, by decide⟩).1, 0)).val = 503928 := by decide
  have hhi : (Exchange.line ((withdrawalOrd ⟨15, by decide⟩).1, 3)).val = 503931 := by decide
  have hpt : fibrePt (withdrawalOrd ⟨15, by decide⟩) = ((1187161650 : M), (1463403639 : M)) :=
    fibrePt_of_factored _ (by rw [hu]; exact wFact_hi_15)
  have hlx : lineX (withdrawalOrd ⟨15, by decide⟩).1 = (908561148 : M) :=
    (lineX_of_factored _ (by rw [hlo]; exact wFact_lo_15)).trans (by decide)
  have hly : lineY (withdrawalOrd ⟨15, by decide⟩).1 = (496361238 : M) :=
    (lineY_of_factored _ (by rw [hhi]; exact wFact_hi_15)).trans (by decide)
  have hlz : lineZ (withdrawalOrd ⟨15, by decide⟩).1 = (374088471 : M) :=
    (lineZ_of_lineX _ hlx).trans (by decide)
  have hzn : zNode (withdrawalOrd ⟨15, by decide⟩).1 = (615729876 : M) :=
    (zNode_of_lineZ _ hlz).trans (by decide)
  exact ⟨hpt, hlx, hly, hlz, hzn⟩

private theorem wGoodRow_15 :
    GoodRow (withdrawalOrd ⟨15, by decide⟩) (fun k => Run.hint wProof ⟨15, by decide⟩ k) := by
  have hu : (Exchange.line (withdrawalOrd ⟨15, by decide⟩)).val = 503931 := by decide
  have hlo : (Exchange.line ((withdrawalOrd ⟨15, by decide⟩).1, 0)).val = 503928 := by decide
  have hhi : (Exchange.line ((withdrawalOrd ⟨15, by decide⟩).1, 3)).val = 503931 := by decide
  have hw : (fun k => Run.hint wProof ⟨15, by decide⟩ k) = row 534623243 2144742846 1520135404 1172549854 623688626 := by
    funext k; fin_cases k
    · exact wHints_15.1
    · exact wHints_15.2.1
    · exact wHints_15.2.2.1
    · exact wHints_15.2.2.2.1
    · exact wHints_15.2.2.2.2
  rw [hw]
  refine verifyRow (withdrawalOrd ⟨15, by decide⟩) _ (by rw [hu]; exact wFact_hi_15)
    (by rw [hlo]; exact wFact_lo_15) (by rw [hhi]; exact wFact_hi_15) ?_
  intro k; fin_cases k <;> exact ⟨by decide, by decide⟩

private theorem wFact_lo_16 : V2.ZK.Honest.Trial.Domain.factored 255056 = point 915513722 1840742526 := by
  have hp_0 : PowerAt 1 2 1268011823 := seed
  have hp_1 : PowerAt 2 7 777079998 := doubleAt hp_0 7 777079998 (by decide)
  have hp_2 : PowerAt 5 362 873982426 := oddAt hp_1 362 873982426 (by decide)
  have hp_3 : PowerAt 10 262087 1403084206 := doubleAt hp_2 262087 1403084206 (by decide)
  have hp_4 : PowerAt 20 2087721376 798589519 := doubleAt hp_3 2087721376 798589519 (by decide)
  have hp_5 : PowerAt 40 1326739366 1694702828 := doubleAt hp_4 1326739366 1694702828 (by decide)
  have hp_6 : PowerAt 81 1283630603 1419035398 := oddAt hp_5 1283630603 1419035398 (by decide)
  have hp_7 : PowerAt 162 154394112 954850232 := doubleAt hp_6 154394112 954850232 (by decide)
  have hp_8 : PowerAt 324 1784332407 479339180 := doubleAt hp_7 1784332407 479339180 (by decide)
  have hp_9 : PowerAt 649 1033626911 1732170110 := oddAt hp_8 1033626911 1732170110 (by decide)
  have hp_10 : PowerAt 1299 723736862 638986186 := oddAt hp_9 723736862 638986186 (by decide)
  have hp_11 : PowerAt 2599 1302695224 706044305 := oddAt hp_10 1302695224 706044305 (by decide)
  have hp_12 : PowerAt 5199 659819118 2092347883 := oddAt hp_11 659819118 2092347883 (by decide)
  have hp_13 : PowerAt 10399 1387263653 2065663678 := oddAt hp_12 1387263653 2065663678 (by decide)
  have hp_14 : PowerAt 20798 423876741 1550828099 := doubleAt hp_13 423876741 1550828099 (by decide)
  have hp_15 : PowerAt 41596 393655109 226529081 := doubleAt hp_14 393655109 226529081 (by decide)
  have hp_16 : PowerAt 83192 1457868337 1528178956 := doubleAt hp_15 1457868337 1528178956 (by decide)
  have hp_17 : PowerAt 166384 1158890105 1520642132 := doubleAt hp_16 1158890105 1520642132 (by decide)
  have hp_18 : PowerAt 332769 122095698 1449255968 := oddAt hp_17 122095698 1449255968 (by decide)
  have hp_19 : PowerAt 665538 878071087 1217050951 := doubleAt hp_18 878071087 1217050951 (by decide)
  have hp_20 : PowerAt 1331076 1082085133 627787393 := doubleAt hp_19 1082085133 627787393 (by decide)
  have hp_21 : PowerAt 2662152 1335732393 471628979 := doubleAt hp_20 1335732393 471628979 (by decide)
  have hp_22 : PowerAt 5324304 467352548 298712634 := doubleAt hp_21 467352548 298712634 (by decide)
  have hp_23 : PowerAt 10648608 1213575077 1696036891 := doubleAt hp_22 1213575077 1696036891 (by decide)
  have hp_24 : PowerAt 21297216 703282845 1252359305 := doubleAt hp_23 703282845 1252359305 (by decide)
  have hp_25 : PowerAt 42594432 915513722 1840742526 := doubleAt hp_24 915513722 1840742526 (by decide)
  exact fibre 255056 hp_25 (by decide)
private theorem wFact_hi_16 : V2.ZK.Honest.Trial.Domain.factored 255059 = point 1870804773 1862491062 := by
  have hp_0 : PowerAt 1 2 1268011823 := seed
  have hp_1 : PowerAt 3 26 1840308169 := oddAt hp_0 26 1840308169 (by decide)
  have hp_2 : PowerAt 6 1351 1206744320 := doubleAt hp_1 1351 1206744320 (by decide)
  have hp_3 : PowerAt 12 3650401 742976494 := doubleAt hp_2 3650401 742976494 (by decide)
  have hp_4 : PowerAt 25 1639521757 1306493026 := oddAt hp_3 1639521757 1306493026 (by decide)
  have hp_5 : PowerAt 50 1661131656 1602607662 := doubleAt hp_4 1661131656 1602607662 (by decide)
  have hp_6 : PowerAt 101 1779769850 1133066291 := oddAt hp_5 1779769850 1133066291 (by decide)
  have hp_7 : PowerAt 202 1860360142 751729554 := doubleAt hp_6 1860360142 751729554 (by decide)
  have hp_8 : PowerAt 404 1264991587 1665650581 := doubleAt hp_7 1264991587 1665650581 (by decide)
  have hp_9 : PowerAt 808 1343024069 808079406 := doubleAt hp_8 1343024069 808079406 (by decide)
  have hp_10 : PowerAt 1617 981386017 570754735 := oddAt hp_9 981386017 570754735 (by decide)
  have hp_11 : PowerAt 3234 1877299519 1825981130 := doubleAt hp_10 1877299519 1825981130 (by decide)
  have hp_12 : PowerAt 6468 1889567358 258361365 := doubleAt hp_11 1889567358 258361365 (by decide)
  have hp_13 : PowerAt 12937 1732292321 661536843 := oddAt hp_12 1732292321 661536843 (by decide)
  have hp_14 : PowerAt 25875 1316266153 476833191 := oddAt hp_13 1316266153 476833191 (by decide)
  have hp_15 : PowerAt 51751 1903556640 1252484184 := oddAt hp_14 1903556640 1252484184 (by decide)
  have hp_16 : PowerAt 103503 777245380 2084070543 := oddAt hp_15 777245380 2084070543 (by decide)
  have hp_17 : PowerAt 207007 1691467892 1446821577 := oddAt hp_16 1691467892 1446821577 (by decide)
  have hp_18 : PowerAt 414014 2063503865 1497756148 := doubleAt hp_17 2063503865 1497756148 (by decide)
  have hp_19 : PowerAt 828028 252610944 1105691416 := doubleAt hp_18 252610944 1105691416 (by decide)
  have hp_20 : PowerAt 1656056 725570496 1744044789 := doubleAt hp_19 725570496 1744044789 (by decide)
  have hp_21 : PowerAt 3312112 1157986098 818158520 := doubleAt hp_20 1157986098 818158520 (by decide)
  have hp_22 : PowerAt 6624225 1672002577 610529291 := oddAt hp_21 1672002577 610529291 (by decide)
  have hp_23 : PowerAt 13248450 673297652 1727042060 := doubleAt hp_22 673297652 1727042060 (by decide)
  have hp_24 : PowerAt 26496900 1724531984 798742848 := doubleAt hp_23 1724531984 798742848 (by decide)
  have hp_25 : PowerAt 52993800 1155169639 470712708 := doubleAt hp_24 1155169639 470712708 (by decide)
  have hp_26 : PowerAt 105987600 1539748675 287724087 := doubleAt hp_25 1539748675 287724087 (by decide)
  have hp_27 : PowerAt 211975200 1508965823 1890823751 := doubleAt hp_26 1508965823 1890823751 (by decide)
  have hp_28 : PowerAt 423950400 497808944 337158898 := doubleAt hp_27 497808944 337158898 (by decide)
  have hp_29 : PowerAt 847900800 1870804773 1862491062 := doubleAt hp_28 1870804773 1862491062 (by decide)
  exact fibre 255059 hp_29 (by decide)
private theorem wFact_u_16 : V2.ZK.Honest.Trial.Domain.factored 255057 = point 1840742526 1231969925 := by
  have hp_0 : PowerAt 1 2 1268011823 := seed
  have hp_1 : PowerAt 2 7 777079998 := doubleAt hp_0 7 777079998 (by decide)
  have hp_2 : PowerAt 4 97 141701737 := doubleAt hp_1 97 141701737 (by decide)
  have hp_3 : PowerAt 8 18817 1720333214 := doubleAt hp_2 18817 1720333214 (by decide)
  have hp_4 : PowerAt 17 495401635 1386042346 := oddAt hp_3 495401635 1386042346 (by decide)
  have hp_5 : PowerAt 34 877671024 692632976 := doubleAt hp_4 877671024 692632976 (by decide)
  have hp_6 : PowerAt 69 878709433 901181160 := oddAt hp_5 878709433 901181160 (by decide)
  have hp_7 : PowerAt 138 289576174 117745875 := doubleAt hp_6 289576174 117745875 (by decide)
  have hp_8 : PowerAt 276 2136981225 76442191 := doubleAt hp_7 2136981225 76442191 (by decide)
  have hp_9 : PowerAt 552 1478094092 46019520 := doubleAt hp_8 1478094092 46019520 (by decide)
  have hp_10 : PowerAt 1105 919159082 2068905319 := oddAt hp_9 919159082 2068905319 (by decide)
  have hp_11 : PowerAt 2210 1744489627 1620021638 := doubleAt hp_10 1744489627 1620021638 (by decide)
  have hp_12 : PowerAt 4420 561374486 1751202812 := doubleAt hp_11 561374486 1751202812 (by decide)
  have hp_13 : PowerAt 8841 100328029 2094570278 := oddAt hp_12 100328029 2094570278 (by decide)
  have hp_14 : PowerAt 17683 2142492342 439973577 := oddAt hp_13 2142492342 439973577 (by decide)
  have hp_15 : PowerAt 35367 246720937 1101217932 := oddAt hp_14 246720937 1101217932 (by decide)
  have hp_16 : PowerAt 70735 207490678 152679813 := oddAt hp_15 207490678 152679813 (by decide)
  have hp_17 : PowerAt 141471 276836607 306773495 := oddAt hp_16 276836607 306773495 (by decide)
  have hp_18 : PowerAt 282942 1426216260 677212555 := doubleAt hp_17 1426216260 677212555 (by decide)
  have hp_19 : PowerAt 565884 601269938 1221866327 := doubleAt hp_18 601269938 1221866327 (by decide)
  have hp_20 : PowerAt 1131768 676871622 1105758284 := doubleAt hp_19 676871622 1105758284 (by decide)
  have hp_21 : PowerAt 2263536 1736356136 1651720728 := doubleAt hp_20 1736356136 1651720728 (by decide)
  have hp_22 : PowerAt 4527073 572235427 865039268 := oddAt hp_21 572235427 865039268 (by decide)
  have hp_23 : PowerAt 9054146 1535941641 1266559129 := doubleAt hp_22 1535941641 1266559129 (by decide)
  have hp_24 : PowerAt 18108292 1624965447 699306115 := doubleAt hp_23 1624965447 699306115 (by decide)
  have hp_25 : PowerAt 36216584 1904948387 992717210 := doubleAt hp_24 1904948387 992717210 (by decide)
  have hp_26 : PowerAt 72433168 2098855994 548820239 := doubleAt hp_25 2098855994 548820239 (by decide)
  have hp_27 : PowerAt 144866336 1410971067 2140926749 := doubleAt hp_26 1410971067 2140926749 (by decide)
  have hp_28 : PowerAt 289732672 1569944720 519446714 := doubleAt hp_27 1569944720 519446714 (by decide)
  have hp_29 : PowerAt 579465344 1840742526 1231969925 := doubleAt hp_28 1840742526 1231969925 (by decide)
  exact fibre 255057 hp_29 (by decide)
theorem wGeom_16 :
    fibrePt (withdrawalOrd ⟨16, by decide⟩) = ((1840742526 : M), (1231969925 : M)) ∧
    lineX (withdrawalOrd ⟨16, by decide⟩).1 = (1118070822 : M) ∧
    lineY (withdrawalOrd ⟨16, by decide⟩).1 = (154308331 : M) ∧
    lineZ (withdrawalOrd ⟨16, by decide⟩).1 = (729974892 : M) ∧
    zNode (withdrawalOrd ⟨16, by decide⟩).1 = (1515867307 : M) := by
  have hu : (Exchange.line (withdrawalOrd ⟨16, by decide⟩)).val = 255057 := by decide
  have hlo : (Exchange.line ((withdrawalOrd ⟨16, by decide⟩).1, 0)).val = 255056 := by decide
  have hhi : (Exchange.line ((withdrawalOrd ⟨16, by decide⟩).1, 3)).val = 255059 := by decide
  have hpt : fibrePt (withdrawalOrd ⟨16, by decide⟩) = ((1840742526 : M), (1231969925 : M)) :=
    fibrePt_of_factored _ (by rw [hu]; exact wFact_u_16)
  have hlx : lineX (withdrawalOrd ⟨16, by decide⟩).1 = (1118070822 : M) :=
    (lineX_of_factored _ (by rw [hlo]; exact wFact_lo_16)).trans (by decide)
  have hly : lineY (withdrawalOrd ⟨16, by decide⟩).1 = (154308331 : M) :=
    (lineY_of_factored _ (by rw [hhi]; exact wFact_hi_16)).trans (by decide)
  have hlz : lineZ (withdrawalOrd ⟨16, by decide⟩).1 = (729974892 : M) :=
    (lineZ_of_lineX _ hlx).trans (by decide)
  have hzn : zNode (withdrawalOrd ⟨16, by decide⟩).1 = (1515867307 : M) :=
    (zNode_of_lineZ _ hlz).trans (by decide)
  exact ⟨hpt, hlx, hly, hlz, hzn⟩

private theorem wGoodRow_16 :
    GoodRow (withdrawalOrd ⟨16, by decide⟩) (fun k => Run.hint wProof ⟨16, by decide⟩ k) := by
  have hu : (Exchange.line (withdrawalOrd ⟨16, by decide⟩)).val = 255057 := by decide
  have hlo : (Exchange.line ((withdrawalOrd ⟨16, by decide⟩).1, 0)).val = 255056 := by decide
  have hhi : (Exchange.line ((withdrawalOrd ⟨16, by decide⟩).1, 3)).val = 255059 := by decide
  have hw : (fun k => Run.hint wProof ⟨16, by decide⟩ k) = row 353695929 1508549468 1967591592 1399337941 847205628 := by
    funext k; fin_cases k
    · exact wHints_16.1
    · exact wHints_16.2.1
    · exact wHints_16.2.2.1
    · exact wHints_16.2.2.2.1
    · exact wHints_16.2.2.2.2
  rw [hw]
  refine verifyRow (withdrawalOrd ⟨16, by decide⟩) _ (by rw [hu]; exact wFact_u_16)
    (by rw [hlo]; exact wFact_lo_16) (by rw [hhi]; exact wFact_hi_16) ?_
  intro k; fin_cases k <;> exact ⟨by decide, by decide⟩

private theorem wFact_lo_17 : V2.ZK.Honest.Trial.Domain.factored 687164 = point 155625161 704840232 := by
  have hp_0 : PowerAt 1 2 1268011823 := seed
  have hp_1 : PowerAt 3 26 1840308169 := oddAt hp_0 26 1840308169 (by decide)
  have hp_2 : PowerAt 7 5042 1805511207 := oddAt hp_1 5042 1805511207 (by decide)
  have hp_3 : PowerAt 15 189750626 1346701334 := oddAt hp_2 189750626 1346701334 (by decide)
  have hp_4 : PowerAt 30 1662541195 209556625 := doubleAt hp_3 1662541195 209556625 (by decide)
  have hp_5 : PowerAt 60 1978400158 1658303135 := doubleAt hp_4 1978400158 1658303135 (by decide)
  have hp_6 : PowerAt 120 1743886464 1431800964 := doubleAt hp_5 1743886464 1431800964 (by decide)
  have hp_7 : PowerAt 240 545370846 562844461 := doubleAt hp_6 545370846 562844461 (by decide)
  have hp_8 : PowerAt 481 226370743 455167356 := oddAt hp_7 226370743 455167356 (by decide)
  have hp_9 : PowerAt 963 1610227466 1833946463 := oddAt hp_8 1610227466 1833946463 (by decide)
  have hp_10 : PowerAt 1927 2039778695 1647882944 := oddAt hp_9 2039778695 1647882944 (by decide)
  have hp_11 : PowerAt 3855 641042796 1087802477 := oddAt hp_10 641042796 1087802477 (by decide)
  have hp_12 : PowerAt 7711 857210299 529440792 := oddAt hp_11 857210299 529440792 (by decide)
  have hp_13 : PowerAt 15422 1391760017 1884212992 := doubleAt hp_12 1391760017 1884212992 (by decide)
  have hp_14 : PowerAt 30844 606718580 1190438112 := doubleAt hp_13 606718580 1190438112 (by decide)
  have hp_15 : PowerAt 61689 550660238 1541387631 := oddAt hp_14 550660238 1541387631 (by decide)
  have hp_16 : PowerAt 123378 2016180691 1221680638 := doubleAt hp_15 2016180691 1221680638 (by decide)
  have hp_17 : PowerAt 246757 555996746 574028238 := oddAt hp_16 555996746 574028238 (by decide)
  have hp_18 : PowerAt 493514 1348510676 762860678 := doubleAt hp_17 1348510676 762860678 (by decide)
  have hp_19 : PowerAt 987028 1956739742 1753855099 := doubleAt hp_18 1956739742 1753855099 (by decide)
  have hp_20 : PowerAt 1974057 553143362 1217608316 := oddAt hp_19 553143362 1217608316 (by decide)
  have hp_21 : PowerAt 3948114 1042977176 1279718954 := doubleAt hp_20 1042977176 1279718954 (by decide)
  have hp_22 : PowerAt 7896228 767404774 1593794672 := doubleAt hp_21 767404774 1593794672 (by decide)
  have hp_23 : PowerAt 15792456 1813346225 1748705507 := doubleAt hp_22 1813346225 1748705507 (by decide)
  have hp_24 : PowerAt 31584912 478710763 932921787 := doubleAt hp_23 478710763 932921787 (by decide)
  have hp_25 : PowerAt 63169824 1225437490 132534161 := doubleAt hp_24 1225437490 132534161 (by decide)
  have hp_26 : PowerAt 126339648 7913867 39164737 := doubleAt hp_25 7913867 39164737 (by decide)
  have hp_27 : PowerAt 252679296 155625161 704840232 := doubleAt hp_26 155625161 704840232 (by decide)
  exact fibre 687164 hp_27 (by decide)
private theorem wFact_hi_17 : V2.ZK.Honest.Trial.Domain.factored 687167 = point 766484668 730287286 := by
  have hp_0 : PowerAt 1 2 1268011823 := seed
  have hp_1 : PowerAt 3 26 1840308169 := oddAt hp_0 26 1840308169 (by decide)
  have hp_2 : PowerAt 7 5042 1805511207 := oddAt hp_1 5042 1805511207 (by decide)
  have hp_3 : PowerAt 15 189750626 1346701334 := oddAt hp_2 189750626 1346701334 (by decide)
  have hp_4 : PowerAt 31 1573085977 950501897 := oddAt hp_3 1573085977 950501897 (by decide)
  have hp_5 : PowerAt 63 620740300 969723880 := oddAt hp_4 620740300 969723880 (by decide)
  have hp_6 : PowerAt 126 647666107 883025679 := doubleAt hp_5 647666107 883025679 (by decide)
  have hp_7 : PowerAt 252 1105406260 2088944411 := doubleAt hp_6 1105406260 2088944411 (by decide)
  have hp_8 : PowerAt 504 1166538521 799975189 := doubleAt hp_7 1166538521 799975189 (by decide)
  have hp_9 : PowerAt 1008 1430834825 343589054 := doubleAt hp_8 1430834825 343589054 (by decide)
  have hp_10 : PowerAt 2017 169093355 1254280385 := oddAt hp_9 169093355 1254280385 (by decide)
  have hp_11 : PowerAt 4035 1740485168 244608381 := oddAt hp_10 1740485168 244608381 (by decide)
  have hp_12 : PowerAt 8071 705404628 1578218335 := oddAt hp_11 705404628 1578218335 (by decide)
  have hp_13 : PowerAt 16143 866555769 1315653210 := oddAt hp_12 866555769 1315653210 (by decide)
  have hp_14 : PowerAt 32287 1330028820 1383877532 := oddAt hp_13 1330028820 1383877532 (by decide)
  have hp_15 : PowerAt 64574 180813499 1107459394 := doubleAt hp_14 180813499 1107459394 (by decide)
  have hp_16 : PowerAt 129148 1195889543 1432852588 := doubleAt hp_15 1195889543 1432852588 (by decide)
  have hp_17 : PowerAt 258297 249324060 1734574246 := oddAt hp_16 249324060 1734574246 (by decide)
  have hp_18 : PowerAt 516594 786843630 697631996 := doubleAt hp_17 786843630 697631996 (by decide)
  have hp_19 : PowerAt 1033189 1201431073 1132629290 := oddAt hp_18 1201431073 1132629290 (by decide)
  have hp_20 : PowerAt 2066378 1741359193 2121684777 := doubleAt hp_19 1741359193 2121684777 (by decide)
  have hp_21 : PowerAt 4132756 1596679385 1507380900 := doubleAt hp_20 1596679385 1507380900 (by decide)
  have hp_22 : PowerAt 8265513 539383919 1959235895 := oddAt hp_21 539383919 1959235895 (by decide)
  have hp_23 : PowerAt 16531026 1327984553 266567209 := doubleAt hp_22 1327984553 266567209 (by decide)
  have hp_24 : PowerAt 33062052 1783197463 334019126 := doubleAt hp_23 1783197463 334019126 (by decide)
  have hp_25 : PowerAt 66124104 1596554336 1898485280 := doubleAt hp_24 1596554336 1898485280 (by decide)
  have hp_26 : PowerAt 132248208 869895201 778121409 := doubleAt hp_25 869895201 778121409 (by decide)
  have hp_27 : PowerAt 264496416 793629521 1965474737 := doubleAt hp_26 793629521 1965474737 (by decide)
  have hp_28 : PowerAt 528992832 961014851 372148524 := doubleAt hp_27 961014851 372148524 (by decide)
  have hp_29 : PowerAt 1057985664 766484668 730287286 := doubleAt hp_28 766484668 730287286 (by decide)
  exact fibre 687167 hp_29 (by decide)
theorem wGeom_17 :
    fibrePt (withdrawalOrd ⟨17, by decide⟩) = ((155625161 : M), (704840232 : M)) ∧
    lineX (withdrawalOrd ⟨17, by decide⟩).1 = (176341128 : M) ∧
    lineY (withdrawalOrd ⟨17, by decide⟩).1 = (478408732 : M) ∧
    lineZ (withdrawalOrd ⟨17, by decide⟩).1 = (2006087625 : M) ∧
    zNode (withdrawalOrd ⟨17, by decide⟩).1 = (1309078601 : M) := by
  have hu : (Exchange.line (withdrawalOrd ⟨17, by decide⟩)).val = 687164 := by decide
  have hlo : (Exchange.line ((withdrawalOrd ⟨17, by decide⟩).1, 0)).val = 687164 := by decide
  have hhi : (Exchange.line ((withdrawalOrd ⟨17, by decide⟩).1, 3)).val = 687167 := by decide
  have hpt : fibrePt (withdrawalOrd ⟨17, by decide⟩) = ((155625161 : M), (704840232 : M)) :=
    fibrePt_of_factored _ (by rw [hu]; exact wFact_lo_17)
  have hlx : lineX (withdrawalOrd ⟨17, by decide⟩).1 = (176341128 : M) :=
    (lineX_of_factored _ (by rw [hlo]; exact wFact_lo_17)).trans (by decide)
  have hly : lineY (withdrawalOrd ⟨17, by decide⟩).1 = (478408732 : M) :=
    (lineY_of_factored _ (by rw [hhi]; exact wFact_hi_17)).trans (by decide)
  have hlz : lineZ (withdrawalOrd ⟨17, by decide⟩).1 = (2006087625 : M) :=
    (lineZ_of_lineX _ hlx).trans (by decide)
  have hzn : zNode (withdrawalOrd ⟨17, by decide⟩).1 = (1309078601 : M) :=
    (zNode_of_lineZ _ hlz).trans (by decide)
  exact ⟨hpt, hlx, hly, hlz, hzn⟩

private theorem wGoodRow_17 :
    GoodRow (withdrawalOrd ⟨17, by decide⟩) (fun k => Run.hint wProof ⟨17, by decide⟩ k) := by
  have hu : (Exchange.line (withdrawalOrd ⟨17, by decide⟩)).val = 687164 := by decide
  have hlo : (Exchange.line ((withdrawalOrd ⟨17, by decide⟩).1, 0)).val = 687164 := by decide
  have hhi : (Exchange.line ((withdrawalOrd ⟨17, by decide⟩).1, 3)).val = 687167 := by decide
  have hw : (fun k => Run.hint wProof ⟨17, by decide⟩ k) = row 2018100475 1689509130 1072719224 1006041909 163585281 := by
    funext k; fin_cases k
    · exact wHints_17.1
    · exact wHints_17.2.1
    · exact wHints_17.2.2.1
    · exact wHints_17.2.2.2.1
    · exact wHints_17.2.2.2.2
  rw [hw]
  refine verifyRow (withdrawalOrd ⟨17, by decide⟩) _ (by rw [hu]; exact wFact_lo_17)
    (by rw [hlo]; exact wFact_lo_17) (by rw [hhi]; exact wFact_hi_17) ?_
  intro k; fin_cases k <;> exact ⟨by decide, by decide⟩

private theorem wFact_lo_18 : V2.ZK.Honest.Trial.Domain.factored 1690000 = point 899107916 316563013 := by
  have hp_0 : PowerAt 1 2 1268011823 := seed
  have hp_1 : PowerAt 2 7 777079998 := doubleAt hp_0 7 777079998 (by decide)
  have hp_2 : PowerAt 4 97 141701737 := doubleAt hp_1 97 141701737 (by decide)
  have hp_3 : PowerAt 9 70226 780854355 := oddAt hp_2 70226 780854355 (by decide)
  have hp_4 : PowerAt 19 303421323 878022334 := oddAt hp_3 303421323 878022334 (by decide)
  have hp_5 : PowerAt 38 1101912995 1017254605 := doubleAt hp_4 1101912995 1017254605 (by decide)
  have hp_6 : PowerAt 76 2095288830 1138360406 := doubleAt hp_5 2095288830 1138360406 (by decide)
  have hp_7 : PowerAt 153 1201477885 724709579 := oddAt hp_6 1201477885 724709579 (by decide)
  have hp_8 : PowerAt 306 1302783265 1840133980 := doubleAt hp_7 1302783265 1840133980 (by decide)
  have hp_9 : PowerAt 612 2046256912 509115615 := doubleAt hp_8 2046256912 509115615 (by decide)
  have hp_10 : PowerAt 1225 1254670803 759462063 := oddAt hp_9 1254670803 759462063 (by decide)
  have hp_11 : PowerAt 2451 801943413 583022733 := oddAt hp_10 801943413 583022733 (by decide)
  have hp_12 : PowerAt 4903 1719456873 332978952 := oddAt hp_11 1719456873 332978952 (by decide)
  have hp_13 : PowerAt 9806 1745551018 573652908 := doubleAt hp_12 1745551018 573652908 (by decide)
  have hp_14 : PowerAt 19612 777998164 348637096 := doubleAt hp_13 777998164 348637096 (by decide)
  have hp_15 : PowerAt 39225 496875390 409813672 := oddAt hp_14 496875390 409813672 (by decide)
  have hp_16 : PowerAt 78451 2144201491 1305987586 := oddAt hp_15 2144201491 1305987586 (by decide)
  have hp_17 : PowerAt 156902 1540069967 1502499399 := doubleAt hp_16 1540069967 1502499399 (by decide)
  have hp_18 : PowerAt 313805 716193035 122420412 := oddAt hp_17 716193035 122420412 (by decide)
  have hp_19 : PowerAt 627610 1339404895 240600560 := doubleAt hp_18 1339404895 240600560 (by decide)
  have hp_20 : PowerAt 1255220 1146280037 357254369 := doubleAt hp_19 1146280037 357254369 (by decide)
  have hp_21 : PowerAt 2510440 1210951365 276796201 := doubleAt hp_20 1210951365 276796201 (by decide)
  have hp_22 : PowerAt 5020880 221445885 909570905 := doubleAt hp_21 221445885 909570905 (by decide)
  have hp_23 : PowerAt 10041760 408349770 1467217478 := doubleAt hp_22 408349770 1467217478 (by decide)
  have hp_24 : PowerAt 20083520 14856717 358986630 := doubleAt hp_23 14856717 358986630 (by decide)
  have hp_25 : PowerAt 40167040 899107916 316563013 := doubleAt hp_24 899107916 316563013 (by decide)
  exact fibre 1690000 hp_25 (by decide)
private theorem wFact_hi_18 : V2.ZK.Honest.Trial.Domain.factored 1690003 = point 150756679 716650378 := by
  have hp_0 : PowerAt 1 2 1268011823 := seed
  have hp_1 : PowerAt 3 26 1840308169 := oddAt hp_0 26 1840308169 (by decide)
  have hp_2 : PowerAt 6 1351 1206744320 := doubleAt hp_1 1351 1206744320 (by decide)
  have hp_3 : PowerAt 12 3650401 742976494 := doubleAt hp_2 3650401 742976494 (by decide)
  have hp_4 : PowerAt 25 1639521757 1306493026 := oddAt hp_3 1639521757 1306493026 (by decide)
  have hp_5 : PowerAt 50 1661131656 1602607662 := doubleAt hp_4 1661131656 1602607662 (by decide)
  have hp_6 : PowerAt 100 1307625421 302110264 := doubleAt hp_5 1307625421 302110264 (by decide)
  have hp_7 : PowerAt 201 1520147888 325985670 := oddAt hp_6 1520147888 325985670 (by decide)
  have hp_8 : PowerAt 403 2097939792 505543119 := oddAt hp_7 2097939792 505543119 (by decide)
  have hp_9 : PowerAt 806 864774403 1967537191 := doubleAt hp_8 864774403 1967537191 (by decide)
  have hp_10 : PowerAt 1612 1982745370 399168465 := doubleAt hp_9 1982745370 399168465 (by decide)
  have hp_11 : PowerAt 3225 1507134623 1707293311 := oddAt hp_10 1507134623 1707293311 (by decide)
  have hp_12 : PowerAt 6450 478275028 1781190891 := doubleAt hp_11 478275028 1781190891 (by decide)
  have hp_13 : PowerAt 12900 682401758 349088301 := doubleAt hp_12 682401758 349088301 (by decide)
  have hp_14 : PowerAt 25801 854452509 2060351985 := oddAt hp_13 854452509 2060351985 (by decide)
  have hp_15 : PowerAt 51603 2113060179 780173117 := oddAt hp_14 2113060179 780173117 (by decide)
  have hp_16 : PowerAt 103207 1282129747 2021315212 := oddAt hp_15 1282129747 2021315212 (by decide)
  have hp_17 : PowerAt 206414 1744733596 381034066 := doubleAt hp_16 1744733596 381034066 (by decide)
  have hp_18 : PowerAt 412828 127017060 890606318 := doubleAt hp_17 127017060 890606318 (by decide)
  have hp_19 : PowerAt 825657 839851481 73811639 := oddAt hp_18 839851481 73811639 (by decide)
  have hp_20 : PowerAt 1651315 1446004466 8058796 := oddAt hp_19 1446004466 8058796 (by decide)
  have hp_21 : PowerAt 3302630 14965917 420735681 := doubleAt hp_20 14965917 420735681 (by decide)
  have hp_22 : PowerAt 6605261 1644369645 1377225111 := oddAt hp_21 1644369645 1377225111 (by decide)
  have hp_23 : PowerAt 13210522 357606702 1008210111 := doubleAt hp_22 357606702 1008210111 (by decide)
  have hp_24 : PowerAt 26421044 1841429131 2141182288 := doubleAt hp_23 1841429131 2141182288 (by decide)
  have hp_25 : PowerAt 52842088 1842255946 1904561318 := doubleAt hp_24 1842255946 1904561318 (by decide)
  have hp_26 : PowerAt 105684176 667303018 1711466930 := doubleAt hp_25 667303018 1711466930 (by decide)
  have hp_27 : PowerAt 211368352 892057454 1387443999 := doubleAt hp_26 892057454 1387443999 (by decide)
  have hp_28 : PowerAt 422736704 150039602 847392098 := doubleAt hp_27 150039602 847392098 (by decide)
  have hp_29 : PowerAt 845473408 150756679 716650378 := doubleAt hp_28 150756679 716650378 (by decide)
  exact fibre 1690003 hp_29 (by decide)
private theorem wFact_u_18 : V2.ZK.Honest.Trial.Domain.factored 1690002 = point 1430833269 150756679 := by
  have hp_0 : PowerAt 1 2 1268011823 := seed
  have hp_1 : PowerAt 2 7 777079998 := doubleAt hp_0 7 777079998 (by decide)
  have hp_2 : PowerAt 4 97 141701737 := doubleAt hp_1 97 141701737 (by decide)
  have hp_3 : PowerAt 9 70226 780854355 := oddAt hp_2 70226 780854355 (by decide)
  have hp_4 : PowerAt 18 1273447563 566016170 := doubleAt hp_3 1273447563 566016170 (by decide)
  have hp_5 : PowerAt 36 1215140682 1809443407 := doubleAt hp_4 1215140682 1809443407 (by decide)
  have hp_6 : PowerAt 73 1859610645 698599623 := oddAt hp_5 1859610645 698599623 (by decide)
  have hp_7 : PowerAt 147 1871749785 872210914 := oddAt hp_6 1871749785 872210914 (by decide)
  have hp_8 : PowerAt 294 1162279362 654843129 := doubleAt hp_7 1162279362 654843129 (by decide)
  have hp_9 : PowerAt 588 109266760 756306898 := doubleAt hp_8 109266760 756306898 (by decide)
  have hp_10 : PowerAt 1177 959677656 1498346244 := oddAt hp_9 959677656 1498346244 (by decide)
  have hp_11 : PowerAt 2354 2032065176 188771194 := doubleAt hp_10 2032065176 188771194 (by decide)
  have hp_12 : PowerAt 4708 835137007 762224819 := doubleAt hp_11 835137007 762224819 (by decide)
  have hp_13 : PowerAt 9417 1738133764 773224094 := oddAt hp_12 1738133764 773224094 (by decide)
  have hp_14 : PowerAt 18835 855744229 1704299164 := oddAt hp_13 855744229 1704299164 (by decide)
  have hp_15 : PowerAt 37671 2058473839 956140355 := oddAt hp_14 2058473839 956140355 (by decide)
  have hp_16 : PowerAt 75342 283162823 1160368966 := doubleAt hp_15 283162823 1160368966 (by decide)
  have hp_17 : PowerAt 150684 129025748 863528376 := doubleAt hp_16 129025748 863528376 (by decide)
  have hp_18 : PowerAt 301369 1946466642 1499897903 := oddAt hp_17 1946466642 1499897903 (by decide)
  have hp_19 : PowerAt 602739 1160085944 1601723753 := oddAt hp_18 1160085944 1601723753 (by decide)
  have hp_20 : PowerAt 1205478 747298351 212455613 := doubleAt hp_19 747298351 212455613 (by decide)
  have hp_21 : PowerAt 2410957 1124525884 389784842 := oddAt hp_20 1124525884 389784842 (by decide)
  have hp_22 : PowerAt 4821914 1703747843 412769023 := doubleAt hp_21 1703747843 412769023 (by decide)
  have hp_23 : PowerAt 9643828 541209465 2030286933 := doubleAt hp_22 541209465 2030286933 (by decide)
  have hp_24 : PowerAt 19287656 968709716 1774790574 := doubleAt hp_23 968709716 1774790574 (by decide)
  have hp_25 : PowerAt 38575312 778078471 84348482 := doubleAt hp_24 778078471 84348482 (by decide)
  have hp_26 : PowerAt 77150624 1187795703 1086985012 := doubleAt hp_25 1187795703 1086985012 (by decide)
  have hp_27 : PowerAt 154301248 526898799 1288321907 := doubleAt hp_26 526898799 1288321907 (by decide)
  have hp_28 : PowerAt 308602496 1430833269 150756679 := doubleAt hp_27 1430833269 150756679 (by decide)
  exact fibre 1690002 hp_28 (by decide)
theorem wGeom_18 :
    fibrePt (withdrawalOrd ⟨18, by decide⟩) = ((1430833269 : M), (150756679 : M)) ∧
    lineX (withdrawalOrd ⟨18, by decide⟩).1 = (1303013673 : M) ∧
    lineY (withdrawalOrd ⟨18, by decide⟩).1 = (1825328593 : M) ∧
    lineZ (withdrawalOrd ⟨18, by decide⟩).1 = (1569530859 : M) ∧
    zNode (withdrawalOrd ⟨18, by decide⟩).1 = (814717719 : M) := by
  have hu : (Exchange.line (withdrawalOrd ⟨18, by decide⟩)).val = 1690002 := by decide
  have hlo : (Exchange.line ((withdrawalOrd ⟨18, by decide⟩).1, 0)).val = 1690000 := by decide
  have hhi : (Exchange.line ((withdrawalOrd ⟨18, by decide⟩).1, 3)).val = 1690003 := by decide
  have hpt : fibrePt (withdrawalOrd ⟨18, by decide⟩) = ((1430833269 : M), (150756679 : M)) :=
    fibrePt_of_factored _ (by rw [hu]; exact wFact_u_18)
  have hlx : lineX (withdrawalOrd ⟨18, by decide⟩).1 = (1303013673 : M) :=
    (lineX_of_factored _ (by rw [hlo]; exact wFact_lo_18)).trans (by decide)
  have hly : lineY (withdrawalOrd ⟨18, by decide⟩).1 = (1825328593 : M) :=
    (lineY_of_factored _ (by rw [hhi]; exact wFact_hi_18)).trans (by decide)
  have hlz : lineZ (withdrawalOrd ⟨18, by decide⟩).1 = (1569530859 : M) :=
    (lineZ_of_lineX _ hlx).trans (by decide)
  have hzn : zNode (withdrawalOrd ⟨18, by decide⟩).1 = (814717719 : M) :=
    (zNode_of_lineZ _ hlz).trans (by decide)
  exact ⟨hpt, hlx, hly, hlz, hzn⟩

private theorem wGoodRow_18 :
    GoodRow (withdrawalOrd ⟨18, by decide⟩) (fun k => Run.hint wProof ⟨18, by decide⟩ k) := by
  have hu : (Exchange.line (withdrawalOrd ⟨18, by decide⟩)).val = 1690002 := by decide
  have hlo : (Exchange.line ((withdrawalOrd ⟨18, by decide⟩).1, 0)).val = 1690000 := by decide
  have hhi : (Exchange.line ((withdrawalOrd ⟨18, by decide⟩).1, 3)).val = 1690003 := by decide
  have hw : (fun k => Run.hint wProof ⟨18, by decide⟩ k) = row 1909308832 602973032 2136797452 1881533372 1256937904 := by
    funext k; fin_cases k
    · exact wHints_18.1
    · exact wHints_18.2.1
    · exact wHints_18.2.2.1
    · exact wHints_18.2.2.2.1
    · exact wHints_18.2.2.2.2
  rw [hw]
  refine verifyRow (withdrawalOrd ⟨18, by decide⟩) _ (by rw [hu]; exact wFact_u_18)
    (by rw [hlo]; exact wFact_lo_18) (by rw [hhi]; exact wFact_hi_18) ?_
  intro k; fin_cases k <;> exact ⟨by decide, by decide⟩

private theorem wFact_lo_19 : V2.ZK.Honest.Trial.Domain.factored 1428704 = point 843183206 986932089 := by
  have hp_0 : PowerAt 1 2 1268011823 := seed
  have hp_1 : PowerAt 3 26 1840308169 := oddAt hp_0 26 1840308169 (by decide)
  have hp_2 : PowerAt 7 5042 1805511207 := oddAt hp_1 5042 1805511207 (by decide)
  have hp_3 : PowerAt 14 50843527 408652122 := doubleAt hp_2 50843527 408652122 (by decide)
  have hp_4 : PowerAt 28 1465904841 1488825434 := doubleAt hp_3 1465904841 1488825434 (by decide)
  have hp_5 : PowerAt 57 1324336507 1510176907 := oddAt hp_4 1324336507 1510176907 (by decide)
  have hp_6 : PowerAt 115 1772811593 1752614228 := oddAt hp_5 1772811593 1752614228 (by decide)
  have hp_7 : PowerAt 230 1382570788 293157249 := doubleAt hp_6 1382570788 293157249 (by decide)
  have hp_8 : PowerAt 460 1702972884 206156245 := doubleAt hp_7 1702972884 206156245 (by decide)
  have hp_9 : PowerAt 921 1187406518 1968150212 := oddAt hp_8 1187406518 1968150212 (by decide)
  have hp_10 : PowerAt 1843 1277337313 632610773 := oddAt hp_9 1277337313 632610773 (by decide)
  have hp_11 : PowerAt 3687 1485077297 281256422 := oddAt hp_10 1485077297 281256422 (by decide)
  have hp_12 : PowerAt 7374 1712169925 349614187 := doubleAt hp_11 1712169925 349614187 (by decide)
  have hp_13 : PowerAt 14749 33033326 2101344555 := oddAt hp_12 33033326 2101344555 (by decide)
  have hp_14 : PowerAt 29498 1669627978 1065392401 := doubleAt hp_13 1669627978 1065392401 (by decide)
  have hp_15 : PowerAt 58997 445467441 1644269927 := oddAt hp_14 445467441 1644269927 (by decide)
  have hp_16 : PowerAt 117994 1193509832 803931417 := doubleAt hp_15 1193509832 803931417 (by decide)
  have hp_17 : PowerAt 235989 262531763 426257319 := oddAt hp_16 262531763 426257319 (by decide)
  have hp_18 : PowerAt 471978 1000793718 1425448833 := doubleAt hp_17 1000793718 1425448833 (by decide)
  have hp_19 : PowerAt 943956 1620699375 443794328 := doubleAt hp_18 1620699375 443794328 (by decide)
  have hp_20 : PowerAt 1887912 353323824 709359674 := doubleAt hp_19 353323824 709359674 (by decide)
  have hp_21 : PowerAt 3775824 307781374 790940093 := doubleAt hp_20 307781374 790940093 (by decide)
  have hp_22 : PowerAt 7551648 1493251963 1687851095 := doubleAt hp_21 1493251963 1687851095 (by decide)
  have hp_23 : PowerAt 15103296 2109705349 1092808692 := doubleAt hp_22 2109705349 1092808692 (by decide)
  have hp_24 : PowerAt 30206592 843183206 986932089 := doubleAt hp_23 843183206 986932089 (by decide)
  exact fibre 1428704 hp_24 (by decide)
private theorem wFact_hi_19 : V2.ZK.Honest.Trial.Domain.factored 1428707 = point 931760273 1410339562 := by
  have hp_0 : PowerAt 1 2 1268011823 := seed
  have hp_1 : PowerAt 3 26 1840308169 := oddAt hp_0 26 1840308169 (by decide)
  have hp_2 : PowerAt 6 1351 1206744320 := doubleAt hp_1 1351 1206744320 (by decide)
  have hp_3 : PowerAt 12 3650401 742976494 := doubleAt hp_2 3650401 742976494 (by decide)
  have hp_4 : PowerAt 24 582862331 1771841829 := doubleAt hp_3 582862331 1771841829 (by decide)
  have hp_5 : PowerAt 49 173329971 658630173 := oddAt hp_4 173329971 658630173 (by decide)
  have hp_6 : PowerAt 99 1303248187 75374765 := oddAt hp_5 1303248187 75374765 (by decide)
  have hp_7 : PowerAt 199 328392223 1882866834 := oddAt hp_6 328392223 1882866834 (by decide)
  have hp_8 : PowerAt 398 1915229291 1105504804 := doubleAt hp_7 1915229291 1105504804 (by decide)
  have hp_9 : PowerAt 796 700492617 8678681 := doubleAt hp_8 700492617 8678681 (by decide)
  have hp_10 : PowerAt 1593 372292268 210708548 := oddAt hp_9 372292268 210708548 (by decide)
  have hp_11 : PowerAt 3187 956524005 1941527032 := oddAt hp_10 956524005 1941527032 (by decide)
  have hp_12 : PowerAt 6374 1050872671 1031790272 := doubleAt hp_11 1050872671 1031790272 (by decide)
  have hp_13 : PowerAt 12748 1011097575 113008355 := doubleAt hp_12 1011097575 113008355 (by decide)
  have hp_14 : PowerAt 25497 255397357 1995323859 := oddAt hp_13 255397357 1995323859 (by decide)
  have hp_15 : PowerAt 50995 204672835 1639741246 := oddAt hp_14 204672835 1639741246 (by decide)
  have hp_16 : PowerAt 101991 1239772228 588250306 := oddAt hp_15 1239772228 588250306 (by decide)
  have hp_17 : PowerAt 203982 607484294 491906018 := doubleAt hp_16 607484294 491906018 (by decide)
  have hp_18 : PowerAt 407965 756942674 1008716115 := oddAt hp_17 756942674 1008716115 (by decide)
  have hp_19 : PowerAt 815930 917075177 1228280449 := doubleAt hp_18 917075177 1228280449 (by decide)
  have hp_20 : PowerAt 1631861 1271887250 1001795941 := oddAt hp_19 1271887250 1001795941 (by decide)
  have hp_21 : PowerAt 3263722 570583699 2064103951 := doubleAt hp_20 570583699 2064103951 (by decide)
  have hp_22 : PowerAt 6527445 1283594409 1093240551 := oddAt hp_21 1283594409 1093240551 (by decide)
  have hp_23 : PowerAt 13054890 662585895 1252078246 := doubleAt hp_22 662585895 1252078246 (by decide)
  have hp_24 : PowerAt 26109780 995564949 2024831984 := doubleAt hp_23 995564949 2024831984 (by decide)
  have hp_25 : PowerAt 52219560 1348945552 1183555411 := doubleAt hp_24 1348945552 1183555411 (by decide)
  have hp_26 : PowerAt 104439120 464058639 631176964 := doubleAt hp_25 464058639 631176964 (by decide)
  have hp_27 : PowerAt 208878240 200322565 1379537362 := doubleAt hp_26 200322565 1379537362 (by decide)
  have hp_28 : PowerAt 417756480 1569709341 731209371 := doubleAt hp_27 1569709341 731209371 (by decide)
  have hp_29 : PowerAt 835512960 931760273 1410339562 := doubleAt hp_28 931760273 1410339562 (by decide)
  exact fibre 1428707 hp_29 (by decide)
private theorem wFact_u_19 : V2.ZK.Honest.Trial.Domain.factored 1428706 = point 737144085 931760273 := by
  have hp_0 : PowerAt 1 2 1268011823 := seed
  have hp_1 : PowerAt 2 7 777079998 := doubleAt hp_0 7 777079998 (by decide)
  have hp_2 : PowerAt 4 97 141701737 := doubleAt hp_1 97 141701737 (by decide)
  have hp_3 : PowerAt 8 18817 1720333214 := doubleAt hp_2 18817 1720333214 (by decide)
  have hp_4 : PowerAt 17 495401635 1386042346 := oddAt hp_3 495401635 1386042346 (by decide)
  have hp_5 : PowerAt 35 1596944750 88648184 := oddAt hp_4 1596944750 88648184 (by decide)
  have hp_6 : PowerAt 71 1729511182 267661745 := oddAt hp_5 1729511182 267661745 (by decide)
  have hp_7 : PowerAt 142 2045471800 21567742 := doubleAt hp_6 2045471800 21567742 (by decide)
  have hp_8 : PowerAt 284 23079860 1037577460 := doubleAt hp_7 23079860 1037577460 (by decide)
  have hp_9 : PowerAt 569 2125845581 1115481912 := oddAt hp_8 2125845581 1115481912 (by decide)
  have hp_10 : PowerAt 1139 770257390 424634383 := oddAt hp_9 770257390 424634383 (by decide)
  have hp_11 : PowerAt 2278 1390490221 955336676 := doubleAt hp_10 1390490221 955336676 (by decide)
  have hp_12 : PowerAt 4556 1852157551 1980877154 := doubleAt hp_11 1852157551 1980877154 (by decide)
  have hp_13 : PowerAt 9113 244495679 1072875501 := oddAt hp_12 244495679 1072875501 (by decide)
  have hp_14 : PowerAt 18227 224056893 2066777441 := oddAt hp_13 224056893 2066777441 (by decide)
  have hp_15 : PowerAt 36455 1901608730 735199279 := oddAt hp_14 1901608730 735199279 (by decide)
  have hp_16 : PowerAt 72910 328709578 1312280876 := doubleAt hp_15 328709578 1312280876 (by decide)
  have hp_17 : PowerAt 145821 1265735143 941775105 := oddAt hp_16 1265735143 941775105 (by decide)
  have hp_18 : PowerAt 291642 1750625741 883272251 := doubleAt hp_17 1750625741 883272251 (by decide)
  have hp_19 : PowerAt 583285 1120043784 578152290 := oddAt hp_18 1120043784 578152290 (by decide)
  have hp_20 : PowerAt 1166570 1007017451 782701744 := doubleAt hp_19 1007017451 782701744 (by decide)
  have hp_21 : PowerAt 2333141 435748429 512636193 := oddAt hp_20 435748429 512636193 (by decide)
  have hp_22 : PowerAt 4666282 35919284 22011666 := doubleAt hp_21 35919284 22011666 (by decide)
  have hp_23 : PowerAt 9332564 1493197522 2013651367 := doubleAt hp_22 1493197522 2013651367 (by decide)
  have hp_24 : PowerAt 18665128 1343224672 793966876 := doubleAt hp_23 1343224672 793966876 (by decide)
  have hp_25 : PowerAt 37330256 1012056173 523453878 := doubleAt hp_24 1012056173 523453878 (by decide)
  have hp_26 : PowerAt 74660512 365621405 272287191 := doubleAt hp_25 365621405 272287191 (by decide)
  have hp_27 : PowerAt 149321024 1061237242 500992293 := doubleAt hp_26 1061237242 500992293 (by decide)
  have hp_28 : PowerAt 298642048 737144085 931760273 := doubleAt hp_27 737144085 931760273 (by decide)
  exact fibre 1428706 hp_28 (by decide)
theorem wGeom_19 :
    fibrePt (withdrawalOrd ⟨19, by decide⟩) = ((737144085 : M), (931760273 : M)) ∧
    lineX (withdrawalOrd ⟨19, by decide⟩).1 = (1639219998 : M) ∧
    lineY (withdrawalOrd ⟨19, by decide⟩).1 = (877285000 : M) ∧
    lineZ (withdrawalOrd ⟨19, by decide⟩).1 = (1473812893 : M) ∧
    zNode (withdrawalOrd ⟨19, by decide⟩).1 = (248369987 : M) := by
  have hu : (Exchange.line (withdrawalOrd ⟨19, by decide⟩)).val = 1428706 := by decide
  have hlo : (Exchange.line ((withdrawalOrd ⟨19, by decide⟩).1, 0)).val = 1428704 := by decide
  have hhi : (Exchange.line ((withdrawalOrd ⟨19, by decide⟩).1, 3)).val = 1428707 := by decide
  have hpt : fibrePt (withdrawalOrd ⟨19, by decide⟩) = ((737144085 : M), (931760273 : M)) :=
    fibrePt_of_factored _ (by rw [hu]; exact wFact_u_19)
  have hlx : lineX (withdrawalOrd ⟨19, by decide⟩).1 = (1639219998 : M) :=
    (lineX_of_factored _ (by rw [hlo]; exact wFact_lo_19)).trans (by decide)
  have hly : lineY (withdrawalOrd ⟨19, by decide⟩).1 = (877285000 : M) :=
    (lineY_of_factored _ (by rw [hhi]; exact wFact_hi_19)).trans (by decide)
  have hlz : lineZ (withdrawalOrd ⟨19, by decide⟩).1 = (1473812893 : M) :=
    (lineZ_of_lineX _ hlx).trans (by decide)
  have hzn : zNode (withdrawalOrd ⟨19, by decide⟩).1 = (248369987 : M) :=
    (zNode_of_lineZ _ hlz).trans (by decide)
  exact ⟨hpt, hlx, hly, hlz, hzn⟩

private theorem wGoodRow_19 :
    GoodRow (withdrawalOrd ⟨19, by decide⟩) (fun k => Run.hint wProof ⟨19, by decide⟩ k) := by
  have hu : (Exchange.line (withdrawalOrd ⟨19, by decide⟩)).val = 1428706 := by decide
  have hlo : (Exchange.line ((withdrawalOrd ⟨19, by decide⟩).1, 0)).val = 1428704 := by decide
  have hhi : (Exchange.line ((withdrawalOrd ⟨19, by decide⟩).1, 3)).val = 1428707 := by decide
  have hw : (fun k => Run.hint wProof ⟨19, by decide⟩ k) = row 1558168364 1064486112 1066602662 1673805271 1694881948 := by
    funext k; fin_cases k
    · exact wHints_19.1
    · exact wHints_19.2.1
    · exact wHints_19.2.2.1
    · exact wHints_19.2.2.2.1
    · exact wHints_19.2.2.2.2
  rw [hw]
  refine verifyRow (withdrawalOrd ⟨19, by decide⟩) _ (by rw [hu]; exact wFact_u_19)
    (by rw [hlo]; exact wFact_lo_19) (by rw [hhi]; exact wFact_hi_19) ?_
  intro k; fin_cases k <;> exact ⟨by decide, by decide⟩

private theorem wFact_lo_20 : V2.ZK.Honest.Trial.Domain.factored 588224 = point 1239270221 1419464772 := by
  have hp_0 : PowerAt 1 2 1268011823 := seed
  have hp_1 : PowerAt 3 26 1840308169 := oddAt hp_0 26 1840308169 (by decide)
  have hp_2 : PowerAt 7 5042 1805511207 := oddAt hp_1 5042 1805511207 (by decide)
  have hp_3 : PowerAt 14 50843527 408652122 := doubleAt hp_2 50843527 408652122 (by decide)
  have hp_4 : PowerAt 28 1465904841 1488825434 := doubleAt hp_3 1465904841 1488825434 (by decide)
  have hp_5 : PowerAt 57 1324336507 1510176907 := oddAt hp_4 1324336507 1510176907 (by decide)
  have hp_6 : PowerAt 115 1772811593 1752614228 := oddAt hp_5 1772811593 1752614228 (by decide)
  have hp_7 : PowerAt 231 235212131 119569981 := oddAt hp_6 235212131 119569981 (by decide)
  have hp_8 : PowerAt 463 2036662303 831141537 := oddAt hp_7 2036662303 831141537 (by decide)
  have hp_9 : PowerAt 927 1873516331 1181036023 := oddAt hp_8 1873516331 1181036023 (by decide)
  have hp_10 : PowerAt 1854 1883538140 386206544 := doubleAt hp_9 1883538140 386206544 (by decide)
  have hp_11 : PowerAt 3708 1417178489 1527392697 := doubleAt hp_10 1417178489 1527392697 (by decide)
  have hp_12 : PowerAt 7416 1610451034 884711533 := doubleAt hp_11 1610451034 884711533 (by decide)
  have hp_13 : PowerAt 14833 1955257101 778104302 := oddAt hp_12 1955257101 778104302 (by decide)
  have hp_14 : PowerAt 29666 790561957 368684330 := doubleAt hp_13 790561957 368684330 (by decide)
  have hp_15 : PowerAt 59332 248038028 228362711 := doubleAt hp_14 248038028 228362711 (by decide)
  have hp_16 : PowerAt 118665 1472578743 687197368 := oddAt hp_15 1472578743 687197368 (by decide)
  have hp_17 : PowerAt 237330 1845331860 1279337434 := doubleAt hp_16 1845331860 1279337434 (by decide)
  have hp_18 : PowerAt 474660 1370643781 1662149675 := doubleAt hp_17 1370643781 1662149675 (by decide)
  have hp_19 : PowerAt 949320 1747441247 1156882301 := doubleAt hp_18 1747441247 1156882301 (by decide)
  have hp_20 : PowerAt 1898640 309035011 1082247675 := doubleAt hp_19 309035011 1082247675 (by decide)
  have hp_21 : PowerAt 3797280 1649880227 57185973 := doubleAt hp_20 1649880227 57185973 (by decide)
  have hp_22 : PowerAt 7594560 1816153858 1396764112 := doubleAt hp_21 1816153858 1396764112 (by decide)
  have hp_23 : PowerAt 15189120 1239270221 1419464772 := doubleAt hp_22 1239270221 1419464772 (by decide)
  exact fibre 588224 hp_23 (by decide)
private theorem wFact_hi_20 : V2.ZK.Honest.Trial.Domain.factored 588227 = point 1182501565 1983308166 := by
  have hp_0 : PowerAt 1 2 1268011823 := seed
  have hp_1 : PowerAt 3 26 1840308169 := oddAt hp_0 26 1840308169 (by decide)
  have hp_2 : PowerAt 6 1351 1206744320 := doubleAt hp_1 1351 1206744320 (by decide)
  have hp_3 : PowerAt 12 3650401 742976494 := doubleAt hp_2 3650401 742976494 (by decide)
  have hp_4 : PowerAt 24 582862331 1771841829 := doubleAt hp_3 582862331 1771841829 (by decide)
  have hp_5 : PowerAt 48 1179671875 1031913030 := doubleAt hp_4 1179671875 1031913030 (by decide)
  have hp_6 : PowerAt 97 1433319239 2069664066 := oddAt hp_5 1433319239 2069664066 (by decide)
  have hp_7 : PowerAt 195 1952223760 1817980554 := oddAt hp_6 1952223760 1817980554 (by decide)
  have hp_8 : PowerAt 391 37190064 608223695 := oddAt hp_7 37190064 608223695 (by decide)
  have hp_9 : PowerAt 782 117660080 343121219 := doubleAt hp_8 117660080 343121219 (by decide)
  have hp_10 : PowerAt 1564 870084042 1579190631 := doubleAt hp_9 870084042 1579190631 (by decide)
  have hp_11 : PowerAt 3129 241863272 979203853 := oddAt hp_10 241863272 979203853 (by decide)
  have hp_12 : PowerAt 6259 289103275 968941279 := oddAt hp_11 289103275 968941279 (by decide)
  have hp_13 : PowerAt 12519 1273120327 202277069 := oddAt hp_12 1273120327 202277069 (by decide)
  have hp_14 : PowerAt 25039 275188557 549571797 := oddAt hp_13 275188557 549571797 (by decide)
  have hp_15 : PowerAt 50079 661639 762149232 := oddAt hp_14 661639 762149232 (by decide)
  have hp_16 : PowerAt 100158 1506488312 1828863651 := doubleAt hp_15 1506488312 1828863651 (by decide)
  have hp_17 : PowerAt 200316 378905342 1288464830 := doubleAt hp_16 378905342 1288464830 (by decide)
  have hp_18 : PowerAt 400632 517809650 1975263453 := doubleAt hp_17 517809650 1975263453 (by decide)
  have hp_19 : PowerAt 801265 1469988715 1801342641 := oddAt hp_18 1469988715 1801342641 (by decide)
  have hp_20 : PowerAt 1602530 461861158 789222438 := doubleAt hp_19 461861158 789222438 (by decide)
  have hp_21 : PowerAt 3205060 604277089 641567555 := doubleAt hp_20 604277089 641567555 (by decide)
  have hp_22 : PowerAt 6410121 16920900 927698762 := oddAt hp_21 16920900 927698762 (by decide)
  have hp_23 : PowerAt 12820242 756696508 520455802 := doubleAt hp_22 756696508 520455802 (by decide)
  have hp_24 : PowerAt 25640484 1244053752 1430250953 := doubleAt hp_23 1244053752 1430250953 (by decide)
  have hp_25 : PowerAt 51280968 1276352052 1391212059 := doubleAt hp_24 1276352052 1391212059 (by decide)
  have hp_26 : PowerAt 102561936 1646297049 1911652341 := doubleAt hp_25 1646297049 1911652341 (by decide)
  have hp_27 : PowerAt 205123872 1252369387 139701160 := doubleAt hp_26 1252369387 139701160 (by decide)
  have hp_28 : PowerAt 410247744 2060905267 1182491124 := doubleAt hp_27 2060905267 1182491124 (by decide)
  have hp_29 : PowerAt 820495488 1182501565 1983308166 := doubleAt hp_28 1182501565 1983308166 (by decide)
  exact fibre 588227 hp_29 (by decide)
private theorem wFact_u_20 : V2.ZK.Honest.Trial.Domain.factored 588225 = point 1419464772 908213426 := by
  have hp_0 : PowerAt 1 2 1268011823 := seed
  have hp_1 : PowerAt 2 7 777079998 := doubleAt hp_0 7 777079998 (by decide)
  have hp_2 : PowerAt 4 97 141701737 := doubleAt hp_1 97 141701737 (by decide)
  have hp_3 : PowerAt 8 18817 1720333214 := doubleAt hp_2 18817 1720333214 (by decide)
  have hp_4 : PowerAt 16 708158977 683185920 := doubleAt hp_3 708158977 683185920 (by decide)
  have hp_5 : PowerAt 32 334835419 1444967316 := doubleAt hp_4 334835419 1444967316 (by decide)
  have hp_6 : PowerAt 65 1106294891 184370010 := oddAt hp_5 1106294891 184370010 (by decide)
  have hp_7 : PowerAt 131 95247863 1577442507 := oddAt hp_6 95247863 1577442507 (by decide)
  have hp_8 : PowerAt 263 264164055 532059872 := oddAt hp_7 264164055 532059872 (by decide)
  have hp_9 : PowerAt 526 829590764 277235238 := doubleAt hp_8 829590764 277235238 (by decide)
  have hp_10 : PowerAt 1052 1975134191 1726433108 := doubleAt hp_9 1975134191 1726433108 (by decide)
  have hp_11 : PowerAt 2105 449567866 127416105 := oddAt hp_10 449567866 127416105 (by decide)
  have hp_12 : PowerAt 4211 1423229346 1792445924 := oddAt hp_11 1423229346 1792445924 (by decide)
  have hp_13 : PowerAt 8423 132959910 560785826 := oddAt hp_12 132959910 560785826 (by decide)
  have hp_14 : PowerAt 16847 1542509514 126036426 := oddAt hp_13 1542509514 126036426 (by decide)
  have hp_15 : PowerAt 33695 72564027 110882136 := oddAt hp_14 72564027 110882136 (by decide)
  have hp_16 : PowerAt 67390 907619099 41790960 := doubleAt hp_15 907619099 41790960 (by decide)
  have hp_17 : PowerAt 134780 1523231828 2045531687 := doubleAt hp_16 1523231828 2045531687 (by decide)
  have hp_18 : PowerAt 269560 1911455133 627008763 := doubleAt hp_17 1911455133 627008763 (by decide)
  have hp_19 : PowerAt 539121 407337265 452421976 := oddAt hp_18 407337265 452421976 (by decide)
  have hp_20 : PowerAt 1078242 1313907063 760637626 := doubleAt hp_19 1313907063 760637626 (by decide)
  have hp_21 : PowerAt 2156484 138590665 1506393843 := doubleAt hp_20 138590665 1506393843 (by decide)
  have hp_22 : PowerAt 4312969 1432338073 1500791437 := oddAt hp_21 1432338073 1500791437 (by decide)
  have hp_23 : PowerAt 8625938 751685732 2109412327 := doubleAt hp_22 751685732 2109412327 (by decide)
  have hp_24 : PowerAt 17251876 854778502 1517936327 := doubleAt hp_23 854778502 1517936327 (by decide)
  have hp_25 : PowerAt 34503752 1948309500 422520686 := doubleAt hp_24 1948309500 422520686 (by decide)
  have hp_26 : PowerAt 69007504 2099879916 37931161 := doubleAt hp_25 2099879916 37931161 (by decide)
  have hp_27 : PowerAt 138015008 532985573 1337839697 := doubleAt hp_26 532985573 1337839697 (by decide)
  have hp_28 : PowerAt 276030016 510246785 1332143872 := doubleAt hp_27 510246785 1332143872 (by decide)
  have hp_29 : PowerAt 552060032 1419464772 908213426 := doubleAt hp_28 1419464772 908213426 (by decide)
  exact fibre 588225 hp_29 (by decide)
theorem wGeom_20 :
    fibrePt (withdrawalOrd ⟨20, by decide⟩) = ((1419464772 : M), (908213426 : M)) ∧
    lineX (withdrawalOrd ⟨20, by decide⟩).1 = (958509124 : M) ∧
    lineY (withdrawalOrd ⟨20, by decide⟩).1 = (1060883721 : M) ∧
    lineZ (withdrawalOrd ⟨20, by decide⟩).1 = (415971284 : M) ∧
    zNode (withdrawalOrd ⟨20, by decide⟩).1 = (912555588 : M) := by
  have hu : (Exchange.line (withdrawalOrd ⟨20, by decide⟩)).val = 588225 := by decide
  have hlo : (Exchange.line ((withdrawalOrd ⟨20, by decide⟩).1, 0)).val = 588224 := by decide
  have hhi : (Exchange.line ((withdrawalOrd ⟨20, by decide⟩).1, 3)).val = 588227 := by decide
  have hpt : fibrePt (withdrawalOrd ⟨20, by decide⟩) = ((1419464772 : M), (908213426 : M)) :=
    fibrePt_of_factored _ (by rw [hu]; exact wFact_u_20)
  have hlx : lineX (withdrawalOrd ⟨20, by decide⟩).1 = (958509124 : M) :=
    (lineX_of_factored _ (by rw [hlo]; exact wFact_lo_20)).trans (by decide)
  have hly : lineY (withdrawalOrd ⟨20, by decide⟩).1 = (1060883721 : M) :=
    (lineY_of_factored _ (by rw [hhi]; exact wFact_hi_20)).trans (by decide)
  have hlz : lineZ (withdrawalOrd ⟨20, by decide⟩).1 = (415971284 : M) :=
    (lineZ_of_lineX _ hlx).trans (by decide)
  have hzn : zNode (withdrawalOrd ⟨20, by decide⟩).1 = (912555588 : M) :=
    (zNode_of_lineZ _ hlz).trans (by decide)
  exact ⟨hpt, hlx, hly, hlz, hzn⟩

private theorem wGoodRow_20 :
    GoodRow (withdrawalOrd ⟨20, by decide⟩) (fun k => Run.hint wProof ⟨20, by decide⟩ k) := by
  have hu : (Exchange.line (withdrawalOrd ⟨20, by decide⟩)).val = 588225 := by decide
  have hlo : (Exchange.line ((withdrawalOrd ⟨20, by decide⟩).1, 0)).val = 588224 := by decide
  have hhi : (Exchange.line ((withdrawalOrd ⟨20, by decide⟩).1, 3)).val = 588227 := by decide
  have hw : (fun k => Run.hint wProof ⟨20, by decide⟩ k) = row 1463925269 716532934 546151421 732332850 587677233 := by
    funext k; fin_cases k
    · exact wHints_20.1
    · exact wHints_20.2.1
    · exact wHints_20.2.2.1
    · exact wHints_20.2.2.2.1
    · exact wHints_20.2.2.2.2
  rw [hw]
  refine verifyRow (withdrawalOrd ⟨20, by decide⟩) _ (by rw [hu]; exact wFact_u_20)
    (by rw [hlo]; exact wFact_lo_20) (by rw [hhi]; exact wFact_hi_20) ?_
  intro k; fin_cases k <;> exact ⟨by decide, by decide⟩

theorem wHints : Run.hints wProof withdrawalOrd := by
  intro ⟨jv, hjv⟩ k; interval_cases jv
  · exact wGoodRow_0 k
  · exact wGoodRow_1 k
  · exact wGoodRow_2 k
  · exact wGoodRow_3 k
  · exact wGoodRow_4 k
  · exact wGoodRow_5 k
  · exact wGoodRow_6 k
  · exact wGoodRow_7 k
  · exact wGoodRow_8 k
  · exact wGoodRow_9 k
  · exact wGoodRow_10 k
  · exact wGoodRow_11 k
  · exact wGoodRow_12 k
  · exact wGoodRow_13 k
  · exact wGoodRow_14 k
  · exact wGoodRow_15 k
  · exact wGoodRow_16 k
  · exact wGoodRow_17 k
  · exact wGoodRow_18 k
  · exact wGoodRow_19 k
  · exact wGoodRow_20 k

#print axioms wGeom_0
#print axioms wHints
end V2Model.D1Replay
