import b3replay.TCoins
import b3replay.TOpenData0
import b3replay.TOpenData1

/-!
# T circle geometry points (`fibrePt`, `lineX/Y/Z`, `zNode`) and `Run.hints`
-/

namespace V2Model.B3Replay
open V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run V2.Sound.Concrete V2.Sound.Geom
open scoped Classical V2.Sound.Concrete

set_option autoImplicit false
set_option maxRecDepth 4096

private theorem tFact_lo_0 : V2.ZK.Honest.Trial.Domain.factored 1643536 = point 372506818 1493035301 := by
  have hp_0 : PowerAt 1 2 1268011823 := seed
  have hp_1 : PowerAt 2 7 777079998 := doubleAt hp_0 7 777079998 (by decide)
  have hp_2 : PowerAt 4 97 141701737 := doubleAt hp_1 97 141701737 (by decide)
  have hp_3 : PowerAt 8 18817 1720333214 := doubleAt hp_2 18817 1720333214 (by decide)
  have hp_4 : PowerAt 16 708158977 683185920 := doubleAt hp_3 708158977 683185920 (by decide)
  have hp_5 : PowerAt 32 334835419 1444967316 := doubleAt hp_4 334835419 1444967316 (by decide)
  have hp_6 : PowerAt 65 1106294891 184370010 := oddAt hp_5 1106294891 184370010 (by decide)
  have hp_7 : PowerAt 130 182745460 1218067210 := doubleAt hp_6 182745460 1218067210 (by decide)
  have hp_8 : PowerAt 261 887095529 705445016 := oddAt hp_7 887095529 705445016 (by decide)
  have hp_9 : PowerAt 522 724613538 1996712280 := doubleAt hp_8 724613538 1996712280 (by decide)
  have hp_10 : PowerAt 1044 1004319633 1877174761 := doubleAt hp_9 1004319633 1877174761 (by decide)
  have hp_11 : PowerAt 2088 576066665 484003135 := doubleAt hp_10 576066665 484003135 (by decide)
  have hp_12 : PowerAt 4177 1178109068 720426274 := oddAt hp_11 1178109068 720426274 (by decide)
  have hp_13 : PowerAt 8354 1892494586 1496416758 := doubleAt hp_12 1892494586 1496416758 (by decide)
  have hp_14 : PowerAt 16708 1734768503 982448426 := doubleAt hp_13 1734768503 982448426 (by decide)
  have hp_15 : PowerAt 33417 1820541415 182261828 := oddAt hp_14 1820541415 182261828 (by decide)
  have hp_16 : PowerAt 66835 1320066435 735365732 := oddAt hp_15 1320066435 735365732 (by decide)
  have hp_17 : PowerAt 133670 112680555 567850856 := doubleAt hp_16 112680555 567850856 (by decide)
  have hp_18 : PowerAt 267341 1969088616 1376629486 := oddAt hp_17 1969088616 1376629486 (by decide)
  have hp_19 : PowerAt 534682 1414871047 584462939 := doubleAt hp_18 1414871047 584462939 (by decide)
  have hp_20 : PowerAt 1069364 552748269 1947473419 := doubleAt hp_19 552748269 1947473419 (by decide)
  have hp_21 : PowerAt 2138728 1446731991 1098128474 := doubleAt hp_20 1446731991 1098128474 (by decide)
  have hp_22 : PowerAt 4277456 1806152826 1744297817 := doubleAt hp_21 1806152826 1744297817 (by decide)
  have hp_23 : PowerAt 8554912 434507572 626451000 := doubleAt hp_22 434507572 626451000 (by decide)
  have hp_24 : PowerAt 17109824 2133408764 1435148345 := doubleAt hp_23 2133408764 1435148345 (by decide)
  have hp_25 : PowerAt 34219648 372506818 1493035301 := doubleAt hp_24 372506818 1493035301 (by decide)
  exact fibre 1643536 hp_25 (by decide)
private theorem tFact_hi_0 : V2.ZK.Honest.Trial.Domain.factored 1643539 = point 1949418185 185340110 := by
  have hp_0 : PowerAt 1 2 1268011823 := seed
  have hp_1 : PowerAt 3 26 1840308169 := oddAt hp_0 26 1840308169 (by decide)
  have hp_2 : PowerAt 6 1351 1206744320 := doubleAt hp_1 1351 1206744320 (by decide)
  have hp_3 : PowerAt 12 3650401 742976494 := doubleAt hp_2 3650401 742976494 (by decide)
  have hp_4 : PowerAt 25 1639521757 1306493026 := oddAt hp_3 1639521757 1306493026 (by decide)
  have hp_5 : PowerAt 50 1661131656 1602607662 := doubleAt hp_4 1661131656 1602607662 (by decide)
  have hp_6 : PowerAt 100 1307625421 302110264 := doubleAt hp_5 1307625421 302110264 (by decide)
  have hp_7 : PowerAt 200 2072747763 552213126 := doubleAt hp_6 2072747763 552213126 (by decide)
  have hp_8 : PowerAt 400 1872990432 1178172302 := doubleAt hp_7 1872990432 1178172302 (by decide)
  have hp_9 : PowerAt 800 1630963856 82519081 := doubleAt hp_8 1630963856 82519081 (by decide)
  have hp_10 : PowerAt 1601 2008096755 1214314975 := oddAt hp_9 2008096755 1214314975 (by decide)
  have hp_11 : PowerAt 3202 400431703 1146683466 := doubleAt hp_10 400431703 1146683466 (by decide)
  have hp_12 : PowerAt 6405 41691881 1545714349 := oddAt hp_11 41691881 1545714349 (by decide)
  have hp_13 : PowerAt 12810 2045461429 1439850462 := doubleAt hp_12 2045461429 1439850462 (by decide)
  have hp_14 : PowerAt 25620 1554871500 2059074671 := doubleAt hp_13 1554871500 2059074671 (by decide)
  have hp_15 : PowerAt 51240 1748470534 914773301 := doubleAt hp_14 1748470534 914773301 (by decide)
  have hp_16 : PowerAt 102481 1945978236 1355511492 := oddAt hp_15 1945978236 1355511492 (by decide)
  have hp_17 : PowerAt 204962 1981695007 1559628626 := doubleAt hp_16 1981695007 1559628626 (by decide)
  have hp_18 : PowerAt 409924 348692741 610527492 := doubleAt hp_17 348692741 610527492 (by decide)
  have hp_19 : PowerAt 819849 387799770 113959804 := oddAt hp_18 387799770 113959804 (by decide)
  have hp_20 : PowerAt 1639699 380531415 1526659164 := oddAt hp_19 380531415 1526659164 (by decide)
  have hp_21 : PowerAt 3279398 261761942 2059847778 := doubleAt hp_20 261761942 2059847778 (by decide)
  have hp_22 : PowerAt 6558797 2094008309 1872445828 := oddAt hp_21 2094008309 1872445828 (by decide)
  have hp_23 : PowerAt 13117594 2581500 1290286094 := doubleAt hp_22 2581500 1290286094 (by decide)
  have hp_24 : PowerAt 26235188 1000986717 1574741301 := doubleAt hp_23 1000986717 1574741301 (by decide)
  have hp_25 : PowerAt 52470376 921505082 1855191236 := doubleAt hp_24 921505082 1855191236 (by decide)
  have hp_26 : PowerAt 104940752 457791135 1277103493 := doubleAt hp_25 457791135 1277103493 (by decide)
  have hp_27 : PowerAt 209881504 664576673 1341553500 := doubleAt hp_26 664576673 1341553500 (by decide)
  have hp_28 : PowerAt 419763008 1804908559 432373986 := doubleAt hp_27 1804908559 432373986 (by decide)
  have hp_29 : PowerAt 839526016 1949418185 185340110 := doubleAt hp_28 1949418185 185340110 (by decide)
  exact fibre 1643539 hp_29 (by decide)
private theorem tFact_u_0 : V2.ZK.Honest.Trial.Domain.factored 1643537 = point 1493035301 1774976829 := by
  have hp_0 : PowerAt 1 2 1268011823 := seed
  have hp_1 : PowerAt 2 7 777079998 := doubleAt hp_0 7 777079998 (by decide)
  have hp_2 : PowerAt 4 97 141701737 := doubleAt hp_1 97 141701737 (by decide)
  have hp_3 : PowerAt 8 18817 1720333214 := doubleAt hp_2 18817 1720333214 (by decide)
  have hp_4 : PowerAt 17 495401635 1386042346 := oddAt hp_3 495401635 1386042346 (by decide)
  have hp_5 : PowerAt 34 877671024 692632976 := doubleAt hp_4 877671024 692632976 (by decide)
  have hp_6 : PowerAt 68 1252169843 628159355 := doubleAt hp_5 1252169843 628159355 (by decide)
  have hp_7 : PowerAt 136 1739793648 871532832 := doubleAt hp_6 1739793648 871532832 (by decide)
  have hp_8 : PowerAt 272 1106204247 1950210306 := doubleAt hp_7 1106204247 1950210306 (by decide)
  have hp_9 : PowerAt 544 1192151435 1028938634 := doubleAt hp_8 1192151435 1028938634 (by decide)
  have hp_10 : PowerAt 1089 1367892740 1469144503 := oddAt hp_9 1367892740 1469144503 (by decide)
  have hp_11 : PowerAt 2178 754355559 2063929013 := doubleAt hp_10 754355559 2063929013 (by decide)
  have hp_12 : PowerAt 4357 1277187661 2088258248 := oddAt hp_11 1277187661 2088258248 (by decide)
  have hp_13 : PowerAt 8714 725386143 950606107 := doubleAt hp_12 725386143 950606107 (by decide)
  have hp_14 : PowerAt 17428 1570620310 1856897398 := doubleAt hp_13 1570620310 1856897398 (by decide)
  have hp_15 : PowerAt 34856 2009316633 1925523841 := doubleAt hp_14 2009316633 1925523841 (by decide)
  have hp_16 : PowerAt 69713 1190149572 1597343393 := oddAt hp_15 1190149572 1597343393 (by decide)
  have hp_17 : PowerAt 139426 1802438923 797364324 := doubleAt hp_16 1802438923 797364324 (by decide)
  have hp_18 : PowerAt 278852 1208980434 784124296 := doubleAt hp_17 1208980434 784124296 (by decide)
  have hp_19 : PowerAt 557705 1399553798 783335562 := oddAt hp_18 1399553798 783335562 (by decide)
  have hp_20 : PowerAt 1115411 418627429 1371249546 := oddAt hp_19 418627429 1371249546 (by decide)
  have hp_21 : PowerAt 2230822 996551568 939149815 := doubleAt hp_20 996551568 939149815 (by decide)
  have hp_22 : PowerAt 4461645 294863119 1219550927 := oddAt hp_21 294863119 1219550927 (by decide)
  have hp_23 : PowerAt 8923290 274254624 1234138517 := doubleAt hp_22 274254624 1234138517 (by decide)
  have hp_24 : PowerAt 17846580 310667456 1905368926 := doubleAt hp_23 310667456 1905368926 (by decide)
  have hp_25 : PowerAt 35693160 1729408219 1572296716 := doubleAt hp_24 1729408219 1572296716 (by decide)
  have hp_26 : PowerAt 71386320 132422081 919739557 := doubleAt hp_25 132422081 919739557 (by decide)
  have hp_27 : PowerAt 142772640 356104492 1639396901 := doubleAt hp_26 356104492 1639396901 (by decide)
  have hp_28 : PowerAt 285545280 1847284915 840848993 := doubleAt hp_27 1847284915 840848993 (by decide)
  have hp_29 : PowerAt 571090560 1493035301 1774976829 := doubleAt hp_28 1493035301 1774976829 (by decide)
  exact fibre 1643537 hp_29 (by decide)
theorem tGeom_0 :
    fibrePt (transferOrd ⟨0, by decide⟩) = ((1493035301 : M), (1774976829 : M)) ∧
    lineX (transferOrd ⟨0, by decide⟩).1 = (1431638221 : M) ∧
    lineY (transferOrd ⟨0, by decide⟩).1 = (1833110635 : M) ∧
    lineZ (transferOrd ⟨0, by decide⟩).1 = (138341891 : M) ∧
    zNode (transferOrd ⟨0, by decide⟩).1 = (780870002 : M) := by
  have hu : (Exchange.line (transferOrd ⟨0, by decide⟩)).val = 1643537 := by decide
  have hlo : (Exchange.line ((transferOrd ⟨0, by decide⟩).1, 0)).val = 1643536 := by decide
  have hhi : (Exchange.line ((transferOrd ⟨0, by decide⟩).1, 3)).val = 1643539 := by decide
  have hpt : fibrePt (transferOrd ⟨0, by decide⟩) = ((1493035301 : M), (1774976829 : M)) :=
    fibrePt_of_factored _ (by rw [hu]; exact tFact_u_0)
  have hlx : lineX (transferOrd ⟨0, by decide⟩).1 = (1431638221 : M) :=
    (lineX_of_factored _ (by rw [hlo]; exact tFact_lo_0)).trans (by decide)
  have hly : lineY (transferOrd ⟨0, by decide⟩).1 = (1833110635 : M) :=
    (lineY_of_factored _ (by rw [hhi]; exact tFact_hi_0)).trans (by decide)
  have hlz : lineZ (transferOrd ⟨0, by decide⟩).1 = (138341891 : M) :=
    (lineZ_of_lineX _ hlx).trans (by decide)
  have hzn : zNode (transferOrd ⟨0, by decide⟩).1 = (780870002 : M) :=
    (zNode_of_lineZ _ hlz).trans (by decide)
  exact ⟨hpt, hlx, hly, hlz, hzn⟩

private theorem tGoodRow_0 :
    GoodRow (transferOrd ⟨0, by decide⟩) (fun k => Run.hint tProof ⟨0, by decide⟩ k) := by
  have hu : (Exchange.line (transferOrd ⟨0, by decide⟩)).val = 1643537 := by decide
  have hlo : (Exchange.line ((transferOrd ⟨0, by decide⟩).1, 0)).val = 1643536 := by decide
  have hhi : (Exchange.line ((transferOrd ⟨0, by decide⟩).1, 3)).val = 1643539 := by decide
  have hw : (fun k => Run.hint tProof ⟨0, by decide⟩ k) = row 2043041844 586164972 1436579283 1135051276 183964061 := by
    funext k; fin_cases k
    · exact tHints_0.1
    · exact tHints_0.2.1
    · exact tHints_0.2.2.1
    · exact tHints_0.2.2.2.1
    · exact tHints_0.2.2.2.2
  rw [hw]
  refine verifyRow (transferOrd ⟨0, by decide⟩) _ (by rw [hu]; exact tFact_u_0)
    (by rw [hlo]; exact tFact_lo_0) (by rw [hhi]; exact tFact_hi_0) ?_
  intro k; fin_cases k <;> exact ⟨by decide, by decide⟩

private theorem tFact_lo_1 : V2.ZK.Honest.Trial.Domain.factored 1564596 = point 308626034 1086889893 := by
  have hp_0 : PowerAt 1 2 1268011823 := seed
  have hp_1 : PowerAt 2 7 777079998 := doubleAt hp_0 7 777079998 (by decide)
  have hp_2 : PowerAt 5 362 873982426 := oddAt hp_1 362 873982426 (by decide)
  have hp_3 : PowerAt 11 978122 536515175 := oddAt hp_2 978122 536515175 (by decide)
  have hp_4 : PowerAt 22 37364290 2024302508 := doubleAt hp_3 37364290 2024302508 (by decide)
  have hp_5 : PowerAt 45 1184649672 663036851 := oddAt hp_4 1184649672 663036851 (by decide)
  have hp_6 : PowerAt 91 924358641 1577205411 := oddAt hp_5 924358641 1577205411 (by decide)
  have hp_7 : PowerAt 183 59803849 1583788062 := oddAt hp_6 59803849 1583788062 (by decide)
  have hp_8 : PowerAt 367 1342589108 1890994059 := oddAt hp_7 1342589108 1890994059 (by decide)
  have hp_9 : PowerAt 735 957981554 1353445181 := oddAt hp_8 957981554 1353445181 (by decide)
  have hp_10 : PowerAt 1471 1334557440 360073781 := oddAt hp_9 1334557440 360073781 (by decide)
  have hp_11 : PowerAt 2942 403711674 916737336 := doubleAt hp_10 403711674 916737336 (by decide)
  have hp_12 : PowerAt 5885 504912878 1668167264 := oddAt hp_11 504912878 1668167264 (by decide)
  have hp_13 : PowerAt 11771 1945907588 1581184430 := oddAt hp_12 1945907588 1581184430 (by decide)
  have hp_14 : PowerAt 23543 922930326 699467535 := oddAt hp_13 922930326 699467535 (by decide)
  have hp_15 : PowerAt 47087 471533050 803625006 := oddAt hp_14 471533050 803625006 (by decide)
  have hp_16 : PowerAt 94175 1281687945 1656141639 := oddAt hp_15 1281687945 1656141639 (by decide)
  have hp_17 : PowerAt 188350 2003384751 1356430426 := doubleAt hp_16 2003384751 1356430426 (by decide)
  have hp_18 : PowerAt 376701 45915438 1419308717 := oddAt hp_17 45915438 1419308717 (by decide)
  have hp_19 : PowerAt 753402 1749081654 1097601186 := doubleAt hp_18 1749081654 1097601186 (by decide)
  have hp_20 : PowerAt 1506805 746213092 1527693695 := oddAt hp_19 746213092 1527693695 (by decide)
  have hp_21 : PowerAt 3013610 1915259989 75904927 := doubleAt hp_20 1915259989 75904927 (by decide)
  have hp_22 : PowerAt 6027220 43693586 1404618871 := doubleAt hp_21 43693586 1404618871 (by decide)
  have hp_23 : PowerAt 12054440 778458086 295275983 := doubleAt hp_22 778458086 295275983 (by decide)
  have hp_24 : PowerAt 24108880 1597088125 597003181 := doubleAt hp_23 1597088125 597003181 (by decide)
  have hp_25 : PowerAt 48217760 151546874 1826722959 := doubleAt hp_24 151546874 1826722959 (by decide)
  have hp_26 : PowerAt 96435520 60571585 554941973 := doubleAt hp_25 60571585 554941973 (by decide)
  have hp_27 : PowerAt 192871040 308626034 1086889893 := doubleAt hp_26 308626034 1086889893 (by decide)
  exact fibre 1564596 hp_27 (by decide)
private theorem tFact_hi_1 : V2.ZK.Honest.Trial.Domain.factored 1564599 = point 781823587 250883282 := by
  have hp_0 : PowerAt 1 2 1268011823 := seed
  have hp_1 : PowerAt 3 26 1840308169 := oddAt hp_0 26 1840308169 (by decide)
  have hp_2 : PowerAt 7 5042 1805511207 := oddAt hp_1 5042 1805511207 (by decide)
  have hp_3 : PowerAt 14 50843527 408652122 := doubleAt hp_2 50843527 408652122 (by decide)
  have hp_4 : PowerAt 29 782111509 2035208250 := oddAt hp_3 782111509 2035208250 (by decide)
  have hp_5 : PowerAt 59 329531323 1831382818 := oddAt hp_4 329531323 1831382818 (by decide)
  have hp_6 : PowerAt 118 2029146254 280154270 := doubleAt hp_5 2029146254 280154270 (by decide)
  have hp_7 : PowerAt 237 1434289749 1293959886 := oddAt hp_6 1434289749 1293959886 (by decide)
  have hp_8 : PowerAt 475 472398784 1073235775 := oddAt hp_7 472398784 1073235775 (by decide)
  have hp_9 : PowerAt 951 185228558 1851989480 := oddAt hp_8 185228558 1851989480 (by decide)
  have hp_10 : PowerAt 1903 1444366953 584478113 := oddAt hp_9 1444366953 584478113 (by decide)
  have hp_11 : PowerAt 3807 1403304717 7236066 := oddAt hp_10 1403304717 7236066 (by decide)
  have hp_12 : PowerAt 7615 1533457687 1684964217 := oddAt hp_11 1533457687 1684964217 (by decide)
  have hp_13 : PowerAt 15230 1399048174 731842813 := doubleAt hp_12 1399048174 731842813 (by decide)
  have hp_14 : PowerAt 30461 1020478238 2105561086 := oddAt hp_13 1020478238 2105561086 (by decide)
  have hp_15 : PowerAt 60923 207061233 607409045 := oddAt hp_14 207061233 607409045 (by decide)
  have hp_16 : PowerAt 121847 850759814 863692602 := oddAt hp_15 850759814 863692602 (by decide)
  have hp_17 : PowerAt 243695 1902878433 410353248 := oddAt hp_16 1902878433 410353248 (by decide)
  have hp_18 : PowerAt 487391 205926783 2036132670 := oddAt hp_17 205926783 2036132670 (by decide)
  have hp_19 : PowerAt 974782 140925325 158182173 := doubleAt hp_18 140925325 158182173 (by decide)
  have hp_20 : PowerAt 1949565 1293219104 54244882 := oddAt hp_19 1293219104 54244882 (by decide)
  have hp_21 : PowerAt 3899130 1279458481 1679875736 := doubleAt hp_20 1279458481 1679875736 (by decide)
  have hp_22 : PowerAt 7798261 2101188745 1579467762 := oddAt hp_21 2101188745 1579467762 (by decide)
  have hp_23 : PowerAt 15596522 560908738 1503101733 := doubleAt hp_22 560908738 1503101733 (by decide)
  have hp_24 : PowerAt 31193044 485191135 573314188 := doubleAt hp_23 485191135 573314188 (by decide)
  have hp_25 : PowerAt 62386088 1781838511 2059665770 := doubleAt hp_24 1781838511 2059665770 (by decide)
  have hp_26 : PowerAt 124772176 803103370 280694599 := doubleAt hp_25 803103370 280694599 (by decide)
  have hp_27 : PowerAt 249544352 374966846 1594250851 := doubleAt hp_26 374966846 1594250851 (by decide)
  have hp_28 : PowerAt 499088704 726915671 305771448 := doubleAt hp_27 726915671 305771448 (by decide)
  have hp_29 : PowerAt 998177408 781823587 250883282 := doubleAt hp_28 781823587 250883282 (by decide)
  exact fibre 1564599 hp_29 (by decide)
private theorem tFact_u_1 : V2.ZK.Honest.Trial.Domain.factored 1564598 = point 1896600365 781823587 := by
  have hp_0 : PowerAt 1 2 1268011823 := seed
  have hp_1 : PowerAt 3 26 1840308169 := oddAt hp_0 26 1840308169 (by decide)
  have hp_2 : PowerAt 6 1351 1206744320 := doubleAt hp_1 1351 1206744320 (by decide)
  have hp_3 : PowerAt 13 13623482 287907154 := oddAt hp_2 13623482 287907154 (by decide)
  have hp_4 : PowerAt 27 786540561 1772609839 := oddAt hp_3 786540561 1772609839 (by decide)
  have hp_5 : PowerAt 54 315105149 1708968384 := doubleAt hp_4 315105149 1708968384 (by decide)
  have hp_6 : PowerAt 109 584812917 431696491 := oddAt hp_5 584812917 431696491 (by decide)
  have hp_7 : PowerAt 219 742915033 302287293 := oddAt hp_6 742915033 302287293 (by decide)
  have hp_8 : PowerAt 439 1554663367 1278324319 := oddAt hp_7 1554663367 1278324319 (by decide)
  have hp_9 : PowerAt 879 1252890775 932713364 := oddAt hp_8 1252890775 932713364 (by decide)
  have hp_10 : PowerAt 1759 1697875114 1007137938 := oddAt hp_9 1697875114 1007137938 (by decide)
  have hp_11 : PowerAt 3519 713631617 1503448128 := oddAt hp_10 713631617 1503448128 (by decide)
  have hp_12 : PowerAt 7038 1620723655 1850755455 := doubleAt hp_11 1620723655 1850755455 (by decide)
  have hp_13 : PowerAt 14077 561951239 299468987 := oddAt hp_12 561951239 299468987 (by decide)
  have hp_14 : PowerAt 28155 1458758562 644658447 := oddAt hp_13 1458758562 644658447 (by decide)
  have hp_15 : PowerAt 56311 927976282 205619825 := oddAt hp_14 927976282 205619825 (by decide)
  have hp_16 : PowerAt 112623 58864082 1726385013 := oddAt hp_15 58864082 1726385013 (by decide)
  have hp_17 : PowerAt 225247 1077879681 1524285712 := oddAt hp_16 1077879681 1524285712 (by decide)
  have hp_18 : PowerAt 450494 1028887373 1112888557 := doubleAt hp_17 1028887373 1112888557 (by decide)
  have hp_19 : PowerAt 900989 1022538834 977461222 := oddAt hp_18 1022538834 977461222 (by decide)
  have hp_20 : PowerAt 1801978 1847688966 872841797 := doubleAt hp_19 1847688966 872841797 (by decide)
  have hp_21 : PowerAt 3603957 1650066935 1956245580 := oddAt hp_20 1650066935 1956245580 (by decide)
  have hp_22 : PowerAt 7207914 851663239 1561355765 := doubleAt hp_21 851663239 1561355765 (by decide)
  have hp_23 : PowerAt 14415828 641063562 1597948467 := doubleAt hp_22 641063562 1597948467 (by decide)
  have hp_24 : PowerAt 28831656 1983301019 1482924926 := doubleAt hp_23 1983301019 1482924926 (by decide)
  have hp_25 : PowerAt 57663312 238157630 649281792 := doubleAt hp_24 238157630 649281792 (by decide)
  have hp_26 : PowerAt 115326624 2073504960 1155984845 := doubleAt hp_25 2073504960 1155984845 (by decide)
  have hp_27 : PowerAt 230653248 323983642 1191689613 := doubleAt hp_26 323983642 1191689613 (by decide)
  have hp_28 : PowerAt 461306496 1896600365 781823587 := doubleAt hp_27 1896600365 781823587 (by decide)
  exact fibre 1564598 hp_28 (by decide)
theorem tGeom_1 :
    fibrePt (transferOrd ⟨1, by decide⟩) = ((1896600365 : M), (781823587 : M)) ∧
    lineX (transferOrd ⟨1, by decide⟩).1 = (330271517 : M) ∧
    lineY (transferOrd ⟨1, by decide⟩).1 = (472895559 : M) ∧
    lineZ (transferOrd ⟨1, by decide⟩).1 = (478879400 : M) ∧
    zNode (transferOrd ⟨1, by decide⟩).1 = (686982587 : M) := by
  have hu : (Exchange.line (transferOrd ⟨1, by decide⟩)).val = 1564598 := by decide
  have hlo : (Exchange.line ((transferOrd ⟨1, by decide⟩).1, 0)).val = 1564596 := by decide
  have hhi : (Exchange.line ((transferOrd ⟨1, by decide⟩).1, 3)).val = 1564599 := by decide
  have hpt : fibrePt (transferOrd ⟨1, by decide⟩) = ((1896600365 : M), (781823587 : M)) :=
    fibrePt_of_factored _ (by rw [hu]; exact tFact_u_1)
  have hlx : lineX (transferOrd ⟨1, by decide⟩).1 = (330271517 : M) :=
    (lineX_of_factored _ (by rw [hlo]; exact tFact_lo_1)).trans (by decide)
  have hly : lineY (transferOrd ⟨1, by decide⟩).1 = (472895559 : M) :=
    (lineY_of_factored _ (by rw [hhi]; exact tFact_hi_1)).trans (by decide)
  have hlz : lineZ (transferOrd ⟨1, by decide⟩).1 = (478879400 : M) :=
    (lineZ_of_lineX _ hlx).trans (by decide)
  have hzn : zNode (transferOrd ⟨1, by decide⟩).1 = (686982587 : M) :=
    (zNode_of_lineZ _ hlz).trans (by decide)
  exact ⟨hpt, hlx, hly, hlz, hzn⟩

private theorem tGoodRow_1 :
    GoodRow (transferOrd ⟨1, by decide⟩) (fun k => Run.hint tProof ⟨1, by decide⟩ k) := by
  have hu : (Exchange.line (transferOrd ⟨1, by decide⟩)).val = 1564598 := by decide
  have hlo : (Exchange.line ((transferOrd ⟨1, by decide⟩).1, 0)).val = 1564596 := by decide
  have hhi : (Exchange.line ((transferOrd ⟨1, by decide⟩).1, 3)).val = 1564599 := by decide
  have hw : (fun k => Run.hint tProof ⟨1, by decide⟩ k) = row 204039375 501729724 308905251 363824665 1743602208 := by
    funext k; fin_cases k
    · exact tHints_1.1
    · exact tHints_1.2.1
    · exact tHints_1.2.2.1
    · exact tHints_1.2.2.2.1
    · exact tHints_1.2.2.2.2
  rw [hw]
  refine verifyRow (transferOrd ⟨1, by decide⟩) _ (by rw [hu]; exact tFact_u_1)
    (by rw [hlo]; exact tFact_lo_1) (by rw [hhi]; exact tFact_hi_1) ?_
  intro k; fin_cases k <;> exact ⟨by decide, by decide⟩

private theorem tFact_lo_2 : V2.ZK.Honest.Trial.Domain.factored 156416 = point 641844799 1779060813 := by
  have hp_0 : PowerAt 1 2 1268011823 := seed
  have hp_1 : PowerAt 3 26 1840308169 := oddAt hp_0 26 1840308169 (by decide)
  have hp_2 : PowerAt 6 1351 1206744320 := doubleAt hp_1 1351 1206744320 (by decide)
  have hp_3 : PowerAt 12 3650401 742976494 := doubleAt hp_2 3650401 742976494 (by decide)
  have hp_4 : PowerAt 24 582862331 1771841829 := doubleAt hp_3 582862331 1771841829 (by decide)
  have hp_5 : PowerAt 49 173329971 658630173 := oddAt hp_4 173329971 658630173 (by decide)
  have hp_6 : PowerAt 99 1303248187 75374765 := oddAt hp_5 1303248187 75374765 (by decide)
  have hp_7 : PowerAt 198 1388304776 536803269 := doubleAt hp_6 1388304776 536803269 (by decide)
  have hp_8 : PowerAt 396 1317899525 1413993072 := doubleAt hp_7 1317899525 1413993072 (by decide)
  have hp_9 : PowerAt 793 657805560 1962950001 := oddAt hp_8 657805560 1962950001 (by decide)
  have hp_10 : PowerAt 1586 2023557015 2102741145 := doubleAt hp_9 2023557015 2102741145 (by decide)
  have hp_11 : PowerAt 3172 573412322 1819373233 := doubleAt hp_10 573412322 1819373233 (by decide)
  have hp_12 : PowerAt 6344 1208169628 1703556007 := doubleAt hp_11 1208169628 1703556007 (by decide)
  have hp_13 : PowerAt 12688 1576449191 2106940310 := doubleAt hp_12 1576449191 2106940310 (by decide)
  have hp_14 : PowerAt 25377 532353777 451888978 := oddAt hp_13 532353777 451888978 (by decide)
  have hp_15 : PowerAt 50754 649390829 2008183308 := doubleAt hp_14 649390829 2008183308 (by decide)
  have hp_16 : PowerAt 101508 958731575 304704304 := doubleAt hp_15 958731575 304704304 (by decide)
  have hp_17 : PowerAt 203016 1985365735 91838478 := doubleAt hp_16 1985365735 91838478 (by decide)
  have hp_18 : PowerAt 406032 813490853 1487645884 := doubleAt hp_17 813490853 1487645884 (by decide)
  have hp_19 : PowerAt 812064 364627034 60187271 := doubleAt hp_18 364627034 60187271 (by decide)
  have hp_20 : PowerAt 1624128 1938636547 1695407529 := doubleAt hp_19 1938636547 1695407529 (by decide)
  have hp_21 : PowerAt 3248256 641844799 1779060813 := doubleAt hp_20 641844799 1779060813 (by decide)
  exact fibre 156416 hp_21 (by decide)
private theorem tFact_hi_2 : V2.ZK.Honest.Trial.Domain.factored 156419 = point 1158104008 1958309811 := by
  have hp_0 : PowerAt 1 2 1268011823 := seed
  have hp_1 : PowerAt 3 26 1840308169 := oddAt hp_0 26 1840308169 (by decide)
  have hp_2 : PowerAt 6 1351 1206744320 := doubleAt hp_1 1351 1206744320 (by decide)
  have hp_3 : PowerAt 12 3650401 742976494 := doubleAt hp_2 3650401 742976494 (by decide)
  have hp_4 : PowerAt 24 582862331 1771841829 := doubleAt hp_3 582862331 1771841829 (by decide)
  have hp_5 : PowerAt 48 1179671875 1031913030 := doubleAt hp_4 1179671875 1031913030 (by decide)
  have hp_6 : PowerAt 96 1827909629 1836816527 := doubleAt hp_5 1827909629 1836816527 (by decide)
  have hp_7 : PowerAt 192 1343082982 1656388718 := doubleAt hp_6 1343082982 1656388718 (by decide)
  have hp_8 : PowerAt 385 895022962 2113043113 := oddAt hp_7 895022962 2113043113 (by decide)
  have hp_9 : PowerAt 771 1722964853 784350527 := oddAt hp_8 1722964853 784350527 (by decide)
  have hp_10 : PowerAt 1542 998980484 300118188 := doubleAt hp_9 998980484 300118188 (by decide)
  have hp_11 : PowerAt 3084 1170349249 2078805977 := doubleAt hp_10 1170349249 2078805977 (by decide)
  have hp_12 : PowerAt 6168 260468160 491871588 := doubleAt hp_11 260468160 491871588 (by decide)
  have hp_13 : PowerAt 12337 1744929542 234989150 := oddAt hp_12 1744929542 234989150 (by decide)
  have hp_14 : PowerAt 24675 408807236 1516331885 := oddAt hp_13 408807236 1516331885 (by decide)
  have hp_15 : PowerAt 49350 971934553 348563789 := doubleAt hp_14 971934553 348563789 (by decide)
  have hp_16 : PowerAt 98700 1125903157 1442165844 := doubleAt hp_15 1125903157 1442165844 (by decide)
  have hp_17 : PowerAt 197401 1548539570 837049144 := oddAt hp_16 1548539570 837049144 (by decide)
  have hp_18 : PowerAt 394802 1083796744 1531224971 := doubleAt hp_17 1083796744 1531224971 (by decide)
  have hp_19 : PowerAt 789604 1161030237 2144601550 := doubleAt hp_18 1161030237 2144601550 (by decide)
  have hp_20 : PowerAt 1579208 2114742022 1626674940 := doubleAt hp_19 2114742022 1626674940 (by decide)
  have hp_21 : PowerAt 3158416 1816952919 982592281 := doubleAt hp_20 1816952919 982592281 (by decide)
  have hp_22 : PowerAt 6316833 1967901210 1891176781 := oddAt hp_21 1967901210 1891176781 (by decide)
  have hp_23 : PowerAt 12633666 1955301879 1218107420 := doubleAt hp_22 1955301879 1218107420 (by decide)
  have hp_24 : PowerAt 25267332 1029938430 1757016716 := doubleAt hp_23 1029938430 1757016716 (by decide)
  have hp_25 : PowerAt 50534664 1817679446 626272646 := doubleAt hp_24 1817679446 626272646 (by decide)
  have hp_26 : PowerAt 101069328 1692523784 1031408178 := doubleAt hp_25 1692523784 1031408178 (by decide)
  have hp_27 : PowerAt 202138656 751997010 1778818155 := doubleAt hp_26 751997010 1778818155 (by decide)
  have hp_28 : PowerAt 404277312 791474108 235009246 := doubleAt hp_27 791474108 235009246 (by decide)
  have hp_29 : PowerAt 808554624 1158104008 1958309811 := doubleAt hp_28 1158104008 1958309811 (by decide)
  exact fibre 156419 hp_29 (by decide)
theorem tGeom_2 :
    fibrePt (transferOrd ⟨2, by decide⟩) = ((641844799 : M), (1779060813 : M)) ∧
    lineX (transferOrd ⟨2, by decide⟩).1 = (166028805 : M) ∧
    lineY (transferOrd ⟨2, by decide⟩).1 = (2016953209 : M) ∧
    lineZ (transferOrd ⟨2, by decide⟩).1 = (280736545 : M) ∧
    zNode (transferOrd ⟨2, by decide⟩).1 = (595219598 : M) := by
  have hu : (Exchange.line (transferOrd ⟨2, by decide⟩)).val = 156416 := by decide
  have hlo : (Exchange.line ((transferOrd ⟨2, by decide⟩).1, 0)).val = 156416 := by decide
  have hhi : (Exchange.line ((transferOrd ⟨2, by decide⟩).1, 3)).val = 156419 := by decide
  have hpt : fibrePt (transferOrd ⟨2, by decide⟩) = ((641844799 : M), (1779060813 : M)) :=
    fibrePt_of_factored _ (by rw [hu]; exact tFact_lo_2)
  have hlx : lineX (transferOrd ⟨2, by decide⟩).1 = (166028805 : M) :=
    (lineX_of_factored _ (by rw [hlo]; exact tFact_lo_2)).trans (by decide)
  have hly : lineY (transferOrd ⟨2, by decide⟩).1 = (2016953209 : M) :=
    (lineY_of_factored _ (by rw [hhi]; exact tFact_hi_2)).trans (by decide)
  have hlz : lineZ (transferOrd ⟨2, by decide⟩).1 = (280736545 : M) :=
    (lineZ_of_lineX _ hlx).trans (by decide)
  have hzn : zNode (transferOrd ⟨2, by decide⟩).1 = (595219598 : M) :=
    (zNode_of_lineZ _ hlz).trans (by decide)
  exact ⟨hpt, hlx, hly, hlz, hzn⟩

private theorem tGoodRow_2 :
    GoodRow (transferOrd ⟨2, by decide⟩) (fun k => Run.hint tProof ⟨2, by decide⟩ k) := by
  have hu : (Exchange.line (transferOrd ⟨2, by decide⟩)).val = 156416 := by decide
  have hlo : (Exchange.line ((transferOrd ⟨2, by decide⟩).1, 0)).val = 156416 := by decide
  have hhi : (Exchange.line ((transferOrd ⟨2, by decide⟩).1, 3)).val = 156419 := by decide
  have hw : (fun k => Run.hint tProof ⟨2, by decide⟩ k) = row 906052962 628793023 2057016700 1356550865 710821146 := by
    funext k; fin_cases k
    · exact tHints_2.1
    · exact tHints_2.2.1
    · exact tHints_2.2.2.1
    · exact tHints_2.2.2.2.1
    · exact tHints_2.2.2.2.2
  rw [hw]
  refine verifyRow (transferOrd ⟨2, by decide⟩) _ (by rw [hu]; exact tFact_lo_2)
    (by rw [hlo]; exact tFact_lo_2) (by rw [hhi]; exact tFact_hi_2) ?_
  intro k; fin_cases k <;> exact ⟨by decide, by decide⟩

private theorem tFact_lo_3 : V2.ZK.Honest.Trial.Domain.factored 2014484 = point 679107659 1788047944 := by
  have hp_0 : PowerAt 1 2 1268011823 := seed
  have hp_1 : PowerAt 2 7 777079998 := doubleAt hp_0 7 777079998 (by decide)
  have hp_2 : PowerAt 5 362 873982426 := oddAt hp_1 362 873982426 (by decide)
  have hp_3 : PowerAt 10 262087 1403084206 := doubleAt hp_2 262087 1403084206 (by decide)
  have hp_4 : PowerAt 20 2087721376 798589519 := doubleAt hp_3 2087721376 798589519 (by decide)
  have hp_5 : PowerAt 40 1326739366 1694702828 := doubleAt hp_4 1326739366 1694702828 (by decide)
  have hp_6 : PowerAt 81 1283630603 1419035398 := oddAt hp_5 1283630603 1419035398 (by decide)
  have hp_7 : PowerAt 162 154394112 954850232 := doubleAt hp_6 154394112 954850232 (by decide)
  have hp_8 : PowerAt 325 877962113 214735620 := oddAt hp_7 877962113 214735620 (by decide)
  have hp_9 : PowerAt 651 1446525287 2072716135 := oddAt hp_8 1446525287 2072716135 (by decide)
  have hp_10 : PowerAt 1303 1527882092 696332031 := oddAt hp_9 1527882092 696332031 (by decide)
  have hp_11 : PowerAt 2607 439269771 1665904160 := oddAt hp_10 439269771 1665904160 (by decide)
  have hp_12 : PowerAt 5214 1804762062 1912116160 := doubleAt hp_11 1804762062 1912116160 (by decide)
  have hp_13 : PowerAt 10429 1259718869 202880938 := oddAt hp_12 1259718869 202880938 (by decide)
  have hp_14 : PowerAt 20858 353769615 2055547353 := doubleAt hp_13 353769615 2055547353 (by decide)
  have hp_15 : PowerAt 41717 621094965 1340175777 := oddAt hp_14 621094965 1340175777 (by decide)
  have hp_16 : PowerAt 83435 1180386128 1862110315 := oddAt hp_15 1180386128 1862110315 (by decide)
  have hp_17 : PowerAt 166871 347620028 339231980 := oddAt hp_16 347620028 339231980 (by decide)
  have hp_18 : PowerAt 333743 292136815 2140062589 := oddAt hp_17 292136815 2140062589 (by decide)
  have hp_19 : PowerAt 667486 232575903 2048465985 := doubleAt hp_18 232575903 2048465985 (by decide)
  have hp_20 : PowerAt 1334973 240579722 2125917056 := oddAt hp_19 240579722 2125917056 (by decide)
  have hp_21 : PowerAt 2669946 534066664 612766587 := doubleAt hp_20 534066664 612766587 (by decide)
  have hp_22 : PowerAt 5339892 1856575234 2112674651 := doubleAt hp_21 1856575234 2112674651 (by decide)
  have hp_23 : PowerAt 10679784 1958852060 855610154 := doubleAt hp_22 1958852060 855610154 (by decide)
  have hp_24 : PowerAt 21359568 47327149 1606150798 := doubleAt hp_23 47327149 1606150798 (by decide)
  have hp_25 : PowerAt 42719136 605301344 849511219 := doubleAt hp_24 605301344 849511219 (by decide)
  have hp_26 : PowerAt 85438272 1616772613 1098023004 := doubleAt hp_25 1616772613 1098023004 (by decide)
  have hp_27 : PowerAt 170876544 679107659 1788047944 := doubleAt hp_26 679107659 1788047944 (by decide)
  exact fibre 2014484 hp_27 (by decide)
private theorem tFact_hi_3 : V2.ZK.Honest.Trial.Domain.factored 2014487 = point 184467993 414575858 := by
  have hp_0 : PowerAt 1 2 1268011823 := seed
  have hp_1 : PowerAt 3 26 1840308169 := oddAt hp_0 26 1840308169 (by decide)
  have hp_2 : PowerAt 7 5042 1805511207 := oddAt hp_1 5042 1805511207 (by decide)
  have hp_3 : PowerAt 14 50843527 408652122 := doubleAt hp_2 50843527 408652122 (by decide)
  have hp_4 : PowerAt 29 782111509 2035208250 := oddAt hp_3 782111509 2035208250 (by decide)
  have hp_5 : PowerAt 58 1487208781 1372260843 := doubleAt hp_4 1487208781 1372260843 (by decide)
  have hp_6 : PowerAt 116 894357328 342875169 := doubleAt hp_5 894357328 342875169 (by decide)
  have hp_7 : PowerAt 232 1705761383 185122675 := doubleAt hp_6 1705761383 185122675 (by decide)
  have hp_8 : PowerAt 465 1008240277 931344425 := oddAt hp_7 1008240277 931344425 (by decide)
  have hp_9 : PowerAt 930 1842260782 1760640718 := doubleAt hp_8 1842260782 1760640718 (by decide)
  have hp_10 : PowerAt 1861 332589901 783654779 := oddAt hp_9 332589901 783654779 (by decide)
  have hp_11 : PowerAt 3723 747292025 1921614635 := oddAt hp_10 747292025 1921614635 (by decide)
  have hp_12 : PowerAt 7447 131712008 341748732 := oddAt hp_11 131712008 341748732 (by decide)
  have hp_13 : PowerAt 14895 236317901 1682911979 := oddAt hp_12 236317901 1682911979 (by decide)
  have hp_14 : PowerAt 29790 1148376941 1364886691 := doubleAt hp_13 1148376941 1364886691 (by decide)
  have hp_15 : PowerAt 59581 1917896914 963826525 := oddAt hp_14 1917896914 963826525 (by decide)
  have hp_16 : PowerAt 119162 499239405 2137071837 := doubleAt hp_15 499239405 2137071837 (by decide)
  have hp_17 : PowerAt 238325 1906045700 1230718100 := oddAt hp_16 1906045700 1230718100 (by decide)
  have hp_18 : PowerAt 476651 346997069 175859993 := oddAt hp_17 346997069 175859993 (by decide)
  have hp_19 : PowerAt 953303 2082794732 716492363 := oddAt hp_18 2082794732 716492363 (by decide)
  have hp_20 : PowerAt 1906607 1268501958 1376402301 := oddAt hp_19 1268501958 1376402301 (by decide)
  have hp_21 : PowerAt 3813214 128454619 1935928737 := doubleAt hp_20 128454619 1935928737 (by decide)
  have hp_22 : PowerAt 7626429 336282816 554732024 := oddAt hp_21 336282816 554732024 (by decide)
  have hp_23 : PowerAt 15252858 2083794162 130396538 := doubleAt hp_22 2083794162 130396538 (by decide)
  have hp_24 : PowerAt 30505716 1702003259 2137708697 := doubleAt hp_23 1702003259 2137708697 (by decide)
  have hp_25 : PowerAt 61011432 979774237 729272817 := doubleAt hp_24 979774237 729272817 (by decide)
  have hp_26 : PowerAt 122022864 1107776463 1096974619 := doubleAt hp_25 1107776463 1096974619 (by decide)
  have hp_27 : PowerAt 244045728 497213555 1542675763 := doubleAt hp_26 497213555 1542675763 (by decide)
  have hp_28 : PowerAt 488091456 1449402684 752829578 := doubleAt hp_27 1449402684 752829578 (by decide)
  have hp_29 : PowerAt 976182912 184467993 414575858 := doubleAt hp_28 184467993 414575858 (by decide)
  exact fibre 2014487 hp_29 (by decide)
private theorem tFact_u_3 : V2.ZK.Honest.Trial.Domain.factored 2014486 = point 1732907789 184467993 := by
  have hp_0 : PowerAt 1 2 1268011823 := seed
  have hp_1 : PowerAt 3 26 1840308169 := oddAt hp_0 26 1840308169 (by decide)
  have hp_2 : PowerAt 6 1351 1206744320 := doubleAt hp_1 1351 1206744320 (by decide)
  have hp_3 : PowerAt 13 13623482 287907154 := oddAt hp_2 13623482 287907154 (by decide)
  have hp_4 : PowerAt 26 1680257403 1306646628 := doubleAt hp_3 1680257403 1306646628 (by decide)
  have hp_5 : PowerAt 52 601334839 2077241415 := doubleAt hp_4 601334839 2077241415 (by decide)
  have hp_6 : PowerAt 104 595835346 937999867 := doubleAt hp_5 595835346 937999867 (by decide)
  have hp_7 : PowerAt 209 1797275270 153051719 := oddAt hp_6 1797275270 153051719 (by decide)
  have hp_8 : PowerAt 418 484064663 997873469 := doubleAt hp_7 484064663 997873469 (by decide)
  have hp_9 : PowerAt 837 1759986794 1253812635 := oddAt hp_8 1759986794 1253812635 (by decide)
  have hp_10 : PowerAt 1675 844099992 1202276966 := oddAt hp_9 844099992 1202276966 (by decide)
  have hp_11 : PowerAt 3351 1610150308 259449810 := oddAt hp_10 1610150308 259449810 (by decide)
  have hp_12 : PowerAt 6703 1343201226 1116231184 := oddAt hp_11 1343201226 1116231184 (by decide)
  have hp_13 : PowerAt 13406 519580177 1126849253 := doubleAt hp_12 519580177 1126849253 (by decide)
  have hp_14 : PowerAt 26813 990544356 2142071907 := oddAt hp_13 990544356 2142071907 (by decide)
  have hp_15 : PowerAt 53626 904300373 1135193213 := doubleAt hp_14 904300373 1135193213 (by decide)
  have hp_16 : PowerAt 107253 917235603 319581909 := oddAt hp_15 917235603 319581909 (by decide)
  have hp_17 : PowerAt 214507 1260322538 520919969 := oddAt hp_16 1260322538 520919969 (by decide)
  have hp_18 : PowerAt 429015 1241114682 1631073028 := oddAt hp_17 1241114682 1631073028 (by decide)
  have hp_19 : PowerAt 858031 1606041705 1194459776 := oddAt hp_18 1606041705 1194459776 (by decide)
  have hp_20 : PowerAt 1716062 1019241312 1958967732 := doubleAt hp_19 1019241312 1958967732 (by decide)
  have hp_21 : PowerAt 3432125 1140380468 1651964288 := oddAt hp_20 1140380468 1651964288 (by decide)
  have hp_22 : PowerAt 6864250 2116961979 1882307369 := doubleAt hp_21 2116961979 1882307369 (by decide)
  have hp_23 : PowerAt 13728500 507769129 384885277 := doubleAt hp_22 507769129 384885277 (by decide)
  have hp_24 : PowerAt 27457000 60320600 350899174 := doubleAt hp_23 60320600 350899174 (by decide)
  have hp_25 : PowerAt 54914000 1798902157 1121140023 := doubleAt hp_24 1798902157 1121140023 (by decide)
  have hp_26 : PowerAt 109828000 329192677 1464171876 := doubleAt hp_25 329192677 1464171876 (by decide)
  have hp_27 : PowerAt 219656000 1851337092 853771075 := doubleAt hp_26 1851337092 853771075 (by decide)
  have hp_28 : PowerAt 439312000 1732907789 184467993 := doubleAt hp_27 1732907789 184467993 (by decide)
  exact fibre 2014486 hp_28 (by decide)
theorem tGeom_3 :
    fibrePt (transferOrd ⟨3, by decide⟩) = ((1732907789 : M), (184467993 : M)) ∧
    lineX (transferOrd ⟨3, by decide⟩).1 = (723376447 : M) ∧
    lineY (transferOrd ⟨3, by decide⟩).1 = (1668243359 : M) ∧
    lineZ (transferOrd ⟨3, by decide⟩).1 = (1380967641 : M) ∧
    zNode (transferOrd ⟨3, by decide⟩).1 = (115318282 : M) := by
  have hu : (Exchange.line (transferOrd ⟨3, by decide⟩)).val = 2014486 := by decide
  have hlo : (Exchange.line ((transferOrd ⟨3, by decide⟩).1, 0)).val = 2014484 := by decide
  have hhi : (Exchange.line ((transferOrd ⟨3, by decide⟩).1, 3)).val = 2014487 := by decide
  have hpt : fibrePt (transferOrd ⟨3, by decide⟩) = ((1732907789 : M), (184467993 : M)) :=
    fibrePt_of_factored _ (by rw [hu]; exact tFact_u_3)
  have hlx : lineX (transferOrd ⟨3, by decide⟩).1 = (723376447 : M) :=
    (lineX_of_factored _ (by rw [hlo]; exact tFact_lo_3)).trans (by decide)
  have hly : lineY (transferOrd ⟨3, by decide⟩).1 = (1668243359 : M) :=
    (lineY_of_factored _ (by rw [hhi]; exact tFact_hi_3)).trans (by decide)
  have hlz : lineZ (transferOrd ⟨3, by decide⟩).1 = (1380967641 : M) :=
    (lineZ_of_lineX _ hlx).trans (by decide)
  have hzn : zNode (transferOrd ⟨3, by decide⟩).1 = (115318282 : M) :=
    (zNode_of_lineZ _ hlz).trans (by decide)
  exact ⟨hpt, hlx, hly, hlz, hzn⟩

private theorem tGoodRow_3 :
    GoodRow (transferOrd ⟨3, by decide⟩) (fun k => Run.hint tProof ⟨3, by decide⟩ k) := by
  have hu : (Exchange.line (transferOrd ⟨3, by decide⟩)).val = 2014486 := by decide
  have hlo : (Exchange.line ((transferOrd ⟨3, by decide⟩).1, 0)).val = 2014484 := by decide
  have hhi : (Exchange.line ((transferOrd ⟨3, by decide⟩).1, 3)).val = 2014487 := by decide
  have hw : (fun k => Run.hint tProof ⟨3, by decide⟩ k) = row 1784176915 816602469 1062517215 1627365961 69243045 := by
    funext k; fin_cases k
    · exact tHints_3.1
    · exact tHints_3.2.1
    · exact tHints_3.2.2.1
    · exact tHints_3.2.2.2.1
    · exact tHints_3.2.2.2.2
  rw [hw]
  refine verifyRow (transferOrd ⟨3, by decide⟩) _ (by rw [hu]; exact tFact_u_3)
    (by rw [hlo]; exact tFact_lo_3) (by rw [hhi]; exact tFact_hi_3) ?_
  intro k; fin_cases k <;> exact ⟨by decide, by decide⟩

private theorem tFact_lo_4 : V2.ZK.Honest.Trial.Domain.factored 195144 = point 1375307257 253092479 := by
  have hp_0 : PowerAt 1 2 1268011823 := seed
  have hp_1 : PowerAt 2 7 777079998 := doubleAt hp_0 7 777079998 (by decide)
  have hp_2 : PowerAt 4 97 141701737 := doubleAt hp_1 97 141701737 (by decide)
  have hp_3 : PowerAt 9 70226 780854355 := oddAt hp_2 70226 780854355 (by decide)
  have hp_4 : PowerAt 18 1273447563 566016170 := doubleAt hp_3 1273447563 566016170 (by decide)
  have hp_5 : PowerAt 36 1215140682 1809443407 := doubleAt hp_4 1215140682 1809443407 (by decide)
  have hp_6 : PowerAt 73 1859610645 698599623 := oddAt hp_5 1859610645 698599623 (by decide)
  have hp_7 : PowerAt 146 1394961978 1918912426 := doubleAt hp_6 1394961978 1918912426 (by decide)
  have hp_8 : PowerAt 293 544209909 805215206 := oddAt hp_7 544209909 805215206 (by decide)
  have hp_9 : PowerAt 587 16068104 1182384546 := oddAt hp_8 16068104 1182384546 (by decide)
  have hp_10 : PowerAt 1175 96159674 1148261421 := oddAt hp_9 96159674 1148261421 (by decide)
  have hp_11 : PowerAt 2351 534397976 1117469881 := oddAt hp_10 534397976 1117469881 (by decide)
  have hp_12 : PowerAt 4703 582034971 1363698099 := oddAt hp_11 582034971 1363698099 (by decide)
  have hp_13 : PowerAt 9406 1490169988 1943744572 := doubleAt hp_12 1490169988 1943744572 (by decide)
  have hp_14 : PowerAt 18813 162156344 1941006353 := oddAt hp_13 162156344 1941006353 (by decide)
  have hp_15 : PowerAt 37626 2134696955 367318659 := doubleAt hp_14 2134696955 367318659 (by decide)
  have hp_16 : PowerAt 75252 1649677037 1981277460 := doubleAt hp_15 1649677037 1981277460 (by decide)
  have hp_17 : PowerAt 150504 1492010809 1594142744 := doubleAt hp_16 1492010809 1594142744 (by decide)
  have hp_18 : PowerAt 301008 1596723296 1517023230 := doubleAt hp_17 1596723296 1517023230 (by decide)
  have hp_19 : PowerAt 602017 827811125 1915629341 := oddAt hp_18 827811125 1915629341 (by decide)
  have hp_20 : PowerAt 1204034 505152578 805940076 := doubleAt hp_19 505152578 805940076 (by decide)
  have hp_21 : PowerAt 2408068 1529778760 2022790007 := doubleAt hp_20 1529778760 2022790007 (by decide)
  have hp_22 : PowerAt 4816136 752155232 1501367717 := doubleAt hp_21 752155232 1501367717 (by decide)
  have hp_23 : PowerAt 9632272 1730602241 1818772853 := doubleAt hp_22 1730602241 1818772853 (by decide)
  have hp_24 : PowerAt 19264544 1418648768 1485409923 := doubleAt hp_23 1418648768 1485409923 (by decide)
  have hp_25 : PowerAt 38529088 913138270 1100290595 := doubleAt hp_24 913138270 1100290595 (by decide)
  have hp_26 : PowerAt 77058176 1375307257 253092479 := doubleAt hp_25 1375307257 253092479 (by decide)
  exact fibre 195144 hp_26 (by decide)
private theorem tFact_hi_4 : V2.ZK.Honest.Trial.Domain.factored 195147 = point 776125724 1271111408 := by
  have hp_0 : PowerAt 1 2 1268011823 := seed
  have hp_1 : PowerAt 3 26 1840308169 := oddAt hp_0 26 1840308169 (by decide)
  have hp_2 : PowerAt 6 1351 1206744320 := doubleAt hp_1 1351 1206744320 (by decide)
  have hp_3 : PowerAt 13 13623482 287907154 := oddAt hp_2 13623482 287907154 (by decide)
  have hp_4 : PowerAt 26 1680257403 1306646628 := doubleAt hp_3 1680257403 1306646628 (by decide)
  have hp_5 : PowerAt 52 601334839 2077241415 := doubleAt hp_4 601334839 2077241415 (by decide)
  have hp_6 : PowerAt 105 244648141 849348041 := oddAt hp_5 244648141 849348041 (by decide)
  have hp_7 : PowerAt 210 1496414007 1479063729 := doubleAt hp_6 1496414007 1479063729 (by decide)
  have hp_8 : PowerAt 420 762451310 2110959177 := doubleAt hp_7 762451310 2110959177 (by decide)
  have hp_9 : PowerAt 841 227782331 1366495997 := oddAt hp_8 227782331 1366495997 (by decide)
  have hp_10 : PowerAt 1682 1122684149 2109930535 := doubleAt hp_9 1122684149 2109930535 (by decide)
  have hp_11 : PowerAt 3365 857597619 1231664022 := oddAt hp_10 857597619 1231664022 (by decide)
  have hp_12 : PowerAt 6731 1438485880 1323712539 := oddAt hp_11 1438485880 1323712539 (by decide)
  have hp_13 : PowerAt 13463 1276001140 1525917930 := oddAt hp_12 1276001140 1525917930 (by decide)
  have hp_14 : PowerAt 26927 682324025 1704400424 := oddAt hp_13 682324025 1704400424 (by decide)
  have hp_15 : PowerAt 53855 1162091682 1644212450 := oddAt hp_14 1162091682 1644212450 (by decide)
  have hp_16 : PowerAt 107710 1702810433 1706187088 := doubleAt hp_15 1702810433 1706187088 (by decide)
  have hp_17 : PowerAt 215421 1311242601 544212072 := oddAt hp_16 1311242601 544212072 (by decide)
  have hp_18 : PowerAt 430842 963142409 1673704794 := doubleAt hp_17 963142409 1673704794 (by decide)
  have hp_19 : PowerAt 861684 1925089099 1653636254 := doubleAt hp_18 1925089099 1653636254 (by decide)
  have hp_20 : PowerAt 1723368 459364642 123106269 := doubleAt hp_19 459364642 123106269 (by decide)
  have hp_21 : PowerAt 3446736 961546318 2116293332 := doubleAt hp_20 961546318 2116293332 (by decide)
  have hp_22 : PowerAt 6893473 131931052 589434237 := oddAt hp_21 131931052 589434237 (by decide)
  have hp_23 : PowerAt 13786946 1692586255 146643001 := doubleAt hp_22 1692586255 146643001 (by decide)
  have hp_24 : PowerAt 27573892 561180392 1932533909 := doubleAt hp_23 561180392 1932533909 (by decide)
  have hp_25 : PowerAt 55147784 2091104580 1857537683 := doubleAt hp_24 2091104580 1857537683 (by decide)
  have hp_26 : PowerAt 110295568 403883230 225657189 := doubleAt hp_25 403883230 225657189 (by decide)
  have hp_27 : PowerAt 220591136 1447524910 2001419643 := doubleAt hp_26 1447524910 2001419643 (by decide)
  have hp_28 : PowerAt 441182272 1140336823 1957669383 := doubleAt hp_27 1140336823 1957669383 (by decide)
  have hp_29 : PowerAt 882364544 776125724 1271111408 := doubleAt hp_28 776125724 1271111408 (by decide)
  exact fibre 195147 hp_29 (by decide)
theorem tGeom_4 :
    fibrePt (transferOrd ⟨4, by decide⟩) = ((1375307257 : M), (253092479 : M)) ∧
    lineX (transferOrd ⟨4, by decide⟩).1 = (1442627671 : M) ∧
    lineY (transferOrd ⟨4, by decide⟩).1 = (1572137871 : M) ∧
    lineZ (transferOrd ⟨4, by decide⟩).1 = (1998356533 : M) ∧
    zNode (transferOrd ⟨4, by decide⟩).1 = (21503849 : M) := by
  have hu : (Exchange.line (transferOrd ⟨4, by decide⟩)).val = 195144 := by decide
  have hlo : (Exchange.line ((transferOrd ⟨4, by decide⟩).1, 0)).val = 195144 := by decide
  have hhi : (Exchange.line ((transferOrd ⟨4, by decide⟩).1, 3)).val = 195147 := by decide
  have hpt : fibrePt (transferOrd ⟨4, by decide⟩) = ((1375307257 : M), (253092479 : M)) :=
    fibrePt_of_factored _ (by rw [hu]; exact tFact_lo_4)
  have hlx : lineX (transferOrd ⟨4, by decide⟩).1 = (1442627671 : M) :=
    (lineX_of_factored _ (by rw [hlo]; exact tFact_lo_4)).trans (by decide)
  have hly : lineY (transferOrd ⟨4, by decide⟩).1 = (1572137871 : M) :=
    (lineY_of_factored _ (by rw [hhi]; exact tFact_hi_4)).trans (by decide)
  have hlz : lineZ (transferOrd ⟨4, by decide⟩).1 = (1998356533 : M) :=
    (lineZ_of_lineX _ hlx).trans (by decide)
  have hzn : zNode (transferOrd ⟨4, by decide⟩).1 = (21503849 : M) :=
    (zNode_of_lineZ _ hlz).trans (by decide)
  exact ⟨hpt, hlx, hly, hlz, hzn⟩

private theorem tGoodRow_4 :
    GoodRow (transferOrd ⟨4, by decide⟩) (fun k => Run.hint tProof ⟨4, by decide⟩ k) := by
  have hu : (Exchange.line (transferOrd ⟨4, by decide⟩)).val = 195144 := by decide
  have hlo : (Exchange.line ((transferOrd ⟨4, by decide⟩).1, 0)).val = 195144 := by decide
  have hhi : (Exchange.line ((transferOrd ⟨4, by decide⟩).1, 3)).val = 195147 := by decide
  have hw : (fun k => Run.hint tProof ⟨4, by decide⟩ k) = row 171309644 1945206720 725795190 1623615526 1360074860 := by
    funext k; fin_cases k
    · exact tHints_4.1
    · exact tHints_4.2.1
    · exact tHints_4.2.2.1
    · exact tHints_4.2.2.2.1
    · exact tHints_4.2.2.2.2
  rw [hw]
  refine verifyRow (transferOrd ⟨4, by decide⟩) _ (by rw [hu]; exact tFact_lo_4)
    (by rw [hlo]; exact tFact_lo_4) (by rw [hhi]; exact tFact_hi_4) ?_
  intro k; fin_cases k <;> exact ⟨by decide, by decide⟩

private theorem tFact_lo_5 : V2.ZK.Honest.Trial.Domain.factored 1233700 = point 365144517 1143274175 := by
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
  have hp_12 : PowerAt 4709 987060840 1122210008 := oddAt hp_11 987060840 1122210008 (by decide)
  have hp_13 : PowerAt 9419 2024172899 1351918557 := oddAt hp_12 2024172899 1351918557 (by decide)
  have hp_14 : PowerAt 18838 431272846 822422896 := doubleAt hp_13 431272846 822422896 (by decide)
  have hp_15 : PowerAt 37677 2109032972 2021059454 := oddAt hp_14 2109032972 2021059454 (by decide)
  have hp_16 : PowerAt 75354 2075134950 68447094 := doubleAt hp_15 2075134950 68447094 (by decide)
  have hp_17 : PowerAt 150708 816166726 1141879672 := doubleAt hp_16 816166726 1141879672 (by decide)
  have hp_18 : PowerAt 301417 2001961415 650158629 := oddAt hp_17 2001961415 650158629 (by decide)
  have hp_19 : PowerAt 602834 874727668 891559274 := doubleAt hp_18 874727668 891559274 (by decide)
  have hp_20 : PowerAt 1205669 1823385488 1673365565 := oddAt hp_19 1823385488 1673365565 (by decide)
  have hp_21 : PowerAt 2411338 594129959 1363468533 := doubleAt hp_20 594129959 1363468533 (by decide)
  have hp_22 : PowerAt 4822676 1965164416 1397159792 := doubleAt hp_21 1965164416 1397159792 (by decide)
  have hp_23 : PowerAt 9645352 1389428100 1521062863 := doubleAt hp_22 1389428100 1521062863 (by decide)
  have hp_24 : PowerAt 19290704 1850117173 1857611547 := doubleAt hp_23 1850117173 1857611547 (by decide)
  have hp_25 : PowerAt 38581408 1234097580 1793135410 := doubleAt hp_24 1234097580 1793135410 (by decide)
  have hp_26 : PowerAt 77162816 2128244054 1924284748 := doubleAt hp_25 2128244054 1924284748 (by decide)
  have hp_27 : PowerAt 154325632 365144517 1143274175 := doubleAt hp_26 365144517 1143274175 (by decide)
  exact fibre 1233700 hp_27 (by decide)
private theorem tFact_hi_5 : V2.ZK.Honest.Trial.Domain.factored 1233703 = point 679292513 767403543 := by
  have hp_0 : PowerAt 1 2 1268011823 := seed
  have hp_1 : PowerAt 3 26 1840308169 := oddAt hp_0 26 1840308169 (by decide)
  have hp_2 : PowerAt 7 5042 1805511207 := oddAt hp_1 5042 1805511207 (by decide)
  have hp_3 : PowerAt 14 50843527 408652122 := doubleAt hp_2 50843527 408652122 (by decide)
  have hp_4 : PowerAt 28 1465904841 1488825434 := doubleAt hp_3 1465904841 1488825434 (by decide)
  have hp_5 : PowerAt 57 1324336507 1510176907 := oddAt hp_4 1324336507 1510176907 (by decide)
  have hp_6 : PowerAt 114 1901921750 225130802 := doubleAt hp_5 1901921750 225130802 (by decide)
  have hp_7 : PowerAt 228 470360473 1771595164 := doubleAt hp_6 470360473 1771595164 (by decide)
  have hp_8 : PowerAt 457 618581785 1299048615 := oddAt hp_7 618581785 1299048615 (by decide)
  have hp_9 : PowerAt 915 305810334 1738810476 := oddAt hp_8 305810334 1738810476 (by decide)
  have hp_10 : PowerAt 1830 688712361 1785253571 := doubleAt hp_9 688712361 1785253571 (by decide)
  have hp_11 : PowerAt 3660 204953189 887494586 := doubleAt hp_10 204953189 887494586 (by decide)
  have hp_12 : PowerAt 7321 33672436 2009454672 := oddAt hp_11 33672436 2009454672 (by decide)
  have hp_13 : PowerAt 14642 470527483 373646825 := doubleAt hp_12 470527483 373646825 (by decide)
  have hp_14 : PowerAt 29285 1848359481 1610748248 := oddAt hp_13 1848359481 1610748248 (by decide)
  have hp_15 : PowerAt 58571 864382792 264909944 := oddAt hp_14 864382792 264909944 (by decide)
  have hp_16 : PowerAt 117142 735627277 480485625 := doubleAt hp_15 735627277 480485625 (by decide)
  have hp_17 : PowerAt 234285 2032705379 619541822 := oddAt hp_16 2032705379 619541822 (by decide)
  have hp_18 : PowerAt 468570 1974859017 211031038 := doubleAt hp_17 1974859017 211031038 (by decide)
  have hp_19 : PowerAt 937140 520602077 1492912985 := doubleAt hp_18 520602077 1492912985 (by decide)
  have hp_20 : PowerAt 1874281 510041616 13245470 := oddAt hp_19 510041616 13245470 (by decide)
  have hp_21 : PowerAt 3748562 991976119 71339262 := doubleAt hp_20 991976119 71339262 (by decide)
  have hp_22 : PowerAt 7497125 836741083 632438399 := oddAt hp_21 836741083 632438399 (by decide)
  have hp_23 : PowerAt 14994250 235958608 690148115 := doubleAt hp_22 235958608 690148115 (by decide)
  have hp_24 : PowerAt 29988500 996583371 1938088341 := doubleAt hp_23 996583371 1938088341 (by decide)
  have hp_25 : PowerAt 59977000 580837368 1862398696 := doubleAt hp_24 580837368 1862398696 (by decide)
  have hp_26 : PowerAt 119954000 1188976859 727935956 := doubleAt hp_25 1188976859 727935956 (by decide)
  have hp_27 : PowerAt 239908000 1271922057 972535747 := doubleAt hp_26 1271922057 972535747 (by decide)
  have hp_28 : PowerAt 479816000 1662665930 1616825064 := doubleAt hp_27 1662665930 1616825064 (by decide)
  have hp_29 : PowerAt 959632000 679292513 767403543 := doubleAt hp_28 679292513 767403543 (by decide)
  exact fibre 1233703 hp_29 (by decide)
theorem tGeom_5 :
    fibrePt (transferOrd ⟨5, by decide⟩) = ((679292513 : M), (767403543 : M)) ∧
    lineX (transferOrd ⟨5, by decide⟩).1 = (1355686090 : M) ∧
    lineY (transferOrd ⟨5, by decide⟩).1 = (1608478803 : M) ∧
    lineZ (transferOrd ⟨5, by decide⟩).1 = (2023499939 : M) ∧
    zNode (transferOrd ⟨5, by decide⟩).1 = (495043836 : M) := by
  have hu : (Exchange.line (transferOrd ⟨5, by decide⟩)).val = 1233703 := by decide
  have hlo : (Exchange.line ((transferOrd ⟨5, by decide⟩).1, 0)).val = 1233700 := by decide
  have hhi : (Exchange.line ((transferOrd ⟨5, by decide⟩).1, 3)).val = 1233703 := by decide
  have hpt : fibrePt (transferOrd ⟨5, by decide⟩) = ((679292513 : M), (767403543 : M)) :=
    fibrePt_of_factored _ (by rw [hu]; exact tFact_hi_5)
  have hlx : lineX (transferOrd ⟨5, by decide⟩).1 = (1355686090 : M) :=
    (lineX_of_factored _ (by rw [hlo]; exact tFact_lo_5)).trans (by decide)
  have hly : lineY (transferOrd ⟨5, by decide⟩).1 = (1608478803 : M) :=
    (lineY_of_factored _ (by rw [hhi]; exact tFact_hi_5)).trans (by decide)
  have hlz : lineZ (transferOrd ⟨5, by decide⟩).1 = (2023499939 : M) :=
    (lineZ_of_lineX _ hlx).trans (by decide)
  have hzn : zNode (transferOrd ⟨5, by decide⟩).1 = (495043836 : M) :=
    (zNode_of_lineZ _ hlz).trans (by decide)
  exact ⟨hpt, hlx, hly, hlz, hzn⟩

private theorem tGoodRow_5 :
    GoodRow (transferOrd ⟨5, by decide⟩) (fun k => Run.hint tProof ⟨5, by decide⟩ k) := by
  have hu : (Exchange.line (transferOrd ⟨5, by decide⟩)).val = 1233703 := by decide
  have hlo : (Exchange.line ((transferOrd ⟨5, by decide⟩).1, 0)).val = 1233700 := by decide
  have hhi : (Exchange.line ((transferOrd ⟨5, by decide⟩).1, 3)).val = 1233703 := by decide
  have hw : (fun k => Run.hint tProof ⟨5, by decide⟩ k) = row 1745969629 525791655 1050174722 1883741841 1794313676 := by
    funext k; fin_cases k
    · exact tHints_5.1
    · exact tHints_5.2.1
    · exact tHints_5.2.2.1
    · exact tHints_5.2.2.2.1
    · exact tHints_5.2.2.2.2
  rw [hw]
  refine verifyRow (transferOrd ⟨5, by decide⟩) _ (by rw [hu]; exact tFact_hi_5)
    (by rw [hlo]; exact tFact_lo_5) (by rw [hhi]; exact tFact_hi_5) ?_
  intro k; fin_cases k <;> exact ⟨by decide, by decide⟩

private theorem tFact_lo_6 : V2.ZK.Honest.Trial.Domain.factored 1207688 = point 234436474 925171350 := by
  have hp_0 : PowerAt 1 2 1268011823 := seed
  have hp_1 : PowerAt 2 7 777079998 := doubleAt hp_0 7 777079998 (by decide)
  have hp_2 : PowerAt 4 97 141701737 := doubleAt hp_1 97 141701737 (by decide)
  have hp_3 : PowerAt 8 18817 1720333214 := doubleAt hp_2 18817 1720333214 (by decide)
  have hp_4 : PowerAt 17 495401635 1386042346 := oddAt hp_3 495401635 1386042346 (by decide)
  have hp_5 : PowerAt 35 1596944750 88648184 := oddAt hp_4 1596944750 88648184 (by decide)
  have hp_6 : PowerAt 70 115184242 829081638 := doubleAt hp_5 115184242 829081638 (by decide)
  have hp_7 : PowerAt 141 1089936147 199619290 := oddAt hp_6 1089936147 199619290 (by decide)
  have hp_8 : PowerAt 283 295176368 201131562 := oddAt hp_7 295176368 201131562 (by decide)
  have hp_9 : PowerAt 566 1735204805 896977394 := doubleAt hp_8 1735204805 896977394 (by decide)
  have hp_10 : PowerAt 1133 558980040 689560772 := oddAt hp_9 558980040 689560772 (by decide)
  have hp_11 : PowerAt 2267 623103100 2107855086 := oddAt hp_10 623103100 2107855086 (by decide)
  have hp_12 : PowerAt 4534 1611214996 892233750 := doubleAt hp_11 1611214996 892233750 (by decide)
  have hp_13 : PowerAt 9068 2002468397 101308534 := doubleAt hp_12 2002468397 101308534 (by decide)
  have hp_14 : PowerAt 18137 807072760 1956967390 := oddAt hp_13 807072760 1956967390 (by decide)
  have hp_15 : PowerAt 36274 300546509 1196738736 := doubleAt hp_14 300546509 1196738736 (by decide)
  have hp_16 : PowerAt 72548 1322811496 1887901251 := doubleAt hp_15 1322811496 1887901251 (by decide)
  have hp_17 : PowerAt 145097 616579173 2004686938 := oddAt hp_16 616579173 2004686938 (by decide)
  have hp_18 : PowerAt 290194 880794021 1887405113 := doubleAt hp_17 880794021 1887405113 (by decide)
  have hp_19 : PowerAt 580389 1847768113 1413688294 := oddAt hp_18 1847768113 1413688294 (by decide)
  have hp_20 : PowerAt 1160778 758726908 428565101 := doubleAt hp_19 758726908 428565101 (by decide)
  have hp_21 : PowerAt 2321556 1365419705 876028384 := doubleAt hp_20 1365419705 876028384 (by decide)
  have hp_22 : PowerAt 4643112 804204918 1770240273 := doubleAt hp_21 804204918 1770240273 (by decide)
  have hp_23 : PowerAt 9286224 330011490 1292645127 := doubleAt hp_22 330011490 1292645127 (by decide)
  have hp_24 : PowerAt 18572448 295112322 1291405448 := doubleAt hp_23 295112322 1291405448 (by decide)
  have hp_25 : PowerAt 37144896 1228052548 649359102 := doubleAt hp_24 1228052548 649359102 (by decide)
  have hp_26 : PowerAt 74289792 234436474 925171350 := doubleAt hp_25 234436474 925171350 (by decide)
  exact fibre 1207688 hp_26 (by decide)
private theorem tFact_hi_6 : V2.ZK.Honest.Trial.Domain.factored 1207691 = point 1670261035 1693956833 := by
  have hp_0 : PowerAt 1 2 1268011823 := seed
  have hp_1 : PowerAt 3 26 1840308169 := oddAt hp_0 26 1840308169 (by decide)
  have hp_2 : PowerAt 6 1351 1206744320 := doubleAt hp_1 1351 1206744320 (by decide)
  have hp_3 : PowerAt 13 13623482 287907154 := oddAt hp_2 13623482 287907154 (by decide)
  have hp_4 : PowerAt 26 1680257403 1306646628 := doubleAt hp_3 1680257403 1306646628 (by decide)
  have hp_5 : PowerAt 52 601334839 2077241415 := doubleAt hp_4 601334839 2077241415 (by decide)
  have hp_6 : PowerAt 104 595835346 937999867 := doubleAt hp_5 595835346 937999867 (by decide)
  have hp_7 : PowerAt 209 1797275270 153051719 := oddAt hp_6 1797275270 153051719 (by decide)
  have hp_8 : PowerAt 419 848499905 1850949985 := oddAt hp_7 848499905 1850949985 (by decide)
  have hp_9 : PowerAt 838 513840498 743723607 := doubleAt hp_8 513840498 743723607 (by decide)
  have hp_10 : PowerAt 1677 1983889569 1543251761 := oddAt hp_9 1983889569 1543251761 (by decide)
  have hp_11 : PowerAt 3355 1216864275 431400319 := oddAt hp_10 1216864275 431400319 (by decide)
  have hp_12 : PowerAt 6710 1653169012 198238805 := doubleAt hp_11 1653169012 198238805 (by decide)
  have hp_13 : PowerAt 13421 1760634192 662386970 := oddAt hp_12 1760634192 662386970 (by decide)
  have hp_14 : PowerAt 26843 910791319 1322027908 := oddAt hp_13 910791319 1322027908 (by decide)
  have hp_15 : PowerAt 53686 1915332115 1217286459 := doubleAt hp_14 1915332115 1217286459 (by decide)
  have hp_16 : PowerAt 107372 1598670224 1758153446 := doubleAt hp_15 1598670224 1758153446 (by decide)
  have hp_17 : PowerAt 214745 255532214 1539714788 := oddAt hp_16 255532214 1539714788 (by decide)
  have hp_18 : PowerAt 429490 702058197 1123795724 := doubleAt hp_17 702058197 1123795724 (by decide)
  have hp_19 : PowerAt 858980 1033784887 1801441819 := doubleAt hp_18 1033784887 1801441819 (by decide)
  have hp_20 : PowerAt 1717961 425332342 2125028144 := oddAt hp_19 425332342 2125028144 (by decide)
  have hp_21 : PowerAt 3435922 2040338123 2047193765 := doubleAt hp_20 2040338123 2047193765 (by decide)
  have hp_22 : PowerAt 6871845 106301023 1254217296 := oddAt hp_21 106301023 1254217296 (by decide)
  have hp_23 : PowerAt 13743690 2023342931 1460631392 := doubleAt hp_22 2023342931 1460631392 (by decide)
  have hp_24 : PowerAt 27487380 532490166 1488048834 := doubleAt hp_23 532490166 1488048834 (by decide)
  have hp_25 : PowerAt 54974760 159864910 629083673 := doubleAt hp_24 159864910 629083673 (by decide)
  have hp_26 : PowerAt 109949520 2061409941 1494282485 := doubleAt hp_25 2061409941 1494282485 (by decide)
  have hp_27 : PowerAt 219899040 1295272040 789644283 := doubleAt hp_26 1295272040 789644283 (by decide)
  have hp_28 : PowerAt 439798080 2056736111 617568205 := doubleAt hp_27 2056736111 617568205 (by decide)
  have hp_29 : PowerAt 879596160 1670261035 1693956833 := doubleAt hp_28 1670261035 1693956833 (by decide)
  exact fibre 1207691 hp_29 (by decide)
theorem tGeom_6 :
    fibrePt (transferOrd ⟨6, by decide⟩) = ((1670261035 : M), (1693956833 : M)) ∧
    lineX (transferOrd ⟨6, by decide⟩).1 = (968906052 : M) ∧
    lineY (transferOrd ⟨6, by decide⟩).1 = (58893718 : M) ∧
    lineZ (transferOrd ⟨6, by decide⟩).1 = (1223249408 : M) ∧
    zNode (transferOrd ⟨6, by decide⟩).1 = (2056798715 : M) := by
  have hu : (Exchange.line (transferOrd ⟨6, by decide⟩)).val = 1207691 := by decide
  have hlo : (Exchange.line ((transferOrd ⟨6, by decide⟩).1, 0)).val = 1207688 := by decide
  have hhi : (Exchange.line ((transferOrd ⟨6, by decide⟩).1, 3)).val = 1207691 := by decide
  have hpt : fibrePt (transferOrd ⟨6, by decide⟩) = ((1670261035 : M), (1693956833 : M)) :=
    fibrePt_of_factored _ (by rw [hu]; exact tFact_hi_6)
  have hlx : lineX (transferOrd ⟨6, by decide⟩).1 = (968906052 : M) :=
    (lineX_of_factored _ (by rw [hlo]; exact tFact_lo_6)).trans (by decide)
  have hly : lineY (transferOrd ⟨6, by decide⟩).1 = (58893718 : M) :=
    (lineY_of_factored _ (by rw [hhi]; exact tFact_hi_6)).trans (by decide)
  have hlz : lineZ (transferOrd ⟨6, by decide⟩).1 = (1223249408 : M) :=
    (lineZ_of_lineX _ hlx).trans (by decide)
  have hzn : zNode (transferOrd ⟨6, by decide⟩).1 = (2056798715 : M) :=
    (zNode_of_lineZ _ hlz).trans (by decide)
  exact ⟨hpt, hlx, hly, hlz, hzn⟩

private theorem tGoodRow_6 :
    GoodRow (transferOrd ⟨6, by decide⟩) (fun k => Run.hint tProof ⟨6, by decide⟩ k) := by
  have hu : (Exchange.line (transferOrd ⟨6, by decide⟩)).val = 1207691 := by decide
  have hlo : (Exchange.line ((transferOrd ⟨6, by decide⟩).1, 0)).val = 1207688 := by decide
  have hhi : (Exchange.line ((transferOrd ⟨6, by decide⟩).1, 3)).val = 1207691 := by decide
  have hw : (fun k => Run.hint tProof ⟨6, by decide⟩ k) = row 56038329 1907467975 1865246333 1215540599 195902373 := by
    funext k; fin_cases k
    · exact tHints_6.1
    · exact tHints_6.2.1
    · exact tHints_6.2.2.1
    · exact tHints_6.2.2.2.1
    · exact tHints_6.2.2.2.2
  rw [hw]
  refine verifyRow (transferOrd ⟨6, by decide⟩) _ (by rw [hu]; exact tFact_hi_6)
    (by rw [hlo]; exact tFact_lo_6) (by rw [hhi]; exact tFact_hi_6) ?_
  intro k; fin_cases k <;> exact ⟨by decide, by decide⟩

private theorem tFact_lo_7 : V2.ZK.Honest.Trial.Domain.factored 1072788 = point 1178607491 620853171 := by
  have hp_0 : PowerAt 1 2 1268011823 := seed
  have hp_1 : PowerAt 2 7 777079998 := doubleAt hp_0 7 777079998 (by decide)
  have hp_2 : PowerAt 5 362 873982426 := oddAt hp_1 362 873982426 (by decide)
  have hp_3 : PowerAt 10 262087 1403084206 := doubleAt hp_2 262087 1403084206 (by decide)
  have hp_4 : PowerAt 20 2087721376 798589519 := doubleAt hp_3 2087721376 798589519 (by decide)
  have hp_5 : PowerAt 41 2015439815 1268983748 := oddAt hp_4 2015439815 1268983748 (by decide)
  have hp_6 : PowerAt 82 588340926 1971636517 := doubleAt hp_5 588340926 1971636517 (by decide)
  have hp_7 : PowerAt 165 1912338015 1472102703 := oddAt hp_6 1912338015 1472102703 (by decide)
  have hp_8 : PowerAt 331 32296809 2102726368 := oddAt hp_7 32296809 2102726368 (by decide)
  have hp_9 : PowerAt 663 1747361050 1888718587 := oddAt hp_8 1747361050 1888718587 (by decide)
  have hp_10 : PowerAt 1327 1814026103 666131004 := oddAt hp_9 1814026103 666131004 (by decide)
  have hp_11 : PowerAt 2654 1325513131 383304981 := doubleAt hp_10 1325513131 383304981 (by decide)
  have hp_12 : PowerAt 5309 1894608967 1329805663 := oddAt hp_11 1894608967 1329805663 (by decide)
  have hp_13 : PowerAt 10618 816505151 792635159 := doubleAt hp_12 816505151 792635159 (by decide)
  have hp_14 : PowerAt 21236 1085912351 285592918 := doubleAt hp_13 1085912351 285592918 (by decide)
  have hp_15 : PowerAt 42472 1331378332 726042908 := doubleAt hp_14 1331378332 726042908 (by decide)
  have hp_16 : PowerAt 84944 155120614 293870065 := doubleAt hp_15 155120614 293870065 (by decide)
  have hp_17 : PowerAt 169888 1893914571 1205989739 := doubleAt hp_16 1893914571 1205989739 (by decide)
  have hp_18 : PowerAt 339777 691399505 653511717 := oddAt hp_17 691399505 653511717 (by decide)
  have hp_19 : PowerAt 679554 238608942 964304207 := doubleAt hp_18 238608942 964304207 (by decide)
  have hp_20 : PowerAt 1359109 201580942 578796327 := oddAt hp_19 201580942 578796327 (by decide)
  have hp_21 : PowerAt 2718218 1113541208 1578252269 := doubleAt hp_20 1113541208 1578252269 (by decide)
  have hp_22 : PowerAt 5436436 178459574 1280332014 := doubleAt hp_21 178459574 1280332014 (by decide)
  have hp_23 : PowerAt 10872872 676700280 569992988 := doubleAt hp_22 676700280 569992988 (by decide)
  have hp_24 : PowerAt 21745744 33024933 1756692253 := doubleAt hp_23 33024933 1756692253 (by decide)
  have hp_25 : PowerAt 43491488 917254256 1289652589 := doubleAt hp_24 917254256 1289652589 (by decide)
  have hp_26 : PowerAt 86982976 1846067968 509850515 := doubleAt hp_25 1846067968 509850515 (by decide)
  have hp_27 : PowerAt 173965952 1178607491 620853171 := doubleAt hp_26 1178607491 620853171 (by decide)
  exact fibre 1072788 hp_27 (by decide)
private theorem tFact_hi_7 : V2.ZK.Honest.Trial.Domain.factored 1072791 = point 739761857 879006910 := by
  have hp_0 : PowerAt 1 2 1268011823 := seed
  have hp_1 : PowerAt 3 26 1840308169 := oddAt hp_0 26 1840308169 (by decide)
  have hp_2 : PowerAt 7 5042 1805511207 := oddAt hp_1 5042 1805511207 (by decide)
  have hp_3 : PowerAt 14 50843527 408652122 := doubleAt hp_2 50843527 408652122 (by decide)
  have hp_4 : PowerAt 29 782111509 2035208250 := oddAt hp_3 782111509 2035208250 (by decide)
  have hp_5 : PowerAt 58 1487208781 1372260843 := doubleAt hp_4 1487208781 1372260843 (by decide)
  have hp_6 : PowerAt 116 894357328 342875169 := doubleAt hp_5 894357328 342875169 (by decide)
  have hp_7 : PowerAt 233 145382460 620920719 := oddAt hp_6 145382460 620920719 (by decide)
  have hp_8 : PowerAt 466 1124251816 63530739 := doubleAt hp_7 1124251816 63530739 (by decide)
  have hp_9 : PowerAt 933 1582247512 177968139 := oddAt hp_8 1582247512 177968139 (by decide)
  have hp_10 : PowerAt 1867 1075193786 578001461 := oddAt hp_9 1075193786 578001461 (by decide)
  have hp_11 : PowerAt 3735 784457565 1828411756 := oddAt hp_10 784457565 1828411756 (by decide)
  have hp_12 : PowerAt 7471 1020140843 267892978 := oddAt hp_11 1020140843 267892978 (by decide)
  have hp_13 : PowerAt 14942 1926404333 566402897 := doubleAt hp_12 1926404333 566402897 (by decide)
  have hp_14 : PowerAt 29885 237546130 1246030080 := oddAt hp_13 237546130 1246030080 (by decide)
  have hp_15 : PowerAt 59770 1907251965 477890554 := doubleAt hp_14 1907251965 477890554 (by decide)
  have hp_16 : PowerAt 119540 510871647 1093936110 := doubleAt hp_15 510871647 1093936110 (by decide)
  have hp_17 : PowerAt 239080 1243351554 1740795623 := doubleAt hp_16 1243351554 1740795623 (by decide)
  have hp_18 : PowerAt 478160 125383541 375524642 := doubleAt hp_17 125383541 375524642 (by decide)
  have hp_19 : PowerAt 956320 717426617 1335667171 := doubleAt hp_18 717426617 1335667171 (by decide)
  have hp_20 : PowerAt 1912641 2048570423 180999090 := oddAt hp_19 2048570423 180999090 (by decide)
  have hp_21 : PowerAt 3825282 1963499992 824738406 := doubleAt hp_20 1963499992 824738406 (by decide)
  have hp_22 : PowerAt 7650565 429032931 665114886 := oddAt hp_21 429032931 665114886 (by decide)
  have hp_23 : PowerAt 15301130 807081630 1585988712 := doubleAt hp_22 807081630 1585988712 (by decide)
  have hp_24 : PowerAt 30602260 852476011 1358202515 := doubleAt hp_23 852476011 1358202515 (by decide)
  have hp_25 : PowerAt 61204520 1001166971 1145360973 := doubleAt hp_24 1001166971 1145360973 (by decide)
  have hp_26 : PowerAt 122409040 467181769 687674233 := doubleAt hp_25 467181769 687674233 (by decide)
  have hp_27 : PowerAt 244818080 1215651977 700798292 := doubleAt hp_26 1215651977 700798292 (by decide)
  have hp_28 : PowerAt 489636160 894108443 591851432 := doubleAt hp_27 894108443 591851432 (by decide)
  have hp_29 : PowerAt 979272320 739761857 879006910 := doubleAt hp_28 739761857 879006910 (by decide)
  exact fibre 1072791 hp_29 (by decide)
private theorem tFact_u_7 : V2.ZK.Honest.Trial.Domain.factored 1072789 = point 620853171 968876156 := by
  have hp_0 : PowerAt 1 2 1268011823 := seed
  have hp_1 : PowerAt 2 7 777079998 := doubleAt hp_0 7 777079998 (by decide)
  have hp_2 : PowerAt 5 362 873982426 := oddAt hp_1 362 873982426 (by decide)
  have hp_3 : PowerAt 10 262087 1403084206 := doubleAt hp_2 262087 1403084206 (by decide)
  have hp_4 : PowerAt 21 1605013240 168852095 := oddAt hp_3 1605013240 168852095 (by decide)
  have hp_5 : PowerAt 42 292568953 1233748517 := doubleAt hp_4 292568953 1233748517 (by decide)
  have hp_6 : PowerAt 84 1543107831 276086046 := doubleAt hp_5 1543107831 276086046 (by decide)
  have hp_7 : PowerAt 169 2036465601 1803091641 := oddAt hp_6 2036465601 1803091641 (by decide)
  have hp_8 : PowerAt 338 1774142499 1307308901 := doubleAt hp_7 1774142499 1307308901 (by decide)
  have hp_9 : PowerAt 677 1166564763 782929181 := oddAt hp_8 1166564763 782929181 (by decide)
  have hp_10 : PowerAt 1355 862822228 27511025 := oddAt hp_9 862822228 27511025 (by decide)
  have hp_11 : PowerAt 2711 632157400 1946816774 := oddAt hp_10 632157400 1946816774 (by decide)
  have hp_12 : PowerAt 5423 1167087652 535443132 := oddAt hp_11 1167087652 535443132 (by decide)
  have hp_13 : PowerAt 10846 692981178 229712594 := doubleAt hp_12 692981178 229712594 (by decide)
  have hp_14 : PowerAt 21693 1213507653 632841400 := oddAt hp_13 1213507653 632841400 (by decide)
  have hp_15 : PowerAt 43386 696528840 486089136 := doubleAt hp_14 696528840 486089136 (by decide)
  have hp_16 : PowerAt 86772 1497663164 1877914635 := doubleAt hp_15 1497663164 1877914635 (by decide)
  have hp_17 : PowerAt 173544 571839546 856408012 := doubleAt hp_16 571839546 856408012 (by decide)
  have hp_18 : PowerAt 347088 819277579 2042510440 := doubleAt hp_17 819277579 2042510440 (by decide)
  have hp_19 : PowerAt 694176 120103327 846959836 := doubleAt hp_18 120103327 846959836 (by decide)
  have hp_20 : PowerAt 1388353 1147900747 2033479578 := oddAt hp_19 1147900747 2033479578 (by decide)
  have hp_21 : PowerAt 2776706 1678228930 1496559981 := doubleAt hp_20 1678228930 1496559981 (by decide)
  have hp_22 : PowerAt 5553413 1615429324 1561148655 := oddAt hp_21 1615429324 1561148655 (by decide)
  have hp_23 : PowerAt 11106826 791131626 1633753027 := doubleAt hp_22 791131626 1633753027 (by decide)
  have hp_24 : PowerAt 22213652 1474289562 1883432932 := doubleAt hp_23 1474289562 1883432932 (by decide)
  have hp_25 : PowerAt 44427304 1943734351 836360930 := doubleAt hp_24 1943734351 836360930 (by decide)
  have hp_26 : PowerAt 88854608 882385979 1192052924 := doubleAt hp_25 882385979 1192052924 (by decide)
  have hp_27 : PowerAt 177709216 832171965 1983388038 := doubleAt hp_26 832171965 1983388038 (by decide)
  have hp_28 : PowerAt 355418432 994708588 2018062426 := doubleAt hp_27 994708588 2018062426 (by decide)
  have hp_29 : PowerAt 710836864 620853171 968876156 := doubleAt hp_28 620853171 968876156 (by decide)
  exact fibre 1072789 hp_29 (by decide)
theorem tGeom_7 :
    fibrePt (transferOrd ⟨7, by decide⟩) = ((620853171 : M), (968876156 : M)) ∧
    lineX (transferOrd ⟨7, by decide⟩).1 = (534675263 : M) ∧
    lineY (transferOrd ⟨7, by decide⟩).1 = (1600353841 : M) ∧
    lineZ (transferOrd ⟨7, by decide⟩).1 = (1961210825 : M) ∧
    zNode (transferOrd ⟨7, by decide⟩).1 = (1832733639 : M) := by
  have hu : (Exchange.line (transferOrd ⟨7, by decide⟩)).val = 1072789 := by decide
  have hlo : (Exchange.line ((transferOrd ⟨7, by decide⟩).1, 0)).val = 1072788 := by decide
  have hhi : (Exchange.line ((transferOrd ⟨7, by decide⟩).1, 3)).val = 1072791 := by decide
  have hpt : fibrePt (transferOrd ⟨7, by decide⟩) = ((620853171 : M), (968876156 : M)) :=
    fibrePt_of_factored _ (by rw [hu]; exact tFact_u_7)
  have hlx : lineX (transferOrd ⟨7, by decide⟩).1 = (534675263 : M) :=
    (lineX_of_factored _ (by rw [hlo]; exact tFact_lo_7)).trans (by decide)
  have hly : lineY (transferOrd ⟨7, by decide⟩).1 = (1600353841 : M) :=
    (lineY_of_factored _ (by rw [hhi]; exact tFact_hi_7)).trans (by decide)
  have hlz : lineZ (transferOrd ⟨7, by decide⟩).1 = (1961210825 : M) :=
    (lineZ_of_lineX _ hlx).trans (by decide)
  have hzn : zNode (transferOrd ⟨7, by decide⟩).1 = (1832733639 : M) :=
    (zNode_of_lineZ _ hlz).trans (by decide)
  exact ⟨hpt, hlx, hly, hlz, hzn⟩

private theorem tGoodRow_7 :
    GoodRow (transferOrd ⟨7, by decide⟩) (fun k => Run.hint tProof ⟨7, by decide⟩ k) := by
  have hu : (Exchange.line (transferOrd ⟨7, by decide⟩)).val = 1072789 := by decide
  have hlo : (Exchange.line ((transferOrd ⟨7, by decide⟩).1, 0)).val = 1072788 := by decide
  have hhi : (Exchange.line ((transferOrd ⟨7, by decide⟩).1, 3)).val = 1072791 := by decide
  have hw : (fun k => Run.hint tProof ⟨7, by decide⟩ k) = row 1397014808 350697841 244815867 491544219 650303823 := by
    funext k; fin_cases k
    · exact tHints_7.1
    · exact tHints_7.2.1
    · exact tHints_7.2.2.1
    · exact tHints_7.2.2.2.1
    · exact tHints_7.2.2.2.2
  rw [hw]
  refine verifyRow (transferOrd ⟨7, by decide⟩) _ (by rw [hu]; exact tFact_u_7)
    (by rw [hlo]; exact tFact_lo_7) (by rw [hhi]; exact tFact_hi_7) ?_
  intro k; fin_cases k <;> exact ⟨by decide, by decide⟩

private theorem tFact_lo_8 : V2.ZK.Honest.Trial.Domain.factored 433120 = point 819227614 1356245082 := by
  have hp_0 : PowerAt 1 2 1268011823 := seed
  have hp_1 : PowerAt 3 26 1840308169 := oddAt hp_0 26 1840308169 (by decide)
  have hp_2 : PowerAt 7 5042 1805511207 := oddAt hp_1 5042 1805511207 (by decide)
  have hp_3 : PowerAt 15 189750626 1346701334 := oddAt hp_2 189750626 1346701334 (by decide)
  have hp_4 : PowerAt 31 1573085977 950501897 := oddAt hp_3 1573085977 950501897 (by decide)
  have hp_5 : PowerAt 62 440589667 369146577 := doubleAt hp_4 440589667 369146577 (by decide)
  have hp_6 : PowerAt 125 228087554 1931649501 := oddAt hp_5 228087554 1931649501 (by decide)
  have hp_7 : PowerAt 251 1126878156 83731982 := oddAt hp_6 1126878156 83731982 (by decide)
  have hp_8 : PowerAt 502 1490553968 258980480 := doubleAt hp_7 1490553968 258980480 (by decide)
  have hp_9 : PowerAt 1004 1988779399 1219292293 := doubleAt hp_8 1988779399 1219292293 (by decide)
  have hp_10 : PowerAt 2009 1220963495 1127439549 := oddAt hp_9 1220963495 1127439549 (by decide)
  have hp_11 : PowerAt 4018 866354570 336107496 := doubleAt hp_10 866354570 336107496 (by decide)
  have hp_12 : PowerAt 8037 821763652 887992226 := oddAt hp_11 821763652 887992226 (by decide)
  have hp_13 : PowerAt 16075 1914191845 1589988948 := oddAt hp_12 1914191845 1589988948 (by decide)
  have hp_14 : PowerAt 32150 1227584130 1379849833 := doubleAt hp_13 1227584130 1379849833 (by decide)
  have hp_15 : PowerAt 64300 1903120062 1175767187 := doubleAt hp_14 1903120062 1175767187 (by decide)
  have hp_16 : PowerAt 128600 50756013 1657004701 := doubleAt hp_15 50756013 1657004701 (by decide)
  have hp_17 : PowerAt 257201 128845753 2138608083 := oddAt hp_16 128845753 2138608083 (by decide)
  have hp_18 : PowerAt 514402 1012609611 677125143 := doubleAt hp_17 1012609611 677125143 (by decide)
  have hp_19 : PowerAt 1028804 525485105 123424383 := doubleAt hp_18 525485105 123424383 (by decide)
  have hp_20 : PowerAt 2057608 1315978895 1637692278 := doubleAt hp_19 1315978895 1637692278 (by decide)
  have hp_21 : PowerAt 4115216 1089832217 426733329 := doubleAt hp_20 1089832217 426733329 (by decide)
  have hp_22 : PowerAt 8230432 1342746867 1904631261 := doubleAt hp_21 1342746867 1904631261 (by decide)
  have hp_23 : PowerAt 16460864 924043487 1374515599 := doubleAt hp_22 924043487 1374515599 (by decide)
  have hp_24 : PowerAt 32921728 819227614 1356245082 := doubleAt hp_23 819227614 1356245082 (by decide)
  exact fibre 433120 hp_24 (by decide)
private theorem tFact_hi_8 : V2.ZK.Honest.Trial.Domain.factored 433123 = point 507387906 1977843284 := by
  have hp_0 : PowerAt 1 2 1268011823 := seed
  have hp_1 : PowerAt 3 26 1840308169 := oddAt hp_0 26 1840308169 (by decide)
  have hp_2 : PowerAt 6 1351 1206744320 := doubleAt hp_1 1351 1206744320 (by decide)
  have hp_3 : PowerAt 12 3650401 742976494 := doubleAt hp_2 3650401 742976494 (by decide)
  have hp_4 : PowerAt 24 582862331 1771841829 := doubleAt hp_3 582862331 1771841829 (by decide)
  have hp_5 : PowerAt 49 173329971 658630173 := oddAt hp_4 173329971 658630173 (by decide)
  have hp_6 : PowerAt 99 1303248187 75374765 := oddAt hp_5 1303248187 75374765 (by decide)
  have hp_7 : PowerAt 199 328392223 1882866834 := oddAt hp_6 328392223 1882866834 (by decide)
  have hp_8 : PowerAt 399 410184019 1644661100 := oddAt hp_7 410184019 1644661100 (by decide)
  have hp_9 : PowerAt 799 1408072172 635825058 := oddAt hp_8 1408072172 635825058 (by decide)
  have hp_10 : PowerAt 1598 1881229447 1079010277 := doubleAt hp_9 1881229447 1079010277 (by decide)
  have hp_11 : PowerAt 3197 529909064 423042072 := oddAt hp_10 529909064 423042072 (by decide)
  have hp_12 : PowerAt 6395 935019900 303029039 := oddAt hp_11 935019900 303029039 (by decide)
  have hp_13 : PowerAt 12790 1821387654 65545685 := doubleAt hp_12 1821387654 65545685 (by decide)
  have hp_14 : PowerAt 25580 1416915952 1644017104 := doubleAt hp_13 1416915952 1644017104 (by decide)
  have hp_15 : PowerAt 51161 860137600 637602903 := oddAt hp_14 860137600 637602903 (by decide)
  have hp_16 : PowerAt 102322 249706035 937959937 := doubleAt hp_15 249706035 937959937 (by decide)
  have hp_17 : PowerAt 204645 269395426 538649339 := oddAt hp_16 269395426 538649339 (by decide)
  have hp_18 : PowerAt 409291 454469501 496906746 := oddAt hp_17 454469501 496906746 (by decide)
  have hp_19 : PowerAt 818582 899140455 825373469 := doubleAt hp_18 899140455 825373469 (by decide)
  have hp_20 : PowerAt 1637164 589158346 719151221 := doubleAt hp_19 589158346 719151221 (by decide)
  have hp_21 : PowerAt 3274328 1050052790 1835519034 := doubleAt hp_20 1050052790 1835519034 (by decide)
  have hp_22 : PowerAt 6548657 2138787582 955505873 := oddAt hp_21 2138787582 955505873 (by decide)
  have hp_23 : PowerAt 13097314 114677533 515977187 := doubleAt hp_22 114677533 515977187 (by decide)
  have hp_24 : PowerAt 26194628 247616869 1295712829 := doubleAt hp_23 247616869 1295712829 (by decide)
  have hp_25 : PowerAt 52389256 780650275 1112518794 := doubleAt hp_24 780650275 1112518794 (by decide)
  have hp_26 : PowerAt 104778512 225913826 182028 := doubleAt hp_25 225913826 182028 (by decide)
  have hp_27 : PowerAt 209557024 303607490 955125450 := doubleAt hp_26 303607490 955125450 (by decide)
  have hp_28 : PowerAt 419114048 209093081 585231114 := doubleAt hp_27 209093081 585231114 (by decide)
  have hp_29 : PowerAt 838228096 507387906 1977843284 := doubleAt hp_28 507387906 1977843284 (by decide)
  exact fibre 433123 hp_29 (by decide)
private theorem tFact_u_8 : V2.ZK.Honest.Trial.Domain.factored 433122 = point 169640363 507387906 := by
  have hp_0 : PowerAt 1 2 1268011823 := seed
  have hp_1 : PowerAt 2 7 777079998 := doubleAt hp_0 7 777079998 (by decide)
  have hp_2 : PowerAt 4 97 141701737 := doubleAt hp_1 97 141701737 (by decide)
  have hp_3 : PowerAt 8 18817 1720333214 := doubleAt hp_2 18817 1720333214 (by decide)
  have hp_4 : PowerAt 17 495401635 1386042346 := oddAt hp_3 495401635 1386042346 (by decide)
  have hp_5 : PowerAt 35 1596944750 88648184 := oddAt hp_4 1596944750 88648184 (by decide)
  have hp_6 : PowerAt 71 1729511182 267661745 := oddAt hp_5 1729511182 267661745 (by decide)
  have hp_7 : PowerAt 143 649500112 2034135325 := oddAt hp_6 649500112 2034135325 (by decide)
  have hp_8 : PowerAt 287 1159793934 1400273155 := oddAt hp_7 1159793934 1400273155 (by decide)
  have hp_9 : PowerAt 574 523775679 1412194024 := doubleAt hp_8 523775679 1412194024 (by decide)
  have hp_10 : PowerAt 1149 588168740 400497704 := oddAt hp_9 588168740 400497704 (by decide)
  have hp_11 : PowerAt 2299 986014285 1655261635 := oddAt hp_10 986014285 1655261635 (by decide)
  have hp_12 : PowerAt 4598 1585068350 856121032 := doubleAt hp_11 1585068350 856121032 (by decide)
  have hp_13 : PowerAt 9196 1396787096 29048775 := doubleAt hp_12 1396787096 29048775 (by decide)
  have hp_14 : PowerAt 18393 1896482374 1620096859 := oddAt hp_13 1896482374 1620096859 (by decide)
  have hp_15 : PowerAt 36786 1525030401 1801923989 := doubleAt hp_14 1525030401 1801923989 (by decide)
  have hp_16 : PowerAt 73573 1543701673 166644539 := oddAt hp_15 1543701673 166644539 (by decide)
  have hp_17 : PowerAt 147147 2102667379 2066519107 := oddAt hp_16 2102667379 2066519107 (by decide)
  have hp_18 : PowerAt 294294 891646974 1133456930 := doubleAt hp_17 891646974 1133456930 (by decide)
  have hp_19 : PowerAt 588588 2081848846 1434464996 := doubleAt hp_18 2081848846 1434464996 (by decide)
  have hp_20 : PowerAt 1177176 1636483558 1360293891 := doubleAt hp_19 1636483558 1360293891 (by decide)
  have hp_21 : PowerAt 2354353 924455734 1394138240 := oddAt hp_20 924455734 1394138240 (by decide)
  have hp_22 : PowerAt 4708706 1749219947 1354972809 := doubleAt hp_21 1749219947 1354972809 (by decide)
  have hp_23 : PowerAt 9417412 840713574 1804576127 := doubleAt hp_22 840713574 1804576127 (by decide)
  have hp_24 : PowerAt 18834824 1501332019 1236145146 := doubleAt hp_23 1501332019 1236145146 (by decide)
  have hp_25 : PowerAt 37669648 811526313 1021003919 := doubleAt hp_24 811526313 1021003919 (by decide)
  have hp_26 : PowerAt 75339296 1135372509 1678488199 := doubleAt hp_25 1135372509 1678488199 (by decide)
  have hp_27 : PowerAt 150678592 1265068436 913420120 := doubleAt hp_26 1265068436 913420120 (by decide)
  have hp_28 : PowerAt 301357184 169640363 507387906 := doubleAt hp_27 169640363 507387906 (by decide)
  exact fibre 433122 hp_28 (by decide)
theorem tGeom_8 :
    fibrePt (transferOrd ⟨8, by decide⟩) = ((169640363 : M), (507387906 : M)) ∧
    lineX (transferOrd ⟨8, by decide⟩).1 = (1334315999 : M) ∧
    lineY (transferOrd ⟨8, by decide⟩).1 = (138115671 : M) ∧
    lineZ (transferOrd ⟨8, by decide⟩).1 = (1640945410 : M) ∧
    zNode (transferOrd ⟨8, by decide⟩).1 = (353521729 : M) := by
  have hu : (Exchange.line (transferOrd ⟨8, by decide⟩)).val = 433122 := by decide
  have hlo : (Exchange.line ((transferOrd ⟨8, by decide⟩).1, 0)).val = 433120 := by decide
  have hhi : (Exchange.line ((transferOrd ⟨8, by decide⟩).1, 3)).val = 433123 := by decide
  have hpt : fibrePt (transferOrd ⟨8, by decide⟩) = ((169640363 : M), (507387906 : M)) :=
    fibrePt_of_factored _ (by rw [hu]; exact tFact_u_8)
  have hlx : lineX (transferOrd ⟨8, by decide⟩).1 = (1334315999 : M) :=
    (lineX_of_factored _ (by rw [hlo]; exact tFact_lo_8)).trans (by decide)
  have hly : lineY (transferOrd ⟨8, by decide⟩).1 = (138115671 : M) :=
    (lineY_of_factored _ (by rw [hhi]; exact tFact_hi_8)).trans (by decide)
  have hlz : lineZ (transferOrd ⟨8, by decide⟩).1 = (1640945410 : M) :=
    (lineZ_of_lineX _ hlx).trans (by decide)
  have hzn : zNode (transferOrd ⟨8, by decide⟩).1 = (353521729 : M) :=
    (zNode_of_lineZ _ hlz).trans (by decide)
  exact ⟨hpt, hlx, hly, hlz, hzn⟩

private theorem tGoodRow_8 :
    GoodRow (transferOrd ⟨8, by decide⟩) (fun k => Run.hint tProof ⟨8, by decide⟩ k) := by
  have hu : (Exchange.line (transferOrd ⟨8, by decide⟩)).val = 433122 := by decide
  have hlo : (Exchange.line ((transferOrd ⟨8, by decide⟩).1, 0)).val = 433120 := by decide
  have hhi : (Exchange.line ((transferOrd ⟨8, by decide⟩).1, 3)).val = 433123 := by decide
  have hw : (fun k => Run.hint tProof ⟨8, by decide⟩ k) = row 2011740729 1358139396 735458302 1842175072 1990574029 := by
    funext k; fin_cases k
    · exact tHints_8.1
    · exact tHints_8.2.1
    · exact tHints_8.2.2.1
    · exact tHints_8.2.2.2.1
    · exact tHints_8.2.2.2.2
  rw [hw]
  refine verifyRow (transferOrd ⟨8, by decide⟩) _ (by rw [hu]; exact tFact_u_8)
    (by rw [hlo]; exact tFact_lo_8) (by rw [hhi]; exact tFact_hi_8) ?_
  intro k; fin_cases k <;> exact ⟨by decide, by decide⟩

private theorem tFact_lo_9 : V2.ZK.Honest.Trial.Domain.factored 1384616 = point 1243642353 627429636 := by
  have hp_0 : PowerAt 1 2 1268011823 := seed
  have hp_1 : PowerAt 2 7 777079998 := doubleAt hp_0 7 777079998 (by decide)
  have hp_2 : PowerAt 5 362 873982426 := oddAt hp_1 362 873982426 (by decide)
  have hp_3 : PowerAt 10 262087 1403084206 := doubleAt hp_2 262087 1403084206 (by decide)
  have hp_4 : PowerAt 21 1605013240 168852095 := oddAt hp_3 1605013240 168852095 (by decide)
  have hp_5 : PowerAt 42 292568953 1233748517 := doubleAt hp_4 292568953 1233748517 (by decide)
  have hp_6 : PowerAt 84 1543107831 276086046 := doubleAt hp_5 1543107831 276086046 (by decide)
  have hp_7 : PowerAt 168 502934906 432562679 := doubleAt hp_6 502934906 432562679 (by decide)
  have hp_8 : PowerAt 336 180537201 1575865056 := doubleAt hp_7 180537201 1575865056 (by decide)
  have hp_9 : PowerAt 672 1863904991 681598711 := doubleAt hp_8 1863904991 681598711 (by decide)
  have hp_10 : PowerAt 1345 719226866 1836750213 := oddAt hp_9 719226866 1836750213 (by decide)
  have hp_11 : PowerAt 2690 210327989 91623767 := doubleAt hp_10 210327989 91623767 (by decide)
  have hp_12 : PowerAt 5380 952589401 154328747 := doubleAt hp_11 952589401 154328747 (by decide)
  have hp_13 : PowerAt 10761 105282133 267369860 := oddAt hp_12 105282133 267369860 (by decide)
  have hp_14 : PowerAt 21522 981452029 1804972057 := doubleAt hp_13 981452029 1804972057 (by decide)
  have hp_15 : PowerAt 43045 1115057503 1300466026 := oddAt hp_14 1115057503 1300466026 (by decide)
  have hp_16 : PowerAt 86090 1101082425 819680606 := doubleAt hp_15 1101082425 819680606 (by decide)
  have hp_17 : PowerAt 172181 1136586371 1857846523 := oddAt hp_16 1136586371 1857846523 (by decide)
  have hp_18 : PowerAt 344362 1024305935 689327100 := doubleAt hp_17 1024305935 689327100 (by decide)
  have hp_19 : PowerAt 688725 2141865786 1452742340 := oddAt hp_18 2141865786 1452742340 (by decide)
  have hp_20 : PowerAt 1377450 1885078017 1814117296 := doubleAt hp_19 1885078017 1814117296 (by decide)
  have hp_21 : PowerAt 2754900 1723503435 25613054 := doubleAt hp_20 1723503435 25613054 (by decide)
  have hp_22 : PowerAt 5509800 1750811994 1054517361 := doubleAt hp_21 1750811994 1054517361 (by decide)
  have hp_23 : PowerAt 11019600 733244118 123620912 := doubleAt hp_22 733244118 123620912 (by decide)
  have hp_24 : PowerAt 22039200 954483184 49453649 := doubleAt hp_23 954483184 49453649 (by decide)
  have hp_25 : PowerAt 44078400 998908793 203768886 := doubleAt hp_24 998908793 203768886 (by decide)
  have hp_26 : PowerAt 88156800 1243642353 627429636 := doubleAt hp_25 1243642353 627429636 (by decide)
  exact fibre 1384616 hp_26 (by decide)
private theorem tFact_hi_9 : V2.ZK.Honest.Trial.Domain.factored 1384619 = point 730422085 1518669945 := by
  have hp_0 : PowerAt 1 2 1268011823 := seed
  have hp_1 : PowerAt 3 26 1840308169 := oddAt hp_0 26 1840308169 (by decide)
  have hp_2 : PowerAt 6 1351 1206744320 := doubleAt hp_1 1351 1206744320 (by decide)
  have hp_3 : PowerAt 13 13623482 287907154 := oddAt hp_2 13623482 287907154 (by decide)
  have hp_4 : PowerAt 26 1680257403 1306646628 := doubleAt hp_3 1680257403 1306646628 (by decide)
  have hp_5 : PowerAt 53 229109997 409681538 := oddAt hp_4 229109997 409681538 (by decide)
  have hp_6 : PowerAt 106 382757218 311908650 := doubleAt hp_5 382757218 311908650 (by decide)
  have hp_7 : PowerAt 213 1005480520 1074898100 := oddAt hp_6 1005480520 1074898100 (by decide)
  have hp_8 : PowerAt 426 740193435 419472664 := doubleAt hp_7 740193435 419472664 (by decide)
  have hp_9 : PowerAt 852 1095473796 1598161515 := doubleAt hp_8 1095473796 1598161515 (by decide)
  have hp_10 : PowerAt 1704 533992267 1222429731 := doubleAt hp_9 533992267 1222429731 (by decide)
  have hp_11 : PowerAt 3408 1328324961 803287742 := doubleAt hp_10 1328324961 803287742 (by decide)
  have hp_12 : PowerAt 6816 1545116424 2064043564 := doubleAt hp_11 1545116424 2064043564 (by decide)
  have hp_13 : PowerAt 13633 1548857 1218984908 := oddAt hp_12 1548857 1218984908 (by decide)
  have hp_14 : PowerAt 27266 437545499 89892216 := doubleAt hp_13 437545499 89892216 (by decide)
  have hp_15 : PowerAt 54532 50682474 1129003022 := doubleAt hp_14 50682474 1129003022 (by decide)
  have hp_16 : PowerAt 109065 1599933199 705276666 := oddAt hp_15 1599933199 705276666 (by decide)
  have hp_17 : PowerAt 218130 1691964890 1176173671 := doubleAt hp_16 1691964890 1176173671 (by decide)
  have hp_18 : PowerAt 436261 997493124 277306693 := oddAt hp_17 997493124 277306693 (by decide)
  have hp_19 : PowerAt 872522 976800222 1364126720 := doubleAt hp_18 976800222 1364126720 (by decide)
  have hp_20 : PowerAt 1745045 1980141513 152310891 := oddAt hp_19 1980141513 152310891 (by decide)
  have hp_21 : PowerAt 3490090 235178628 1511624178 := doubleAt hp_20 235178628 1511624178 (by decide)
  have hp_22 : PowerAt 6980181 1205893998 377075072 := oddAt hp_21 1205893998 377075072 (by decide)
  have hp_23 : PowerAt 13960362 1354689476 2118046893 := doubleAt hp_22 1354689476 2118046893 (by decide)
  have hp_24 : PowerAt 27920724 100819733 448687194 := doubleAt hp_23 100819733 448687194 (by decide)
  have hp_25 : PowerAt 55841448 1575678491 385236039 := doubleAt hp_24 1575678491 385236039 (by decide)
  have hp_26 : PowerAt 111682896 1115179982 1264913850 := doubleAt hp_25 1115179982 1264913850 (by decide)
  have hp_27 : PowerAt 223365792 70103549 559611975 := doubleAt hp_26 70103549 559611975 (by decide)
  have hp_28 : PowerAt 446731584 1839824624 392444698 := doubleAt hp_27 1839824624 392444698 (by decide)
  have hp_29 : PowerAt 893463168 730422085 1518669945 := doubleAt hp_28 730422085 1518669945 (by decide)
  exact fibre 1384619 hp_29 (by decide)
theorem tGeom_9 :
    fibrePt (transferOrd ⟨9, by decide⟩) = ((1243642353 : M), (627429636 : M)) ∧
    lineX (transferOrd ⟨9, by decide⟩).1 = (1787204665 : M) ∧
    lineY (transferOrd ⟨9, by decide⟩).1 = (442890913 : M) ∧
    lineZ (transferOrd ⟨9, by decide⟩).1 = (474664797 : M) ∧
    zNode (transferOrd ⟨9, by decide⟩).1 = (1341709428 : M) := by
  have hu : (Exchange.line (transferOrd ⟨9, by decide⟩)).val = 1384616 := by decide
  have hlo : (Exchange.line ((transferOrd ⟨9, by decide⟩).1, 0)).val = 1384616 := by decide
  have hhi : (Exchange.line ((transferOrd ⟨9, by decide⟩).1, 3)).val = 1384619 := by decide
  have hpt : fibrePt (transferOrd ⟨9, by decide⟩) = ((1243642353 : M), (627429636 : M)) :=
    fibrePt_of_factored _ (by rw [hu]; exact tFact_lo_9)
  have hlx : lineX (transferOrd ⟨9, by decide⟩).1 = (1787204665 : M) :=
    (lineX_of_factored _ (by rw [hlo]; exact tFact_lo_9)).trans (by decide)
  have hly : lineY (transferOrd ⟨9, by decide⟩).1 = (442890913 : M) :=
    (lineY_of_factored _ (by rw [hhi]; exact tFact_hi_9)).trans (by decide)
  have hlz : lineZ (transferOrd ⟨9, by decide⟩).1 = (474664797 : M) :=
    (lineZ_of_lineX _ hlx).trans (by decide)
  have hzn : zNode (transferOrd ⟨9, by decide⟩).1 = (1341709428 : M) :=
    (zNode_of_lineZ _ hlz).trans (by decide)
  exact ⟨hpt, hlx, hly, hlz, hzn⟩

private theorem tGoodRow_9 :
    GoodRow (transferOrd ⟨9, by decide⟩) (fun k => Run.hint tProof ⟨9, by decide⟩ k) := by
  have hu : (Exchange.line (transferOrd ⟨9, by decide⟩)).val = 1384616 := by decide
  have hlo : (Exchange.line ((transferOrd ⟨9, by decide⟩).1, 0)).val = 1384616 := by decide
  have hhi : (Exchange.line ((transferOrd ⟨9, by decide⟩).1, 3)).val = 1384619 := by decide
  have hw : (fun k => Run.hint tProof ⟨9, by decide⟩ k) = row 47360683 1929080025 91652838 1587380933 1915164214 := by
    funext k; fin_cases k
    · exact tHints_9.1
    · exact tHints_9.2.1
    · exact tHints_9.2.2.1
    · exact tHints_9.2.2.2.1
    · exact tHints_9.2.2.2.2
  rw [hw]
  refine verifyRow (transferOrd ⟨9, by decide⟩) _ (by rw [hu]; exact tFact_lo_9)
    (by rw [hlo]; exact tFact_lo_9) (by rw [hhi]; exact tFact_hi_9) ?_
  intro k; fin_cases k <;> exact ⟨by decide, by decide⟩

private theorem tFact_lo_10 : V2.ZK.Honest.Trial.Domain.factored 338516 = point 676344591 1116990429 := by
  have hp_0 : PowerAt 1 2 1268011823 := seed
  have hp_1 : PowerAt 2 7 777079998 := doubleAt hp_0 7 777079998 (by decide)
  have hp_2 : PowerAt 5 362 873982426 := oddAt hp_1 362 873982426 (by decide)
  have hp_3 : PowerAt 10 262087 1403084206 := doubleAt hp_2 262087 1403084206 (by decide)
  have hp_4 : PowerAt 21 1605013240 168852095 := oddAt hp_3 1605013240 168852095 (by decide)
  have hp_5 : PowerAt 42 292568953 1233748517 := doubleAt hp_4 292568953 1233748517 (by decide)
  have hp_6 : PowerAt 84 1543107831 276086046 := doubleAt hp_5 1543107831 276086046 (by decide)
  have hp_7 : PowerAt 169 2036465601 1803091641 := oddAt hp_6 2036465601 1803091641 (by decide)
  have hp_8 : PowerAt 338 1774142499 1307308901 := doubleAt hp_7 1774142499 1307308901 (by decide)
  have hp_9 : PowerAt 677 1166564763 782929181 := oddAt hp_8 1166564763 782929181 (by decide)
  have hp_10 : PowerAt 1354 358556694 814825966 := doubleAt hp_9 358556694 814825966 (by decide)
  have hp_11 : PowerAt 2709 1160474221 981478454 := oddAt hp_10 1160474221 981478454 (by decide)
  have hp_12 : PowerAt 5418 1598126181 746713268 := doubleAt hp_11 1598126181 746713268 (by decide)
  have hp_13 : PowerAt 10836 832065559 97982214 := doubleAt hp_12 832065559 97982214 (by decide)
  have hp_14 : PowerAt 21673 417643076 1133169039 := oddAt hp_13 417643076 1133169039 (by decide)
  have hp_15 : PowerAt 43346 721191235 2140950158 := doubleAt hp_14 721191235 2140950158 (by decide)
  have hp_16 : PowerAt 86693 397352546 779310943 := oddAt hp_15 397352546 779310943 (by decide)
  have hp_17 : PowerAt 173386 1542584327 802928018 := doubleAt hp_16 1542584327 802928018 (by decide)
  have hp_18 : PowerAt 346772 1393478793 997467384 := doubleAt hp_17 1393478793 997467384 (by decide)
  have hp_19 : PowerAt 693544 479701137 1703096523 := doubleAt hp_18 479701137 1703096523 (by decide)
  have hp_20 : PowerAt 1387089 187092716 1608247666 := oddAt hp_19 187092716 1608247666 (by decide)
  have hp_21 : PowerAt 2774178 1016250824 1404423887 := doubleAt hp_20 1016250824 1404423887 (by decide)
  have hp_22 : PowerAt 5548356 1861407836 691906440 := doubleAt hp_21 1861407836 691906440 (by decide)
  have hp_23 : PowerAt 11096712 1015502197 644357035 := doubleAt hp_22 1015502197 644357035 (by decide)
  have hp_24 : PowerAt 22193424 1696116057 943040801 := doubleAt hp_23 1696116057 943040801 (by decide)
  have hp_25 : PowerAt 44386848 2144648838 887131705 := doubleAt hp_24 2144648838 887131705 (by decide)
  have hp_26 : PowerAt 88773696 516518813 876011302 := doubleAt hp_25 516518813 876011302 (by decide)
  have hp_27 : PowerAt 177547392 676344591 1116990429 := doubleAt hp_26 676344591 1116990429 (by decide)
  exact fibre 338516 hp_27 (by decide)
private theorem tFact_hi_10 : V2.ZK.Honest.Trial.Domain.factored 338519 = point 1550260803 1888064795 := by
  have hp_0 : PowerAt 1 2 1268011823 := seed
  have hp_1 : PowerAt 3 26 1840308169 := oddAt hp_0 26 1840308169 (by decide)
  have hp_2 : PowerAt 7 5042 1805511207 := oddAt hp_1 5042 1805511207 (by decide)
  have hp_3 : PowerAt 14 50843527 408652122 := doubleAt hp_2 50843527 408652122 (by decide)
  have hp_4 : PowerAt 29 782111509 2035208250 := oddAt hp_3 782111509 2035208250 (by decide)
  have hp_5 : PowerAt 58 1487208781 1372260843 := doubleAt hp_4 1487208781 1372260843 (by decide)
  have hp_6 : PowerAt 117 1804617719 1766370095 := oddAt hp_5 1804617719 1766370095 (by decide)
  have hp_7 : PowerAt 234 1023252104 151076554 := doubleAt hp_6 1023252104 151076554 (by decide)
  have hp_8 : PowerAt 468 2093397897 1522550679 := doubleAt hp_7 2093397897 1522550679 (by decide)
  have hp_9 : PowerAt 937 967672094 333668570 := oddAt hp_8 967672094 333668570 (by decide)
  have hp_10 : PowerAt 1874 1934713699 1568068635 := doubleAt hp_9 1934713699 1568068635 (by decide)
  have hp_11 : PowerAt 3749 1311118928 1175002129 := oddAt hp_10 1311118928 1175002129 (by decide)
  have hp_12 : PowerAt 7498 584097549 1561673384 := doubleAt hp_11 584097549 1561673384 (by decide)
  have hp_13 : PowerAt 14997 332396484 546491932 := oddAt hp_12 332396484 546491932 (by decide)
  have hp_14 : PowerAt 29994 1940503301 769855741 := doubleAt hp_13 1940503301 769855741 (by decide)
  have hp_15 : PowerAt 59988 930895470 346553369 := doubleAt hp_14 930895470 346553369 (by decide)
  have hp_16 : PowerAt 119977 637573225 600058939 := oddAt hp_15 637573225 600058939 (by decide)
  have hp_17 : PowerAt 239954 604662559 1689200597 := doubleAt hp_16 604662559 1689200597 (by decide)
  have hp_18 : PowerAt 479909 1837402197 1270014564 := oddAt hp_17 1837402197 1270014564 (by decide)
  have hp_19 : PowerAt 959818 1072520007 1979580974 := doubleAt hp_18 1072520007 1979580974 (by decide)
  have hp_20 : PowerAt 1919636 1742591837 729386130 := doubleAt hp_19 1742591837 729386130 (by decide)
  have hp_21 : PowerAt 3839272 1812970939 923774548 := doubleAt hp_20 1812970939 923774548 (by decide)
  have hp_22 : PowerAt 7678545 2075419863 1143209515 := oddAt hp_21 2075419863 1143209515 (by decide)
  have hp_23 : PowerAt 15357090 255637813 1429455181 := doubleAt hp_22 255637813 1429455181 (by decide)
  have hp_24 : PowerAt 30714180 491518559 1261456453 := doubleAt hp_23 491518559 1261456453 (by decide)
  have hp_25 : PowerAt 61428360 1786287001 396919939 := doubleAt hp_24 1786287001 396919939 (by decide)
  have hp_26 : PowerAt 122856720 36859640 768115863 := doubleAt hp_25 36859640 768115863 (by decide)
  have hp_27 : PowerAt 245713440 1376218924 788594878 := doubleAt hp_26 1376218924 788594878 (by decide)
  have hp_28 : PowerAt 491426880 1384213725 94356486 := doubleAt hp_27 1384213725 94356486 (by decide)
  have hp_29 : PowerAt 982853760 1550260803 1888064795 := doubleAt hp_28 1550260803 1888064795 (by decide)
  exact fibre 338519 hp_29 (by decide)
private theorem tFact_u_10 : V2.ZK.Honest.Trial.Domain.factored 338517 = point 1116990429 1471139056 := by
  have hp_0 : PowerAt 1 2 1268011823 := seed
  have hp_1 : PowerAt 2 7 777079998 := doubleAt hp_0 7 777079998 (by decide)
  have hp_2 : PowerAt 5 362 873982426 := oddAt hp_1 362 873982426 (by decide)
  have hp_3 : PowerAt 10 262087 1403084206 := doubleAt hp_2 262087 1403084206 (by decide)
  have hp_4 : PowerAt 21 1605013240 168852095 := oddAt hp_3 1605013240 168852095 (by decide)
  have hp_5 : PowerAt 42 292568953 1233748517 := doubleAt hp_4 292568953 1233748517 (by decide)
  have hp_6 : PowerAt 85 807730929 1079284455 := oddAt hp_5 807730929 1079284455 (by decide)
  have hp_7 : PowerAt 170 1200476557 337352944 := doubleAt hp_6 1200476557 337352944 (by decide)
  have hp_8 : PowerAt 340 1035137668 1694074029 := doubleAt hp_7 1035137668 1694074029 (by decide)
  have hp_9 : PowerAt 681 589930994 1634906466 := oddAt hp_8 589930994 1634906466 (by decide)
  have hp_10 : PowerAt 1362 2000565692 1390591576 := doubleAt hp_9 2000565692 1390591576 (by decide)
  have hp_11 : PowerAt 2725 1621497157 136274227 := oddAt hp_10 1621497157 136274227 (by decide)
  have hp_12 : PowerAt 5450 1081391103 1631906145 := doubleAt hp_11 1081391103 1631906145 (by decide)
  have hp_13 : PowerAt 10901 1682151732 93608295 := oddAt hp_12 1682151732 93608295 (by decide)
  have hp_14 : PowerAt 21802 1994517320 1674125361 := doubleAt hp_13 1994517320 1674125361 (by decide)
  have hp_15 : PowerAt 43604 1986967959 1572414167 := doubleAt hp_14 1986967959 1572414167 (by decide)
  have hp_16 : PowerAt 87209 601233057 1693144128 := oddAt hp_15 601233057 1693144128 (by decide)
  have hp_17 : PowerAt 174418 1315510120 1979531555 := doubleAt hp_16 1315510120 1979531555 (by decide)
  have hp_18 : PowerAt 348837 1148991775 666281443 := oddAt hp_17 1148991775 666281443 (by decide)
  have hp_19 : PowerAt 697674 2127990272 1786931342 := doubleAt hp_18 2127990272 1786931342 (by decide)
  have hp_20 : PowerAt 1395348 1760009831 343627320 := doubleAt hp_19 1760009831 343627320 (by decide)
  have hp_21 : PowerAt 2790696 197043182 1951337735 := doubleAt hp_20 197043182 1951337735 (by decide)
  have hp_22 : PowerAt 5581393 492993614 126977533 := oddAt hp_21 492993614 126977533 (by decide)
  have hp_23 : PowerAt 11162786 900016059 27808875 := doubleAt hp_22 900016059 27808875 (by decide)
  have hp_24 : PowerAt 22325572 57162032 1458936635 := doubleAt hp_23 57162032 1458936635 (by decide)
  have hp_25 : PowerAt 44651144 1203454229 30121015 := doubleAt hp_24 1203454229 30121015 (by decide)
  have hp_26 : PowerAt 89302288 1725494200 1830334738 := doubleAt hp_25 1725494200 1830334738 (by decide)
  have hp_27 : PowerAt 178604576 1112805579 156754655 := doubleAt hp_26 1112805579 156754655 (by decide)
  have hp_28 : PowerAt 357209152 694276864 902075757 := doubleAt hp_27 694276864 902075757 (by decide)
  have hp_29 : PowerAt 714418304 1116990429 1471139056 := doubleAt hp_28 1116990429 1471139056 (by decide)
  exact fibre 338517 hp_29 (by decide)
theorem tGeom_10 :
    fibrePt (transferOrd ⟨10, by decide⟩) = ((1116990429 : M), (1471139056 : M)) ∧
    lineX (transferOrd ⟨10, by decide⟩).1 = (1619171859 : M) ∧
    lineY (transferOrd ⟨10, by decide⟩).1 = (513830059 : M) ∧
    lineZ (transferOrd ⟨10, by decide⟩).1 = (1100387214 : M) ∧
    zNode (transferOrd ⟨10, by decide⟩).1 = (2048918404 : M) := by
  have hu : (Exchange.line (transferOrd ⟨10, by decide⟩)).val = 338517 := by decide
  have hlo : (Exchange.line ((transferOrd ⟨10, by decide⟩).1, 0)).val = 338516 := by decide
  have hhi : (Exchange.line ((transferOrd ⟨10, by decide⟩).1, 3)).val = 338519 := by decide
  have hpt : fibrePt (transferOrd ⟨10, by decide⟩) = ((1116990429 : M), (1471139056 : M)) :=
    fibrePt_of_factored _ (by rw [hu]; exact tFact_u_10)
  have hlx : lineX (transferOrd ⟨10, by decide⟩).1 = (1619171859 : M) :=
    (lineX_of_factored _ (by rw [hlo]; exact tFact_lo_10)).trans (by decide)
  have hly : lineY (transferOrd ⟨10, by decide⟩).1 = (513830059 : M) :=
    (lineY_of_factored _ (by rw [hhi]; exact tFact_hi_10)).trans (by decide)
  have hlz : lineZ (transferOrd ⟨10, by decide⟩).1 = (1100387214 : M) :=
    (lineZ_of_lineX _ hlx).trans (by decide)
  have hzn : zNode (transferOrd ⟨10, by decide⟩).1 = (2048918404 : M) :=
    (zNode_of_lineZ _ hlz).trans (by decide)
  exact ⟨hpt, hlx, hly, hlz, hzn⟩

private theorem tGoodRow_10 :
    GoodRow (transferOrd ⟨10, by decide⟩) (fun k => Run.hint tProof ⟨10, by decide⟩ k) := by
  have hu : (Exchange.line (transferOrd ⟨10, by decide⟩)).val = 338517 := by decide
  have hlo : (Exchange.line ((transferOrd ⟨10, by decide⟩).1, 0)).val = 338516 := by decide
  have hhi : (Exchange.line ((transferOrd ⟨10, by decide⟩).1, 3)).val = 338519 := by decide
  have hw : (fun k => Run.hint tProof ⟨10, by decide⟩ k) = row 1064814322 1899891065 1212753281 925828445 1267582265 := by
    funext k; fin_cases k
    · exact tHints_10.1
    · exact tHints_10.2.1
    · exact tHints_10.2.2.1
    · exact tHints_10.2.2.2.1
    · exact tHints_10.2.2.2.2
  rw [hw]
  refine verifyRow (transferOrd ⟨10, by decide⟩) _ (by rw [hu]; exact tFact_u_10)
    (by rw [hlo]; exact tFact_lo_10) (by rw [hhi]; exact tFact_hi_10) ?_
  intro k; fin_cases k <;> exact ⟨by decide, by decide⟩

private theorem tFact_lo_11 : V2.ZK.Honest.Trial.Domain.factored 1801728 = point 84757050 1313313039 := by
  have hp_0 : PowerAt 1 2 1268011823 := seed
  have hp_1 : PowerAt 3 26 1840308169 := oddAt hp_0 26 1840308169 (by decide)
  have hp_2 : PowerAt 7 5042 1805511207 := oddAt hp_1 5042 1805511207 (by decide)
  have hp_3 : PowerAt 15 189750626 1346701334 := oddAt hp_2 189750626 1346701334 (by decide)
  have hp_4 : PowerAt 31 1573085977 950501897 := oddAt hp_3 1573085977 950501897 (by decide)
  have hp_5 : PowerAt 63 620740300 969723880 := oddAt hp_4 620740300 969723880 (by decide)
  have hp_6 : PowerAt 126 647666107 883025679 := doubleAt hp_5 647666107 883025679 (by decide)
  have hp_7 : PowerAt 253 1147263237 1829594721 := oddAt hp_6 1147263237 1829594721 (by decide)
  have hp_8 : PowerAt 507 64356432 562208444 := oddAt hp_7 64356432 562208444 (by decide)
  have hp_9 : PowerAt 1014 1270549912 1039491549 := doubleAt hp_8 1270549912 1039491549 (by decide)
  have hp_10 : PowerAt 2029 93069476 1349812239 := oddAt hp_9 93069476 1349812239 (by decide)
  have hp_11 : PowerAt 4059 1350857596 1909666560 := oddAt hp_10 1350857596 1909666560 (by decide)
  have hp_12 : PowerAt 8118 2101181170 731838654 := doubleAt hp_11 2101181170 731838654 (by decide)
  have hp_13 : PowerAt 16237 449963406 1639449095 := oddAt hp_12 449963406 1639449095 (by decide)
  have hp_14 : PowerAt 32474 2057564268 2359805 := doubleAt hp_13 2057564268 2359805 (by decide)
  have hp_15 : PowerAt 64948 1638400940 1317997950 := doubleAt hp_14 1638400940 1317997950 (by decide)
  have hp_16 : PowerAt 129896 1755183956 332014025 := doubleAt hp_15 1755183956 332014025 (by decide)
  have hp_17 : PowerAt 259792 579771882 1003070048 := doubleAt hp_16 579771882 1003070048 (by decide)
  have hp_18 : PowerAt 519584 78281054 1619980456 := doubleAt hp_17 78281054 1619980456 (by decide)
  have hp_19 : PowerAt 1039168 890966600 1856089397 := doubleAt hp_18 890966600 1856089397 (by decide)
  have hp_20 : PowerAt 2078336 84757050 1313313039 := doubleAt hp_19 84757050 1313313039 (by decide)
  exact fibre 1801728 hp_20 (by decide)
private theorem tFact_hi_11 : V2.ZK.Honest.Trial.Domain.factored 1801731 = point 594200890 307965099 := by
  have hp_0 : PowerAt 1 2 1268011823 := seed
  have hp_1 : PowerAt 3 26 1840308169 := oddAt hp_0 26 1840308169 (by decide)
  have hp_2 : PowerAt 6 1351 1206744320 := doubleAt hp_1 1351 1206744320 (by decide)
  have hp_3 : PowerAt 12 3650401 742976494 := doubleAt hp_2 3650401 742976494 (by decide)
  have hp_4 : PowerAt 24 582862331 1771841829 := doubleAt hp_3 582862331 1771841829 (by decide)
  have hp_5 : PowerAt 48 1179671875 1031913030 := doubleAt hp_4 1179671875 1031913030 (by decide)
  have hp_6 : PowerAt 96 1827909629 1836816527 := doubleAt hp_5 1827909629 1836816527 (by decide)
  have hp_7 : PowerAt 192 1343082982 1656388718 := doubleAt hp_6 1343082982 1656388718 (by decide)
  have hp_8 : PowerAt 384 1594705154 1156423391 := doubleAt hp_7 1594705154 1156423391 (by decide)
  have hp_9 : PowerAt 769 1469477035 9223319 := oddAt hp_8 1469477035 9223319 (by decide)
  have hp_10 : PowerAt 1539 2020719731 1982390940 := oddAt hp_9 2020719731 1982390940 (by decide)
  have hp_11 : PowerAt 3079 292754940 1022583004 := oddAt hp_10 292754940 1022583004 (by decide)
  have hp_12 : PowerAt 6159 765865414 143356812 := oddAt hp_11 765865414 143356812 (by decide)
  have hp_13 : PowerAt 12319 1696311141 2067236086 := oddAt hp_12 1696311141 2067236086 (by decide)
  have hp_14 : PowerAt 24639 673852428 1497430594 := oddAt hp_13 673852428 1497430594 (by decide)
  have hp_15 : PowerAt 49278 272438264 701076139 := doubleAt hp_14 272438264 701076139 (by decide)
  have hp_16 : PowerAt 98557 1405201687 1860947091 := oddAt hp_15 1405201687 1860947091 (by decide)
  have hp_17 : PowerAt 197115 228903090 242936380 := oddAt hp_16 228903090 242936380 (by decide)
  have hp_18 : PowerAt 394230 766890326 1759624036 := doubleAt hp_17 766890326 1759624036 (by decide)
  have hp_19 : PowerAt 788461 1664928839 75399286 := oddAt hp_18 1664928839 75399286 (by decide)
  have hp_20 : PowerAt 1576923 1341693228 1807277530 := oddAt hp_19 1341693228 1807277530 (by decide)
  have hp_21 : PowerAt 3153846 2137753831 816074161 := doubleAt hp_20 2137753831 816074161 (by decide)
  have hp_22 : PowerAt 6307693 1372948363 693696430 := oddAt hp_21 1372948363 693696430 (by decide)
  have hp_23 : PowerAt 12615386 2126975604 876677142 := doubleAt hp_22 2126975604 876677142 (by decide)
  have hp_24 : PowerAt 25230772 1048268032 566820130 := doubleAt hp_23 1048268032 566820130 (by decide)
  have hp_25 : PowerAt 50461544 1733415611 1072578597 := doubleAt hp_24 1733415611 1072578597 (by decide)
  have hp_26 : PowerAt 100923088 711356440 200119636 := doubleAt hp_25 711356440 200119636 (by decide)
  have hp_27 : PowerAt 201846176 1686182804 906789193 := doubleAt hp_26 1686182804 906789193 (by decide)
  have hp_28 : PowerAt 403692352 2048234945 1244493033 := doubleAt hp_27 2048234945 1244493033 (by decide)
  have hp_29 : PowerAt 807384704 594200890 307965099 := doubleAt hp_28 594200890 307965099 (by decide)
  exact fibre 1801731 hp_29 (by decide)
private theorem tFact_u_11 : V2.ZK.Honest.Trial.Domain.factored 1801730 = point 1839518548 594200890 := by
  have hp_0 : PowerAt 1 2 1268011823 := seed
  have hp_1 : PowerAt 2 7 777079998 := doubleAt hp_0 7 777079998 (by decide)
  have hp_2 : PowerAt 4 97 141701737 := doubleAt hp_1 97 141701737 (by decide)
  have hp_3 : PowerAt 8 18817 1720333214 := doubleAt hp_2 18817 1720333214 (by decide)
  have hp_4 : PowerAt 16 708158977 683185920 := doubleAt hp_3 708158977 683185920 (by decide)
  have hp_5 : PowerAt 32 334835419 1444967316 := doubleAt hp_4 334835419 1444967316 (by decide)
  have hp_6 : PowerAt 64 2042371533 1362265296 := doubleAt hp_5 2042371533 1362265296 (by decide)
  have hp_7 : PowerAt 128 212706801 1223819887 := doubleAt hp_6 212706801 1223819887 (by decide)
  have hp_8 : PowerAt 257 1781606919 1263921092 := oddAt hp_7 1781606919 1263921092 (by decide)
  have hp_9 : PowerAt 515 746539431 812415454 := oddAt hp_8 746539431 812415454 (by decide)
  have hp_10 : PowerAt 1031 1715602825 1404767692 := oddAt hp_9 1715602825 1404767692 (by decide)
  have hp_11 : PowerAt 2063 133468579 744631000 := oddAt hp_10 133468579 744631000 (by decide)
  have hp_12 : PowerAt 4127 1347312624 60170334 := oddAt hp_11 1347312624 60170334 (by decide)
  have hp_13 : PowerAt 8255 1762407411 334488097 := oddAt hp_12 1762407411 334488097 (by decide)
  have hp_14 : PowerAt 16510 722566683 1397869773 := doubleAt hp_13 722566683 1397869773 (by decide)
  have hp_15 : PowerAt 33021 190125820 416109085 := oddAt hp_14 190125820 416109085 (by decide)
  have hp_16 : PowerAt 66043 1510372264 142203697 := oddAt hp_15 1510372264 142203697 (by decide)
  have hp_17 : PowerAt 132086 2128798318 1628826954 := doubleAt hp_16 2128798318 1628826954 (by decide)
  have hp_18 : PowerAt 264173 721430237 995971090 := oddAt hp_17 721430237 995971090 (by decide)
  have hp_19 : PowerAt 528347 1659052678 1380086098 := oddAt hp_18 1659052678 1380086098 (by decide)
  have hp_20 : PowerAt 1056694 1164082203 36575080 := doubleAt hp_19 1164082203 36575080 (by decide)
  have hp_21 : PowerAt 2113389 2090570583 1884013970 := oddAt hp_20 2090570583 1884013970 (by decide)
  have hp_22 : PowerAt 4226778 48915523 1641397777 := doubleAt hp_21 48915523 1641397777 (by decide)
  have hp_23 : PowerAt 8453556 2074268610 1911013785 := doubleAt hp_22 2074268610 1911013785 (by decide)
  have hp_24 : PowerAt 16907112 674904637 336778619 := doubleAt hp_23 674904637 336778619 (by decide)
  have hp_25 : PowerAt 33814224 454058711 1376747872 := doubleAt hp_24 454058711 1376747872 (by decide)
  have hp_26 : PowerAt 67628448 1099200696 1137466480 := doubleAt hp_25 1099200696 1137466480 (by decide)
  have hp_27 : PowerAt 135256896 275525608 89506883 := doubleAt hp_26 275525608 89506883 (by decide)
  have hp_28 : PowerAt 270513792 1839518548 594200890 := doubleAt hp_27 1839518548 594200890 (by decide)
  exact fibre 1801730 hp_28 (by decide)
theorem tGeom_11 :
    fibrePt (transferOrd ⟨11, by decide⟩) = ((1839518548 : M), (594200890 : M)) ∧
    lineX (transferOrd ⟨11, by decide⟩).1 = (1194934434 : M) ∧
    lineY (transferOrd ⟨11, by decide⟩).1 = (1342292107 : M) ∧
    lineZ (transferOrd ⟨11, by decide⟩).1 = (942540710 : M) ∧
    zNode (transferOrd ⟨11, by decide⟩).1 = (1897246148 : M) := by
  have hu : (Exchange.line (transferOrd ⟨11, by decide⟩)).val = 1801730 := by decide
  have hlo : (Exchange.line ((transferOrd ⟨11, by decide⟩).1, 0)).val = 1801728 := by decide
  have hhi : (Exchange.line ((transferOrd ⟨11, by decide⟩).1, 3)).val = 1801731 := by decide
  have hpt : fibrePt (transferOrd ⟨11, by decide⟩) = ((1839518548 : M), (594200890 : M)) :=
    fibrePt_of_factored _ (by rw [hu]; exact tFact_u_11)
  have hlx : lineX (transferOrd ⟨11, by decide⟩).1 = (1194934434 : M) :=
    (lineX_of_factored _ (by rw [hlo]; exact tFact_lo_11)).trans (by decide)
  have hly : lineY (transferOrd ⟨11, by decide⟩).1 = (1342292107 : M) :=
    (lineY_of_factored _ (by rw [hhi]; exact tFact_hi_11)).trans (by decide)
  have hlz : lineZ (transferOrd ⟨11, by decide⟩).1 = (942540710 : M) :=
    (lineZ_of_lineX _ hlx).trans (by decide)
  have hzn : zNode (transferOrd ⟨11, by decide⟩).1 = (1897246148 : M) :=
    (zNode_of_lineZ _ hlz).trans (by decide)
  exact ⟨hpt, hlx, hly, hlz, hzn⟩

private theorem tGoodRow_11 :
    GoodRow (transferOrd ⟨11, by decide⟩) (fun k => Run.hint tProof ⟨11, by decide⟩ k) := by
  have hu : (Exchange.line (transferOrd ⟨11, by decide⟩)).val = 1801730 := by decide
  have hlo : (Exchange.line ((transferOrd ⟨11, by decide⟩).1, 0)).val = 1801728 := by decide
  have hhi : (Exchange.line ((transferOrd ⟨11, by decide⟩).1, 3)).val = 1801731 := by decide
  have hw : (fun k => Run.hint tProof ⟨11, by decide⟩ k) = row 828528177 905426890 752408061 2072711500 833679999 := by
    funext k; fin_cases k
    · exact tHints_11.1
    · exact tHints_11.2.1
    · exact tHints_11.2.2.1
    · exact tHints_11.2.2.2.1
    · exact tHints_11.2.2.2.2
  rw [hw]
  refine verifyRow (transferOrd ⟨11, by decide⟩) _ (by rw [hu]; exact tFact_u_11)
    (by rw [hlo]; exact tFact_lo_11) (by rw [hhi]; exact tFact_hi_11) ?_
  intro k; fin_cases k <;> exact ⟨by decide, by decide⟩

private theorem tFact_lo_12 : V2.ZK.Honest.Trial.Domain.factored 1311208 = point 1337573262 258599789 := by
  have hp_0 : PowerAt 1 2 1268011823 := seed
  have hp_1 : PowerAt 2 7 777079998 := doubleAt hp_0 7 777079998 (by decide)
  have hp_2 : PowerAt 5 362 873982426 := oddAt hp_1 362 873982426 (by decide)
  have hp_3 : PowerAt 11 978122 536515175 := oddAt hp_2 978122 536515175 (by decide)
  have hp_4 : PowerAt 23 691927567 1485906996 := oddAt hp_3 691927567 1485906996 (by decide)
  have hp_5 : PowerAt 47 250390235 1321538300 := oddAt hp_4 250390235 1321538300 (by decide)
  have hp_6 : PowerAt 94 210531009 2093722465 := doubleAt hp_5 210531009 2093722465 (by decide)
  have hp_7 : PowerAt 188 528927296 843766190 := doubleAt hp_6 528927296 843766190 (by decide)
  have hp_8 : PowerAt 376 1159319502 1675729942 := doubleAt hp_7 1159319502 1675729942 (by decide)
  have hp_9 : PowerAt 752 1618036228 1571179552 := doubleAt hp_8 1618036228 1571179552 (by decide)
  have hp_10 : PowerAt 1504 1454439079 540218179 := doubleAt hp_9 1454439079 540218179 (by decide)
  have hp_11 : PowerAt 3008 327335145 1879026140 := doubleAt hp_10 327335145 1879026140 (by decide)
  have hp_12 : PowerAt 6016 34128733 779289293 := doubleAt hp_11 34128733 779289293 (by decide)
  have hp_13 : PowerAt 12032 2111712505 1478380338 := doubleAt hp_12 2111712505 1478380338 (by decide)
  have hp_14 : PowerAt 24064 1527773015 1087146275 := doubleAt hp_13 1527773015 1087146275 (by decide)
  have hp_15 : PowerAt 48129 1555373716 87421428 := oddAt hp_14 1555373716 87421428 (by decide)
  have hp_16 : PowerAt 96258 1210631066 900283644 := doubleAt hp_15 1210631066 900283644 (by decide)
  have hp_17 : PowerAt 192517 1559305549 1886885384 := oddAt hp_16 1559305549 1886885384 (by decide)
  have hp_18 : PowerAt 385034 329372400 508669515 := doubleAt hp_17 329372400 508669515 (by decide)
  have hp_19 : PowerAt 770069 1184464284 994185775 := oddAt hp_18 1184464284 994185775 (by decide)
  have hp_20 : PowerAt 1540138 840212738 1876193644 := doubleAt hp_19 840212738 1876193644 (by decide)
  have hp_21 : PowerAt 3080276 1381452352 912105990 := doubleAt hp_20 1381452352 912105990 (by decide)
  have hp_22 : PowerAt 6160552 67257682 243439859 := doubleAt hp_21 67257682 243439859 (by decide)
  have hp_23 : PowerAt 12321104 1885005125 785491719 := doubleAt hp_22 1885005125 785491719 (by decide)
  have hp_24 : PowerAt 24642208 149925052 888402590 := doubleAt hp_23 149925052 888402590 (by decide)
  have hp_25 : PowerAt 49284416 2020196573 2126083148 := doubleAt hp_24 2020196573 2126083148 (by decide)
  have hp_26 : PowerAt 98568832 1337573262 258599789 := doubleAt hp_25 1337573262 258599789 (by decide)
  exact fibre 1311208 hp_26 (by decide)
private theorem tFact_hi_12 : V2.ZK.Honest.Trial.Domain.factored 1311211 = point 368000944 713171164 := by
  have hp_0 : PowerAt 1 2 1268011823 := seed
  have hp_1 : PowerAt 3 26 1840308169 := oddAt hp_0 26 1840308169 (by decide)
  have hp_2 : PowerAt 6 1351 1206744320 := doubleAt hp_1 1351 1206744320 (by decide)
  have hp_3 : PowerAt 13 13623482 287907154 := oddAt hp_2 13623482 287907154 (by decide)
  have hp_4 : PowerAt 26 1680257403 1306646628 := doubleAt hp_3 1680257403 1306646628 (by decide)
  have hp_5 : PowerAt 53 229109997 409681538 := oddAt hp_4 229109997 409681538 (by decide)
  have hp_6 : PowerAt 107 1286380731 398286559 := oddAt hp_5 1286380731 398286559 (by decide)
  have hp_7 : PowerAt 215 1298411934 695435615 := oddAt hp_6 1298411934 695435615 (by decide)
  have hp_8 : PowerAt 431 1122797149 752578727 := oddAt hp_7 1122797149 752578727 (by decide)
  have hp_9 : PowerAt 862 838220497 1345241310 := doubleAt hp_8 838220497 1345241310 (by decide)
  have hp_10 : PowerAt 1724 1499429541 16501644 := doubleAt hp_9 1499429541 16501644 (by decide)
  have hp_11 : PowerAt 3448 1933408317 769487147 := doubleAt hp_10 1933408317 769487147 (by decide)
  have hp_12 : PowerAt 6896 1989648439 1488204562 := doubleAt hp_11 1989648439 1488204562 (by decide)
  have hp_13 : PowerAt 13792 235806119 1490999069 := doubleAt hp_12 235806119 1490999069 (by decide)
  have hp_14 : PowerAt 27584 243054071 908694224 := doubleAt hp_13 243054071 908694224 (by decide)
  have hp_15 : PowerAt 55168 478538560 1402343432 := doubleAt hp_14 478538560 1402343432 (by decide)
  have hp_16 : PowerAt 110336 504587792 1510425115 := doubleAt hp_15 504587792 1510425115 (by decide)
  have hp_17 : PowerAt 220672 742635407 1474721814 := doubleAt hp_16 742635407 1474721814 (by decide)
  have hp_18 : PowerAt 441345 1160907841 159969980 := oddAt hp_17 1160907841 159969980 (by decide)
  have hp_19 : PowerAt 882690 1925472912 1644953083 := doubleAt hp_18 1925472912 1644953083 (by decide)
  have hp_20 : PowerAt 1765381 1640962955 219576217 := oddAt hp_19 1640962955 219576217 (by decide)
  have hp_21 : PowerAt 3530762 1559995557 1661898166 := doubleAt hp_20 1559995557 1661898166 (by decide)
  have hp_22 : PowerAt 7061525 10033975 1494990808 := oddAt hp_21 10033975 1494990808 (by decide)
  have hp_23 : PowerAt 14123050 356956647 1969826570 := doubleAt hp_22 356956647 1969826570 (by decide)
  have hp_24 : PowerAt 28246100 901387529 947937854 := doubleAt hp_23 901387529 947937854 (by decide)
  have hp_25 : PowerAt 56492200 1186415746 648785255 := doubleAt hp_24 1186415746 648785255 (by decide)
  have hp_26 : PowerAt 112984400 109418160 1651988109 := doubleAt hp_25 109418160 1651988109 (by decide)
  have hp_27 : PowerAt 225968800 1473221911 1376712147 := doubleAt hp_26 1473221911 1376712147 (by decide)
  have hp_28 : PowerAt 451937600 545689282 245909409 := doubleAt hp_27 545689282 245909409 (by decide)
  have hp_29 : PowerAt 903875200 368000944 713171164 := doubleAt hp_28 368000944 713171164 (by decide)
  exact fibre 1311211 hp_29 (by decide)
theorem tGeom_12 :
    fibrePt (transferOrd ⟨12, by decide⟩) = ((368000944 : M), (713171164 : M)) ∧
    lineX (transferOrd ⟨12, by decide⟩).1 = (7541128 : M) ∧
    lineY (transferOrd ⟨12, by decide⟩).1 = (1014280746 : M) ∧
    lineZ (transferOrd ⟨12, by decide⟩).1 = (46628706 : M) ∧
    zNode (transferOrd ⟨12, by decide⟩).1 = (597403866 : M) := by
  have hu : (Exchange.line (transferOrd ⟨12, by decide⟩)).val = 1311211 := by decide
  have hlo : (Exchange.line ((transferOrd ⟨12, by decide⟩).1, 0)).val = 1311208 := by decide
  have hhi : (Exchange.line ((transferOrd ⟨12, by decide⟩).1, 3)).val = 1311211 := by decide
  have hpt : fibrePt (transferOrd ⟨12, by decide⟩) = ((368000944 : M), (713171164 : M)) :=
    fibrePt_of_factored _ (by rw [hu]; exact tFact_hi_12)
  have hlx : lineX (transferOrd ⟨12, by decide⟩).1 = (7541128 : M) :=
    (lineX_of_factored _ (by rw [hlo]; exact tFact_lo_12)).trans (by decide)
  have hly : lineY (transferOrd ⟨12, by decide⟩).1 = (1014280746 : M) :=
    (lineY_of_factored _ (by rw [hhi]; exact tFact_hi_12)).trans (by decide)
  have hlz : lineZ (transferOrd ⟨12, by decide⟩).1 = (46628706 : M) :=
    (lineZ_of_lineX _ hlx).trans (by decide)
  have hzn : zNode (transferOrd ⟨12, by decide⟩).1 = (597403866 : M) :=
    (zNode_of_lineZ _ hlz).trans (by decide)
  exact ⟨hpt, hlx, hly, hlz, hzn⟩

private theorem tGoodRow_12 :
    GoodRow (transferOrd ⟨12, by decide⟩) (fun k => Run.hint tProof ⟨12, by decide⟩ k) := by
  have hu : (Exchange.line (transferOrd ⟨12, by decide⟩)).val = 1311211 := by decide
  have hlo : (Exchange.line ((transferOrd ⟨12, by decide⟩).1, 0)).val = 1311208 := by decide
  have hhi : (Exchange.line ((transferOrd ⟨12, by decide⟩).1, 3)).val = 1311211 := by decide
  have hw : (fun k => Run.hint tProof ⟨12, by decide⟩ k) = row 496405917 439584048 2031177212 344214624 741726388 := by
    funext k; fin_cases k
    · exact tHints_12.1
    · exact tHints_12.2.1
    · exact tHints_12.2.2.1
    · exact tHints_12.2.2.2.1
    · exact tHints_12.2.2.2.2
  rw [hw]
  refine verifyRow (transferOrd ⟨12, by decide⟩) _ (by rw [hu]; exact tFact_hi_12)
    (by rw [hlo]; exact tFact_lo_12) (by rw [hhi]; exact tFact_hi_12) ?_
  intro k; fin_cases k <;> exact ⟨by decide, by decide⟩

private theorem tFact_lo_13 : V2.ZK.Honest.Trial.Domain.factored 182772 = point 1410442779 899479807 := by
  have hp_0 : PowerAt 1 2 1268011823 := seed
  have hp_1 : PowerAt 2 7 777079998 := doubleAt hp_0 7 777079998 (by decide)
  have hp_2 : PowerAt 5 362 873982426 := oddAt hp_1 362 873982426 (by decide)
  have hp_3 : PowerAt 11 978122 536515175 := oddAt hp_2 978122 536515175 (by decide)
  have hp_4 : PowerAt 23 691927567 1485906996 := oddAt hp_3 691927567 1485906996 (by decide)
  have hp_5 : PowerAt 47 250390235 1321538300 := oddAt hp_4 250390235 1321538300 (by decide)
  have hp_6 : PowerAt 95 1583351983 982634748 := oddAt hp_5 1583351983 982634748 (by decide)
  have hp_7 : PowerAt 190 440498398 1405716006 := doubleAt hp_6 440498398 1405716006 (by decide)
  have hp_8 : PowerAt 380 1851733557 955506512 := doubleAt hp_7 1851733557 955506512 (by decide)
  have hp_9 : PowerAt 761 1026880485 1024330129 := oddAt hp_8 1026880485 1024330129 (by decide)
  have hp_10 : PowerAt 1522 2035429997 412240028 := doubleAt hp_9 2035429997 412240028 (by decide)
  have hp_11 : PowerAt 3044 696302864 997385448 := doubleAt hp_10 696302864 997385448 (by decide)
  have hp_12 : PowerAt 6089 582559570 1481077349 := oddAt hp_11 582559570 1481077349 (by decide)
  have hp_13 : PowerAt 12179 2032917096 327428705 := oddAt hp_12 2032917096 327428705 (by decide)
  have hp_14 : PowerAt 24358 938771558 119071318 := doubleAt hp_13 938771558 119071318 (by decide)
  have hp_15 : PowerAt 48717 1615255293 1125781310 := oddAt hp_14 1615255293 1125781310 (by decide)
  have hp_16 : PowerAt 97434 514113394 1842816338 := doubleAt hp_15 514113394 1842816338 (by decide)
  have hp_17 : PowerAt 194868 824359193 452276840 := doubleAt hp_16 824359193 452276840 (by decide)
  have hp_18 : PowerAt 389736 715884326 1863353121 := doubleAt hp_17 715884326 1863353121 (by decide)
  have hp_19 : PowerAt 779472 883761248 794180737 := doubleAt hp_18 883761248 794180737 (by decide)
  have hp_20 : PowerAt 1558945 80377523 1057677515 := oddAt hp_19 80377523 1057677515 (by decide)
  have hp_21 : PowerAt 3117890 1130811813 1300602160 := doubleAt hp_20 1130811813 1300602160 (by decide)
  have hp_22 : PowerAt 6235780 2035389649 1288268625 := doubleAt hp_21 2035389649 1288268625 (by decide)
  have hp_23 : PowerAt 12471560 260147191 1372033696 := doubleAt hp_22 260147191 1372033696 (by decide)
  have hp_24 : PowerAt 24943120 101359238 1691482909 := doubleAt hp_23 101359238 1691482909 (by decide)
  have hp_25 : PowerAt 49886240 433413059 1100159087 := doubleAt hp_24 433413059 1100159087 (by decide)
  have hp_26 : PowerAt 99772480 1563550728 1789146167 := doubleAt hp_25 1563550728 1789146167 (by decide)
  have hp_27 : PowerAt 199544960 1410442779 899479807 := doubleAt hp_26 1410442779 899479807 (by decide)
  exact fibre 182772 hp_27 (by decide)
private theorem tFact_hi_13 : V2.ZK.Honest.Trial.Domain.factored 182775 = point 695329163 812807761 := by
  have hp_0 : PowerAt 1 2 1268011823 := seed
  have hp_1 : PowerAt 3 26 1840308169 := oddAt hp_0 26 1840308169 (by decide)
  have hp_2 : PowerAt 7 5042 1805511207 := oddAt hp_1 5042 1805511207 (by decide)
  have hp_3 : PowerAt 14 50843527 408652122 := doubleAt hp_2 50843527 408652122 (by decide)
  have hp_4 : PowerAt 29 782111509 2035208250 := oddAt hp_3 782111509 2035208250 (by decide)
  have hp_5 : PowerAt 59 329531323 1831382818 := oddAt hp_4 329531323 1831382818 (by decide)
  have hp_6 : PowerAt 119 2017000003 1501730632 := oddAt hp_5 2017000003 1501730632 (by decide)
  have hp_7 : PowerAt 239 1100045001 952183731 := oddAt hp_6 1100045001 952183731 (by decide)
  have hp_8 : PowerAt 479 976782905 1117430647 := oddAt hp_7 976782905 1117430647 (by decide)
  have hp_9 : PowerAt 958 1536562836 950294048 := doubleAt hp_8 1536562836 950294048 (by decide)
  have hp_10 : PowerAt 1916 1642838862 996119707 := doubleAt hp_9 1642838862 996119707 (by decide)
  have hp_11 : PowerAt 3833 1350343800 950156353 := oddAt hp_10 1350343800 950156353 (by decide)
  have hp_12 : PowerAt 7666 1291676235 397985036 := doubleAt hp_11 1291676235 397985036 (by decide)
  have hp_13 : PowerAt 15332 1969105872 531807447 := doubleAt hp_12 1969105872 531807447 (by decide)
  have hp_14 : PowerAt 30665 844324267 252978457 := oddAt hp_13 844324267 252978457 (by decide)
  have hp_15 : PowerAt 61331 2061403674 1676440968 := oddAt hp_14 2061403674 1676440968 (by decide)
  have hp_16 : PowerAt 122662 848419391 248016196 := doubleAt hp_15 848419391 248016196 (by decide)
  have hp_17 : PowerAt 245325 953509918 1613057476 := oddAt hp_16 953509918 1613057476 (by decide)
  have hp_18 : PowerAt 490650 1258357973 1433843340 := doubleAt hp_17 1258357973 1433843340 (by decide)
  have hp_19 : PowerAt 981300 124327369 1182834483 := doubleAt hp_18 124327369 1182834483 (by decide)
  have hp_20 : PowerAt 1962600 1045747952 974663812 := doubleAt hp_19 1045747952 974663812 (by decide)
  have hp_21 : PowerAt 3925200 1734383308 1047407403 := doubleAt hp_20 1734383308 1047407403 (by decide)
  have hp_22 : PowerAt 7850401 1940988429 1943208920 := oddAt hp_21 1940988429 1943208920 (by decide)
  have hp_23 : PowerAt 15700802 1646618097 42172432 := doubleAt hp_22 1646618097 42172432 (by decide)
  have hp_24 : PowerAt 31401604 1594275790 1193185855 := doubleAt hp_23 1594275790 1193185855 (by decide)
  have hp_25 : PowerAt 62803208 408438248 819349400 := doubleAt hp_24 408438248 819349400 (by decide)
  have hp_26 : PowerAt 125606416 1315992237 1376610899 := doubleAt hp_25 1315992237 1376610899 (by decide)
  have hp_27 : PowerAt 251212832 1302327017 1510220867 := doubleAt hp_26 1302327017 1510220867 (by decide)
  have hp_28 : PowerAt 502425664 2062452396 1432257512 := doubleAt hp_27 2062452396 1432257512 (by decide)
  have hp_29 : PowerAt 1004851328 695329163 812807761 := doubleAt hp_28 695329163 812807761 (by decide)
  exact fibre 182775 hp_29 (by decide)
private theorem tFact_u_13 : V2.ZK.Honest.Trial.Domain.factored 182774 = point 1334675886 695329163 := by
  have hp_0 : PowerAt 1 2 1268011823 := seed
  have hp_1 : PowerAt 3 26 1840308169 := oddAt hp_0 26 1840308169 (by decide)
  have hp_2 : PowerAt 6 1351 1206744320 := doubleAt hp_1 1351 1206744320 (by decide)
  have hp_3 : PowerAt 13 13623482 287907154 := oddAt hp_2 13623482 287907154 (by decide)
  have hp_4 : PowerAt 27 786540561 1772609839 := oddAt hp_3 786540561 1772609839 (by decide)
  have hp_5 : PowerAt 55 1031310599 2131224704 := oddAt hp_4 1031310599 2131224704 (by decide)
  have hp_6 : PowerAt 111 458549166 1350497021 := oddAt hp_5 458549166 1350497021 (by decide)
  have hp_7 : PowerAt 223 1093183766 2113724405 := oddAt hp_6 1093183766 2113724405 (by decide)
  have hp_8 : PowerAt 446 661835025 1845286520 := doubleAt hp_7 661835025 1845286520 (by decide)
  have hp_9 : PowerAt 892 52506139 1639713130 := doubleAt hp_8 52506139 1639713130 (by decide)
  have hp_10 : PowerAt 1785 1890506817 691908250 := oddAt hp_9 1890506817 691908250 (by decide)
  have hp_11 : PowerAt 3570 1685672848 1777018574 := doubleAt hp_10 1685672848 1777018574 (by decide)
  have hp_12 : PowerAt 7140 1351183650 1756984131 := doubleAt hp_11 1351183650 1756984131 (by decide)
  have hp_13 : PowerAt 14281 998550017 1393380390 := oddAt hp_12 998550017 1393380390 (by decide)
  have hp_14 : PowerAt 28563 32602933 1214088055 := oddAt hp_13 32602933 1214088055 (by decide)
  have hp_15 : PowerAt 57126 1044057327 1229802182 := doubleAt hp_14 1044057327 1229802182 (by decide)
  have hp_16 : PowerAt 114253 764391943 636866888 := oddAt hp_15 764391943 636866888 (by decide)
  have hp_17 : PowerAt 228506 1269747036 602907630 := doubleAt hp_16 1269747036 602907630 (by decide)
  have hp_18 : PowerAt 457012 1159233758 382728704 := doubleAt hp_17 1159233758 382728704 (by decide)
  have hp_19 : PowerAt 914024 2006343751 56003957 := doubleAt hp_18 2006343751 56003957 (by decide)
  have hp_20 : PowerAt 1828048 1380400830 1433599436 := doubleAt hp_19 1380400830 1433599436 (by decide)
  have hp_21 : PowerAt 3656097 1463212287 184343346 := oddAt hp_20 1463212287 184343346 (by decide)
  have hp_22 : PowerAt 7312194 568322296 431108654 := doubleAt hp_21 568322296 431108654 (by decide)
  have hp_23 : PowerAt 14624388 1511184413 435315056 := doubleAt hp_22 1511184413 435315056 (by decide)
  have hp_24 : PowerAt 29248776 2077158383 2107346990 := doubleAt hp_23 2077158383 2107346990 (by decide)
  have hp_25 : PowerAt 58497552 1605061155 1412480706 := doubleAt hp_24 1605061155 1412480706 (by decide)
  have hp_26 : PowerAt 116995104 1131859994 77725689 := doubleAt hp_25 1131859994 77725689 (by decide)
  have hp_27 : PowerAt 233990208 23209360 88789069 := doubleAt hp_26 23209360 88789069 (by decide)
  have hp_28 : PowerAt 467980416 1334675886 695329163 := doubleAt hp_27 1334675886 695329163 (by decide)
  exact fibre 182774 hp_28 (by decide)
theorem tGeom_13 :
    fibrePt (transferOrd ⟨13, by decide⟩) = ((1334675886 : M), (695329163 : M)) ∧
    lineX (transferOrd ⟨13, by decide⟩).1 = (1428711062 : M) ∧
    lineY (transferOrd ⟨13, by decide⟩).1 = (1840117390 : M) ∧
    lineZ (transferOrd ⟨13, by decide⟩).1 = (424094151 : M) ∧
    zNode (transferOrd ⟨13, by decide⟩).1 = (744659237 : M) := by
  have hu : (Exchange.line (transferOrd ⟨13, by decide⟩)).val = 182774 := by decide
  have hlo : (Exchange.line ((transferOrd ⟨13, by decide⟩).1, 0)).val = 182772 := by decide
  have hhi : (Exchange.line ((transferOrd ⟨13, by decide⟩).1, 3)).val = 182775 := by decide
  have hpt : fibrePt (transferOrd ⟨13, by decide⟩) = ((1334675886 : M), (695329163 : M)) :=
    fibrePt_of_factored _ (by rw [hu]; exact tFact_u_13)
  have hlx : lineX (transferOrd ⟨13, by decide⟩).1 = (1428711062 : M) :=
    (lineX_of_factored _ (by rw [hlo]; exact tFact_lo_13)).trans (by decide)
  have hly : lineY (transferOrd ⟨13, by decide⟩).1 = (1840117390 : M) :=
    (lineY_of_factored _ (by rw [hhi]; exact tFact_hi_13)).trans (by decide)
  have hlz : lineZ (transferOrd ⟨13, by decide⟩).1 = (424094151 : M) :=
    (lineZ_of_lineX _ hlx).trans (by decide)
  have hzn : zNode (transferOrd ⟨13, by decide⟩).1 = (744659237 : M) :=
    (zNode_of_lineZ _ hlz).trans (by decide)
  exact ⟨hpt, hlx, hly, hlz, hzn⟩

private theorem tGoodRow_13 :
    GoodRow (transferOrd ⟨13, by decide⟩) (fun k => Run.hint tProof ⟨13, by decide⟩ k) := by
  have hu : (Exchange.line (transferOrd ⟨13, by decide⟩)).val = 182774 := by decide
  have hlo : (Exchange.line ((transferOrd ⟨13, by decide⟩).1, 0)).val = 182772 := by decide
  have hhi : (Exchange.line ((transferOrd ⟨13, by decide⟩).1, 3)).val = 182775 := by decide
  have hw : (fun k => Run.hint tProof ⟨13, by decide⟩ k) = row 1526605423 329051471 900992076 594448172 894416245 := by
    funext k; fin_cases k
    · exact tHints_13.1
    · exact tHints_13.2.1
    · exact tHints_13.2.2.1
    · exact tHints_13.2.2.2.1
    · exact tHints_13.2.2.2.2
  rw [hw]
  refine verifyRow (transferOrd ⟨13, by decide⟩) _ (by rw [hu]; exact tFact_u_13)
    (by rw [hlo]; exact tFact_lo_13) (by rw [hhi]; exact tFact_hi_13) ?_
  intro k; fin_cases k <;> exact ⟨by decide, by decide⟩

private theorem tFact_lo_14 : V2.ZK.Honest.Trial.Domain.factored 347376 = point 761401799 981638903 := by
  have hp_0 : PowerAt 1 2 1268011823 := seed
  have hp_1 : PowerAt 3 26 1840308169 := oddAt hp_0 26 1840308169 (by decide)
  have hp_2 : PowerAt 7 5042 1805511207 := oddAt hp_1 5042 1805511207 (by decide)
  have hp_3 : PowerAt 15 189750626 1346701334 := oddAt hp_2 189750626 1346701334 (by decide)
  have hp_4 : PowerAt 30 1662541195 209556625 := doubleAt hp_3 1662541195 209556625 (by decide)
  have hp_5 : PowerAt 60 1978400158 1658303135 := doubleAt hp_4 1978400158 1658303135 (by decide)
  have hp_6 : PowerAt 121 663578559 2077989577 := oddAt hp_5 663578559 2077989577 (by decide)
  have hp_7 : PowerAt 243 1155190479 56664675 := oddAt hp_6 1155190479 56664675 (by decide)
  have hp_8 : PowerAt 486 2035251788 668739766 := doubleAt hp_7 2035251788 668739766 (by decide)
  have hp_9 : PowerAt 972 10090051 2036818165 := doubleAt hp_8 10090051 2036818165 (by decide)
  have hp_10 : PowerAt 1945 1780893660 575754146 := oddAt hp_9 1780893660 575754146 (by decide)
  have hp_11 : PowerAt 3890 1661366030 451931428 := doubleAt hp_10 1661366030 451931428 (by decide)
  have hp_12 : PowerAt 7781 1412613309 1831590706 := oddAt hp_11 1412613309 1831590706 (by decide)
  have hp_13 : PowerAt 15562 1624331207 1502503266 := doubleAt hp_12 1624331207 1502503266 (by decide)
  have hp_14 : PowerAt 31125 1464657515 1746752247 := oddAt hp_13 1464657515 1746752247 (by decide)
  have hp_15 : PowerAt 62250 686706763 1816405228 := doubleAt hp_14 686706763 1816405228 (by decide)
  have hp_16 : PowerAt 124500 1131628468 856612505 := doubleAt hp_15 1131628468 856612505 (by decide)
  have hp_17 : PowerAt 249000 917560038 1437036060 := doubleAt hp_16 917560038 1437036060 (by decide)
  have hp_18 : PowerAt 498001 832650390 78389035 := oddAt hp_17 832650390 78389035 (by decide)
  have hp_19 : PowerAt 996002 75614914 1443249067 := doubleAt hp_18 75614914 1443249067 (by decide)
  have hp_20 : PowerAt 1992004 277264023 939598847 := doubleAt hp_19 277264023 939598847 (by decide)
  have hp_21 : PowerAt 3984008 350392571 1307653628 := doubleAt hp_20 350392571 1307653628 (by decide)
  have hp_22 : PowerAt 7968016 291465439 2115676509 := doubleAt hp_21 291465439 2115676509 (by decide)
  have hp_23 : PowerAt 15936032 1101472371 189772601 := doubleAt hp_22 1101472371 189772601 (by decide)
  have hp_24 : PowerAt 31872064 2092085698 657368394 := doubleAt hp_23 2092085698 657368394 (by decide)
  have hp_25 : PowerAt 63744128 761401799 981638903 := doubleAt hp_24 761401799 981638903 (by decide)
  exact fibre 347376 hp_25 (by decide)
private theorem tFact_hi_14 : V2.ZK.Honest.Trial.Domain.factored 347379 = point 1184369952 664836123 := by
  have hp_0 : PowerAt 1 2 1268011823 := seed
  have hp_1 : PowerAt 3 26 1840308169 := oddAt hp_0 26 1840308169 (by decide)
  have hp_2 : PowerAt 6 1351 1206744320 := doubleAt hp_1 1351 1206744320 (by decide)
  have hp_3 : PowerAt 12 3650401 742976494 := doubleAt hp_2 3650401 742976494 (by decide)
  have hp_4 : PowerAt 25 1639521757 1306493026 := oddAt hp_3 1639521757 1306493026 (by decide)
  have hp_5 : PowerAt 51 28745712 1456833181 := oddAt hp_4 28745712 1456833181 (by decide)
  have hp_6 : PowerAt 103 2138693243 755167780 := oddAt hp_5 2138693243 755167780 (by decide)
  have hp_7 : PowerAt 207 1646120199 674488163 := oddAt hp_6 1646120199 674488163 (by decide)
  have hp_8 : PowerAt 414 2113912359 1823140805 := doubleAt hp_7 2113912359 1823140805 (by decide)
  have hp_9 : PowerAt 828 1643040924 1014125157 := doubleAt hp_8 1643040924 1014125157 (by decide)
  have hp_10 : PowerAt 1657 1396855104 530100132 := oddAt hp_9 1396855104 530100132 (by decide)
  have hp_11 : PowerAt 3315 1271999966 2059769487 := oddAt hp_10 1271999966 2059769487 (by decide)
  have hp_12 : PowerAt 6630 1530431543 378419121 := doubleAt hp_11 1530431543 378419121 (by decide)
  have hp_13 : PowerAt 13260 1998187757 534651312 := doubleAt hp_12 1998187757 534651312 (by decide)
  have hp_14 : PowerAt 26521 1575395523 1708965624 := oddAt hp_13 1575395523 1708965624 (by decide)
  have hp_15 : PowerAt 53042 1819683677 135578750 := doubleAt hp_14 1819683677 135578750 (by decide)
  have hp_16 : PowerAt 106085 905535870 1116159177 := oddAt hp_15 905535870 1116159177 (by decide)
  have hp_17 : PowerAt 212170 503204155 709714355 := doubleAt hp_16 503204155 709714355 (by decide)
  have hp_18 : PowerAt 424341 1377651232 266848106 := oddAt hp_17 1377651232 266848106 (by decide)
  have hp_19 : PowerAt 848682 717759321 598172018 := doubleAt hp_18 717759321 598172018 (by decide)
  have hp_20 : PowerAt 1697364 75237923 1358709752 := doubleAt hp_19 75237923 1358709752 (by decide)
  have hp_21 : PowerAt 3394728 1424880444 2016849830 := doubleAt hp_20 1424880444 2016849830 (by decide)
  have hp_22 : PowerAt 6789457 2076129517 1716516752 := oddAt hp_21 2076129517 1716516752 (by decide)
  have hp_23 : PowerAt 13578914 1742886137 2064826897 := doubleAt hp_22 1742886137 2064826897 (by decide)
  have hp_24 : PowerAt 27157828 743462476 1436687115 := doubleAt hp_23 743462476 1436687115 (by decide)
  have hp_25 : PowerAt 54315656 2010982559 748053305 := doubleAt hp_24 2010982559 748053305 (by decide)
  have hp_26 : PowerAt 108631312 1450021070 62702824 := doubleAt hp_25 1450021070 62702824 (by decide)
  have hp_27 : PowerAt 217262624 123731012 1944974315 := doubleAt hp_26 123731012 1944974315 (by decide)
  have hp_28 : PowerAt 434525248 1458926402 2120622511 := doubleAt hp_27 1458926402 2120622511 (by decide)
  have hp_29 : PowerAt 869050496 1184369952 664836123 := doubleAt hp_28 1184369952 664836123 (by decide)
  exact fibre 347379 hp_29 (by decide)
private theorem tFact_u_14 : V2.ZK.Honest.Trial.Domain.factored 347377 = point 981638903 1386081848 := by
  have hp_0 : PowerAt 1 2 1268011823 := seed
  have hp_1 : PowerAt 2 7 777079998 := doubleAt hp_0 7 777079998 (by decide)
  have hp_2 : PowerAt 4 97 141701737 := doubleAt hp_1 97 141701737 (by decide)
  have hp_3 : PowerAt 8 18817 1720333214 := doubleAt hp_2 18817 1720333214 (by decide)
  have hp_4 : PowerAt 17 495401635 1386042346 := oddAt hp_3 495401635 1386042346 (by decide)
  have hp_5 : PowerAt 35 1596944750 88648184 := oddAt hp_4 1596944750 88648184 (by decide)
  have hp_6 : PowerAt 71 1729511182 267661745 := oddAt hp_5 1729511182 267661745 (by decide)
  have hp_7 : PowerAt 143 649500112 2034135325 := oddAt hp_6 649500112 2034135325 (by decide)
  have hp_8 : PowerAt 286 1312976075 1874233770 := doubleAt hp_7 1312976075 1874233770 (by decide)
  have hp_9 : PowerAt 572 1434583057 1273507208 := doubleAt hp_8 1434583057 1273507208 (by decide)
  have hp_10 : PowerAt 1145 1912317444 2063758243 := oddAt hp_9 1912317444 2063758243 (by decide)
  have hp_11 : PowerAt 2291 1221815291 173555086 := oddAt hp_10 1221815291 173555086 (by decide)
  have hp_12 : PowerAt 4582 226098579 1884740114 := doubleAt hp_11 226098579 1884740114 (by decide)
  have hp_13 : PowerAt 9164 1058683995 1064421957 := doubleAt hp_12 1058683995 1064421957 (by decide)
  have hp_14 : PowerAt 18329 818816441 328250671 := oddAt hp_13 818816441 328250671 (by decide)
  have hp_15 : PowerAt 36658 1540214777 1645543712 := doubleAt hp_14 1540214777 1645543712 (by decide)
  have hp_16 : PowerAt 73317 1820854475 443682701 := oddAt hp_15 1820854475 443682701 (by decide)
  have hp_17 : PowerAt 146634 2013716676 1015425503 := doubleAt hp_16 2013716676 1015425503 (by decide)
  have hp_18 : PowerAt 293269 1848391916 1717468227 := oddAt hp_17 1848391916 1717468227 (by decide)
  have hp_19 : PowerAt 586538 423122266 265522462 := doubleAt hp_18 423122266 265522462 (by decide)
  have hp_20 : PowerAt 1173076 429521803 1003599470 := doubleAt hp_19 429521803 1003599470 (by decide)
  have hp_21 : PowerAt 2346152 484276720 1424074539 := doubleAt hp_20 484276720 1424074539 (by decide)
  have hp_22 : PowerAt 4692305 1931224902 830385013 := oddAt hp_21 1931224902 830385013 (by decide)
  have hp_23 : PowerAt 9384610 1370884046 572574685 := doubleAt hp_22 1370884046 572574685 (by decide)
  have hp_24 : PowerAt 18769220 1385995525 465355037 := doubleAt hp_23 1385995525 465355037 (by decide)
  have hp_25 : PowerAt 37538440 1332811213 761451699 := doubleAt hp_24 1332811213 761451699 (by decide)
  have hp_26 : PowerAt 75076880 1883668980 1602893104 := doubleAt hp_25 1883668980 1602893104 (by decide)
  have hp_27 : PowerAt 150153760 1808184739 652927422 := doubleAt hp_26 1808184739 652927422 (by decide)
  have hp_28 : PowerAt 300307520 730244065 2042866299 := doubleAt hp_27 730244065 2042866299 (by decide)
  have hp_29 : PowerAt 600615040 981638903 1386081848 := doubleAt hp_28 981638903 1386081848 (by decide)
  exact fibre 347377 hp_29 (by decide)
theorem tGeom_14 :
    fibrePt (transferOrd ⟨14, by decide⟩) = ((981638903 : M), (1386081848 : M)) ∧
    lineX (transferOrd ⟨14, by decide⟩).1 = (1197379751 : M) ∧
    lineY (transferOrd ⟨14, by decide⟩).1 = (2067172851 : M) ∧
    lineZ (transferOrd ⟨14, by decide⟩).1 = (743896718 : M) ∧
    zNode (transferOrd ⟨14, by decide⟩).1 = (1752331956 : M) := by
  have hu : (Exchange.line (transferOrd ⟨14, by decide⟩)).val = 347377 := by decide
  have hlo : (Exchange.line ((transferOrd ⟨14, by decide⟩).1, 0)).val = 347376 := by decide
  have hhi : (Exchange.line ((transferOrd ⟨14, by decide⟩).1, 3)).val = 347379 := by decide
  have hpt : fibrePt (transferOrd ⟨14, by decide⟩) = ((981638903 : M), (1386081848 : M)) :=
    fibrePt_of_factored _ (by rw [hu]; exact tFact_u_14)
  have hlx : lineX (transferOrd ⟨14, by decide⟩).1 = (1197379751 : M) :=
    (lineX_of_factored _ (by rw [hlo]; exact tFact_lo_14)).trans (by decide)
  have hly : lineY (transferOrd ⟨14, by decide⟩).1 = (2067172851 : M) :=
    (lineY_of_factored _ (by rw [hhi]; exact tFact_hi_14)).trans (by decide)
  have hlz : lineZ (transferOrd ⟨14, by decide⟩).1 = (743896718 : M) :=
    (lineZ_of_lineX _ hlx).trans (by decide)
  have hzn : zNode (transferOrd ⟨14, by decide⟩).1 = (1752331956 : M) :=
    (zNode_of_lineZ _ hlz).trans (by decide)
  exact ⟨hpt, hlx, hly, hlz, hzn⟩

private theorem tGoodRow_14 :
    GoodRow (transferOrd ⟨14, by decide⟩) (fun k => Run.hint tProof ⟨14, by decide⟩ k) := by
  have hu : (Exchange.line (transferOrd ⟨14, by decide⟩)).val = 347377 := by decide
  have hlo : (Exchange.line ((transferOrd ⟨14, by decide⟩).1, 0)).val = 347376 := by decide
  have hhi : (Exchange.line ((transferOrd ⟨14, by decide⟩).1, 3)).val = 347379 := by decide
  have hw : (fun k => Run.hint tProof ⟨14, by decide⟩ k) = row 317320192 1150447946 1371417691 762712183 779109318 := by
    funext k; fin_cases k
    · exact tHints_14.1
    · exact tHints_14.2.1
    · exact tHints_14.2.2.1
    · exact tHints_14.2.2.2.1
    · exact tHints_14.2.2.2.2
  rw [hw]
  refine verifyRow (transferOrd ⟨14, by decide⟩) _ (by rw [hu]; exact tFact_u_14)
    (by rw [hlo]; exact tFact_lo_14) (by rw [hhi]; exact tFact_hi_14) ?_
  intro k; fin_cases k <;> exact ⟨by decide, by decide⟩

private theorem tFact_lo_15 : V2.ZK.Honest.Trial.Domain.factored 1886392 = point 517971462 1576129644 := by
  have hp_0 : PowerAt 1 2 1268011823 := seed
  have hp_1 : PowerAt 3 26 1840308169 := oddAt hp_0 26 1840308169 (by decide)
  have hp_2 : PowerAt 7 5042 1805511207 := oddAt hp_1 5042 1805511207 (by decide)
  have hp_3 : PowerAt 14 50843527 408652122 := doubleAt hp_2 50843527 408652122 (by decide)
  have hp_4 : PowerAt 29 782111509 2035208250 := oddAt hp_3 782111509 2035208250 (by decide)
  have hp_5 : PowerAt 58 1487208781 1372260843 := doubleAt hp_4 1487208781 1372260843 (by decide)
  have hp_6 : PowerAt 116 894357328 342875169 := doubleAt hp_5 894357328 342875169 (by decide)
  have hp_7 : PowerAt 232 1705761383 185122675 := doubleAt hp_6 1705761383 185122675 (by decide)
  have hp_8 : PowerAt 465 1008240277 931344425 := oddAt hp_7 1008240277 931344425 (by decide)
  have hp_9 : PowerAt 930 1842260782 1760640718 := doubleAt hp_8 1842260782 1760640718 (by decide)
  have hp_10 : PowerAt 1860 1969457916 875529778 := doubleAt hp_9 1969457916 875529778 (by decide)
  have hp_11 : PowerAt 3721 1893248783 381481192 := oddAt hp_10 1893248783 381481192 (by decide)
  have hp_12 : PowerAt 7443 1233068160 1798280696 := oddAt hp_11 1233068160 1798280696 (by decide)
  have hp_13 : PowerAt 14886 1520926376 1278945259 := doubleAt hp_12 1520926376 1278945259 (by decide)
  have hp_14 : PowerAt 29772 1008494354 92563916 := doubleAt hp_13 1008494354 92563916 (by decide)
  have hp_15 : PowerAt 59545 698545719 1389900228 := oddAt hp_14 698545719 1389900228 (by decide)
  have hp_16 : PowerAt 119091 496362667 2076051068 := oddAt hp_15 496362667 2076051068 (by decide)
  have hp_17 : PowerAt 238183 57786041 299174860 := oddAt hp_16 57786041 299174860 (by decide)
  have hp_18 : PowerAt 476366 117553002 914066098 := doubleAt hp_17 117553002 914066098 (by decide)
  have hp_19 : PowerAt 952733 958446230 1358187069 := oddAt hp_18 958446230 1358187069 (by decide)
  have hp_20 : PowerAt 1905466 637205727 1537907651 := doubleAt hp_19 637205727 1537907651 (by decide)
  have hp_21 : PowerAt 3810932 1026662702 1663394918 := doubleAt hp_20 1026662702 1663394918 (by decide)
  have hp_22 : PowerAt 7621864 1152420419 328263340 := doubleAt hp_21 1152420419 328263340 (by decide)
  have hp_23 : PowerAt 15243728 1196533721 403315678 := doubleAt hp_22 1196533721 403315678 (by decide)
  have hp_24 : PowerAt 30487456 1446461561 1388627229 := doubleAt hp_23 1446461561 1388627229 (by decide)
  have hp_25 : PowerAt 60974912 345644890 1049014980 := doubleAt hp_24 345644890 1049014980 (by decide)
  have hp_26 : PowerAt 121949824 517971462 1576129644 := doubleAt hp_25 517971462 1576129644 (by decide)
  exact fibre 1886392 hp_26 (by decide)
private theorem tFact_hi_15 : V2.ZK.Honest.Trial.Domain.factored 1886395 = point 456343314 1187414830 := by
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
  have hp_10 : PowerAt 1768 312856505 1611160134 := doubleAt hp_9 312856505 1611160134 (by decide)
  have hp_11 : PowerAt 3537 84590528 330479116 := oddAt hp_10 84590528 330479116 (by decide)
  have hp_12 : PowerAt 7074 363188163 1781808937 := doubleAt hp_11 363188163 1781808937 (by decide)
  have hp_13 : PowerAt 14148 2001230590 310563495 := doubleAt hp_12 2001230590 310563495 (by decide)
  have hp_14 : PowerAt 28297 1446171204 1257174660 := oddAt hp_13 1446171204 1257174660 (by decide)
  have hp_15 : PowerAt 56595 1954258145 170206607 := oddAt hp_14 1954258145 170206607 (by decide)
  have hp_16 : PowerAt 113190 1689453298 1559443891 := doubleAt hp_15 1689453298 1559443891 (by decide)
  have hp_17 : PowerAt 226380 2069542768 592570657 := doubleAt hp_16 2069542768 592570657 (by decide)
  have hp_18 : PowerAt 452761 1095567570 1385960777 := oddAt hp_17 1095567570 1385960777 (by decide)
  have hp_19 : PowerAt 905523 1686014197 1402752563 := oddAt hp_18 1686014197 1402752563 (by decide)
  have hp_20 : PowerAt 1811047 879306584 1733410855 := oddAt hp_19 879306584 1733410855 (by decide)
  have hp_21 : PowerAt 3622094 1130588467 1029319315 := doubleAt hp_20 1130588467 1029319315 (by decide)
  have hp_22 : PowerAt 7244189 1285993759 273941997 := oddAt hp_21 1285993759 273941997 (by decide)
  have hp_23 : PowerAt 14488378 1954501608 1067770004 := doubleAt hp_22 1954501608 1067770004 (by decide)
  have hp_24 : PowerAt 28976756 191828475 724072939 := doubleAt hp_23 191828475 724072939 (by decide)
  have hp_25 : PowerAt 57953512 1474660129 1963992089 := doubleAt hp_24 1474660129 1963992089 (by decide)
  have hp_26 : PowerAt 115907024 1702028047 1740337776 := doubleAt hp_25 1702028047 1740337776 (by decide)
  have hp_27 : PowerAt 231814048 1380884645 85462947 := doubleAt hp_26 1380884645 85462947 (by decide)
  have hp_28 : PowerAt 463628096 1687105777 510721603 := doubleAt hp_27 1687105777 510721603 (by decide)
  have hp_29 : PowerAt 927256192 456343314 1187414830 := doubleAt hp_28 456343314 1187414830 (by decide)
  exact fibre 1886395 hp_29 (by decide)
private theorem tFact_u_15 : V2.ZK.Honest.Trial.Domain.factored 1886394 = point 960068817 456343314 := by
  have hp_0 : PowerAt 1 2 1268011823 := seed
  have hp_1 : PowerAt 2 7 777079998 := doubleAt hp_0 7 777079998 (by decide)
  have hp_2 : PowerAt 5 362 873982426 := oddAt hp_1 362 873982426 (by decide)
  have hp_3 : PowerAt 11 978122 536515175 := oddAt hp_2 978122 536515175 (by decide)
  have hp_4 : PowerAt 23 691927567 1485906996 := oddAt hp_3 691927567 1485906996 (by decide)
  have hp_5 : PowerAt 46 1969372712 2106756523 := doubleAt hp_4 1969372712 2106756523 (by decide)
  have hp_6 : PowerAt 93 1406255700 949804171 := oddAt hp_5 1406255700 949804171 (by decide)
  have hp_7 : PowerAt 186 522032805 1817076066 := doubleAt hp_6 522032805 1817076066 (by decide)
  have hp_8 : PowerAt 372 1865434190 2013555186 := doubleAt hp_7 1865434190 2013555186 (by decide)
  have hp_9 : PowerAt 744 1746837725 1648052895 := doubleAt hp_8 1746837725 1648052895 (by decide)
  have hp_10 : PowerAt 1489 457088591 1185345901 := oddAt hp_9 457088591 1185345901 (by decide)
  have hp_11 : PowerAt 2978 2146192279 971709341 := doubleAt hp_10 2146192279 971709341 (by decide)
  have hp_12 : PowerAt 5956 220519056 952431456 := doubleAt hp_11 220519056 952431456 (by decide)
  have hp_13 : PowerAt 11913 1671683043 680900457 := oddAt hp_12 1671683043 680900457 (by decide)
  have hp_14 : PowerAt 23827 795758825 582235422 := oddAt hp_13 795758825 582235422 (by decide)
  have hp_15 : PowerAt 47654 46378270 280729913 := doubleAt hp_14 46378270 280729913 (by decide)
  have hp_16 : PowerAt 95308 1370075165 1251866879 := doubleAt hp_15 1370075165 1251866879 (by decide)
  have hp_17 : PowerAt 190617 1909124554 447732914 := oddAt hp_16 1909124554 447732914 (by decide)
  have hp_18 : PowerAt 381235 2111331668 976190189 := oddAt hp_17 2111331668 976190189 (by decide)
  have hp_19 : PowerAt 762471 1842611046 30752634 := oddAt hp_18 1842611046 30752634 (by decide)
  have hp_20 : PowerAt 1524942 913310514 2124461006 := doubleAt hp_19 913310514 2124461006 (by decide)
  have hp_21 : PowerAt 3049885 947846944 929771475 := oddAt hp_20 947846944 929771475 (by decide)
  have hp_22 : PowerAt 6099770 1969275511 2024935561 := doubleAt hp_21 1969275511 2024935561 (by decide)
  have hp_23 : PowerAt 12199540 1027047407 347538287 := doubleAt hp_22 1027047407 347538287 (by decide)
  have hp_24 : PowerAt 24399080 2010119745 916648247 := doubleAt hp_23 2010119745 916648247 (by decide)
  have hp_25 : PowerAt 48798160 261240441 883042947 := doubleAt hp_24 261240441 883042947 (by decide)
  have hp_26 : PowerAt 97596320 989880818 259372170 := doubleAt hp_25 989880818 259372170 (by decide)
  have hp_27 : PowerAt 195192640 425149982 396002048 := doubleAt hp_26 425149982 396002048 (by decide)
  have hp_28 : PowerAt 390385280 960068817 456343314 := doubleAt hp_27 960068817 456343314 (by decide)
  exact fibre 1886394 hp_28 (by decide)
theorem tGeom_15 :
    fibrePt (transferOrd ⟨15, by decide⟩) = ((960068817 : M), (456343314 : M)) ∧
    lineX (transferOrd ⟨15, by decide⟩).1 = (1055097279 : M) ∧
    lineY (transferOrd ⟨15, by decide⟩).1 = (83566791 : M) ∧
    lineZ (transferOrd ⟨15, by decide⟩).1 = (2059668768 : M) ∧
    zNode (transferOrd ⟨15, by decide⟩).1 = (517362331 : M) := by
  have hu : (Exchange.line (transferOrd ⟨15, by decide⟩)).val = 1886394 := by decide
  have hlo : (Exchange.line ((transferOrd ⟨15, by decide⟩).1, 0)).val = 1886392 := by decide
  have hhi : (Exchange.line ((transferOrd ⟨15, by decide⟩).1, 3)).val = 1886395 := by decide
  have hpt : fibrePt (transferOrd ⟨15, by decide⟩) = ((960068817 : M), (456343314 : M)) :=
    fibrePt_of_factored _ (by rw [hu]; exact tFact_u_15)
  have hlx : lineX (transferOrd ⟨15, by decide⟩).1 = (1055097279 : M) :=
    (lineX_of_factored _ (by rw [hlo]; exact tFact_lo_15)).trans (by decide)
  have hly : lineY (transferOrd ⟨15, by decide⟩).1 = (83566791 : M) :=
    (lineY_of_factored _ (by rw [hhi]; exact tFact_hi_15)).trans (by decide)
  have hlz : lineZ (transferOrd ⟨15, by decide⟩).1 = (2059668768 : M) :=
    (lineZ_of_lineX _ hlx).trans (by decide)
  have hzn : zNode (transferOrd ⟨15, by decide⟩).1 = (517362331 : M) :=
    (zNode_of_lineZ _ hlz).trans (by decide)
  exact ⟨hpt, hlx, hly, hlz, hzn⟩

private theorem tGoodRow_15 :
    GoodRow (transferOrd ⟨15, by decide⟩) (fun k => Run.hint tProof ⟨15, by decide⟩ k) := by
  have hu : (Exchange.line (transferOrd ⟨15, by decide⟩)).val = 1886394 := by decide
  have hlo : (Exchange.line ((transferOrd ⟨15, by decide⟩).1, 0)).val = 1886392 := by decide
  have hhi : (Exchange.line ((transferOrd ⟨15, by decide⟩).1, 3)).val = 1886395 := by decide
  have hw : (fun k => Run.hint tProof ⟨15, by decide⟩ k) = row 1385271414 1851207733 1153421489 466478008 532536377 := by
    funext k; fin_cases k
    · exact tHints_15.1
    · exact tHints_15.2.1
    · exact tHints_15.2.2.1
    · exact tHints_15.2.2.2.1
    · exact tHints_15.2.2.2.2
  rw [hw]
  refine verifyRow (transferOrd ⟨15, by decide⟩) _ (by rw [hu]; exact tFact_u_15)
    (by rw [hlo]; exact tFact_lo_15) (by rw [hhi]; exact tFact_hi_15) ?_
  intro k; fin_cases k <;> exact ⟨by decide, by decide⟩

private theorem tFact_lo_16 : V2.ZK.Honest.Trial.Domain.factored 1892636 = point 1203271025 1717929378 := by
  have hp_0 : PowerAt 1 2 1268011823 := seed
  have hp_1 : PowerAt 3 26 1840308169 := oddAt hp_0 26 1840308169 (by decide)
  have hp_2 : PowerAt 7 5042 1805511207 := oddAt hp_1 5042 1805511207 (by decide)
  have hp_3 : PowerAt 14 50843527 408652122 := doubleAt hp_2 50843527 408652122 (by decide)
  have hp_4 : PowerAt 28 1465904841 1488825434 := doubleAt hp_3 1465904841 1488825434 (by decide)
  have hp_5 : PowerAt 56 1662653600 373479491 := doubleAt hp_4 1662653600 373479491 (by decide)
  have hp_6 : PowerAt 113 1539908113 1295392627 := oddAt hp_5 1539908113 1295392627 (by decide)
  have hp_7 : PowerAt 226 907508540 886854930 := doubleAt hp_6 907508540 886854930 (by decide)
  have hp_8 : PowerAt 452 233641138 250640687 := doubleAt hp_7 233641138 250640687 (by decide)
  have hp_9 : PowerAt 904 1367889452 60689743 := doubleAt hp_8 1367889452 60689743 (by decide)
  have hp_10 : PowerAt 1808 1868655533 366044347 := doubleAt hp_9 1868655533 366044347 (by decide)
  have hp_11 : PowerAt 3617 1720178161 143152232 := oddAt hp_10 1720178161 143152232 (by decide)
  have hp_12 : PowerAt 7235 308922285 465942459 := oddAt hp_11 308922285 465942459 (by decide)
  have hp_13 : PowerAt 14471 19510791 1062569135 := oddAt hp_12 19510791 1062569135 (by decide)
  have hp_14 : PowerAt 28942 995971392 1854583439 := doubleAt hp_13 995971392 1854583439 (by decide)
  have hp_15 : PowerAt 57884 2074326493 382128126 := doubleAt hp_14 2074326493 382128126 (by decide)
  have hp_16 : PowerAt 115769 763094587 186133364 := oddAt hp_15 763094587 186133364 (by decide)
  have hp_17 : PowerAt 231539 1161134161 1582868259 := oddAt hp_16 1161134161 1582868259 (by decide)
  have hp_18 : PowerAt 463079 1971580714 43523160 := oddAt hp_17 1971580714 43523160 (by decide)
  have hp_19 : PowerAt 926158 1755207732 1437141436 := doubleAt hp_18 1755207732 1437141436 (by decide)
  have hp_20 : PowerAt 1852317 1073044875 150600085 := oddAt hp_19 1073044875 150600085 (by decide)
  have hp_21 : PowerAt 3704634 1885556683 1962263946 := doubleAt hp_20 1885556683 1962263946 (by decide)
  have hp_22 : PowerAt 7409268 622724948 64097423 := doubleAt hp_21 622724948 64097423 (by decide)
  have hp_23 : PowerAt 14818536 357707183 1212369408 := doubleAt hp_22 357707183 1212369408 (by decide)
  have hp_24 : PowerAt 29637072 195056321 1947601427 := doubleAt hp_23 195056321 1947601427 (by decide)
  have hp_25 : PowerAt 59274144 1176312081 1988490132 := doubleAt hp_24 1176312081 1988490132 (by decide)
  have hp_26 : PowerAt 118548288 1164728913 146646833 := doubleAt hp_25 1164728913 146646833 (by decide)
  have hp_27 : PowerAt 237096576 1203271025 1717929378 := doubleAt hp_26 1203271025 1717929378 (by decide)
  exact fibre 1892636 hp_27 (by decide)
private theorem tFact_hi_16 : V2.ZK.Honest.Trial.Domain.factored 1892639 = point 135831213 41275874 := by
  have hp_0 : PowerAt 1 2 1268011823 := seed
  have hp_1 : PowerAt 3 26 1840308169 := oddAt hp_0 26 1840308169 (by decide)
  have hp_2 : PowerAt 7 5042 1805511207 := oddAt hp_1 5042 1805511207 (by decide)
  have hp_3 : PowerAt 15 189750626 1346701334 := oddAt hp_2 189750626 1346701334 (by decide)
  have hp_4 : PowerAt 31 1573085977 950501897 := oddAt hp_3 1573085977 950501897 (by decide)
  have hp_5 : PowerAt 62 440589667 369146577 := doubleAt hp_4 440589667 369146577 (by decide)
  have hp_6 : PowerAt 124 264684109 401121384 := doubleAt hp_5 264684109 401121384 (by decide)
  have hp_7 : PowerAt 248 1426926249 1272112238 := doubleAt hp_6 1426926249 1272112238 (by decide)
  have hp_8 : PowerAt 497 1059925606 108581787 := oddAt hp_7 1059925606 108581787 (by decide)
  have hp_9 : PowerAt 994 1457960069 1228264822 := doubleAt hp_8 1457960069 1228264822 (by decide)
  have hp_10 : PowerAt 1988 1787682554 26082154 := doubleAt hp_9 1787682554 26082154 (by decide)
  have hp_11 : PowerAt 3976 77350242 112557480 := doubleAt hp_10 77350242 112557480 (by decide)
  have hp_12 : PowerAt 7952 1691416901 1575779874 := doubleAt hp_11 1691416901 1575779874 (by decide)
  have hp_13 : PowerAt 15905 2024314089 1562241049 := oddAt hp_12 2024314089 1562241049 (by decide)
  have hp_14 : PowerAt 31811 1673121232 1150432164 := oddAt hp_13 1673121232 1150432164 (by decide)
  have hp_15 : PowerAt 63623 2123175245 253427392 := oddAt hp_14 2123175245 253427392 (by decide)
  have hp_16 : PowerAt 127246 57421108 1097281930 := doubleAt hp_15 57421108 1097281930 (by decide)
  have hp_17 : PowerAt 254492 1206222900 1699088055 := doubleAt hp_16 1206222900 1699088055 (by decide)
  have hp_18 : PowerAt 508985 224974103 99651358 := oddAt hp_17 224974103 99651358 (by decide)
  have hp_19 : PowerAt 1017971 938753194 367671125 := oddAt hp_18 938753194 367671125 (by decide)
  have hp_20 : PowerAt 2035943 1183444748 1112427105 := oddAt hp_19 1183444748 1112427105 (by decide)
  have hp_21 : PowerAt 4071886 1641919824 1461624754 := doubleAt hp_20 1641919824 1461624754 (by decide)
  have hp_22 : PowerAt 8143773 1244607459 2114206811 := oddAt hp_21 1244607459 2114206811 (by decide)
  have hp_23 : PowerAt 16287546 2109325662 51061363 := doubleAt hp_22 2109325662 51061363 (by decide)
  have hp_24 : PowerAt 32575092 651260804 609175326 := doubleAt hp_23 651260804 609175326 (by decide)
  have hp_25 : PowerAt 65150184 450567875 1218982295 := doubleAt hp_24 450567875 1218982295 (by decide)
  have hp_26 : PowerAt 130300368 233670726 1051854501 := doubleAt hp_25 233670726 1051854501 (by decide)
  have hp_27 : PowerAt 260600736 1867831097 227658837 := doubleAt hp_26 1867831097 227658837 (by decide)
  have hp_28 : PowerAt 521201472 39604328 1434885947 := doubleAt hp_27 39604328 1434885947 (by decide)
  have hp_29 : PowerAt 1042402944 135831213 41275874 := doubleAt hp_28 135831213 41275874 (by decide)
  exact fibre 1892639 hp_29 (by decide)
private theorem tFact_u_16 : V2.ZK.Honest.Trial.Domain.factored 1892638 = point 2106207773 135831213 := by
  have hp_0 : PowerAt 1 2 1268011823 := seed
  have hp_1 : PowerAt 3 26 1840308169 := oddAt hp_0 26 1840308169 (by decide)
  have hp_2 : PowerAt 7 5042 1805511207 := oddAt hp_1 5042 1805511207 (by decide)
  have hp_3 : PowerAt 15 189750626 1346701334 := oddAt hp_2 189750626 1346701334 (by decide)
  have hp_4 : PowerAt 30 1662541195 209556625 := doubleAt hp_3 1662541195 209556625 (by decide)
  have hp_5 : PowerAt 60 1978400158 1658303135 := doubleAt hp_4 1978400158 1658303135 (by decide)
  have hp_6 : PowerAt 120 1743886464 1431800964 := doubleAt hp_5 1743886464 1431800964 (by decide)
  have hp_7 : PowerAt 241 1081438383 1299194113 := oddAt hp_6 1081438383 1299194113 (by decide)
  have hp_8 : PowerAt 482 604694560 1964390835 := doubleAt hp_7 604694560 1964390835 (by decide)
  have hp_9 : PowerAt 964 2118143742 705646937 := doubleAt hp_8 2118143742 705646937 (by decide)
  have hp_10 : PowerAt 1928 936181679 1735398398 := doubleAt hp_9 936181679 1735398398 (by decide)
  have hp_11 : PowerAt 3856 288562008 235863280 := doubleAt hp_10 288562008 235863280 (by decide)
  have hp_12 : PowerAt 7713 524464538 1555056755 := oddAt hp_11 524464538 1555056755 (by decide)
  have hp_13 : PowerAt 15427 698285188 1306876611 := oddAt hp_12 698285188 1306876611 (by decide)
  have hp_14 : PowerAt 30855 1527294455 904422773 := oddAt hp_13 1527294455 904422773 (by decide)
  have hp_15 : PowerAt 61710 1443675428 778436159 := doubleAt hp_14 1443675428 778436159 (by decide)
  have hp_16 : PowerAt 123420 1643026681 241357212 := doubleAt hp_15 1643026681 241357212 (by decide)
  have hp_17 : PowerAt 246841 1191185188 1246344877 := oddAt hp_16 1191185188 1246344877 (by decide)
  have hp_18 : PowerAt 493683 1758001342 1326269100 := oddAt hp_17 1758001342 1326269100 (by decide)
  have hp_19 : PowerAt 987367 2121151526 2103868602 := oddAt hp_18 2121151526 2103868602 (by decide)
  have hp_20 : PowerAt 1974734 5346914 480922396 := doubleAt hp_19 5346914 480922396 (by decide)
  have hp_21 : PowerAt 3949469 239119346 2065311300 := oddAt hp_20 239119346 2065311300 (by decide)
  have hp_22 : PowerAt 7898938 1277619738 1509510608 := doubleAt hp_21 1277619738 1509510608 (by decide)
  have hp_23 : PowerAt 15797876 1425359475 1478579561 := doubleAt hp_22 1425359475 1478579561 (by decide)
  have hp_24 : PowerAt 31595752 1669495200 905206668 := doubleAt hp_23 1669495200 905206668 (by decide)
  have hp_25 : PowerAt 63191504 457833030 101761920 := doubleAt hp_24 457833030 101761920 (by decide)
  have hp_26 : PowerAt 126383008 1960072948 278331217 := doubleAt hp_25 1960072948 278331217 (by decide)
  have hp_27 : PowerAt 252766016 1486236885 2010240994 := doubleAt hp_26 1486236885 2010240994 (by decide)
  have hp_28 : PowerAt 505532032 2106207773 135831213 := doubleAt hp_27 2106207773 135831213 (by decide)
  exact fibre 1892638 hp_28 (by decide)
theorem tGeom_16 :
    fibrePt (transferOrd ⟨16, by decide⟩) = ((2106207773 : M), (135831213 : M)) ∧
    lineX (transferOrd ⟨16, by decide⟩).1 = (1023430648 : M) ∧
    lineY (transferOrd ⟨16, by decide⟩).1 = (1721381620 : M) ∧
    lineZ (transferOrd ⟨16, by decide⟩).1 = (1276811504 : M) ∧
    zNode (transferOrd ⟨16, by decide⟩).1 = (851114055 : M) := by
  have hu : (Exchange.line (transferOrd ⟨16, by decide⟩)).val = 1892638 := by decide
  have hlo : (Exchange.line ((transferOrd ⟨16, by decide⟩).1, 0)).val = 1892636 := by decide
  have hhi : (Exchange.line ((transferOrd ⟨16, by decide⟩).1, 3)).val = 1892639 := by decide
  have hpt : fibrePt (transferOrd ⟨16, by decide⟩) = ((2106207773 : M), (135831213 : M)) :=
    fibrePt_of_factored _ (by rw [hu]; exact tFact_u_16)
  have hlx : lineX (transferOrd ⟨16, by decide⟩).1 = (1023430648 : M) :=
    (lineX_of_factored _ (by rw [hlo]; exact tFact_lo_16)).trans (by decide)
  have hly : lineY (transferOrd ⟨16, by decide⟩).1 = (1721381620 : M) :=
    (lineY_of_factored _ (by rw [hhi]; exact tFact_hi_16)).trans (by decide)
  have hlz : lineZ (transferOrd ⟨16, by decide⟩).1 = (1276811504 : M) :=
    (lineZ_of_lineX _ hlx).trans (by decide)
  have hzn : zNode (transferOrd ⟨16, by decide⟩).1 = (851114055 : M) :=
    (zNode_of_lineZ _ hlz).trans (by decide)
  exact ⟨hpt, hlx, hly, hlz, hzn⟩

private theorem tGoodRow_16 :
    GoodRow (transferOrd ⟨16, by decide⟩) (fun k => Run.hint tProof ⟨16, by decide⟩ k) := by
  have hu : (Exchange.line (transferOrd ⟨16, by decide⟩)).val = 1892638 := by decide
  have hlo : (Exchange.line ((transferOrd ⟨16, by decide⟩).1, 0)).val = 1892636 := by decide
  have hhi : (Exchange.line ((transferOrd ⟨16, by decide⟩).1, 3)).val = 1892639 := by decide
  have hw : (fun k => Run.hint tProof ⟨16, by decide⟩ k) = row 1011069094 22430498 615578046 1798807120 639736882 := by
    funext k; fin_cases k
    · exact tHints_16.1
    · exact tHints_16.2.1
    · exact tHints_16.2.2.1
    · exact tHints_16.2.2.2.1
    · exact tHints_16.2.2.2.2
  rw [hw]
  refine verifyRow (transferOrd ⟨16, by decide⟩) _ (by rw [hu]; exact tFact_u_16)
    (by rw [hlo]; exact tFact_lo_16) (by rw [hhi]; exact tFact_hi_16) ?_
  intro k; fin_cases k <;> exact ⟨by decide, by decide⟩

private theorem tFact_lo_17 : V2.ZK.Honest.Trial.Domain.factored 1229652 = point 1360272327 1165069770 := by
  have hp_0 : PowerAt 1 2 1268011823 := seed
  have hp_1 : PowerAt 2 7 777079998 := doubleAt hp_0 7 777079998 (by decide)
  have hp_2 : PowerAt 5 362 873982426 := oddAt hp_1 362 873982426 (by decide)
  have hp_3 : PowerAt 10 262087 1403084206 := doubleAt hp_2 262087 1403084206 (by decide)
  have hp_4 : PowerAt 21 1605013240 168852095 := oddAt hp_3 1605013240 168852095 (by decide)
  have hp_5 : PowerAt 42 292568953 1233748517 := doubleAt hp_4 292568953 1233748517 (by decide)
  have hp_6 : PowerAt 85 807730929 1079284455 := oddAt hp_5 807730929 1079284455 (by decide)
  have hp_7 : PowerAt 171 617956980 1693803782 := oddAt hp_6 617956980 1693803782 (by decide)
  have hp_8 : PowerAt 342 1980366618 934891035 := doubleAt hp_7 1980366618 934891035 (by decide)
  have hp_9 : PowerAt 684 633764744 1139409834 := doubleAt hp_8 633764744 1139409834 (by decide)
  have hp_10 : PowerAt 1368 1514395361 2134321615 := doubleAt hp_9 1514395361 2134321615 (by decide)
  have hp_11 : PowerAt 2736 1133836227 2057567625 := doubleAt hp_10 1133836227 2057567625 (by decide)
  have hp_12 : PowerAt 5473 1207807665 1359225612 := oddAt hp_11 1207807665 1359225612 (by decide)
  have hp_13 : PowerAt 10947 318279965 2028901766 := oddAt hp_12 318279965 2028901766 (by decide)
  have hp_14 : PowerAt 21894 579031447 1525183776 := doubleAt hp_13 579031447 1525183776 (by decide)
  have hp_15 : PowerAt 43789 1584681291 1392190842 := oddAt hp_14 1584681291 1392190842 (by decide)
  have hp_16 : PowerAt 87578 1056414245 367450403 := doubleAt hp_15 1056414245 367450403 (by decide)
  have hp_17 : PowerAt 175156 912296772 487538214 := doubleAt hp_16 912296772 487538214 (by decide)
  have hp_18 : PowerAt 350313 16247654 563336149 := oddAt hp_17 16247654 563336149 (by decide)
  have hp_19 : PowerAt 700626 781490599 1849552321 := doubleAt hp_18 781490599 1849552321 (by decide)
  have hp_20 : PowerAt 1401253 1609789193 1123499918 := oddAt hp_19 1609789193 1123499918 (by decide)
  have hp_21 : PowerAt 2802506 1649929268 242832711 := doubleAt hp_20 1649929268 242832711 (by decide)
  have hp_22 : PowerAt 5605012 28152137 2131048903 := doubleAt hp_21 28152137 2131048903 (by decide)
  have hp_23 : PowerAt 11210024 38195426 79229150 := doubleAt hp_22 38195426 79229150 (by decide)
  have hp_24 : PowerAt 22420048 1545914992 260376880 := doubleAt hp_23 1545914992 260376880 (by decide)
  have hp_25 : PowerAt 44840096 601079080 851440417 := doubleAt hp_24 601079080 851440417 (by decide)
  have hp_26 : PowerAt 89680192 729186280 868848666 := doubleAt hp_25 729186280 868848666 (by decide)
  have hp_27 : PowerAt 179360384 1360272327 1165069770 := doubleAt hp_26 1360272327 1165069770 (by decide)
  exact fibre 1229652 hp_27 (by decide)
private theorem tFact_hi_17 : V2.ZK.Honest.Trial.Domain.factored 1229655 = point 956396637 725019002 := by
  have hp_0 : PowerAt 1 2 1268011823 := seed
  have hp_1 : PowerAt 3 26 1840308169 := oddAt hp_0 26 1840308169 (by decide)
  have hp_2 : PowerAt 7 5042 1805511207 := oddAt hp_1 5042 1805511207 (by decide)
  have hp_3 : PowerAt 14 50843527 408652122 := doubleAt hp_2 50843527 408652122 (by decide)
  have hp_4 : PowerAt 29 782111509 2035208250 := oddAt hp_3 782111509 2035208250 (by decide)
  have hp_5 : PowerAt 58 1487208781 1372260843 := doubleAt hp_4 1487208781 1372260843 (by decide)
  have hp_6 : PowerAt 117 1804617719 1766370095 := oddAt hp_5 1804617719 1766370095 (by decide)
  have hp_7 : PowerAt 234 1023252104 151076554 := doubleAt hp_6 1023252104 151076554 (by decide)
  have hp_8 : PowerAt 469 589857307 324973244 := oddAt hp_7 589857307 324973244 (by decide)
  have hp_9 : PowerAt 939 2014287210 800022274 := oddAt hp_8 2014287210 800022274 (by decide)
  have hp_10 : PowerAt 1878 1417384929 2105765945 := doubleAt hp_9 1417384929 2105765945 (by decide)
  have hp_11 : PowerAt 3756 516532814 2019661852 := doubleAt hp_10 516532814 2019661852 (by decide)
  have hp_12 : PowerAt 7512 1583278755 526316341 := doubleAt hp_11 1583278755 526316341 (by decide)
  have hp_13 : PowerAt 15024 1085023637 1018467628 := doubleAt hp_12 1085023637 1018467628 (by decide)
  have hp_14 : PowerAt 30049 1478936754 1484313825 := oddAt hp_13 1478936754 1484313825 (by decide)
  have hp_15 : PowerAt 60099 1121044526 1793273664 := oddAt hp_14 1121044526 1793273664 (by decide)
  have hp_16 : PowerAt 120198 621489416 2039586803 := doubleAt hp_15 621489416 2039586803 (by decide)
  have hp_17 : PowerAt 240397 230588444 1379040976 := oddAt hp_16 230588444 1379040976 (by decide)
  have hp_18 : PowerAt 480794 105619764 1749199283 := doubleAt hp_17 105619764 1749199283 (by decide)
  have hp_19 : PowerAt 961588 345205944 296455004 := doubleAt hp_18 345205944 296455004 (by decide)
  have hp_20 : PowerAt 1923177 856362576 793361006 := oddAt hp_19 856362576 793361006 (by decide)
  have hp_21 : PowerAt 3846354 1611616951 497252495 := doubleAt hp_20 1611616951 497252495 (by decide)
  have hp_22 : PowerAt 7692709 2053877475 924252047 := oddAt hp_21 2053877475 924252047 (by decide)
  have hp_23 : PowerAt 15385418 1956772482 304866419 := doubleAt hp_22 1956772482 304866419 (by decide)
  have hp_24 : PowerAt 30770836 232331796 1619536999 := doubleAt hp_23 232331796 1619536999 (by decide)
  have hp_25 : PowerAt 61541672 69154348 265091625 := doubleAt hp_24 69154348 265091625 (by decide)
  have hp_26 : PowerAt 123083344 344007965 1190252131 := doubleAt hp_25 344007965 1190252131 (by decide)
  have hp_27 : PowerAt 246166688 1875412572 116529525 := doubleAt hp_26 1875412572 116529525 (by decide)
  have hp_28 : PowerAt 492333376 1070000248 966422371 := doubleAt hp_27 1070000248 966422371 (by decide)
  have hp_29 : PowerAt 984666752 956396637 725019002 := doubleAt hp_28 956396637 725019002 (by decide)
  exact fibre 1229655 hp_29 (by decide)
private theorem tFact_u_17 : V2.ZK.Honest.Trial.Domain.factored 1229653 = point 1165069770 787211320 := by
  have hp_0 : PowerAt 1 2 1268011823 := seed
  have hp_1 : PowerAt 2 7 777079998 := doubleAt hp_0 7 777079998 (by decide)
  have hp_2 : PowerAt 5 362 873982426 := oddAt hp_1 362 873982426 (by decide)
  have hp_3 : PowerAt 10 262087 1403084206 := doubleAt hp_2 262087 1403084206 (by decide)
  have hp_4 : PowerAt 21 1605013240 168852095 := oddAt hp_3 1605013240 168852095 (by decide)
  have hp_5 : PowerAt 42 292568953 1233748517 := doubleAt hp_4 292568953 1233748517 (by decide)
  have hp_6 : PowerAt 85 807730929 1079284455 := oddAt hp_5 807730929 1079284455 (by decide)
  have hp_7 : PowerAt 170 1200476557 337352944 := doubleAt hp_6 1200476557 337352944 (by decide)
  have hp_8 : PowerAt 341 1827617895 657241266 := oddAt hp_7 1827617895 657241266 (by decide)
  have hp_9 : PowerAt 683 924160547 1701326575 := oddAt hp_8 924160547 1701326575 (by decide)
  have hp_10 : PowerAt 1366 1572666370 1283663724 := doubleAt hp_9 1572666370 1283663724 (by decide)
  have hp_11 : PowerAt 2732 659769978 911851908 := doubleAt hp_10 659769978 911851908 (by decide)
  have hp_12 : PowerAt 5464 834106225 107622243 := doubleAt hp_11 834106225 107622243 (by decide)
  have hp_13 : PowerAt 10928 702047839 987133663 := doubleAt hp_12 702047839 987133663 (by decide)
  have hp_14 : PowerAt 21857 478183215 1078007275 := oddAt hp_13 478183215 1078007275 (by decide)
  have hp_15 : PowerAt 43715 551942499 2071968169 := oddAt hp_14 551942499 2071968169 (by decide)
  have hp_16 : PowerAt 87430 1292414036 600440267 := doubleAt hp_15 1292414036 600440267 (by decide)
  have hp_17 : PowerAt 174861 757265273 1051227494 := oddAt hp_16 757265273 1051227494 (by decide)
  have hp_18 : PowerAt 349722 1530599385 1097287892 := doubleAt hp_17 1530599385 1097287892 (by decide)
  have hp_19 : PowerAt 699444 243904067 388157068 := doubleAt hp_18 243904067 388157068 (by decide)
  have hp_20 : PowerAt 1398889 1303360921 1179049486 := oddAt hp_19 1303360921 1179049486 (by decide)
  have hp_21 : PowerAt 2797778 38541889 254242069 := doubleAt hp_20 38541889 254242069 (by decide)
  have hp_22 : PowerAt 5595557 328245764 361869148 := oddAt hp_21 328245764 361869148 (by decide)
  have hp_23 : PowerAt 11191114 202196780 76933460 := doubleAt hp_22 202196780 76933460 (by decide)
  have hp_24 : PowerAt 22382228 1590156432 1314511916 := doubleAt hp_23 1590156432 1314511916 (by decide)
  have hp_25 : PowerAt 44764456 1479354889 670300751 := doubleAt hp_24 1479354889 670300751 (by decide)
  have hp_26 : PowerAt 89528912 1973304345 1679503236 := doubleAt hp_25 1973304345 1679503236 (by decide)
  have hp_27 : PowerAt 179057824 102205399 1384012740 := doubleAt hp_26 102205399 1384012740 (by decide)
  have hp_28 : PowerAt 358115648 167862080 169412691 := doubleAt hp_27 167862080 169412691 (by decide)
  have hp_29 : PowerAt 716231296 1165069770 787211320 := doubleAt hp_28 1165069770 787211320 (by decide)
  exact fibre 1229653 hp_29 (by decide)
theorem tGeom_17 :
    fibrePt (transferOrd ⟨17, by decide⟩) = ((1165069770 : M), (787211320 : M)) ∧
    lineX (transferOrd ⟨17, by decide⟩).1 = (1995314690 : M) ∧
    lineY (transferOrd ⟨17, by decide⟩).1 = (1107520223 : M) ∧
    lineZ (transferOrd ⟨17, by decide⟩).1 = (1748637411 : M) ∧
    zNode (transferOrd ⟨17, by decide⟩).1 = (1267505581 : M) := by
  have hu : (Exchange.line (transferOrd ⟨17, by decide⟩)).val = 1229653 := by decide
  have hlo : (Exchange.line ((transferOrd ⟨17, by decide⟩).1, 0)).val = 1229652 := by decide
  have hhi : (Exchange.line ((transferOrd ⟨17, by decide⟩).1, 3)).val = 1229655 := by decide
  have hpt : fibrePt (transferOrd ⟨17, by decide⟩) = ((1165069770 : M), (787211320 : M)) :=
    fibrePt_of_factored _ (by rw [hu]; exact tFact_u_17)
  have hlx : lineX (transferOrd ⟨17, by decide⟩).1 = (1995314690 : M) :=
    (lineX_of_factored _ (by rw [hlo]; exact tFact_lo_17)).trans (by decide)
  have hly : lineY (transferOrd ⟨17, by decide⟩).1 = (1107520223 : M) :=
    (lineY_of_factored _ (by rw [hhi]; exact tFact_hi_17)).trans (by decide)
  have hlz : lineZ (transferOrd ⟨17, by decide⟩).1 = (1748637411 : M) :=
    (lineZ_of_lineX _ hlx).trans (by decide)
  have hzn : zNode (transferOrd ⟨17, by decide⟩).1 = (1267505581 : M) :=
    (zNode_of_lineZ _ hlz).trans (by decide)
  exact ⟨hpt, hlx, hly, hlz, hzn⟩

private theorem tGoodRow_17 :
    GoodRow (transferOrd ⟨17, by decide⟩) (fun k => Run.hint tProof ⟨17, by decide⟩ k) := by
  have hu : (Exchange.line (transferOrd ⟨17, by decide⟩)).val = 1229653 := by decide
  have hlo : (Exchange.line ((transferOrd ⟨17, by decide⟩).1, 0)).val = 1229652 := by decide
  have hhi : (Exchange.line ((transferOrd ⟨17, by decide⟩).1, 3)).val = 1229655 := by decide
  have hw : (fun k => Run.hint tProof ⟨17, by decide⟩ k) = row 535603999 414623854 1436220136 1327032054 525928888 := by
    funext k; fin_cases k
    · exact tHints_17.1
    · exact tHints_17.2.1
    · exact tHints_17.2.2.1
    · exact tHints_17.2.2.2.1
    · exact tHints_17.2.2.2.2
  rw [hw]
  refine verifyRow (transferOrd ⟨17, by decide⟩) _ (by rw [hu]; exact tFact_u_17)
    (by rw [hlo]; exact tFact_lo_17) (by rw [hhi]; exact tFact_hi_17) ?_
  intro k; fin_cases k <;> exact ⟨by decide, by decide⟩

private theorem tFact_lo_18 : V2.ZK.Honest.Trial.Domain.factored 288148 = point 801564974 388420024 := by
  have hp_0 : PowerAt 1 2 1268011823 := seed
  have hp_1 : PowerAt 2 7 777079998 := doubleAt hp_0 7 777079998 (by decide)
  have hp_2 : PowerAt 5 362 873982426 := oddAt hp_1 362 873982426 (by decide)
  have hp_3 : PowerAt 10 262087 1403084206 := doubleAt hp_2 262087 1403084206 (by decide)
  have hp_4 : PowerAt 20 2087721376 798589519 := doubleAt hp_3 2087721376 798589519 (by decide)
  have hp_5 : PowerAt 41 2015439815 1268983748 := oddAt hp_4 2015439815 1268983748 (by decide)
  have hp_6 : PowerAt 83 1069733101 25059729 := oddAt hp_5 1069733101 25059729 (by decide)
  have hp_7 : PowerAt 166 1545644833 1423557268 := doubleAt hp_6 1545644833 1423557268 (by decide)
  have hp_8 : PowerAt 333 632550734 664000417 := oddAt hp_7 632550734 664000417 (by decide)
  have hp_9 : PowerAt 666 444257581 1162367478 := doubleAt hp_8 444257581 1162367478 (by decide)
  have hp_10 : PowerAt 1332 331648197 1727170153 := doubleAt hp_9 331648197 1727170153 (by decide)
  have hp_11 : PowerAt 2665 1024777365 53729036 := oddAt hp_10 1024777365 53729036 (by decide)
  have hp_12 : PowerAt 5331 1608404179 1687790113 := oddAt hp_11 1608404179 1687790113 (by decide)
  have hp_13 : PowerAt 10662 1839129609 1400001724 := doubleAt hp_12 1839129609 1400001724 (by decide)
  have hp_14 : PowerAt 21324 473617370 1140242717 := doubleAt hp_13 473617370 1140242717 (by decide)
  have hp_15 : PowerAt 42648 1218828984 1282899185 := doubleAt hp_14 1218828984 1282899185 (by decide)
  have hp_16 : PowerAt 85297 1939843542 1127309047 := oddAt hp_15 1939843542 1127309047 (by decide)
  have hp_17 : PowerAt 170594 702797427 1612921487 := doubleAt hp_16 702797427 1612921487 (by decide)
  have hp_18 : PowerAt 341188 1318585644 739541268 := doubleAt hp_17 1318585644 739541268 (by decide)
  have hp_19 : PowerAt 682376 1228502227 569956467 := doubleAt hp_18 1228502227 569956467 (by decide)
  have hp_20 : PowerAt 1364753 1409382784 1029353483 := oddAt hp_19 1409382784 1029353483 (by decide)
  have hp_21 : PowerAt 2729506 1201168120 2109268467 := doubleAt hp_20 1201168120 2109268467 (by decide)
  have hp_22 : PowerAt 5459012 1133354489 56141602 := doubleAt hp_21 1133354489 56141602 (by decide)
  have hp_23 : PowerAt 10918024 1054372992 712051374 := doubleAt hp_22 1054372992 712051374 (by decide)
  have hp_24 : PowerAt 21836048 1472118218 1510304542 := doubleAt hp_23 1472118218 1510304542 (by decide)
  have hp_25 : PowerAt 43672096 426021694 1890254847 := doubleAt hp_24 426021694 1890254847 (by decide)
  have hp_26 : PowerAt 87344192 2085861148 1857991657 := doubleAt hp_25 2085861148 1857991657 (by decide)
  have hp_27 : PowerAt 174688384 801564974 388420024 := doubleAt hp_26 801564974 388420024 (by decide)
  exact fibre 288148 hp_27 (by decide)
private theorem tFact_hi_18 : V2.ZK.Honest.Trial.Domain.factored 288151 = point 1950672735 579647762 := by
  have hp_0 : PowerAt 1 2 1268011823 := seed
  have hp_1 : PowerAt 3 26 1840308169 := oddAt hp_0 26 1840308169 (by decide)
  have hp_2 : PowerAt 7 5042 1805511207 := oddAt hp_1 5042 1805511207 (by decide)
  have hp_3 : PowerAt 14 50843527 408652122 := doubleAt hp_2 50843527 408652122 (by decide)
  have hp_4 : PowerAt 29 782111509 2035208250 := oddAt hp_3 782111509 2035208250 (by decide)
  have hp_5 : PowerAt 58 1487208781 1372260843 := doubleAt hp_4 1487208781 1372260843 (by decide)
  have hp_6 : PowerAt 116 894357328 342875169 := doubleAt hp_5 894357328 342875169 (by decide)
  have hp_7 : PowerAt 233 145382460 620920719 := oddAt hp_6 145382460 620920719 (by decide)
  have hp_8 : PowerAt 467 1341283340 1470262178 := oddAt hp_7 1341283340 1470262178 (by decide)
  have hp_9 : PowerAt 934 57616934 1549197373 := doubleAt hp_8 57616934 1549197373 (by decide)
  have hp_10 : PowerAt 1869 2143975816 712021561 := oddAt hp_9 2143975816 712021561 (by decide)
  have hp_11 : PowerAt 3738 1741538148 2052271258 := doubleAt hp_10 1741538148 2052271258 (by decide)
  have hp_12 : PowerAt 7476 519037076 1744345080 := doubleAt hp_11 519037076 1744345080 (by decide)
  have hp_13 : PowerAt 14953 460785035 972475059 := oddAt hp_12 460785035 972475059 (by decide)
  have hp_14 : PowerAt 29907 141070716 1696397718 := oddAt hp_13 141070716 1696397718 (by decide)
  have hp_15 : PowerAt 59814 267794264 2113309041 := doubleAt hp_14 267794264 2113309041 (by decide)
  have hp_16 : PowerAt 119628 1982396841 186870900 := doubleAt hp_15 1982396841 186870900 (by decide)
  have hp_17 : PowerAt 239256 1656460797 110054069 := doubleAt hp_16 1656460797 110054069 (by decide)
  have hp_18 : PowerAt 478513 825781426 2057789926 := oddAt hp_17 825781426 2057789926 (by decide)
  have hp_19 : PowerAt 957026 1709698998 173178258 := doubleAt hp_18 1709698998 173178258 (by decide)
  have hp_20 : PowerAt 1914052 1343619048 363642409 := doubleAt hp_19 1343619048 363642409 (by decide)
  have hp_21 : PowerAt 3828104 1542917075 1506261340 := doubleAt hp_20 1542917075 1506261340 (by decide)
  have hp_22 : PowerAt 7656209 1783965471 710749285 := oddAt hp_21 1783965471 710749285 (by decide)
  have hp_23 : PowerAt 15312418 164327013 193738146 := doubleAt hp_22 164327013 193738146 (by decide)
  have hp_24 : PowerAt 30624836 1024566622 258602500 := doubleAt hp_23 1024566622 258602500 (by decide)
  have hp_25 : PowerAt 61249672 350373152 204411237 := doubleAt hp_24 350373152 204411237 (by decide)
  have hp_26 : PowerAt 122499344 1160057643 1836225549 := doubleAt hp_25 1160057643 1836225549 (by decide)
  have hp_27 : PowerAt 244998688 1047451968 175675650 := doubleAt hp_26 1047451968 175675650 (by decide)
  have hp_28 : PowerAt 489997376 329426153 799071244 := doubleAt hp_27 329426153 799071244 (by decide)
  have hp_29 : PowerAt 979994752 1950672735 579647762 := doubleAt hp_28 1950672735 579647762 (by decide)
  exact fibre 288151 hp_29 (by decide)
private theorem tFact_u_18 : V2.ZK.Honest.Trial.Domain.factored 288149 = point 388420024 1345918673 := by
  have hp_0 : PowerAt 1 2 1268011823 := seed
  have hp_1 : PowerAt 2 7 777079998 := doubleAt hp_0 7 777079998 (by decide)
  have hp_2 : PowerAt 5 362 873982426 := oddAt hp_1 362 873982426 (by decide)
  have hp_3 : PowerAt 10 262087 1403084206 := doubleAt hp_2 262087 1403084206 (by decide)
  have hp_4 : PowerAt 21 1605013240 168852095 := oddAt hp_3 1605013240 168852095 (by decide)
  have hp_5 : PowerAt 42 292568953 1233748517 := doubleAt hp_4 292568953 1233748517 (by decide)
  have hp_6 : PowerAt 84 1543107831 276086046 := doubleAt hp_5 1543107831 276086046 (by decide)
  have hp_7 : PowerAt 169 2036465601 1803091641 := oddAt hp_6 2036465601 1803091641 (by decide)
  have hp_8 : PowerAt 339 165449130 1824087556 := oddAt hp_7 165449130 1824087556 (by decide)
  have hp_9 : PowerAt 678 2125359533 123864165 := doubleAt hp_8 2125359533 123864165 (by decide)
  have hp_10 : PowerAt 1357 770688409 1448328805 := oddAt hp_9 770688409 1448328805 (by decide)
  have hp_11 : PowerAt 2714 1298029322 1403868124 := doubleAt hp_10 1298029322 1403868124 (by decide)
  have hp_12 : PowerAt 5428 1559744243 367057840 := doubleAt hp_11 1559744243 367057840 (by decide)
  have hp_13 : PowerAt 10857 1372496680 462292802 := oddAt hp_12 1372496680 462292802 (by decide)
  have hp_14 : PowerAt 21715 173573509 726516600 := oddAt hp_13 173573509 726516600 (by decide)
  have hp_15 : PowerAt 43430 1808994906 359126655 := doubleAt hp_14 1808994906 359126655 (by decide)
  have hp_16 : PowerAt 86860 822217922 177660003 := doubleAt hp_15 822217922 177660003 (by decide)
  have hp_17 : PowerAt 173720 350005665 559757483 := doubleAt hp_16 350005665 559757483 (by decide)
  have hp_18 : PowerAt 347441 673182630 1110474359 := oddAt hp_17 673182630 1110474359 (by decide)
  have hp_19 : PowerAt 694882 760815562 1632323287 := doubleAt hp_18 760815562 1632323287 (by decide)
  have hp_20 : PowerAt 1389764 1693378455 1650608157 := doubleAt hp_19 1693378455 1650608157 (by decide)
  have hp_21 : PowerAt 2779528 1807336871 1193949795 := doubleAt hp_20 1807336871 1193949795 (by decide)
  have hp_22 : PowerAt 5559057 1099935640 584888981 := oddAt hp_21 1099935640 584888981 (by decide)
  have hp_23 : PowerAt 11118114 1806398402 1919430932 := doubleAt hp_22 1806398402 1919430932 (by decide)
  have hp_24 : PowerAt 22236228 1076548712 187894192 := doubleAt hp_23 1076548712 187894192 (by decide)
  have hp_25 : PowerAt 44472456 84843001 1518200665 := doubleAt hp_24 84843001 1518200665 (by decide)
  have hp_26 : PowerAt 88944912 1544909764 1448536180 := doubleAt hp_25 1544909764 1448536180 (by decide)
  have hp_27 : PowerAt 177889824 696324132 1227753592 := doubleAt hp_26 696324132 1227753592 (by decide)
  have hp_28 : PowerAt 355779648 897805074 2120643178 := doubleAt hp_27 897805074 2120643178 (by decide)
  have hp_29 : PowerAt 711559296 388420024 1345918673 := doubleAt hp_28 388420024 1345918673 (by decide)
  exact fibre 288149 hp_29 (by decide)
theorem tGeom_18 :
    fibrePt (transferOrd ⟨18, by decide⟩) = ((388420024 : M), (1345918673 : M)) ∧
    lineX (transferOrd ⟨18, by decide⟩).1 = (2059671864 : M) ∧
    lineY (transferOrd ⟨18, by decide⟩).1 = (2053323625 : M) ∧
    lineZ (transferOrd ⟨18, by decide⟩).1 = (1811280256 : M) ∧
    zNode (transferOrd ⟨18, by decide⟩).1 = (2076348580 : M) := by
  have hu : (Exchange.line (transferOrd ⟨18, by decide⟩)).val = 288149 := by decide
  have hlo : (Exchange.line ((transferOrd ⟨18, by decide⟩).1, 0)).val = 288148 := by decide
  have hhi : (Exchange.line ((transferOrd ⟨18, by decide⟩).1, 3)).val = 288151 := by decide
  have hpt : fibrePt (transferOrd ⟨18, by decide⟩) = ((388420024 : M), (1345918673 : M)) :=
    fibrePt_of_factored _ (by rw [hu]; exact tFact_u_18)
  have hlx : lineX (transferOrd ⟨18, by decide⟩).1 = (2059671864 : M) :=
    (lineX_of_factored _ (by rw [hlo]; exact tFact_lo_18)).trans (by decide)
  have hly : lineY (transferOrd ⟨18, by decide⟩).1 = (2053323625 : M) :=
    (lineY_of_factored _ (by rw [hhi]; exact tFact_hi_18)).trans (by decide)
  have hlz : lineZ (transferOrd ⟨18, by decide⟩).1 = (1811280256 : M) :=
    (lineZ_of_lineX _ hlx).trans (by decide)
  have hzn : zNode (transferOrd ⟨18, by decide⟩).1 = (2076348580 : M) :=
    (zNode_of_lineZ _ hlz).trans (by decide)
  exact ⟨hpt, hlx, hly, hlz, hzn⟩

private theorem tGoodRow_18 :
    GoodRow (transferOrd ⟨18, by decide⟩) (fun k => Run.hint tProof ⟨18, by decide⟩ k) := by
  have hu : (Exchange.line (transferOrd ⟨18, by decide⟩)).val = 288149 := by decide
  have hlo : (Exchange.line ((transferOrd ⟨18, by decide⟩).1, 0)).val = 288148 := by decide
  have hhi : (Exchange.line ((transferOrd ⟨18, by decide⟩).1, 3)).val = 288151 := by decide
  have hw : (fun k => Run.hint tProof ⟨18, by decide⟩ k) = row 1181523121 1436279003 2003479854 1302652762 175098059 := by
    funext k; fin_cases k
    · exact tHints_18.1
    · exact tHints_18.2.1
    · exact tHints_18.2.2.1
    · exact tHints_18.2.2.2.1
    · exact tHints_18.2.2.2.2
  rw [hw]
  refine verifyRow (transferOrd ⟨18, by decide⟩) _ (by rw [hu]; exact tFact_u_18)
    (by rw [hlo]; exact tFact_lo_18) (by rw [hhi]; exact tFact_hi_18) ?_
  intro k; fin_cases k <;> exact ⟨by decide, by decide⟩

private theorem tFact_lo_19 : V2.ZK.Honest.Trial.Domain.factored 887608 = point 1483233414 1976688110 := by
  have hp_0 : PowerAt 1 2 1268011823 := seed
  have hp_1 : PowerAt 3 26 1840308169 := oddAt hp_0 26 1840308169 (by decide)
  have hp_2 : PowerAt 7 5042 1805511207 := oddAt hp_1 5042 1805511207 (by decide)
  have hp_3 : PowerAt 14 50843527 408652122 := doubleAt hp_2 50843527 408652122 (by decide)
  have hp_4 : PowerAt 28 1465904841 1488825434 := doubleAt hp_3 1465904841 1488825434 (by decide)
  have hp_5 : PowerAt 57 1324336507 1510176907 := oddAt hp_4 1324336507 1510176907 (by decide)
  have hp_6 : PowerAt 115 1772811593 1752614228 := oddAt hp_5 1772811593 1752614228 (by decide)
  have hp_7 : PowerAt 230 1382570788 293157249 := doubleAt hp_6 1382570788 293157249 (by decide)
  have hp_8 : PowerAt 461 1735228201 2114702505 := oddAt hp_7 1735228201 2114702505 (by decide)
  have hp_9 : PowerAt 922 1534720214 1208913963 := doubleAt hp_8 1534720214 1208913963 (by decide)
  have hp_10 : PowerAt 1844 588671453 1901093011 := doubleAt hp_9 588671453 1901093011 (by decide)
  have hp_11 : PowerAt 3688 717397300 493025199 := doubleAt hp_10 717397300 493025199 (by decide)
  have hp_12 : PowerAt 7377 314133303 1880145458 := oddAt hp_11 314133303 1880145458 (by decide)
  have hp_13 : PowerAt 14755 1190664816 1597733647 := oddAt hp_12 1190664816 1597733647 (by decide)
  have hp_14 : PowerAt 29510 1177050529 1941239180 := doubleAt hp_13 1177050529 1941239180 (by decide)
  have hp_15 : PowerAt 59021 983758370 1716358915 := oddAt hp_14 983758370 1716358915 (by decide)
  have hp_16 : PowerAt 118043 373082155 1325616521 := oddAt hp_15 373082155 1325616521 (by decide)
  have hp_17 : PowerAt 236086 823161288 871254245 := doubleAt hp_16 823161288 871254245 (by decide)
  have hp_18 : PowerAt 472172 482446067 1864095620 := doubleAt hp_17 482446067 1864095620 (by decide)
  have hp_19 : PowerAt 944345 1716402326 33523161 := oddAt hp_18 1716402326 33523161 (by decide)
  have hp_20 : PowerAt 1888690 1130210240 560822477 := doubleAt hp_19 1130210240 560822477 (by decide)
  have hp_21 : PowerAt 3777380 191150043 1110164625 := doubleAt hp_20 191150043 1110164625 (by decide)
  have hp_22 : PowerAt 7554760 1951197284 1559840345 := doubleAt hp_21 1951197284 1559840345 (by decide)
  have hp_23 : PowerAt 15109520 805434614 134991527 := doubleAt hp_22 805434614 134991527 (by decide)
  have hp_24 : PowerAt 30219040 1285990471 1006017260 := doubleAt hp_23 1285990471 1006017260 (by decide)
  have hp_25 : PowerAt 60438080 19925253 1073785900 := doubleAt hp_24 19925253 1073785900 (by decide)
  have hp_26 : PowerAt 120876160 1483233414 1976688110 := doubleAt hp_25 1483233414 1976688110 (by decide)
  exact fibre 887608 hp_26 (by decide)
private theorem tFact_hi_19 : V2.ZK.Honest.Trial.Domain.factored 887611 = point 1119100265 1690644933 := by
  have hp_0 : PowerAt 1 2 1268011823 := seed
  have hp_1 : PowerAt 3 26 1840308169 := oddAt hp_0 26 1840308169 (by decide)
  have hp_2 : PowerAt 6 1351 1206744320 := doubleAt hp_1 1351 1206744320 (by decide)
  have hp_3 : PowerAt 13 13623482 287907154 := oddAt hp_2 13623482 287907154 (by decide)
  have hp_4 : PowerAt 27 786540561 1772609839 := oddAt hp_3 786540561 1772609839 (by decide)
  have hp_5 : PowerAt 55 1031310599 2131224704 := oddAt hp_4 1031310599 2131224704 (by decide)
  have hp_6 : PowerAt 110 1871453256 445548378 := doubleAt hp_5 1871453256 445548378 (by decide)
  have hp_7 : PowerAt 220 103472470 1652631780 := doubleAt hp_6 103472470 1652631780 (by decide)
  have hp_8 : PowerAt 441 1650661418 42675051 := oddAt hp_7 1650661418 42675051 (by decide)
  have hp_9 : PowerAt 883 1862321963 1238104251 := oddAt hp_8 1862321963 1238104251 (by decide)
  have hp_10 : PowerAt 1766 175011154 288813535 := doubleAt hp_9 175011154 288813535 (by decide)
  have hp_11 : PowerAt 3533 1469212924 1745201487 := oddAt hp_10 1469212924 1745201487 (by decide)
  have hp_12 : PowerAt 7066 1557056636 1126640957 := doubleAt hp_11 1557056636 1126640957 (by decide)
  have hp_13 : PowerAt 14132 1012981819 94001353 := doubleAt hp_12 1012981819 94001353 (by decide)
  have hp_14 : PowerAt 28264 1782895171 76405513 := doubleAt hp_13 1782895171 76405513 (by decide)
  have hp_15 : PowerAt 56529 404684278 825778387 := oddAt hp_14 404684278 825778387 (by decide)
  have hp_16 : PowerAt 113059 1174771872 646690604 := oddAt hp_15 1174771872 646690604 (by decide)
  have hp_17 : PowerAt 226118 1863911002 2047698478 := doubleAt hp_16 1863911002 2047698478 (by decide)
  have hp_18 : PowerAt 452237 349956802 1837334261 := oddAt hp_17 349956802 1837334261 (by decide)
  have hp_19 : PowerAt 904475 1794580091 367294382 := oddAt hp_18 1794580091 367294382 (by decide)
  have hp_20 : PowerAt 1808950 347893081 1139980183 := doubleAt hp_19 347893081 1139980183 (by decide)
  have hp_21 : PowerAt 3617900 1771159803 1122378608 := doubleAt hp_20 1771159803 1122378608 (by decide)
  have hp_22 : PowerAt 7235801 1748765658 873373444 := oddAt hp_21 1748765658 873373444 (by decide)
  have hp_23 : PowerAt 14471602 121391651 154780816 := doubleAt hp_22 121391651 154780816 (by decide)
  have hp_24 : PowerAt 28943204 9562772 1878655415 := doubleAt hp_23 9562772 1878655415 (by decide)
  have hp_25 : PowerAt 57886408 624367565 1988220016 := doubleAt hp_24 624367565 1988220016 (by decide)
  have hp_26 : PowerAt 115772816 305977155 220425686 := doubleAt hp_25 305977155 220425686 (by decide)
  have hp_27 : PowerAt 231545632 369469949 2065131087 := doubleAt hp_26 369469949 2065131087 (by decide)
  have hp_28 : PowerAt 463091264 689433967 1858434581 := doubleAt hp_27 689433967 1858434581 (by decide)
  have hp_29 : PowerAt 926182528 1119100265 1690644933 := doubleAt hp_28 1119100265 1690644933 (by decide)
  exact fibre 887611 hp_29 (by decide)
private theorem tFact_u_19 : V2.ZK.Honest.Trial.Domain.factored 887609 = point 1976688110 664250233 := by
  have hp_0 : PowerAt 1 2 1268011823 := seed
  have hp_1 : PowerAt 2 7 777079998 := doubleAt hp_0 7 777079998 (by decide)
  have hp_2 : PowerAt 4 97 141701737 := doubleAt hp_1 97 141701737 (by decide)
  have hp_3 : PowerAt 9 70226 780854355 := oddAt hp_2 70226 780854355 (by decide)
  have hp_4 : PowerAt 19 303421323 878022334 := oddAt hp_3 303421323 878022334 (by decide)
  have hp_5 : PowerAt 39 1144034002 1214860270 := oddAt hp_4 1144034002 1214860270 (by decide)
  have hp_6 : PowerAt 78 781174115 499310652 := doubleAt hp_5 781174115 499310652 (by decide)
  have hp_7 : PowerAt 156 58128200 444904138 := doubleAt hp_6 58128200 444904138 (by decide)
  have hp_8 : PowerAt 313 692409925 614581547 := oddAt hp_7 692409925 614581547 (by decide)
  have hp_9 : PowerAt 627 1329121236 772013750 := oddAt hp_8 1329121236 772013750 (by decide)
  have hp_10 : PowerAt 1254 596045523 1764922116 := doubleAt hp_9 596045523 1764922116 (by decide)
  have hp_11 : PowerAt 2509 1766781028 257820975 := oddAt hp_10 1766781028 257820975 (by decide)
  have hp_12 : PowerAt 5018 2057221189 312248349 := doubleAt hp_11 2057221189 312248349 (by decide)
  have hp_13 : PowerAt 10036 2066271749 1933488629 := doubleAt hp_12 2066271749 1933488629 (by decide)
  have hp_14 : PowerAt 20072 398002714 1328494528 := doubleAt hp_13 398002714 1328494528 (by decide)
  have hp_15 : PowerAt 40145 847273632 1185848331 := oddAt hp_14 847273632 1185848331 (by decide)
  have hp_16 : PowerAt 80291 736638029 1892968727 := oddAt hp_15 736638029 1892968727 (by decide)
  have hp_17 : PowerAt 160582 111021844 730899619 := doubleAt hp_16 111021844 730899619 (by decide)
  have hp_18 : PowerAt 321165 1957312988 903343640 := oddAt hp_17 1957312988 903343640 (by decide)
  have hp_19 : PowerAt 642331 1478126505 534040698 := oddAt hp_18 1478126505 534040698 (by decide)
  have hp_20 : PowerAt 1284662 1887313434 1373306812 := doubleAt hp_19 1887313434 1373306812 (by decide)
  have hp_21 : PowerAt 2569324 268343082 1096585057 := doubleAt hp_20 268343082 1096585057 (by decide)
  have hp_22 : PowerAt 5138649 389907403 37229809 := oddAt hp_21 389907403 37229809 (by decide)
  have hp_23 : PowerAt 10277298 564082635 872949186 := doubleAt hp_22 564082635 872949186 (by decide)
  have hp_24 : PowerAt 20554596 1917809555 192340670 := doubleAt hp_23 1917809555 192340670 (by decide)
  have hp_25 : PowerAt 41109192 905591600 939334026 := doubleAt hp_24 905591600 939334026 (by decide)
  have hp_26 : PowerAt 82218384 1013225061 1567600985 := doubleAt hp_25 1013225061 1567600985 (by decide)
  have hp_27 : PowerAt 164436768 394411974 1000983700 := doubleAt hp_26 394411974 1000983700 (by decide)
  have hp_28 : PowerAt 328873536 1519960368 1368637136 := doubleAt hp_27 1519960368 1368637136 (by decide)
  have hp_29 : PowerAt 657747072 1976688110 664250233 := doubleAt hp_28 1976688110 664250233 (by decide)
  exact fibre 887609 hp_29 (by decide)
theorem tGeom_19 :
    fibrePt (transferOrd ⟨19, by decide⟩) = ((1976688110 : M), (664250233 : M)) ∧
    lineX (transferOrd ⟨19, by decide⟩).1 = (1360554456 : M) ∧
    lineY (transferOrd ⟨19, by decide⟩).1 = (1268212143 : M) ∧
    lineZ (transferOrd ⟨19, by decide⟩).1 = (1330094522 : M) ∧
    zNode (transferOrd ⟨19, by decide⟩).1 = (820256183 : M) := by
  have hu : (Exchange.line (transferOrd ⟨19, by decide⟩)).val = 887609 := by decide
  have hlo : (Exchange.line ((transferOrd ⟨19, by decide⟩).1, 0)).val = 887608 := by decide
  have hhi : (Exchange.line ((transferOrd ⟨19, by decide⟩).1, 3)).val = 887611 := by decide
  have hpt : fibrePt (transferOrd ⟨19, by decide⟩) = ((1976688110 : M), (664250233 : M)) :=
    fibrePt_of_factored _ (by rw [hu]; exact tFact_u_19)
  have hlx : lineX (transferOrd ⟨19, by decide⟩).1 = (1360554456 : M) :=
    (lineX_of_factored _ (by rw [hlo]; exact tFact_lo_19)).trans (by decide)
  have hly : lineY (transferOrd ⟨19, by decide⟩).1 = (1268212143 : M) :=
    (lineY_of_factored _ (by rw [hhi]; exact tFact_hi_19)).trans (by decide)
  have hlz : lineZ (transferOrd ⟨19, by decide⟩).1 = (1330094522 : M) :=
    (lineZ_of_lineX _ hlx).trans (by decide)
  have hzn : zNode (transferOrd ⟨19, by decide⟩).1 = (820256183 : M) :=
    (zNode_of_lineZ _ hlz).trans (by decide)
  exact ⟨hpt, hlx, hly, hlz, hzn⟩

private theorem tGoodRow_19 :
    GoodRow (transferOrd ⟨19, by decide⟩) (fun k => Run.hint tProof ⟨19, by decide⟩ k) := by
  have hu : (Exchange.line (transferOrd ⟨19, by decide⟩)).val = 887609 := by decide
  have hlo : (Exchange.line ((transferOrd ⟨19, by decide⟩).1, 0)).val = 887608 := by decide
  have hhi : (Exchange.line ((transferOrd ⟨19, by decide⟩).1, 3)).val = 887611 := by decide
  have hw : (fun k => Run.hint tProof ⟨19, by decide⟩ k) = row 1109831751 1955413485 1885822957 982816141 164598005 := by
    funext k; fin_cases k
    · exact tHints_19.1
    · exact tHints_19.2.1
    · exact tHints_19.2.2.1
    · exact tHints_19.2.2.2.1
    · exact tHints_19.2.2.2.2
  rw [hw]
  refine verifyRow (transferOrd ⟨19, by decide⟩) _ (by rw [hu]; exact tFact_u_19)
    (by rw [hlo]; exact tFact_lo_19) (by rw [hhi]; exact tFact_hi_19) ?_
  intro k; fin_cases k <;> exact ⟨by decide, by decide⟩

private theorem tFact_lo_20 : V2.ZK.Honest.Trial.Domain.factored 1348224 = point 1562637386 134399545 := by
  have hp_0 : PowerAt 1 2 1268011823 := seed
  have hp_1 : PowerAt 2 7 777079998 := doubleAt hp_0 7 777079998 (by decide)
  have hp_2 : PowerAt 5 362 873982426 := oddAt hp_1 362 873982426 (by decide)
  have hp_3 : PowerAt 10 262087 1403084206 := doubleAt hp_2 262087 1403084206 (by decide)
  have hp_4 : PowerAt 20 2087721376 798589519 := doubleAt hp_3 2087721376 798589519 (by decide)
  have hp_5 : PowerAt 41 2015439815 1268983748 := oddAt hp_4 2015439815 1268983748 (by decide)
  have hp_6 : PowerAt 82 588340926 1971636517 := doubleAt hp_5 588340926 1971636517 (by decide)
  have hp_7 : PowerAt 164 1808739933 169886250 := doubleAt hp_6 1808739933 169886250 (by decide)
  have hp_8 : PowerAt 329 1967088239 856881324 := oddAt hp_7 1967088239 856881324 (by decide)
  have hp_9 : PowerAt 658 1942116078 1259378941 := doubleAt hp_8 1942116078 1259378941 (by decide)
  have hp_10 : PowerAt 1316 903495951 1860187544 := doubleAt hp_9 903495951 1860187544 (by decide)
  have hp_11 : PowerAt 2633 1121250757 1209597406 := oddAt hp_10 1121250757 1209597406 (by decide)
  have hp_12 : PowerAt 5266 1141285378 2004707356 := doubleAt hp_11 1141285378 2004707356 (by decide)
  have hp_13 : PowerAt 10533 1940071015 1694269072 := oddAt hp_12 1940071015 1694269072 (by decide)
  have hp_14 : PowerAt 21066 209907288 379794599 := doubleAt hp_13 209907288 379794599 (by decide)
  have hp_15 : PowerAt 42133 912213515 828829959 := oddAt hp_14 912213515 828829959 (by decide)
  have hp_16 : PowerAt 84266 349789432 198373591 := doubleAt hp_15 349789432 198373591 (by decide)
  have hp_17 : PowerAt 168532 53550293 1847934008 := doubleAt hp_16 53550293 1847934008 (by decide)
  have hp_18 : PowerAt 337064 364597973 1376827939 := doubleAt hp_17 364597973 1376827939 (by decide)
  have hp_19 : PowerAt 674128 660036885 269736552 := doubleAt hp_18 660036885 269736552 (by decide)
  have hp_20 : PowerAt 1348256 812349476 1015246982 := doubleAt hp_19 812349476 1015246982 (by decide)
  have hp_21 : PowerAt 2696512 1905619659 1010923373 := doubleAt hp_20 1905619659 1010923373 (by decide)
  have hp_22 : PowerAt 5393024 1562637386 134399545 := doubleAt hp_21 1562637386 134399545 (by decide)
  exact fibre 1348224 hp_22 (by decide)
private theorem tFact_hi_20 : V2.ZK.Honest.Trial.Domain.factored 1348227 = point 1761028830 582884057 := by
  have hp_0 : PowerAt 1 2 1268011823 := seed
  have hp_1 : PowerAt 3 26 1840308169 := oddAt hp_0 26 1840308169 (by decide)
  have hp_2 : PowerAt 6 1351 1206744320 := doubleAt hp_1 1351 1206744320 (by decide)
  have hp_3 : PowerAt 12 3650401 742976494 := doubleAt hp_2 3650401 742976494 (by decide)
  have hp_4 : PowerAt 24 582862331 1771841829 := doubleAt hp_3 582862331 1771841829 (by decide)
  have hp_5 : PowerAt 48 1179671875 1031913030 := doubleAt hp_4 1179671875 1031913030 (by decide)
  have hp_6 : PowerAt 96 1827909629 1836816527 := doubleAt hp_5 1827909629 1836816527 (by decide)
  have hp_7 : PowerAt 193 631469289 1565061397 := oddAt hp_6 631469289 1565061397 (by decide)
  have hp_8 : PowerAt 386 1985386694 853298120 := doubleAt hp_7 1985386694 853298120 (by decide)
  have hp_9 : PowerAt 773 1177194437 234265824 := oddAt hp_8 1177194437 234265824 (by decide)
  have hp_10 : PowerAt 1546 1068536318 161396106 := doubleAt hp_9 1068536318 161396106 (by decide)
  have hp_11 : PowerAt 3092 1751447191 1944671984 := doubleAt hp_10 1751447191 1944671984 (by decide)
  have hp_12 : PowerAt 6185 1818446528 1404128242 := oddAt hp_11 1818446528 1404128242 (by decide)
  have hp_13 : PowerAt 12370 70702676 79878955 := doubleAt hp_12 70702676 79878955 (by decide)
  have hp_14 : PowerAt 24740 2114461925 884996677 := doubleAt hp_13 2114461925 884996677 (by decide)
  have hp_15 : PowerAt 49481 565464131 592906705 := oddAt hp_14 565464131 592906705 (by decide)
  have hp_16 : PowerAt 98962 1201642915 1877453661 := doubleAt hp_15 1201642915 1877453661 (by decide)
  have hp_17 : PowerAt 197924 121528168 435577785 := doubleAt hp_16 121528168 435577785 (by decide)
  have hp_18 : PowerAt 395849 1613084784 2013242027 := oddAt hp_17 1613084784 2013242027 (by decide)
  have hp_19 : PowerAt 791698 989045131 1933071164 := doubleAt hp_18 989045131 1933071164 (by decide)
  have hp_20 : PowerAt 1583397 2117465291 75927986 := oddAt hp_19 2117465291 75927986 (by decide)
  have hp_21 : PowerAt 3166794 757584719 1204232162 := doubleAt hp_20 757584719 1204232162 (by decide)
  have hp_22 : PowerAt 6333589 1291647301 138984639 := oddAt hp_21 1291647301 138984639 (by decide)
  have hp_23 : PowerAt 12667178 834359588 6319044 := doubleAt hp_22 834359588 6319044 (by decide)
  have hp_24 : PowerAt 25334356 2135200412 401818583 := doubleAt hp_23 2135200412 401818583 (by decide)
  have hp_25 : PowerAt 50668712 2059472244 901008892 := doubleAt hp_24 2059472244 901008892 (by decide)
  have hp_26 : PowerAt 101337424 514605760 676067342 := doubleAt hp_25 514605760 676067342 (by decide)
  have hp_27 : PowerAt 202674848 360869434 1274765176 := doubleAt hp_26 360869434 1274765176 (by decide)
  have hp_28 : PowerAt 405349696 1408658541 861648682 := doubleAt hp_27 1408658541 861648682 (by decide)
  have hp_29 : PowerAt 810699392 1761028830 582884057 := doubleAt hp_28 1761028830 582884057 (by decide)
  exact fibre 1348227 hp_29 (by decide)
private theorem tFact_u_20 : V2.ZK.Honest.Trial.Domain.factored 1348226 = point 1564599590 1761028830 := by
  have hp_0 : PowerAt 1 2 1268011823 := seed
  have hp_1 : PowerAt 2 7 777079998 := doubleAt hp_0 7 777079998 (by decide)
  have hp_2 : PowerAt 4 97 141701737 := doubleAt hp_1 97 141701737 (by decide)
  have hp_3 : PowerAt 8 18817 1720333214 := doubleAt hp_2 18817 1720333214 (by decide)
  have hp_4 : PowerAt 16 708158977 683185920 := doubleAt hp_3 708158977 683185920 (by decide)
  have hp_5 : PowerAt 32 334835419 1444967316 := doubleAt hp_4 334835419 1444967316 (by decide)
  have hp_6 : PowerAt 65 1106294891 184370010 := oddAt hp_5 1106294891 184370010 (by decide)
  have hp_7 : PowerAt 130 182745460 1218067210 := doubleAt hp_6 182745460 1218067210 (by decide)
  have hp_8 : PowerAt 261 887095529 705445016 := oddAt hp_7 887095529 705445016 (by decide)
  have hp_9 : PowerAt 522 724613538 1996712280 := doubleAt hp_8 724613538 1996712280 (by decide)
  have hp_10 : PowerAt 1044 1004319633 1877174761 := doubleAt hp_9 1004319633 1877174761 (by decide)
  have hp_11 : PowerAt 2089 1447480317 337157779 := oddAt hp_10 1447480317 337157779 (by decide)
  have hp_12 : PowerAt 4178 1310524058 1537335454 := doubleAt hp_11 1310524058 1537335454 (by decide)
  have hp_13 : PowerAt 8356 1026313413 1642563820 := doubleAt hp_12 1026313413 1642563820 (by decide)
  have hp_14 : PowerAt 16713 901939648 804213306 := oddAt hp_13 901939648 804213306 (by decide)
  have hp_15 : PowerAt 33426 2125370888 1678092727 := doubleAt hp_14 2125370888 1678092727 (by decide)
  have hp_16 : PowerAt 66852 1348209537 33361777 := doubleAt hp_15 1348209537 33361777 (by decide)
  have hp_17 : PowerAt 133705 1768972178 1169043145 := oddAt hp_16 1768972178 1169043145 (by decide)
  have hp_18 : PowerAt 267410 1016126830 101886182 := doubleAt hp_17 1016126830 101886182 (by decide)
  have hp_19 : PowerAt 534821 960364017 2013164660 := oddAt hp_18 960364017 2013164660 (by decide)
  have hp_20 : PowerAt 1069642 1488134690 1910465732 := doubleAt hp_19 1488134690 1910465732 (by decide)
  have hp_21 : PowerAt 2139285 278867442 57545390 := oddAt hp_20 278867442 57545390 (by decide)
  have hp_22 : PowerAt 4278570 973542504 599034256 := doubleAt hp_21 973542504 599034256 (by decide)
  have hp_23 : PowerAt 8557140 859679300 510514380 := doubleAt hp_22 859679300 510514380 (by decide)
  have hp_24 : PowerAt 17114280 72566502 1384960917 := doubleAt hp_23 72566502 1384960917 (by decide)
  have hp_25 : PowerAt 34228560 2044199551 955507466 := doubleAt hp_24 2044199551 955507466 (by decide)
  have hp_26 : PowerAt 68457120 1889802371 1389674114 := doubleAt hp_25 1889802371 1389674114 (by decide)
  have hp_27 : PowerAt 136914240 1520541850 298583890 := doubleAt hp_26 1520541850 298583890 (by decide)
  have hp_28 : PowerAt 273828480 1564599590 1761028830 := doubleAt hp_27 1564599590 1761028830 (by decide)
  exact fibre 1348226 hp_28 (by decide)
theorem tGeom_20 :
    fibrePt (transferOrd ⟨20, by decide⟩) = ((1564599590 : M), (1761028830 : M)) ∧
    lineX (transferOrd ⟨20, by decide⟩).1 = (2050940145 : M) ∧
    lineY (transferOrd ⟨20, by decide⟩).1 = (1800025832 : M) ∧
    lineZ (transferOrd ⟨20, by decide⟩).1 = (1482038744 : M) ∧
    zNode (transferOrd ⟨20, by decide⟩).1 = (455250546 : M) := by
  have hu : (Exchange.line (transferOrd ⟨20, by decide⟩)).val = 1348226 := by decide
  have hlo : (Exchange.line ((transferOrd ⟨20, by decide⟩).1, 0)).val = 1348224 := by decide
  have hhi : (Exchange.line ((transferOrd ⟨20, by decide⟩).1, 3)).val = 1348227 := by decide
  have hpt : fibrePt (transferOrd ⟨20, by decide⟩) = ((1564599590 : M), (1761028830 : M)) :=
    fibrePt_of_factored _ (by rw [hu]; exact tFact_u_20)
  have hlx : lineX (transferOrd ⟨20, by decide⟩).1 = (2050940145 : M) :=
    (lineX_of_factored _ (by rw [hlo]; exact tFact_lo_20)).trans (by decide)
  have hly : lineY (transferOrd ⟨20, by decide⟩).1 = (1800025832 : M) :=
    (lineY_of_factored _ (by rw [hhi]; exact tFact_hi_20)).trans (by decide)
  have hlz : lineZ (transferOrd ⟨20, by decide⟩).1 = (1482038744 : M) :=
    (lineZ_of_lineX _ hlx).trans (by decide)
  have hzn : zNode (transferOrd ⟨20, by decide⟩).1 = (455250546 : M) :=
    (zNode_of_lineZ _ hlz).trans (by decide)
  exact ⟨hpt, hlx, hly, hlz, hzn⟩

private theorem tGoodRow_20 :
    GoodRow (transferOrd ⟨20, by decide⟩) (fun k => Run.hint tProof ⟨20, by decide⟩ k) := by
  have hu : (Exchange.line (transferOrd ⟨20, by decide⟩)).val = 1348226 := by decide
  have hlo : (Exchange.line ((transferOrd ⟨20, by decide⟩).1, 0)).val = 1348224 := by decide
  have hhi : (Exchange.line ((transferOrd ⟨20, by decide⟩).1, 3)).val = 1348227 := by decide
  have hw : (fun k => Run.hint tProof ⟨20, by decide⟩ k) = row 1061274161 1845921537 1625838863 2108090449 1792533704 := by
    funext k; fin_cases k
    · exact tHints_20.1
    · exact tHints_20.2.1
    · exact tHints_20.2.2.1
    · exact tHints_20.2.2.2.1
    · exact tHints_20.2.2.2.2
  rw [hw]
  refine verifyRow (transferOrd ⟨20, by decide⟩) _ (by rw [hu]; exact tFact_u_20)
    (by rw [hlo]; exact tFact_lo_20) (by rw [hhi]; exact tFact_hi_20) ?_
  intro k; fin_cases k <;> exact ⟨by decide, by decide⟩

theorem tHints : Run.hints tProof transferOrd := by
  intro ⟨jv, hjv⟩ k; interval_cases jv
  · exact tGoodRow_0 k
  · exact tGoodRow_1 k
  · exact tGoodRow_2 k
  · exact tGoodRow_3 k
  · exact tGoodRow_4 k
  · exact tGoodRow_5 k
  · exact tGoodRow_6 k
  · exact tGoodRow_7 k
  · exact tGoodRow_8 k
  · exact tGoodRow_9 k
  · exact tGoodRow_10 k
  · exact tGoodRow_11 k
  · exact tGoodRow_12 k
  · exact tGoodRow_13 k
  · exact tGoodRow_14 k
  · exact tGoodRow_15 k
  · exact tGoodRow_16 k
  · exact tGoodRow_17 k
  · exact tGoodRow_18 k
  · exact tGoodRow_19 k
  · exact tGoodRow_20 k

#print axioms tGeom_0
#print axioms tHints
end V2Model.B3Replay
