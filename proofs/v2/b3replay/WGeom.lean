import b3replay.WCoins
import b3replay.WOpenData0
import b3replay.WOpenData1

/-!
# W circle geometry points (`fibrePt`, `lineX/Y/Z`, `zNode`) and `Run.hints`
-/

namespace V2Model.B3Replay
open V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run V2.Sound.Concrete V2.Sound.Geom
open scoped Classical V2.Sound.Concrete

set_option autoImplicit false
set_option maxRecDepth 4096

private theorem wFact_lo_0 : V2.ZK.Honest.Trial.Domain.factored 929484 = point 1948235786 799837157 := by
  have hp_0 : PowerAt 1 2 1268011823 := seed
  have hp_1 : PowerAt 3 26 1840308169 := oddAt hp_0 26 1840308169 (by decide)
  have hp_2 : PowerAt 6 1351 1206744320 := doubleAt hp_1 1351 1206744320 (by decide)
  have hp_3 : PowerAt 12 3650401 742976494 := doubleAt hp_2 3650401 742976494 (by decide)
  have hp_4 : PowerAt 25 1639521757 1306493026 := oddAt hp_3 1639521757 1306493026 (by decide)
  have hp_5 : PowerAt 51 28745712 1456833181 := oddAt hp_4 28745712 1456833181 (by decide)
  have hp_6 : PowerAt 102 1516486685 2082671253 := doubleAt hp_5 1516486685 2082671253 (by decide)
  have hp_7 : PowerAt 205 1921054693 699847975 := oddAt hp_6 1921054693 699847975 (by decide)
  have hp_8 : PowerAt 411 1461501571 320981148 := oddAt hp_7 1461501571 320981148 (by decide)
  have hp_9 : PowerAt 823 95932706 579703312 := oddAt hp_8 95932706 579703312 (by decide)
  have hp_10 : PowerAt 1646 2070665638 1276066143 := doubleAt hp_9 2070665638 1276066143 (by decide)
  have hp_11 : PowerAt 3293 998930439 374450559 := oddAt hp_10 998930439 374450559 (by decide)
  have hp_12 : PowerAt 6586 1795791172 588113700 := doubleAt hp_11 1795791172 588113700 (by decide)
  have hp_13 : PowerAt 13172 672714252 1356092279 := doubleAt hp_12 672714252 1356092279 (by decide)
  have hp_14 : PowerAt 26344 692956235 1395613484 := doubleAt hp_13 692956235 1395613484 (by decide)
  have hp_15 : PowerAt 52689 2021035346 1089823732 := oddAt hp_14 2021035346 1089823732 (by decide)
  have hp_16 : PowerAt 105379 1912301607 296006599 := oddAt hp_15 1912301607 296006599 (by decide)
  have hp_17 : PowerAt 210759 1479687830 739978026 := oddAt hp_16 1479687830 739978026 (by decide)
  have hp_18 : PowerAt 421518 1028936534 1374611693 := doubleAt hp_17 1028936534 1374611693 (by decide)
  have hp_19 : PowerAt 843036 1239871422 328849280 := doubleAt hp_18 1239871422 328849280 (by decide)
  have hp_20 : PowerAt 1686073 601660193 1513491127 := oddAt hp_19 601660193 1513491127 (by decide)
  have hp_21 : PowerAt 3372146 495597209 1509744504 := doubleAt hp_20 495597209 1509744504 (by decide)
  have hp_22 : PowerAt 6744292 852769495 91400377 := doubleAt hp_21 852769495 91400377 (by decide)
  have hp_23 : PowerAt 13488584 597335255 1439096671 := doubleAt hp_22 597335255 1439096671 (by decide)
  have hp_24 : PowerAt 26977168 1297353264 1548416120 := doubleAt hp_23 1297353264 1548416120 (by decide)
  have hp_25 : PowerAt 53954336 2101229789 91778099 := doubleAt hp_24 2101229789 91778099 (by decide)
  have hp_26 : PowerAt 107908672 1215440944 1655284966 := doubleAt hp_25 1215440944 1655284966 (by decide)
  have hp_27 : PowerAt 215817344 1948235786 799837157 := doubleAt hp_26 1948235786 799837157 (by decide)
  exact fibre 929484 hp_27 (by decide)
private theorem wFact_hi_0 : V2.ZK.Honest.Trial.Domain.factored 929487 = point 1777154956 1577573427 := by
  have hp_0 : PowerAt 1 2 1268011823 := seed
  have hp_1 : PowerAt 3 26 1840308169 := oddAt hp_0 26 1840308169 (by decide)
  have hp_2 : PowerAt 7 5042 1805511207 := oddAt hp_1 5042 1805511207 (by decide)
  have hp_3 : PowerAt 15 189750626 1346701334 := oddAt hp_2 189750626 1346701334 (by decide)
  have hp_4 : PowerAt 30 1662541195 209556625 := doubleAt hp_3 1662541195 209556625 (by decide)
  have hp_5 : PowerAt 60 1978400158 1658303135 := doubleAt hp_4 1978400158 1658303135 (by decide)
  have hp_6 : PowerAt 121 663578559 2077989577 := oddAt hp_5 663578559 2077989577 (by decide)
  have hp_7 : PowerAt 243 1155190479 56664675 := oddAt hp_6 1155190479 56664675 (by decide)
  have hp_8 : PowerAt 486 2035251788 668739766 := doubleAt hp_7 2035251788 668739766 (by decide)
  have hp_9 : PowerAt 973 376860493 2046925292 := oddAt hp_8 376860493 2046925292 (by decide)
  have hp_10 : PowerAt 1947 1885454375 16580713 := oddAt hp_9 1885454375 16580713 (by decide)
  have hp_11 : PowerAt 3895 247518610 1080214096 := oddAt hp_10 247518610 1080214096 (by decide)
  have hp_12 : PowerAt 7790 230633723 248929508 := doubleAt hp_11 230633723 248929508 (by decide)
  have hp_13 : PowerAt 15581 1982676093 2118569158 := oddAt hp_12 1982676093 2118569158 (by decide)
  have hp_14 : PowerAt 31162 1991285016 1877513227 := doubleAt hp_13 1991285016 1877513227 (by decide)
  have hp_15 : PowerAt 62324 1429766228 2134541390 := doubleAt hp_14 1429766228 2134541390 (by decide)
  have hp_16 : PowerAt 124648 1268940256 1514069304 := doubleAt hp_15 1268940256 1514069304 (by decide)
  have hp_17 : PowerAt 249297 1946199456 1999722933 := oddAt hp_16 1946199456 1999722933 (by decide)
  have hp_18 : PowerAt 498595 1007803006 1432752658 := oddAt hp_17 1007803006 1432752658 (by decide)
  have hp_19 : PowerAt 997191 588592838 273753484 := oddAt hp_18 588592838 273753484 (by decide)
  have hp_20 : PowerAt 1994382 1805876535 1934028207 := doubleAt hp_19 1805876535 1934028207 (by decide)
  have hp_21 : PowerAt 3988764 194629621 89265859 := doubleAt hp_20 194629621 89265859 (by decide)
  have hp_22 : PowerAt 7977529 1205799943 187212368 := oddAt hp_21 1205799943 187212368 (by decide)
  have hp_23 : PowerAt 15955058 2117811304 525883423 := doubleAt hp_22 2117811304 525883423 (by decide)
  have hp_24 : PowerAt 31910116 89868590 1093865908 := doubleAt hp_23 89868590 1093865908 (by decide)
  have hp_25 : PowerAt 63820232 1337019946 836763964 := doubleAt hp_24 1337019946 836763964 (by decide)
  have hp_26 : PowerAt 127640464 387899892 1498654115 := doubleAt hp_25 387899892 1498654115 (by decide)
  have hp_27 : PowerAt 255280928 832037485 219508435 := doubleAt hp_26 832037485 219508435 (by decide)
  have hp_28 : PowerAt 510561856 1680031739 150626659 := doubleAt hp_27 1680031739 150626659 (by decide)
  have hp_29 : PowerAt 1021123712 1777154956 1577573427 := doubleAt hp_28 1777154956 1577573427 (by decide)
  exact fibre 929487 hp_29 (by decide)
theorem wGeom_0 :
    fibrePt (withdrawalOrd ⟨0, by decide⟩) = ((1948235786 : M), (799837157 : M)) ∧
    lineX (withdrawalOrd ⟨0, by decide⟩).1 = (539478949 : M) ∧
    lineY (withdrawalOrd ⟨0, by decide⟩).1 = (2104853472 : M) ∧
    lineZ (withdrawalOrd ⟨0, by decide⟩).1 = (1823610132 : M) ∧
    zNode (withdrawalOrd ⟨0, by decide⟩).1 = (464751049 : M) := by
  have hu : (Exchange.line (withdrawalOrd ⟨0, by decide⟩)).val = 929484 := by decide
  have hlo : (Exchange.line ((withdrawalOrd ⟨0, by decide⟩).1, 0)).val = 929484 := by decide
  have hhi : (Exchange.line ((withdrawalOrd ⟨0, by decide⟩).1, 3)).val = 929487 := by decide
  have hpt : fibrePt (withdrawalOrd ⟨0, by decide⟩) = ((1948235786 : M), (799837157 : M)) :=
    fibrePt_of_factored _ (by rw [hu]; exact wFact_lo_0)
  have hlx : lineX (withdrawalOrd ⟨0, by decide⟩).1 = (539478949 : M) :=
    (lineX_of_factored _ (by rw [hlo]; exact wFact_lo_0)).trans (by decide)
  have hly : lineY (withdrawalOrd ⟨0, by decide⟩).1 = (2104853472 : M) :=
    (lineY_of_factored _ (by rw [hhi]; exact wFact_hi_0)).trans (by decide)
  have hlz : lineZ (withdrawalOrd ⟨0, by decide⟩).1 = (1823610132 : M) :=
    (lineZ_of_lineX _ hlx).trans (by decide)
  have hzn : zNode (withdrawalOrd ⟨0, by decide⟩).1 = (464751049 : M) :=
    (zNode_of_lineZ _ hlz).trans (by decide)
  exact ⟨hpt, hlx, hly, hlz, hzn⟩

private theorem wGoodRow_0 :
    GoodRow (withdrawalOrd ⟨0, by decide⟩) (fun k => Run.hint wProof ⟨0, by decide⟩ k) := by
  have hu : (Exchange.line (withdrawalOrd ⟨0, by decide⟩)).val = 929484 := by decide
  have hlo : (Exchange.line ((withdrawalOrd ⟨0, by decide⟩).1, 0)).val = 929484 := by decide
  have hhi : (Exchange.line ((withdrawalOrd ⟨0, by decide⟩).1, 3)).val = 929487 := by decide
  have hw : (fun k => Run.hint wProof ⟨0, by decide⟩ k) = row 1076579243 220515431 291349795 1783806190 1640712566 := by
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

private theorem wFact_lo_1 : V2.ZK.Honest.Trial.Domain.factored 980560 = point 1052621782 650912959 := by
  have hp_0 : PowerAt 1 2 1268011823 := seed
  have hp_1 : PowerAt 2 7 777079998 := doubleAt hp_0 7 777079998 (by decide)
  have hp_2 : PowerAt 5 362 873982426 := oddAt hp_1 362 873982426 (by decide)
  have hp_3 : PowerAt 10 262087 1403084206 := doubleAt hp_2 262087 1403084206 (by decide)
  have hp_4 : PowerAt 20 2087721376 798589519 := doubleAt hp_3 2087721376 798589519 (by decide)
  have hp_5 : PowerAt 41 2015439815 1268983748 := oddAt hp_4 2015439815 1268983748 (by decide)
  have hp_6 : PowerAt 83 1069733101 25059729 := oddAt hp_5 1069733101 25059729 (by decide)
  have hp_7 : PowerAt 166 1545644833 1423557268 := doubleAt hp_6 1545644833 1423557268 (by decide)
  have hp_8 : PowerAt 333 632550734 664000417 := oddAt hp_7 632550734 664000417 (by decide)
  have hp_9 : PowerAt 667 1828402052 920782420 := oddAt hp_8 1828402052 920782420 (by decide)
  have hp_10 : PowerAt 1335 1963754665 1777629468 := oddAt hp_9 1963754665 1777629468 (by decide)
  have hp_11 : PowerAt 2671 1004989093 447208518 := oddAt hp_10 1004989093 447208518 (by decide)
  have hp_12 : PowerAt 5342 1127030395 1707923014 := doubleAt hp_11 1127030395 1707923014 (by decide)
  have hp_13 : PowerAt 10685 572145634 460043588 := oddAt hp_12 572145634 460043588 (by decide)
  have hp_14 : PowerAt 21371 1424947397 1437662198 := oddAt hp_13 1424947397 1437662198 (by decide)
  have hp_15 : PowerAt 42743 1176863659 180733448 := oddAt hp_14 1176863659 180733448 (by decide)
  have hp_16 : PowerAt 85486 2066681460 1996578760 := doubleAt hp_15 2066681460 1996578760 (by decide)
  have hp_17 : PowerAt 170972 2078985031 1077334328 := doubleAt hp_16 2078985031 1077334328 (by decide)
  have hp_18 : PowerAt 341945 1853734604 1527109374 := oddAt hp_17 1853734604 1527109374 (by decide)
  have hp_19 : PowerAt 683890 563616781 362843417 := doubleAt hp_18 563616781 362843417 (by decide)
  have hp_20 : PowerAt 1367780 1789392835 1547041812 := doubleAt hp_19 1789392835 1547041812 (by decide)
  have hp_21 : PowerAt 2735560 170252957 846203345 := doubleAt hp_20 170252957 846203345 (by decide)
  have hp_22 : PowerAt 5471120 1639936837 1619875057 := doubleAt hp_21 1639936837 1619875057 (by decide)
  have hp_23 : PowerAt 10942240 319075152 2073385047 := doubleAt hp_22 319075152 2073385047 (by decide)
  have hp_24 : PowerAt 21884480 1977138382 1750223407 := doubleAt hp_23 1977138382 1750223407 (by decide)
  have hp_25 : PowerAt 43768960 1052621782 650912959 := doubleAt hp_24 1052621782 650912959 (by decide)
  exact fibre 980560 hp_25 (by decide)
private theorem wFact_hi_1 : V2.ZK.Honest.Trial.Domain.factored 980563 = point 880044046 263527030 := by
  have hp_0 : PowerAt 1 2 1268011823 := seed
  have hp_1 : PowerAt 3 26 1840308169 := oddAt hp_0 26 1840308169 (by decide)
  have hp_2 : PowerAt 6 1351 1206744320 := doubleAt hp_1 1351 1206744320 (by decide)
  have hp_3 : PowerAt 12 3650401 742976494 := doubleAt hp_2 3650401 742976494 (by decide)
  have hp_4 : PowerAt 25 1639521757 1306493026 := oddAt hp_3 1639521757 1306493026 (by decide)
  have hp_5 : PowerAt 50 1661131656 1602607662 := doubleAt hp_4 1661131656 1602607662 (by decide)
  have hp_6 : PowerAt 101 1779769850 1133066291 := oddAt hp_5 1779769850 1133066291 (by decide)
  have hp_7 : PowerAt 202 1860360142 751729554 := doubleAt hp_6 1860360142 751729554 (by decide)
  have hp_8 : PowerAt 404 1264991587 1665650581 := doubleAt hp_7 1264991587 1665650581 (by decide)
  have hp_9 : PowerAt 809 525179364 2001542563 := oddAt hp_8 525179364 2001542563 (by decide)
  have hp_10 : PowerAt 1619 1074921997 985760434 := oddAt hp_9 1074921997 985760434 (by decide)
  have hp_11 : PowerAt 3238 1406431868 428611861 := doubleAt hp_10 1406431868 428611861 (by decide)
  have hp_12 : PowerAt 6477 567152455 84680046 := oddAt hp_11 567152455 84680046 (by decide)
  have hp_13 : PowerAt 12955 1508836214 1578659569 := oddAt hp_12 1508836214 1578659569 (by decide)
  have hp_14 : PowerAt 25911 1301882460 1634953940 := oddAt hp_13 1301882460 1634953940 (by decide)
  have hp_15 : PowerAt 51823 1255319319 80184775 := oddAt hp_14 1255319319 80184775 (by decide)
  have hp_16 : PowerAt 103646 219144161 947263897 := doubleAt hp_15 219144161 947263897 (by decide)
  have hp_17 : PowerAt 207293 1198965775 1324443357 := oddAt hp_16 1198965775 1324443357 (by decide)
  have hp_18 : PowerAt 414587 1990261083 467561084 := oddAt hp_17 1990261083 467561084 (by decide)
  have hp_19 : PowerAt 829175 1898203728 643729002 := oddAt hp_18 1898203728 643729002 (by decide)
  have hp_20 : PowerAt 1658350 2682111 1181610316 := doubleAt hp_19 2682111 1181610316 (by decide)
  have hp_21 : PowerAt 3316700 1445881388 1809309420 := doubleAt hp_20 1445881388 1809309420 (by decide)
  have hp_22 : PowerAt 6633401 878176209 678737902 := oddAt hp_21 878176209 678737902 (by decide)
  have hp_23 : PowerAt 13266802 1052836530 123616577 := doubleAt hp_22 1052836530 123616577 (by decide)
  have hp_24 : PowerAt 26533604 1314833108 389920315 := doubleAt hp_23 1314833108 389920315 (by decide)
  have hp_25 : PowerAt 53067208 266569299 1781587251 := doubleAt hp_24 266569299 1781587251 (by decide)
  have hp_26 : PowerAt 106134416 1934347685 1611647770 := doubleAt hp_25 1934347685 1611647770 (by decide)
  have hp_27 : PowerAt 212268832 326376836 703437732 := doubleAt hp_26 326376836 703437732 (by decide)
  have hp_28 : PowerAt 424537664 1006115920 61490517 := doubleAt hp_27 1006115920 61490517 (by decide)
  have hp_29 : PowerAt 849075328 880044046 263527030 := doubleAt hp_28 880044046 263527030 (by decide)
  exact fibre 980563 hp_29 (by decide)
private theorem wFact_u_1 : V2.ZK.Honest.Trial.Domain.factored 980561 = point 650912959 1094861865 := by
  have hp_0 : PowerAt 1 2 1268011823 := seed
  have hp_1 : PowerAt 2 7 777079998 := doubleAt hp_0 7 777079998 (by decide)
  have hp_2 : PowerAt 4 97 141701737 := doubleAt hp_1 97 141701737 (by decide)
  have hp_3 : PowerAt 8 18817 1720333214 := doubleAt hp_2 18817 1720333214 (by decide)
  have hp_4 : PowerAt 17 495401635 1386042346 := oddAt hp_3 495401635 1386042346 (by decide)
  have hp_5 : PowerAt 34 877671024 692632976 := doubleAt hp_4 877671024 692632976 (by decide)
  have hp_6 : PowerAt 69 878709433 901181160 := oddAt hp_5 878709433 901181160 (by decide)
  have hp_7 : PowerAt 138 289576174 117745875 := doubleAt hp_6 289576174 117745875 (by decide)
  have hp_8 : PowerAt 276 2136981225 76442191 := doubleAt hp_7 2136981225 76442191 (by decide)
  have hp_9 : PowerAt 553 1474460114 1561270484 := oddAt hp_8 1474460114 1561270484 (by decide)
  have hp_10 : PowerAt 1107 301183862 101376675 := oddAt hp_9 301183862 101376675 (by decide)
  have hp_11 : PowerAt 2214 1018006550 874301117 := doubleAt hp_10 1018006550 874301117 (by decide)
  have hp_12 : PowerAt 4429 842407289 1486969259 := oddAt hp_11 842407289 1486969259 (by decide)
  have hp_13 : PowerAt 8859 1504061852 1146190728 := oddAt hp_12 1504061852 1146190728 (by decide)
  have hp_14 : PowerAt 17719 708705466 115270484 := oddAt hp_13 708705466 115270484 (by decide)
  have hp_15 : PowerAt 35439 1705996655 203033165 := oddAt hp_14 1705996655 203033165 (by decide)
  have hp_16 : PowerAt 70878 1570372409 1714236846 := doubleAt hp_15 1570372409 1714236846 (by decide)
  have hp_17 : PowerAt 141757 490071930 367739301 := oddAt hp_16 490071930 367739301 (by decide)
  have hp_18 : PowerAt 283515 1987383895 1348070294 := oddAt hp_17 1987383895 1348070294 (by decide)
  have hp_19 : PowerAt 567031 2108361769 1764372073 := oddAt hp_18 2108361769 1764372073 (by decide)
  have hp_20 : PowerAt 1134062 158707144 2091002103 := doubleAt hp_19 158707144 2091002103 (by decide)
  have hp_21 : PowerAt 2268124 1056295360 1257230481 := doubleAt hp_20 1056295360 1257230481 (by decide)
  have hp_22 : PowerAt 4536249 1292029384 1089049779 := oddAt hp_21 1292029384 1089049779 (by decide)
  have hp_23 : PowerAt 9072498 901683144 1409737883 := doubleAt hp_22 901683144 1409737883 (by decide)
  have hp_24 : PowerAt 18144996 450689913 924319038 := doubleAt hp_23 450689913 924319038 (by decide)
  have hp_25 : PowerAt 36289992 289637816 284488302 := doubleAt hp_24 289637816 284488302 (by decide)
  have hp_26 : PowerAt 72579984 1828294341 1781120608 := doubleAt hp_25 1828294341 1781120608 (by decide)
  have hp_27 : PowerAt 145159968 1061180967 1056303167 := doubleAt hp_26 1061180967 1056303167 (by decide)
  have hp_28 : PowerAt 290319936 58678827 1185968761 := doubleAt hp_27 58678827 1185968761 (by decide)
  have hp_29 : PowerAt 580639872 650912959 1094861865 := doubleAt hp_28 650912959 1094861865 (by decide)
  exact fibre 980561 hp_29 (by decide)
theorem wGeom_1 :
    fibrePt (withdrawalOrd ⟨1, by decide⟩) = ((650912959 : M), (1094861865 : M)) ∧
    lineX (withdrawalOrd ⟨1, by decide⟩).1 = (1428061233 : M) ∧
    lineY (withdrawalOrd ⟨1, by decide⟩).1 = (2029305431 : M) ∧
    lineZ (withdrawalOrd ⟨1, by decide⟩).1 = (883690281 : M) ∧
    zNode (withdrawalOrd ⟨1, by decide⟩).1 = (2055371199 : M) := by
  have hu : (Exchange.line (withdrawalOrd ⟨1, by decide⟩)).val = 980561 := by decide
  have hlo : (Exchange.line ((withdrawalOrd ⟨1, by decide⟩).1, 0)).val = 980560 := by decide
  have hhi : (Exchange.line ((withdrawalOrd ⟨1, by decide⟩).1, 3)).val = 980563 := by decide
  have hpt : fibrePt (withdrawalOrd ⟨1, by decide⟩) = ((650912959 : M), (1094861865 : M)) :=
    fibrePt_of_factored _ (by rw [hu]; exact wFact_u_1)
  have hlx : lineX (withdrawalOrd ⟨1, by decide⟩).1 = (1428061233 : M) :=
    (lineX_of_factored _ (by rw [hlo]; exact wFact_lo_1)).trans (by decide)
  have hly : lineY (withdrawalOrd ⟨1, by decide⟩).1 = (2029305431 : M) :=
    (lineY_of_factored _ (by rw [hhi]; exact wFact_hi_1)).trans (by decide)
  have hlz : lineZ (withdrawalOrd ⟨1, by decide⟩).1 = (883690281 : M) :=
    (lineZ_of_lineX _ hlx).trans (by decide)
  have hzn : zNode (withdrawalOrd ⟨1, by decide⟩).1 = (2055371199 : M) :=
    (zNode_of_lineZ _ hlz).trans (by decide)
  exact ⟨hpt, hlx, hly, hlz, hzn⟩

private theorem wGoodRow_1 :
    GoodRow (withdrawalOrd ⟨1, by decide⟩) (fun k => Run.hint wProof ⟨1, by decide⟩ k) := by
  have hu : (Exchange.line (withdrawalOrd ⟨1, by decide⟩)).val = 980561 := by decide
  have hlo : (Exchange.line ((withdrawalOrd ⟨1, by decide⟩).1, 0)).val = 980560 := by decide
  have hhi : (Exchange.line ((withdrawalOrd ⟨1, by decide⟩).1, 3)).val = 980563 := by decide
  have hw : (fun k => Run.hint wProof ⟨1, by decide⟩ k) = row 771920070 2135702099 525289767 1897258793 2070491565 := by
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

private theorem wFact_lo_2 : V2.ZK.Honest.Trial.Domain.factored 913696 = point 442140403 416133861 := by
  have hp_0 : PowerAt 1 2 1268011823 := seed
  have hp_1 : PowerAt 2 7 777079998 := doubleAt hp_0 7 777079998 (by decide)
  have hp_2 : PowerAt 4 97 141701737 := doubleAt hp_1 97 141701737 (by decide)
  have hp_3 : PowerAt 9 70226 780854355 := oddAt hp_2 70226 780854355 (by decide)
  have hp_4 : PowerAt 18 1273447563 566016170 := doubleAt hp_3 1273447563 566016170 (by decide)
  have hp_5 : PowerAt 36 1215140682 1809443407 := doubleAt hp_4 1215140682 1809443407 (by decide)
  have hp_6 : PowerAt 72 360409545 241565342 := doubleAt hp_5 360409545 241565342 (by decide)
  have hp_7 : PowerAt 145 1560614480 360987849 := oddAt hp_6 1560614480 360987849 (by decide)
  have hp_8 : PowerAt 291 1366547540 868920986 := oddAt hp_7 1366547540 868920986 (by decide)
  have hp_9 : PowerAt 583 1534262470 754237361 := oddAt hp_8 1534262470 754237361 (by decide)
  have hp_10 : PowerAt 1167 347643490 402679501 := oddAt hp_9 347643490 402679501 (by decide)
  have hp_11 : PowerAt 2335 1853127635 1957871793 := oddAt hp_10 1853127635 1957871793 (by decide)
  have hp_12 : PowerAt 4670 1289362809 698571453 := doubleAt hp_11 1289362809 698571453 (by decide)
  have hp_13 : PowerAt 9341 103281395 1217115414 := oddAt hp_12 103281395 1217115414 (by decide)
  have hp_14 : PowerAt 18683 722671899 461053057 := oddAt hp_13 722671899 461053057 (by decide)
  have hp_15 : PowerAt 37366 971915552 2066620336 := doubleAt hp_14 971915552 2066620336 (by decide)
  have hp_16 : PowerAt 74732 76702453 1918824727 := doubleAt hp_15 76702453 1918824727 (by decide)
  have hp_17 : PowerAt 149465 86522552 432491337 := oddAt hp_16 86522552 432491337 (by decide)
  have hp_18 : PowerAt 298930 777661173 1065161479 := doubleAt hp_17 777661173 1065161479 (by decide)
  have hp_19 : PowerAt 597860 814004666 579604371 := doubleAt hp_18 814004666 579604371 (by decide)
  have hp_20 : PowerAt 1195720 1105518622 1808910443 := doubleAt hp_19 1105518622 1808910443 (by decide)
  have hp_21 : PowerAt 2391440 790700228 662756748 := doubleAt hp_20 790700228 662756748 (by decide)
  have hp_22 : PowerAt 4782880 2614629 1474646974 := doubleAt hp_21 2614629 1474646974 (by decide)
  have hp_23 : PowerAt 9565760 1688718479 652266166 := doubleAt hp_22 1688718479 652266166 (by decide)
  have hp_24 : PowerAt 19131520 442140403 416133861 := doubleAt hp_23 442140403 416133861 (by decide)
  exact fibre 913696 hp_24 (by decide)
private theorem wFact_hi_2 : V2.ZK.Honest.Trial.Domain.factored 913699 = point 368639603 1662242007 := by
  have hp_0 : PowerAt 1 2 1268011823 := seed
  have hp_1 : PowerAt 3 26 1840308169 := oddAt hp_0 26 1840308169 (by decide)
  have hp_2 : PowerAt 6 1351 1206744320 := doubleAt hp_1 1351 1206744320 (by decide)
  have hp_3 : PowerAt 12 3650401 742976494 := doubleAt hp_2 3650401 742976494 (by decide)
  have hp_4 : PowerAt 24 582862331 1771841829 := doubleAt hp_3 582862331 1771841829 (by decide)
  have hp_5 : PowerAt 49 173329971 658630173 := oddAt hp_4 173329971 658630173 (by decide)
  have hp_6 : PowerAt 98 1757883680 2146872443 := doubleAt hp_5 1757883680 2146872443 (by decide)
  have hp_7 : PowerAt 196 183649925 520581699 := doubleAt hp_6 183649925 520581699 (by decide)
  have hp_8 : PowerAt 393 1548598224 1016018293 := oddAt hp_7 1548598224 1016018293 (by decide)
  have hp_9 : PowerAt 786 250801248 948516604 := doubleAt hp_8 250801248 948516604 (by decide)
  have hp_10 : PowerAt 1572 50342264 1978562733 := doubleAt hp_9 50342264 1978562733 (by decide)
  have hp_11 : PowerAt 3144 764630114 96470594 := doubleAt hp_10 764630114 96470594 (by decide)
  have hp_12 : PowerAt 6289 1594181230 306353009 := oddAt hp_11 1594181230 306353009 (by decide)
  have hp_13 : PowerAt 12579 1864782263 589936036 := oddAt hp_12 1864782263 589936036 (by decide)
  have hp_14 : PowerAt 25159 1121848221 1460551294 := oddAt hp_13 1121848221 1460551294 (by decide)
  have hp_15 : PowerAt 50319 1779631149 1491685226 := oddAt hp_14 1779631149 1491685226 (by decide)
  have hp_16 : PowerAt 100639 729421616 1778018135 := oddAt hp_15 729421616 1778018135 (by decide)
  have hp_17 : PowerAt 201278 356272656 1029884873 := doubleAt hp_16 356272656 1029884873 (by decide)
  have hp_18 : PowerAt 402557 222249408 1296061462 := oddAt hp_17 222249408 1296061462 (by decide)
  have hp_19 : PowerAt 805115 1393547613 463087809 := oddAt hp_18 1393547613 463087809 (by decide)
  have hp_20 : PowerAt 1610230 1790359367 2005504244 := doubleAt hp_19 1790359367 2005504244 (by decide)
  have hp_21 : PowerAt 3220460 38040610 1842109683 := doubleAt hp_20 38040610 1842109683 (by decide)
  have hp_22 : PowerAt 6440921 897132874 717136313 := oddAt hp_21 897132874 717136313 (by decide)
  have hp_23 : PowerAt 12881842 300360842 1687915230 := doubleAt hp_22 300360842 1687915230 (by decide)
  have hp_24 : PowerAt 25763684 428360444 1804129044 := doubleAt hp_23 428360444 1804129044 (by decide)
  have hp_25 : PowerAt 51527368 1958569616 442254625 := doubleAt hp_24 1958569616 442254625 (by decide)
  have hp_26 : PowerAt 103054736 140437069 1504923942 := doubleAt hp_25 140437069 1504923942 (by decide)
  have hp_27 : PowerAt 206109472 9251996 793937192 := doubleAt hp_26 9251996 793937192 (by decide)
  have hp_28 : PowerAt 412218944 1463629191 953183113 := doubleAt hp_27 1463629191 953183113 (by decide)
  have hp_29 : PowerAt 824437888 368639603 1662242007 := doubleAt hp_28 368639603 1662242007 (by decide)
  exact fibre 913699 hp_29 (by decide)
private theorem wFact_u_2 : V2.ZK.Honest.Trial.Domain.factored 913697 = point 416133861 1705343244 := by
  have hp_0 : PowerAt 1 2 1268011823 := seed
  have hp_1 : PowerAt 2 7 777079998 := doubleAt hp_0 7 777079998 (by decide)
  have hp_2 : PowerAt 4 97 141701737 := doubleAt hp_1 97 141701737 (by decide)
  have hp_3 : PowerAt 8 18817 1720333214 := doubleAt hp_2 18817 1720333214 (by decide)
  have hp_4 : PowerAt 16 708158977 683185920 := doubleAt hp_3 708158977 683185920 (by decide)
  have hp_5 : PowerAt 33 1913739346 534400073 := oddAt hp_4 1913739346 534400073 (by decide)
  have hp_6 : PowerAt 66 235324384 1522698391 := doubleAt hp_5 235324384 1522698391 (by decide)
  have hp_7 : PowerAt 132 198245992 796735524 := doubleAt hp_6 198245992 796735524 (by decide)
  have hp_8 : PowerAt 265 663717594 300942251 := oddAt hp_7 663717594 300942251 (by decide)
  have hp_9 : PowerAt 530 1302204800 247316364 := doubleAt hp_8 1302204800 247316364 (by decide)
  have hp_10 : PowerAt 1060 344350850 736155373 := doubleAt hp_9 344350850 736155373 (by decide)
  have hp_11 : PowerAt 2120 2139658876 1203399882 := doubleAt hp_10 2139658876 1203399882 (by decide)
  have hp_12 : PowerAt 4241 1483379619 2029365245 := oddAt hp_11 1483379619 2029365245 (by decide)
  have hp_13 : PowerAt 8483 840643515 401270749 := oddAt hp_12 840643515 401270749 (by decide)
  have hp_14 : PowerAt 16967 47769368 714803699 := oddAt hp_13 47769368 714803699 (by decide)
  have hp_15 : PowerAt 33935 2136907239 421971978 := oddAt hp_14 2136907239 421971978 (by decide)
  have hp_16 : PowerAt 67871 325247519 2043326736 := oddAt hp_15 325247519 2043326736 (by decide)
  have hp_17 : PowerAt 135742 147639947 1960540958 := doubleAt hp_16 147639947 1960540958 (by decide)
  have hp_18 : PowerAt 271485 197755182 2070273340 := oddAt hp_17 197755182 2070273340 (by decide)
  have hp_19 : PowerAt 542971 129040246 1573676105 := oddAt hp_18 129040246 1573676105 (by decide)
  have hp_20 : PowerAt 1085942 1799697961 366716095 := doubleAt hp_19 1799697961 366716095 (by decide)
  have hp_21 : PowerAt 2171884 988437780 1198797802 := doubleAt hp_20 988437780 1198797802 (by decide)
  have hp_22 : PowerAt 4343769 2030567957 1586994481 := oddAt hp_21 2030567957 1586994481 (by decide)
  have hp_23 : PowerAt 8687538 1535833170 994511171 := doubleAt hp_22 1535833170 994511171 (by decide)
  have hp_24 : PowerAt 17375076 1041836290 1445944206 := doubleAt hp_23 1041836290 1445944206 (by decide)
  have hp_25 : PowerAt 34750152 1043075423 23899299 := doubleAt hp_24 1043075423 23899299 (by decide)
  have hp_26 : PowerAt 69500304 940638849 1258293585 := doubleAt hp_25 940638849 1258293585 (by decide)
  have hp_27 : PowerAt 139000608 997085928 77897403 := doubleAt hp_26 997085928 77897403 (by decide)
  have hp_28 : PowerAt 278001216 1268976520 2131968568 := doubleAt hp_27 1268976520 2131968568 (by decide)
  have hp_29 : PowerAt 556002432 416133861 1705343244 := doubleAt hp_28 416133861 1705343244 (by decide)
  exact fibre 913697 hp_29 (by decide)
theorem wGeom_2 :
    fibrePt (withdrawalOrd ⟨2, by decide⟩) = ((416133861 : M), (1705343244 : M)) ∧
    lineX (withdrawalOrd ⟨2, by decide⟩).1 = (383296259 : M) ∧
    lineY (withdrawalOrd ⟨2, by decide⟩).1 = (989593348 : M) ∧
    lineZ (withdrawalOrd ⟨2, by decide⟩).1 = (165769585 : M) ∧
    zNode (withdrawalOrd ⟨2, by decide⟩).1 = (458516939 : M) := by
  have hu : (Exchange.line (withdrawalOrd ⟨2, by decide⟩)).val = 913697 := by decide
  have hlo : (Exchange.line ((withdrawalOrd ⟨2, by decide⟩).1, 0)).val = 913696 := by decide
  have hhi : (Exchange.line ((withdrawalOrd ⟨2, by decide⟩).1, 3)).val = 913699 := by decide
  have hpt : fibrePt (withdrawalOrd ⟨2, by decide⟩) = ((416133861 : M), (1705343244 : M)) :=
    fibrePt_of_factored _ (by rw [hu]; exact wFact_u_2)
  have hlx : lineX (withdrawalOrd ⟨2, by decide⟩).1 = (383296259 : M) :=
    (lineX_of_factored _ (by rw [hlo]; exact wFact_lo_2)).trans (by decide)
  have hly : lineY (withdrawalOrd ⟨2, by decide⟩).1 = (989593348 : M) :=
    (lineY_of_factored _ (by rw [hhi]; exact wFact_hi_2)).trans (by decide)
  have hlz : lineZ (withdrawalOrd ⟨2, by decide⟩).1 = (165769585 : M) :=
    (lineZ_of_lineX _ hlx).trans (by decide)
  have hzn : zNode (withdrawalOrd ⟨2, by decide⟩).1 = (458516939 : M) :=
    (zNode_of_lineZ _ hlz).trans (by decide)
  exact ⟨hpt, hlx, hly, hlz, hzn⟩

private theorem wGoodRow_2 :
    GoodRow (withdrawalOrd ⟨2, by decide⟩) (fun k => Run.hint wProof ⟨2, by decide⟩ k) := by
  have hu : (Exchange.line (withdrawalOrd ⟨2, by decide⟩)).val = 913697 := by decide
  have hlo : (Exchange.line ((withdrawalOrd ⟨2, by decide⟩).1, 0)).val = 913696 := by decide
  have hhi : (Exchange.line ((withdrawalOrd ⟨2, by decide⟩).1, 3)).val = 913699 := by decide
  have hw : (fun k => Run.hint wProof ⟨2, by decide⟩ k) = row 1901060051 639366172 925563493 1250395708 1407650127 := by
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

private theorem wFact_lo_3 : V2.ZK.Honest.Trial.Domain.factored 457700 = point 78494096 84605724 := by
  have hp_0 : PowerAt 1 2 1268011823 := seed
  have hp_1 : PowerAt 2 7 777079998 := doubleAt hp_0 7 777079998 (by decide)
  have hp_2 : PowerAt 4 97 141701737 := doubleAt hp_1 97 141701737 (by decide)
  have hp_3 : PowerAt 9 70226 780854355 := oddAt hp_2 70226 780854355 (by decide)
  have hp_4 : PowerAt 19 303421323 878022334 := oddAt hp_3 303421323 878022334 (by decide)
  have hp_5 : PowerAt 39 1144034002 1214860270 := oddAt hp_4 1144034002 1214860270 (by decide)
  have hp_6 : PowerAt 79 1868709812 514083020 := oddAt hp_5 1868709812 514083020 (by decide)
  have hp_7 : PowerAt 159 1821188515 935469127 := oddAt hp_6 1821188515 935469127 (by decide)
  have hp_8 : PowerAt 318 1813013584 1649406943 := doubleAt hp_7 1813013584 1649406943 (by decide)
  have hp_9 : PowerAt 637 1894261724 1362903191 := oddAt hp_8 1894261724 1362903191 (by decide)
  have hp_10 : PowerAt 1275 405769493 2106490843 := oddAt hp_9 405769493 2106490843 (by decide)
  have hp_11 : PowerAt 2551 1045740334 1104972915 := oddAt hp_10 1045740334 1104972915 (by decide)
  have hp_12 : PowerAt 5103 1515795228 1002791094 := oddAt hp_11 1515795228 1002791094 (by decide)
  have hp_13 : PowerAt 10207 1784653610 2134774836 := oddAt hp_12 1784653610 2134774836 (by decide)
  have hp_14 : PowerAt 20414 1031081593 550467335 := doubleAt hp_13 1031081593 550467335 (by decide)
  have hp_15 : PowerAt 40829 1006252146 1367375402 := oddAt hp_14 1006252146 1367375402 (by decide)
  have hp_16 : PowerAt 81659 1715590837 1836100857 := oddAt hp_15 1715590837 1836100857 (by decide)
  have hp_17 : PowerAt 163318 324818958 332598622 := doubleAt hp_16 324818958 332598622 (by decide)
  have hp_18 : PowerAt 326636 2123275020 1507154153 := doubleAt hp_17 2123275020 1507154153 (by decide)
  have hp_19 : PowerAt 653272 1488048481 1976217058 := doubleAt hp_18 1488048481 1976217058 (by decide)
  have hp_20 : PowerAt 1306545 85711868 1395952121 := oddAt hp_19 85711868 1395952121 (by decide)
  have hp_21 : PowerAt 2613090 2026546846 246020905 := doubleAt hp_20 2026546846 246020905 (by decide)
  have hp_22 : PowerAt 5226180 1603077510 1944868918 := doubleAt hp_21 1603077510 1944868918 (by decide)
  have hp_23 : PowerAt 10452360 572318570 57456173 := doubleAt hp_22 572318570 57456173 (by decide)
  have hp_24 : PowerAt 20904720 1956187761 1892022214 := doubleAt hp_23 1956187761 1892022214 (by decide)
  have hp_25 : PowerAt 41809440 741432869 503244955 := doubleAt hp_24 741432869 503244955 (by decide)
  have hp_26 : PowerAt 83618880 1746299448 1183675394 := doubleAt hp_25 1746299448 1183675394 (by decide)
  have hp_27 : PowerAt 167237760 78494096 84605724 := doubleAt hp_26 78494096 84605724 (by decide)
  exact fibre 457700 hp_27 (by decide)
private theorem wFact_hi_3 : V2.ZK.Honest.Trial.Domain.factored 457703 = point 549847133 631895623 := by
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
  have hp_11 : PowerAt 3709 517391263 847452659 := oddAt hp_10 517391263 847452659 (by decide)
  have hp_12 : PowerAt 7419 110054359 1963412049 := oddAt hp_11 110054359 1963412049 (by decide)
  have hp_13 : PowerAt 14839 1520857745 1596641037 := oddAt hp_12 1520857745 1596641037 (by decide)
  have hp_14 : PowerAt 29679 1192088912 1228582929 := oddAt hp_13 1192088912 1228582929 (by decide)
  have hp_15 : PowerAt 59359 722893004 2049857300 := oddAt hp_14 722893004 2049857300 (by decide)
  have hp_16 : PowerAt 118718 622985045 758092012 := doubleAt hp_15 622985045 758092012 (by decide)
  have hp_17 : PowerAt 237437 740575469 1105151127 := oddAt hp_16 740575469 1105151127 (by decide)
  have hp_18 : PowerAt 474875 1721099010 903669471 := oddAt hp_17 1721099010 903669471 (by decide)
  have hp_19 : PowerAt 949750 1739602598 1657752262 := doubleAt hp_18 1739602598 1657752262 (by decide)
  have hp_20 : PowerAt 1899500 861694289 1460429241 := doubleAt hp_19 861694289 1460429241 (by decide)
  have hp_21 : PowerAt 3799000 1884218505 1993549820 := doubleAt hp_20 1884218505 1993549820 (by decide)
  have hp_22 : PowerAt 7598001 186094295 143327274 := oddAt hp_21 186094295 143327274 (by decide)
  have hp_23 : PowerAt 15196002 1671693385 179386401 := doubleAt hp_22 1671693385 179386401 (by decide)
  have hp_24 : PowerAt 30392004 39177018 599823484 := doubleAt hp_23 39177018 599823484 (by decide)
  have hp_25 : PowerAt 60784008 2076697084 711320096 := doubleAt hp_24 2076697084 711320096 (by decide)
  have hp_26 : PowerAt 121568016 2045811973 802269206 := doubleAt hp_25 2045811973 802269206 (by decide)
  have hp_27 : PowerAt 243136032 1874042504 1454880302 := doubleAt hp_26 1874042504 1454880302 (by decide)
  have hp_28 : PowerAt 486272064 1269651076 666917240 := doubleAt hp_27 1269651076 666917240 (by decide)
  have hp_29 : PowerAt 972544128 549847133 631895623 := doubleAt hp_28 549847133 631895623 (by decide)
  exact fibre 457703 hp_29 (by decide)
private theorem wFact_u_3 : V2.ZK.Honest.Trial.Domain.factored 457702 = point 1515588024 549847133 := by
  have hp_0 : PowerAt 1 2 1268011823 := seed
  have hp_1 : PowerAt 3 26 1840308169 := oddAt hp_0 26 1840308169 (by decide)
  have hp_2 : PowerAt 6 1351 1206744320 := doubleAt hp_1 1351 1206744320 (by decide)
  have hp_3 : PowerAt 12 3650401 742976494 := doubleAt hp_2 3650401 742976494 (by decide)
  have hp_4 : PowerAt 25 1639521757 1306493026 := oddAt hp_3 1639521757 1306493026 (by decide)
  have hp_5 : PowerAt 51 28745712 1456833181 := oddAt hp_4 28745712 1456833181 (by decide)
  have hp_6 : PowerAt 103 2138693243 755167780 := oddAt hp_5 2138693243 755167780 (by decide)
  have hp_7 : PowerAt 207 1646120199 674488163 := oddAt hp_6 1646120199 674488163 (by decide)
  have hp_8 : PowerAt 415 1495220671 199377078 := oddAt hp_7 1495220671 199377078 (by decide)
  have hp_9 : PowerAt 830 308549409 1763273565 := doubleAt hp_8 308549409 1763273565 (by decide)
  have hp_10 : PowerAt 1661 1796537298 1189793130 := oddAt hp_9 1796537298 1189793130 (by decide)
  have hp_11 : PowerAt 3323 840641186 388366649 := oddAt hp_10 840641186 388366649 (by decide)
  have hp_12 : PowerAt 6647 1723744153 505956947 := oddAt hp_11 1723744153 505956947 (by decide)
  have hp_13 : PowerAt 13295 2072917673 476868868 := oddAt hp_12 2072917673 476868868 (by decide)
  have hp_14 : PowerAt 26591 1909036030 412613470 := oddAt hp_13 1909036030 412613470 (by decide)
  have hp_15 : PowerAt 53182 924953992 966430858 := doubleAt hp_14 924953992 966430858 (by decide)
  have hp_16 : PowerAt 106365 1818642156 679421736 := oddAt hp_15 1818642156 679421736 (by decide)
  have hp_17 : PowerAt 212731 478160987 1638871476 := oddAt hp_16 478160987 1638871476 (by decide)
  have hp_18 : PowerAt 425462 527058082 1905645490 := doubleAt hp_17 527058082 1905645490 (by decide)
  have hp_19 : PowerAt 850924 1485344759 1332001726 := doubleAt hp_18 1485344759 1332001726 (by decide)
  have hp_20 : PowerAt 1701848 692350958 1171552112 := doubleAt hp_19 692350958 1171552112 (by decide)
  have hp_21 : PowerAt 3403697 781219840 990531616 := oddAt hp_20 781219840 990531616 (by decide)
  have hp_22 : PowerAt 6807394 308343452 2048044926 := doubleAt hp_21 308343452 2048044926 (by decide)
  have hp_23 : PowerAt 13614788 454932850 337528243 := doubleAt hp_22 454932850 337528243 (by decide)
  have hp_24 : PowerAt 27229576 936447949 1086777046 := doubleAt hp_23 936447949 1086777046 (by decide)
  have hp_25 : PowerAt 54459152 2014663268 595938980 := doubleAt hp_24 2014663268 595938980 (by decide)
  have hp_26 : PowerAt 108918304 522742322 269764876 := doubleAt hp_25 522742322 269764876 (by decide)
  have hp_27 : PowerAt 217836608 2122720236 1476293485 := doubleAt hp_26 2122720236 1476293485 (by decide)
  have hp_28 : PowerAt 435673216 1515588024 549847133 := doubleAt hp_27 1515588024 549847133 (by decide)
  exact fibre 457702 hp_28 (by decide)
theorem wGeom_3 :
    fibrePt (withdrawalOrd ⟨3, by decide⟩) = ((1515588024 : M), (549847133 : M)) ∧
    lineX (withdrawalOrd ⟨3, by decide⟩).1 = (647655618 : M) ∧
    lineY (withdrawalOrd ⟨3, by decide⟩).1 = (813738112 : M) ∧
    lineZ (withdrawalOrd ⟨3, by decide⟩).1 = (2104328348 : M) ∧
    zNode (withdrawalOrd ⟨3, by decide⟩).1 = (817444829 : M) := by
  have hu : (Exchange.line (withdrawalOrd ⟨3, by decide⟩)).val = 457702 := by decide
  have hlo : (Exchange.line ((withdrawalOrd ⟨3, by decide⟩).1, 0)).val = 457700 := by decide
  have hhi : (Exchange.line ((withdrawalOrd ⟨3, by decide⟩).1, 3)).val = 457703 := by decide
  have hpt : fibrePt (withdrawalOrd ⟨3, by decide⟩) = ((1515588024 : M), (549847133 : M)) :=
    fibrePt_of_factored _ (by rw [hu]; exact wFact_u_3)
  have hlx : lineX (withdrawalOrd ⟨3, by decide⟩).1 = (647655618 : M) :=
    (lineX_of_factored _ (by rw [hlo]; exact wFact_lo_3)).trans (by decide)
  have hly : lineY (withdrawalOrd ⟨3, by decide⟩).1 = (813738112 : M) :=
    (lineY_of_factored _ (by rw [hhi]; exact wFact_hi_3)).trans (by decide)
  have hlz : lineZ (withdrawalOrd ⟨3, by decide⟩).1 = (2104328348 : M) :=
    (lineZ_of_lineX _ hlx).trans (by decide)
  have hzn : zNode (withdrawalOrd ⟨3, by decide⟩).1 = (817444829 : M) :=
    (zNode_of_lineZ _ hlz).trans (by decide)
  exact ⟨hpt, hlx, hly, hlz, hzn⟩

private theorem wGoodRow_3 :
    GoodRow (withdrawalOrd ⟨3, by decide⟩) (fun k => Run.hint wProof ⟨3, by decide⟩ k) := by
  have hu : (Exchange.line (withdrawalOrd ⟨3, by decide⟩)).val = 457702 := by decide
  have hlo : (Exchange.line ((withdrawalOrd ⟨3, by decide⟩).1, 0)).val = 457700 := by decide
  have hhi : (Exchange.line ((withdrawalOrd ⟨3, by decide⟩).1, 3)).val = 457703 := by decide
  have hw : (fun k => Run.hint wProof ⟨3, by decide⟩ k) = row 1345944590 576336488 1341884588 699531342 1422231219 := by
    funext k; fin_cases k
    · exact wHints_3.1
    · exact wHints_3.2.1
    · exact wHints_3.2.2.1
    · exact wHints_3.2.2.2.1
    · exact wHints_3.2.2.2.2
  rw [hw]
  refine verifyRow (withdrawalOrd ⟨3, by decide⟩) _ (by rw [hu]; exact wFact_u_3)
    (by rw [hlo]; exact wFact_lo_3) (by rw [hhi]; exact wFact_hi_3) ?_
  intro k; fin_cases k <;> exact ⟨by decide, by decide⟩

private theorem wFact_lo_4 : V2.ZK.Honest.Trial.Domain.factored 1631420 = point 1351431329 335274667 := by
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
  have hp_16 : PowerAt 125240 859867232 1273297400 := doubleAt hp_15 859867232 1273297400 (by decide)
  have hp_17 : PowerAt 250481 571484246 704452881 := oddAt hp_16 571484246 704452881 (by decide)
  have hp_18 : PowerAt 500963 211833066 1499545653 := oddAt hp_17 211833066 1499545653 (by decide)
  have hp_19 : PowerAt 1001926 1587796915 2043453710 := doubleAt hp_18 1587796915 2043453710 (by decide)
  have hp_20 : PowerAt 2003853 471320017 1154027703 := oddAt hp_19 471320017 1154027703 (by decide)
  have hp_21 : PowerAt 4007706 1160216364 1796895995 := doubleAt hp_20 1160216364 1796895995 (by decide)
  have hp_22 : PowerAt 8015412 937599414 2002640728 := doubleAt hp_21 937599414 2002640728 (by decide)
  have hp_23 : PowerAt 16030824 1875477311 1543609896 := doubleAt hp_22 1875477311 1543609896 (by decide)
  have hp_24 : PowerAt 32061648 1068534978 472729537 := doubleAt hp_23 1068534978 472729537 (by decide)
  have hp_25 : PowerAt 64123296 1739260460 2122720675 := doubleAt hp_24 1739260460 2122720675 (by decide)
  have hp_26 : PowerAt 128246592 1166386957 1432843091 := doubleAt hp_25 1166386957 1432843091 (by decide)
  have hp_27 : PowerAt 256493184 1351431329 335274667 := doubleAt hp_26 1351431329 335274667 (by decide)
  exact fibre 1631420 hp_27 (by decide)
private theorem wFact_hi_4 : V2.ZK.Honest.Trial.Domain.factored 1631423 = point 1459929966 1952029558 := by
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
  have hp_12 : PowerAt 8100 1695375917 684156872 := doubleAt hp_11 1695375917 684156872 (by decide)
  have hp_13 : PowerAt 16201 1426595957 1276117415 := oddAt hp_12 1426595957 1276117415 (by decide)
  have hp_14 : PowerAt 32403 1117667281 515459514 := oddAt hp_13 1117667281 515459514 (by decide)
  have hp_15 : PowerAt 64807 1475737576 1694490907 := oddAt hp_14 1475737576 1694490907 (by decide)
  have hp_16 : PowerAt 129614 1025994704 380115893 := doubleAt hp_15 1025994704 380115893 (by decide)
  have hp_17 : PowerAt 259228 2128303984 1644178574 := doubleAt hp_16 2128303984 1644178574 (by decide)
  have hp_18 : PowerAt 518456 1785543172 597931637 := doubleAt hp_17 1785543172 597931637 (by decide)
  have hp_19 : PowerAt 1036913 1847878095 1617222392 := oddAt hp_18 1847878095 1617222392 (by decide)
  have hp_20 : PowerAt 2073827 1799478793 1009115402 := oddAt hp_19 1799478793 1009115402 (by decide)
  have hp_21 : PowerAt 4147654 1108064986 1960338965 := doubleAt hp_20 1108064986 1960338965 (by decide)
  have hp_22 : PowerAt 8295309 564130000 1701389240 := oddAt hp_21 564130000 1701389240 (by decide)
  have hp_23 : PowerAt 16590618 1534579209 1907011635 := doubleAt hp_22 1534579209 1907011635 (by decide)
  have hp_24 : PowerAt 33181236 807085631 988909703 := doubleAt hp_23 807085631 988909703 (by decide)
  have hp_25 : PowerAt 66362472 304761828 43344890 := doubleAt hp_24 304761828 43344890 (by decide)
  have hp_26 : PowerAt 132724944 533114051 426920584 := doubleAt hp_25 533114051 426920584 (by decide)
  have hp_27 : PowerAt 265449888 1748769068 524723601 := doubleAt hp_26 1748769068 524723601 (by decide)
  have hp_28 : PowerAt 530899776 1207355742 730294124 := doubleAt hp_27 1207355742 730294124 (by decide)
  have hp_29 : PowerAt 1061799552 1459929966 1952029558 := doubleAt hp_28 1459929966 1952029558 (by decide)
  exact fibre 1631423 hp_29 (by decide)
theorem wGeom_4 :
    fibrePt (withdrawalOrd ⟨4, by decide⟩) = ((1459929966 : M), (1952029558 : M)) ∧
    lineX (withdrawalOrd ⟨4, by decide⟩).1 = (767153568 : M) ∧
    lineY (withdrawalOrd ⟨4, by decide⟩).1 = (1603435061 : M) ∧
    lineZ (withdrawalOrd ⟨4, by decide⟩).1 = (129153026 : M) ∧
    zNode (withdrawalOrd ⟨4, by decide⟩).1 = (117623641 : M) := by
  have hu : (Exchange.line (withdrawalOrd ⟨4, by decide⟩)).val = 1631423 := by decide
  have hlo : (Exchange.line ((withdrawalOrd ⟨4, by decide⟩).1, 0)).val = 1631420 := by decide
  have hhi : (Exchange.line ((withdrawalOrd ⟨4, by decide⟩).1, 3)).val = 1631423 := by decide
  have hpt : fibrePt (withdrawalOrd ⟨4, by decide⟩) = ((1459929966 : M), (1952029558 : M)) :=
    fibrePt_of_factored _ (by rw [hu]; exact wFact_hi_4)
  have hlx : lineX (withdrawalOrd ⟨4, by decide⟩).1 = (767153568 : M) :=
    (lineX_of_factored _ (by rw [hlo]; exact wFact_lo_4)).trans (by decide)
  have hly : lineY (withdrawalOrd ⟨4, by decide⟩).1 = (1603435061 : M) :=
    (lineY_of_factored _ (by rw [hhi]; exact wFact_hi_4)).trans (by decide)
  have hlz : lineZ (withdrawalOrd ⟨4, by decide⟩).1 = (129153026 : M) :=
    (lineZ_of_lineX _ hlx).trans (by decide)
  have hzn : zNode (withdrawalOrd ⟨4, by decide⟩).1 = (117623641 : M) :=
    (zNode_of_lineZ _ hlz).trans (by decide)
  exact ⟨hpt, hlx, hly, hlz, hzn⟩

private theorem wGoodRow_4 :
    GoodRow (withdrawalOrd ⟨4, by decide⟩) (fun k => Run.hint wProof ⟨4, by decide⟩ k) := by
  have hu : (Exchange.line (withdrawalOrd ⟨4, by decide⟩)).val = 1631423 := by decide
  have hlo : (Exchange.line ((withdrawalOrd ⟨4, by decide⟩).1, 0)).val = 1631420 := by decide
  have hhi : (Exchange.line ((withdrawalOrd ⟨4, by decide⟩).1, 3)).val = 1631423 := by decide
  have hw : (fun k => Run.hint wProof ⟨4, by decide⟩ k) = row 1712492541 1213323489 1749245318 823285450 1229000871 := by
    funext k; fin_cases k
    · exact wHints_4.1
    · exact wHints_4.2.1
    · exact wHints_4.2.2.1
    · exact wHints_4.2.2.2.1
    · exact wHints_4.2.2.2.2
  rw [hw]
  refine verifyRow (withdrawalOrd ⟨4, by decide⟩) _ (by rw [hu]; exact wFact_hi_4)
    (by rw [hlo]; exact wFact_lo_4) (by rw [hhi]; exact wFact_hi_4) ?_
  intro k; fin_cases k <;> exact ⟨by decide, by decide⟩

private theorem wFact_lo_5 : V2.ZK.Honest.Trial.Domain.factored 1819052 = point 1950398110 653536194 := by
  have hp_0 : PowerAt 1 2 1268011823 := seed
  have hp_1 : PowerAt 3 26 1840308169 := oddAt hp_0 26 1840308169 (by decide)
  have hp_2 : PowerAt 6 1351 1206744320 := doubleAt hp_1 1351 1206744320 (by decide)
  have hp_3 : PowerAt 13 13623482 287907154 := oddAt hp_2 13623482 287907154 (by decide)
  have hp_4 : PowerAt 26 1680257403 1306646628 := doubleAt hp_3 1680257403 1306646628 (by decide)
  have hp_5 : PowerAt 53 229109997 409681538 := oddAt hp_4 229109997 409681538 (by decide)
  have hp_6 : PowerAt 107 1286380731 398286559 := oddAt hp_5 1286380731 398286559 (by decide)
  have hp_7 : PowerAt 214 1649714937 2053196164 := doubleAt hp_6 1649714937 2053196164 (by decide)
  have hp_8 : PowerAt 428 1605594036 1195313748 := doubleAt hp_7 1605594036 1195313748 (by decide)
  have hp_9 : PowerAt 856 1428851677 390729132 := doubleAt hp_8 1428851677 390729132 (by decide)
  have hp_10 : PowerAt 1712 1462802781 1948399774 := doubleAt hp_9 1462802781 1948399774 (by decide)
  have hp_11 : PowerAt 3424 541646190 100709305 := doubleAt hp_10 541646190 100709305 (by decide)
  have hp_12 : PowerAt 6849 76250128 442597666 := oddAt hp_11 76250128 442597666 (by decide)
  have hp_13 : PowerAt 13699 159094779 1692446134 := oddAt hp_12 159094779 1692446134 (by decide)
  have hp_14 : PowerAt 27399 1635834628 728915596 := oddAt hp_13 1635834628 728915596 (by decide)
  have hp_15 : PowerAt 54799 1587181205 665502081 := oddAt hp_14 1587181205 665502081 (by decide)
  have hp_16 : PowerAt 109598 674928275 1560196288 := doubleAt hp_15 674928275 1560196288 (by decide)
  have hp_17 : PowerAt 219197 1732798938 330633342 := oddAt hp_16 1732798938 330633342 (by decide)
  have hp_18 : PowerAt 438395 372190564 1810866220 := oddAt hp_17 372190564 1810866220 (by decide)
  have hp_19 : PowerAt 876790 1295593498 387353078 := doubleAt hp_18 1295593498 387353078 (by decide)
  have hp_20 : PowerAt 1753581 1265024026 772753172 := oddAt hp_19 1265024026 772753172 (by decide)
  have hp_21 : PowerAt 3507162 783405838 1572054804 := doubleAt hp_20 783405838 1572054804 (by decide)
  have hp_22 : PowerAt 7014324 1086961409 1662433313 := doubleAt hp_21 1086961409 1662433313 (by decide)
  have hp_23 : PowerAt 14028648 106874311 1234019604 := doubleAt hp_22 106874311 1234019604 (by decide)
  have hp_24 : PowerAt 28057296 1451365069 206151657 := doubleAt hp_23 1451365069 206151657 (by decide)
  have hp_25 : PowerAt 56114592 538544949 229033780 := doubleAt hp_24 538544949 229033780 (by decide)
  have hp_26 : PowerAt 112229184 137545560 845269497 := doubleAt hp_25 137545560 845269497 (by decide)
  have hp_27 : PowerAt 224458368 1950398110 653536194 := doubleAt hp_26 1950398110 653536194 (by decide)
  exact fibre 1819052 hp_27 (by decide)
private theorem wFact_hi_5 : V2.ZK.Honest.Trial.Domain.factored 1819055 = point 982626995 248472779 := by
  have hp_0 : PowerAt 1 2 1268011823 := seed
  have hp_1 : PowerAt 3 26 1840308169 := oddAt hp_0 26 1840308169 (by decide)
  have hp_2 : PowerAt 7 5042 1805511207 := oddAt hp_1 5042 1805511207 (by decide)
  have hp_3 : PowerAt 15 189750626 1346701334 := oddAt hp_2 189750626 1346701334 (by decide)
  have hp_4 : PowerAt 30 1662541195 209556625 := doubleAt hp_3 1662541195 209556625 (by decide)
  have hp_5 : PowerAt 61 1141618368 506862428 := oddAt hp_4 1141618368 506862428 (by decide)
  have hp_6 : PowerAt 122 910427772 437706403 := doubleAt hp_5 910427772 437706403 (by decide)
  have hp_7 : PowerAt 245 58842794 1641594984 := oddAt hp_6 58842794 1641594984 (by decide)
  have hp_8 : PowerAt 491 122141927 528602653 := oddAt hp_7 122141927 528602653 (by decide)
  have hp_9 : PowerAt 982 1809855132 1819706569 := doubleAt hp_8 1809855132 1819706569 (by decide)
  have hp_10 : PowerAt 1964 1003968700 417493903 := doubleAt hp_9 1003968700 417493903 (by decide)
  have hp_11 : PowerAt 3928 1560769618 1468172236 := doubleAt hp_10 1560769618 1468172236 (by decide)
  have hp_12 : PowerAt 7856 1374060404 2131475800 := doubleAt hp_11 1374060404 2131475800 (by decide)
  have hp_13 : PowerAt 15712 1083656674 1429557910 := doubleAt hp_12 1083656674 1429557910 (by decide)
  have hp_14 : PowerAt 31425 1065612455 157649724 := oddAt hp_13 1065612455 157649724 (by decide)
  have hp_15 : PowerAt 62851 907920826 878186458 := oddAt hp_14 907920826 878186458 (by decide)
  have hp_16 : PowerAt 125703 914412952 528264220 := oddAt hp_15 914412952 528264220 (by decide)
  have hp_17 : PowerAt 251407 2126944679 200873678 := oddAt hp_16 2126944679 200873678 (by decide)
  have hp_18 : PowerAt 502814 1480227628 43878663 := doubleAt hp_17 1480227628 43878663 (by decide)
  have hp_19 : PowerAt 1005629 1333374738 1954879980 := oddAt hp_18 1333374738 1954879980 (by decide)
  have hp_20 : PowerAt 2011259 603907918 2139814725 := oddAt hp_19 603907918 2139814725 (by decide)
  have hp_21 : PowerAt 4022518 1539996611 1288675840 := doubleAt hp_20 1539996611 1288675840 (by decide)
  have hp_22 : PowerAt 8045037 2133130695 1655444589 := oddAt hp_21 2133130695 1655444589 (by decide)
  have hp_23 : PowerAt 16090074 397198834 815117326 := doubleAt hp_22 397198834 815117326 (by decide)
  have hp_24 : PowerAt 32180148 759083575 1257171909 := doubleAt hp_23 759083575 1257171909 (by decide)
  have hp_25 : PowerAt 64360296 1768257449 485271690 := doubleAt hp_24 1768257449 485271690 (by decide)
  have hp_26 : PowerAt 128720592 941796515 363655749 := doubleAt hp_25 941796515 363655749 (by decide)
  have hp_27 : PowerAt 257441184 1890295927 488656435 := doubleAt hp_26 1890295927 488656435 (by decide)
  have hp_28 : PowerAt 514882368 225995906 1093736347 := doubleAt hp_27 225995906 1093736347 (by decide)
  have hp_29 : PowerAt 1029764736 982626995 248472779 := doubleAt hp_28 982626995 248472779 (by decide)
  exact fibre 1819055 hp_29 (by decide)
theorem wGeom_5 :
    fibrePt (withdrawalOrd ⟨5, by decide⟩) = ((982626995 : M), (248472779 : M)) ∧
    lineX (withdrawalOrd ⟨5, by decide⟩).1 = (1437919860 : M) ∧
    lineY (withdrawalOrd ⟨5, by decide⟩).1 = (1151349221 : M) ∧
    lineZ (withdrawalOrd ⟨5, by decide⟩).1 = (376903502 : M) ∧
    zNode (withdrawalOrd ⟨5, by decide⟩).1 = (824767783 : M) := by
  have hu : (Exchange.line (withdrawalOrd ⟨5, by decide⟩)).val = 1819055 := by decide
  have hlo : (Exchange.line ((withdrawalOrd ⟨5, by decide⟩).1, 0)).val = 1819052 := by decide
  have hhi : (Exchange.line ((withdrawalOrd ⟨5, by decide⟩).1, 3)).val = 1819055 := by decide
  have hpt : fibrePt (withdrawalOrd ⟨5, by decide⟩) = ((982626995 : M), (248472779 : M)) :=
    fibrePt_of_factored _ (by rw [hu]; exact wFact_hi_5)
  have hlx : lineX (withdrawalOrd ⟨5, by decide⟩).1 = (1437919860 : M) :=
    (lineX_of_factored _ (by rw [hlo]; exact wFact_lo_5)).trans (by decide)
  have hly : lineY (withdrawalOrd ⟨5, by decide⟩).1 = (1151349221 : M) :=
    (lineY_of_factored _ (by rw [hhi]; exact wFact_hi_5)).trans (by decide)
  have hlz : lineZ (withdrawalOrd ⟨5, by decide⟩).1 = (376903502 : M) :=
    (lineZ_of_lineX _ hlx).trans (by decide)
  have hzn : zNode (withdrawalOrd ⟨5, by decide⟩).1 = (824767783 : M) :=
    (zNode_of_lineZ _ hlz).trans (by decide)
  exact ⟨hpt, hlx, hly, hlz, hzn⟩

private theorem wGoodRow_5 :
    GoodRow (withdrawalOrd ⟨5, by decide⟩) (fun k => Run.hint wProof ⟨5, by decide⟩ k) := by
  have hu : (Exchange.line (withdrawalOrd ⟨5, by decide⟩)).val = 1819055 := by decide
  have hlo : (Exchange.line ((withdrawalOrd ⟨5, by decide⟩).1, 0)).val = 1819052 := by decide
  have hhi : (Exchange.line ((withdrawalOrd ⟨5, by decide⟩).1, 3)).val = 1819055 := by decide
  have hw : (fun k => Run.hint wProof ⟨5, by decide⟩ k) = row 167016044 1157279831 1730801253 2022338362 42599190 := by
    funext k; fin_cases k
    · exact wHints_5.1
    · exact wHints_5.2.1
    · exact wHints_5.2.2.1
    · exact wHints_5.2.2.2.1
    · exact wHints_5.2.2.2.2
  rw [hw]
  refine verifyRow (withdrawalOrd ⟨5, by decide⟩) _ (by rw [hu]; exact wFact_hi_5)
    (by rw [hlo]; exact wFact_lo_5) (by rw [hhi]; exact wFact_hi_5) ?_
  intro k; fin_cases k <;> exact ⟨by decide, by decide⟩

private theorem wFact_lo_6 : V2.ZK.Honest.Trial.Domain.factored 1651108 = point 1068532083 1125595044 := by
  have hp_0 : PowerAt 1 2 1268011823 := seed
  have hp_1 : PowerAt 2 7 777079998 := doubleAt hp_0 7 777079998 (by decide)
  have hp_2 : PowerAt 4 97 141701737 := doubleAt hp_1 97 141701737 (by decide)
  have hp_3 : PowerAt 9 70226 780854355 := oddAt hp_2 70226 780854355 (by decide)
  have hp_4 : PowerAt 18 1273447563 566016170 := doubleAt hp_3 1273447563 566016170 (by decide)
  have hp_5 : PowerAt 37 1116134331 706674503 := oddAt hp_4 1116134331 706674503 (by decide)
  have hp_6 : PowerAt 75 682717731 922798389 := oddAt hp_5 682717731 922798389 (by decide)
  have hp_7 : PowerAt 150 141696057 732771971 := doubleAt hp_6 141696057 732771971 (by decide)
  have hp_8 : PowerAt 300 1826511843 427717874 := doubleAt hp_7 1826511843 427717874 (by decide)
  have hp_9 : PowerAt 600 1183830334 1283287492 := doubleAt hp_8 1183830334 1283287492 (by decide)
  have hp_10 : PowerAt 1201 2085059009 455512461 := oddAt hp_9 2085059009 455512461 (by decide)
  have hp_11 : PowerAt 2403 510218295 1541613398 := oddAt hp_10 510218295 1541613398 (by decide)
  have hp_12 : PowerAt 4806 586432544 208033084 := doubleAt hp_11 586432544 208033084 (by decide)
  have hp_13 : PowerAt 9612 758591562 895024857 := doubleAt hp_12 758591562 895024857 (by decide)
  have hp_14 : PowerAt 19225 435649451 676742177 := oddAt hp_13 435649451 676742177 (by decide)
  have hp_15 : PowerAt 38450 368614926 1120036755 := doubleAt hp_14 368614926 1120036755 (by decide)
  have hp_16 : PowerAt 76900 1492483850 651683904 := doubleAt hp_15 1492483850 651683904 (by decide)
  have hp_17 : PowerAt 153801 1400066387 1590415414 := oddAt hp_16 1400066387 1590415414 (by decide)
  have hp_18 : PowerAt 307603 2093219830 1710439881 := oddAt hp_17 2093219830 1710439881 (by decide)
  have hp_19 : PowerAt 615206 1956239585 596028640 := doubleAt hp_18 1956239585 596028640 (by decide)
  have hp_20 : PowerAt 1230413 603637066 721132666 := oddAt hp_19 603637066 721132666 (by decide)
  have hp_21 : PowerAt 2460826 1700794663 716980086 := doubleAt hp_20 1700794663 716980086 (by decide)
  have hp_22 : PowerAt 4921652 1767910968 2113551341 := doubleAt hp_21 1767910968 2113551341 (by decide)
  have hp_23 : PowerAt 9843304 1915781298 909066326 := doubleAt hp_22 1915781298 909066326 (by decide)
  have hp_24 : PowerAt 19686608 1654777540 855159447 := doubleAt hp_23 1654777540 855159447 (by decide)
  have hp_25 : PowerAt 39373216 1562048616 2050264602 := doubleAt hp_24 1562048616 2050264602 (by decide)
  have hp_26 : PowerAt 78746432 1942340043 286634827 := doubleAt hp_25 1942340043 286634827 (by decide)
  have hp_27 : PowerAt 157492864 1068532083 1125595044 := doubleAt hp_26 1068532083 1125595044 (by decide)
  exact fibre 1651108 hp_27 (by decide)
private theorem wFact_hi_6 : V2.ZK.Honest.Trial.Domain.factored 1651111 = point 1528333158 594804024 := by
  have hp_0 : PowerAt 1 2 1268011823 := seed
  have hp_1 : PowerAt 3 26 1840308169 := oddAt hp_0 26 1840308169 (by decide)
  have hp_2 : PowerAt 7 5042 1805511207 := oddAt hp_1 5042 1805511207 (by decide)
  have hp_3 : PowerAt 14 50843527 408652122 := doubleAt hp_2 50843527 408652122 (by decide)
  have hp_4 : PowerAt 28 1465904841 1488825434 := doubleAt hp_3 1465904841 1488825434 (by decide)
  have hp_5 : PowerAt 57 1324336507 1510176907 := oddAt hp_4 1324336507 1510176907 (by decide)
  have hp_6 : PowerAt 114 1901921750 225130802 := doubleAt hp_5 1901921750 225130802 (by decide)
  have hp_7 : PowerAt 229 1000103727 1053059015 := oddAt hp_6 1000103727 1053059015 (by decide)
  have hp_8 : PowerAt 459 781696041 857406122 := oddAt hp_7 781696041 857406122 (by decide)
  have hp_9 : PowerAt 918 524288858 1888389253 := doubleAt hp_8 524288858 1888389253 (by decide)
  have hp_10 : PowerAt 1836 22592141 719370770 := doubleAt hp_9 22592141 719370770 (by decide)
  have hp_11 : PowerAt 3672 1170842664 1530270903 := doubleAt hp_10 1170842664 1530270903 (by decide)
  have hp_12 : PowerAt 7345 274443470 812672899 := oddAt hp_11 274443470 812672899 (by decide)
  have hp_13 : PowerAt 14691 495559607 1913401239 := oddAt hp_12 495559607 1913401239 (by decide)
  have hp_14 : PowerAt 29382 1052966401 1816600389 := doubleAt hp_13 1052966401 1816600389 (by decide)
  have hp_15 : PowerAt 58764 547362363 895350312 := doubleAt hp_14 547362363 895350312 (by decide)
  have hp_16 : PowerAt 117529 670581859 1102356382 := oddAt hp_15 670581859 1102356382 (by decide)
  have hp_17 : PowerAt 235058 287298300 1437095832 := doubleAt hp_16 287298300 1437095832 (by decide)
  have hp_18 : PowerAt 470116 40486920 1356669552 := doubleAt hp_17 40486920 1356669552 (by decide)
  have hp_19 : PowerAt 940233 33476287 1190894430 := oddAt hp_18 33476287 1190894430 (by decide)
  have hp_20 : PowerAt 1880467 1869342836 2082579614 := oddAt hp_19 1869342836 2082579614 (by decide)
  have hp_21 : PowerAt 3760934 974122339 1896559565 := doubleAt hp_20 974122339 1896559565 (by decide)
  have hp_22 : PowerAt 7521869 1630471558 641156581 := oddAt hp_21 1630471558 641156581 (by decide)
  have hp_23 : PowerAt 15043738 976727954 414578575 := doubleAt hp_22 976727954 414578575 (by decide)
  have hp_24 : PowerAt 30087476 1463745843 972048800 := doubleAt hp_23 1463745843 972048800 (by decide)
  have hp_25 : PowerAt 60174952 154349235 1069498325 := doubleAt hp_24 154349235 1069498325 (by decide)
  have hp_26 : PowerAt 120349904 1962946657 1382789058 := doubleAt hp_25 1962946657 1382789058 (by decide)
  have hp_27 : PowerAt 240699808 1009629797 1110510753 := doubleAt hp_26 1009629797 1110510753 (by decide)
  have hp_28 : PowerAt 481399616 117945819 669332005 := doubleAt hp_27 117945819 669332005 (by decide)
  have hp_29 : PowerAt 962799232 1528333158 594804024 := doubleAt hp_28 1528333158 594804024 (by decide)
  exact fibre 1651111 hp_29 (by decide)
private theorem wFact_u_6 : V2.ZK.Honest.Trial.Domain.factored 1651109 = point 1125595044 1078951564 := by
  have hp_0 : PowerAt 1 2 1268011823 := seed
  have hp_1 : PowerAt 2 7 777079998 := doubleAt hp_0 7 777079998 (by decide)
  have hp_2 : PowerAt 5 362 873982426 := oddAt hp_1 362 873982426 (by decide)
  have hp_3 : PowerAt 10 262087 1403084206 := doubleAt hp_2 262087 1403084206 (by decide)
  have hp_4 : PowerAt 20 2087721376 798589519 := doubleAt hp_3 2087721376 798589519 (by decide)
  have hp_5 : PowerAt 41 2015439815 1268983748 := oddAt hp_4 2015439815 1268983748 (by decide)
  have hp_6 : PowerAt 82 588340926 1971636517 := doubleAt hp_5 588340926 1971636517 (by decide)
  have hp_7 : PowerAt 165 1912338015 1472102703 := oddAt hp_6 1912338015 1472102703 (by decide)
  have hp_8 : PowerAt 331 32296809 2102726368 := oddAt hp_7 32296809 2102726368 (by decide)
  have hp_9 : PowerAt 662 1196737752 244942799 := doubleAt hp_8 1196737752 244942799 (by decide)
  have hp_10 : PowerAt 1324 2042065285 1026018915 := doubleAt hp_9 2042065285 1026018915 (by decide)
  have hp_11 : PowerAt 2648 1484067135 1265132893 := doubleAt hp_10 1484067135 1265132893 (by decide)
  have hp_12 : PowerAt 5297 1731797794 2068325541 := oddAt hp_11 1731797794 2068325541 (by decide)
  have hp_13 : PowerAt 10595 563926844 969796359 := oddAt hp_12 563926844 969796359 (by decide)
  have hp_14 : PowerAt 21190 231926385 1445970634 := doubleAt hp_13 231926385 1445970634 (by decide)
  have hp_15 : PowerAt 42380 1730802196 273218131 := doubleAt hp_14 1730802196 273218131 (by decide)
  have hp_16 : PowerAt 84761 1474520234 1409870645 := oddAt hp_15 1474520234 1409870645 (by decide)
  have hp_17 : PowerAt 169522 1792271204 754875888 := doubleAt hp_16 1792271204 754875888 (by decide)
  have hp_18 : PowerAt 339044 334863582 518290170 := doubleAt hp_17 334863582 518290170 (by decide)
  have hp_19 : PowerAt 678089 1323180525 1716845818 := oddAt hp_18 1323180525 1716845818 (by decide)
  have hp_20 : PowerAt 1356179 217470524 1474764934 := oddAt hp_19 217470524 1474764934 (by decide)
  have hp_21 : PowerAt 2712358 1935200412 562492351 := doubleAt hp_20 1935200412 562492351 (by decide)
  have hp_22 : PowerAt 5424717 2099901560 2001039197 := oddAt hp_21 2099901560 2001039197 (by decide)
  have hp_23 : PowerAt 10849434 1150414582 342719687 := doubleAt hp_22 1150414582 342719687 (by decide)
  have hp_24 : PowerAt 21698868 1290539348 2109651803 := doubleAt hp_23 1290539348 2109651803 (by decide)
  have hp_25 : PowerAt 43397736 76322567 1761040787 := doubleAt hp_24 76322567 1761040787 (by decide)
  have hp_26 : PowerAt 86795472 30755864 561011306 := doubleAt hp_25 30755864 561011306 (by decide)
  have hp_27 : PowerAt 173590944 1294595518 1142494968 := doubleAt hp_26 1294595518 1142494968 (by decide)
  have hp_28 : PowerAt 347181888 982222043 2025823567 := doubleAt hp_27 982222043 2025823567 (by decide)
  have hp_29 : PowerAt 694363776 1125595044 1078951564 := doubleAt hp_28 1125595044 1078951564 (by decide)
  exact fibre 1651109 hp_29 (by decide)
theorem wGeom_6 :
    fibrePt (withdrawalOrd ⟨6, by decide⟩) = ((1125595044 : M), (1078951564 : M)) ∧
    lineX (withdrawalOrd ⟨6, by decide⟩).1 = (1921751284 : M) ∧
    lineY (withdrawalOrd ⟨6, by decide⟩).1 = (1456265301 : M) ∧
    lineZ (withdrawalOrd ⟨6, by decide⟩).1 = (1438110339 : M) ∧
    zNode (withdrawalOrd ⟨6, by decide⟩).1 = (932754744 : M) := by
  have hu : (Exchange.line (withdrawalOrd ⟨6, by decide⟩)).val = 1651109 := by decide
  have hlo : (Exchange.line ((withdrawalOrd ⟨6, by decide⟩).1, 0)).val = 1651108 := by decide
  have hhi : (Exchange.line ((withdrawalOrd ⟨6, by decide⟩).1, 3)).val = 1651111 := by decide
  have hpt : fibrePt (withdrawalOrd ⟨6, by decide⟩) = ((1125595044 : M), (1078951564 : M)) :=
    fibrePt_of_factored _ (by rw [hu]; exact wFact_u_6)
  have hlx : lineX (withdrawalOrd ⟨6, by decide⟩).1 = (1921751284 : M) :=
    (lineX_of_factored _ (by rw [hlo]; exact wFact_lo_6)).trans (by decide)
  have hly : lineY (withdrawalOrd ⟨6, by decide⟩).1 = (1456265301 : M) :=
    (lineY_of_factored _ (by rw [hhi]; exact wFact_hi_6)).trans (by decide)
  have hlz : lineZ (withdrawalOrd ⟨6, by decide⟩).1 = (1438110339 : M) :=
    (lineZ_of_lineX _ hlx).trans (by decide)
  have hzn : zNode (withdrawalOrd ⟨6, by decide⟩).1 = (932754744 : M) :=
    (zNode_of_lineZ _ hlz).trans (by decide)
  exact ⟨hpt, hlx, hly, hlz, hzn⟩

private theorem wGoodRow_6 :
    GoodRow (withdrawalOrd ⟨6, by decide⟩) (fun k => Run.hint wProof ⟨6, by decide⟩ k) := by
  have hu : (Exchange.line (withdrawalOrd ⟨6, by decide⟩)).val = 1651109 := by decide
  have hlo : (Exchange.line ((withdrawalOrd ⟨6, by decide⟩).1, 0)).val = 1651108 := by decide
  have hhi : (Exchange.line ((withdrawalOrd ⟨6, by decide⟩).1, 3)).val = 1651111 := by decide
  have hw : (fun k => Run.hint wProof ⟨6, by decide⟩ k) = row 1005471253 772925694 845965418 1953614432 1360616816 := by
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

private theorem wFact_lo_7 : V2.ZK.Honest.Trial.Domain.factored 1483996 = point 1491300136 1089122177 := by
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
  have hp_10 : PowerAt 1892 1585159075 1178205878 := doubleAt hp_9 1585159075 1178205878 (by decide)
  have hp_11 : PowerAt 3785 288860590 1718409475 := oddAt hp_10 288860590 1718409475 (by decide)
  have hp_12 : PowerAt 7570 1863853844 861205713 := doubleAt hp_11 1863853844 861205713 (by decide)
  have hp_13 : PowerAt 15141 1318257406 1747836658 := oddAt hp_12 1318257406 1747836658 (by decide)
  have hp_14 : PowerAt 30282 1341231364 1951753770 := doubleAt hp_13 1341231364 1951753770 (by decide)
  have hp_15 : PowerAt 60565 134270225 8230913 := oddAt hp_14 134270225 8230913 (by decide)
  have hp_16 : PowerAt 121131 1690536766 147406881 := oddAt hp_15 1690536766 147406881 (by decide)
  have hp_17 : PowerAt 242262 1460022943 1429877372 := doubleAt hp_16 1460022943 1429877372 (by decide)
  have hp_18 : PowerAt 484525 912008409 516316224 := oddAt hp_17 912008409 516316224 (by decide)
  have hp_19 : PowerAt 969050 1219986105 1583223090 := doubleAt hp_18 1219986105 1583223090 (by decide)
  have hp_20 : PowerAt 1938101 1050244027 1366437835 := oddAt hp_19 1050244027 1366437835 (by decide)
  have hp_21 : PowerAt 3876202 2028590425 1477581600 := doubleAt hp_20 2028590425 1477581600 (by decide)
  have hp_22 : PowerAt 7752404 1611573320 1683871390 := doubleAt hp_21 1611573320 1683871390 (by decide)
  have hp_23 : PowerAt 15504808 1026106547 778295100 := doubleAt hp_22 1026106547 778295100 (by decide)
  have hp_24 : PowerAt 31009616 1671705273 699718045 := doubleAt hp_23 1671705273 699718045 (by decide)
  have hp_25 : PowerAt 62019232 1430992274 1819974148 := doubleAt hp_24 1430992274 1819974148 (by decide)
  have hp_26 : PowerAt 124038464 925871413 1988600727 := doubleAt hp_25 925871413 1988600727 (by decide)
  have hp_27 : PowerAt 248076928 1491300136 1089122177 := doubleAt hp_26 1491300136 1089122177 (by decide)
  exact fibre 1483996 hp_27 (by decide)
private theorem wFact_hi_7 : V2.ZK.Honest.Trial.Domain.factored 1483999 = point 539781127 1890248241 := by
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
  have hp_12 : PowerAt 8036 1215535976 2025119452 := doubleAt hp_11 1215535976 2025119452 (by decide)
  have hp_13 : PowerAt 16073 188345205 800034212 := oddAt hp_12 188345205 800034212 (by decide)
  have hp_14 : PowerAt 32146 55321676 401073162 := doubleAt hp_13 55321676 401073162 (by decide)
  have hp_15 : PowerAt 64293 2094050641 729989424 := oddAt hp_14 2094050641 729989424 (by decide)
  have hp_16 : PowerAt 128586 358117189 78927222 := doubleAt hp_15 358117189 78927222 (by decide)
  have hp_17 : PowerAt 257173 1882908952 1699093353 := oddAt hp_16 1882908952 1699093353 (by decide)
  have hp_18 : PowerAt 514347 1837613755 1795621840 := oddAt hp_17 1837613755 1795621840 (by decide)
  have hp_19 : PowerAt 1028694 573012091 1519504593 := doubleAt hp_18 573012091 1519504593 (by decide)
  have hp_20 : PowerAt 2057389 1819648926 26540208 := oddAt hp_19 1819648926 26540208 (by decide)
  have hp_21 : PowerAt 4114778 1170934649 2082563402 := doubleAt hp_20 1170934649 2082563402 (by decide)
  have hp_22 : PowerAt 8229557 343525370 887645123 := oddAt hp_21 343525370 887645123 (by decide)
  have hp_23 : PowerAt 16459114 1940014333 2017414838 := doubleAt hp_22 1940014333 2017414838 (by decide)
  have hp_24 : PowerAt 32918228 847480685 1250748170 := doubleAt hp_23 847480685 1250748170 (by decide)
  have hp_25 : PowerAt 65836456 306371259 784110893 := doubleAt hp_24 306371259 784110893 (by decide)
  have hp_26 : PowerAt 131672912 601090576 1109159911 := doubleAt hp_25 601090576 1109159911 (by decide)
  have hp_27 : PowerAt 263345824 751896495 99401116 := doubleAt hp_26 751896495 99401116 (by decide)
  have hp_28 : PowerAt 526691648 122955912 1223155572 := doubleAt hp_27 122955912 1223155572 (by decide)
  have hp_29 : PowerAt 1053383296 539781127 1890248241 := doubleAt hp_28 539781127 1890248241 (by decide)
  exact fibre 1483999 hp_29 (by decide)
private theorem wFact_u_7 : V2.ZK.Honest.Trial.Domain.factored 1483997 = point 1089122177 656183511 := by
  have hp_0 : PowerAt 1 2 1268011823 := seed
  have hp_1 : PowerAt 2 7 777079998 := doubleAt hp_0 7 777079998 (by decide)
  have hp_2 : PowerAt 5 362 873982426 := oddAt hp_1 362 873982426 (by decide)
  have hp_3 : PowerAt 11 978122 536515175 := oddAt hp_2 978122 536515175 (by decide)
  have hp_4 : PowerAt 23 691927567 1485906996 := oddAt hp_3 691927567 1485906996 (by decide)
  have hp_5 : PowerAt 46 1969372712 2106756523 := doubleAt hp_4 1969372712 2106756523 (by decide)
  have hp_6 : PowerAt 93 1406255700 949804171 := oddAt hp_5 1406255700 949804171 (by decide)
  have hp_7 : PowerAt 187 799610937 665210564 := oddAt hp_6 799610937 665210564 (by decide)
  have hp_8 : PowerAt 374 2056754104 1797437257 := doubleAt hp_7 2056754104 1797437257 (by decide)
  have hp_9 : PowerAt 748 1533866668 2042313092 := doubleAt hp_8 1533866668 2042313092 (by decide)
  have hp_10 : PowerAt 1497 1832211280 1703978983 := oddAt hp_9 1832211280 1703978983 (by decide)
  have hp_11 : PowerAt 2994 785629751 809351256 := doubleAt hp_10 785629751 809351256 (by decide)
  have hp_12 : PowerAt 5988 507900791 1783009327 := doubleAt hp_11 507900791 1783009327 (by decide)
  have hp_13 : PowerAt 11977 757020041 1701751241 := oddAt hp_12 757020041 1701751241 (by decide)
  have hp_14 : PowerAt 23954 2022701345 1928345846 := doubleAt hp_13 2022701345 1928345846 (by decide)
  have hp_15 : PowerAt 47909 1791868794 105160357 := oddAt hp_14 1791868794 105160357 (by decide)
  have hp_16 : PowerAt 95818 863153149 551106706 := doubleAt hp_15 863153149 551106706 (by decide)
  have hp_17 : PowerAt 191637 1253478910 1452688087 := oddAt hp_16 1253478910 1452688087 (by decide)
  have hp_18 : PowerAt 383275 1593223770 530971393 := oddAt hp_17 1593223770 530971393 (by decide)
  have hp_19 : PowerAt 766550 1771018847 49517464 := doubleAt hp_18 1771018847 49517464 (by decide)
  have hp_20 : PowerAt 1533101 1522110321 859881040 := oddAt hp_19 1522110321 859881040 (by decide)
  have hp_21 : PowerAt 3066202 738123058 739051590 := doubleAt hp_20 738123058 739051590 (by decide)
  have hp_22 : PowerAt 6132405 1506786052 207018079 := oddAt hp_21 1506786052 207018079 (by decide)
  have hp_23 : PowerAt 12264810 3543683 1271160526 := doubleAt hp_22 3543683 1271160526 (by decide)
  have hp_24 : PowerAt 24529620 557157312 662045294 := doubleAt hp_23 557157312 662045294 (by decide)
  have hp_25 : PowerAt 49059240 1691321577 1236071973 := doubleAt hp_24 1691321577 1236071973 (by decide)
  have hp_26 : PowerAt 98118480 443111515 1720802401 := doubleAt hp_25 443111515 1720802401 (by decide)
  have hp_27 : PowerAt 196236960 892315105 12598931 := doubleAt hp_26 892315105 12598931 (by decide)
  have hp_28 : PowerAt 392473920 677817783 2066825047 := doubleAt hp_27 677817783 2066825047 (by decide)
  have hp_29 : PowerAt 784947840 1089122177 656183511 := doubleAt hp_28 1089122177 656183511 (by decide)
  exact fibre 1483997 hp_29 (by decide)
theorem wGeom_7 :
    fibrePt (withdrawalOrd ⟨7, by decide⟩) = ((1089122177 : M), (656183511 : M)) ∧
    lineX (withdrawalOrd ⟨7, by decide⟩).1 = (500958823 : M) ∧
    lineY (withdrawalOrd ⟨7, by decide⟩).1 = (1770514231 : M) ∧
    lineZ (withdrawalOrd ⟨7, by decide⟩).1 = (1011897626 : M) ∧
    zNode (withdrawalOrd ⟨7, by decide⟩).1 = (837521837 : M) := by
  have hu : (Exchange.line (withdrawalOrd ⟨7, by decide⟩)).val = 1483997 := by decide
  have hlo : (Exchange.line ((withdrawalOrd ⟨7, by decide⟩).1, 0)).val = 1483996 := by decide
  have hhi : (Exchange.line ((withdrawalOrd ⟨7, by decide⟩).1, 3)).val = 1483999 := by decide
  have hpt : fibrePt (withdrawalOrd ⟨7, by decide⟩) = ((1089122177 : M), (656183511 : M)) :=
    fibrePt_of_factored _ (by rw [hu]; exact wFact_u_7)
  have hlx : lineX (withdrawalOrd ⟨7, by decide⟩).1 = (500958823 : M) :=
    (lineX_of_factored _ (by rw [hlo]; exact wFact_lo_7)).trans (by decide)
  have hly : lineY (withdrawalOrd ⟨7, by decide⟩).1 = (1770514231 : M) :=
    (lineY_of_factored _ (by rw [hhi]; exact wFact_hi_7)).trans (by decide)
  have hlz : lineZ (withdrawalOrd ⟨7, by decide⟩).1 = (1011897626 : M) :=
    (lineZ_of_lineX _ hlx).trans (by decide)
  have hzn : zNode (withdrawalOrd ⟨7, by decide⟩).1 = (837521837 : M) :=
    (zNode_of_lineZ _ hlz).trans (by decide)
  exact ⟨hpt, hlx, hly, hlz, hzn⟩

private theorem wGoodRow_7 :
    GoodRow (withdrawalOrd ⟨7, by decide⟩) (fun k => Run.hint wProof ⟨7, by decide⟩ k) := by
  have hu : (Exchange.line (withdrawalOrd ⟨7, by decide⟩)).val = 1483997 := by decide
  have hlo : (Exchange.line ((withdrawalOrd ⟨7, by decide⟩).1, 0)).val = 1483996 := by decide
  have hhi : (Exchange.line ((withdrawalOrd ⟨7, by decide⟩).1, 3)).val = 1483999 := by decide
  have hw : (fun k => Run.hint wProof ⟨7, by decide⟩ k) = row 1319255312 314787336 483006027 1077774242 800241735 := by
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

private theorem wFact_lo_8 : V2.ZK.Honest.Trial.Domain.factored 279184 = point 1770246508 2111694686 := by
  have hp_0 : PowerAt 1 2 1268011823 := seed
  have hp_1 : PowerAt 2 7 777079998 := doubleAt hp_0 7 777079998 (by decide)
  have hp_2 : PowerAt 4 97 141701737 := doubleAt hp_1 97 141701737 (by decide)
  have hp_3 : PowerAt 9 70226 780854355 := oddAt hp_2 70226 780854355 (by decide)
  have hp_4 : PowerAt 18 1273447563 566016170 := doubleAt hp_3 1273447563 566016170 (by decide)
  have hp_5 : PowerAt 37 1116134331 706674503 := oddAt hp_4 1116134331 706674503 (by decide)
  have hp_6 : PowerAt 74 635582094 405349503 := doubleAt hp_5 635582094 405349503 (by decide)
  have hp_7 : PowerAt 148 1797069868 1569931230 := doubleAt hp_6 1797069868 1569931230 (by decide)
  have hp_8 : PowerAt 296 224965265 159335170 := doubleAt hp_7 224965265 159335170 (by decide)
  have hp_9 : PowerAt 592 462102546 1660293932 := doubleAt hp_8 462102546 1660293932 (by decide)
  have hp_10 : PowerAt 1185 1258326639 1872405013 := oddAt hp_9 1258326639 1872405013 (by decide)
  have hp_11 : PowerAt 2370 27065527 1335974286 := doubleAt hp_10 27065527 1335974286 (by decide)
  have hp_12 : PowerAt 4740 1292631706 1141862947 := doubleAt hp_11 1292631706 1141862947 (by decide)
  have hp_13 : PowerAt 9480 1638189097 939793623 := doubleAt hp_12 1638189097 939793623 (by decide)
  have hp_14 : PowerAt 18961 1939006396 923120155 := oddAt hp_13 1939006396 923120155 (by decide)
  have hp_15 : PowerAt 37922 985864110 912391801 := doubleAt hp_14 985864110 912391801 (by decide)
  have hp_16 : PowerAt 75844 276652583 993279948 := doubleAt hp_15 276652583 993279948 (by decide)
  have hp_17 : PowerAt 151688 1135569560 1732029683 := doubleAt hp_16 1135569560 1732029683 (by decide)
  have hp_18 : PowerAt 303377 1363113778 334381783 := oddAt hp_17 1363113778 334381783 (by decide)
  have hp_19 : PowerAt 606754 1935405101 1481985596 := doubleAt hp_18 1935405101 1481985596 (by decide)
  have hp_20 : PowerAt 1213508 1855175430 646852214 := doubleAt hp_19 1855175430 646852214 (by decide)
  have hp_21 : PowerAt 2427016 840478766 212594849 := doubleAt hp_20 840478766 212594849 (by decide)
  have hp_22 : PowerAt 4854032 452275541 79892790 := doubleAt hp_21 452275541 79892790 (by decide)
  have hp_23 : PowerAt 9708064 751623301 687073015 := doubleAt hp_22 751623301 687073015 (by decide)
  have hp_24 : PowerAt 19416128 1932917032 1622755835 := doubleAt hp_23 1932917032 1622755835 (by decide)
  have hp_25 : PowerAt 38832256 1770246508 2111694686 := doubleAt hp_24 1770246508 2111694686 (by decide)
  exact fibre 279184 hp_25 (by decide)
private theorem wFact_hi_8 : V2.ZK.Honest.Trial.Domain.factored 279187 = point 184095834 597301406 := by
  have hp_0 : PowerAt 1 2 1268011823 := seed
  have hp_1 : PowerAt 3 26 1840308169 := oddAt hp_0 26 1840308169 (by decide)
  have hp_2 : PowerAt 6 1351 1206744320 := doubleAt hp_1 1351 1206744320 (by decide)
  have hp_3 : PowerAt 12 3650401 742976494 := doubleAt hp_2 3650401 742976494 (by decide)
  have hp_4 : PowerAt 25 1639521757 1306493026 := oddAt hp_3 1639521757 1306493026 (by decide)
  have hp_5 : PowerAt 50 1661131656 1602607662 := doubleAt hp_4 1661131656 1602607662 (by decide)
  have hp_6 : PowerAt 100 1307625421 302110264 := doubleAt hp_5 1307625421 302110264 (by decide)
  have hp_7 : PowerAt 201 1520147888 325985670 := oddAt hp_6 1520147888 325985670 (by decide)
  have hp_8 : PowerAt 402 684316640 356521895 := doubleAt hp_7 684316640 356521895 (by decide)
  have hp_9 : PowerAt 805 759664347 196922762 := oddAt hp_8 759664347 196922762 (by decide)
  have hp_10 : PowerAt 1610 913067927 400990792 := doubleAt hp_9 913067927 400990792 (by decide)
  have hp_11 : PowerAt 3220 378835901 1800334535 := doubleAt hp_10 378835901 1800334535 (by decide)
  have hp_12 : PowerAt 6440 1334620559 912942964 := doubleAt hp_11 1334620559 912942964 (by decide)
  have hp_13 : PowerAt 12880 1174316901 1886450437 := doubleAt hp_12 1174316901 1886450437 (by decide)
  have hp_14 : PowerAt 25761 645882434 219910696 := oddAt hp_13 645882434 219910696 (by decide)
  have hp_15 : PowerAt 51522 227374144 1236300349 := doubleAt hp_14 227374144 1236300349 (by decide)
  have hp_16 : PowerAt 103044 158519262 1485642825 := doubleAt hp_15 158519262 1485642825 (by decide)
  have hp_17 : PowerAt 206088 1315348852 680644492 := doubleAt hp_16 1315348852 680644492 (by decide)
  have hp_18 : PowerAt 412177 1798693985 895717781 := oddAt hp_17 1798693985 895717781 (by decide)
  have hp_19 : PowerAt 824354 392575624 2145855303 := doubleAt hp_18 392575624 2145855303 (by decide)
  have hp_20 : PowerAt 1648708 1276243419 1623017197 := doubleAt hp_19 1276243419 1623017197 (by decide)
  have hp_21 : PowerAt 3297416 1385499807 262146439 := doubleAt hp_20 1385499807 262146439 (by decide)
  have hp_22 : PowerAt 6594833 1249846775 2042095435 := oddAt hp_21 1249846775 2042095435 (by decide)
  have hp_23 : PowerAt 13189666 1344122119 1876194636 := doubleAt hp_22 1344122119 1876194636 (by decide)
  have hp_24 : PowerAt 26379332 1968908981 1667010403 := doubleAt hp_23 1968908981 1667010403 (by decide)
  have hp_25 : PowerAt 52758664 47029750 75759114 := doubleAt hp_24 47029750 75759114 (by decide)
  have hp_26 : PowerAt 105517328 1795604287 393945367 := doubleAt hp_25 1795604287 393945367 (by decide)
  have hp_27 : PowerAt 211034656 312521523 944959578 := doubleAt hp_26 312521523 944959578 (by decide)
  have hp_28 : PowerAt 422069312 1473032351 370040963 := doubleAt hp_27 1473032351 370040963 (by decide)
  have hp_29 : PowerAt 844138624 184095834 597301406 := doubleAt hp_28 184095834 597301406 (by decide)
  exact fibre 279187 hp_29 (by decide)
private theorem wFact_u_8 : V2.ZK.Honest.Trial.Domain.factored 279186 = point 1550182241 184095834 := by
  have hp_0 : PowerAt 1 2 1268011823 := seed
  have hp_1 : PowerAt 2 7 777079998 := doubleAt hp_0 7 777079998 (by decide)
  have hp_2 : PowerAt 4 97 141701737 := doubleAt hp_1 97 141701737 (by decide)
  have hp_3 : PowerAt 9 70226 780854355 := oddAt hp_2 70226 780854355 (by decide)
  have hp_4 : PowerAt 18 1273447563 566016170 := doubleAt hp_3 1273447563 566016170 (by decide)
  have hp_5 : PowerAt 36 1215140682 1809443407 := doubleAt hp_4 1215140682 1809443407 (by decide)
  have hp_6 : PowerAt 73 1859610645 698599623 := oddAt hp_5 1859610645 698599623 (by decide)
  have hp_7 : PowerAt 146 1394961978 1918912426 := doubleAt hp_6 1394961978 1918912426 (by decide)
  have hp_8 : PowerAt 293 544209909 805215206 := oddAt hp_7 544209909 805215206 (by decide)
  have hp_9 : PowerAt 586 2102489303 1825747639 := doubleAt hp_8 2102489303 1825747639 (by decide)
  have hp_10 : PowerAt 1172 351809933 1227640569 := doubleAt hp_9 351809933 1227640569 (by decide)
  have hp_11 : PowerAt 2344 745369801 326364497 := doubleAt hp_10 745369801 326364497 (by decide)
  have hp_12 : PowerAt 4688 1217147354 2016182289 := doubleAt hp_11 1217147354 2016182289 (by decide)
  have hp_13 : PowerAt 9377 2140616752 358195646 := oddAt hp_12 2140616752 358195646 (by decide)
  have hp_14 : PowerAt 18754 1749524044 890508909 := doubleAt hp_13 1749524044 890508909 (by decide)
  have hp_15 : PowerAt 37508 167567292 646833851 := doubleAt hp_14 167567292 646833851 (by decide)
  have hp_16 : PowerAt 75016 1826695728 1150351006 := doubleAt hp_15 1826695728 1150351006 (by decide)
  have hp_17 : PowerAt 150033 803345262 455814829 := oddAt hp_16 803345262 455814829 (by decide)
  have hp_18 : PowerAt 300066 188101034 1171356079 := doubleAt hp_17 188101034 1171356079 (by decide)
  have hp_19 : PowerAt 600132 883677373 1457109570 := doubleAt hp_18 883677373 1457109570 (by decide)
  have hp_20 : PowerAt 1200264 1129579697 326271143 := doubleAt hp_19 1129579697 326271143 (by decide)
  have hp_21 : PowerAt 2400529 1334120825 791972264 := oddAt hp_20 1334120825 791972264 (by decide)
  have hp_22 : PowerAt 4801058 279195185 220819661 := doubleAt hp_21 279195185 220819661 (by decide)
  have hp_23 : PowerAt 9602116 848234246 410712670 := doubleAt hp_22 848234246 410712670 (by decide)
  have hp_24 : PowerAt 19204232 163275492 1607444856 := doubleAt hp_23 163275492 1607444856 (by decide)
  have hp_25 : PowerAt 38408464 1343327893 998733923 := doubleAt hp_24 1343327893 998733923 (by decide)
  have hp_26 : PowerAt 76816928 580071095 1021289045 := doubleAt hp_25 580071095 1021289045 (by decide)
  have hp_27 : PowerAt 153633856 672022974 143748571 := doubleAt hp_26 672022974 143748571 (by decide)
  have hp_28 : PowerAt 307267712 1550182241 184095834 := doubleAt hp_27 1550182241 184095834 (by decide)
  exact fibre 279186 hp_28 (by decide)
theorem wGeom_8 :
    fibrePt (withdrawalOrd ⟨8, by decide⟩) = ((1550182241 : M), (184095834 : M)) ∧
    lineX (withdrawalOrd ⟨8, by decide⟩).1 = (1571332554 : M) ∧
    lineY (withdrawalOrd ⟨8, by decide⟩).1 = (1128660741 : M) ∧
    lineZ (withdrawalOrd ⟨8, by decide⟩).1 = (265238862 : M) ∧
    zNode (withdrawalOrd ⟨8, by decide⟩).1 = (1037527386 : M) := by
  have hu : (Exchange.line (withdrawalOrd ⟨8, by decide⟩)).val = 279186 := by decide
  have hlo : (Exchange.line ((withdrawalOrd ⟨8, by decide⟩).1, 0)).val = 279184 := by decide
  have hhi : (Exchange.line ((withdrawalOrd ⟨8, by decide⟩).1, 3)).val = 279187 := by decide
  have hpt : fibrePt (withdrawalOrd ⟨8, by decide⟩) = ((1550182241 : M), (184095834 : M)) :=
    fibrePt_of_factored _ (by rw [hu]; exact wFact_u_8)
  have hlx : lineX (withdrawalOrd ⟨8, by decide⟩).1 = (1571332554 : M) :=
    (lineX_of_factored _ (by rw [hlo]; exact wFact_lo_8)).trans (by decide)
  have hly : lineY (withdrawalOrd ⟨8, by decide⟩).1 = (1128660741 : M) :=
    (lineY_of_factored _ (by rw [hhi]; exact wFact_hi_8)).trans (by decide)
  have hlz : lineZ (withdrawalOrd ⟨8, by decide⟩).1 = (265238862 : M) :=
    (lineZ_of_lineX _ hlx).trans (by decide)
  have hzn : zNode (withdrawalOrd ⟨8, by decide⟩).1 = (1037527386 : M) :=
    (zNode_of_lineZ _ hlz).trans (by decide)
  exact ⟨hpt, hlx, hly, hlz, hzn⟩

private theorem wGoodRow_8 :
    GoodRow (withdrawalOrd ⟨8, by decide⟩) (fun k => Run.hint wProof ⟨8, by decide⟩ k) := by
  have hu : (Exchange.line (withdrawalOrd ⟨8, by decide⟩)).val = 279186 := by decide
  have hlo : (Exchange.line ((withdrawalOrd ⟨8, by decide⟩).1, 0)).val = 279184 := by decide
  have hhi : (Exchange.line ((withdrawalOrd ⟨8, by decide⟩).1, 3)).val = 279187 := by decide
  have hw : (fun k => Run.hint wProof ⟨8, by decide⟩ k) = row 606365762 639234016 785220410 1344448314 1380369961 := by
    funext k; fin_cases k
    · exact wHints_8.1
    · exact wHints_8.2.1
    · exact wHints_8.2.2.1
    · exact wHints_8.2.2.2.1
    · exact wHints_8.2.2.2.2
  rw [hw]
  refine verifyRow (withdrawalOrd ⟨8, by decide⟩) _ (by rw [hu]; exact wFact_u_8)
    (by rw [hlo]; exact wFact_lo_8) (by rw [hhi]; exact wFact_hi_8) ?_
  intro k; fin_cases k <;> exact ⟨by decide, by decide⟩

private theorem wFact_lo_9 : V2.ZK.Honest.Trial.Domain.factored 659416 = point 1019104460 1805924990 := by
  have hp_0 : PowerAt 1 2 1268011823 := seed
  have hp_1 : PowerAt 3 26 1840308169 := oddAt hp_0 26 1840308169 (by decide)
  have hp_2 : PowerAt 6 1351 1206744320 := doubleAt hp_1 1351 1206744320 (by decide)
  have hp_3 : PowerAt 13 13623482 287907154 := oddAt hp_2 13623482 287907154 (by decide)
  have hp_4 : PowerAt 27 786540561 1772609839 := oddAt hp_3 786540561 1772609839 (by decide)
  have hp_5 : PowerAt 55 1031310599 2131224704 := oddAt hp_4 1031310599 2131224704 (by decide)
  have hp_6 : PowerAt 111 458549166 1350497021 := oddAt hp_5 458549166 1350497021 (by decide)
  have hp_7 : PowerAt 223 1093183766 2113724405 := oddAt hp_6 1093183766 2113724405 (by decide)
  have hp_8 : PowerAt 447 1033877661 1923666072 := oddAt hp_7 1033877661 1923666072 (by decide)
  have hp_9 : PowerAt 894 262547224 1243703142 := doubleAt hp_8 262547224 1243703142 (by decide)
  have hp_10 : PowerAt 1788 369374765 841793352 := doubleAt hp_9 369374765 841793352 (by decide)
  have hp_11 : PowerAt 3576 2035346774 1878019669 := doubleAt hp_10 2035346774 1878019669 (by decide)
  have hp_12 : PowerAt 7152 1636243850 1238229684 := doubleAt hp_11 1636243850 1238229684 (by decide)
  have hp_13 : PowerAt 14304 550444898 982477159 := doubleAt hp_12 550444898 982477159 (by decide)
  have hp_14 : PowerAt 28609 2062075416 1638525647 := oddAt hp_13 2062075416 1638525647 (by decide)
  have hp_15 : PowerAt 57218 1973225050 1171478697 := doubleAt hp_14 1973225050 1171478697 (by decide)
  have hp_16 : PowerAt 114437 2007989726 1463043648 := oddAt hp_15 2007989726 1463043648 (by decide)
  have hp_17 : PowerAt 228874 1319081551 2044241936 := doubleAt hp_16 1319081551 2044241936 (by decide)
  have hp_18 : PowerAt 457748 1163650322 842685216 := doubleAt hp_17 1163650322 842685216 (by decide)
  have hp_19 : PowerAt 915497 1005485405 855652957 := oddAt hp_18 1005485405 855652957 (by decide)
  have hp_20 : PowerAt 1830994 549394282 1507294239 := doubleAt hp_19 549394282 1507294239 (by decide)
  have hp_21 : PowerAt 3661988 1969340864 1123703216 := doubleAt hp_20 1969340864 1123703216 (by decide)
  have hp_22 : PowerAt 7323976 596648376 1157227050 := doubleAt hp_21 596648376 1157227050 (by decide)
  have hp_23 : PowerAt 14647952 447009272 622325411 := doubleAt hp_22 447009272 622325411 (by decide)
  have hp_24 : PowerAt 29295904 788878223 1582154183 := doubleAt hp_23 788878223 1582154183 (by decide)
  have hp_25 : PowerAt 58591808 1682171628 798259667 := doubleAt hp_24 1682171628 798259667 (by decide)
  have hp_26 : PowerAt 117183616 1019104460 1805924990 := doubleAt hp_25 1019104460 1805924990 (by decide)
  exact fibre 659416 hp_26 (by decide)
private theorem wFact_hi_9 : V2.ZK.Honest.Trial.Domain.factored 659419 = point 1993944805 1012553629 := by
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
  have hp_13 : PowerAt 14076 1894270112 1558515866 := doubleAt hp_12 1894270112 1558515866 (by decide)
  have hp_14 : PowerAt 28152 804979490 1244172166 := doubleAt hp_13 804979490 1244172166 (by decide)
  have hp_15 : PowerAt 56304 1701062173 41936819 := doubleAt hp_14 1701062173 41936819 (by decide)
  have hp_16 : PowerAt 112608 2101998484 1334928779 := doubleAt hp_15 2101998484 1334928779 (by decide)
  have hp_17 : PowerAt 225217 909472649 271875277 := oddAt hp_16 909472649 271875277 (by decide)
  have hp_18 : PowerAt 450434 1537678908 921277295 := doubleAt hp_17 1537678908 921277295 (by decide)
  have hp_19 : PowerAt 900869 1040886879 83074201 := oddAt hp_18 1040886879 83074201 (by decide)
  have hp_20 : PowerAt 1801738 454837825 1677501608 := doubleAt hp_19 454837825 1677501608 (by decide)
  have hp_21 : PowerAt 3603476 1518018757 259145489 := doubleAt hp_20 1518018757 259145489 (by decide)
  have hp_22 : PowerAt 7206953 427595575 306342099 := oddAt hp_21 427595575 306342099 (by decide)
  have hp_23 : PowerAt 14413906 861545551 2044686699 := doubleAt hp_22 861545551 2044686699 (by decide)
  have hp_24 : PowerAt 28827812 915982741 1389612487 := doubleAt hp_23 915982741 1389612487 (by decide)
  have hp_25 : PowerAt 57655624 1709826652 447248689 := doubleAt hp_24 1709826652 447248689 (by decide)
  have hp_26 : PowerAt 115311248 2038868809 246868508 := doubleAt hp_25 2038868809 246868508 (by decide)
  have hp_27 : PowerAt 230622496 1892649133 1783870704 := doubleAt hp_26 1892649133 1783870704 (by decide)
  have hp_28 : PowerAt 461244992 676694313 2095895251 := doubleAt hp_27 676694313 2095895251 (by decide)
  have hp_29 : PowerAt 922489984 1993944805 1012553629 := doubleAt hp_28 1993944805 1012553629 (by decide)
  exact fibre 659419 hp_29 (by decide)
theorem wGeom_9 :
    fibrePt (withdrawalOrd ⟨9, by decide⟩) = ((1993944805 : M), (1012553629 : M)) ∧
    lineX (withdrawalOrd ⟨9, by decide⟩).1 = (626690806 : M) ∧
    lineY (withdrawalOrd ⟨9, by decide⟩).1 = (643166113 : M) ∧
    lineZ (withdrawalOrd ⟨9, by decide⟩).1 = (1318680971 : M) ∧
    zNode (withdrawalOrd ⟨9, by decide⟩).1 = (1279060798 : M) := by
  have hu : (Exchange.line (withdrawalOrd ⟨9, by decide⟩)).val = 659419 := by decide
  have hlo : (Exchange.line ((withdrawalOrd ⟨9, by decide⟩).1, 0)).val = 659416 := by decide
  have hhi : (Exchange.line ((withdrawalOrd ⟨9, by decide⟩).1, 3)).val = 659419 := by decide
  have hpt : fibrePt (withdrawalOrd ⟨9, by decide⟩) = ((1993944805 : M), (1012553629 : M)) :=
    fibrePt_of_factored _ (by rw [hu]; exact wFact_hi_9)
  have hlx : lineX (withdrawalOrd ⟨9, by decide⟩).1 = (626690806 : M) :=
    (lineX_of_factored _ (by rw [hlo]; exact wFact_lo_9)).trans (by decide)
  have hly : lineY (withdrawalOrd ⟨9, by decide⟩).1 = (643166113 : M) :=
    (lineY_of_factored _ (by rw [hhi]; exact wFact_hi_9)).trans (by decide)
  have hlz : lineZ (withdrawalOrd ⟨9, by decide⟩).1 = (1318680971 : M) :=
    (lineZ_of_lineX _ hlx).trans (by decide)
  have hzn : zNode (withdrawalOrd ⟨9, by decide⟩).1 = (1279060798 : M) :=
    (zNode_of_lineZ _ hlz).trans (by decide)
  exact ⟨hpt, hlx, hly, hlz, hzn⟩

private theorem wGoodRow_9 :
    GoodRow (withdrawalOrd ⟨9, by decide⟩) (fun k => Run.hint wProof ⟨9, by decide⟩ k) := by
  have hu : (Exchange.line (withdrawalOrd ⟨9, by decide⟩)).val = 659419 := by decide
  have hlo : (Exchange.line ((withdrawalOrd ⟨9, by decide⟩).1, 0)).val = 659416 := by decide
  have hhi : (Exchange.line ((withdrawalOrd ⟨9, by decide⟩).1, 3)).val = 659419 := by decide
  have hw : (fun k => Run.hint wProof ⟨9, by decide⟩ k) = row 439491018 1451186732 1800115738 663125906 321569037 := by
    funext k; fin_cases k
    · exact wHints_9.1
    · exact wHints_9.2.1
    · exact wHints_9.2.2.1
    · exact wHints_9.2.2.2.1
    · exact wHints_9.2.2.2.2
  rw [hw]
  refine verifyRow (withdrawalOrd ⟨9, by decide⟩) _ (by rw [hu]; exact wFact_hi_9)
    (by rw [hlo]; exact wFact_lo_9) (by rw [hhi]; exact wFact_hi_9) ?_
  intro k; fin_cases k <;> exact ⟨by decide, by decide⟩

private theorem wFact_lo_10 : V2.ZK.Honest.Trial.Domain.factored 510944 = point 843010873 403149910 := by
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
  have hp_13 : PowerAt 16031 260028591 840165115 := oddAt hp_12 260028591 840165115 (by decide)
  have hp_14 : PowerAt 32062 226290870 912864589 := doubleAt hp_13 226290870 912864589 (by decide)
  have hp_15 : PowerAt 64124 1362613961 1475171685 := doubleAt hp_14 1362613961 1475171685 (by decide)
  have hp_16 : PowerAt 128248 1211554822 1752173497 := doubleAt hp_15 1211554822 1752173497 (by decide)
  have hp_17 : PowerAt 256497 605281008 2088518936 := oddAt hp_16 605281008 2088518936 (by decide)
  have hp_18 : PowerAt 512994 168926838 1449849500 := doubleAt hp_17 168926838 1449849500 (by decide)
  have hp_19 : PowerAt 1025988 1293501221 610318360 := doubleAt hp_18 1293501221 610318360 (by decide)
  have hp_20 : PowerAt 2051976 1049467451 886341727 := doubleAt hp_19 1049467451 886341727 (by decide)
  have hp_21 : PowerAt 4103952 1760929616 615397281 := doubleAt hp_20 1760929616 615397281 (by decide)
  have hp_22 : PowerAt 8207904 85262507 1070118871 := doubleAt hp_21 85262507 1070118871 (by decide)
  have hp_23 : PowerAt 16415808 344208240 1249654301 := doubleAt hp_22 344208240 1249654301 (by decide)
  have hp_24 : PowerAt 32831616 843010873 403149910 := doubleAt hp_23 843010873 403149910 (by decide)
  exact fibre 510944 hp_24 (by decide)
private theorem wFact_hi_10 : V2.ZK.Honest.Trial.Domain.factored 510947 = point 546203080 205010361 := by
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
  have hp_12 : PowerAt 6394 1799765529 278819107 := doubleAt hp_11 1799765529 278819107 (by decide)
  have hp_13 : PowerAt 12788 155675038 985542504 := doubleAt hp_12 155675038 985542504 (by decide)
  have hp_14 : PowerAt 25577 1751145408 217436189 := oddAt hp_13 1751145408 217436189 (by decide)
  have hp_15 : PowerAt 51155 752817699 322334526 := oddAt hp_14 752817699 322334526 (by decide)
  have hp_16 : PowerAt 102311 50163324 1512404252 := oddAt hp_15 50163324 1512404252 (by decide)
  have hp_17 : PowerAt 204623 664041945 990453390 := oddAt hp_16 664041945 990453390 (by decide)
  have hp_18 : PowerAt 409247 260020275 263806974 := oddAt hp_17 260020275 263806974 (by decide)
  have hp_19 : PowerAt 818494 837681674 1806478066 := doubleAt hp_18 837681674 1806478066 (by decide)
  have hp_20 : PowerAt 1636988 1680619781 1847706451 := doubleAt hp_19 1680619781 1847706451 (by decide)
  have hp_21 : PowerAt 3273976 966837488 2134208965 := doubleAt hp_20 966837488 2134208965 (by decide)
  have hp_22 : PowerAt 6547953 567631077 1072648949 := oddAt hp_21 567631077 1072648949 (by decide)
  have hp_23 : PowerAt 13095906 326211788 1028197989 := doubleAt hp_22 326211788 1028197989 (by decide)
  have hp_24 : PowerAt 26191812 343802233 860838028 := doubleAt hp_23 343802233 860838028 (by decide)
  have hp_25 : PowerAt 52383624 1020006242 972070248 := doubleAt hp_24 1020006242 972070248 (by decide)
  have hp_26 : PowerAt 104767248 603613825 1668613140 := doubleAt hp_25 603613825 1668613140 (by decide)
  have hp_27 : PowerAt 209534496 12575311 1246220541 := doubleAt hp_26 12575311 1246220541 (by decide)
  have hp_28 : PowerAt 419068992 1944414222 2142659874 := doubleAt hp_27 1944414222 2142659874 (by decide)
  have hp_29 : PowerAt 838137984 546203080 205010361 := doubleAt hp_28 546203080 205010361 (by decide)
  exact fibre 510947 hp_29 (by decide)
private theorem wFact_u_10 : V2.ZK.Honest.Trial.Domain.factored 510946 = point 1942473286 546203080 := by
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
  have hp_11 : PowerAt 2298 1971785083 1979633247 := doubleAt hp_10 1971785083 1979633247 (by decide)
  have hp_12 : PowerAt 4596 615667833 447792359 := doubleAt hp_11 615667833 447792359 (by decide)
  have hp_13 : PowerAt 9193 41978510 965556629 := oddAt hp_12 41978510 965556629 (by decide)
  have hp_14 : PowerAt 18387 1647714559 243688410 := oddAt hp_13 1647714559 243688410 (by decide)
  have hp_15 : PowerAt 36775 959365239 155158645 := oddAt hp_14 959365239 155158645 (by decide)
  have hp_16 : PowerAt 73551 1368634436 562918872 := oddAt hp_15 1368634436 562918872 (by decide)
  have hp_17 : PowerAt 147103 13015875 794339678 := oddAt hp_16 13015875 794339678 (by decide)
  have hp_18 : PowerAt 294206 329174883 595290204 := doubleAt hp_17 329174883 595290204 (by decide)
  have hp_19 : PowerAt 588412 913200582 145239495 := doubleAt hp_18 913200582 145239495 (by decide)
  have hp_20 : PowerAt 1176824 1679104316 1693305116 := doubleAt hp_19 1679104316 1693305116 (by decide)
  have hp_21 : PowerAt 2353649 252403394 729938079 := oddAt hp_20 252403394 729938079 (by decide)
  have hp_22 : PowerAt 4707298 185035895 1836434946 := doubleAt hp_21 185035895 1836434946 (by decide)
  have hp_23 : PowerAt 9414596 785632454 898152008 := doubleAt hp_22 785632454 898152008 (by decide)
  have hp_24 : PowerAt 18829192 1453557136 869803110 := doubleAt hp_23 1453557136 869803110 (by decide)
  have hp_25 : PowerAt 37658384 728169152 286119512 := doubleAt hp_24 728169152 286119512 (by decide)
  have hp_26 : PowerAt 75316768 715531940 85336290 := doubleAt hp_25 715531940 85336290 (by decide)
  have hp_27 : PowerAt 150633536 24507439 1721299867 := doubleAt hp_26 24507439 1721299867 (by decide)
  have hp_28 : PowerAt 301267072 1942473286 546203080 := doubleAt hp_27 1942473286 546203080 (by decide)
  exact fibre 510946 hp_28 (by decide)
theorem wGeom_10 :
    fibrePt (withdrawalOrd ⟨10, by decide⟩) = ((1942473286 : M), (546203080 : M)) ∧
    lineX (withdrawalOrd ⟨10, by decide⟩).1 = (1370174994 : M) ∧
    lineY (withdrawalOrd ⟨10, by decide⟩).1 = (893287195 : M) ∧
    lineZ (withdrawalOrd ⟨10, by decide⟩).1 = (1059478890 : M) ∧
    zNode (withdrawalOrd ⟨10, by decide⟩).1 = (1366032047 : M) := by
  have hu : (Exchange.line (withdrawalOrd ⟨10, by decide⟩)).val = 510946 := by decide
  have hlo : (Exchange.line ((withdrawalOrd ⟨10, by decide⟩).1, 0)).val = 510944 := by decide
  have hhi : (Exchange.line ((withdrawalOrd ⟨10, by decide⟩).1, 3)).val = 510947 := by decide
  have hpt : fibrePt (withdrawalOrd ⟨10, by decide⟩) = ((1942473286 : M), (546203080 : M)) :=
    fibrePt_of_factored _ (by rw [hu]; exact wFact_u_10)
  have hlx : lineX (withdrawalOrd ⟨10, by decide⟩).1 = (1370174994 : M) :=
    (lineX_of_factored _ (by rw [hlo]; exact wFact_lo_10)).trans (by decide)
  have hly : lineY (withdrawalOrd ⟨10, by decide⟩).1 = (893287195 : M) :=
    (lineY_of_factored _ (by rw [hhi]; exact wFact_hi_10)).trans (by decide)
  have hlz : lineZ (withdrawalOrd ⟨10, by decide⟩).1 = (1059478890 : M) :=
    (lineZ_of_lineX _ hlx).trans (by decide)
  have hzn : zNode (withdrawalOrd ⟨10, by decide⟩).1 = (1366032047 : M) :=
    (zNode_of_lineZ _ hlz).trans (by decide)
  exact ⟨hpt, hlx, hly, hlz, hzn⟩

private theorem wGoodRow_10 :
    GoodRow (withdrawalOrd ⟨10, by decide⟩) (fun k => Run.hint wProof ⟨10, by decide⟩ k) := by
  have hu : (Exchange.line (withdrawalOrd ⟨10, by decide⟩)).val = 510946 := by decide
  have hlo : (Exchange.line ((withdrawalOrd ⟨10, by decide⟩).1, 0)).val = 510944 := by decide
  have hhi : (Exchange.line ((withdrawalOrd ⟨10, by decide⟩).1, 3)).val = 510947 := by decide
  have hw : (fun k => Run.hint wProof ⟨10, by decide⟩ k) = row 734726606 1669691820 1542466484 826323723 1993846985 := by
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

private theorem wFact_lo_11 : V2.ZK.Honest.Trial.Domain.factored 2013680 = point 633147144 699523615 := by
  have hp_0 : PowerAt 1 2 1268011823 := seed
  have hp_1 : PowerAt 3 26 1840308169 := oddAt hp_0 26 1840308169 (by decide)
  have hp_2 : PowerAt 7 5042 1805511207 := oddAt hp_1 5042 1805511207 (by decide)
  have hp_3 : PowerAt 15 189750626 1346701334 := oddAt hp_2 189750626 1346701334 (by decide)
  have hp_4 : PowerAt 31 1573085977 950501897 := oddAt hp_3 1573085977 950501897 (by decide)
  have hp_5 : PowerAt 62 440589667 369146577 := doubleAt hp_4 440589667 369146577 (by decide)
  have hp_6 : PowerAt 124 264684109 401121384 := doubleAt hp_5 264684109 401121384 (by decide)
  have hp_7 : PowerAt 249 1744129065 1490136674 := oddAt hp_6 1744129065 1490136674 (by decide)
  have hp_8 : PowerAt 499 1029352288 331275798 := oddAt hp_7 1029352288 331275798 (by decide)
  have hp_9 : PowerAt 999 1203080294 1613993339 := oddAt hp_8 1203080294 1613993339 (by decide)
  have hp_10 : PowerAt 1998 584074185 441566406 := doubleAt hp_9 584074185 441566406 (by decide)
  have hp_11 : PowerAt 3997 1567834588 1730968455 := oddAt hp_10 1567834588 1730968455 (by decide)
  have hp_12 : PowerAt 7994 833007896 320819107 := doubleAt hp_11 833007896 320819107 (by decide)
  have hp_13 : PowerAt 15989 1405216745 1914008442 := oddAt hp_12 1405216745 1914008442 (by decide)
  have hp_14 : PowerAt 31979 1537460695 1087332940 := oddAt hp_13 1537460695 1087332940 (by decide)
  have hp_15 : PowerAt 63959 291161510 1377749954 := oddAt hp_14 291161510 1377749954 (by decide)
  have hp_16 : PowerAt 127919 66376160 184866224 := oddAt hp_15 66376160 184866224 (by decide)
  have hp_17 : PowerAt 255838 2120066094 630043797 := doubleAt hp_16 2120066094 630043797 (by decide)
  have hp_18 : PowerAt 511677 1010852231 1566701932 := oddAt hp_17 1010852231 1566701932 (by decide)
  have hp_19 : PowerAt 1023354 436740610 1782755844 := doubleAt hp_18 436740610 1782755844 (by decide)
  have hp_20 : PowerAt 2046708 601861297 2076995886 := doubleAt hp_19 601861297 2076995886 (by decide)
  have hp_21 : PowerAt 4093416 30693212 1884473831 := doubleAt hp_20 30693212 1884473831 (by decide)
  have hp_22 : PowerAt 8186832 208450909 948573886 := doubleAt hp_21 208450909 948573886 (by decide)
  have hp_23 : PowerAt 16373664 5424186 1673994126 := doubleAt hp_22 5424186 1673994126 (by decide)
  have hp_24 : PowerAt 32747328 388113744 1443153252 := doubleAt hp_23 388113744 1443153252 (by decide)
  have hp_25 : PowerAt 65494656 633147144 699523615 := doubleAt hp_24 633147144 699523615 (by decide)
  exact fibre 2013680 hp_25 (by decide)
private theorem wFact_hi_11 : V2.ZK.Honest.Trial.Domain.factored 2013683 = point 1770750964 124530833 := by
  have hp_0 : PowerAt 1 2 1268011823 := seed
  have hp_1 : PowerAt 3 26 1840308169 := oddAt hp_0 26 1840308169 (by decide)
  have hp_2 : PowerAt 6 1351 1206744320 := doubleAt hp_1 1351 1206744320 (by decide)
  have hp_3 : PowerAt 12 3650401 742976494 := doubleAt hp_2 3650401 742976494 (by decide)
  have hp_4 : PowerAt 25 1639521757 1306493026 := oddAt hp_3 1639521757 1306493026 (by decide)
  have hp_5 : PowerAt 51 28745712 1456833181 := oddAt hp_4 28745712 1456833181 (by decide)
  have hp_6 : PowerAt 103 2138693243 755167780 := oddAt hp_5 2138693243 755167780 (by decide)
  have hp_7 : PowerAt 207 1646120199 674488163 := oddAt hp_6 1646120199 674488163 (by decide)
  have hp_8 : PowerAt 415 1495220671 199377078 := oddAt hp_7 1495220671 199377078 (by decide)
  have hp_9 : PowerAt 830 308549409 1763273565 := doubleAt hp_8 308549409 1763273565 (by decide)
  have hp_10 : PowerAt 1660 1963380235 1018423263 := doubleAt hp_9 1963380235 1018423263 (by decide)
  have hp_11 : PowerAt 3321 2126076700 903132614 := oddAt hp_10 2126076700 903132614 (by decide)
  have hp_12 : PowerAt 6643 1578383289 2145821671 := oddAt hp_11 1578383289 2145821671 (by decide)
  have hp_13 : PowerAt 13287 278833668 2015429970 := oddAt hp_12 278833668 2015429970 (by decide)
  have hp_14 : PowerAt 26574 537099898 209921161 := doubleAt hp_13 537099898 209921161 (by decide)
  have hp_15 : PowerAt 53149 762292367 1376397615 := oddAt hp_14 762292367 1376397615 (by decide)
  have hp_16 : PowerAt 106298 1648215960 1952971048 := doubleAt hp_15 1648215960 1952971048 (by decide)
  have hp_17 : PowerAt 212597 181139497 122143225 := oddAt hp_16 181139497 122143225 (by decide)
  have hp_18 : PowerAt 425195 2107203999 99217314 := oddAt hp_17 2107203999 99217314 (by decide)
  have hp_19 : PowerAt 850391 1951032549 2079215781 := oddAt hp_18 1951032549 2079215781 (by decide)
  have hp_20 : PowerAt 1700783 1356178212 197973126 := oddAt hp_19 1356178212 197973126 (by decide)
  have hp_21 : PowerAt 3401566 701930269 505534239 := doubleAt hp_20 701930269 505534239 (by decide)
  have hp_22 : PowerAt 6803133 1802144833 1306352785 := oddAt hp_21 1802144833 1306352785 (by decide)
  have hp_23 : PowerAt 13606266 1168066397 141250986 := doubleAt hp_22 1168066397 141250986 (by decide)
  have hp_24 : PowerAt 27212532 43150809 1134184849 := doubleAt hp_23 43150809 1134184849 (by decide)
  have hp_25 : PowerAt 54425064 1030191556 777105438 := doubleAt hp_24 1030191556 777105438 (by decide)
  have hp_26 : PowerAt 108850128 1982833545 1445382500 := doubleAt hp_25 1982833545 1445382500 (by decide)
  have hp_27 : PowerAt 217700256 1540050209 1539868920 := doubleAt hp_26 1540050209 1539868920 (by decide)
  have hp_28 : PowerAt 435400512 1120822693 1494036832 := doubleAt hp_27 1120822693 1494036832 (by decide)
  have hp_29 : PowerAt 870801024 1770750964 124530833 := doubleAt hp_28 1770750964 124530833 (by decide)
  exact fibre 2013683 hp_29 (by decide)
theorem wGeom_11 :
    fibrePt (withdrawalOrd ⟨11, by decide⟩) = ((1770750964 : M), (124530833 : M)) ∧
    lineX (withdrawalOrd ⟨11, by decide⟩).1 = (463775837 : M) ∧
    lineY (withdrawalOrd ⟨11, by decide⟩).1 = (470170171 : M) ∧
    lineZ (withdrawalOrd ⟨11, by decide⟩).1 = (330627392 : M) ∧
    zNode (withdrawalOrd ⟨11, by decide⟩).1 = (1869386682 : M) := by
  have hu : (Exchange.line (withdrawalOrd ⟨11, by decide⟩)).val = 2013683 := by decide
  have hlo : (Exchange.line ((withdrawalOrd ⟨11, by decide⟩).1, 0)).val = 2013680 := by decide
  have hhi : (Exchange.line ((withdrawalOrd ⟨11, by decide⟩).1, 3)).val = 2013683 := by decide
  have hpt : fibrePt (withdrawalOrd ⟨11, by decide⟩) = ((1770750964 : M), (124530833 : M)) :=
    fibrePt_of_factored _ (by rw [hu]; exact wFact_hi_11)
  have hlx : lineX (withdrawalOrd ⟨11, by decide⟩).1 = (463775837 : M) :=
    (lineX_of_factored _ (by rw [hlo]; exact wFact_lo_11)).trans (by decide)
  have hly : lineY (withdrawalOrd ⟨11, by decide⟩).1 = (470170171 : M) :=
    (lineY_of_factored _ (by rw [hhi]; exact wFact_hi_11)).trans (by decide)
  have hlz : lineZ (withdrawalOrd ⟨11, by decide⟩).1 = (330627392 : M) :=
    (lineZ_of_lineX _ hlx).trans (by decide)
  have hzn : zNode (withdrawalOrd ⟨11, by decide⟩).1 = (1869386682 : M) :=
    (zNode_of_lineZ _ hlz).trans (by decide)
  exact ⟨hpt, hlx, hly, hlz, hzn⟩

private theorem wGoodRow_11 :
    GoodRow (withdrawalOrd ⟨11, by decide⟩) (fun k => Run.hint wProof ⟨11, by decide⟩ k) := by
  have hu : (Exchange.line (withdrawalOrd ⟨11, by decide⟩)).val = 2013683 := by decide
  have hlo : (Exchange.line ((withdrawalOrd ⟨11, by decide⟩).1, 0)).val = 2013680 := by decide
  have hhi : (Exchange.line ((withdrawalOrd ⟨11, by decide⟩).1, 3)).val = 2013683 := by decide
  have hw : (fun k => Run.hint wProof ⟨11, by decide⟩ k) = row 1290553778 1666650772 427629014 2011849402 804149557 := by
    funext k; fin_cases k
    · exact wHints_11.1
    · exact wHints_11.2.1
    · exact wHints_11.2.2.1
    · exact wHints_11.2.2.2.1
    · exact wHints_11.2.2.2.2
  rw [hw]
  refine verifyRow (withdrawalOrd ⟨11, by decide⟩) _ (by rw [hu]; exact wFact_hi_11)
    (by rw [hlo]; exact wFact_lo_11) (by rw [hhi]; exact wFact_hi_11) ?_
  intro k; fin_cases k <;> exact ⟨by decide, by decide⟩

private theorem wFact_lo_12 : V2.ZK.Honest.Trial.Domain.factored 2027472 = point 1642437018 1606203857 := by
  have hp_0 : PowerAt 1 2 1268011823 := seed
  have hp_1 : PowerAt 2 7 777079998 := doubleAt hp_0 7 777079998 (by decide)
  have hp_2 : PowerAt 5 362 873982426 := oddAt hp_1 362 873982426 (by decide)
  have hp_3 : PowerAt 11 978122 536515175 := oddAt hp_2 978122 536515175 (by decide)
  have hp_4 : PowerAt 23 691927567 1485906996 := oddAt hp_3 691927567 1485906996 (by decide)
  have hp_5 : PowerAt 47 250390235 1321538300 := oddAt hp_4 250390235 1321538300 (by decide)
  have hp_6 : PowerAt 95 1583351983 982634748 := oddAt hp_5 1583351983 982634748 (by decide)
  have hp_7 : PowerAt 191 445895345 765526181 := oddAt hp_6 445895345 765526181 (by decide)
  have hp_8 : PowerAt 382 1013132639 304243825 := doubleAt hp_7 1013132639 304243825 (by decide)
  have hp_9 : PowerAt 765 433508949 1555058062 := oddAt hp_8 433508949 1555058062 (by decide)
  have hp_10 : PowerAt 1531 1630412468 1812007710 := oddAt hp_9 1630412468 1812007710 (by decide)
  have hp_11 : PowerAt 3063 1011304834 851618706 := oddAt hp_10 1011304834 851618706 (by decide)
  have hp_12 : PowerAt 6126 1328858434 1582993252 := doubleAt hp_11 1328858434 1582993252 (by decide)
  have hp_13 : PowerAt 12253 1213411309 1101516510 := oddAt hp_12 1213411309 1101516510 (by decide)
  have hp_14 : PowerAt 24507 797167307 1245503140 := oddAt hp_13 797167307 1245503140 (by decide)
  have hp_15 : PowerAt 49015 1257867275 439197957 := oddAt hp_14 1257867275 439197957 (by decide)
  have hp_16 : PowerAt 98031 16884532 597849664 := oddAt hp_15 16884532 597849664 (by decide)
  have hp_17 : PowerAt 196062 753570371 1235549505 := doubleAt hp_16 753570371 1235549505 (by decide)
  have hp_18 : PowerAt 392125 508688156 1157616779 := oddAt hp_17 508688156 1157616779 (by decide)
  have hp_19 : PowerAt 784250 1255888578 2025914939 := doubleAt hp_18 1255888578 2025914939 (by decide)
  have hp_20 : PowerAt 1568500 1110703710 741738534 := doubleAt hp_19 1110703710 741738534 (by decide)
  have hp_21 : PowerAt 3137000 1625340902 884541205 := doubleAt hp_20 1625340902 884541205 (by decide)
  have hp_22 : PowerAt 6274000 1266216479 23073983 := doubleAt hp_21 1266216479 23073983 (by decide)
  have hp_23 : PowerAt 12548000 1645978138 1518820310 := doubleAt hp_22 1645978138 1518820310 (by decide)
  have hp_24 : PowerAt 25096000 380010918 1973672574 := doubleAt hp_23 380010918 1973672574 (by decide)
  have hp_25 : PowerAt 50192000 1642437018 1606203857 := doubleAt hp_24 1642437018 1606203857 (by decide)
  exact fibre 2027472 hp_25 (by decide)
private theorem wFact_hi_12 : V2.ZK.Honest.Trial.Domain.factored 2027475 = point 270237143 1447673437 := by
  have hp_0 : PowerAt 1 2 1268011823 := seed
  have hp_1 : PowerAt 3 26 1840308169 := oddAt hp_0 26 1840308169 (by decide)
  have hp_2 : PowerAt 6 1351 1206744320 := doubleAt hp_1 1351 1206744320 (by decide)
  have hp_3 : PowerAt 12 3650401 742976494 := doubleAt hp_2 3650401 742976494 (by decide)
  have hp_4 : PowerAt 25 1639521757 1306493026 := oddAt hp_3 1639521757 1306493026 (by decide)
  have hp_5 : PowerAt 50 1661131656 1602607662 := doubleAt hp_4 1661131656 1602607662 (by decide)
  have hp_6 : PowerAt 101 1779769850 1133066291 := oddAt hp_5 1779769850 1133066291 (by decide)
  have hp_7 : PowerAt 203 1626325386 533448899 := oddAt hp_6 1626325386 533448899 (by decide)
  have hp_8 : PowerAt 407 715726346 1941423518 := oddAt hp_7 715726346 1941423518 (by decide)
  have hp_9 : PowerAt 815 202017856 1425522120 := oddAt hp_8 202017856 1425522120 (by decide)
  have hp_10 : PowerAt 1631 501471716 612308211 := oddAt hp_9 501471716 612308211 (by decide)
  have hp_11 : PowerAt 3263 1492721558 520955424 := oddAt hp_10 1492721558 520955424 (by decide)
  have hp_12 : PowerAt 6526 655636574 1745838183 := doubleAt hp_11 655636574 1745838183 (by decide)
  have hp_13 : PowerAt 13053 48595773 73525273 := oddAt hp_12 48595773 73525273 (by decide)
  have hp_14 : PowerAt 26107 2088104046 1114082662 := oddAt hp_13 2088104046 1114082662 (by decide)
  have hp_15 : PowerAt 52215 971078481 384757228 := oddAt hp_14 971078481 384757228 (by decide)
  have hp_16 : PowerAt 104430 1474993489 23654251 := doubleAt hp_15 1474993489 23654251 (by decide)
  have hp_17 : PowerAt 208861 2006726783 592715787 := oddAt hp_16 2006726783 592715787 (by decide)
  have hp_18 : PowerAt 417723 1912150947 1242733434 := oddAt hp_17 1912150947 1242733434 (by decide)
  have hp_19 : PowerAt 835447 649378498 1111255478 := oddAt hp_18 649378498 1111255478 (by decide)
  have hp_20 : PowerAt 1670895 1426494365 1704623613 := oddAt hp_19 1426494365 1704623613 (by decide)
  have hp_21 : PowerAt 3341790 1978193239 2097591930 := doubleAt hp_20 1978193239 2097591930 (by decide)
  have hp_22 : PowerAt 6683581 112121388 2018310103 := oddAt hp_21 112121388 2018310103 (by decide)
  have hp_23 : PowerAt 13367162 1320015078 295993594 := doubleAt hp_22 1320015078 295993594 (by decide)
  have hp_24 : PowerAt 26734324 277679198 1758083525 := doubleAt hp_23 277679198 1758083525 (by decide)
  have hp_25 : PowerAt 53468648 1150394896 1208509668 := doubleAt hp_24 1150394896 1208509668 (by decide)
  have hp_26 : PowerAt 106937296 1122452933 1479672094 := doubleAt hp_25 1122452933 1479672094 (by decide)
  have hp_27 : PowerAt 213874592 1728304851 166078965 := doubleAt hp_26 1728304851 166078965 (by decide)
  have hp_28 : PowerAt 427749184 876560260 1362872680 := doubleAt hp_27 876560260 1362872680 (by decide)
  have hp_29 : PowerAt 855498368 270237143 1447673437 := doubleAt hp_28 270237143 1447673437 (by decide)
  exact fibre 2027475 hp_29 (by decide)
theorem wGeom_12 :
    fibrePt (withdrawalOrd ⟨12, by decide⟩) = ((270237143 : M), (1447673437 : M)) ∧
    lineX (withdrawalOrd ⟨12, by decide⟩).1 = (1360663187 : M) ∧
    lineY (withdrawalOrd ⟨12, by decide⟩).1 = (1450778587 : M) ∧
    lineZ (withdrawalOrd ⟨12, by decide⟩).1 = (19925621 : M) ∧
    zNode (withdrawalOrd ⟨12, by decide⟩).1 = (748705620 : M) := by
  have hu : (Exchange.line (withdrawalOrd ⟨12, by decide⟩)).val = 2027475 := by decide
  have hlo : (Exchange.line ((withdrawalOrd ⟨12, by decide⟩).1, 0)).val = 2027472 := by decide
  have hhi : (Exchange.line ((withdrawalOrd ⟨12, by decide⟩).1, 3)).val = 2027475 := by decide
  have hpt : fibrePt (withdrawalOrd ⟨12, by decide⟩) = ((270237143 : M), (1447673437 : M)) :=
    fibrePt_of_factored _ (by rw [hu]; exact wFact_hi_12)
  have hlx : lineX (withdrawalOrd ⟨12, by decide⟩).1 = (1360663187 : M) :=
    (lineX_of_factored _ (by rw [hlo]; exact wFact_lo_12)).trans (by decide)
  have hly : lineY (withdrawalOrd ⟨12, by decide⟩).1 = (1450778587 : M) :=
    (lineY_of_factored _ (by rw [hhi]; exact wFact_hi_12)).trans (by decide)
  have hlz : lineZ (withdrawalOrd ⟨12, by decide⟩).1 = (19925621 : M) :=
    (lineZ_of_lineX _ hlx).trans (by decide)
  have hzn : zNode (withdrawalOrd ⟨12, by decide⟩).1 = (748705620 : M) :=
    (zNode_of_lineZ _ hlz).trans (by decide)
  exact ⟨hpt, hlx, hly, hlz, hzn⟩

private theorem wGoodRow_12 :
    GoodRow (withdrawalOrd ⟨12, by decide⟩) (fun k => Run.hint wProof ⟨12, by decide⟩ k) := by
  have hu : (Exchange.line (withdrawalOrd ⟨12, by decide⟩)).val = 2027475 := by decide
  have hlo : (Exchange.line ((withdrawalOrd ⟨12, by decide⟩).1, 0)).val = 2027472 := by decide
  have hhi : (Exchange.line ((withdrawalOrd ⟨12, by decide⟩).1, 3)).val = 2027475 := by decide
  have hw : (fun k => Run.hint wProof ⟨12, by decide⟩ k) = row 1695218595 1274440753 577630740 2122270834 1599533493 := by
    funext k; fin_cases k
    · exact wHints_12.1
    · exact wHints_12.2.1
    · exact wHints_12.2.2.1
    · exact wHints_12.2.2.2.1
    · exact wHints_12.2.2.2.2
  rw [hw]
  refine verifyRow (withdrawalOrd ⟨12, by decide⟩) _ (by rw [hu]; exact wFact_hi_12)
    (by rw [hlo]; exact wFact_lo_12) (by rw [hhi]; exact wFact_hi_12) ?_
  intro k; fin_cases k <;> exact ⟨by decide, by decide⟩

private theorem wFact_lo_13 : V2.ZK.Honest.Trial.Domain.factored 1788604 = point 472786388 673527984 := by
  have hp_0 : PowerAt 1 2 1268011823 := seed
  have hp_1 : PowerAt 3 26 1840308169 := oddAt hp_0 26 1840308169 (by decide)
  have hp_2 : PowerAt 7 5042 1805511207 := oddAt hp_1 5042 1805511207 (by decide)
  have hp_3 : PowerAt 15 189750626 1346701334 := oddAt hp_2 189750626 1346701334 (by decide)
  have hp_4 : PowerAt 30 1662541195 209556625 := doubleAt hp_3 1662541195 209556625 (by decide)
  have hp_5 : PowerAt 61 1141618368 506862428 := oddAt hp_4 1141618368 506862428 (by decide)
  have hp_6 : PowerAt 122 910427772 437706403 := doubleAt hp_5 910427772 437706403 (by decide)
  have hp_7 : PowerAt 245 58842794 1641594984 := oddAt hp_6 58842794 1641594984 (by decide)
  have hp_8 : PowerAt 490 1244644911 1069588596 := doubleAt hp_7 1244644911 1069588596 (by decide)
  have hp_9 : PowerAt 981 365892213 611896306 := oddAt hp_8 365892213 611896306 (by decide)
  have hp_10 : PowerAt 1962 545510665 1692538711 := doubleAt hp_9 545510665 1692538711 (by decide)
  have hp_11 : PowerAt 3924 25221433 688342112 := doubleAt hp_10 25221433 688342112 (by decide)
  have hp_12 : PowerAt 7849 1969167552 530192122 := oddAt hp_11 1969167552 530192122 (by decide)
  have hp_13 : PowerAt 15698 179662456 1739182061 := doubleAt hp_12 179662456 1739182061 (by decide)
  have hp_14 : PowerAt 31397 997303101 767695965 := oddAt hp_13 997303101 767695965 (by decide)
  have hp_15 : PowerAt 62795 781367442 1660200546 := oddAt hp_14 781367442 1660200546 (by decide)
  have hp_16 : PowerAt 125590 689479733 1443191515 := doubleAt hp_15 689479733 1443191515 (by decide)
  have hp_17 : PowerAt 251181 1644370056 2064478571 := oddAt hp_16 1644370056 2064478571 (by decide)
  have hp_18 : PowerAt 502363 537421698 399943323 := oddAt hp_17 537421698 399943323 (by decide)
  have hp_19 : PowerAt 1004726 1409033379 632316956 := doubleAt hp_18 1409033379 632316956 (by decide)
  have hp_20 : PowerAt 2009453 796537400 1992182713 := oddAt hp_19 796537400 1992182713 (by decide)
  have hp_21 : PowerAt 4018906 296500113 994040953 := doubleAt hp_20 296500113 994040953 (by decide)
  have hp_22 : PowerAt 8037812 977903462 1928065127 := doubleAt hp_21 977903462 1928065127 (by decide)
  have hp_23 : PowerAt 16075624 1005420257 1477151049 := doubleAt hp_22 1005420257 1477151049 (by decide)
  have hp_24 : PowerAt 32151248 2065028800 1225165350 := doubleAt hp_23 2065028800 1225165350 (by decide)
  have hp_25 : PowerAt 64302496 1275271398 863255984 := doubleAt hp_24 1275271398 863255984 (by decide)
  have hp_26 : PowerAt 128604992 703019152 1873567480 := doubleAt hp_25 703019152 1873567480 (by decide)
  have hp_27 : PowerAt 257209984 472786388 673527984 := doubleAt hp_26 472786388 673527984 (by decide)
  exact fibre 1788604 hp_27 (by decide)
private theorem wFact_hi_13 : V2.ZK.Honest.Trial.Domain.factored 1788607 = point 158206967 1354611628 := by
  have hp_0 : PowerAt 1 2 1268011823 := seed
  have hp_1 : PowerAt 3 26 1840308169 := oddAt hp_0 26 1840308169 (by decide)
  have hp_2 : PowerAt 7 5042 1805511207 := oddAt hp_1 5042 1805511207 (by decide)
  have hp_3 : PowerAt 15 189750626 1346701334 := oddAt hp_2 189750626 1346701334 (by decide)
  have hp_4 : PowerAt 31 1573085977 950501897 := oddAt hp_3 1573085977 950501897 (by decide)
  have hp_5 : PowerAt 63 620740300 969723880 := oddAt hp_4 620740300 969723880 (by decide)
  have hp_6 : PowerAt 126 647666107 883025679 := doubleAt hp_5 647666107 883025679 (by decide)
  have hp_7 : PowerAt 253 1147263237 1829594721 := oddAt hp_6 1147263237 1829594721 (by decide)
  have hp_8 : PowerAt 506 1956083444 203253931 := doubleAt hp_7 1956083444 203253931 (by decide)
  have hp_9 : PowerAt 1013 2107067672 1586733404 := oddAt hp_8 2107067672 1586733404 (by decide)
  have hp_10 : PowerAt 2026 1770213206 1994360486 := doubleAt hp_9 1770213206 1994360486 (by decide)
  have hp_11 : PowerAt 4053 1749206551 767534795 := oddAt hp_10 1749206551 767534795 (by decide)
  have hp_12 : PowerAt 8106 69236120 1772431041 := doubleAt hp_11 69236120 1772431041 (by decide)
  have hp_13 : PowerAt 16212 944550824 681203276 := doubleAt hp_12 944550824 681203276 (by decide)
  have hp_14 : PowerAt 32425 1771794496 909150258 := oddAt hp_13 1771794496 909150258 (by decide)
  have hp_15 : PowerAt 64850 1806934486 1499927815 := doubleAt hp_14 1806934486 1499927815 (by decide)
  have hp_16 : PowerAt 129701 1652921160 1796015645 := oddAt hp_15 1652921160 1796015645 (by decide)
  have hp_17 : PowerAt 259403 1511246139 1404638368 := oddAt hp_16 1511246139 1404638368 (by decide)
  have hp_18 : PowerAt 518806 1889997637 1061742834 := doubleAt hp_17 1889997637 1061742834 (by decide)
  have hp_19 : PowerAt 1037613 819126564 422459456 := oddAt hp_18 819126564 422459456 (by decide)
  have hp_20 : PowerAt 2075227 303003774 1363146212 := oddAt hp_19 303003774 1363146212 (by decide)
  have hp_21 : PowerAt 4150454 604861323 1763798413 := doubleAt hp_20 604861323 1763798413 (by decide)
  have hp_22 : PowerAt 8300909 1364337389 182064144 := oddAt hp_21 1364337389 182064144 (by decide)
  have hp_23 : PowerAt 16601818 612626595 220681306 := doubleAt hp_22 612626595 220681306 (by decide)
  have hp_24 : PowerAt 33203636 383618633 702244868 := doubleAt hp_23 383618633 702244868 (by decide)
  have hp_25 : PowerAt 66407272 308900463 476189883 := doubleAt hp_24 308900463 476189883 (by decide)
  have hp_26 : PowerAt 132814544 1639323227 1293213608 := doubleAt hp_25 1639323227 1293213608 (by decide)
  have hp_27 : PowerAt 265629088 400392837 735498932 := doubleAt hp_26 400392837 735498932 (by decide)
  have hp_28 : PowerAt 531258176 222357163 1851174391 := doubleAt hp_27 222357163 1851174391 (by decide)
  have hp_29 : PowerAt 1062516352 158206967 1354611628 := doubleAt hp_28 158206967 1354611628 (by decide)
  exact fibre 1788607 hp_29 (by decide)
theorem wGeom_13 :
    fibrePt (withdrawalOrd ⟨13, by decide⟩) = ((472786388 : M), (673527984 : M)) ∧
    lineX (withdrawalOrd ⟨13, by decide⟩).1 = (133591423 : M) ∧
    lineY (withdrawalOrd ⟨13, by decide⟩).1 = (1326055735 : M) ∧
    lineZ (withdrawalOrd ⟨13, by decide⟩).1 = (164124622 : M) ∧
    zNode (withdrawalOrd ⟨13, by decide⟩).1 = (427433822 : M) := by
  have hu : (Exchange.line (withdrawalOrd ⟨13, by decide⟩)).val = 1788604 := by decide
  have hlo : (Exchange.line ((withdrawalOrd ⟨13, by decide⟩).1, 0)).val = 1788604 := by decide
  have hhi : (Exchange.line ((withdrawalOrd ⟨13, by decide⟩).1, 3)).val = 1788607 := by decide
  have hpt : fibrePt (withdrawalOrd ⟨13, by decide⟩) = ((472786388 : M), (673527984 : M)) :=
    fibrePt_of_factored _ (by rw [hu]; exact wFact_lo_13)
  have hlx : lineX (withdrawalOrd ⟨13, by decide⟩).1 = (133591423 : M) :=
    (lineX_of_factored _ (by rw [hlo]; exact wFact_lo_13)).trans (by decide)
  have hly : lineY (withdrawalOrd ⟨13, by decide⟩).1 = (1326055735 : M) :=
    (lineY_of_factored _ (by rw [hhi]; exact wFact_hi_13)).trans (by decide)
  have hlz : lineZ (withdrawalOrd ⟨13, by decide⟩).1 = (164124622 : M) :=
    (lineZ_of_lineX _ hlx).trans (by decide)
  have hzn : zNode (withdrawalOrd ⟨13, by decide⟩).1 = (427433822 : M) :=
    (zNode_of_lineZ _ hlz).trans (by decide)
  exact ⟨hpt, hlx, hly, hlz, hzn⟩

private theorem wGoodRow_13 :
    GoodRow (withdrawalOrd ⟨13, by decide⟩) (fun k => Run.hint wProof ⟨13, by decide⟩ k) := by
  have hu : (Exchange.line (withdrawalOrd ⟨13, by decide⟩)).val = 1788604 := by decide
  have hlo : (Exchange.line ((withdrawalOrd ⟨13, by decide⟩).1, 0)).val = 1788604 := by decide
  have hhi : (Exchange.line ((withdrawalOrd ⟨13, by decide⟩).1, 3)).val = 1788607 := by decide
  have hw : (fun k => Run.hint wProof ⟨13, by decide⟩ k) = row 857627450 413601420 1216135038 853361633 710909766 := by
    funext k; fin_cases k
    · exact wHints_13.1
    · exact wHints_13.2.1
    · exact wHints_13.2.2.1
    · exact wHints_13.2.2.2.1
    · exact wHints_13.2.2.2.2
  rw [hw]
  refine verifyRow (withdrawalOrd ⟨13, by decide⟩) _ (by rw [hu]; exact wFact_lo_13)
    (by rw [hlo]; exact wFact_lo_13) (by rw [hhi]; exact wFact_hi_13) ?_
  intro k; fin_cases k <;> exact ⟨by decide, by decide⟩

private theorem wFact_lo_14 : V2.ZK.Honest.Trial.Domain.factored 6700 = point 2070731852 472167391 := by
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
  have hp_11 : PowerAt 3350 1730961880 1382427323 := doubleAt hp_10 1730961880 1382427323 (by decide)
  have hp_12 : PowerAt 6700 1436403254 669475468 := doubleAt hp_11 1436403254 669475468 (by decide)
  have hp_13 : PowerAt 13400 435143226 1328009509 := doubleAt hp_12 435143226 1328009509 (by decide)
  have hp_14 : PowerAt 26800 701676597 338751328 := doubleAt hp_13 701676597 338751328 (by decide)
  have hp_15 : PowerAt 53600 838368506 1116336907 := doubleAt hp_14 838368506 1116336907 (by decide)
  have hp_16 : PowerAt 107200 1372228719 1747275789 := doubleAt hp_15 1372228719 1747275789 (by decide)
  have hp_17 : PowerAt 214400 1022518466 864450274 := doubleAt hp_16 1022518466 864450274 (by decide)
  have hp_18 : PowerAt 428800 1726634237 151384972 := doubleAt hp_17 1726634237 151384972 (by decide)
  have hp_19 : PowerAt 857600 2019830227 1202071853 := doubleAt hp_18 2019830227 1202071853 (by decide)
  have hp_20 : PowerAt 1715201 1626853679 1701025867 := oddAt hp_19 1626853679 1701025867 (by decide)
  have hp_21 : PowerAt 3430402 975880292 328490431 := doubleAt hp_20 975880292 328490431 (by decide)
  have hp_22 : PowerAt 6860804 933881699 956253798 := doubleAt hp_21 933881699 956253798 (by decide)
  have hp_23 : PowerAt 13721608 1746757968 1052456843 := doubleAt hp_22 1746757968 1052456843 (by decide)
  have hp_24 : PowerAt 27443216 944051656 874367793 := doubleAt hp_23 944051656 874367793 (by decide)
  have hp_25 : PowerAt 54886432 818809136 2015353398 := doubleAt hp_24 818809136 2015353398 (by decide)
  have hp_26 : PowerAt 109772864 945846034 332151726 := doubleAt hp_25 945846034 332151726 (by decide)
  have hp_27 : PowerAt 219545728 2070731852 472167391 := doubleAt hp_26 2070731852 472167391 (by decide)
  exact fibre 6700 hp_27 (by decide)
private theorem wFact_hi_14 : V2.ZK.Honest.Trial.Domain.factored 6703 = point 1808343223 938076270 := by
  have hp_0 : PowerAt 1 2 1268011823 := seed
  have hp_1 : PowerAt 3 26 1840308169 := oddAt hp_0 26 1840308169 (by decide)
  have hp_2 : PowerAt 7 5042 1805511207 := oddAt hp_1 5042 1805511207 (by decide)
  have hp_3 : PowerAt 15 189750626 1346701334 := oddAt hp_2 189750626 1346701334 (by decide)
  have hp_4 : PowerAt 30 1662541195 209556625 := doubleAt hp_3 1662541195 209556625 (by decide)
  have hp_5 : PowerAt 61 1141618368 506862428 := oddAt hp_4 1141618368 506862428 (by decide)
  have hp_6 : PowerAt 122 910427772 437706403 := doubleAt hp_5 910427772 437706403 (by decide)
  have hp_7 : PowerAt 244 840379230 2035177650 := doubleAt hp_6 840379230 2035177650 (by decide)
  have hp_8 : PowerAt 488 1001236781 1044516446 := doubleAt hp_7 1001236781 1044516446 (by decide)
  have hp_9 : PowerAt 977 889388889 212956326 := oddAt hp_8 889388889 212956326 (by decide)
  have hp_10 : PowerAt 1954 1477824752 1927371829 := doubleAt hp_9 1477824752 1927371829 (by decide)
  have hp_11 : PowerAt 3909 643000730 280253140 := oddAt hp_10 643000730 280253140 (by decide)
  have hp_12 : PowerAt 7819 61555459 70787825 := oddAt hp_11 61555459 70787825 (by decide)
  have hp_13 : PowerAt 15638 1397685411 1338958769 := doubleAt hp_12 1397685411 1338958769 (by decide)
  have hp_14 : PowerAt 31276 700178516 1601780191 := doubleAt hp_13 700178516 1601780191 (by decide)
  have hp_15 : PowerAt 62552 1775048208 81799238 := doubleAt hp_14 1775048208 81799238 (by decide)
  have hp_16 : PowerAt 125104 502596502 387740290 := doubleAt hp_15 502596502 387740290 (by decide)
  have hp_17 : PowerAt 250208 1079471366 1806342764 := doubleAt hp_16 1079471366 1806342764 (by decide)
  have hp_18 : PowerAt 500416 1370720704 891609807 := doubleAt hp_17 1370720704 891609807 (by decide)
  have hp_19 : PowerAt 1000832 1099598933 560433435 := doubleAt hp_18 1099598933 560433435 (by decide)
  have hp_20 : PowerAt 2001664 1212203372 369626028 := doubleAt hp_19 1212203372 369626028 (by decide)
  have hp_21 : PowerAt 4003328 1641676759 1732413666 := doubleAt hp_20 1641676759 1732413666 (by decide)
  have hp_22 : PowerAt 8006657 122636443 1899961839 := oddAt hp_21 122636443 1899961839 (by decide)
  have hp_23 : PowerAt 16013314 1029232074 1001775378 := doubleAt hp_22 1029232074 1001775378 (by decide)
  have hp_24 : PowerAt 32026628 497113503 1831559288 := doubleAt hp_23 497113503 1831559288 (by decide)
  have hp_25 : PowerAt 64053256 1282650496 2121279172 := doubleAt hp_24 1282650496 2121279172 (by decide)
  have hp_26 : PowerAt 128106512 1131943603 1357089338 := doubleAt hp_25 1131943603 1357089338 (by decide)
  have hp_27 : PowerAt 256213024 1053217581 26951973 := doubleAt hp_26 1053217581 26951973 (by decide)
  have hp_28 : PowerAt 512426048 87166630 818366908 := doubleAt hp_27 87166630 818366908 (by decide)
  have hp_29 : PowerAt 1024852096 1808343223 938076270 := doubleAt hp_28 1808343223 938076270 (by decide)
  exact fibre 6703 hp_29 (by decide)
private theorem wFact_u_14 : V2.ZK.Honest.Trial.Domain.factored 6701 = point 472167391 76751795 := by
  have hp_0 : PowerAt 1 2 1268011823 := seed
  have hp_1 : PowerAt 2 7 777079998 := doubleAt hp_0 7 777079998 (by decide)
  have hp_2 : PowerAt 5 362 873982426 := oddAt hp_1 362 873982426 (by decide)
  have hp_3 : PowerAt 11 978122 536515175 := oddAt hp_2 978122 536515175 (by decide)
  have hp_4 : PowerAt 22 37364290 2024302508 := doubleAt hp_3 37364290 2024302508 (by decide)
  have hp_5 : PowerAt 45 1184649672 663036851 := oddAt hp_4 1184649672 663036851 (by decide)
  have hp_6 : PowerAt 90 430426420 308360131 := doubleAt hp_5 430426420 308360131 (by decide)
  have hp_7 : PowerAt 180 440283696 1083008219 := doubleAt hp_6 440283696 1083008219 (by decide)
  have hp_8 : PowerAt 360 1022383927 1626835633 := doubleAt hp_7 1022383927 1626835633 (by decide)
  have hp_9 : PowerAt 721 1487479559 886199231 := oddAt hp_8 1487479559 886199231 (by decide)
  have hp_10 : PowerAt 1442 585413554 297900519 := doubleAt hp_9 585413554 297900519 (by decide)
  have hp_11 : PowerAt 2885 1300879170 1834054344 := oddAt hp_10 1300879170 1834054344 (by decide)
  have hp_12 : PowerAt 5771 1249139203 1799700795 := oddAt hp_11 1249139203 1799700795 (by decide)
  have hp_13 : PowerAt 11542 861543359 1807751987 := doubleAt hp_12 861543359 1807751987 (by decide)
  have hp_14 : PowerAt 23084 1741671447 381035172 := doubleAt hp_13 1741671447 381035172 (by decide)
  have hp_15 : PowerAt 46168 204525499 2113828540 := doubleAt hp_14 204525499 2113828540 (by decide)
  have hp_16 : PowerAt 92336 800217169 1413827767 := doubleAt hp_15 800217169 1413827767 (by decide)
  have hp_17 : PowerAt 184672 2109961715 400692524 := doubleAt hp_16 2109961715 400692524 (by decide)
  have hp_18 : PowerAt 369344 1614144259 1719987134 := doubleAt hp_17 1614144259 1719987134 (by decide)
  have hp_19 : PowerAt 738688 565869178 1476013513 := doubleAt hp_18 565869178 1476013513 (by decide)
  have hp_20 : PowerAt 1477376 1636266477 1451789985 := doubleAt hp_19 1636266477 1451789985 (by decide)
  have hp_21 : PowerAt 2954752 2113002189 980308573 := doubleAt hp_20 2113002189 980308573 (by decide)
  have hp_22 : PowerAt 5909505 1720830270 1413215299 := oddAt hp_21 1720830270 1413215299 (by decide)
  have hp_23 : PowerAt 11819010 557765524 293663859 := doubleAt hp_22 557765524 293663859 (by decide)
  have hp_24 : PowerAt 23638020 912237308 1725686733 := doubleAt hp_23 912237308 1725686733 (by decide)
  have hp_25 : PowerAt 47276040 197771794 851520549 := doubleAt hp_24 197771794 851520549 (by decide)
  have hp_26 : PowerAt 94552080 1089628486 1938128224 := doubleAt hp_25 1089628486 1938128224 (by decide)
  have hp_27 : PowerAt 189104160 690841344 747920552 := doubleAt hp_26 690841344 747920552 (by decide)
  have hp_28 : PowerAt 378208320 1499483180 1649269611 := doubleAt hp_27 1499483180 1649269611 (by decide)
  have hp_29 : PowerAt 756416640 472167391 76751795 := doubleAt hp_28 472167391 76751795 (by decide)
  exact fibre 6701 hp_29 (by decide)
theorem wGeom_14 :
    fibrePt (withdrawalOrd ⟨14, by decide⟩) = ((472167391 : M), (76751795 : M)) ∧
    lineX (withdrawalOrd ⟨14, by decide⟩).1 = (963417359 : M) ∧
    lineY (withdrawalOrd ⟨14, by decide⟩).1 = (1889501975 : M) ∧
    lineZ (withdrawalOrd ⟨14, by decide⟩).1 = (1181421436 : M) ∧
    zNode (withdrawalOrd ⟨14, by decide⟩).1 = (1386900758 : M) := by
  have hu : (Exchange.line (withdrawalOrd ⟨14, by decide⟩)).val = 6701 := by decide
  have hlo : (Exchange.line ((withdrawalOrd ⟨14, by decide⟩).1, 0)).val = 6700 := by decide
  have hhi : (Exchange.line ((withdrawalOrd ⟨14, by decide⟩).1, 3)).val = 6703 := by decide
  have hpt : fibrePt (withdrawalOrd ⟨14, by decide⟩) = ((472167391 : M), (76751795 : M)) :=
    fibrePt_of_factored _ (by rw [hu]; exact wFact_u_14)
  have hlx : lineX (withdrawalOrd ⟨14, by decide⟩).1 = (963417359 : M) :=
    (lineX_of_factored _ (by rw [hlo]; exact wFact_lo_14)).trans (by decide)
  have hly : lineY (withdrawalOrd ⟨14, by decide⟩).1 = (1889501975 : M) :=
    (lineY_of_factored _ (by rw [hhi]; exact wFact_hi_14)).trans (by decide)
  have hlz : lineZ (withdrawalOrd ⟨14, by decide⟩).1 = (1181421436 : M) :=
    (lineZ_of_lineX _ hlx).trans (by decide)
  have hzn : zNode (withdrawalOrd ⟨14, by decide⟩).1 = (1386900758 : M) :=
    (zNode_of_lineZ _ hlz).trans (by decide)
  exact ⟨hpt, hlx, hly, hlz, hzn⟩

private theorem wGoodRow_14 :
    GoodRow (withdrawalOrd ⟨14, by decide⟩) (fun k => Run.hint wProof ⟨14, by decide⟩ k) := by
  have hu : (Exchange.line (withdrawalOrd ⟨14, by decide⟩)).val = 6701 := by decide
  have hlo : (Exchange.line ((withdrawalOrd ⟨14, by decide⟩).1, 0)).val = 6700 := by decide
  have hhi : (Exchange.line ((withdrawalOrd ⟨14, by decide⟩).1, 3)).val = 6703 := by decide
  have hw : (fun k => Run.hint wProof ⟨14, by decide⟩ k) = row 1788804109 1567722705 1635467181 1662713266 1750896844 := by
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

private theorem wFact_lo_15 : V2.ZK.Honest.Trial.Domain.factored 718288 = point 106844758 541144526 := by
  have hp_0 : PowerAt 1 2 1268011823 := seed
  have hp_1 : PowerAt 2 7 777079998 := doubleAt hp_0 7 777079998 (by decide)
  have hp_2 : PowerAt 5 362 873982426 := oddAt hp_1 362 873982426 (by decide)
  have hp_3 : PowerAt 11 978122 536515175 := oddAt hp_2 978122 536515175 (by decide)
  have hp_4 : PowerAt 23 691927567 1485906996 := oddAt hp_3 691927567 1485906996 (by decide)
  have hp_5 : PowerAt 46 1969372712 2106756523 := doubleAt hp_4 1969372712 2106756523 (by decide)
  have hp_6 : PowerAt 93 1406255700 949804171 := oddAt hp_5 1406255700 949804171 (by decide)
  have hp_7 : PowerAt 186 522032805 1817076066 := doubleAt hp_6 522032805 1817076066 (by decide)
  have hp_8 : PowerAt 373 2054288897 415877199 := oddAt hp_7 2054288897 415877199 (by decide)
  have hp_9 : PowerAt 747 2014315487 1918654945 := oddAt hp_8 2014315487 1918654945 (by decide)
  have hp_10 : PowerAt 1495 377616238 13662925 := oddAt hp_9 377616238 13662925 (by decide)
  have hp_11 : PowerAt 2991 1130583783 316820062 := oddAt hp_10 1130583783 316820062 (by decide)
  have hp_12 : PowerAt 5982 1128833286 1794085677 := doubleAt hp_11 1128833286 1794085677 (by decide)
  have hp_13 : PowerAt 11965 1042408958 112462941 := oddAt hp_12 1042408958 112462941 (by decide)
  have hp_14 : PowerAt 23930 9080728 769844083 := doubleAt hp_13 9080728 769844083 (by decide)
  have hp_15 : PowerAt 47861 148760384 476951978 := oddAt hp_14 148760384 476951978 (by decide)
  have hp_16 : PowerAt 95722 738433843 2615621 := doubleAt hp_15 738433843 2615621 (by decide)
  have hp_17 : PowerAt 191444 819367403 337244701 := doubleAt hp_16 819367403 337244701 (by decide)
  have hp_18 : PowerAt 382889 1134135186 1498409068 := oddAt hp_17 1134135186 1498409068 (by decide)
  have hp_19 : PowerAt 765778 1208320686 1572137657 := doubleAt hp_18 1208320686 1572137657 (by decide)
  have hp_20 : PowerAt 1531556 1276035848 1157665029 := doubleAt hp_19 1276035848 1157665029 (by decide)
  have hp_21 : PowerAt 3063112 760050458 1401111788 := doubleAt hp_20 760050458 1401111788 (by decide)
  have hp_22 : PowerAt 6126224 1255802077 262890631 := doubleAt hp_21 1255802077 262890631 (by decide)
  have hp_23 : PowerAt 12252448 1887592321 1028609617 := doubleAt hp_22 1887592321 1028609617 (by decide)
  have hp_24 : PowerAt 24504896 1259558362 571529045 := doubleAt hp_23 1259558362 571529045 (by decide)
  have hp_25 : PowerAt 49009792 106844758 541144526 := doubleAt hp_24 106844758 541144526 (by decide)
  exact fibre 718288 hp_25 (by decide)
private theorem wFact_hi_15 : V2.ZK.Honest.Trial.Domain.factored 718291 = point 1908152802 1005443424 := by
  have hp_0 : PowerAt 1 2 1268011823 := seed
  have hp_1 : PowerAt 3 26 1840308169 := oddAt hp_0 26 1840308169 (by decide)
  have hp_2 : PowerAt 6 1351 1206744320 := doubleAt hp_1 1351 1206744320 (by decide)
  have hp_3 : PowerAt 12 3650401 742976494 := doubleAt hp_2 3650401 742976494 (by decide)
  have hp_4 : PowerAt 25 1639521757 1306493026 := oddAt hp_3 1639521757 1306493026 (by decide)
  have hp_5 : PowerAt 50 1661131656 1602607662 := doubleAt hp_4 1661131656 1602607662 (by decide)
  have hp_6 : PowerAt 101 1779769850 1133066291 := oddAt hp_5 1779769850 1133066291 (by decide)
  have hp_7 : PowerAt 203 1626325386 533448899 := oddAt hp_6 1626325386 533448899 (by decide)
  have hp_8 : PowerAt 407 715726346 1941423518 := oddAt hp_7 715726346 1941423518 (by decide)
  have hp_9 : PowerAt 814 98854679 745200030 := doubleAt hp_8 98854679 745200030 (by decide)
  have hp_10 : PowerAt 1629 2044493675 934890757 := oddAt hp_9 2044493675 934890757 (by decide)
  have hp_11 : PowerAt 3258 850355948 1946397109 := doubleAt hp_10 850355948 1946397109 (by decide)
  have hp_12 : PowerAt 6517 922971161 1199068099 := oddAt hp_11 922971161 1199068099 (by decide)
  have hp_13 : PowerAt 13035 1251408212 95126269 := oddAt hp_12 1251408212 95126269 (by decide)
  have hp_14 : PowerAt 26071 587663482 1272664296 := oddAt hp_13 587663482 1272664296 (by decide)
  have hp_15 : PowerAt 52143 1551319082 611297112 := oddAt hp_14 1551319082 611297112 (by decide)
  have hp_16 : PowerAt 104286 1406780531 1354976657 := doubleAt hp_15 1406780531 1354976657 (by decide)
  have hp_17 : PowerAt 208573 1798943204 1789016378 := oddAt hp_16 1798943204 1789016378 (by decide)
  have hp_18 : PowerAt 417146 1240417525 1855159261 := doubleAt hp_17 1240417525 1855159261 (by decide)
  have hp_19 : PowerAt 834293 137356605 1641661236 := oddAt hp_18 137356605 1641661236 (by decide)
  have hp_20 : PowerAt 1668586 342130232 849248662 := doubleAt hp_19 342130232 849248662 (by decide)
  have hp_21 : PowerAt 3337172 980796717 1782144413 := doubleAt hp_20 980796717 1782144413 (by decide)
  have hp_22 : PowerAt 6674345 782552751 182560419 := oddAt hp_21 782552751 182560419 (by decide)
  have hp_23 : PowerAt 13348690 1479198914 628513790 := doubleAt hp_22 1479198914 628513790 (by decide)
  have hp_24 : PowerAt 26697380 866462391 974395045 := doubleAt hp_23 866462391 974395045 (by decide)
  have hp_25 : PowerAt 53394760 733610997 1035364479 := doubleAt hp_24 733610997 1035364479 (by decide)
  have hp_26 : PowerAt 106789520 973562601 307030332 := doubleAt hp_25 973562601 307030332 (by decide)
  have hp_27 : PowerAt 213579040 2055722049 879906632 := doubleAt hp_26 2055722049 879906632 (by decide)
  have hp_28 : PowerAt 427158080 1806330496 397719745 := doubleAt hp_27 1806330496 397719745 (by decide)
  have hp_29 : PowerAt 854316160 1908152802 1005443424 := doubleAt hp_28 1908152802 1005443424 (by decide)
  exact fibre 718291 hp_29 (by decide)
theorem wGeom_15 :
    fibrePt (withdrawalOrd ⟨15, by decide⟩) = ((106844758 : M), (541144526 : M)) ∧
    lineX (withdrawalOrd ⟨15, by decide⟩).1 = (870884409 : M) ∧
    lineY (withdrawalOrd ⟨15, by decide⟩).1 = (1597651782 : M) ∧
    lineZ (withdrawalOrd ⟨15, by decide⟩).1 = (929840324 : M) ∧
    zNode (withdrawalOrd ⟨15, by decide⟩).1 = (1201122205 : M) := by
  have hu : (Exchange.line (withdrawalOrd ⟨15, by decide⟩)).val = 718288 := by decide
  have hlo : (Exchange.line ((withdrawalOrd ⟨15, by decide⟩).1, 0)).val = 718288 := by decide
  have hhi : (Exchange.line ((withdrawalOrd ⟨15, by decide⟩).1, 3)).val = 718291 := by decide
  have hpt : fibrePt (withdrawalOrd ⟨15, by decide⟩) = ((106844758 : M), (541144526 : M)) :=
    fibrePt_of_factored _ (by rw [hu]; exact wFact_lo_15)
  have hlx : lineX (withdrawalOrd ⟨15, by decide⟩).1 = (870884409 : M) :=
    (lineX_of_factored _ (by rw [hlo]; exact wFact_lo_15)).trans (by decide)
  have hly : lineY (withdrawalOrd ⟨15, by decide⟩).1 = (1597651782 : M) :=
    (lineY_of_factored _ (by rw [hhi]; exact wFact_hi_15)).trans (by decide)
  have hlz : lineZ (withdrawalOrd ⟨15, by decide⟩).1 = (929840324 : M) :=
    (lineZ_of_lineX _ hlx).trans (by decide)
  have hzn : zNode (withdrawalOrd ⟨15, by decide⟩).1 = (1201122205 : M) :=
    (zNode_of_lineZ _ hlz).trans (by decide)
  exact ⟨hpt, hlx, hly, hlz, hzn⟩

private theorem wGoodRow_15 :
    GoodRow (withdrawalOrd ⟨15, by decide⟩) (fun k => Run.hint wProof ⟨15, by decide⟩ k) := by
  have hu : (Exchange.line (withdrawalOrd ⟨15, by decide⟩)).val = 718288 := by decide
  have hlo : (Exchange.line ((withdrawalOrd ⟨15, by decide⟩).1, 0)).val = 718288 := by decide
  have hhi : (Exchange.line ((withdrawalOrd ⟨15, by decide⟩).1, 3)).val = 718291 := by decide
  have hw : (fun k => Run.hint wProof ⟨15, by decide⟩ k) = row 2099358740 65701017 610664771 671409514 95093965 := by
    funext k; fin_cases k
    · exact wHints_15.1
    · exact wHints_15.2.1
    · exact wHints_15.2.2.1
    · exact wHints_15.2.2.2.1
    · exact wHints_15.2.2.2.2
  rw [hw]
  refine verifyRow (withdrawalOrd ⟨15, by decide⟩) _ (by rw [hu]; exact wFact_lo_15)
    (by rw [hlo]; exact wFact_lo_15) (by rw [hhi]; exact wFact_hi_15) ?_
  intro k; fin_cases k <;> exact ⟨by decide, by decide⟩

private theorem wFact_lo_16 : V2.ZK.Honest.Trial.Domain.factored 36428 = point 1155367855 1154579467 := by
  have hp_0 : PowerAt 1 2 1268011823 := seed
  have hp_1 : PowerAt 3 26 1840308169 := oddAt hp_0 26 1840308169 (by decide)
  have hp_2 : PowerAt 6 1351 1206744320 := doubleAt hp_1 1351 1206744320 (by decide)
  have hp_3 : PowerAt 12 3650401 742976494 := doubleAt hp_2 3650401 742976494 (by decide)
  have hp_4 : PowerAt 25 1639521757 1306493026 := oddAt hp_3 1639521757 1306493026 (by decide)
  have hp_5 : PowerAt 50 1661131656 1602607662 := doubleAt hp_4 1661131656 1602607662 (by decide)
  have hp_6 : PowerAt 100 1307625421 302110264 := doubleAt hp_5 1307625421 302110264 (by decide)
  have hp_7 : PowerAt 201 1520147888 325985670 := oddAt hp_6 1520147888 325985670 (by decide)
  have hp_8 : PowerAt 403 2097939792 505543119 := oddAt hp_7 2097939792 505543119 (by decide)
  have hp_9 : PowerAt 807 551949618 1230775061 := oddAt hp_8 551949618 1230775061 (by decide)
  have hp_10 : PowerAt 1614 1075563489 892400424 := doubleAt hp_9 1075563489 892400424 (by decide)
  have hp_11 : PowerAt 3228 132176726 560261521 := doubleAt hp_10 132176726 560261521 (by decide)
  have hp_12 : PowerAt 6456 231786436 1195860123 := doubleAt hp_11 231786436 1195860123 (by decide)
  have hp_13 : PowerAt 12913 161069285 16590949 := oddAt hp_12 161069285 16590949 (by decide)
  have hp_14 : PowerAt 25826 1140369131 299593328 := doubleAt hp_13 1140369131 299593328 (by decide)
  have hp_15 : PowerAt 51652 1954257660 135076380 := doubleAt hp_14 1954257660 135076380 (by decide)
  have hp_16 : PowerAt 103304 737759403 583295776 := doubleAt hp_15 737759403 583295776 (by decide)
  have hp_17 : PowerAt 206608 240743439 1551093565 := doubleAt hp_16 240743439 1551093565 (by decide)
  have hp_18 : PowerAt 413216 424595855 579215151 := doubleAt hp_17 424595855 579215151 (by decide)
  have hp_19 : PowerAt 826432 593465482 1292664113 := doubleAt hp_18 593465482 1292664113 (by decide)
  have hp_20 : PowerAt 1652865 1944375952 538695878 := oddAt hp_19 1944375952 538695878 (by decide)
  have hp_21 : PowerAt 3305730 222210261 231574812 := doubleAt hp_20 222210261 231574812 (by decide)
  have hp_22 : PowerAt 6611460 868627552 1974260939 := doubleAt hp_21 868627552 1974260939 (by decide)
  have hp_23 : PowerAt 13222920 1213239628 1665677521 := doubleAt hp_22 1213239628 1665677521 (by decide)
  have hp_24 : PowerAt 26445840 363071863 1175239088 := doubleAt hp_23 363071863 1175239088 (by decide)
  have hp_25 : PowerAt 52891680 1425306951 1712503173 := doubleAt hp_24 1425306951 1712503173 (by decide)
  have hp_26 : PowerAt 105783360 719932667 821882804 := doubleAt hp_25 719932667 821882804 (by decide)
  have hp_27 : PowerAt 211566720 1155367855 1154579467 := doubleAt hp_26 1155367855 1154579467 (by decide)
  exact fibre 36428 hp_27 (by decide)
private theorem wFact_hi_16 : V2.ZK.Honest.Trial.Domain.factored 36431 = point 2083389427 2258513 := by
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
  have hp_11 : PowerAt 3879 1206771013 647192351 := oddAt hp_10 1206771013 647192351 (by decide)
  have hp_12 : PowerAt 7758 1054580784 980265303 := doubleAt hp_11 1054580784 980265303 (by decide)
  have hp_13 : PowerAt 15516 712280586 352910890 := doubleAt hp_12 712280586 352910890 (by decide)
  have hp_14 : PowerAt 31032 1931958825 45963199 := doubleAt hp_13 1931958825 45963199 (by decide)
  have hp_15 : PowerAt 62065 912772574 408877549 := oddAt hp_14 912772574 408877549 (by decide)
  have hp_16 : PowerAt 124130 446852299 242004779 := doubleAt hp_15 446852299 242004779 (by decide)
  have hp_17 : PowerAt 248260 1097164429 469578406 := doubleAt hp_16 1097164429 469578406 (by decide)
  have hp_18 : PowerAt 496520 528477256 2027655865 := doubleAt hp_17 528477256 2027655865 (by decide)
  have hp_19 : PowerAt 993040 42636566 1863421194 := doubleAt hp_18 42636566 1863421194 (by decide)
  have hp_20 : PowerAt 1986080 1429147948 1080225459 := doubleAt hp_19 1429147948 1080225459 (by decide)
  have hp_21 : PowerAt 3972160 2147411801 522359420 := doubleAt hp_20 2147411801 522359420 (by decide)
  have hp_22 : PowerAt 7944321 936152708 1616895126 := oddAt hp_21 936152708 1616895126 (by decide)
  have hp_23 : PowerAt 15888642 68389600 313019500 := doubleAt hp_22 68389600 313019500 (by decide)
  have hp_24 : PowerAt 31777284 1366228818 1377985593 := doubleAt hp_23 1366228818 1377985593 (by decide)
  have hp_25 : PowerAt 63554568 30843729 1026538531 := doubleAt hp_24 30843729 1026538531 (by decide)
  have hp_26 : PowerAt 127109136 726008881 1410306774 := doubleAt hp_25 726008881 1410306774 (by decide)
  have hp_27 : PowerAt 254218272 519931132 342577950 := doubleAt hp_26 519931132 342577950 (by decide)
  have hp_28 : PowerAt 508436544 1834699019 1009894584 := doubleAt hp_27 1834699019 1009894584 (by decide)
  have hp_29 : PowerAt 1016873088 2083389427 2258513 := doubleAt hp_28 2083389427 2258513 (by decide)
  exact fibre 36431 hp_29 (by decide)
private theorem wFact_u_16 : V2.ZK.Honest.Trial.Domain.factored 36430 = point 2145225134 2083389427 := by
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
  have hp_10 : PowerAt 1831 1698819848 1396089002 := oddAt hp_9 1698819848 1396089002 (by decide)
  have hp_11 : PowerAt 3662 1119108830 1902339698 := doubleAt hp_10 1119108830 1902339698 (by decide)
  have hp_12 : PowerAt 7324 616975955 478330448 := doubleAt hp_11 616975955 478330448 (by decide)
  have hp_13 : PowerAt 14648 1171709027 484575822 := doubleAt hp_12 1171709027 484575822 (by decide)
  have hp_14 : PowerAt 29297 174525409 1874469234 := oddAt hp_13 174525409 1874469234 (by decide)
  have hp_15 : PowerAt 58594 1223102753 1207144424 := doubleAt hp_14 1223102753 1207144424 (by decide)
  have hp_16 : PowerAt 117188 1215427915 1821225490 := doubleAt hp_15 1215427915 1821225490 (by decide)
  have hp_17 : PowerAt 234376 545159876 547454237 := doubleAt hp_16 545159876 547454237 (by decide)
  have hp_18 : PowerAt 468752 941506775 1537504124 := doubleAt hp_17 941506775 1537504124 (by decide)
  have hp_19 : PowerAt 937504 1456826598 1231237443 := doubleAt hp_18 1456826598 1231237443 (by decide)
  have hp_20 : PowerAt 1875008 2034216656 1465054463 := doubleAt hp_19 2034216656 1465054463 (by decide)
  have hp_21 : PowerAt 3750017 921376668 1587307871 := oddAt hp_20 921376668 1587307871 (by decide)
  have hp_22 : PowerAt 7500034 72017288 1785470075 := doubleAt hp_21 72017288 1785470075 (by decide)
  have hp_23 : PowerAt 15000068 19064022 1410440485 := doubleAt hp_22 19064022 1410440485 (by decide)
  have hp_24 : PowerAt 30000136 47247348 1991163459 := doubleAt hp_23 47247348 1991163459 (by decide)
  have hp_25 : PowerAt 60000272 988985913 1114944653 := doubleAt hp_24 988985913 1114944653 (by decide)
  have hp_26 : PowerAt 120000544 348212091 706681107 := doubleAt hp_25 348212091 706681107 (by decide)
  have hp_27 : PowerAt 240001088 1110028585 115485069 := doubleAt hp_26 1110028585 115485069 (by decide)
  have hp_28 : PowerAt 480002176 2145225134 2083389427 := doubleAt hp_27 2145225134 2083389427 (by decide)
  exact fibre 36430 hp_28 (by decide)
theorem wGeom_16 :
    fibrePt (withdrawalOrd ⟨16, by decide⟩) = ((2145225134 : M), (2083389427 : M)) ∧
    lineX (withdrawalOrd ⟨16, by decide⟩).1 = (2044647879 : M) ∧
    lineY (withdrawalOrd ⟨16, by decide⟩).1 = (932864560 : M) ∧
    lineZ (withdrawalOrd ⟨16, by decide⟩).1 = (14655701 : M) ∧
    zNode (withdrawalOrd ⟨16, by decide⟩).1 = (809824215 : M) := by
  have hu : (Exchange.line (withdrawalOrd ⟨16, by decide⟩)).val = 36430 := by decide
  have hlo : (Exchange.line ((withdrawalOrd ⟨16, by decide⟩).1, 0)).val = 36428 := by decide
  have hhi : (Exchange.line ((withdrawalOrd ⟨16, by decide⟩).1, 3)).val = 36431 := by decide
  have hpt : fibrePt (withdrawalOrd ⟨16, by decide⟩) = ((2145225134 : M), (2083389427 : M)) :=
    fibrePt_of_factored _ (by rw [hu]; exact wFact_u_16)
  have hlx : lineX (withdrawalOrd ⟨16, by decide⟩).1 = (2044647879 : M) :=
    (lineX_of_factored _ (by rw [hlo]; exact wFact_lo_16)).trans (by decide)
  have hly : lineY (withdrawalOrd ⟨16, by decide⟩).1 = (932864560 : M) :=
    (lineY_of_factored _ (by rw [hhi]; exact wFact_hi_16)).trans (by decide)
  have hlz : lineZ (withdrawalOrd ⟨16, by decide⟩).1 = (14655701 : M) :=
    (lineZ_of_lineX _ hlx).trans (by decide)
  have hzn : zNode (withdrawalOrd ⟨16, by decide⟩).1 = (809824215 : M) :=
    (zNode_of_lineZ _ hlz).trans (by decide)
  exact ⟨hpt, hlx, hly, hlz, hzn⟩

private theorem wGoodRow_16 :
    GoodRow (withdrawalOrd ⟨16, by decide⟩) (fun k => Run.hint wProof ⟨16, by decide⟩ k) := by
  have hu : (Exchange.line (withdrawalOrd ⟨16, by decide⟩)).val = 36430 := by decide
  have hlo : (Exchange.line ((withdrawalOrd ⟨16, by decide⟩).1, 0)).val = 36428 := by decide
  have hhi : (Exchange.line ((withdrawalOrd ⟨16, by decide⟩).1, 3)).val = 36431 := by decide
  have hw : (fun k => Run.hint wProof ⟨16, by decide⟩ k) = row 1067605580 107844326 610594048 1462850664 362817555 := by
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

private theorem wFact_lo_17 : V2.ZK.Honest.Trial.Domain.factored 1668240 = point 1910958530 61878183 := by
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
  have hp_11 : PowerAt 2350 1143786883 1868653586 := doubleAt hp_10 1143786883 1868653586 (by decide)
  have hp_12 : PowerAt 4701 1956533566 1830268230 := oddAt hp_11 1956533566 1830268230 (by decide)
  have hp_13 : PowerAt 9402 1582559934 700004281 := doubleAt hp_12 1582559934 700004281 (by decide)
  have hp_14 : PowerAt 18804 902205747 1472020200 := doubleAt hp_13 902205747 1472020200 (by decide)
  have hp_15 : PowerAt 37609 1549028909 802099919 := oddAt hp_14 1549028909 802099919 (by decide)
  have hp_16 : PowerAt 75219 1779052299 689289506 := oddAt hp_15 1779052299 689289506 (by decide)
  have hp_17 : PowerAt 150438 1387516517 1687349540 := doubleAt hp_16 1387516517 1687349540 (by decide)
  have hp_18 : PowerAt 300877 1992706952 1865437098 := oddAt hp_17 1992706952 1865437098 (by decide)
  have hp_19 : PowerAt 601754 1975487849 861131826 := doubleAt hp_18 1975487849 861131826 (by decide)
  have hp_20 : PowerAt 1203508 1849181307 663618694 := doubleAt hp_19 1849181307 663618694 (by decide)
  have hp_21 : PowerAt 2407016 907330321 1537107745 := doubleAt hp_20 907330321 1537107745 (by decide)
  have hp_22 : PowerAt 4814032 608755242 1387878437 := doubleAt hp_21 608755242 1387878437 (by decide)
  have hp_23 : PowerAt 9628064 627837613 1164413285 := doubleAt hp_22 627837613 1164413285 (by decide)
  have hp_24 : PowerAt 19256128 515216525 746101820 := doubleAt hp_23 515216525 746101820 (by decide)
  have hp_25 : PowerAt 38512256 1910958530 61878183 := doubleAt hp_24 1910958530 61878183 (by decide)
  exact fibre 1668240 hp_25 (by decide)
private theorem wFact_hi_17 : V2.ZK.Honest.Trial.Domain.factored 1668243 = point 586289609 1934297704 := by
  have hp_0 : PowerAt 1 2 1268011823 := seed
  have hp_1 : PowerAt 3 26 1840308169 := oddAt hp_0 26 1840308169 (by decide)
  have hp_2 : PowerAt 6 1351 1206744320 := doubleAt hp_1 1351 1206744320 (by decide)
  have hp_3 : PowerAt 12 3650401 742976494 := doubleAt hp_2 3650401 742976494 (by decide)
  have hp_4 : PowerAt 25 1639521757 1306493026 := oddAt hp_3 1639521757 1306493026 (by decide)
  have hp_5 : PowerAt 50 1661131656 1602607662 := doubleAt hp_4 1661131656 1602607662 (by decide)
  have hp_6 : PowerAt 100 1307625421 302110264 := doubleAt hp_5 1307625421 302110264 (by decide)
  have hp_7 : PowerAt 201 1520147888 325985670 := oddAt hp_6 1520147888 325985670 (by decide)
  have hp_8 : PowerAt 402 684316640 356521895 := doubleAt hp_7 684316640 356521895 (by decide)
  have hp_9 : PowerAt 804 26399338 967637504 := doubleAt hp_8 26399338 967637504 (by decide)
  have hp_10 : PowerAt 1609 243963825 867052442 := oddAt hp_9 243963825 867052442 (by decide)
  have hp_11 : PowerAt 3218 79322942 1410202249 := doubleAt hp_10 79322942 1410202249 (by decide)
  have hp_12 : PowerAt 6437 810884148 1227869135 := oddAt hp_11 810884148 1227869135 (by decide)
  have hp_13 : PowerAt 12875 246225229 1945281961 := oddAt hp_12 246225229 1945281961 (by decide)
  have hp_14 : PowerAt 25751 1329240435 562886901 := oddAt hp_13 1329240435 562886901 (by decide)
  have hp_15 : PowerAt 51502 507655117 1422475679 := doubleAt hp_14 507655117 1422475679 (by decide)
  have hp_16 : PowerAt 103005 803642238 1538638411 := oddAt hp_15 803642238 1538638411 (by decide)
  have hp_17 : PowerAt 206010 898471767 1301938822 := doubleAt hp_16 898471767 1301938822 (by decide)
  have hp_18 : PowerAt 412020 1466645257 1915945977 := doubleAt hp_17 1466645257 1915945977 (by decide)
  have hp_19 : PowerAt 824041 1840891653 795800472 := oddAt hp_18 1840891653 795800472 (by decide)
  have hp_20 : PowerAt 1648083 618214098 743009849 := oddAt hp_19 618214098 743009849 (by decide)
  have hp_21 : PowerAt 3296166 426549968 1437119400 := doubleAt hp_20 426549968 1437119400 (by decide)
  have hp_22 : PowerAt 6592333 2045013590 2027523270 := oddAt hp_21 2045013590 2027523270 (by decide)
  have hp_23 : PowerAt 13184666 1906506320 2046780045 := doubleAt hp_22 1906506320 2046780045 (by decide)
  have hp_24 : PowerAt 26369332 231068914 422220218 := doubleAt hp_23 231068914 422220218 (by decide)
  have hp_25 : PowerAt 52738664 102902671 1199965190 := doubleAt hp_24 102902671 1199965190 (by decide)
  have hp_26 : PowerAt 105477328 459353642 1300579060 := doubleAt hp_25 459353642 1300579060 (by decide)
  have hp_27 : PowerAt 210954656 1275383882 702256691 := doubleAt hp_26 1275383882 702256691 (by decide)
  have hp_28 : PowerAt 421909312 299637204 844471756 := doubleAt hp_27 299637204 844471756 (by decide)
  have hp_29 : PowerAt 843818624 586289609 1934297704 := doubleAt hp_28 586289609 1934297704 (by decide)
  exact fibre 1668243 hp_29 (by decide)
private theorem wFact_u_17 : V2.ZK.Honest.Trial.Domain.factored 1668242 = point 213185943 586289609 := by
  have hp_0 : PowerAt 1 2 1268011823 := seed
  have hp_1 : PowerAt 2 7 777079998 := doubleAt hp_0 7 777079998 (by decide)
  have hp_2 : PowerAt 4 97 141701737 := doubleAt hp_1 97 141701737 (by decide)
  have hp_3 : PowerAt 9 70226 780854355 := oddAt hp_2 70226 780854355 (by decide)
  have hp_4 : PowerAt 18 1273447563 566016170 := doubleAt hp_3 1273447563 566016170 (by decide)
  have hp_5 : PowerAt 36 1215140682 1809443407 := doubleAt hp_4 1215140682 1809443407 (by decide)
  have hp_6 : PowerAt 73 1859610645 698599623 := oddAt hp_5 1859610645 698599623 (by decide)
  have hp_7 : PowerAt 146 1394961978 1918912426 := doubleAt hp_6 1394961978 1918912426 (by decide)
  have hp_8 : PowerAt 292 1014560274 418534048 := doubleAt hp_7 1014560274 418534048 (by decide)
  have hp_9 : PowerAt 585 1951438167 1825638716 := oddAt hp_8 1951438167 1825638716 (by decide)
  have hp_10 : PowerAt 1170 1583434228 907543228 := doubleAt hp_9 1583434228 907543228 (by decide)
  have hp_11 : PowerAt 2341 2050486667 2102845241 := oddAt hp_10 2050486667 2102845241 (by decide)
  have hp_12 : PowerAt 4683 321031711 772716989 := oddAt hp_11 321031711 772716989 (by decide)
  have hp_13 : PowerAt 9367 1798797363 1682251471 := oddAt hp_12 1798797363 1682251471 (by decide)
  have hp_14 : PowerAt 18734 877747792 794348981 := doubleAt hp_13 877747792 794348981 (by decide)
  have hp_15 : PowerAt 37469 211989830 154232171 := oddAt hp_14 211989830 154232171 (by decide)
  have hp_16 : PowerAt 74938 2087108584 1168729754 := doubleAt hp_15 2087108584 1168729754 (by decide)
  have hp_17 : PowerAt 149876 1799803161 71553225 := doubleAt hp_16 1799803161 71553225 (by decide)
  have hp_18 : PowerAt 299753 2123837476 1553133097 := oddAt hp_17 2123837476 1553133097 (by decide)
  have hp_19 : PowerAt 599507 90981084 814141821 := oddAt hp_18 90981084 814141821 (by decide)
  have hp_20 : PowerAt 1199014 648149939 324084073 := doubleAt hp_19 648149939 324084073 (by decide)
  have hp_21 : PowerAt 2398029 560581650 238442708 := oddAt hp_20 560581650 238442708 (by decide)
  have hp_22 : PowerAt 4796058 1817390045 713679384 := doubleAt hp_21 1817390045 713679384 (by decide)
  have hp_23 : PowerAt 9592116 419240370 1737777905 := doubleAt hp_22 419240370 1737777905 (by decide)
  have hp_24 : PowerAt 19184232 1653750715 1853353579 := doubleAt hp_23 1653750715 1853353579 (by decide)
  have hp_25 : PowerAt 38368464 1313380927 860598296 := doubleAt hp_24 1313380927 860598296 (by decide)
  have hp_26 : PowerAt 76736928 1753284951 995883828 := doubleAt hp_25 1753284951 995883828 (by decide)
  have hp_27 : PowerAt 153473856 1040441222 1540375601 := doubleAt hp_26 1040441222 1540375601 (by decide)
  have hp_28 : PowerAt 306947712 213185943 586289609 := doubleAt hp_27 213185943 586289609 (by decide)
  exact fibre 1668242 hp_28 (by decide)
theorem wGeom_17 :
    fibrePt (withdrawalOrd ⟨17, by decide⟩) = ((213185943 : M), (586289609 : M)) ∧
    lineX (withdrawalOrd ⟨17, by decide⟩).1 = (248256673 : M) ∧
    lineY (withdrawalOrd ⟨17, by decide⟩).1 = (496330269 : M) ∧
    lineZ (withdrawalOrd ⟨17, by decide⟩).1 = (1096351780 : M) ∧
    zNode (withdrawalOrd ⟨17, by decide⟩).1 = (80301613 : M) := by
  have hu : (Exchange.line (withdrawalOrd ⟨17, by decide⟩)).val = 1668242 := by decide
  have hlo : (Exchange.line ((withdrawalOrd ⟨17, by decide⟩).1, 0)).val = 1668240 := by decide
  have hhi : (Exchange.line ((withdrawalOrd ⟨17, by decide⟩).1, 3)).val = 1668243 := by decide
  have hpt : fibrePt (withdrawalOrd ⟨17, by decide⟩) = ((213185943 : M), (586289609 : M)) :=
    fibrePt_of_factored _ (by rw [hu]; exact wFact_u_17)
  have hlx : lineX (withdrawalOrd ⟨17, by decide⟩).1 = (248256673 : M) :=
    (lineX_of_factored _ (by rw [hlo]; exact wFact_lo_17)).trans (by decide)
  have hly : lineY (withdrawalOrd ⟨17, by decide⟩).1 = (496330269 : M) :=
    (lineY_of_factored _ (by rw [hhi]; exact wFact_hi_17)).trans (by decide)
  have hlz : lineZ (withdrawalOrd ⟨17, by decide⟩).1 = (1096351780 : M) :=
    (lineZ_of_lineX _ hlx).trans (by decide)
  have hzn : zNode (withdrawalOrd ⟨17, by decide⟩).1 = (80301613 : M) :=
    (zNode_of_lineZ _ hlz).trans (by decide)
  exact ⟨hpt, hlx, hly, hlz, hzn⟩

private theorem wGoodRow_17 :
    GoodRow (withdrawalOrd ⟨17, by decide⟩) (fun k => Run.hint wProof ⟨17, by decide⟩ k) := by
  have hu : (Exchange.line (withdrawalOrd ⟨17, by decide⟩)).val = 1668242 := by decide
  have hlo : (Exchange.line ((withdrawalOrd ⟨17, by decide⟩).1, 0)).val = 1668240 := by decide
  have hhi : (Exchange.line ((withdrawalOrd ⟨17, by decide⟩).1, 3)).val = 1668243 := by decide
  have hw : (fun k => Run.hint wProof ⟨17, by decide⟩ k) = row 654258972 1203793132 438858221 188202716 929463294 := by
    funext k; fin_cases k
    · exact wHints_17.1
    · exact wHints_17.2.1
    · exact wHints_17.2.2.1
    · exact wHints_17.2.2.2.1
    · exact wHints_17.2.2.2.2
  rw [hw]
  refine verifyRow (withdrawalOrd ⟨17, by decide⟩) _ (by rw [hu]; exact wFact_u_17)
    (by rw [hlo]; exact wFact_lo_17) (by rw [hhi]; exact wFact_hi_17) ?_
  intro k; fin_cases k <;> exact ⟨by decide, by decide⟩

private theorem wFact_lo_18 : V2.ZK.Honest.Trial.Domain.factored 2050896 = point 1377060525 1879666332 := by
  have hp_0 : PowerAt 1 2 1268011823 := seed
  have hp_1 : PowerAt 2 7 777079998 := doubleAt hp_0 7 777079998 (by decide)
  have hp_2 : PowerAt 5 362 873982426 := oddAt hp_1 362 873982426 (by decide)
  have hp_3 : PowerAt 10 262087 1403084206 := doubleAt hp_2 262087 1403084206 (by decide)
  have hp_4 : PowerAt 21 1605013240 168852095 := oddAt hp_3 1605013240 168852095 (by decide)
  have hp_5 : PowerAt 43 1302319644 1518526673 := oddAt hp_4 1302319644 1518526673 (by decide)
  have hp_6 : PowerAt 86 1687815885 1893568127 := doubleAt hp_5 1687815885 1893568127 (by decide)
  have hp_7 : PowerAt 173 172481178 435324837 := oddAt hp_6 172481178 435324837 (by decide)
  have hp_8 : PowerAt 346 164892227 1820409188 := doubleAt hp_7 164892227 1820409188 (by decide)
  have hp_9 : PowerAt 692 755576242 883344195 := doubleAt hp_8 755576242 883344195 (by decide)
  have hp_10 : PowerAt 1385 1263632073 822554480 := oddAt hp_9 1263632073 822554480 (by decide)
  have hp_11 : PowerAt 2770 1486642318 1854773167 := doubleAt hp_10 1486642318 1854773167 (by decide)
  have hp_12 : PowerAt 5541 1400292016 699660757 := oddAt hp_11 1400292016 699660757 (by decide)
  have hp_13 : PowerAt 11083 1736316437 641066804 := oddAt hp_12 1736316437 641066804 (by decide)
  have hp_14 : PowerAt 22167 1879304805 1936122641 := oddAt hp_13 1879304805 1936122641 (by decide)
  have hp_15 : PowerAt 44335 788966859 1051672274 := oddAt hp_14 788966859 1051672274 (by decide)
  have hp_16 : PowerAt 88671 1413184469 2018998657 := oddAt hp_15 1413184469 2018998657 (by decide)
  have hp_17 : PowerAt 177342 520428234 405458849 := doubleAt hp_16 520428234 405458849 (by decide)
  have hp_18 : PowerAt 354685 634855061 1280371930 := oddAt hp_17 634855061 1280371930 (by decide)
  have hp_19 : PowerAt 709370 2117735390 1426201349 := doubleAt hp_18 2117735390 1426201349 (by decide)
  have hp_20 : PowerAt 1418740 221924343 295101483 := doubleAt hp_19 221924343 295101483 (by decide)
  have hp_21 : PowerAt 2837480 866727063 536619250 := doubleAt hp_20 866727063 536619250 (by decide)
  have hp_22 : PowerAt 5674960 1913310539 1097866817 := doubleAt hp_21 1913310539 1097866817 (by decide)
  have hp_23 : PowerAt 11349920 1076946208 500471143 := doubleAt hp_22 1076946208 500471143 (by decide)
  have hp_24 : PowerAt 22699840 847673242 1828388706 := doubleAt hp_23 847673242 1828388706 (by decide)
  have hp_25 : PowerAt 45399680 1377060525 1879666332 := doubleAt hp_24 1377060525 1879666332 (by decide)
  exact fibre 2050896 hp_25 (by decide)
private theorem wFact_hi_18 : V2.ZK.Honest.Trial.Domain.factored 2050899 = point 334994933 626703842 := by
  have hp_0 : PowerAt 1 2 1268011823 := seed
  have hp_1 : PowerAt 3 26 1840308169 := oddAt hp_0 26 1840308169 (by decide)
  have hp_2 : PowerAt 6 1351 1206744320 := doubleAt hp_1 1351 1206744320 (by decide)
  have hp_3 : PowerAt 12 3650401 742976494 := doubleAt hp_2 3650401 742976494 (by decide)
  have hp_4 : PowerAt 25 1639521757 1306493026 := oddAt hp_3 1639521757 1306493026 (by decide)
  have hp_5 : PowerAt 50 1661131656 1602607662 := doubleAt hp_4 1661131656 1602607662 (by decide)
  have hp_6 : PowerAt 101 1779769850 1133066291 := oddAt hp_5 1779769850 1133066291 (by decide)
  have hp_7 : PowerAt 202 1860360142 751729554 := doubleAt hp_6 1860360142 751729554 (by decide)
  have hp_8 : PowerAt 405 814542909 1862091911 := oddAt hp_7 814542909 1862091911 (by decide)
  have hp_9 : PowerAt 811 358110537 1021017057 := oddAt hp_8 358110537 1021017057 (by decide)
  have hp_10 : PowerAt 1622 2018611075 510399451 := doubleAt hp_9 2018611075 510399451 (by decide)
  have hp_11 : PowerAt 3245 1553347936 1875890190 := oddAt hp_10 1553347936 1875890190 (by decide)
  have hp_12 : PowerAt 6490 892535294 1781202404 := doubleAt hp_11 892535294 1781202404 (by decide)
  have hp_13 : PowerAt 12980 447255547 1818480705 := doubleAt hp_12 447255547 1818480705 (by decide)
  have hp_14 : PowerAt 25961 425195676 1184995992 := oddAt hp_13 425195676 1184995992 (by decide)
  have hp_15 : PowerAt 51922 1358328132 264445872 := doubleAt hp_14 1358328132 264445872 (by decide)
  have hp_16 : PowerAt 103845 1007700693 475488363 := oddAt hp_15 1007700693 475488363 (by decide)
  have hp_17 : PowerAt 207691 1800433447 434797627 := oddAt hp_16 1800433447 434797627 (by decide)
  have hp_18 : PowerAt 415383 1145896140 2028942946 := oddAt hp_17 1145896140 2028942946 (by decide)
  have hp_19 : PowerAt 830767 991163240 395503347 := oddAt hp_18 991163240 395503347 (by decide)
  have hp_20 : PowerAt 1661535 1792112279 1031011767 := oddAt hp_19 1792112279 1031011767 (by decide)
  have hp_21 : PowerAt 3323070 2101584001 605634241 := doubleAt hp_20 2101584001 605634241 (by decide)
  have hp_22 : PowerAt 6646141 1882661313 1782286069 := oddAt hp_21 1882661313 1782286069 (by decide)
  have hp_23 : PowerAt 13292282 260295844 504780487 := doubleAt hp_22 260295844 504780487 (by decide)
  have hp_24 : PowerAt 26584564 446589304 1340180796 := doubleAt hp_23 446589304 1340180796 (by decide)
  have hp_25 : PowerAt 53169128 37326410 491599983 := doubleAt hp_24 37326410 491599983 (by decide)
  have hp_26 : PowerAt 106338256 673720174 2041743322 := doubleAt hp_25 673720174 2041743322 (by decide)
  have hp_27 : PowerAt 212676512 169324802 1531779791 := doubleAt hp_26 169324802 1531779791 (by decide)
  have hp_28 : PowerAt 425353024 1662449692 400458150 := doubleAt hp_27 1662449692 400458150 (by decide)
  have hp_29 : PowerAt 850706048 334994933 626703842 := doubleAt hp_28 334994933 626703842 (by decide)
  exact fibre 2050899 hp_29 (by decide)
theorem wGeom_18 :
    fibrePt (withdrawalOrd ⟨18, by decide⟩) = ((1377060525 : M), (1879666332 : M)) ∧
    lineX (withdrawalOrd ⟨18, by decide⟩).1 = (1314528601 : M) ∧
    lineY (withdrawalOrd ⟨18, by decide⟩).1 = (582196419 : M) ∧
    lineZ (withdrawalOrd ⟨18, by decide⟩).1 = (600750157 : M) ∧
    zNode (withdrawalOrd ⟨18, by decide⟩).1 = (1899905945 : M) := by
  have hu : (Exchange.line (withdrawalOrd ⟨18, by decide⟩)).val = 2050896 := by decide
  have hlo : (Exchange.line ((withdrawalOrd ⟨18, by decide⟩).1, 0)).val = 2050896 := by decide
  have hhi : (Exchange.line ((withdrawalOrd ⟨18, by decide⟩).1, 3)).val = 2050899 := by decide
  have hpt : fibrePt (withdrawalOrd ⟨18, by decide⟩) = ((1377060525 : M), (1879666332 : M)) :=
    fibrePt_of_factored _ (by rw [hu]; exact wFact_lo_18)
  have hlx : lineX (withdrawalOrd ⟨18, by decide⟩).1 = (1314528601 : M) :=
    (lineX_of_factored _ (by rw [hlo]; exact wFact_lo_18)).trans (by decide)
  have hly : lineY (withdrawalOrd ⟨18, by decide⟩).1 = (582196419 : M) :=
    (lineY_of_factored _ (by rw [hhi]; exact wFact_hi_18)).trans (by decide)
  have hlz : lineZ (withdrawalOrd ⟨18, by decide⟩).1 = (600750157 : M) :=
    (lineZ_of_lineX _ hlx).trans (by decide)
  have hzn : zNode (withdrawalOrd ⟨18, by decide⟩).1 = (1899905945 : M) :=
    (zNode_of_lineZ _ hlz).trans (by decide)
  exact ⟨hpt, hlx, hly, hlz, hzn⟩

private theorem wGoodRow_18 :
    GoodRow (withdrawalOrd ⟨18, by decide⟩) (fun k => Run.hint wProof ⟨18, by decide⟩ k) := by
  have hu : (Exchange.line (withdrawalOrd ⟨18, by decide⟩)).val = 2050896 := by decide
  have hlo : (Exchange.line ((withdrawalOrd ⟨18, by decide⟩).1, 0)).val = 2050896 := by decide
  have hhi : (Exchange.line ((withdrawalOrd ⟨18, by decide⟩).1, 3)).val = 2050899 := by decide
  have hw : (fun k => Run.hint wProof ⟨18, by decide⟩ k) = row 2106161869 2047772180 1059222844 755493171 1074089823 := by
    funext k; fin_cases k
    · exact wHints_18.1
    · exact wHints_18.2.1
    · exact wHints_18.2.2.1
    · exact wHints_18.2.2.2.1
    · exact wHints_18.2.2.2.2
  rw [hw]
  refine verifyRow (withdrawalOrd ⟨18, by decide⟩) _ (by rw [hu]; exact wFact_lo_18)
    (by rw [hlo]; exact wFact_lo_18) (by rw [hhi]; exact wFact_hi_18) ?_
  intro k; fin_cases k <;> exact ⟨by decide, by decide⟩

private theorem wFact_lo_19 : V2.ZK.Honest.Trial.Domain.factored 830428 = point 1129354715 1493629549 := by
  have hp_0 : PowerAt 1 2 1268011823 := seed
  have hp_1 : PowerAt 3 26 1840308169 := oddAt hp_0 26 1840308169 (by decide)
  have hp_2 : PowerAt 7 5042 1805511207 := oddAt hp_1 5042 1805511207 (by decide)
  have hp_3 : PowerAt 14 50843527 408652122 := doubleAt hp_2 50843527 408652122 (by decide)
  have hp_4 : PowerAt 29 782111509 2035208250 := oddAt hp_3 782111509 2035208250 (by decide)
  have hp_5 : PowerAt 59 329531323 1831382818 := oddAt hp_4 329531323 1831382818 (by decide)
  have hp_6 : PowerAt 119 2017000003 1501730632 := oddAt hp_5 2017000003 1501730632 (by decide)
  have hp_7 : PowerAt 239 1100045001 952183731 := oddAt hp_6 1100045001 952183731 (by decide)
  have hp_8 : PowerAt 478 1458859561 318476705 := doubleAt hp_7 1458859561 318476705 (by decide)
  have hp_9 : PowerAt 957 825641555 1472493770 := oddAt hp_8 825641555 1472493770 (by decide)
  have hp_10 : PowerAt 1914 319258030 200276778 := doubleAt hp_9 319258030 200276778 (by decide)
  have hp_11 : PowerAt 3829 1245011181 688758558 := oddAt hp_10 1245011181 688758558 (by decide)
  have hp_12 : PowerAt 7658 365296180 932980842 := doubleAt hp_11 365296180 932980842 (by decide)
  have hp_13 : PowerAt 15317 480048126 1997274504 := oddAt hp_12 480048126 1997274504 (by decide)
  have hp_14 : PowerAt 30634 956511854 1913945055 := doubleAt hp_13 956511854 1913945055 (by decide)
  have hp_15 : PowerAt 61268 1326901156 1219919858 := doubleAt hp_14 1326901156 1219919858 (by decide)
  have hp_16 : PowerAt 122537 807945993 933177734 := oddAt hp_15 807945993 933177734 (by decide)
  have hp_17 : PowerAt 245075 621213427 399662618 := oddAt hp_16 621213427 399662618 (by decide)
  have hp_18 : PowerAt 490150 346284956 20501351 := doubleAt hp_17 346284956 20501351 (by decide)
  have hp_19 : PowerAt 980300 213131279 297349803 := doubleAt hp_18 213131279 297349803 (by decide)
  have hp_20 : PowerAt 1960601 1206497167 1495798443 := oddAt hp_19 1206497167 1495798443 (by decide)
  have hp_21 : PowerAt 3921202 171144843 499033141 := doubleAt hp_20 171144843 499033141 (by decide)
  have hp_22 : PowerAt 7842404 506273118 574808633 := doubleAt hp_21 506273118 574808633 (by decide)
  have hp_23 : PowerAt 15684808 1259292764 1150323878 := doubleAt hp_22 1259292764 1150323878 (by decide)
  have hp_24 : PowerAt 31369616 1182766941 652229513 := doubleAt hp_23 1182766941 652229513 (by decide)
  have hp_25 : PowerAt 62739232 355584267 1843896719 := doubleAt hp_24 355584267 1843896719 (by decide)
  have hp_26 : PowerAt 125478464 1261789082 549318627 := doubleAt hp_25 1261789082 549318627 (by decide)
  have hp_27 : PowerAt 250956928 1129354715 1493629549 := doubleAt hp_26 1129354715 1493629549 (by decide)
  exact fibre 830428 hp_27 (by decide)
private theorem wFact_hi_19 : V2.ZK.Honest.Trial.Domain.factored 830431 = point 843650486 937124776 := by
  have hp_0 : PowerAt 1 2 1268011823 := seed
  have hp_1 : PowerAt 3 26 1840308169 := oddAt hp_0 26 1840308169 (by decide)
  have hp_2 : PowerAt 7 5042 1805511207 := oddAt hp_1 5042 1805511207 (by decide)
  have hp_3 : PowerAt 15 189750626 1346701334 := oddAt hp_2 189750626 1346701334 (by decide)
  have hp_4 : PowerAt 31 1573085977 950501897 := oddAt hp_3 1573085977 950501897 (by decide)
  have hp_5 : PowerAt 62 440589667 369146577 := doubleAt hp_4 440589667 369146577 (by decide)
  have hp_6 : PowerAt 125 228087554 1931649501 := oddAt hp_5 228087554 1931649501 (by decide)
  have hp_7 : PowerAt 251 1126878156 83731982 := oddAt hp_6 1126878156 83731982 (by decide)
  have hp_8 : PowerAt 503 1201144034 801609829 := oddAt hp_7 1201144034 801609829 (by decide)
  have hp_9 : PowerAt 1007 1569210914 689024693 := oddAt hp_8 1569210914 689024693 (by decide)
  have hp_10 : PowerAt 2014 454835028 1696390646 := doubleAt hp_9 454835028 1696390646 (by decide)
  have hp_11 : PowerAt 4029 1611391352 1042428510 := oddAt hp_10 1611391352 1042428510 (by decide)
  have hp_12 : PowerAt 8058 1575745308 233523315 := doubleAt hp_11 1575745308 233523315 (by decide)
  have hp_13 : PowerAt 16117 607749163 1295969854 := oddAt hp_12 607749163 1295969854 (by decide)
  have hp_14 : PowerAt 32234 54896338 203999849 := doubleAt hp_13 54896338 203999849 (by decide)
  have hp_15 : PowerAt 64469 2133018069 1652335213 := oddAt hp_14 2133018069 1652335213 (by decide)
  have hp_16 : PowerAt 128938 2133137160 1718134098 := doubleAt hp_15 2133137160 1718134098 (by decide)
  have hp_17 : PowerAt 257876 828123495 627446410 := doubleAt hp_16 828123495 627446410 (by decide)
  have hp_18 : PowerAt 515753 1443308261 267735784 := oddAt hp_17 1443308261 267735784 (by decide)
  have hp_19 : PowerAt 1031507 175596249 173308877 := oddAt hp_18 175596249 173308877 (by decide)
  have hp_20 : PowerAt 2063014 25683321 1346981356 := doubleAt hp_19 25683321 1346981356 (by decide)
  have hp_21 : PowerAt 4126028 178832924 327647438 := doubleAt hp_20 178832924 327647438 (by decide)
  have hp_22 : PowerAt 8252057 751396031 780298803 := oddAt hp_21 751396031 780298803 (by decide)
  have hp_23 : PowerAt 16504114 645853509 909399017 := doubleAt hp_22 645853509 909399017 (by decide)
  have hp_24 : PowerAt 33008228 1439019900 606634697 := doubleAt hp_23 1439019900 606634697 (by decide)
  have hp_25 : PowerAt 66016456 407949208 569591941 := doubleAt hp_24 407949208 569591941 (by decide)
  have hp_26 : PowerAt 132032912 1475040826 271797596 := doubleAt hp_25 1475040826 271797596 (by decide)
  have hp_27 : PowerAt 264065824 668286483 1952591116 := doubleAt hp_26 668286483 1952591116 (by decide)
  have hp_28 : PowerAt 528131648 1646335225 986454747 := doubleAt hp_27 1646335225 986454747 (by decide)
  have hp_29 : PowerAt 1056263296 843650486 937124776 := doubleAt hp_28 843650486 937124776 (by decide)
  exact fibre 830431 hp_29 (by decide)
private theorem wFact_u_19 : V2.ZK.Honest.Trial.Domain.factored 830430 = point 1210358871 843650486 := by
  have hp_0 : PowerAt 1 2 1268011823 := seed
  have hp_1 : PowerAt 3 26 1840308169 := oddAt hp_0 26 1840308169 (by decide)
  have hp_2 : PowerAt 7 5042 1805511207 := oddAt hp_1 5042 1805511207 (by decide)
  have hp_3 : PowerAt 15 189750626 1346701334 := oddAt hp_2 189750626 1346701334 (by decide)
  have hp_4 : PowerAt 30 1662541195 209556625 := doubleAt hp_3 1662541195 209556625 (by decide)
  have hp_5 : PowerAt 61 1141618368 506862428 := oddAt hp_4 1141618368 506862428 (by decide)
  have hp_6 : PowerAt 123 830648882 1820319682 := oddAt hp_5 830648882 1820319682 (by decide)
  have hp_7 : PowerAt 247 1816092284 1450828631 := oddAt hp_6 1816092284 1450828631 (by decide)
  have hp_8 : PowerAt 495 924704314 1188869220 := oddAt hp_7 924704314 1188869220 (by decide)
  have hp_9 : PowerAt 990 999337515 2022566501 := doubleAt hp_8 999337515 2022566501 (by decide)
  have hp_10 : PowerAt 1981 569537672 504112262 := oddAt hp_9 569537672 504112262 (by decide)
  have hp_11 : PowerAt 3962 1045999405 390616533 := doubleAt hp_10 1045999405 390616533 (by decide)
  have hp_12 : PowerAt 7925 386131039 538260343 := oddAt hp_11 386131039 538260343 (by decide)
  have hp_13 : PowerAt 15850 2016248545 901495882 := doubleAt hp_12 2016248545 901495882 (by decide)
  have hp_14 : PowerAt 31701 54566166 1934260596 := oddAt hp_13 54566166 1934260596 (by decide)
  have hp_15 : PowerAt 63402 1592937404 564202261 := doubleAt hp_14 1592937404 564202261 (by decide)
  have hp_16 : PowerAt 126804 948615141 1386114524 := doubleAt hp_15 948615141 1386114524 (by decide)
  have hp_17 : PowerAt 253609 1370942244 591937116 := oddAt hp_16 1370942244 591937116 (by decide)
  have hp_18 : PowerAt 507219 2119823422 692225296 := oddAt hp_17 2119823422 692225296 (by decide)
  have hp_19 : PowerAt 1014438 1653816928 1280009498 := doubleAt hp_18 1653816928 1280009498 (by decide)
  have hp_20 : PowerAt 2028876 2058979784 920872408 := doubleAt hp_19 2058979784 920872408 (by decide)
  have hp_21 : PowerAt 4057753 518036102 1684344580 := oddAt hp_20 518036102 1684344580 (by decide)
  have hp_22 : PowerAt 8115506 1852875103 390871892 := doubleAt hp_21 1852875103 390871892 (by decide)
  have hp_23 : PowerAt 16231012 944059247 1860679286 := doubleAt hp_22 944059247 1860679286 (by decide)
  have hp_24 : PowerAt 32462024 1506818326 1556211949 := doubleAt hp_23 1506818326 1556211949 (by decide)
  have hp_25 : PowerAt 64924048 922705920 408486808 := doubleAt hp_24 922705920 408486808 (by decide)
  have hp_26 : PowerAt 129848096 2000874752 544096824 := doubleAt hp_25 2000874752 544096824 (by decide)
  have hp_27 : PowerAt 259696192 2098145108 401251565 := doubleAt hp_26 2098145108 401251565 (by decide)
  have hp_28 : PowerAt 519392384 1210358871 843650486 := doubleAt hp_27 1210358871 843650486 (by decide)
  exact fibre 830430 hp_28 (by decide)
theorem wGeom_19 :
    fibrePt (withdrawalOrd ⟨19, by decide⟩) = ((1210358871 : M), (843650486 : M)) ∧
    lineX (withdrawalOrd ⟨19, by decide⟩).1 = (201224684 : M) ∧
    lineY (withdrawalOrd ⟨19, by decide⟩).1 = (516505641 : M) ∧
    lineZ (withdrawalOrd ⟨19, by decide⟩).1 = (407096801 : M) ∧
    zNode (withdrawalOrd ⟨19, by decide⟩).1 = (1004757439 : M) := by
  have hu : (Exchange.line (withdrawalOrd ⟨19, by decide⟩)).val = 830430 := by decide
  have hlo : (Exchange.line ((withdrawalOrd ⟨19, by decide⟩).1, 0)).val = 830428 := by decide
  have hhi : (Exchange.line ((withdrawalOrd ⟨19, by decide⟩).1, 3)).val = 830431 := by decide
  have hpt : fibrePt (withdrawalOrd ⟨19, by decide⟩) = ((1210358871 : M), (843650486 : M)) :=
    fibrePt_of_factored _ (by rw [hu]; exact wFact_u_19)
  have hlx : lineX (withdrawalOrd ⟨19, by decide⟩).1 = (201224684 : M) :=
    (lineX_of_factored _ (by rw [hlo]; exact wFact_lo_19)).trans (by decide)
  have hly : lineY (withdrawalOrd ⟨19, by decide⟩).1 = (516505641 : M) :=
    (lineY_of_factored _ (by rw [hhi]; exact wFact_hi_19)).trans (by decide)
  have hlz : lineZ (withdrawalOrd ⟨19, by decide⟩).1 = (407096801 : M) :=
    (lineZ_of_lineX _ hlx).trans (by decide)
  have hzn : zNode (withdrawalOrd ⟨19, by decide⟩).1 = (1004757439 : M) :=
    (zNode_of_lineZ _ hlz).trans (by decide)
  exact ⟨hpt, hlx, hly, hlz, hzn⟩

private theorem wGoodRow_19 :
    GoodRow (withdrawalOrd ⟨19, by decide⟩) (fun k => Run.hint wProof ⟨19, by decide⟩ k) := by
  have hu : (Exchange.line (withdrawalOrd ⟨19, by decide⟩)).val = 830430 := by decide
  have hlo : (Exchange.line ((withdrawalOrd ⟨19, by decide⟩).1, 0)).val = 830428 := by decide
  have hhi : (Exchange.line ((withdrawalOrd ⟨19, by decide⟩).1, 3)).val = 830431 := by decide
  have hw : (fun k => Run.hint wProof ⟨19, by decide⟩ k) = row 268346896 1268259174 934283104 1999296117 911273774 := by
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

private theorem wFact_lo_20 : V2.ZK.Honest.Trial.Domain.factored 672684 = point 655577762 212228713 := by
  have hp_0 : PowerAt 1 2 1268011823 := seed
  have hp_1 : PowerAt 3 26 1840308169 := oddAt hp_0 26 1840308169 (by decide)
  have hp_2 : PowerAt 6 1351 1206744320 := doubleAt hp_1 1351 1206744320 (by decide)
  have hp_3 : PowerAt 13 13623482 287907154 := oddAt hp_2 13623482 287907154 (by decide)
  have hp_4 : PowerAt 26 1680257403 1306646628 := doubleAt hp_3 1680257403 1306646628 (by decide)
  have hp_5 : PowerAt 53 229109997 409681538 := oddAt hp_4 229109997 409681538 (by decide)
  have hp_6 : PowerAt 107 1286380731 398286559 := oddAt hp_5 1286380731 398286559 (by decide)
  have hp_7 : PowerAt 215 1298411934 695435615 := oddAt hp_6 1298411934 695435615 (by decide)
  have hp_8 : PowerAt 430 263286599 1282534279 := doubleAt hp_7 263286599 1282534279 (by decide)
  have hp_9 : PowerAt 860 1223844726 1188846095 := doubleAt hp_8 1223844726 1188846095 (by decide)
  have hp_10 : PowerAt 1720 1990060689 1173021817 := doubleAt hp_9 1990060689 1173021817 (by decide)
  have hp_11 : PowerAt 3440 1298571999 1740873419 := doubleAt hp_10 1298571999 1740873419 (by decide)
  have hp_12 : PowerAt 6881 809650722 1689410846 := oddAt hp_11 809650722 1689410846 (by decide)
  have hp_13 : PowerAt 13762 1113787619 1822172770 := doubleAt hp_12 1113787619 1822172770 (by decide)
  have hp_14 : PowerAt 27524 1296893553 1761239243 := doubleAt hp_13 1296893553 1761239243 (by decide)
  have hp_15 : PowerAt 55049 2076191039 777045224 := oddAt hp_14 2076191039 777045224 (by decide)
  have hp_16 : PowerAt 110098 1301502596 1348568262 := doubleAt hp_15 1301502596 1348568262 (by decide)
  have hp_17 : PowerAt 220197 577761333 51587186 := oddAt hp_16 577761333 51587186 (by decide)
  have hp_18 : PowerAt 440394 423266546 239603061 := doubleAt hp_17 423266546 239603061 (by decide)
  have hp_19 : PowerAt 880788 1069939213 120256081 := doubleAt hp_18 1069939213 120256081 (by decide)
  have hp_20 : PowerAt 1761577 257399997 800976096 := oddAt hp_19 257399997 800976096 (by decide)
  have hp_21 : PowerAt 3523154 545738873 1121100126 := doubleAt hp_20 545738873 1121100126 (by decide)
  have hp_22 : PowerAt 7046308 39592178 588375005 := doubleAt hp_21 39592178 588375005 (by decide)
  have hp_23 : PowerAt 14092616 1953566772 49092792 := doubleAt hp_22 1953566772 49092792 (by decide)
  have hp_24 : PowerAt 28185232 834123674 1798042346 := doubleAt hp_23 834123674 1798042346 (by decide)
  have hp_25 : PowerAt 56370464 307392971 2012747937 := doubleAt hp_24 307392971 2012747937 (by decide)
  have hp_26 : PowerAt 112740928 1317042215 1454474097 := doubleAt hp_25 1317042215 1454474097 (by decide)
  have hp_27 : PowerAt 225481856 655577762 212228713 := doubleAt hp_26 655577762 212228713 (by decide)
  exact fibre 672684 hp_27 (by decide)
private theorem wFact_hi_20 : V2.ZK.Honest.Trial.Domain.factored 672687 = point 65234323 695880774 := by
  have hp_0 : PowerAt 1 2 1268011823 := seed
  have hp_1 : PowerAt 3 26 1840308169 := oddAt hp_0 26 1840308169 (by decide)
  have hp_2 : PowerAt 7 5042 1805511207 := oddAt hp_1 5042 1805511207 (by decide)
  have hp_3 : PowerAt 15 189750626 1346701334 := oddAt hp_2 189750626 1346701334 (by decide)
  have hp_4 : PowerAt 30 1662541195 209556625 := doubleAt hp_3 1662541195 209556625 (by decide)
  have hp_5 : PowerAt 61 1141618368 506862428 := oddAt hp_4 1141618368 506862428 (by decide)
  have hp_6 : PowerAt 122 910427772 437706403 := doubleAt hp_5 910427772 437706403 (by decide)
  have hp_7 : PowerAt 245 58842794 1641594984 := oddAt hp_6 58842794 1641594984 (by decide)
  have hp_8 : PowerAt 491 122141927 528602653 := oddAt hp_7 122141927 528602653 (by decide)
  have hp_9 : PowerAt 983 431077374 224479029 := oddAt hp_8 431077374 224479029 (by decide)
  have hp_10 : PowerAt 1966 625149253 2004892284 := doubleAt hp_9 625149253 2004892284 (by decide)
  have hp_11 : PowerAt 3932 2116373879 669230268 := doubleAt hp_10 2116373879 669230268 (by decide)
  have hp_12 : PowerAt 7864 944804197 62106366 := doubleAt hp_11 944804197 62106366 (by decide)
  have hp_13 : PowerAt 15728 1962182542 1970964232 := doubleAt hp_12 1962182542 1970964232 (by decide)
  have hp_14 : PowerAt 31457 2088730340 1469263631 := oddAt hp_13 2088730340 1469263631 (by decide)
  have hp_15 : PowerAt 62914 2087288784 1136408473 := doubleAt hp_14 2087288784 1136408473 (by decide)
  have hp_16 : PowerAt 125828 582586159 674396778 := doubleAt hp_15 582586159 674396778 (by decide)
  have hp_17 : PowerAt 251657 1943768515 1348235496 := oddAt hp_16 1943768515 1348235496 (by decide)
  have hp_18 : PowerAt 503314 1778432950 1872583332 := doubleAt hp_17 1778432950 1872583332 (by decide)
  have hp_19 : PowerAt 1006629 1508570679 2087756563 := oddAt hp_18 1508570679 2087756563 (by decide)
  have hp_20 : PowerAt 2013258 218651399 1969230721 := doubleAt hp_19 218651399 1969230721 (by decide)
  have hp_21 : PowerAt 4026516 272849523 588619256 := doubleAt hp_20 272849523 588619256 (by decide)
  have hp_22 : PowerAt 8053033 138772865 1454851305 := oddAt hp_21 138772865 1454851305 (by decide)
  have hp_23 : PowerAt 16106066 1126969821 1492474493 := doubleAt hp_22 1126969821 1492474493 (by decide)
  have hp_24 : PowerAt 32212132 2111658108 1788370570 := doubleAt hp_23 2111658108 1788370570 (by decide)
  have hp_25 : PowerAt 64424264 1893898060 1417721821 := doubleAt hp_24 1893898060 1417721821 (by decide)
  have hp_26 : PowerAt 128848528 1045541096 479482185 := doubleAt hp_25 1045541096 479482185 (by decide)
  have hp_27 : PowerAt 257697056 1456362374 614325701 := doubleAt hp_26 1456362374 614325701 (by decide)
  have hp_28 : PowerAt 515394112 328035818 700978728 := doubleAt hp_27 328035818 700978728 (by decide)
  have hp_29 : PowerAt 1030788224 65234323 695880774 := doubleAt hp_28 65234323 695880774 (by decide)
  exact fibre 672687 hp_29 (by decide)
private theorem wFact_u_20 : V2.ZK.Honest.Trial.Domain.factored 672686 = point 1451602873 65234323 := by
  have hp_0 : PowerAt 1 2 1268011823 := seed
  have hp_1 : PowerAt 3 26 1840308169 := oddAt hp_0 26 1840308169 (by decide)
  have hp_2 : PowerAt 7 5042 1805511207 := oddAt hp_1 5042 1805511207 (by decide)
  have hp_3 : PowerAt 14 50843527 408652122 := doubleAt hp_2 50843527 408652122 (by decide)
  have hp_4 : PowerAt 29 782111509 2035208250 := oddAt hp_3 782111509 2035208250 (by decide)
  have hp_5 : PowerAt 58 1487208781 1372260843 := doubleAt hp_4 1487208781 1372260843 (by decide)
  have hp_6 : PowerAt 117 1804617719 1766370095 := oddAt hp_5 1804617719 1766370095 (by decide)
  have hp_7 : PowerAt 235 1800142309 2130869144 := oddAt hp_6 1800142309 2130869144 (by decide)
  have hp_8 : PowerAt 471 474268017 931879591 := oddAt hp_7 474268017 931879591 (by decide)
  have hp_9 : PowerAt 942 686004961 1895201033 := doubleAt hp_8 686004961 1895201033 (by decide)
  have hp_10 : PowerAt 1884 1267900042 1493261579 := doubleAt hp_9 1267900042 1493261579 (by decide)
  have hp_11 : PowerAt 3768 6961216 536306813 := doubleAt hp_10 6961216 536306813 (by decide)
  have hp_12 : PowerAt 7536 1119408201 1868692566 := doubleAt hp_11 1119408201 1868692566 (by decide)
  have hp_13 : PowerAt 15073 1331755648 1716015803 := oddAt hp_12 1331755648 1716015803 (by decide)
  have hp_14 : PowerAt 30146 212893023 2130983410 := doubleAt hp_13 212893023 2130983410 (by decide)
  have hp_15 : PowerAt 60292 311420983 1537762537 := doubleAt hp_14 311420983 1537762537 (by decide)
  have hp_16 : PowerAt 120585 1984592195 1230727636 := oddAt hp_15 1984592195 1230727636 (by decide)
  have hp_17 : PowerAt 241170 184272099 1980347591 := doubleAt hp_16 184272099 1980347591 (by decide)
  have hp_18 : PowerAt 482341 2085602141 2094333556 := oddAt hp_17 2085602141 2094333556 (by decide)
  have hp_19 : PowerAt 964682 1919883267 209049923 := doubleAt hp_18 1919883267 209049923 (by decide)
  have hp_20 : PowerAt 1929364 1313973876 232862627 := doubleAt hp_19 1313973876 232862627 (by decide)
  have hp_21 : PowerAt 3858729 810270111 2038532227 := oddAt hp_20 810270111 2038532227 (by decide)
  have hp_22 : PowerAt 7717458 867059602 720106217 := doubleAt hp_21 867059602 720106217 (by decide)
  have hp_23 : PowerAt 15434916 1051736877 54736594 := doubleAt hp_22 1051736877 54736594 (by decide)
  have hp_24 : PowerAt 30869832 746775486 1020799690 := doubleAt hp_23 746775486 1020799690 (by decide)
  have hp_25 : PowerAt 61739664 1847199452 1010486493 := doubleAt hp_24 1847199452 1010486493 (by decide)
  have hp_26 : PowerAt 123479328 656907338 925632076 := doubleAt hp_25 656907338 925632076 (by decide)
  have hp_27 : PowerAt 246958656 736160197 1107901781 := doubleAt hp_26 736160197 1107901781 (by decide)
  have hp_28 : PowerAt 493917312 1451602873 65234323 := doubleAt hp_27 1451602873 65234323 (by decide)
  exact fibre 672686 hp_28 (by decide)
theorem wGeom_20 :
    fibrePt (withdrawalOrd ⟨20, by decide⟩) = ((1451602873 : M), (65234323 : M)) ∧
    lineX (withdrawalOrd ⟨20, by decide⟩).1 = (223080338 : M) ∧
    lineY (withdrawalOrd ⟨20, by decide⟩).1 = (2050694731 : M) ∧
    lineZ (withdrawalOrd ⟨20, by decide⟩).1 = (708776435 : M) ∧
    zNode (withdrawalOrd ⟨20, by decide⟩).1 = (1100701447 : M) := by
  have hu : (Exchange.line (withdrawalOrd ⟨20, by decide⟩)).val = 672686 := by decide
  have hlo : (Exchange.line ((withdrawalOrd ⟨20, by decide⟩).1, 0)).val = 672684 := by decide
  have hhi : (Exchange.line ((withdrawalOrd ⟨20, by decide⟩).1, 3)).val = 672687 := by decide
  have hpt : fibrePt (withdrawalOrd ⟨20, by decide⟩) = ((1451602873 : M), (65234323 : M)) :=
    fibrePt_of_factored _ (by rw [hu]; exact wFact_u_20)
  have hlx : lineX (withdrawalOrd ⟨20, by decide⟩).1 = (223080338 : M) :=
    (lineX_of_factored _ (by rw [hlo]; exact wFact_lo_20)).trans (by decide)
  have hly : lineY (withdrawalOrd ⟨20, by decide⟩).1 = (2050694731 : M) :=
    (lineY_of_factored _ (by rw [hhi]; exact wFact_hi_20)).trans (by decide)
  have hlz : lineZ (withdrawalOrd ⟨20, by decide⟩).1 = (708776435 : M) :=
    (lineZ_of_lineX _ hlx).trans (by decide)
  have hzn : zNode (withdrawalOrd ⟨20, by decide⟩).1 = (1100701447 : M) :=
    (zNode_of_lineZ _ hlz).trans (by decide)
  exact ⟨hpt, hlx, hly, hlz, hzn⟩

private theorem wGoodRow_20 :
    GoodRow (withdrawalOrd ⟨20, by decide⟩) (fun k => Run.hint wProof ⟨20, by decide⟩ k) := by
  have hu : (Exchange.line (withdrawalOrd ⟨20, by decide⟩)).val = 672686 := by decide
  have hlo : (Exchange.line ((withdrawalOrd ⟨20, by decide⟩).1, 0)).val = 672684 := by decide
  have hhi : (Exchange.line ((withdrawalOrd ⟨20, by decide⟩).1, 3)).val = 672687 := by decide
  have hw : (fun k => Run.hint wProof ⟨20, by decide⟩ k) = row 617091852 1091304182 712472510 751403758 1597157781 := by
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
end V2Model.B3Replay
