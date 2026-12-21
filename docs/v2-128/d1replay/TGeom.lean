import d1replay.TCoins
import d1replay.TOpenData0
import d1replay.TOpenData1

/-!
# T circle geometry points (`fibrePt`, `lineX/Y/Z`, `zNode`) and `Run.hints`
-/

namespace V2Model.D1Replay
open V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run V2.Sound.Concrete V2.Sound.Geom
open scoped Classical V2.Sound.Concrete

set_option autoImplicit false
set_option maxRecDepth 4096

private theorem tFact_lo_0 : V2.ZK.Honest.Trial.Domain.factored 1124384 = point 2015010372 410561756 := by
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
  have hp_14 : PowerAt 16712 1945350194 240733784 := doubleAt hp_13 1945350194 240733784 (by decide)
  have hp_15 : PowerAt 33425 642310825 200021981 := oddAt hp_14 642310825 200021981 (by decide)
  have hp_16 : PowerAt 66850 2120517450 659257289 := doubleAt hp_15 2120517450 659257289 (by decide)
  have hp_17 : PowerAt 133701 792966802 256175079 := oddAt hp_16 792966802 256175079 (by decide)
  have hp_18 : PowerAt 267402 2593362 1111116911 := doubleAt hp_17 2593362 1111116911 (by decide)
  have hp_19 : PowerAt 534804 1362844926 914523660 := doubleAt hp_18 1362844926 914523660 (by decide)
  have hp_20 : PowerAt 1069608 1557238394 571629823 := doubleAt hp_19 1557238394 571629823 (by decide)
  have hp_21 : PowerAt 2139216 1688467368 1240419450 := doubleAt hp_20 1688467368 1240419450 (by decide)
  have hp_22 : PowerAt 4278432 1028474498 2001149743 := doubleAt hp_21 1028474498 2001149743 (by decide)
  have hp_23 : PowerAt 8556864 502685629 600780399 := doubleAt hp_22 502685629 600780399 (by decide)
  have hp_24 : PowerAt 17113728 2015010372 410561756 := doubleAt hp_23 2015010372 410561756 (by decide)
  exact fibre 1124384 hp_24 (by decide)
private theorem tFact_hi_0 : V2.ZK.Honest.Trial.Domain.factored 1124387 = point 122396766 1517252460 := by
  have hp_0 : PowerAt 1 2 1268011823 := seed
  have hp_1 : PowerAt 3 26 1840308169 := oddAt hp_0 26 1840308169 (by decide)
  have hp_2 : PowerAt 6 1351 1206744320 := doubleAt hp_1 1351 1206744320 (by decide)
  have hp_3 : PowerAt 12 3650401 742976494 := doubleAt hp_2 3650401 742976494 (by decide)
  have hp_4 : PowerAt 24 582862331 1771841829 := doubleAt hp_3 582862331 1771841829 (by decide)
  have hp_5 : PowerAt 49 173329971 658630173 := oddAt hp_4 173329971 658630173 (by decide)
  have hp_6 : PowerAt 98 1757883680 2146872443 := doubleAt hp_5 1757883680 2146872443 (by decide)
  have hp_7 : PowerAt 196 183649925 520581699 := doubleAt hp_6 183649925 520581699 (by decide)
  have hp_8 : PowerAt 392 396447072 406060497 := doubleAt hp_7 396447072 406060497 (by decide)
  have hp_9 : PowerAt 784 1560235557 1166001668 := doubleAt hp_8 1560235557 1166001668 (by decide)
  have hp_10 : PowerAt 1568 1111694799 881760195 := doubleAt hp_9 1111694799 881760195 (by decide)
  have hp_11 : PowerAt 3137 1996283516 1190948665 := oddAt hp_10 1996283516 1190948665 (by decide)
  have hp_12 : PowerAt 6274 137294757 497320197 := doubleAt hp_11 137294757 497320197 (by decide)
  have hp_13 : PowerAt 12549 1977073521 739602255 := oddAt hp_12 1977073521 739602255 (by decide)
  have hp_14 : PowerAt 25098 720063236 1692528922 := doubleAt hp_13 720063236 1692528922 (by decide)
  have hp_15 : PowerAt 50196 1533993887 2075651817 := doubleAt hp_14 1533993887 2075651817 (by decide)
  have hp_16 : PowerAt 100393 238637283 1120186735 := oddAt hp_15 238637283 1120186735 (by decide)
  have hp_17 : PowerAt 200786 1752340808 234675515 := doubleAt hp_16 1752340808 234675515 (by decide)
  have hp_18 : PowerAt 401572 1782810589 772598426 := doubleAt hp_17 1782810589 772598426 (by decide)
  have hp_19 : PowerAt 803144 67216096 1120761275 := doubleAt hp_18 67216096 1120761275 (by decide)
  have hp_20 : PowerAt 1606289 1857827040 431863699 := oddAt hp_19 1857827040 431863699 (by decide)
  have hp_21 : PowerAt 3212578 1682086241 1363813816 := doubleAt hp_20 1682086241 1363813816 (by decide)
  have hp_22 : PowerAt 6425157 49758338 47915665 := oddAt hp_21 49758338 47915665 (by decide)
  have hp_23 : PowerAt 12850314 643674949 1875344626 := doubleAt hp_22 643674949 1875344626 (by decide)
  have hp_24 : PowerAt 25700628 173469506 488234912 := doubleAt hp_23 173469506 488234912 (by decide)
  have hp_25 : PowerAt 51401256 294927074 353870080 := doubleAt hp_24 294927074 353870080 (by decide)
  have hp_26 : PowerAt 102802512 1384805791 544695504 := doubleAt hp_25 1384805791 544695504 (by decide)
  have hp_27 : PowerAt 205605024 761358965 278171815 := doubleAt hp_26 761358965 278171815 (by decide)
  have hp_28 : PowerAt 411210048 369870061 266745627 := doubleAt hp_27 369870061 266745627 (by decide)
  have hp_29 : PowerAt 822420096 122396766 1517252460 := doubleAt hp_28 122396766 1517252460 (by decide)
  exact fibre 1124387 hp_29 (by decide)
private theorem tFact_u_0 : V2.ZK.Honest.Trial.Domain.factored 1124385 = point 410561756 132473275 := by
  have hp_0 : PowerAt 1 2 1268011823 := seed
  have hp_1 : PowerAt 2 7 777079998 := doubleAt hp_0 7 777079998 (by decide)
  have hp_2 : PowerAt 4 97 141701737 := doubleAt hp_1 97 141701737 (by decide)
  have hp_3 : PowerAt 8 18817 1720333214 := doubleAt hp_2 18817 1720333214 (by decide)
  have hp_4 : PowerAt 16 708158977 683185920 := doubleAt hp_3 708158977 683185920 (by decide)
  have hp_5 : PowerAt 33 1913739346 534400073 := oddAt hp_4 1913739346 534400073 (by decide)
  have hp_6 : PowerAt 66 235324384 1522698391 := doubleAt hp_5 235324384 1522698391 (by decide)
  have hp_7 : PowerAt 132 198245992 796735524 := doubleAt hp_6 198245992 796735524 (by decide)
  have hp_8 : PowerAt 264 768841324 1818863266 := doubleAt hp_7 768841324 1818863266 (by decide)
  have hp_9 : PowerAt 528 765837868 957818106 := doubleAt hp_8 765837868 957818106 (by decide)
  have hp_10 : PowerAt 1056 1351366012 1794883792 := doubleAt hp_9 1351366012 1794883792 (by decide)
  have hp_11 : PowerAt 2113 125451631 1835549850 := oddAt hp_10 125451631 1835549850 (by decide)
  have hp_12 : PowerAt 4226 1576260395 1823293652 := doubleAt hp_11 1576260395 1823293652 (by decide)
  have hp_13 : PowerAt 8453 1463430742 1921010780 := oddAt hp_12 1463430742 1921010780 (by decide)
  have hp_14 : PowerAt 16906 1838705829 1197661385 := doubleAt hp_13 1838705829 1197661385 (by decide)
  have hp_15 : PowerAt 33812 600039881 1118344988 := doubleAt hp_14 600039881 1118344988 (by decide)
  have hp_16 : PowerAt 67625 265621707 1581574169 := oddAt hp_15 265621707 1581574169 (by decide)
  have hp_17 : PowerAt 135250 2109384483 1563898908 := doubleAt hp_16 2109384483 1563898908 (by decide)
  have hp_18 : PowerAt 270500 1794415312 1256486222 := doubleAt hp_17 1794415312 1256486222 (by decide)
  have hp_19 : PowerAt 541000 654031279 1111037234 := doubleAt hp_18 654031279 1111037234 (by decide)
  have hp_20 : PowerAt 1082001 844001190 1219139229 := oddAt hp_19 844001190 1219139229 (by decide)
  have hp_21 : PowerAt 2164002 1262333403 10604019 := doubleAt hp_20 1262333403 10604019 (by decide)
  have hp_22 : PowerAt 4328005 648247899 829179465 := oddAt hp_21 648247899 829179465 (by decide)
  have hp_23 : PowerAt 8656010 873298833 549721057 := doubleAt hp_22 873298833 549721057 (by decide)
  have hp_24 : PowerAt 17312020 185809892 280556064 := doubleAt hp_23 185809892 280556064 (by decide)
  have hp_25 : PowerAt 34624040 362834045 1018091819 := doubleAt hp_24 362834045 1018091819 (by decide)
  have hp_26 : PowerAt 69248080 421163182 1802795889 := doubleAt hp_25 421163182 1802795889 (by decide)
  have hp_27 : PowerAt 138496160 733618043 1299485270 := doubleAt hp_26 733618043 1299485270 (by decide)
  have hp_28 : PowerAt 276992320 1192640965 1733887448 := doubleAt hp_27 1192640965 1733887448 (by decide)
  have hp_29 : PowerAt 553984640 410561756 132473275 := doubleAt hp_28 410561756 132473275 (by decide)
  exact fibre 1124385 hp_29 (by decide)
theorem tGeom_0 :
    fibrePt (transferOrd ⟨0, by decide⟩) = ((410561756 : M), (132473275 : M)) ∧
    lineX (transferOrd ⟨0, by decide⟩).1 = (1890836657 : M) ∧
    lineY (transferOrd ⟨0, by decide⟩).1 = (2145921400 : M) ∧
    lineZ (transferOrd ⟨0, by decide⟩).1 = (2146435261 : M) ∧
    zNode (transferOrd ⟨0, by decide⟩).1 = (1350639110 : M) := by
  have hu : (Exchange.line (transferOrd ⟨0, by decide⟩)).val = 1124385 := by decide
  have hlo : (Exchange.line ((transferOrd ⟨0, by decide⟩).1, 0)).val = 1124384 := by decide
  have hhi : (Exchange.line ((transferOrd ⟨0, by decide⟩).1, 3)).val = 1124387 := by decide
  have hpt : fibrePt (transferOrd ⟨0, by decide⟩) = ((410561756 : M), (132473275 : M)) :=
    fibrePt_of_factored _ (by rw [hu]; exact tFact_u_0)
  have hlx : lineX (transferOrd ⟨0, by decide⟩).1 = (1890836657 : M) :=
    (lineX_of_factored _ (by rw [hlo]; exact tFact_lo_0)).trans (by decide)
  have hly : lineY (transferOrd ⟨0, by decide⟩).1 = (2145921400 : M) :=
    (lineY_of_factored _ (by rw [hhi]; exact tFact_hi_0)).trans (by decide)
  have hlz : lineZ (transferOrd ⟨0, by decide⟩).1 = (2146435261 : M) :=
    (lineZ_of_lineX _ hlx).trans (by decide)
  have hzn : zNode (transferOrd ⟨0, by decide⟩).1 = (1350639110 : M) :=
    (zNode_of_lineZ _ hlz).trans (by decide)
  exact ⟨hpt, hlx, hly, hlz, hzn⟩

private theorem tGoodRow_0 :
    GoodRow (transferOrd ⟨0, by decide⟩) (fun k => Run.hint tProof ⟨0, by decide⟩ k) := by
  have hu : (Exchange.line (transferOrd ⟨0, by decide⟩)).val = 1124385 := by decide
  have hlo : (Exchange.line ((transferOrd ⟨0, by decide⟩).1, 0)).val = 1124384 := by decide
  have hhi : (Exchange.line ((transferOrd ⟨0, by decide⟩).1, 3)).val = 1124387 := by decide
  have hw : (fun k => Run.hint tProof ⟨0, by decide⟩ k) = row 1754459881 775603739 1339185864 678108526 1715066350 := by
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

private theorem tFact_lo_1 : V2.ZK.Honest.Trial.Domain.factored 1379780 = point 1840600219 1555015187 := by
  have hp_0 : PowerAt 1 2 1268011823 := seed
  have hp_1 : PowerAt 2 7 777079998 := doubleAt hp_0 7 777079998 (by decide)
  have hp_2 : PowerAt 4 97 141701737 := doubleAt hp_1 97 141701737 (by decide)
  have hp_3 : PowerAt 8 18817 1720333214 := doubleAt hp_2 18817 1720333214 (by decide)
  have hp_4 : PowerAt 17 495401635 1386042346 := oddAt hp_3 495401635 1386042346 (by decide)
  have hp_5 : PowerAt 35 1596944750 88648184 := oddAt hp_4 1596944750 88648184 (by decide)
  have hp_6 : PowerAt 71 1729511182 267661745 := oddAt hp_5 1729511182 267661745 (by decide)
  have hp_7 : PowerAt 142 2045471800 21567742 := doubleAt hp_6 2045471800 21567742 (by decide)
  have hp_8 : PowerAt 285 1944626719 1801694631 := oddAt hp_7 1944626719 1801694631 (by decide)
  have hp_9 : PowerAt 571 953775250 127636230 := oddAt hp_8 953775250 127636230 (by decide)
  have hp_10 : PowerAt 1142 464565602 295640279 := doubleAt hp_9 464565602 295640279 (by decide)
  have hp_11 : PowerAt 2284 847410169 98165319 := doubleAt hp_10 847410169 98165319 (by decide)
  have hp_12 : PowerAt 4568 716713854 870325779 := doubleAt hp_11 716713854 870325779 (by decide)
  have hp_13 : PowerAt 9136 1751307373 1972958021 := doubleAt hp_12 1751307373 1972958021 (by decide)
  have hp_14 : PowerAt 18273 480351399 1301147494 := oddAt hp_13 480351399 1301147494 (by decide)
  have hp_15 : PowerAt 36546 1032717284 1559899393 := doubleAt hp_14 1032717284 1559899393 (by decide)
  have hp_16 : PowerAt 73093 1464613018 26315739 := oddAt hp_15 1464613018 26315739 (by decide)
  have hp_17 : PowerAt 146186 519769585 1987562450 := doubleAt hp_16 519769585 1987562450 (by decide)
  have hp_18 : PowerAt 292373 176309469 1263427832 := oddAt hp_17 176309469 1263427832 (by decide)
  have hp_19 : PowerAt 584746 263064638 286569363 := doubleAt hp_18 263064638 286569363 (by decide)
  have hp_20 : PowerAt 1169493 692762059 1151529196 := oddAt hp_19 692762059 1151529196 (by decide)
  have hp_21 : PowerAt 2338986 1535995411 1339052028 := doubleAt hp_20 1535995411 1339052028 (by decide)
  have hp_22 : PowerAt 4677972 1736184929 325910873 := doubleAt hp_21 1736184929 325910873 (by decide)
  have hp_23 : PowerAt 9355944 1115876265 1282540799 := doubleAt hp_22 1115876265 1282540799 (by decide)
  have hp_24 : PowerAt 18711888 1850113278 572831980 := doubleAt hp_23 1850113278 572831980 (by decide)
  have hp_25 : PowerAt 37423776 2111877971 2145930494 := doubleAt hp_24 2111877971 2145930494 (by decide)
  have hp_26 : PowerAt 74847552 827271992 274721415 := doubleAt hp_25 827271992 274721415 (by decide)
  have hp_27 : PowerAt 149695104 1840600219 1555015187 := doubleAt hp_26 1840600219 1555015187 (by decide)
  exact fibre 1379780 hp_27 (by decide)
private theorem tFact_hi_1 : V2.ZK.Honest.Trial.Domain.factored 1379783 = point 683405050 44578203 := by
  have hp_0 : PowerAt 1 2 1268011823 := seed
  have hp_1 : PowerAt 3 26 1840308169 := oddAt hp_0 26 1840308169 (by decide)
  have hp_2 : PowerAt 7 5042 1805511207 := oddAt hp_1 5042 1805511207 (by decide)
  have hp_3 : PowerAt 14 50843527 408652122 := doubleAt hp_2 50843527 408652122 (by decide)
  have hp_4 : PowerAt 28 1465904841 1488825434 := doubleAt hp_3 1465904841 1488825434 (by decide)
  have hp_5 : PowerAt 56 1662653600 373479491 := doubleAt hp_4 1662653600 373479491 (by decide)
  have hp_6 : PowerAt 113 1539908113 1295392627 := oddAt hp_5 1539908113 1295392627 (by decide)
  have hp_7 : PowerAt 227 881338165 1738354347 := oddAt hp_6 881338165 1738354347 (by decide)
  have hp_8 : PowerAt 455 1435998008 149405312 := oddAt hp_7 1435998008 149405312 (by decide)
  have hp_9 : PowerAt 910 1295927611 252131538 := doubleAt hp_8 1295927611 252131538 (by decide)
  have hp_10 : PowerAt 1821 2000435825 111807548 := oddAt hp_9 2000435825 111807548 (by decide)
  have hp_11 : PowerAt 3643 186433526 2009077033 := oddAt hp_10 186433526 2009077033 (by decide)
  have hp_12 : PowerAt 7286 1701834669 8300454 := doubleAt hp_11 1701834669 8300454 (by decide)
  have hp_13 : PowerAt 14572 362481171 116607091 := doubleAt hp_12 362481171 116607091 (by decide)
  have hp_14 : PowerAt 29144 2040069710 186437300 := doubleAt hp_13 2040069710 186437300 (by decide)
  have hp_15 : PowerAt 58288 1367715547 580398351 := doubleAt hp_14 1367715547 580398351 (by decide)
  have hp_16 : PowerAt 116577 583373228 1423864885 := oddAt hp_15 583373228 1423864885 (by decide)
  have hp_17 : PowerAt 233154 2115822539 641621214 := doubleAt hp_16 2115822539 641621214 (by decide)
  have hp_18 : PowerAt 466309 99535610 1075450253 := oddAt hp_17 99535610 1075450253 (by decide)
  have hp_19 : PowerAt 932618 471581430 12189953 := doubleAt hp_18 471581430 12189953 (by decide)
  have hp_20 : PowerAt 1865237 1850426375 1128883954 := oddAt hp_19 1850426375 1128883954 (by decide)
  have hp_21 : PowerAt 3730474 577667774 1786084278 := doubleAt hp_20 577667774 1786084278 (by decide)
  have hp_22 : PowerAt 7460949 2006350116 1770336201 := oddAt hp_21 2006350116 1770336201 (by decide)
  have hp_23 : PowerAt 14921898 779816551 928591686 := doubleAt hp_22 779816551 928591686 (by decide)
  have hp_24 : PowerAt 29843796 1498721328 140916778 := doubleAt hp_23 1498721328 140916778 (by decide)
  have hp_25 : PowerAt 59687592 592511211 488030877 := doubleAt hp_24 592511211 488030877 (by decide)
  have hp_26 : PowerAt 119375184 1089122040 221286373 := doubleAt hp_25 1089122040 221286373 (by decide)
  have hp_27 : PowerAt 238750368 1808063232 766969138 := doubleAt hp_26 1808063232 766969138 (by decide)
  have hp_28 : PowerAt 477500736 1546295752 812524958 := doubleAt hp_27 1546295752 812524958 (by decide)
  have hp_29 : PowerAt 955001472 683405050 44578203 := doubleAt hp_28 683405050 44578203 (by decide)
  exact fibre 1379783 hp_29 (by decide)
private theorem tFact_u_1 : V2.ZK.Honest.Trial.Domain.factored 1379781 = point 1555015187 306883428 := by
  have hp_0 : PowerAt 1 2 1268011823 := seed
  have hp_1 : PowerAt 2 7 777079998 := doubleAt hp_0 7 777079998 (by decide)
  have hp_2 : PowerAt 5 362 873982426 := oddAt hp_1 362 873982426 (by decide)
  have hp_3 : PowerAt 10 262087 1403084206 := doubleAt hp_2 262087 1403084206 (by decide)
  have hp_4 : PowerAt 20 2087721376 798589519 := doubleAt hp_3 2087721376 798589519 (by decide)
  have hp_5 : PowerAt 40 1326739366 1694702828 := doubleAt hp_4 1326739366 1694702828 (by decide)
  have hp_6 : PowerAt 81 1283630603 1419035398 := oddAt hp_5 1283630603 1419035398 (by decide)
  have hp_7 : PowerAt 163 1027654423 1354925944 := oddAt hp_6 1027654423 1354925944 (by decide)
  have hp_8 : PowerAt 327 1737134773 1303677580 := oddAt hp_7 1737134773 1303677580 (by decide)
  have hp_9 : PowerAt 654 1911626802 1408919644 := doubleAt hp_8 1911626802 1408919644 (by decide)
  have hp_10 : PowerAt 1309 1026208386 799939292 := oddAt hp_9 1026208386 799939292 (by decide)
  have hp_11 : PowerAt 2619 264965181 1264755288 := oddAt hp_10 264965181 1264755288 (by decide)
  have hp_12 : PowerAt 5238 579682047 107210562 := doubleAt hp_11 579682047 107210562 (by decide)
  have hp_13 : PowerAt 10476 1937002153 1764874938 := doubleAt hp_12 1937002153 1764874938 (by decide)
  have hp_14 : PowerAt 20952 1055761711 1467015746 := doubleAt hp_13 1055761711 1467015746 (by decide)
  have hp_15 : PowerAt 41904 1293361081 1531589409 := doubleAt hp_14 1293361081 1531589409 (by decide)
  have hp_16 : PowerAt 83809 1862797655 32520195 := oddAt hp_15 1862797655 32520195 (by decide)
  have hp_17 : PowerAt 167618 1345214602 1388521342 := doubleAt hp_16 1345214602 1388521342 (by decide)
  have hp_18 : PowerAt 335237 1174263157 505808065 := oddAt hp_17 1174263157 505808065 (by decide)
  have hp_19 : PowerAt 670474 654774772 1662784098 := doubleAt hp_18 654774772 1662784098 (by decide)
  have hp_20 : PowerAt 1340949 1263589146 2020267662 := oddAt hp_19 1263589146 2020267662 (by decide)
  have hp_21 : PowerAt 2681898 446380937 1149986443 := doubleAt hp_20 446380937 1149986443 (by decide)
  have hp_22 : PowerAt 5363797 1709196976 472128392 := oddAt hp_21 1709196976 472128392 (by decide)
  have hp_23 : PowerAt 10727594 1899258634 461362152 := doubleAt hp_22 1899258634 461362152 (by decide)
  have hp_24 : PowerAt 21455188 889102693 449196720 := doubleAt hp_23 889102693 449196720 (by decide)
  have hp_25 : PowerAt 42910376 272244488 395374125 := doubleAt hp_24 272244488 395374125 (by decide)
  have hp_26 : PowerAt 85820752 719529163 622553888 := doubleAt hp_25 719529163 622553888 (by decide)
  have hp_27 : PowerAt 171641504 1599387748 591041954 := doubleAt hp_26 1599387748 591041954 (by decide)
  have hp_28 : PowerAt 343283008 182436271 1604804368 := doubleAt hp_27 182436271 1604804368 (by decide)
  have hp_29 : PowerAt 686566016 1555015187 306883428 := doubleAt hp_28 1555015187 306883428 (by decide)
  exact fibre 1379781 hp_29 (by decide)
theorem tGeom_1 :
    fibrePt (transferOrd ⟨1, by decide⟩) = ((1555015187 : M), (306883428 : M)) ∧
    lineX (transferOrd ⟨1, by decide⟩).1 = (911725989 : M) ∧
    lineY (transferOrd ⟨1, by decide⟩).1 = (1519430363 : M) ∧
    lineZ (transferOrd ⟨1, by decide⟩).1 = (923314627 : M) ∧
    zNode (transferOrd ⟨1, by decide⟩).1 = (1557723652 : M) := by
  have hu : (Exchange.line (transferOrd ⟨1, by decide⟩)).val = 1379781 := by decide
  have hlo : (Exchange.line ((transferOrd ⟨1, by decide⟩).1, 0)).val = 1379780 := by decide
  have hhi : (Exchange.line ((transferOrd ⟨1, by decide⟩).1, 3)).val = 1379783 := by decide
  have hpt : fibrePt (transferOrd ⟨1, by decide⟩) = ((1555015187 : M), (306883428 : M)) :=
    fibrePt_of_factored _ (by rw [hu]; exact tFact_u_1)
  have hlx : lineX (transferOrd ⟨1, by decide⟩).1 = (911725989 : M) :=
    (lineX_of_factored _ (by rw [hlo]; exact tFact_lo_1)).trans (by decide)
  have hly : lineY (transferOrd ⟨1, by decide⟩).1 = (1519430363 : M) :=
    (lineY_of_factored _ (by rw [hhi]; exact tFact_hi_1)).trans (by decide)
  have hlz : lineZ (transferOrd ⟨1, by decide⟩).1 = (923314627 : M) :=
    (lineZ_of_lineX _ hlx).trans (by decide)
  have hzn : zNode (transferOrd ⟨1, by decide⟩).1 = (1557723652 : M) :=
    (zNode_of_lineZ _ hlz).trans (by decide)
  exact ⟨hpt, hlx, hly, hlz, hzn⟩

private theorem tGoodRow_1 :
    GoodRow (transferOrd ⟨1, by decide⟩) (fun k => Run.hint tProof ⟨1, by decide⟩ k) := by
  have hu : (Exchange.line (transferOrd ⟨1, by decide⟩)).val = 1379781 := by decide
  have hlo : (Exchange.line ((transferOrd ⟨1, by decide⟩).1, 0)).val = 1379780 := by decide
  have hhi : (Exchange.line ((transferOrd ⟨1, by decide⟩).1, 3)).val = 1379783 := by decide
  have hw : (fun k => Run.hint tProof ⟨1, by decide⟩ k) = row 537188749 984464820 1846516335 243162205 448229076 := by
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

private theorem tFact_lo_2 : V2.ZK.Honest.Trial.Domain.factored 1500704 = point 1212021694 465890409 := by
  have hp_0 : PowerAt 1 2 1268011823 := seed
  have hp_1 : PowerAt 2 7 777079998 := doubleAt hp_0 7 777079998 (by decide)
  have hp_2 : PowerAt 4 97 141701737 := doubleAt hp_1 97 141701737 (by decide)
  have hp_3 : PowerAt 8 18817 1720333214 := doubleAt hp_2 18817 1720333214 (by decide)
  have hp_4 : PowerAt 17 495401635 1386042346 := oddAt hp_3 495401635 1386042346 (by decide)
  have hp_5 : PowerAt 35 1596944750 88648184 := oddAt hp_4 1596944750 88648184 (by decide)
  have hp_6 : PowerAt 70 115184242 829081638 := doubleAt hp_5 115184242 829081638 (by decide)
  have hp_7 : PowerAt 140 166789141 776909418 := doubleAt hp_6 166789141 776909418 (by decide)
  have hp_8 : PowerAt 281 40358786 1014147237 := oddAt hp_7 40358786 1014147237 (by decide)
  have hp_9 : PowerAt 563 57974752 430185989 := oddAt hp_8 57974752 430185989 (by decide)
  have hp_10 : PowerAt 1127 2060290496 900249612 := oddAt hp_9 2060290496 900249612 (by decide)
  have hp_11 : PowerAt 2254 987779396 742317251 := doubleAt hp_10 987779396 742317251 (by decide)
  have hp_12 : PowerAt 4509 1678323070 1983028514 := oddAt hp_11 1678323070 1983028514 (by decide)
  have hp_13 : PowerAt 9019 1594061606 2065637287 := oddAt hp_12 1594061606 2065637287 (by decide)
  have hp_14 : PowerAt 18038 1114411344 1784694155 := doubleAt hp_13 1114411344 1784694155 (by decide)
  have hp_15 : PowerAt 36077 1458580486 1206326230 := oddAt hp_14 1458580486 1206326230 (by decide)
  have hp_16 : PowerAt 72154 733813730 680711344 := doubleAt hp_15 733813730 680711344 (by decide)
  have hp_17 : PowerAt 144309 1764887139 382678326 := oddAt hp_16 1764887139 382678326 (by decide)
  have hp_18 : PowerAt 288618 924327367 251734182 := doubleAt hp_17 924327367 251734182 (by decide)
  have hp_19 : PowerAt 577236 1694162341 386757741 := doubleAt hp_18 1694162341 386757741 (by decide)
  have hp_20 : PowerAt 1154472 1000891564 597666001 := doubleAt hp_19 1000891564 597666001 (by decide)
  have hp_21 : PowerAt 2308944 1514789837 603130781 := doubleAt hp_20 1514789837 603130781 (by decide)
  have hp_22 : PowerAt 4617888 1990513598 526417015 := doubleAt hp_21 1990513598 526417015 (by decide)
  have hp_23 : PowerAt 9235776 555153237 117940014 := doubleAt hp_22 555153237 117940014 (by decide)
  have hp_24 : PowerAt 18471552 1212021694 465890409 := doubleAt hp_23 1212021694 465890409 (by decide)
  exact fibre 1500704 hp_24 (by decide)
private theorem tFact_hi_2 : V2.ZK.Honest.Trial.Domain.factored 1500707 = point 2018857862 200023037 := by
  have hp_0 : PowerAt 1 2 1268011823 := seed
  have hp_1 : PowerAt 3 26 1840308169 := oddAt hp_0 26 1840308169 (by decide)
  have hp_2 : PowerAt 6 1351 1206744320 := doubleAt hp_1 1351 1206744320 (by decide)
  have hp_3 : PowerAt 12 3650401 742976494 := doubleAt hp_2 3650401 742976494 (by decide)
  have hp_4 : PowerAt 24 582862331 1771841829 := doubleAt hp_3 582862331 1771841829 (by decide)
  have hp_5 : PowerAt 49 173329971 658630173 := oddAt hp_4 173329971 658630173 (by decide)
  have hp_6 : PowerAt 98 1757883680 2146872443 := doubleAt hp_5 1757883680 2146872443 (by decide)
  have hp_7 : PowerAt 196 183649925 520581699 := doubleAt hp_6 183649925 520581699 (by decide)
  have hp_8 : PowerAt 392 396447072 406060497 := doubleAt hp_7 396447072 406060497 (by decide)
  have hp_9 : PowerAt 785 989630113 528629568 := oddAt hp_8 989630113 528629568 (by decide)
  have hp_10 : PowerAt 1571 915338440 775805412 := oddAt hp_9 915338440 775805412 (by decide)
  have hp_11 : PowerAt 3142 1583232226 945458736 := doubleAt hp_10 1583232226 945458736 (by decide)
  have hp_12 : PowerAt 6284 1022260491 1207861544 := doubleAt hp_11 1022260491 1207861544 (by decide)
  have hp_13 : PowerAt 12569 332050613 148285903 := oddAt hp_12 332050613 148285903 (by decide)
  have hp_14 : PowerAt 25139 275392905 1067802107 := oddAt hp_13 275392905 1067802107 (by decide)
  have hp_15 : PowerAt 50279 22934578 1924483727 := oddAt hp_14 22934578 1924483727 (by decide)
  have hp_16 : PowerAt 100558 1921920277 826995235 := doubleAt hp_15 1921920277 826995235 (by decide)
  have hp_17 : PowerAt 201117 910176013 2097720765 := oddAt hp_16 910176013 2097720765 (by decide)
  have hp_18 : PowerAt 402235 1857646019 1484000110 := oddAt hp_17 1857646019 1484000110 (by decide)
  have hp_19 : PowerAt 804470 224053152 948490334 := doubleAt hp_18 224053152 948490334 (by decide)
  have hp_20 : PowerAt 1608941 343663956 1372463093 := oddAt hp_19 343663956 1372463093 (by decide)
  have hp_21 : PowerAt 3217882 517809740 202248715 := doubleAt hp_20 517809740 202248715 (by decide)
  have hp_22 : PowerAt 6435765 941973335 1608413993 := oddAt hp_21 941973335 1608413993 (by decide)
  have hp_23 : PowerAt 12871530 915463116 1352619021 := doubleAt hp_22 915463116 1352619021 (by decide)
  have hp_24 : PowerAt 25743060 1391661031 1729699074 := doubleAt hp_23 1391661031 1729699074 (by decide)
  have hp_25 : PowerAt 51486120 1183856830 1612992447 := doubleAt hp_24 1183856830 1612992447 (by decide)
  have hp_26 : PowerAt 102972240 1651776294 766135726 := doubleAt hp_25 1651776294 766135726 (by decide)
  have hp_27 : PowerAt 205944480 35027215 1591829158 := doubleAt hp_26 35027215 1591829158 (by decide)
  have hp_28 : PowerAt 411888960 129486134 1028315003 := doubleAt hp_27 129486134 1028315003 (by decide)
  have hp_29 : PowerAt 823777920 2018857862 200023037 := doubleAt hp_28 2018857862 200023037 (by decide)
  exact fibre 1500707 hp_29 (by decide)
private theorem tFact_u_2 : V2.ZK.Honest.Trial.Domain.factored 1500705 = point 465890409 935461953 := by
  have hp_0 : PowerAt 1 2 1268011823 := seed
  have hp_1 : PowerAt 2 7 777079998 := doubleAt hp_0 7 777079998 (by decide)
  have hp_2 : PowerAt 4 97 141701737 := doubleAt hp_1 97 141701737 (by decide)
  have hp_3 : PowerAt 8 18817 1720333214 := doubleAt hp_2 18817 1720333214 (by decide)
  have hp_4 : PowerAt 16 708158977 683185920 := doubleAt hp_3 708158977 683185920 (by decide)
  have hp_5 : PowerAt 33 1913739346 534400073 := oddAt hp_4 1913739346 534400073 (by decide)
  have hp_6 : PowerAt 66 235324384 1522698391 := doubleAt hp_5 235324384 1522698391 (by decide)
  have hp_7 : PowerAt 132 198245992 796735524 := doubleAt hp_6 198245992 796735524 (by decide)
  have hp_8 : PowerAt 264 768841324 1818863266 := doubleAt hp_7 768841324 1818863266 (by decide)
  have hp_9 : PowerAt 529 517010667 1375025441 := oddAt hp_8 517010667 1375025441 (by decide)
  have hp_10 : PowerAt 1059 1726981106 344279738 := oddAt hp_9 1726981106 344279738 (by decide)
  have hp_11 : PowerAt 2118 1665367401 1769433364 := doubleAt hp_10 1665367401 1769433364 (by decide)
  have hp_12 : PowerAt 4236 1254128970 1016965280 := doubleAt hp_11 1254128970 1016965280 (by decide)
  have hp_13 : PowerAt 8473 1197565608 294074511 := oddAt hp_12 1197565608 294074511 (by decide)
  have hp_14 : PowerAt 16947 861856657 1877599558 := oddAt hp_13 861856657 1877599558 (by decide)
  have hp_15 : PowerAt 33895 1462173640 1081895269 := oddAt hp_14 1462173640 1081895269 (by decide)
  have hp_16 : PowerAt 67790 881735595 1680363181 := doubleAt hp_15 881735595 1680363181 (by decide)
  have hp_17 : PowerAt 135581 1310912678 1328472864 := oddAt hp_16 1310912678 1328472864 (by decide)
  have hp_18 : PowerAt 271163 1291306663 1558017219 := oddAt hp_17 1291306663 1558017219 (by decide)
  have hp_19 : PowerAt 542326 224508146 1099201536 := doubleAt hp_18 224508146 1099201536 (by decide)
  have hp_20 : PowerAt 1084653 655046969 1107695828 := oddAt hp_19 655046969 1107695828 (by decide)
  have hp_21 : PowerAt 2169306 1127386390 4506014 := doubleAt hp_20 1127386390 4506014 (by decide)
  have hp_22 : PowerAt 4338613 427539896 1214252254 := oddAt hp_21 427539896 1214252254 (by decide)
  have hp_23 : PowerAt 8677226 553124854 2002533403 := doubleAt hp_22 553124854 2002533403 (by decide)
  have hp_24 : PowerAt 17354452 1784358363 7917758 := doubleAt hp_23 1784358363 7917758 (by decide)
  have hp_25 : PowerAt 34708904 1196720615 2062079710 := doubleAt hp_24 1196720615 2062079710 (by decide)
  have hp_26 : PowerAt 69417808 377826480 661395990 := doubleAt hp_25 377826480 661395990 (by decide)
  have hp_27 : PowerAt 138835616 1967560149 1314299748 := doubleAt hp_26 1967560149 1314299748 (by decide)
  have hp_28 : PowerAt 277671232 1262594078 1408001520 := doubleAt hp_27 1262594078 1408001520 (by decide)
  have hp_29 : PowerAt 555342464 465890409 935461953 := doubleAt hp_28 465890409 935461953 (by decide)
  exact fibre 1500705 hp_29 (by decide)
theorem tGeom_2 :
    fibrePt (transferOrd ⟨2, by decide⟩) = ((465890409 : M), (935461953 : M)) ∧
    lineX (transferOrd ⟨2, by decide⟩).1 = (1908405370 : M) ∧
    lineY (transferOrd ⟨2, by decide⟩).1 = (1186512705 : M) ∧
    lineZ (transferOrd ⟨2, by decide⟩).1 = (557165394 : M) ∧
    zNode (transferOrd ⟨2, by decide⟩).1 = (510710325 : M) := by
  have hu : (Exchange.line (transferOrd ⟨2, by decide⟩)).val = 1500705 := by decide
  have hlo : (Exchange.line ((transferOrd ⟨2, by decide⟩).1, 0)).val = 1500704 := by decide
  have hhi : (Exchange.line ((transferOrd ⟨2, by decide⟩).1, 3)).val = 1500707 := by decide
  have hpt : fibrePt (transferOrd ⟨2, by decide⟩) = ((465890409 : M), (935461953 : M)) :=
    fibrePt_of_factored _ (by rw [hu]; exact tFact_u_2)
  have hlx : lineX (transferOrd ⟨2, by decide⟩).1 = (1908405370 : M) :=
    (lineX_of_factored _ (by rw [hlo]; exact tFact_lo_2)).trans (by decide)
  have hly : lineY (transferOrd ⟨2, by decide⟩).1 = (1186512705 : M) :=
    (lineY_of_factored _ (by rw [hhi]; exact tFact_hi_2)).trans (by decide)
  have hlz : lineZ (transferOrd ⟨2, by decide⟩).1 = (557165394 : M) :=
    (lineZ_of_lineX _ hlx).trans (by decide)
  have hzn : zNode (transferOrd ⟨2, by decide⟩).1 = (510710325 : M) :=
    (zNode_of_lineZ _ hlz).trans (by decide)
  exact ⟨hpt, hlx, hly, hlz, hzn⟩

private theorem tGoodRow_2 :
    GoodRow (transferOrd ⟨2, by decide⟩) (fun k => Run.hint tProof ⟨2, by decide⟩ k) := by
  have hu : (Exchange.line (transferOrd ⟨2, by decide⟩)).val = 1500705 := by decide
  have hlo : (Exchange.line ((transferOrd ⟨2, by decide⟩).1, 0)).val = 1500704 := by decide
  have hhi : (Exchange.line ((transferOrd ⟨2, by decide⟩).1, 3)).val = 1500707 := by decide
  have hw : (fun k => Run.hint tProof ⟨2, by decide⟩ k) = row 311272653 2118774716 1037480028 1775355814 1868220876 := by
    funext k; fin_cases k
    · exact tHints_2.1
    · exact tHints_2.2.1
    · exact tHints_2.2.2.1
    · exact tHints_2.2.2.2.1
    · exact tHints_2.2.2.2.2
  rw [hw]
  refine verifyRow (transferOrd ⟨2, by decide⟩) _ (by rw [hu]; exact tFact_u_2)
    (by rw [hlo]; exact tFact_lo_2) (by rw [hhi]; exact tFact_hi_2) ?_
  intro k; fin_cases k <;> exact ⟨by decide, by decide⟩

private theorem tFact_lo_3 : V2.ZK.Honest.Trial.Domain.factored 1989120 = point 614278595 584863370 := by
  have hp_0 : PowerAt 1 2 1268011823 := seed
  have hp_1 : PowerAt 2 7 777079998 := doubleAt hp_0 7 777079998 (by decide)
  have hp_2 : PowerAt 5 362 873982426 := oddAt hp_1 362 873982426 (by decide)
  have hp_3 : PowerAt 11 978122 536515175 := oddAt hp_2 978122 536515175 (by decide)
  have hp_4 : PowerAt 22 37364290 2024302508 := doubleAt hp_3 37364290 2024302508 (by decide)
  have hp_5 : PowerAt 45 1184649672 663036851 := oddAt hp_4 1184649672 663036851 (by decide)
  have hp_6 : PowerAt 90 430426420 308360131 := doubleAt hp_5 430426420 308360131 (by decide)
  have hp_7 : PowerAt 180 440283696 1083008219 := doubleAt hp_6 440283696 1083008219 (by decide)
  have hp_8 : PowerAt 361 669084783 186474006 := oddAt hp_7 669084783 186474006 (by decide)
  have hp_9 : PowerAt 723 1662842518 1828353588 := oddAt hp_8 1662842518 1828353588 (by decide)
  have hp_10 : PowerAt 1447 1014682784 1430459972 := oddAt hp_9 1014682784 1430459972 (by decide)
  have hp_11 : PowerAt 2895 1712730535 873416292 := oddAt hp_10 1712730535 873416292 (by decide)
  have hp_12 : PowerAt 5790 1870756824 1629127755 := doubleAt hp_11 1870756824 1629127755 (by decide)
  have hp_13 : PowerAt 11581 1568153316 744162938 := oddAt hp_12 1568153316 744162938 (by decide)
  have hp_14 : PowerAt 23162 1266053466 1322231502 := doubleAt hp_13 1266053466 1322231502 (by decide)
  have hp_15 : PowerAt 46324 860593189 303584963 := doubleAt hp_14 860593189 303584963 (by decide)
  have hp_16 : PowerAt 92648 1592988895 2072609324 := doubleAt hp_15 1592988895 2072609324 (by decide)
  have hp_17 : PowerAt 185296 1459150099 1555486269 := doubleAt hp_16 1459150099 1555486269 (by decide)
  have hp_18 : PowerAt 370592 631519401 20403122 := doubleAt hp_17 631519401 20403122 (by decide)
  have hp_19 : PowerAt 741184 340280839 7437377 := doubleAt hp_18 340280839 7437377 (by decide)
  have hp_20 : PowerAt 1482368 614278595 584863370 := doubleAt hp_19 614278595 584863370 (by decide)
  exact fibre 1989120 hp_20 (by decide)
private theorem tFact_hi_3 : V2.ZK.Honest.Trial.Domain.factored 1989123 = point 342064703 1171863686 := by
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
  have hp_10 : PowerAt 1538 1607632995 79473897 := doubleAt hp_9 1607632995 79473897 (by decide)
  have hp_11 : PowerAt 3077 993196682 1235882958 := oddAt hp_10 993196682 1235882958 (by decide)
  have hp_12 : PowerAt 6155 1587768157 2039363844 := oddAt hp_11 1587768157 2039363844 (by decide)
  have hp_13 : PowerAt 12310 1859873850 1943407306 := doubleAt hp_12 1859873850 1943407306 (by decide)
  have hp_14 : PowerAt 24621 943872637 707577938 := oddAt hp_13 943872637 707577938 (by decide)
  have hp_15 : PowerAt 49242 575972663 2079338795 := doubleAt hp_14 575972663 2079338795 (by decide)
  have hp_16 : PowerAt 98484 2010792734 1397363659 := doubleAt hp_15 2010792734 1397363659 (by decide)
  have hp_17 : PowerAt 196969 1982814361 445325134 := oddAt hp_16 1982814361 445325134 (by decide)
  have hp_18 : PowerAt 393939 348634328 96600144 := oddAt hp_17 348634328 96600144 (by decide)
  have hp_19 : PowerAt 787879 392057172 428871888 := oddAt hp_18 392057172 428871888 (by decide)
  have hp_20 : PowerAt 1575759 701888843 959972743 := oddAt hp_19 701888843 959972743 (by decide)
  have hp_21 : PowerAt 3151518 981134012 396430328 := doubleAt hp_20 981134012 396430328 (by decide)
  have hp_22 : PowerAt 6303037 1558752194 1776736949 := oddAt hp_21 1558752194 1776736949 (by decide)
  have hp_23 : PowerAt 12606074 1822013876 64889800 := doubleAt hp_22 1822013876 64889800 (by decide)
  have hp_24 : PowerAt 25212148 2013499677 196708328 := doubleAt hp_23 2013499677 196708328 (by decide)
  have hp_25 : PowerAt 50424296 854399730 426385579 := doubleAt hp_24 854399730 426385579 (by decide)
  have hp_26 : PowerAt 100848592 106562061 2015334533 := doubleAt hp_25 106562061 2015334533 (by decide)
  have hp_27 : PowerAt 201697184 452053065 384214859 := doubleAt hp_26 452053065 384214859 (by decide)
  have hp_28 : PowerAt 403394368 530599367 902484213 := doubleAt hp_27 530599367 902484213 (by decide)
  have hp_29 : PowerAt 806788736 342064703 1171863686 := doubleAt hp_28 342064703 1171863686 (by decide)
  exact fibre 1989123 hp_29 (by decide)
theorem tGeom_3 :
    fibrePt (transferOrd ⟨3, by decide⟩) = ((342064703 : M), (1171863686 : M)) ∧
    lineX (transferOrd ⟨3, by decide⟩).1 = (1920086377 : M) ∧
    lineY (transferOrd ⟨3, by decide⟩).1 = (2088169619 : M) ∧
    lineZ (transferOrd ⟨3, by decide⟩).1 = (1791120872 : M) ∧
    zNode (transferOrd ⟨3, by decide⟩).1 = (318623530 : M) := by
  have hu : (Exchange.line (transferOrd ⟨3, by decide⟩)).val = 1989123 := by decide
  have hlo : (Exchange.line ((transferOrd ⟨3, by decide⟩).1, 0)).val = 1989120 := by decide
  have hhi : (Exchange.line ((transferOrd ⟨3, by decide⟩).1, 3)).val = 1989123 := by decide
  have hpt : fibrePt (transferOrd ⟨3, by decide⟩) = ((342064703 : M), (1171863686 : M)) :=
    fibrePt_of_factored _ (by rw [hu]; exact tFact_hi_3)
  have hlx : lineX (transferOrd ⟨3, by decide⟩).1 = (1920086377 : M) :=
    (lineX_of_factored _ (by rw [hlo]; exact tFact_lo_3)).trans (by decide)
  have hly : lineY (transferOrd ⟨3, by decide⟩).1 = (2088169619 : M) :=
    (lineY_of_factored _ (by rw [hhi]; exact tFact_hi_3)).trans (by decide)
  have hlz : lineZ (transferOrd ⟨3, by decide⟩).1 = (1791120872 : M) :=
    (lineZ_of_lineX _ hlx).trans (by decide)
  have hzn : zNode (transferOrd ⟨3, by decide⟩).1 = (318623530 : M) :=
    (zNode_of_lineZ _ hlz).trans (by decide)
  exact ⟨hpt, hlx, hly, hlz, hzn⟩

private theorem tGoodRow_3 :
    GoodRow (transferOrd ⟨3, by decide⟩) (fun k => Run.hint tProof ⟨3, by decide⟩ k) := by
  have hu : (Exchange.line (transferOrd ⟨3, by decide⟩)).val = 1989123 := by decide
  have hlo : (Exchange.line ((transferOrd ⟨3, by decide⟩).1, 0)).val = 1989120 := by decide
  have hhi : (Exchange.line ((transferOrd ⟨3, by decide⟩).1, 3)).val = 1989123 := by decide
  have hw : (fun k => Run.hint tProof ⟨3, by decide⟩ k) = row 419665980 1982359132 2050288003 61156695 1401278410 := by
    funext k; fin_cases k
    · exact tHints_3.1
    · exact tHints_3.2.1
    · exact tHints_3.2.2.1
    · exact tHints_3.2.2.2.1
    · exact tHints_3.2.2.2.2
  rw [hw]
  refine verifyRow (transferOrd ⟨3, by decide⟩) _ (by rw [hu]; exact tFact_hi_3)
    (by rw [hlo]; exact tFact_lo_3) (by rw [hhi]; exact tFact_hi_3) ?_
  intro k; fin_cases k <;> exact ⟨by decide, by decide⟩

private theorem tFact_lo_4 : V2.ZK.Honest.Trial.Domain.factored 748932 = point 1188487561 1922205069 := by
  have hp_0 : PowerAt 1 2 1268011823 := seed
  have hp_1 : PowerAt 2 7 777079998 := doubleAt hp_0 7 777079998 (by decide)
  have hp_2 : PowerAt 4 97 141701737 := doubleAt hp_1 97 141701737 (by decide)
  have hp_3 : PowerAt 8 18817 1720333214 := doubleAt hp_2 18817 1720333214 (by decide)
  have hp_4 : PowerAt 16 708158977 683185920 := doubleAt hp_3 708158977 683185920 (by decide)
  have hp_5 : PowerAt 33 1913739346 534400073 := oddAt hp_4 1913739346 534400073 (by decide)
  have hp_6 : PowerAt 67 1982486292 1611456260 := oddAt hp_5 1982486292 1611456260 (by decide)
  have hp_7 : PowerAt 134 445214781 1346295538 := doubleAt hp_6 445214781 1346295538 (by decide)
  have hp_8 : PowerAt 269 1172582534 1842776856 := oddAt hp_7 1172582534 1842776856 (by decide)
  have hp_9 : PowerAt 539 1449871167 1289356824 := oddAt hp_8 1449871167 1289356824 (by decide)
  have hp_10 : PowerAt 1078 1638729293 1652955664 := doubleAt hp_9 1638729293 1652955664 (by decide)
  have hp_11 : PowerAt 2157 164220341 411437412 := oddAt hp_10 164220341 411437412 (by decide)
  have hp_12 : PowerAt 4315 1098611651 1128719636 := oddAt hp_11 1098611651 1128719636 (by decide)
  have hp_13 : PowerAt 8630 560836278 741344122 := doubleAt hp_12 560836278 741344122 (by decide)
  have hp_14 : PowerAt 17261 63358775 1149879139 := oddAt hp_13 63358775 1149879139 (by decide)
  have hp_15 : PowerAt 34523 768119827 897552405 := oddAt hp_14 768119827 897552405 (by decide)
  have hp_16 : PowerAt 69046 1668052906 412944086 := doubleAt hp_15 1668052906 412944086 (by decide)
  have hp_17 : PowerAt 138093 204406571 487525307 := oddAt hp_16 204406571 487525307 (by decide)
  have hp_18 : PowerAt 276186 1978082467 19440561 := doubleAt hp_17 1978082467 19440561 (by decide)
  have hp_19 : PowerAt 552372 470081619 492484094 := doubleAt hp_18 470081619 492484094 (by decide)
  have hp_20 : PowerAt 1104745 1547221291 1634581605 := oddAt hp_19 1547221291 1634581605 (by decide)
  have hp_21 : PowerAt 2209490 1717674259 1706777767 := doubleAt hp_20 1717674259 1706777767 (by decide)
  have hp_22 : PowerAt 4418980 1464177964 832936567 := doubleAt hp_21 1464177964 832936567 (by decide)
  have hp_23 : PowerAt 8837960 1212807254 1083488036 := doubleAt hp_22 1212807254 1083488036 (by decide)
  have hp_24 : PowerAt 17675920 898383367 37404273 := doubleAt hp_23 898383367 37404273 (by decide)
  have hp_25 : PowerAt 35351840 1177305708 720023181 := doubleAt hp_24 1177305708 720023181 (by decide)
  have hp_26 : PowerAt 70703680 967355143 59398085 := doubleAt hp_25 967355143 59398085 (by decide)
  have hp_27 : PowerAt 141407360 1188487561 1922205069 := doubleAt hp_26 1188487561 1922205069 (by decide)
  exact fibre 748932 hp_27 (by decide)
private theorem tFact_hi_4 : V2.ZK.Honest.Trial.Domain.factored 748935 = point 1375873979 1282688662 := by
  have hp_0 : PowerAt 1 2 1268011823 := seed
  have hp_1 : PowerAt 3 26 1840308169 := oddAt hp_0 26 1840308169 (by decide)
  have hp_2 : PowerAt 7 5042 1805511207 := oddAt hp_1 5042 1805511207 (by decide)
  have hp_3 : PowerAt 14 50843527 408652122 := doubleAt hp_2 50843527 408652122 (by decide)
  have hp_4 : PowerAt 28 1465904841 1488825434 := doubleAt hp_3 1465904841 1488825434 (by decide)
  have hp_5 : PowerAt 56 1662653600 373479491 := doubleAt hp_4 1662653600 373479491 (by decide)
  have hp_6 : PowerAt 112 2110227055 661472412 := doubleAt hp_5 2110227055 661472412 (by decide)
  have hp_7 : PowerAt 225 601212348 1809065373 := oddAt hp_6 601212348 1809065373 (by decide)
  have hp_8 : PowerAt 451 776527048 209936995 := oddAt hp_7 776527048 209936995 (by decide)
  have hp_9 : PowerAt 902 1061800146 1394643040 := doubleAt hp_8 1061800146 1394643040 (by decide)
  have hp_10 : PowerAt 1805 1246650706 1469587148 := oddAt hp_9 1246650706 1469587148 (by decide)
  have hp_11 : PowerAt 3611 1719732763 1374928459 := oddAt hp_10 1719732763 1374928459 (by decide)
  have hp_12 : PowerAt 7222 191140373 1663021910 := doubleAt hp_11 191140373 1663021910 (by decide)
  have hp_13 : PowerAt 14445 1955326499 278826093 := oddAt hp_12 1955326499 278826093 (by decide)
  have hp_14 : PowerAt 28891 1089670340 990902038 := oddAt hp_13 1089670340 990902038 (by decide)
  have hp_15 : PowerAt 57782 996122796 1062251820 := doubleAt hp_14 996122796 1062251820 (by decide)
  have hp_16 : PowerAt 115565 579087965 1683711229 := oddAt hp_15 579087965 1683711229 (by decide)
  have hp_17 : PowerAt 231131 765596617 377872925 := oddAt hp_16 765596617 377872925 (by decide)
  have hp_18 : PowerAt 462262 207646184 747670625 := doubleAt hp_17 207646184 747670625 (by decide)
  have hp_19 : PowerAt 924525 2125438380 666950123 := oddAt hp_18 2125438380 666950123 (by decide)
  have hp_20 : PowerAt 1849050 2135832025 141153299 := doubleAt hp_19 2135832025 141153299 (by decide)
  have hp_21 : PowerAt 3698100 1348069675 998879002 := doubleAt hp_20 1348069675 998879002 (by decide)
  have hp_22 : PowerAt 7396201 1825542496 1323808321 := oddAt hp_21 1825542496 1323808321 (by decide)
  have hp_23 : PowerAt 14792402 278590422 1166229243 := doubleAt hp_22 278590422 1166229243 (by decide)
  have hp_24 : PowerAt 29584804 264167131 419621385 := doubleAt hp_23 264167131 419621385 (by decide)
  have hp_25 : PowerAt 59169608 1980289125 1382501886 := doubleAt hp_24 1980289125 1382501886 (by decide)
  have hp_26 : PowerAt 118339216 1905856861 68819829 := doubleAt hp_25 1905856861 68819829 (by decide)
  have hp_27 : PowerAt 236678432 38857466 364864771 := doubleAt hp_26 38857466 364864771 (by decide)
  have hp_28 : PowerAt 473356864 938569029 220479515 := doubleAt hp_27 938569029 220479515 (by decide)
  have hp_29 : PowerAt 946713728 1375873979 1282688662 := doubleAt hp_28 1375873979 1282688662 (by decide)
  exact fibre 748935 hp_29 (by decide)
theorem tGeom_4 :
    fibrePt (transferOrd ⟨4, by decide⟩) = ((1375873979 : M), (1282688662 : M)) ∧
    lineX (transferOrd ⟨4, by decide⟩).1 = (1441076596 : M) ∧
    lineY (transferOrd ⟨4, by decide⟩).1 = (1843283283 : M) ∧
    lineZ (transferOrd ⟨4, by decide⟩).1 = (1240477209 : M) ∧
    zNode (transferOrd ⟨4, by decide⟩).1 = (1204120420 : M) := by
  have hu : (Exchange.line (transferOrd ⟨4, by decide⟩)).val = 748935 := by decide
  have hlo : (Exchange.line ((transferOrd ⟨4, by decide⟩).1, 0)).val = 748932 := by decide
  have hhi : (Exchange.line ((transferOrd ⟨4, by decide⟩).1, 3)).val = 748935 := by decide
  have hpt : fibrePt (transferOrd ⟨4, by decide⟩) = ((1375873979 : M), (1282688662 : M)) :=
    fibrePt_of_factored _ (by rw [hu]; exact tFact_hi_4)
  have hlx : lineX (transferOrd ⟨4, by decide⟩).1 = (1441076596 : M) :=
    (lineX_of_factored _ (by rw [hlo]; exact tFact_lo_4)).trans (by decide)
  have hly : lineY (transferOrd ⟨4, by decide⟩).1 = (1843283283 : M) :=
    (lineY_of_factored _ (by rw [hhi]; exact tFact_hi_4)).trans (by decide)
  have hlz : lineZ (transferOrd ⟨4, by decide⟩).1 = (1240477209 : M) :=
    (lineZ_of_lineX _ hlx).trans (by decide)
  have hzn : zNode (transferOrd ⟨4, by decide⟩).1 = (1204120420 : M) :=
    (zNode_of_lineZ _ hlz).trans (by decide)
  exact ⟨hpt, hlx, hly, hlz, hzn⟩

private theorem tGoodRow_4 :
    GoodRow (transferOrd ⟨4, by decide⟩) (fun k => Run.hint tProof ⟨4, by decide⟩ k) := by
  have hu : (Exchange.line (transferOrd ⟨4, by decide⟩)).val = 748935 := by decide
  have hlo : (Exchange.line ((transferOrd ⟨4, by decide⟩).1, 0)).val = 748932 := by decide
  have hhi : (Exchange.line ((transferOrd ⟨4, by decide⟩).1, 3)).val = 748935 := by decide
  have hw : (fun k => Run.hint tProof ⟨4, by decide⟩ k) = row 1299295286 1556187365 260064295 2024183296 1589675805 := by
    funext k; fin_cases k
    · exact tHints_4.1
    · exact tHints_4.2.1
    · exact tHints_4.2.2.1
    · exact tHints_4.2.2.2.1
    · exact tHints_4.2.2.2.2
  rw [hw]
  refine verifyRow (transferOrd ⟨4, by decide⟩) _ (by rw [hu]; exact tFact_hi_4)
    (by rw [hlo]; exact tFact_lo_4) (by rw [hhi]; exact tFact_hi_4) ?_
  intro k; fin_cases k <;> exact ⟨by decide, by decide⟩

private theorem tFact_lo_5 : V2.ZK.Honest.Trial.Domain.factored 338172 = point 1417088026 248416371 := by
  have hp_0 : PowerAt 1 2 1268011823 := seed
  have hp_1 : PowerAt 3 26 1840308169 := oddAt hp_0 26 1840308169 (by decide)
  have hp_2 : PowerAt 7 5042 1805511207 := oddAt hp_1 5042 1805511207 (by decide)
  have hp_3 : PowerAt 15 189750626 1346701334 := oddAt hp_2 189750626 1346701334 (by decide)
  have hp_4 : PowerAt 31 1573085977 950501897 := oddAt hp_3 1573085977 950501897 (by decide)
  have hp_5 : PowerAt 63 620740300 969723880 := oddAt hp_4 620740300 969723880 (by decide)
  have hp_6 : PowerAt 126 647666107 883025679 := doubleAt hp_5 647666107 883025679 (by decide)
  have hp_7 : PowerAt 252 1105406260 2088944411 := doubleAt hp_6 1105406260 2088944411 (by decide)
  have hp_8 : PowerAt 504 1166538521 799975189 := doubleAt hp_7 1166538521 799975189 (by decide)
  have hp_9 : PowerAt 1009 2006644739 685331523 := oddAt hp_8 2006644739 685331523 (by decide)
  have hp_10 : PowerAt 2018 457793947 2135739261 := doubleAt hp_9 457793947 2135739261 (by decide)
  have hp_11 : PowerAt 4037 1404167819 1551470162 := oddAt hp_10 1404167819 1551470162 (by decide)
  have hp_12 : PowerAt 8074 1763408748 1242470122 := doubleAt hp_11 1763408748 1242470122 (by decide)
  have hp_13 : PowerAt 16148 1697653735 1146088961 := doubleAt hp_12 1697653735 1146088961 (by decide)
  have hp_14 : PowerAt 32297 1319433944 1487616744 := oddAt hp_13 1319433944 1487616744 (by decide)
  have hp_15 : PowerAt 64594 103509859 2086568975 := doubleAt hp_14 103509859 2086568975 (by decide)
  have hp_16 : PowerAt 129189 971322289 1249924782 := oddAt hp_15 971322289 1249924782 (by decide)
  have hp_17 : PowerAt 258378 1653832106 2058505521 := doubleAt hp_16 1653832106 2058505521 (by decide)
  have hp_18 : PowerAt 516756 1307656756 1762170896 := doubleAt hp_17 1307656756 1762170896 (by decide)
  have hp_19 : PowerAt 1033512 1559874019 133189239 := doubleAt hp_18 1559874019 133189239 (by decide)
  have hp_20 : PowerAt 2067025 280987399 1017418055 := oddAt hp_19 280987399 1017418055 (by decide)
  have hp_21 : PowerAt 4134050 1270269199 436826951 := doubleAt hp_20 1270269199 436826951 (by decide)
  have hp_22 : PowerAt 8268100 2140837263 977811060 := doubleAt hp_21 2140837263 977811060 (by decide)
  have hp_23 : PowerAt 16536200 1363313331 1003745180 := doubleAt hp_22 1363313331 1003745180 (by decide)
  have hp_24 : PowerAt 33072400 1094267461 2049043494 := doubleAt hp_23 1094267461 2049043494 (by decide)
  have hp_25 : PowerAt 66144800 799698539 132890232 := doubleAt hp_24 799698539 132890232 (by decide)
  have hp_26 : PowerAt 132289600 1660443001 1141280780 := doubleAt hp_25 1660443001 1141280780 (by decide)
  have hp_27 : PowerAt 264579200 1417088026 248416371 := doubleAt hp_26 1417088026 248416371 (by decide)
  exact fibre 338172 hp_27 (by decide)
private theorem tFact_hi_5 : V2.ZK.Honest.Trial.Domain.factored 338175 = point 1043085911 901323962 := by
  have hp_0 : PowerAt 1 2 1268011823 := seed
  have hp_1 : PowerAt 3 26 1840308169 := oddAt hp_0 26 1840308169 (by decide)
  have hp_2 : PowerAt 7 5042 1805511207 := oddAt hp_1 5042 1805511207 (by decide)
  have hp_3 : PowerAt 15 189750626 1346701334 := oddAt hp_2 189750626 1346701334 (by decide)
  have hp_4 : PowerAt 31 1573085977 950501897 := oddAt hp_3 1573085977 950501897 (by decide)
  have hp_5 : PowerAt 63 620740300 969723880 := oddAt hp_4 620740300 969723880 (by decide)
  have hp_6 : PowerAt 127 215093227 1600453215 := oddAt hp_5 215093227 1600453215 (by decide)
  have hp_7 : PowerAt 255 2049905280 1908273995 := oddAt hp_6 2049905280 1908273995 (by decide)
  have hp_8 : PowerAt 510 32512296 517576488 := doubleAt hp_7 32512296 517576488 (by decide)
  have hp_9 : PowerAt 1020 2063643140 1601449715 := doubleAt hp_8 2063643140 1601449715 (by decide)
  have hp_10 : PowerAt 2040 335137890 1180677973 := doubleAt hp_9 335137890 1180677973 (by decide)
  have hp_11 : PowerAt 4081 641981474 233749401 := oddAt hp_10 641981474 233749401 (by decide)
  have hp_12 : PowerAt 8162 890095203 742609375 := doubleAt hp_11 890095203 742609375 (by decide)
  have hp_13 : PowerAt 16325 1173176875 941316172 := oddAt hp_12 1173176875 941316172 (by decide)
  have hp_14 : PowerAt 32650 1373072556 616322047 := doubleAt hp_13 1373072556 616322047 (by decide)
  have hp_15 : PowerAt 65300 112936786 1731987457 := doubleAt hp_14 112936786 1731987457 (by decide)
  have hp_16 : PowerAt 130601 747787761 1582029389 := oddAt hp_15 747787761 1582029389 (by decide)
  have hp_17 : PowerAt 261202 377904773 591915193 := doubleAt hp_16 377904773 591915193 (by decide)
  have hp_18 : PowerAt 522405 1341562715 121483788 := oddAt hp_17 1341562715 121483788 (by decide)
  have hp_19 : PowerAt 1044810 68478069 1763937146 := doubleAt hp_18 68478069 1763937146 (by decide)
  have hp_20 : PowerAt 2089620 1284759121 213080230 := doubleAt hp_19 1284759121 213080230 (by decide)
  have hp_21 : PowerAt 4179240 802009318 85217887 := doubleAt hp_20 802009318 85217887 (by decide)
  have hp_22 : PowerAt 8358481 1892473362 1334132681 := oddAt hp_21 1892473362 1334132681 (by decide)
  have hp_23 : PowerAt 16716962 1404362104 870253460 := doubleAt hp_22 1404362104 870253460 (by decide)
  have hp_24 : PowerAt 33433924 1848372751 1899541021 := doubleAt hp_23 1848372751 1899541021 (by decide)
  have hp_25 : PowerAt 66867848 846916157 880276678 := doubleAt hp_24 846916157 880276678 (by decide)
  have hp_26 : PowerAt 133735696 12590881 448731722 := doubleAt hp_25 12590881 448731722 (by decide)
  have hp_27 : PowerAt 267471392 1788101947 485686629 := doubleAt hp_26 1788101947 485686629 (by decide)
  have hp_28 : PowerAt 534942784 660485126 630637432 := doubleAt hp_27 660485126 630637432 (by decide)
  have hp_29 : PowerAt 1069885568 1043085911 901323962 := doubleAt hp_28 1043085911 901323962 (by decide)
  exact fibre 338175 hp_29 (by decide)
theorem tGeom_5 :
    fibrePt (transferOrd ⟨5, by decide⟩) = ((1043085911 : M), (901323962 : M)) ∧
    lineX (transferOrd ⟨5, by decide⟩).1 = (284574333 : M) ∧
    lineY (transferOrd ⟨5, by decide⟩).1 = (986505914 : M) ∧
    lineZ (transferOrd ⟨5, by decide⟩).1 = (2004891358 : M) ∧
    zNode (transferOrd ⟨5, by decide⟩).1 = (2057739757 : M) := by
  have hu : (Exchange.line (transferOrd ⟨5, by decide⟩)).val = 338175 := by decide
  have hlo : (Exchange.line ((transferOrd ⟨5, by decide⟩).1, 0)).val = 338172 := by decide
  have hhi : (Exchange.line ((transferOrd ⟨5, by decide⟩).1, 3)).val = 338175 := by decide
  have hpt : fibrePt (transferOrd ⟨5, by decide⟩) = ((1043085911 : M), (901323962 : M)) :=
    fibrePt_of_factored _ (by rw [hu]; exact tFact_hi_5)
  have hlx : lineX (transferOrd ⟨5, by decide⟩).1 = (284574333 : M) :=
    (lineX_of_factored _ (by rw [hlo]; exact tFact_lo_5)).trans (by decide)
  have hly : lineY (transferOrd ⟨5, by decide⟩).1 = (986505914 : M) :=
    (lineY_of_factored _ (by rw [hhi]; exact tFact_hi_5)).trans (by decide)
  have hlz : lineZ (transferOrd ⟨5, by decide⟩).1 = (2004891358 : M) :=
    (lineZ_of_lineX _ hlx).trans (by decide)
  have hzn : zNode (transferOrd ⟨5, by decide⟩).1 = (2057739757 : M) :=
    (zNode_of_lineZ _ hlz).trans (by decide)
  exact ⟨hpt, hlx, hly, hlz, hzn⟩

private theorem tGoodRow_5 :
    GoodRow (transferOrd ⟨5, by decide⟩) (fun k => Run.hint tProof ⟨5, by decide⟩ k) := by
  have hu : (Exchange.line (transferOrd ⟨5, by decide⟩)).val = 338175 := by decide
  have hlo : (Exchange.line ((transferOrd ⟨5, by decide⟩).1, 0)).val = 338172 := by decide
  have hhi : (Exchange.line ((transferOrd ⟨5, by decide⟩).1, 3)).val = 338175 := by decide
  have hw : (fun k => Run.hint tProof ⟨5, by decide⟩ k) = row 2034826982 1382057058 1356280259 1888958975 388995094 := by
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

private theorem tFact_lo_6 : V2.ZK.Honest.Trial.Domain.factored 933420 = point 1596077551 1956206011 := by
  have hp_0 : PowerAt 1 2 1268011823 := seed
  have hp_1 : PowerAt 3 26 1840308169 := oddAt hp_0 26 1840308169 (by decide)
  have hp_2 : PowerAt 6 1351 1206744320 := doubleAt hp_1 1351 1206744320 (by decide)
  have hp_3 : PowerAt 13 13623482 287907154 := oddAt hp_2 13623482 287907154 (by decide)
  have hp_4 : PowerAt 26 1680257403 1306646628 := doubleAt hp_3 1680257403 1306646628 (by decide)
  have hp_5 : PowerAt 52 601334839 2077241415 := doubleAt hp_4 601334839 2077241415 (by decide)
  have hp_6 : PowerAt 104 595835346 937999867 := doubleAt hp_5 595835346 937999867 (by decide)
  have hp_7 : PowerAt 209 1797275270 153051719 := oddAt hp_6 1797275270 153051719 (by decide)
  have hp_8 : PowerAt 419 848499905 1850949985 := oddAt hp_7 848499905 1850949985 (by decide)
  have hp_9 : PowerAt 839 295375198 1721081793 := oddAt hp_8 295375198 1721081793 (by decide)
  have hp_10 : PowerAt 1679 1160550210 1075894865 := oddAt hp_9 1160550210 1075894865 (by decide)
  have hp_11 : PowerAt 3359 385801519 1827833490 := oddAt hp_10 385801519 1827833490 (by decide)
  have hp_12 : PowerAt 6718 16747584 105035498 := doubleAt hp_11 16747584 105035498 (by decide)
  have hp_13 : PowerAt 13436 1756372065 2142266504 := doubleAt hp_12 1756372065 2142266504 (by decide)
  have hp_14 : PowerAt 26872 1548286553 1703407649 := doubleAt hp_13 1548286553 1703407649 (by decide)
  have hp_15 : PowerAt 53745 141904378 155443658 := oddAt hp_14 141904378 155443658 (by decide)
  have hp_16 : PowerAt 107491 1640884580 2132833704 := oddAt hp_15 1640884580 2132833704 (by decide)
  have hp_17 : PowerAt 214983 309095247 361664750 := oddAt hp_16 309095247 361664750 (by decide)
  have hp_18 : PowerAt 429966 747894984 1109984352 := doubleAt hp_17 747894984 1109984352 (by decide)
  have hp_19 : PowerAt 859932 1844774064 216399974 := doubleAt hp_18 1844774064 216399974 (by decide)
  have hp_20 : PowerAt 1719865 1608139768 358537135 := oddAt hp_19 1608139768 358537135 (by decide)
  have hp_21 : PowerAt 3439730 1483104935 1689593592 := doubleAt hp_20 1483104935 1689593592 (by decide)
  have hp_22 : PowerAt 6879460 541771000 787015960 := doubleAt hp_21 541771000 787015960 (by decide)
  have hp_23 : PowerAt 13758920 2116320464 1639686328 := doubleAt hp_22 2116320464 1639686328 (by decide)
  have hp_24 : PowerAt 27517840 659821121 687376271 := doubleAt hp_23 659821121 687376271 (by decide)
  have hp_25 : PowerAt 55035680 739593648 1649030938 := doubleAt hp_24 739593648 1649030938 (by decide)
  have hp_26 : PowerAt 110071360 1262748648 153691468 := doubleAt hp_25 1262748648 153691468 (by decide)
  have hp_27 : PowerAt 220142720 1596077551 1956206011 := doubleAt hp_26 1596077551 1956206011 (by decide)
  exact fibre 933420 hp_27 (by decide)
private theorem tFact_hi_6 : V2.ZK.Honest.Trial.Domain.factored 933423 = point 266737015 975842372 := by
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
  have hp_10 : PowerAt 1955 1852660195 1933885280 := oddAt hp_9 1852660195 1933885280 (by decide)
  have hp_11 : PowerAt 3911 1253838843 1304997327 := oddAt hp_10 1253838843 1304997327 (by decide)
  have hp_12 : PowerAt 7823 443660149 2100185528 := oddAt hp_11 443660149 2100185528 (by decide)
  have hp_13 : PowerAt 15647 1852287775 1941891362 := oddAt hp_12 1852287775 1941891362 (by decide)
  have hp_14 : PowerAt 31294 1360912297 750223273 := doubleAt hp_13 1360912297 750223273 (by decide)
  have hp_15 : PowerAt 62588 708011831 1369839647 := doubleAt hp_14 708011831 1369839647 (by decide)
  have hp_16 : PowerAt 125176 1189231714 989324079 := doubleAt hp_15 1189231714 989324079 (by decide)
  have hp_17 : PowerAt 250353 161669766 520787889 := oddAt hp_16 161669766 520787889 (by decide)
  have hp_18 : PowerAt 500707 441960579 1728251707 := oddAt hp_17 441960579 1728251707 (by decide)
  have hp_19 : PowerAt 1001415 1101082405 594911438 := oddAt hp_18 1101082405 594911438 (by decide)
  have hp_20 : PowerAt 2002830 29242470 1954866404 := doubleAt hp_19 29242470 1954866404 (by decide)
  have hp_21 : PowerAt 4005660 1011832881 1686070064 := doubleAt hp_20 1011832881 1686070064 (by decide)
  have hp_22 : PowerAt 8011321 1895714287 361815310 := oddAt hp_21 1895714287 361815310 (by decide)
  have hp_23 : PowerAt 16022642 58281346 2001887276 := doubleAt hp_22 58281346 2001887276 (by decide)
  have hp_24 : PowerAt 32045284 1357328692 899033457 := doubleAt hp_23 1357328692 899033457 (by decide)
  have hp_25 : PowerAt 64090568 283059017 1854496485 := doubleAt hp_24 283059017 1854496485 (by decide)
  have hp_26 : PowerAt 128181136 1082700095 711227371 := doubleAt hp_25 1082700095 711227371 (by decide)
  have hp_27 : PowerAt 256362272 1549984114 1605697147 := doubleAt hp_26 1549984114 1605697147 (by decide)
  have hp_28 : PowerAt 512724544 687869557 752543654 := doubleAt hp_27 687869557 752543654 (by decide)
  have hp_29 : PowerAt 1025449088 266737015 975842372 := doubleAt hp_28 266737015 975842372 (by decide)
  exact fibre 933423 hp_29 (by decide)
theorem tGeom_6 :
    fibrePt (transferOrd ⟨6, by decide⟩) = ((1596077551 : M), (1956206011 : M)) ∧
    lineX (transferOrd ⟨6, by decide⟩).1 = (253447337 : M) ∧
    lineY (transferOrd ⟨6, by decide⟩).1 = (255102939 : M) ∧
    lineZ (transferOrd ⟨6, by decide⟩).1 = (616982197 : M) ∧
    zNode (transferOrd ⟨6, by decide⟩).1 = (2005078664 : M) := by
  have hu : (Exchange.line (transferOrd ⟨6, by decide⟩)).val = 933420 := by decide
  have hlo : (Exchange.line ((transferOrd ⟨6, by decide⟩).1, 0)).val = 933420 := by decide
  have hhi : (Exchange.line ((transferOrd ⟨6, by decide⟩).1, 3)).val = 933423 := by decide
  have hpt : fibrePt (transferOrd ⟨6, by decide⟩) = ((1596077551 : M), (1956206011 : M)) :=
    fibrePt_of_factored _ (by rw [hu]; exact tFact_lo_6)
  have hlx : lineX (transferOrd ⟨6, by decide⟩).1 = (253447337 : M) :=
    (lineX_of_factored _ (by rw [hlo]; exact tFact_lo_6)).trans (by decide)
  have hly : lineY (transferOrd ⟨6, by decide⟩).1 = (255102939 : M) :=
    (lineY_of_factored _ (by rw [hhi]; exact tFact_hi_6)).trans (by decide)
  have hlz : lineZ (transferOrd ⟨6, by decide⟩).1 = (616982197 : M) :=
    (lineZ_of_lineX _ hlx).trans (by decide)
  have hzn : zNode (transferOrd ⟨6, by decide⟩).1 = (2005078664 : M) :=
    (zNode_of_lineZ _ hlz).trans (by decide)
  exact ⟨hpt, hlx, hly, hlz, hzn⟩

private theorem tGoodRow_6 :
    GoodRow (transferOrd ⟨6, by decide⟩) (fun k => Run.hint tProof ⟨6, by decide⟩ k) := by
  have hu : (Exchange.line (transferOrd ⟨6, by decide⟩)).val = 933420 := by decide
  have hlo : (Exchange.line ((transferOrd ⟨6, by decide⟩).1, 0)).val = 933420 := by decide
  have hhi : (Exchange.line ((transferOrd ⟨6, by decide⟩).1, 3)).val = 933423 := by decide
  have hw : (fun k => Run.hint tProof ⟨6, by decide⟩ k) = row 1099030376 2140276094 49129621 2064561689 122957014 := by
    funext k; fin_cases k
    · exact tHints_6.1
    · exact tHints_6.2.1
    · exact tHints_6.2.2.1
    · exact tHints_6.2.2.2.1
    · exact tHints_6.2.2.2.2
  rw [hw]
  refine verifyRow (transferOrd ⟨6, by decide⟩) _ (by rw [hu]; exact tFact_lo_6)
    (by rw [hlo]; exact tFact_lo_6) (by rw [hhi]; exact tFact_hi_6) ?_
  intro k; fin_cases k <;> exact ⟨by decide, by decide⟩

private theorem tFact_lo_7 : V2.ZK.Honest.Trial.Domain.factored 625912 = point 1465192160 1427855416 := by
  have hp_0 : PowerAt 1 2 1268011823 := seed
  have hp_1 : PowerAt 3 26 1840308169 := oddAt hp_0 26 1840308169 (by decide)
  have hp_2 : PowerAt 7 5042 1805511207 := oddAt hp_1 5042 1805511207 (by decide)
  have hp_3 : PowerAt 15 189750626 1346701334 := oddAt hp_2 189750626 1346701334 (by decide)
  have hp_4 : PowerAt 31 1573085977 950501897 := oddAt hp_3 1573085977 950501897 (by decide)
  have hp_5 : PowerAt 62 440589667 369146577 := doubleAt hp_4 440589667 369146577 (by decide)
  have hp_6 : PowerAt 124 264684109 401121384 := doubleAt hp_5 264684109 401121384 (by decide)
  have hp_7 : PowerAt 249 1744129065 1490136674 := oddAt hp_6 1744129065 1490136674 (by decide)
  have hp_8 : PowerAt 499 1029352288 331275798 := oddAt hp_7 1029352288 331275798 (by decide)
  have hp_9 : PowerAt 998 524558114 37607797 := doubleAt hp_8 524558114 37607797 (by decide)
  have hp_10 : PowerAt 1996 586729394 1884844342 := doubleAt hp_9 586729394 1884844342 (by decide)
  have hp_11 : PowerAt 3992 745048770 688067711 := doubleAt hp_10 745048770 688067711 (by decide)
  have hp_12 : PowerAt 7985 634835566 998346364 := oddAt hp_11 634835566 998346364 (by decide)
  have hp_13 : PowerAt 15971 112516370 1835784334 := oddAt hp_12 112516370 1835784334 (by decide)
  have hp_14 : PowerAt 31942 1898189592 1379333517 := doubleAt hp_13 1898189592 1379333517 (by decide)
  have hp_15 : PowerAt 63884 1750899778 767580527 := doubleAt hp_14 1750899778 767580527 (by decide)
  have hp_16 : PowerAt 127769 1119424763 71742867 := oddAt hp_15 1119424763 71742867 (by decide)
  have hp_17 : PowerAt 255538 895252061 2017834760 := doubleAt hp_16 895252061 2017834760 (by decide)
  have hp_18 : PowerAt 511076 1134650672 1768544777 := doubleAt hp_17 1134650672 1768544777 (by decide)
  have hp_19 : PowerAt 1022153 884696604 522493760 := oddAt hp_18 884696604 522493760 (by decide)
  have hp_20 : PowerAt 2044306 381112518 1074972693 := doubleAt hp_19 381112518 1074972693 (by decide)
  have hp_21 : PowerAt 4088612 1093715681 450796501 := doubleAt hp_20 1093715681 450796501 (by decide)
  have hp_22 : PowerAt 8177224 606657703 1234827554 := doubleAt hp_21 606657703 1234827554 (by decide)
  have hp_23 : PowerAt 16354448 1764555827 1061885052 := doubleAt hp_22 1764555827 1061885052 (by decide)
  have hp_24 : PowerAt 32708896 751869816 853668876 := doubleAt hp_23 751869816 853668876 (by decide)
  have hp_25 : PowerAt 65417792 739120082 941418538 := doubleAt hp_24 739120082 941418538 (by decide)
  have hp_26 : PowerAt 130835584 1465192160 1427855416 := doubleAt hp_25 1465192160 1427855416 (by decide)
  exact fibre 625912 hp_26 (by decide)
private theorem tFact_hi_7 : V2.ZK.Honest.Trial.Domain.factored 625915 = point 615251398 1282626447 := by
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
  have hp_11 : PowerAt 3571 294598616 1455937944 := oddAt hp_10 294598616 1455937944 (by decide)
  have hp_12 : PowerAt 7142 1137599143 811452559 := doubleAt hp_11 1137599143 811452559 (by decide)
  have hp_13 : PowerAt 14284 1902594554 994790643 := doubleAt hp_12 1902594554 994790643 (by decide)
  have hp_14 : PowerAt 28568 1779070005 462390835 := doubleAt hp_13 1779070005 462390835 (by decide)
  have hp_15 : PowerAt 57137 456364439 131905048 := oddAt hp_14 456364439 131905048 (by decide)
  have hp_16 : PowerAt 114275 363645423 517713788 := oddAt hp_15 363645423 517713788 (by decide)
  have hp_17 : PowerAt 228550 1681494341 1221969633 := doubleAt hp_16 1681494341 1221969633 (by decide)
  have hp_18 : PowerAt 457100 1934004977 952738242 := doubleAt hp_17 1934004977 952738242 (by decide)
  have hp_19 : PowerAt 914201 1157618704 1625988531 := oddAt hp_18 1157618704 1625988531 (by decide)
  have hp_20 : PowerAt 1828402 343585922 125180410 := doubleAt hp_19 343585922 125180410 (by decide)
  have hp_21 : PowerAt 3656804 1022083098 2099587122 := doubleAt hp_20 1022083098 2099587122 (by decide)
  have hp_22 : PowerAt 7313609 918727921 513684118 := oddAt hp_21 918727921 513684118 (by decide)
  have hp_23 : PowerAt 14627218 722225602 1197435744 := doubleAt hp_22 722225602 1197435744 (by decide)
  have hp_24 : PowerAt 29254436 1943335807 417156554 := doubleAt hp_23 1943335807 417156554 (by decide)
  have hp_25 : PowerAt 58508872 1770570147 1288768990 := doubleAt hp_24 1770570147 1288768990 (by decide)
  have hp_26 : PowerAt 117017744 961821482 1605075996 := doubleAt hp_25 961821482 1605075996 (by decide)
  have hp_27 : PowerAt 234035488 1574125061 1933503591 := doubleAt hp_26 1574125061 1933503591 (by decide)
  have hp_28 : PowerAt 468070976 1679130029 733278894 := doubleAt hp_27 1679130029 733278894 (by decide)
  have hp_29 : PowerAt 936141952 615251398 1282626447 := doubleAt hp_28 615251398 1282626447 (by decide)
  exact fibre 625915 hp_29 (by decide)
private theorem tFact_u_7 : V2.ZK.Honest.Trial.Domain.factored 625914 = point 864857200 615251398 := by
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
  have hp_10 : PowerAt 1523 1166822544 2067524009 := oddAt hp_9 1166822544 2067524009 (by decide)
  have hp_11 : PowerAt 3046 878664357 1726346374 := doubleAt hp_10 878664357 1726346374 (by decide)
  have hp_12 : PowerAt 6092 133717519 335778429 := doubleAt hp_11 133717519 335778429 (by decide)
  have hp_13 : PowerAt 12184 1681662509 581764589 := doubleAt hp_12 1681662509 581764589 (by decide)
  have hp_14 : PowerAt 24369 1321139866 360244835 := oddAt hp_13 1321139866 360244835 (by decide)
  have hp_15 : PowerAt 48739 171636212 1825987963 := oddAt hp_14 171636212 1825987963 (by decide)
  have hp_16 : PowerAt 97478 1599898700 1353802651 := doubleAt hp_15 1599898700 1353802651 (by decide)
  have hp_17 : PowerAt 194956 336862111 1907290543 := doubleAt hp_16 336862111 1907290543 (by decide)
  have hp_18 : PowerAt 389913 113299987 1399097031 := oddAt hp_17 113299987 1399097031 (by decide)
  have hp_19 : PowerAt 779826 1518126883 1431775611 := doubleAt hp_18 1518126883 1431775611 (by decide)
  have hp_20 : PowerAt 1559652 1099874538 2082702945 := doubleAt hp_19 1099874538 2082702945 (by decide)
  have hp_21 : PowerAt 3119305 1211584462 1946539428 := oddAt hp_20 1211584462 1946539428 (by decide)
  have hp_22 : PowerAt 6238610 1480996580 1654776313 := doubleAt hp_21 1480996580 1654776313 (by decide)
  have hp_23 : PowerAt 12477220 447437339 1206279142 := doubleAt hp_22 447437339 1206279142 (by decide)
  have hp_24 : PowerAt 24954440 45023661 1047474321 := doubleAt hp_23 45023661 1047474321 (by decide)
  have hp_25 : PowerAt 49908880 2100194424 1837431081 := doubleAt hp_24 2100194424 1837431081 (by decide)
  have hp_26 : PowerAt 99817760 654600674 1238849094 := doubleAt hp_25 654600674 1238849094 (by decide)
  have hp_27 : PowerAt 199635520 1165998176 942542794 := doubleAt hp_26 1165998176 942542794 (by decide)
  have hp_28 : PowerAt 399271040 864857200 615251398 := doubleAt hp_27 864857200 615251398 (by decide)
  exact fibre 625914 hp_28 (by decide)
theorem tGeom_7 :
    fibrePt (transferOrd ⟨7, by decide⟩) = ((864857200 : M), (615251398 : M)) ∧
    lineX (transferOrd ⟨7, by decide⟩).1 = (979777916 : M) ∧
    lineY (transferOrd ⟨7, by decide⟩).1 = (2033006073 : M) ∧
    lineZ (transferOrd ⟨7, by decide⟩).1 = (1287312279 : M) ∧
    zNode (transferOrd ⟨7, by decide⟩).1 = (2023382536 : M) := by
  have hu : (Exchange.line (transferOrd ⟨7, by decide⟩)).val = 625914 := by decide
  have hlo : (Exchange.line ((transferOrd ⟨7, by decide⟩).1, 0)).val = 625912 := by decide
  have hhi : (Exchange.line ((transferOrd ⟨7, by decide⟩).1, 3)).val = 625915 := by decide
  have hpt : fibrePt (transferOrd ⟨7, by decide⟩) = ((864857200 : M), (615251398 : M)) :=
    fibrePt_of_factored _ (by rw [hu]; exact tFact_u_7)
  have hlx : lineX (transferOrd ⟨7, by decide⟩).1 = (979777916 : M) :=
    (lineX_of_factored _ (by rw [hlo]; exact tFact_lo_7)).trans (by decide)
  have hly : lineY (transferOrd ⟨7, by decide⟩).1 = (2033006073 : M) :=
    (lineY_of_factored _ (by rw [hhi]; exact tFact_hi_7)).trans (by decide)
  have hlz : lineZ (transferOrd ⟨7, by decide⟩).1 = (1287312279 : M) :=
    (lineZ_of_lineX _ hlx).trans (by decide)
  have hzn : zNode (transferOrd ⟨7, by decide⟩).1 = (2023382536 : M) :=
    (zNode_of_lineZ _ hlz).trans (by decide)
  exact ⟨hpt, hlx, hly, hlz, hzn⟩

private theorem tGoodRow_7 :
    GoodRow (transferOrd ⟨7, by decide⟩) (fun k => Run.hint tProof ⟨7, by decide⟩ k) := by
  have hu : (Exchange.line (transferOrd ⟨7, by decide⟩)).val = 625914 := by decide
  have hlo : (Exchange.line ((transferOrd ⟨7, by decide⟩).1, 0)).val = 625912 := by decide
  have hhi : (Exchange.line ((transferOrd ⟨7, by decide⟩).1, 3)).val = 625915 := by decide
  have hw : (fun k => Run.hint tProof ⟨7, by decide⟩ k) = row 283022051 78775235 774145214 1727022594 185512770 := by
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

private theorem tFact_lo_8 : V2.ZK.Honest.Trial.Domain.factored 1736340 = point 377046966 1676806514 := by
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
  have hp_11 : PowerAt 2655 2142238852 1555538352 := oddAt hp_10 2142238852 1555538352 (by decide)
  have hp_12 : PowerAt 5311 2010368198 1773734046 := oddAt hp_11 2010368198 1773734046 (by decide)
  have hp_13 : PowerAt 10622 806240699 102111777 := doubleAt hp_12 806240699 102111777 (by decide)
  have hp_14 : PowerAt 21244 1723753206 1572658404 := doubleAt hp_13 1723753206 1572658404 (by decide)
  have hp_15 : PowerAt 42489 863181926 207201506 := oddAt hp_14 863181926 207201506 (by decide)
  have hp_16 : PowerAt 84978 2129737107 746224139 := doubleAt hp_15 2129737107 746224139 (by decide)
  have hp_17 : PowerAt 169957 742141592 2049108592 := oddAt hp_16 742141592 2049108592 (by decide)
  have hp_18 : PowerAt 339915 1056696231 81551670 := oddAt hp_17 1056696231 81551670 (by decide)
  have hp_19 : PowerAt 679830 741183029 1537403013 := doubleAt hp_18 741183029 1537403013 (by decide)
  have hp_20 : PowerAt 1359661 2136849922 1900809465 := oddAt hp_19 2136849922 1900809465 (by decide)
  have hp_21 : PowerAt 2719322 711885679 81046660 := doubleAt hp_20 711885679 81046660 (by decide)
  have hp_22 : PowerAt 5438644 1642028951 1839242018 := doubleAt hp_21 1642028951 1839242018 (by decide)
  have hp_23 : PowerAt 10877288 1261632386 930891926 := doubleAt hp_22 1261632386 930891926 (by decide)
  have hp_24 : PowerAt 21754576 471597597 274314381 := doubleAt hp_23 471597597 274314381 (by decide)
  have hp_25 : PowerAt 43509152 689011884 2032894648 := doubleAt hp_24 689011884 2032894648 (by decide)
  have hp_26 : PowerAt 87018304 1635292066 323674775 := doubleAt hp_25 1635292066 323674775 (by decide)
  have hp_27 : PowerAt 174036608 377046966 1676806514 := doubleAt hp_26 377046966 1676806514 (by decide)
  exact fibre 1736340 hp_27 (by decide)
private theorem tFact_hi_8 : V2.ZK.Honest.Trial.Domain.factored 1736343 = point 1625181560 1466664340 := by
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
  have hp_13 : PowerAt 14943 796886698 999595232 := oddAt hp_12 796886698 999595232 (by decide)
  have hp_14 : PowerAt 29887 2062273567 1443228389 := oddAt hp_13 2062273567 1443228389 (by decide)
  have hp_15 : PowerAt 59774 1265448570 1836192594 := doubleAt hp_14 1265448570 1836192594 (by decide)
  have hp_16 : PowerAt 119548 802952787 1907455038 := doubleAt hp_15 802952787 1907455038 (by decide)
  have hp_17 : PowerAt 239097 1978932571 681342982 := oddAt hp_16 1978932571 681342982 (by decide)
  have hp_18 : PowerAt 478194 655338279 1689756377 := doubleAt hp_17 655338279 1689756377 (by decide)
  have hp_19 : PowerAt 956389 1555907979 1047077775 := oddAt hp_18 1555907979 1047077775 (by decide)
  have hp_20 : PowerAt 1912779 503491861 540191562 := oddAt hp_19 503491861 540191562 (by decide)
  have hp_21 : PowerAt 3825558 952453585 1477654295 := doubleAt hp_20 952453585 1477654295 (by decide)
  have hp_22 : PowerAt 7651117 1399448844 1494942790 := oddAt hp_21 1399448844 1494942790 (by decide)
  have hp_23 : PowerAt 15302234 1581533805 163322708 := doubleAt hp_22 1581533805 163322708 (by decide)
  have hp_24 : PowerAt 30604468 1643071568 1290961114 := doubleAt hp_23 1643071568 1290961114 (by decide)
  have hp_25 : PowerAt 61208936 158794707 1087792149 := doubleAt hp_24 158794707 1087792149 (by decide)
  have hp_26 : PowerAt 122417872 1238865462 1994273074 := doubleAt hp_25 1238865462 1994273074 (by decide)
  have hp_27 : PowerAt 244835744 987843497 914698912 := doubleAt hp_26 987843497 914698912 (by decide)
  have hp_28 : PowerAt 489671488 151543132 921647579 := doubleAt hp_27 151543132 921647579 (by decide)
  have hp_29 : PowerAt 979342976 1625181560 1466664340 := doubleAt hp_28 1625181560 1466664340 (by decide)
  exact fibre 1736343 hp_29 (by decide)
theorem tGeom_8 :
    fibrePt (transferOrd ⟨8, by decide⟩) = ((1625181560 : M), (1466664340 : M)) ∧
    lineX (transferOrd ⟨8, by decide⟩).1 = (1411985895 : M) ∧
    lineY (transferOrd ⟨8, by decide⟩).1 = (2042674449 : M) ∧
    lineZ (transferOrd ⟨8, by decide⟩).1 = (706525796 : M) ∧
    zNode (transferOrd ⟨8, by decide⟩).1 = (1457565607 : M) := by
  have hu : (Exchange.line (transferOrd ⟨8, by decide⟩)).val = 1736343 := by decide
  have hlo : (Exchange.line ((transferOrd ⟨8, by decide⟩).1, 0)).val = 1736340 := by decide
  have hhi : (Exchange.line ((transferOrd ⟨8, by decide⟩).1, 3)).val = 1736343 := by decide
  have hpt : fibrePt (transferOrd ⟨8, by decide⟩) = ((1625181560 : M), (1466664340 : M)) :=
    fibrePt_of_factored _ (by rw [hu]; exact tFact_hi_8)
  have hlx : lineX (transferOrd ⟨8, by decide⟩).1 = (1411985895 : M) :=
    (lineX_of_factored _ (by rw [hlo]; exact tFact_lo_8)).trans (by decide)
  have hly : lineY (transferOrd ⟨8, by decide⟩).1 = (2042674449 : M) :=
    (lineY_of_factored _ (by rw [hhi]; exact tFact_hi_8)).trans (by decide)
  have hlz : lineZ (transferOrd ⟨8, by decide⟩).1 = (706525796 : M) :=
    (lineZ_of_lineX _ hlx).trans (by decide)
  have hzn : zNode (transferOrd ⟨8, by decide⟩).1 = (1457565607 : M) :=
    (zNode_of_lineZ _ hlz).trans (by decide)
  exact ⟨hpt, hlx, hly, hlz, hzn⟩

private theorem tGoodRow_8 :
    GoodRow (transferOrd ⟨8, by decide⟩) (fun k => Run.hint tProof ⟨8, by decide⟩ k) := by
  have hu : (Exchange.line (transferOrd ⟨8, by decide⟩)).val = 1736343 := by decide
  have hlo : (Exchange.line ((transferOrd ⟨8, by decide⟩).1, 0)).val = 1736340 := by decide
  have hhi : (Exchange.line ((transferOrd ⟨8, by decide⟩).1, 3)).val = 1736343 := by decide
  have hw : (fun k => Run.hint tProof ⟨8, by decide⟩ k) = row 805106485 1195197220 1514646665 566210207 708926515 := by
    funext k; fin_cases k
    · exact tHints_8.1
    · exact tHints_8.2.1
    · exact tHints_8.2.2.1
    · exact tHints_8.2.2.2.1
    · exact tHints_8.2.2.2.2
  rw [hw]
  refine verifyRow (transferOrd ⟨8, by decide⟩) _ (by rw [hu]; exact tFact_hi_8)
    (by rw [hlo]; exact tFact_lo_8) (by rw [hhi]; exact tFact_hi_8) ?_
  intro k; fin_cases k <;> exact ⟨by decide, by decide⟩

private theorem tFact_lo_9 : V2.ZK.Honest.Trial.Domain.factored 32492 = point 1099821371 1271308660 := by
  have hp_0 : PowerAt 1 2 1268011823 := seed
  have hp_1 : PowerAt 3 26 1840308169 := oddAt hp_0 26 1840308169 (by decide)
  have hp_2 : PowerAt 6 1351 1206744320 := doubleAt hp_1 1351 1206744320 (by decide)
  have hp_3 : PowerAt 13 13623482 287907154 := oddAt hp_2 13623482 287907154 (by decide)
  have hp_4 : PowerAt 27 786540561 1772609839 := oddAt hp_3 786540561 1772609839 (by decide)
  have hp_5 : PowerAt 55 1031310599 2131224704 := oddAt hp_4 1031310599 2131224704 (by decide)
  have hp_6 : PowerAt 110 1871453256 445548378 := doubleAt hp_5 1871453256 445548378 (by decide)
  have hp_7 : PowerAt 221 1818458494 2013272533 := oddAt hp_6 1818458494 2013272533 (by decide)
  have hp_8 : PowerAt 443 79760015 1466610042 := oddAt hp_7 79760015 1466610042 (by decide)
  have hp_9 : PowerAt 887 1407800998 888826513 := oddAt hp_8 1407800998 888826513 (by decide)
  have hp_10 : PowerAt 1775 306182772 314991044 := oddAt hp_9 306182772 314991044 (by decide)
  have hp_11 : PowerAt 3551 1842473206 869785807 := oddAt hp_10 1842473206 869785807 (by decide)
  have hp_12 : PowerAt 7103 1509256948 1145224505 := oddAt hp_11 1509256948 1145224505 (by decide)
  have hp_13 : PowerAt 14206 1823439596 719472031 := doubleAt hp_12 1823439596 719472031 (by decide)
  have hp_14 : PowerAt 28412 200127266 1539396536 := doubleAt hp_13 200127266 1539396536 (by decide)
  have hp_15 : PowerAt 56824 785533295 506957823 := doubleAt hp_14 785533295 506957823 (by decide)
  have hp_16 : PowerAt 113648 144308419 1556448669 := doubleAt hp_15 144308419 1556448669 (by decide)
  have hp_17 : PowerAt 227296 1992866222 434871981 := doubleAt hp_16 1992866222 434871981 (by decide)
  have hp_18 : PowerAt 454592 2039514820 1645049150 := doubleAt hp_17 2039514820 1645049150 (by decide)
  have hp_19 : PowerAt 909184 1036734485 2002210138 := doubleAt hp_18 1036734485 2002210138 (by decide)
  have hp_20 : PowerAt 1818369 1093570122 667556081 := oddAt hp_19 1093570122 667556081 (by decide)
  have hp_21 : PowerAt 3636738 1304366507 899938913 := doubleAt hp_20 1304366507 899938913 (by decide)
  have hp_22 : PowerAt 7273476 1715180458 140886439 := doubleAt hp_21 1715180458 140886439 (by decide)
  have hp_23 : PowerAt 14546952 1583314923 1743714716 := doubleAt hp_22 1583314923 1743714716 (by decide)
  have hp_24 : PowerAt 29093904 609591837 1742165118 := doubleAt hp_23 609591837 1742165118 (by decide)
  have hp_25 : PowerAt 58187808 7747462 1415097623 := doubleAt hp_24 7747462 1415097623 (by decide)
  have hp_26 : PowerAt 116375616 1999015587 2030363327 := doubleAt hp_25 1999015587 2030363327 (by decide)
  have hp_27 : PowerAt 232751232 1099821371 1271308660 := doubleAt hp_26 1099821371 1271308660 (by decide)
  exact fibre 32492 hp_27 (by decide)
private theorem tFact_hi_9 : V2.ZK.Honest.Trial.Domain.factored 32495 = point 1478265400 916976299 := by
  have hp_0 : PowerAt 1 2 1268011823 := seed
  have hp_1 : PowerAt 3 26 1840308169 := oddAt hp_0 26 1840308169 (by decide)
  have hp_2 : PowerAt 7 5042 1805511207 := oddAt hp_1 5042 1805511207 (by decide)
  have hp_3 : PowerAt 15 189750626 1346701334 := oddAt hp_2 189750626 1346701334 (by decide)
  have hp_4 : PowerAt 30 1662541195 209556625 := doubleAt hp_3 1662541195 209556625 (by decide)
  have hp_5 : PowerAt 61 1141618368 506862428 := oddAt hp_4 1141618368 506862428 (by decide)
  have hp_6 : PowerAt 123 830648882 1820319682 := oddAt hp_5 830648882 1820319682 (by decide)
  have hp_7 : PowerAt 247 1816092284 1450828631 := oddAt hp_6 1816092284 1450828631 (by decide)
  have hp_8 : PowerAt 494 1055176129 673017746 := doubleAt hp_7 1055176129 673017746 (by decide)
  have hp_9 : PowerAt 989 2093022632 738991578 := oddAt hp_8 2093022632 738991578 (by decide)
  have hp_10 : PowerAt 1979 46237185 1249472786 := oddAt hp_9 46237185 1249472786 (by decide)
  have hp_11 : PowerAt 3959 1727364893 1539395123 := oddAt hp_10 1727364893 1539395123 (by decide)
  have hp_12 : PowerAt 7919 1581374572 916542568 := oddAt hp_11 1581374572 916542568 (by decide)
  have hp_13 : PowerAt 15839 76042839 1209322433 := oddAt hp_12 76042839 1209322433 (by decide)
  have hp_14 : PowerAt 31679 474263348 1937768170 := oddAt hp_13 474263348 1937768170 (by decide)
  have hp_15 : PowerAt 63358 1670162466 970419909 := doubleAt hp_14 1670162466 970419909 (by decide)
  have hp_16 : PowerAt 126716 1511106130 2114738915 := doubleAt hp_15 1511106130 2114738915 (by decide)
  have hp_17 : PowerAt 253432 1420201260 626180118 := doubleAt hp_16 1420201260 626180118 (by decide)
  have hp_18 : PowerAt 506864 1976165152 972030115 := doubleAt hp_17 1976165152 972030115 (by decide)
  have hp_19 : PowerAt 1013728 1011624775 95993673 := doubleAt hp_18 1011624775 95993673 (by decide)
  have hp_20 : PowerAt 2027456 1002506029 226009876 := doubleAt hp_19 1002506029 226009876 (by decide)
  have hp_21 : PowerAt 4054912 1474635579 2114995372 := doubleAt hp_20 1474635579 2114995372 (by decide)
  have hp_22 : PowerAt 8109825 1339133093 929993214 := oddAt hp_21 1339133093 929993214 (by decide)
  have hp_23 : PowerAt 16219650 1961477636 1309932679 := doubleAt hp_22 1961477636 1309932679 (by decide)
  have hp_24 : PowerAt 32439300 779559895 1872766019 := doubleAt hp_23 779559895 1872766019 (by decide)
  have hp_25 : PowerAt 64878600 1468604015 1681662176 := doubleAt hp_24 1468604015 1681662176 (by decide)
  have hp_26 : PowerAt 129757200 143808710 2092007249 := doubleAt hp_25 143808710 2092007249 (by decide)
  have hp_27 : PowerAt 259514400 40326942 1127215894 := doubleAt hp_26 40326942 1127215894 (by decide)
  have hp_28 : PowerAt 519028800 1604971349 1286596960 := doubleAt hp_27 1604971349 1286596960 (by decide)
  have hp_29 : PowerAt 1038057600 1478265400 916976299 := doubleAt hp_28 1478265400 916976299 (by decide)
  exact fibre 32495 hp_29 (by decide)
private theorem tFact_u_9 : V2.ZK.Honest.Trial.Domain.factored 32493 = point 1271308660 1047662276 := by
  have hp_0 : PowerAt 1 2 1268011823 := seed
  have hp_1 : PowerAt 2 7 777079998 := doubleAt hp_0 7 777079998 (by decide)
  have hp_2 : PowerAt 5 362 873982426 := oddAt hp_1 362 873982426 (by decide)
  have hp_3 : PowerAt 11 978122 536515175 := oddAt hp_2 978122 536515175 (by decide)
  have hp_4 : PowerAt 22 37364290 2024302508 := doubleAt hp_3 37364290 2024302508 (by decide)
  have hp_5 : PowerAt 45 1184649672 663036851 := oddAt hp_4 1184649672 663036851 (by decide)
  have hp_6 : PowerAt 91 924358641 1577205411 := oddAt hp_5 924358641 1577205411 (by decide)
  have hp_7 : PowerAt 183 59803849 1583788062 := oddAt hp_6 59803849 1583788062 (by decide)
  have hp_8 : PowerAt 366 1117728476 862089260 := doubleAt hp_7 1117728476 862089260 (by decide)
  have hp_9 : PowerAt 733 1070803596 1869277408 := oddAt hp_8 1070803596 1869277408 (by decide)
  have hp_10 : PowerAt 1467 1090072426 1807529902 := oddAt hp_9 1090072426 1807529902 (by decide)
  have hp_11 : PowerAt 2935 1627419800 802145998 := oddAt hp_10 1627419800 802145998 (by decide)
  have hp_12 : PowerAt 5871 910858184 184167581 := oddAt hp_11 910858184 184167581 (by decide)
  have hp_13 : PowerAt 11743 1949575113 519224869 := oddAt hp_12 1949575113 519224869 (by decide)
  have hp_14 : PowerAt 23487 2012653894 426225332 := oddAt hp_13 2012653894 426225332 (by decide)
  have hp_15 : PowerAt 46974 231209580 317449472 := doubleAt hp_14 231209580 317449472 (by decide)
  have hp_16 : PowerAt 93948 79030712 1012941321 := doubleAt hp_15 79030712 1012941321 (by decide)
  have hp_17 : PowerAt 187896 662284999 801042375 := doubleAt hp_16 662284999 801042375 (by decide)
  have hp_18 : PowerAt 375792 544144591 987640292 := doubleAt hp_17 544144591 987640292 (by decide)
  have hp_19 : PowerAt 751584 126360585 592625177 := doubleAt hp_18 126360585 592625177 (by decide)
  have hp_20 : PowerAt 1503168 371644474 1914634713 := doubleAt hp_19 371644474 1914634713 (by decide)
  have hp_21 : PowerAt 3006336 1197385346 152498928 := doubleAt hp_20 1197385346 152498928 (by decide)
  have hp_22 : PowerAt 6012673 901091937 2066443012 := oddAt hp_21 901091937 2066443012 (by decide)
  have hp_23 : PowerAt 12025346 583814931 1073548840 := doubleAt hp_22 583814931 1073548840 (by decide)
  have hp_24 : PowerAt 24050692 1750406925 14122786 := doubleAt hp_23 1750406925 14122786 (by decide)
  have hp_25 : PowerAt 48101384 1803528541 1554928269 := doubleAt hp_24 1803528541 1554928269 (by decide)
  have hp_26 : PowerAt 96202768 624145543 1631090085 := doubleAt hp_25 624145543 1631090085 (by decide)
  have hp_27 : PowerAt 192405536 2077241570 960318275 := doubleAt hp_26 2077241570 960318275 (by decide)
  have hp_28 : PowerAt 384811072 951185451 705561054 := doubleAt hp_27 951185451 705561054 (by decide)
  have hp_29 : PowerAt 769622144 1271308660 1047662276 := doubleAt hp_28 1271308660 1047662276 (by decide)
  exact fibre 32493 hp_29 (by decide)
theorem tGeom_9 :
    fibrePt (transferOrd ⟨9, by decide⟩) = ((1271308660 : M), (1047662276 : M)) ∧
    lineX (transferOrd ⟨9, by decide⟩).1 = (1807864831 : M) ∧
    lineY (transferOrd ⟨9, by decide⟩).1 = (118448468 : M) ∧
    lineZ (transferOrd ⟨9, by decide⟩).1 = (898045924 : M) ∧
    zNode (transferOrd ⟨9, by decide⟩).1 = (1714053849 : M) := by
  have hu : (Exchange.line (transferOrd ⟨9, by decide⟩)).val = 32493 := by decide
  have hlo : (Exchange.line ((transferOrd ⟨9, by decide⟩).1, 0)).val = 32492 := by decide
  have hhi : (Exchange.line ((transferOrd ⟨9, by decide⟩).1, 3)).val = 32495 := by decide
  have hpt : fibrePt (transferOrd ⟨9, by decide⟩) = ((1271308660 : M), (1047662276 : M)) :=
    fibrePt_of_factored _ (by rw [hu]; exact tFact_u_9)
  have hlx : lineX (transferOrd ⟨9, by decide⟩).1 = (1807864831 : M) :=
    (lineX_of_factored _ (by rw [hlo]; exact tFact_lo_9)).trans (by decide)
  have hly : lineY (transferOrd ⟨9, by decide⟩).1 = (118448468 : M) :=
    (lineY_of_factored _ (by rw [hhi]; exact tFact_hi_9)).trans (by decide)
  have hlz : lineZ (transferOrd ⟨9, by decide⟩).1 = (898045924 : M) :=
    (lineZ_of_lineX _ hlx).trans (by decide)
  have hzn : zNode (transferOrd ⟨9, by decide⟩).1 = (1714053849 : M) :=
    (zNode_of_lineZ _ hlz).trans (by decide)
  exact ⟨hpt, hlx, hly, hlz, hzn⟩

private theorem tGoodRow_9 :
    GoodRow (transferOrd ⟨9, by decide⟩) (fun k => Run.hint tProof ⟨9, by decide⟩ k) := by
  have hu : (Exchange.line (transferOrd ⟨9, by decide⟩)).val = 32493 := by decide
  have hlo : (Exchange.line ((transferOrd ⟨9, by decide⟩).1, 0)).val = 32492 := by decide
  have hhi : (Exchange.line ((transferOrd ⟨9, by decide⟩).1, 3)).val = 32495 := by decide
  have hw : (fun k => Run.hint tProof ⟨9, by decide⟩ k) = row 1646623664 595394037 1916709066 113849126 780686032 := by
    funext k; fin_cases k
    · exact tHints_9.1
    · exact tHints_9.2.1
    · exact tHints_9.2.2.1
    · exact tHints_9.2.2.2.1
    · exact tHints_9.2.2.2.2
  rw [hw]
  refine verifyRow (transferOrd ⟨9, by decide⟩) _ (by rw [hu]; exact tFact_u_9)
    (by rw [hlo]; exact tFact_lo_9) (by rw [hhi]; exact tFact_hi_9) ?_
  intro k; fin_cases k <;> exact ⟨by decide, by decide⟩

private theorem tFact_lo_10 : V2.ZK.Honest.Trial.Domain.factored 717556 = point 2093786858 555766358 := by
  have hp_0 : PowerAt 1 2 1268011823 := seed
  have hp_1 : PowerAt 2 7 777079998 := doubleAt hp_0 7 777079998 (by decide)
  have hp_2 : PowerAt 5 362 873982426 := oddAt hp_1 362 873982426 (by decide)
  have hp_3 : PowerAt 11 978122 536515175 := oddAt hp_2 978122 536515175 (by decide)
  have hp_4 : PowerAt 23 691927567 1485906996 := oddAt hp_3 691927567 1485906996 (by decide)
  have hp_5 : PowerAt 47 250390235 1321538300 := oddAt hp_4 250390235 1321538300 (by decide)
  have hp_6 : PowerAt 94 210531009 2093722465 := doubleAt hp_5 210531009 2093722465 (by decide)
  have hp_7 : PowerAt 189 1316098247 562370549 := oddAt hp_6 1316098247 562370549 (by decide)
  have hp_8 : PowerAt 378 1288817042 187945461 := doubleAt hp_7 1288817042 187945461 (by decide)
  have hp_9 : PowerAt 756 980032749 2118809416 := doubleAt hp_8 980032749 2118809416 (by decide)
  have hp_10 : PowerAt 1513 1265470242 1965281826 := oddAt hp_9 1265470242 1965281826 (by decide)
  have hp_11 : PowerAt 3027 347350379 327199010 := oddAt hp_10 347350379 327199010 (by decide)
  have hp_12 : PowerAt 6055 939927714 80570831 := oddAt hp_11 939927714 80570831 (by decide)
  have hp_13 : PowerAt 12111 1857552237 318214816 := oddAt hp_12 1857552237 318214816 (by decide)
  have hp_14 : PowerAt 24222 1894463445 511551453 := doubleAt hp_13 1894463445 511551453 (by decide)
  have hp_15 : PowerAt 48445 1022149337 669702895 := oddAt hp_14 1022149337 669702895 (by decide)
  have hp_16 : PowerAt 96890 1389007127 1990278652 := doubleAt hp_15 1389007127 1990278652 (by decide)
  have hp_17 : PowerAt 193781 16440000 124951126 := oddAt hp_16 16440000 124951126 (by decide)
  have hp_18 : PowerAt 387562 1943729982 1255615007 := doubleAt hp_17 1943729982 1255615007 (by decide)
  have hp_19 : PowerAt 775124 1115372471 298247867 := doubleAt hp_18 1115372471 298247867 (by decide)
  have hp_20 : PowerAt 1550249 286130038 591938785 := oddAt hp_19 286130038 591938785 (by decide)
  have hp_21 : PowerAt 3100498 1046218637 1780000570 := doubleAt hp_20 1046218637 1780000570 (by decide)
  have hp_22 : PowerAt 6200996 803527240 1767756761 := doubleAt hp_21 803527240 1767756761 (by decide)
  have hp_23 : PowerAt 12401992 412400495 1760979780 := doubleAt hp_22 412400495 1760979780 (by decide)
  have hp_24 : PowerAt 24803984 748132985 1968616047 := doubleAt hp_23 748132985 1968616047 (by decide)
  have hp_25 : PowerAt 49607968 2130277861 861259614 := doubleAt hp_24 2130277861 861259614 (by decide)
  have hp_26 : PowerAt 99215936 1869892162 40342266 := doubleAt hp_25 1869892162 40342266 (by decide)
  have hp_27 : PowerAt 198431872 2093786858 555766358 := doubleAt hp_26 2093786858 555766358 (by decide)
  exact fibre 717556 hp_27 (by decide)
private theorem tFact_hi_10 : V2.ZK.Honest.Trial.Domain.factored 717559 = point 1437967443 56582675 := by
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
  have hp_11 : PowerAt 3828 1746352134 291050841 := doubleAt hp_10 1746352134 291050841 (by decide)
  have hp_12 : PowerAt 7657 242200127 1356155294 := oddAt hp_11 242200127 1356155294 (by decide)
  have hp_13 : PowerAt 15315 93397751 179231761 := oddAt hp_12 93397751 179231761 (by decide)
  have hp_14 : PowerAt 30631 845356904 329875949 := oddAt hp_13 845356904 329875949 (by decide)
  have hp_15 : PowerAt 61263 546668153 1607422626 := oddAt hp_14 546668153 1607422626 (by decide)
  have hp_16 : PowerAt 122526 2135000587 145689207 := doubleAt hp_15 2135000587 145689207 (by decide)
  have hp_17 : PowerAt 245053 2130910377 1386275573 := oddAt hp_16 2130910377 1386275573 (by decide)
  have hp_18 : PowerAt 490106 912730376 1439336036 := doubleAt hp_17 912730376 1439336036 (by decide)
  have hp_19 : PowerAt 980213 1319118535 1304827790 := oddAt hp_18 1319118535 1304827790 (by decide)
  have hp_20 : PowerAt 1960426 1708608680 302174676 := doubleAt hp_19 1708608680 302174676 (by decide)
  have hp_21 : PowerAt 3920852 1951840953 654987374 := doubleAt hp_20 1951840953 654987374 (by decide)
  have hp_22 : PowerAt 7841705 930375765 400453491 := oddAt hp_21 930375765 400453491 (by decide)
  have hp_23 : PowerAt 15683410 723992446 321520696 := doubleAt hp_22 723992446 321520696 (by decide)
  have hp_24 : PowerAt 31366820 358570346 829141651 := doubleAt hp_23 358570346 829141651 (by decide)
  have hp_25 : PowerAt 62733640 1190191234 116723517 := doubleAt hp_24 1190191234 116723517 (by decide)
  have hp_26 : PowerAt 125467280 1877604794 1638167039 := doubleAt hp_25 1877604794 1638167039 (by decide)
  have hp_27 : PowerAt 250934560 1813096423 396616178 := doubleAt hp_26 1813096423 396616178 (by decide)
  have hp_28 : PowerAt 501869120 2081816684 1419415953 := doubleAt hp_27 2081816684 1419415953 (by decide)
  have hp_29 : PowerAt 1003738240 1437967443 56582675 := doubleAt hp_28 1437967443 56582675 (by decide)
  exact fibre 717559 hp_29 (by decide)
private theorem tFact_u_10 : V2.ZK.Honest.Trial.Domain.factored 717558 = point 2090900972 1437967443 := by
  have hp_0 : PowerAt 1 2 1268011823 := seed
  have hp_1 : PowerAt 3 26 1840308169 := oddAt hp_0 26 1840308169 (by decide)
  have hp_2 : PowerAt 6 1351 1206744320 := doubleAt hp_1 1351 1206744320 (by decide)
  have hp_3 : PowerAt 13 13623482 287907154 := oddAt hp_2 13623482 287907154 (by decide)
  have hp_4 : PowerAt 27 786540561 1772609839 := oddAt hp_3 786540561 1772609839 (by decide)
  have hp_5 : PowerAt 55 1031310599 2131224704 := oddAt hp_4 1031310599 2131224704 (by decide)
  have hp_6 : PowerAt 111 458549166 1350497021 := oddAt hp_5 458549166 1350497021 (by decide)
  have hp_7 : PowerAt 222 727910565 2105491058 := doubleAt hp_6 727910565 2105491058 (by decide)
  have hp_8 : PowerAt 445 1613462439 1162512714 := oddAt hp_7 1613462439 1162512714 (by decide)
  have hp_9 : PowerAt 890 472538722 237444208 := doubleAt hp_8 472538722 237444208 (by decide)
  have hp_10 : PowerAt 1780 575498665 1775141050 := doubleAt hp_9 575498665 1775141050 (by decide)
  have hp_11 : PowerAt 3561 1705654437 1794168123 := oddAt hp_10 1705654437 1794168123 (by decide)
  have hp_12 : PowerAt 7123 659358570 2010802940 := oddAt hp_11 659358570 2010802940 (by decide)
  have hp_13 : PowerAt 14247 68033053 468024784 := oddAt hp_12 68033053 468024784 (by decide)
  have hp_14 : PowerAt 28495 1614866081 299216110 := oddAt hp_13 1614866081 299216110 (by decide)
  have hp_15 : PowerAt 56990 1364088885 1934738610 := doubleAt hp_14 1364088885 1934738610 (by decide)
  have hp_16 : PowerAt 113981 530041741 1317768760 := oddAt hp_15 530041741 1317768760 (by decide)
  have hp_17 : PowerAt 227962 1609976968 1444765094 := doubleAt hp_16 1609976968 1444765094 (by decide)
  have hp_18 : PowerAt 455925 760210824 1052135107 := oddAt hp_17 760210824 1052135107 (by decide)
  have hp_19 : PowerAt 911850 797830916 559744644 := doubleAt hp_18 797830916 559744644 (by decide)
  have hp_20 : PowerAt 1823700 1719050737 2068118132 := doubleAt hp_19 1719050737 2068118132 (by decide)
  have hp_21 : PowerAt 3647401 350536564 2113556936 := oddAt hp_20 350536564 2113556936 (by decide)
  have hp_22 : PowerAt 7294802 1048970490 416371533 := doubleAt hp_21 1048970490 416371533 (by decide)
  have hp_23 : PowerAt 14589604 1488341648 474733387 := doubleAt hp_22 1488341648 474733387 (by decide)
  have hp_24 : PowerAt 29179208 803632708 905639574 := doubleAt hp_23 803632708 905639574 (by decide)
  have hp_25 : PowerAt 58358416 92225462 1519646316 := doubleAt hp_24 92225462 1519646316 (by decide)
  have hp_26 : PowerAt 116716832 1163332028 1553674392 := doubleAt hp_25 1163332028 1553674392 (by decide)
  have hp_27 : PowerAt 233433664 929933179 1224691888 := doubleAt hp_26 929933179 1224691888 (by decide)
  have hp_28 : PowerAt 466867328 2090900972 1437967443 := doubleAt hp_27 2090900972 1437967443 (by decide)
  exact fibre 717558 hp_28 (by decide)
theorem tGeom_10 :
    fibrePt (transferOrd ⟨10, by decide⟩) = ((2090900972 : M), (1437967443 : M)) ∧
    lineX (transferOrd ⟨10, by decide⟩).1 = (920924413 : M) ∧
    lineY (transferOrd ⟨10, by decide⟩).1 = (1014588885 : M) ∧
    lineZ (transferOrd ⟨10, by decide⟩).1 = (1059320921 : M) ∧
    zNode (transferOrd ⟨10, by decide⟩).1 = (1298819875 : M) := by
  have hu : (Exchange.line (transferOrd ⟨10, by decide⟩)).val = 717558 := by decide
  have hlo : (Exchange.line ((transferOrd ⟨10, by decide⟩).1, 0)).val = 717556 := by decide
  have hhi : (Exchange.line ((transferOrd ⟨10, by decide⟩).1, 3)).val = 717559 := by decide
  have hpt : fibrePt (transferOrd ⟨10, by decide⟩) = ((2090900972 : M), (1437967443 : M)) :=
    fibrePt_of_factored _ (by rw [hu]; exact tFact_u_10)
  have hlx : lineX (transferOrd ⟨10, by decide⟩).1 = (920924413 : M) :=
    (lineX_of_factored _ (by rw [hlo]; exact tFact_lo_10)).trans (by decide)
  have hly : lineY (transferOrd ⟨10, by decide⟩).1 = (1014588885 : M) :=
    (lineY_of_factored _ (by rw [hhi]; exact tFact_hi_10)).trans (by decide)
  have hlz : lineZ (transferOrd ⟨10, by decide⟩).1 = (1059320921 : M) :=
    (lineZ_of_lineX _ hlx).trans (by decide)
  have hzn : zNode (transferOrd ⟨10, by decide⟩).1 = (1298819875 : M) :=
    (zNode_of_lineZ _ hlz).trans (by decide)
  exact ⟨hpt, hlx, hly, hlz, hzn⟩

private theorem tGoodRow_10 :
    GoodRow (transferOrd ⟨10, by decide⟩) (fun k => Run.hint tProof ⟨10, by decide⟩ k) := by
  have hu : (Exchange.line (transferOrd ⟨10, by decide⟩)).val = 717558 := by decide
  have hlo : (Exchange.line ((transferOrd ⟨10, by decide⟩).1, 0)).val = 717556 := by decide
  have hhi : (Exchange.line ((transferOrd ⟨10, by decide⟩).1, 3)).val = 717559 := by decide
  have hw : (fun k => Run.hint tProof ⟨10, by decide⟩ k) = row 1958591748 1200148647 1940141522 278568577 627591187 := by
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

private theorem tFact_lo_11 : V2.ZK.Honest.Trial.Domain.factored 1465780 = point 42536365 1414960428 := by
  have hp_0 : PowerAt 1 2 1268011823 := seed
  have hp_1 : PowerAt 2 7 777079998 := doubleAt hp_0 7 777079998 (by decide)
  have hp_2 : PowerAt 5 362 873982426 := oddAt hp_1 362 873982426 (by decide)
  have hp_3 : PowerAt 11 978122 536515175 := oddAt hp_2 978122 536515175 (by decide)
  have hp_4 : PowerAt 22 37364290 2024302508 := doubleAt hp_3 37364290 2024302508 (by decide)
  have hp_5 : PowerAt 45 1184649672 663036851 := oddAt hp_4 1184649672 663036851 (by decide)
  have hp_6 : PowerAt 91 924358641 1577205411 := oddAt hp_5 924358641 1577205411 (by decide)
  have hp_7 : PowerAt 182 2049618010 1067206337 := doubleAt hp_6 2049618010 1067206337 (by decide)
  have hp_8 : PowerAt 365 980841149 1557362981 := oddAt hp_7 980841149 1557362981 (by decide)
  have hp_9 : PowerAt 731 1148366908 1194118414 := oddAt hp_8 1148366908 1194118414 (by decide)
  have hp_10 : PowerAt 1463 1833579445 260892746 := oddAt hp_9 1833579445 260892746 (by decide)
  have hp_11 : PowerAt 2926 1556894234 186906559 := doubleAt hp_10 1556894234 186906559 (by decide)
  have hp_12 : PowerAt 5853 366902594 957187820 := oddAt hp_11 366902594 957187820 (by decide)
  have hp_13 : PowerAt 11706 654053808 1837813898 := doubleAt hp_12 654053808 1837813898 (by decide)
  have hp_14 : PowerAt 23412 1060169675 1492840045 := doubleAt hp_13 1060169675 1492840045 (by decide)
  have hp_15 : PowerAt 46825 925569704 1280373691 := oddAt hp_14 925569704 1280373691 (by decide)
  have hp_16 : PowerAt 93651 872064109 974446396 := oddAt hp_15 872064109 974446396 (by decide)
  have hp_17 : PowerAt 187302 590805109 1277628860 := doubleAt hp_16 590805109 1277628860 (by decide)
  have hp_18 : PowerAt 374605 554945526 1952853785 := oddAt hp_17 554945526 1952853785 (by decide)
  have hp_19 : PowerAt 749210 991990076 1861409694 := doubleAt hp_18 991990076 1861409694 (by decide)
  have hp_20 : PowerAt 1498421 1260087711 529934248 := oddAt hp_19 1260087711 529934248 (by decide)
  have hp_21 : PowerAt 2996842 308276428 1536069794 := doubleAt hp_20 308276428 1536069794 (by decide)
  have hp_22 : PowerAt 5993684 438831640 6718782 := doubleAt hp_21 438831640 6718782 (by decide)
  have hp_23 : PowerAt 11987368 444360127 1361820132 := doubleAt hp_22 444360127 1361820132 (by decide)
  have hp_24 : PowerAt 23974736 367431031 644141952 := doubleAt hp_23 367431031 644141952 (by decide)
  have hp_25 : PowerAt 47949472 327099905 1507526043 := doubleAt hp_24 327099905 1507526043 (by decide)
  have hp_26 : PowerAt 95898944 1194660652 1720293594 := doubleAt hp_25 1194660652 1720293594 (by decide)
  have hp_27 : PowerAt 191797888 42536365 1414960428 := doubleAt hp_26 42536365 1414960428 (by decide)
  exact fibre 1465780 hp_27 (by decide)
private theorem tFact_hi_11 : V2.ZK.Honest.Trial.Domain.factored 1465783 = point 1136644557 781396256 := by
  have hp_0 : PowerAt 1 2 1268011823 := seed
  have hp_1 : PowerAt 3 26 1840308169 := oddAt hp_0 26 1840308169 (by decide)
  have hp_2 : PowerAt 7 5042 1805511207 := oddAt hp_1 5042 1805511207 (by decide)
  have hp_3 : PowerAt 14 50843527 408652122 := doubleAt hp_2 50843527 408652122 (by decide)
  have hp_4 : PowerAt 29 782111509 2035208250 := oddAt hp_3 782111509 2035208250 (by decide)
  have hp_5 : PowerAt 59 329531323 1831382818 := oddAt hp_4 329531323 1831382818 (by decide)
  have hp_6 : PowerAt 118 2029146254 280154270 := doubleAt hp_5 2029146254 280154270 (by decide)
  have hp_7 : PowerAt 237 1434289749 1293959886 := oddAt hp_6 1434289749 1293959886 (by decide)
  have hp_8 : PowerAt 475 472398784 1073235775 := oddAt hp_7 472398784 1073235775 (by decide)
  have hp_9 : PowerAt 950 4681106 219594385 := doubleAt hp_8 4681106 219594385 (by decide)
  have hp_10 : PowerAt 1901 148922972 471632994 := oddAt hp_9 148922972 471632994 (by decide)
  have hp_11 : PowerAt 3803 638434046 1970139380 := oddAt hp_10 638434046 1970139380 (by decide)
  have hp_12 : PowerAt 7607 1048167468 773331341 := oddAt hp_11 1048167468 773331341 (by decide)
  have hp_13 : PowerAt 15214 1825809120 1605483538 := doubleAt hp_12 1825809120 1605483538 (by decide)
  have hp_14 : PowerAt 30429 1481313600 886366086 := oddAt hp_13 1481313600 886366086 (by decide)
  have hp_15 : PowerAt 60858 36559987 1787430590 := doubleAt hp_14 36559987 1787430590 (by decide)
  have hp_16 : PowerAt 121716 345683445 1308968688 := doubleAt hp_15 345683445 1308968688 (by decide)
  have hp_17 : PowerAt 243433 358270860 1125658435 := oddAt hp_16 358270860 1125658435 (by decide)
  have hp_18 : PowerAt 486867 470300391 183147941 := oddAt hp_17 470300391 183147941 (by decide)
  have hp_19 : PowerAt 973734 280214009 620898159 := doubleAt hp_18 280214009 620898159 (by decide)
  have hp_20 : PowerAt 1947469 947795944 1886175533 := oddAt hp_19 947795944 1886175533 (by decide)
  have hp_21 : PowerAt 3894938 1527308097 1000888553 := doubleAt hp_20 1527308097 1000888553 (by decide)
  have hp_22 : PowerAt 7789877 718866415 1205419418 := oddAt hp_21 718866415 1205419418 (by decide)
  have hp_23 : PowerAt 15579754 1535745188 808298358 := doubleAt hp_22 1535745188 808298358 (by decide)
  have hp_24 : PowerAt 31159508 1101860726 1137369329 := doubleAt hp_23 1101860726 1137369329 (by decide)
  have hp_25 : PowerAt 62319016 1748725798 1924069737 := doubleAt hp_24 1748725798 1924069737 (by decide)
  have hp_26 : PowerAt 124638032 789311223 660259516 := doubleAt hp_25 789311223 660259516 (by decide)
  have hp_27 : PowerAt 249276064 1462365653 340743253 := doubleAt hp_26 1462365653 340743253 (by decide)
  have hp_28 : PowerAt 498552128 420626565 319478881 := doubleAt hp_27 420626565 319478881 (by decide)
  have hp_29 : PowerAt 997104256 1136644557 781396256 := doubleAt hp_28 1136644557 781396256 (by decide)
  exact fibre 1465783 hp_29 (by decide)
theorem tGeom_11 :
    fibrePt (transferOrd ⟨11, by decide⟩) = ((42536365 : M), (1414960428 : M)) ∧
    lineX (transferOrd ⟨11, by decide⟩).1 = (803456042 : M) ∧
    lineY (transferOrd ⟨11, by decide⟩).1 = (1533319809 : M) ∧
    lineZ (transferOrd ⟨11, by decide⟩).1 = (1835950202 : M) ∧
    zNode (transferOrd ⟨11, by decide⟩).1 = (495201092 : M) := by
  have hu : (Exchange.line (transferOrd ⟨11, by decide⟩)).val = 1465780 := by decide
  have hlo : (Exchange.line ((transferOrd ⟨11, by decide⟩).1, 0)).val = 1465780 := by decide
  have hhi : (Exchange.line ((transferOrd ⟨11, by decide⟩).1, 3)).val = 1465783 := by decide
  have hpt : fibrePt (transferOrd ⟨11, by decide⟩) = ((42536365 : M), (1414960428 : M)) :=
    fibrePt_of_factored _ (by rw [hu]; exact tFact_lo_11)
  have hlx : lineX (transferOrd ⟨11, by decide⟩).1 = (803456042 : M) :=
    (lineX_of_factored _ (by rw [hlo]; exact tFact_lo_11)).trans (by decide)
  have hly : lineY (transferOrd ⟨11, by decide⟩).1 = (1533319809 : M) :=
    (lineY_of_factored _ (by rw [hhi]; exact tFact_hi_11)).trans (by decide)
  have hlz : lineZ (transferOrd ⟨11, by decide⟩).1 = (1835950202 : M) :=
    (lineZ_of_lineX _ hlx).trans (by decide)
  have hzn : zNode (transferOrd ⟨11, by decide⟩).1 = (495201092 : M) :=
    (zNode_of_lineZ _ hlz).trans (by decide)
  exact ⟨hpt, hlx, hly, hlz, hzn⟩

private theorem tGoodRow_11 :
    GoodRow (transferOrd ⟨11, by decide⟩) (fun k => Run.hint tProof ⟨11, by decide⟩ k) := by
  have hu : (Exchange.line (transferOrd ⟨11, by decide⟩)).val = 1465780 := by decide
  have hlo : (Exchange.line ((transferOrd ⟨11, by decide⟩).1, 0)).val = 1465780 := by decide
  have hhi : (Exchange.line ((transferOrd ⟨11, by decide⟩).1, 3)).val = 1465783 := by decide
  have hw : (fun k => Run.hint tProof ⟨11, by decide⟩ k) = row 591202789 2035276041 2060634526 213085590 411585702 := by
    funext k; fin_cases k
    · exact tHints_11.1
    · exact tHints_11.2.1
    · exact tHints_11.2.2.1
    · exact tHints_11.2.2.2.1
    · exact tHints_11.2.2.2.2
  rw [hw]
  refine verifyRow (transferOrd ⟨11, by decide⟩) _ (by rw [hu]; exact tFact_lo_11)
    (by rw [hlo]; exact tFact_lo_11) (by rw [hhi]; exact tFact_hi_11) ?_
  intro k; fin_cases k <;> exact ⟨by decide, by decide⟩

private theorem tFact_lo_12 : V2.ZK.Honest.Trial.Domain.factored 613100 = point 790891749 1128375154 := by
  have hp_0 : PowerAt 1 2 1268011823 := seed
  have hp_1 : PowerAt 3 26 1840308169 := oddAt hp_0 26 1840308169 (by decide)
  have hp_2 : PowerAt 6 1351 1206744320 := doubleAt hp_1 1351 1206744320 (by decide)
  have hp_3 : PowerAt 13 13623482 287907154 := oddAt hp_2 13623482 287907154 (by decide)
  have hp_4 : PowerAt 27 786540561 1772609839 := oddAt hp_3 786540561 1772609839 (by decide)
  have hp_5 : PowerAt 55 1031310599 2131224704 := oddAt hp_4 1031310599 2131224704 (by decide)
  have hp_6 : PowerAt 110 1871453256 445548378 := doubleAt hp_5 1871453256 445548378 (by decide)
  have hp_7 : PowerAt 221 1818458494 2013272533 := oddAt hp_6 1818458494 2013272533 (by decide)
  have hp_8 : PowerAt 442 969476270 914192185 := doubleAt hp_7 969476270 914192185 (by decide)
  have hp_9 : PowerAt 885 1307322035 151923626 := oddAt hp_8 1307322035 151923626 (by decide)
  have hp_10 : PowerAt 1771 121204118 2032558571 := oddAt hp_9 121204118 2032558571 (by decide)
  have hp_11 : PowerAt 3542 1614474055 716162490 := doubleAt hp_10 1614474055 716162490 (by decide)
  have hp_12 : PowerAt 7085 107798461 952654571 := oddAt hp_11 107798461 952654571 (by decide)
  have hp_13 : PowerAt 14170 1319814714 641141279 := doubleAt hp_12 1319814714 641141279 (by decide)
  have hp_14 : PowerAt 28341 1394430186 559638173 := oddAt hp_13 1394430186 559638173 (by decide)
  have hp_15 : PowerAt 56682 1092502292 1411221422 := doubleAt hp_14 1092502292 1411221422 (by decide)
  have hp_16 : PowerAt 113364 650672559 402655998 := doubleAt hp_15 650672559 402655998 (by decide)
  have hp_17 : PowerAt 226729 930963507 1101637288 := oddAt hp_16 930963507 1101637288 (by decide)
  have hp_18 : PowerAt 453458 805635909 261411893 := doubleAt hp_17 805635909 261411893 (by decide)
  have hp_19 : PowerAt 906916 1976908925 1066935071 := doubleAt hp_18 1976908925 1066935071 (by decide)
  have hp_20 : PowerAt 1813833 1994951787 394243584 := oddAt hp_19 1994951787 394243584 (by decide)
  have hp_21 : PowerAt 3627666 1121401912 1454653237 := doubleAt hp_20 1121401912 1454653237 (by decide)
  have hp_22 : PowerAt 7255332 1849907339 1175451512 := doubleAt hp_21 1849907339 1175451512 (by decide)
  have hp_23 : PowerAt 14510664 347831854 821978956 := doubleAt hp_22 347831854 821978956 (by decide)
  have hp_24 : PowerAt 29021328 293729450 1644361605 := doubleAt hp_23 293729450 1644361605 (by decide)
  have hp_25 : PowerAt 58042656 656085923 211817230 := doubleAt hp_24 656085923 211817230 (by decide)
  have hp_26 : PowerAt 116085312 934035188 660028120 := doubleAt hp_25 934035188 660028120 (by decide)
  have hp_27 : PowerAt 232170624 790891749 1128375154 := doubleAt hp_26 790891749 1128375154 (by decide)
  exact fibre 613100 hp_27 (by decide)
private theorem tFact_hi_12 : V2.ZK.Honest.Trial.Domain.factored 613103 = point 1262916637 668208538 := by
  have hp_0 : PowerAt 1 2 1268011823 := seed
  have hp_1 : PowerAt 3 26 1840308169 := oddAt hp_0 26 1840308169 (by decide)
  have hp_2 : PowerAt 7 5042 1805511207 := oddAt hp_1 5042 1805511207 (by decide)
  have hp_3 : PowerAt 15 189750626 1346701334 := oddAt hp_2 189750626 1346701334 (by decide)
  have hp_4 : PowerAt 30 1662541195 209556625 := doubleAt hp_3 1662541195 209556625 (by decide)
  have hp_5 : PowerAt 61 1141618368 506862428 := oddAt hp_4 1141618368 506862428 (by decide)
  have hp_6 : PowerAt 123 830648882 1820319682 := oddAt hp_5 830648882 1820319682 (by decide)
  have hp_7 : PowerAt 247 1816092284 1450828631 := oddAt hp_6 1816092284 1450828631 (by decide)
  have hp_8 : PowerAt 494 1055176129 673017746 := doubleAt hp_7 1055176129 673017746 (by decide)
  have hp_9 : PowerAt 989 2093022632 738991578 := oddAt hp_8 2093022632 738991578 (by decide)
  have hp_10 : PowerAt 1978 1641617761 264527588 := doubleAt hp_9 1641617761 264527588 (by decide)
  have hp_11 : PowerAt 3957 1455187739 585732384 := oddAt hp_10 1455187739 585732384 (by decide)
  have hp_12 : PowerAt 7915 2072462932 515917239 := oddAt hp_11 2072462932 515917239 (by decide)
  have hp_13 : PowerAt 15830 1581329248 1890212209 := doubleAt hp_12 1581329248 1890212209 (by decide)
  have hp_14 : PowerAt 31661 721749176 78390246 := oddAt hp_13 721749176 78390246 (by decide)
  have hp_15 : PowerAt 63322 460801851 1186123913 := doubleAt hp_14 460801851 1186123913 (by decide)
  have hp_16 : PowerAt 126645 1467832015 1923422200 := oddAt hp_15 1467832015 1923422200 (by decide)
  have hp_17 : PowerAt 253290 583348284 1744852377 := doubleAt hp_16 583348284 1744852377 (by decide)
  have hp_18 : PowerAt 506580 2109800171 2050759834 := doubleAt hp_17 2109800171 2050759834 (by decide)
  have hp_19 : PowerAt 1013161 1344078659 526131921 := oddAt hp_18 1344078659 526131921 (by decide)
  have hp_20 : PowerAt 2026322 515497056 1034322500 := doubleAt hp_19 515497056 1034322500 (by decide)
  have hp_21 : PowerAt 4052644 262840922 1084729769 := doubleAt hp_20 262840922 1084729769 (by decide)
  have hp_22 : PowerAt 8105289 1207920405 627955240 := oddAt hp_21 1207920405 627955240 (by decide)
  have hp_23 : PowerAt 16210578 665745250 69503503 := doubleAt hp_22 665745250 69503503 (by decide)
  have hp_24 : PowerAt 32421156 1382219808 1699296430 := doubleAt hp_23 1382219808 1699296430 (by decide)
  have hp_25 : PowerAt 64842312 462311798 188982384 := doubleAt hp_24 462311798 188982384 (by decide)
  have hp_26 : PowerAt 129684624 1166349820 1099173130 := doubleAt hp_25 1166349820 1099173130 (by decide)
  have hp_27 : PowerAt 259369248 788180038 1571547819 := doubleAt hp_26 788180038 1571547819 (by decide)
  have hp_28 : PowerAt 518738496 1271428031 1276678624 := doubleAt hp_27 1271428031 1276678624 (by decide)
  have hp_29 : PowerAt 1037476992 1262916637 668208538 := doubleAt hp_28 1262916637 668208538 (by decide)
  exact fibre 613103 hp_29 (by decide)
theorem tGeom_12 :
    fibrePt (transferOrd ⟨12, by decide⟩) = ((1262916637 : M), (668208538 : M)) ∧
    lineX (transferOrd ⟨12, by decide⟩).1 = (282431728 : M) ∧
    lineY (transferOrd ⟨12, by decide⟩).1 = (2141507466 : M) ∧
    lineZ (transferOrd ⟨12, by decide⟩).1 = (122376993 : M) ∧
    zNode (transferOrd ⟨12, by decide⟩).1 = (1031645015 : M) := by
  have hu : (Exchange.line (transferOrd ⟨12, by decide⟩)).val = 613103 := by decide
  have hlo : (Exchange.line ((transferOrd ⟨12, by decide⟩).1, 0)).val = 613100 := by decide
  have hhi : (Exchange.line ((transferOrd ⟨12, by decide⟩).1, 3)).val = 613103 := by decide
  have hpt : fibrePt (transferOrd ⟨12, by decide⟩) = ((1262916637 : M), (668208538 : M)) :=
    fibrePt_of_factored _ (by rw [hu]; exact tFact_hi_12)
  have hlx : lineX (transferOrd ⟨12, by decide⟩).1 = (282431728 : M) :=
    (lineX_of_factored _ (by rw [hlo]; exact tFact_lo_12)).trans (by decide)
  have hly : lineY (transferOrd ⟨12, by decide⟩).1 = (2141507466 : M) :=
    (lineY_of_factored _ (by rw [hhi]; exact tFact_hi_12)).trans (by decide)
  have hlz : lineZ (transferOrd ⟨12, by decide⟩).1 = (122376993 : M) :=
    (lineZ_of_lineX _ hlx).trans (by decide)
  have hzn : zNode (transferOrd ⟨12, by decide⟩).1 = (1031645015 : M) :=
    (zNode_of_lineZ _ hlz).trans (by decide)
  exact ⟨hpt, hlx, hly, hlz, hzn⟩

private theorem tGoodRow_12 :
    GoodRow (transferOrd ⟨12, by decide⟩) (fun k => Run.hint tProof ⟨12, by decide⟩ k) := by
  have hu : (Exchange.line (transferOrd ⟨12, by decide⟩)).val = 613103 := by decide
  have hlo : (Exchange.line ((transferOrd ⟨12, by decide⟩).1, 0)).val = 613100 := by decide
  have hhi : (Exchange.line ((transferOrd ⟨12, by decide⟩).1, 3)).val = 613103 := by decide
  have hw : (fun k => Run.hint tProof ⟨12, by decide⟩ k) = row 1238948925 1251827198 1976626056 1966072411 1771165496 := by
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

private theorem tFact_lo_13 : V2.ZK.Honest.Trial.Domain.factored 519080 = point 118518103 876271244 := by
  have hp_0 : PowerAt 1 2 1268011823 := seed
  have hp_1 : PowerAt 2 7 777079998 := doubleAt hp_0 7 777079998 (by decide)
  have hp_2 : PowerAt 5 362 873982426 := oddAt hp_1 362 873982426 (by decide)
  have hp_3 : PowerAt 10 262087 1403084206 := doubleAt hp_2 262087 1403084206 (by decide)
  have hp_4 : PowerAt 21 1605013240 168852095 := oddAt hp_3 1605013240 168852095 (by decide)
  have hp_5 : PowerAt 43 1302319644 1518526673 := oddAt hp_4 1302319644 1518526673 (by decide)
  have hp_6 : PowerAt 87 1648565317 52537112 := oddAt hp_5 1648565317 52537112 (by decide)
  have hp_7 : PowerAt 174 1566056996 1745888105 := doubleAt hp_6 1566056996 1745888105 (by decide)
  have hp_8 : PowerAt 349 333063580 1384641728 := oddAt hp_7 333063580 1384641728 (by decide)
  have hp_9 : PowerAt 698 2090163203 1393260098 := doubleAt hp_8 2090163203 1393260098 (by decide)
  have hp_10 : PowerAt 1397 1831275234 1858530649 := oddAt hp_9 1831275234 1858530649 (by decide)
  have hp_11 : PowerAt 2795 66967958 1627794377 := oddAt hp_10 66967958 1627794377 (by decide)
  have hp_12 : PowerAt 5591 246759244 1713133954 := oddAt hp_11 246759244 1713133954 (by decide)
  have hp_13 : PowerAt 11183 657611981 613840979 := oddAt hp_12 657611981 613840979 (by decide)
  have hp_14 : PowerAt 22367 1345677515 1952879156 := oddAt hp_13 1345677515 1952879156 (by decide)
  have hp_15 : PowerAt 44735 978675886 1245962074 := oddAt hp_14 978675886 1245962074 (by decide)
  have hp_16 : PowerAt 89470 1105128509 1999723614 := doubleAt hp_15 1105128509 1999723614 (by decide)
  have hp_17 : PowerAt 178940 1600447847 965255628 := doubleAt hp_16 1600447847 965255628 (by decide)
  have hp_18 : PowerAt 357880 2118321915 1653255689 := doubleAt hp_17 2118321915 1653255689 (by decide)
  have hp_19 : PowerAt 715761 1918968807 300117800 := oddAt hp_18 1918968807 300117800 (by decide)
  have hp_20 : PowerAt 1431522 949524538 1965018860 := doubleAt hp_19 949524538 1965018860 (by decide)
  have hp_21 : PowerAt 2863044 819351681 938809888 := doubleAt hp_20 819351681 938809888 (by decide)
  have hp_22 : PowerAt 5726088 1195247725 1837861322 := doubleAt hp_21 1195247725 1837861322 (by decide)
  have hp_23 : PowerAt 11452176 1702091683 1161359482 := doubleAt hp_22 1702091683 1161359482 (by decide)
  have hp_24 : PowerAt 22904352 2123829896 1363813052 := doubleAt hp_23 2123829896 1363813052 (by decide)
  have hp_25 : PowerAt 45808704 1978863123 1983458966 := doubleAt hp_24 1978863123 1983458966 (by decide)
  have hp_26 : PowerAt 91617408 118518103 876271244 := doubleAt hp_25 118518103 876271244 (by decide)
  exact fibre 519080 hp_26 (by decide)
private theorem tFact_hi_13 : V2.ZK.Honest.Trial.Domain.factored 519083 = point 848997674 1544438964 := by
  have hp_0 : PowerAt 1 2 1268011823 := seed
  have hp_1 : PowerAt 3 26 1840308169 := oddAt hp_0 26 1840308169 (by decide)
  have hp_2 : PowerAt 6 1351 1206744320 := doubleAt hp_1 1351 1206744320 (by decide)
  have hp_3 : PowerAt 13 13623482 287907154 := oddAt hp_2 13623482 287907154 (by decide)
  have hp_4 : PowerAt 26 1680257403 1306646628 := doubleAt hp_3 1680257403 1306646628 (by decide)
  have hp_5 : PowerAt 53 229109997 409681538 := oddAt hp_4 229109997 409681538 (by decide)
  have hp_6 : PowerAt 106 382757218 311908650 := doubleAt hp_5 382757218 311908650 (by decide)
  have hp_7 : PowerAt 213 1005480520 1074898100 := oddAt hp_6 1005480520 1074898100 (by decide)
  have hp_8 : PowerAt 427 49575956 403696603 := oddAt hp_7 49575956 403696603 (by decide)
  have hp_9 : PowerAt 855 1284292372 1935550534 := oddAt hp_8 1284292372 1935550534 (by decide)
  have hp_10 : PowerAt 1710 881667701 761021741 := doubleAt hp_9 881667701 761021741 (by decide)
  have hp_11 : PowerAt 3421 1943446772 481225275 := oddAt hp_10 1943446772 481225275 (by decide)
  have hp_12 : PowerAt 6842 639451598 437819431 := doubleAt hp_11 639451598 437819431 (by decide)
  have hp_13 : PowerAt 13685 536826008 964655899 := oddAt hp_12 536826008 964655899 (by decide)
  have hp_14 : PowerAt 27371 1745528352 139325078 := oddAt hp_13 1745528352 139325078 (by decide)
  have hp_15 : PowerAt 54743 441191564 1129215617 := oddAt hp_14 441191564 1129215617 (by decide)
  have hp_16 : PowerAt 109487 118855148 1664039595 := oddAt hp_15 118855148 1664039595 (by decide)
  have hp_17 : PowerAt 218975 1841269639 190075248 := oddAt hp_16 1841269639 190075248 (by decide)
  have hp_18 : PowerAt 437951 916016902 1681017383 := oddAt hp_17 916016902 1681017383 (by decide)
  have hp_19 : PowerAt 875902 1505070303 674758230 := doubleAt hp_18 1505070303 674758230 (by decide)
  have hp_20 : PowerAt 1751804 460605264 2042044005 := doubleAt hp_19 460605264 2042044005 (by decide)
  have hp_21 : PowerAt 3503608 880927085 856516985 := doubleAt hp_20 880927085 856516985 (by decide)
  have hp_22 : PowerAt 7007217 1799644868 1326901067 := oddAt hp_21 1799644868 1326901067 (by decide)
  have hp_23 : PowerAt 14014434 1720356058 1908981982 := doubleAt hp_22 1720356058 1908981982 (by decide)
  have hp_24 : PowerAt 28028868 1700339759 1786876101 := doubleAt hp_23 1700339759 1786876101 (by decide)
  have hp_25 : PowerAt 56057736 368138996 1130836618 := doubleAt hp_24 368138996 1130836618 (by decide)
  have hp_26 : PowerAt 112115472 1459020544 1865509897 := doubleAt hp_25 1459020544 1865509897 (by decide)
  have hp_27 : PowerAt 224230944 280836724 1778077575 := doubleAt hp_26 280836724 1778077575 (by decide)
  have hp_28 : PowerAt 448461888 1034048982 1423404332 := doubleAt hp_27 1034048982 1423404332 (by decide)
  have hp_29 : PowerAt 896923776 848997674 1544438964 := doubleAt hp_28 848997674 1544438964 (by decide)
  exact fibre 519083 hp_29 (by decide)
theorem tGeom_13 :
    fibrePt (transferOrd ⟨13, by decide⟩) = ((848997674 : M), (1544438964 : M)) ∧
    lineX (transferOrd ⟨13, by decide⟩).1 = (1055093797 : M) ∧
    lineY (transferOrd ⟨13, by decide⟩).1 = (257341996 : M) ∧
    lineZ (transferOrd ⟨13, by decide⟩).1 = (1919611925 : M) ∧
    zNode (transferOrd ⟨13, by decide⟩).1 = (1220922297 : M) := by
  have hu : (Exchange.line (transferOrd ⟨13, by decide⟩)).val = 519083 := by decide
  have hlo : (Exchange.line ((transferOrd ⟨13, by decide⟩).1, 0)).val = 519080 := by decide
  have hhi : (Exchange.line ((transferOrd ⟨13, by decide⟩).1, 3)).val = 519083 := by decide
  have hpt : fibrePt (transferOrd ⟨13, by decide⟩) = ((848997674 : M), (1544438964 : M)) :=
    fibrePt_of_factored _ (by rw [hu]; exact tFact_hi_13)
  have hlx : lineX (transferOrd ⟨13, by decide⟩).1 = (1055093797 : M) :=
    (lineX_of_factored _ (by rw [hlo]; exact tFact_lo_13)).trans (by decide)
  have hly : lineY (transferOrd ⟨13, by decide⟩).1 = (257341996 : M) :=
    (lineY_of_factored _ (by rw [hhi]; exact tFact_hi_13)).trans (by decide)
  have hlz : lineZ (transferOrd ⟨13, by decide⟩).1 = (1919611925 : M) :=
    (lineZ_of_lineX _ hlx).trans (by decide)
  have hzn : zNode (transferOrd ⟨13, by decide⟩).1 = (1220922297 : M) :=
    (zNode_of_lineZ _ hlz).trans (by decide)
  exact ⟨hpt, hlx, hly, hlz, hzn⟩

private theorem tGoodRow_13 :
    GoodRow (transferOrd ⟨13, by decide⟩) (fun k => Run.hint tProof ⟨13, by decide⟩ k) := by
  have hu : (Exchange.line (transferOrd ⟨13, by decide⟩)).val = 519083 := by decide
  have hlo : (Exchange.line ((transferOrd ⟨13, by decide⟩).1, 0)).val = 519080 := by decide
  have hhi : (Exchange.line ((transferOrd ⟨13, by decide⟩).1, 3)).val = 519083 := by decide
  have hw : (fun k => Run.hint tProof ⟨13, by decide⟩ k) = row 454415561 1878670185 1467825558 592274275 1065015493 := by
    funext k; fin_cases k
    · exact tHints_13.1
    · exact tHints_13.2.1
    · exact tHints_13.2.2.1
    · exact tHints_13.2.2.2.1
    · exact tHints_13.2.2.2.2
  rw [hw]
  refine verifyRow (transferOrd ⟨13, by decide⟩) _ (by rw [hu]; exact tFact_hi_13)
    (by rw [hlo]; exact tFact_lo_13) (by rw [hhi]; exact tFact_hi_13) ?_
  intro k; fin_cases k <;> exact ⟨by decide, by decide⟩

private theorem tFact_lo_14 : V2.ZK.Honest.Trial.Domain.factored 2040128 = point 1592667063 1289051212 := by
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
  have hp_13 : PowerAt 10319 1510104231 905516916 := oddAt hp_12 1510104231 905516916 (by decide)
  have hp_14 : PowerAt 20639 656118399 617702873 := oddAt hp_13 656118399 617702873 (by decide)
  have hp_15 : PowerAt 41278 1898175596 271845372 := doubleAt hp_14 1898175596 271845372 (by decide)
  have hp_16 : PowerAt 82557 1909917810 54664637 := oddAt hp_15 1909917810 54664637 (by decide)
  have hp_17 : PowerAt 165114 1912917463 1543502687 := doubleAt hp_16 1912917463 1543502687 (by decide)
  have hp_18 : PowerAt 330228 1804939980 460144441 := doubleAt hp_17 1804939980 460144441 (by decide)
  have hp_19 : PowerAt 660456 468771531 1329831079 := doubleAt hp_18 468771531 1329831079 (by decide)
  have hp_20 : PowerAt 1320912 994632692 730605918 := doubleAt hp_19 994632692 730605918 (by decide)
  have hp_21 : PowerAt 2641824 794818669 1438801436 := doubleAt hp_20 794818669 1438801436 (by decide)
  have hp_22 : PowerAt 5283648 1392787866 2115877467 := doubleAt hp_21 1392787866 2115877467 (by decide)
  have hp_23 : PowerAt 10567296 1592667063 1289051212 := doubleAt hp_22 1592667063 1289051212 (by decide)
  exact fibre 2040128 hp_23 (by decide)
private theorem tFact_hi_14 : V2.ZK.Honest.Trial.Domain.factored 2040131 = point 407530983 1006490684 := by
  have hp_0 : PowerAt 1 2 1268011823 := seed
  have hp_1 : PowerAt 3 26 1840308169 := oddAt hp_0 26 1840308169 (by decide)
  have hp_2 : PowerAt 6 1351 1206744320 := doubleAt hp_1 1351 1206744320 (by decide)
  have hp_3 : PowerAt 12 3650401 742976494 := doubleAt hp_2 3650401 742976494 (by decide)
  have hp_4 : PowerAt 24 582862331 1771841829 := doubleAt hp_3 582862331 1771841829 (by decide)
  have hp_5 : PowerAt 48 1179671875 1031913030 := doubleAt hp_4 1179671875 1031913030 (by decide)
  have hp_6 : PowerAt 97 1433319239 2069664066 := oddAt hp_5 1433319239 2069664066 (by decide)
  have hp_7 : PowerAt 194 1182794174 308889576 := doubleAt hp_6 1182794174 308889576 (by decide)
  have hp_8 : PowerAt 389 1119546319 1056662496 := oddAt hp_7 1119546319 1056662496 (by decide)
  have hp_9 : PowerAt 778 1100417802 1192490472 := doubleAt hp_8 1100417802 1192490472 (by decide)
  have hp_10 : PowerAt 1556 2009328555 1966680890 := doubleAt hp_9 2009328555 1966680890 (by decide)
  have hp_11 : PowerAt 3112 319403162 829776308 := doubleAt hp_10 319403162 829776308 (by decide)
  have hp_12 : PowerAt 6224 572759547 939328932 := doubleAt hp_11 572759547 939328932 (by decide)
  have hp_13 : PowerAt 12449 1703256833 1264123565 := oddAt hp_12 1703256833 1264123565 (by decide)
  have hp_14 : PowerAt 24898 1119055240 71963165 := doubleAt hp_13 1119055240 71963165 (by decide)
  have hp_15 : PowerAt 49796 1000225137 1864784383 := doubleAt hp_14 1000225137 1864784383 (by decide)
  have hp_16 : PowerAt 99593 181365412 411794172 := oddAt hp_15 181365412 411794172 (by decide)
  have hp_17 : PowerAt 199187 36263285 1144584559 := oddAt hp_16 36263285 1144584559 (by decide)
  have hp_18 : PowerAt 398375 7088222 1838065291 := oddAt hp_17 7088222 1838065291 (by decide)
  have hp_19 : PowerAt 796751 328030421 597646873 := oddAt hp_18 328030421 597646873 (by decide)
  have hp_20 : PowerAt 1593503 1921239279 2042136255 := oddAt hp_19 1921239279 2042136255 (by decide)
  have hp_21 : PowerAt 3187006 159852915 1985698946 := doubleAt hp_20 159852915 1985698946 (by decide)
  have hp_22 : PowerAt 6374013 1781501925 678793668 := oddAt hp_21 1781501925 678793668 (by decide)
  have hp_23 : PowerAt 12748026 1176303025 1414040419 := doubleAt hp_22 1176303025 1414040419 (by decide)
  have hp_24 : PowerAt 25496052 970452815 1696184486 := doubleAt hp_23 970452815 1696184486 (by decide)
  have hp_25 : PowerAt 50992104 1024765845 1524232025 := doubleAt hp_24 1024765845 1524232025 (by decide)
  have hp_26 : PowerAt 101984208 230002389 1569284373 := doubleAt hp_25 230002389 1569284373 (by decide)
  have hp_27 : PowerAt 203968416 1488306052 201988593 := doubleAt hp_26 1488306052 201988593 (by decide)
  have hp_28 : PowerAt 407936832 986860268 1822061259 := doubleAt hp_27 986860268 1822061259 (by decide)
  have hp_29 : PowerAt 815873664 407530983 1006490684 := doubleAt hp_28 407530983 1006490684 (by decide)
  exact fibre 2040131 hp_29 (by decide)
theorem tGeom_14 :
    fibrePt (transferOrd ⟨14, by decide⟩) = ((407530983 : M), (1006490684 : M)) ∧
    lineX (transferOrd ⟨14, by decide⟩).1 = (1950683232 : M) ∧
    lineY (transferOrd ⟨14, by decide⟩).1 = (447559133 : M) ∧
    lineZ (transferOrd ⟨14, by decide⟩).1 = (2094198243 : M) ∧
    zNode (transferOrd ⟨14, by decide⟩).1 = (241713039 : M) := by
  have hu : (Exchange.line (transferOrd ⟨14, by decide⟩)).val = 2040131 := by decide
  have hlo : (Exchange.line ((transferOrd ⟨14, by decide⟩).1, 0)).val = 2040128 := by decide
  have hhi : (Exchange.line ((transferOrd ⟨14, by decide⟩).1, 3)).val = 2040131 := by decide
  have hpt : fibrePt (transferOrd ⟨14, by decide⟩) = ((407530983 : M), (1006490684 : M)) :=
    fibrePt_of_factored _ (by rw [hu]; exact tFact_hi_14)
  have hlx : lineX (transferOrd ⟨14, by decide⟩).1 = (1950683232 : M) :=
    (lineX_of_factored _ (by rw [hlo]; exact tFact_lo_14)).trans (by decide)
  have hly : lineY (transferOrd ⟨14, by decide⟩).1 = (447559133 : M) :=
    (lineY_of_factored _ (by rw [hhi]; exact tFact_hi_14)).trans (by decide)
  have hlz : lineZ (transferOrd ⟨14, by decide⟩).1 = (2094198243 : M) :=
    (lineZ_of_lineX _ hlx).trans (by decide)
  have hzn : zNode (transferOrd ⟨14, by decide⟩).1 = (241713039 : M) :=
    (zNode_of_lineZ _ hlz).trans (by decide)
  exact ⟨hpt, hlx, hly, hlz, hzn⟩

private theorem tGoodRow_14 :
    GoodRow (transferOrd ⟨14, by decide⟩) (fun k => Run.hint tProof ⟨14, by decide⟩ k) := by
  have hu : (Exchange.line (transferOrd ⟨14, by decide⟩)).val = 2040131 := by decide
  have hlo : (Exchange.line ((transferOrd ⟨14, by decide⟩).1, 0)).val = 2040128 := by decide
  have hhi : (Exchange.line ((transferOrd ⟨14, by decide⟩).1, 3)).val = 2040131 := by decide
  have hw : (fun k => Run.hint tProof ⟨14, by decide⟩ k) = row 1611261309 452290121 495890553 2088186483 509596444 := by
    funext k; fin_cases k
    · exact tHints_14.1
    · exact tHints_14.2.1
    · exact tHints_14.2.2.1
    · exact tHints_14.2.2.2.1
    · exact tHints_14.2.2.2.2
  rw [hw]
  refine verifyRow (transferOrd ⟨14, by decide⟩) _ (by rw [hu]; exact tFact_hi_14)
    (by rw [hlo]; exact tFact_lo_14) (by rw [hhi]; exact tFact_hi_14) ?_
  intro k; fin_cases k <;> exact ⟨by decide, by decide⟩

private theorem tFact_lo_15 : V2.ZK.Honest.Trial.Domain.factored 457448 = point 642437455 1146140588 := by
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
  have hp_12 : PowerAt 5983 867523340 1033645699 := oddAt hp_11 867523340 1033645699 (by decide)
  have hp_13 : PowerAt 11966 2021268513 2025490609 := doubleAt hp_12 2021268513 2025490609 (by decide)
  have hp_14 : PowerAt 23933 1701459266 971111886 := oddAt hp_13 1701459266 971111886 (by decide)
  have hp_15 : PowerAt 47867 1118640442 1290108560 := oddAt hp_14 1118640442 1290108560 (by decide)
  have hp_16 : PowerAt 95734 1261935227 1232215662 := doubleAt hp_15 1261935227 1232215662 (by decide)
  have hp_17 : PowerAt 191468 2022371472 1037770935 := doubleAt hp_16 2022371472 1037770935 (by decide)
  have hp_18 : PowerAt 382936 1571214781 1034490935 := doubleAt hp_17 1571214781 1034490935 (by decide)
  have hp_19 : PowerAt 765873 1035780486 1603663158 := oddAt hp_18 1035780486 1603663158 (by decide)
  have hp_20 : PowerAt 1531746 298099170 1815934920 := doubleAt hp_19 298099170 1815934920 (by decide)
  have hp_21 : PowerAt 3063492 499837224 1671154543 := doubleAt hp_20 499837224 1671154543 (by decide)
  have hp_22 : PowerAt 6126984 1020400414 411699066 := doubleAt hp_21 1020400414 411699066 (by decide)
  have hp_23 : PowerAt 12253968 387417197 1223675863 := doubleAt hp_22 387417197 1223675863 (by decide)
  have hp_24 : PowerAt 24507936 1417813155 2139074784 := doubleAt hp_23 1417813155 2139074784 (by decide)
  have hp_25 : PowerAt 49015872 286700354 388434387 := doubleAt hp_24 286700354 388434387 (by decide)
  have hp_26 : PowerAt 98031744 642437455 1146140588 := doubleAt hp_25 642437455 1146140588 (by decide)
  exact fibre 457448 hp_26 (by decide)
private theorem tFact_hi_15 : V2.ZK.Honest.Trial.Domain.factored 457451 = point 1932434949 998380900 := by
  have hp_0 : PowerAt 1 2 1268011823 := seed
  have hp_1 : PowerAt 3 26 1840308169 := oddAt hp_0 26 1840308169 (by decide)
  have hp_2 : PowerAt 6 1351 1206744320 := doubleAt hp_1 1351 1206744320 (by decide)
  have hp_3 : PowerAt 13 13623482 287907154 := oddAt hp_2 13623482 287907154 (by decide)
  have hp_4 : PowerAt 26 1680257403 1306646628 := doubleAt hp_3 1680257403 1306646628 (by decide)
  have hp_5 : PowerAt 53 229109997 409681538 := oddAt hp_4 229109997 409681538 (by decide)
  have hp_6 : PowerAt 107 1286380731 398286559 := oddAt hp_5 1286380731 398286559 (by decide)
  have hp_7 : PowerAt 215 1298411934 695435615 := oddAt hp_6 1298411934 695435615 (by decide)
  have hp_8 : PowerAt 430 263286599 1282534279 := doubleAt hp_7 263286599 1282534279 (by decide)
  have hp_9 : PowerAt 861 2126129041 1170392763 := oddAt hp_8 2126129041 1170392763 (by decide)
  have hp_10 : PowerAt 1722 2089949571 1158707785 := doubleAt hp_9 2089949571 1158707785 (by decide)
  have hp_11 : PowerAt 3445 1619949846 466312478 := oddAt hp_10 1619949846 466312478 (by decide)
  have hp_12 : PowerAt 6891 554644889 799734169 := oddAt hp_11 554644889 799734169 (by decide)
  have hp_13 : PowerAt 13783 805990937 1434452904 := oddAt hp_12 805990937 1434452904 (by decide)
  have hp_14 : PowerAt 27567 928594007 51913357 := oddAt hp_13 928594007 51913357 (by decide)
  have hp_15 : PowerAt 55135 2056803594 1190703908 := oddAt hp_14 2056803594 1190703908 (by decide)
  have hp_16 : PowerAt 110270 722827155 1159129412 := doubleAt hp_15 722827155 1159129412 (by decide)
  have hp_17 : PowerAt 220541 395448172 503428542 := oddAt hp_16 395448172 503428542 (by decide)
  have hp_18 : PowerAt 441083 1120183320 143563273 := oddAt hp_17 1120183320 143563273 (by decide)
  have hp_19 : PowerAt 882166 1636135711 1523434289 := doubleAt hp_18 1636135711 1523434289 (by decide)
  have hp_20 : PowerAt 1764332 881809083 1484422820 := doubleAt hp_19 881809083 1484422820 (by decide)
  have hp_21 : PowerAt 3528664 532842281 1944904727 := doubleAt hp_20 532842281 1944904727 (by decide)
  have hp_22 : PowerAt 7057329 683338011 1756419951 := oddAt hp_21 683338011 1756419951 (by decide)
  have hp_23 : PowerAt 14114658 417863409 2103559505 := doubleAt hp_22 417863409 2103559505 (by decide)
  have hp_24 : PowerAt 28229316 393083036 1671088093 := doubleAt hp_23 393083036 1671088093 (by decide)
  have hp_25 : PowerAt 56458632 1696662981 1418234802 := doubleAt hp_24 1696662981 1418234802 (by decide)
  have hp_26 : PowerAt 112917264 2107825777 1829965424 := doubleAt hp_25 2107825777 1829965424 (by decide)
  have hp_27 : PowerAt 225834528 993668901 1404815979 := doubleAt hp_26 993668901 1404815979 (by decide)
  have hp_28 : PowerAt 451669056 498381443 9767783 := doubleAt hp_27 498381443 9767783 (by decide)
  have hp_29 : PowerAt 903338112 1932434949 998380900 := doubleAt hp_28 1932434949 998380900 (by decide)
  exact fibre 457451 hp_29 (by decide)
theorem tGeom_15 :
    fibrePt (transferOrd ⟨15, by decide⟩) = ((1932434949 : M), (998380900 : M)) ∧
    lineX (transferOrd ⟨15, by decide⟩).1 = (1485135045 : M) ∧
    lineY (transferOrd ⟨15, by decide⟩).1 = (569901577 : M) ∧
    lineZ (transferOrd ⟨15, by decide⟩).1 = (1729115189 : M) ∧
    zNode (transferOrd ⟨15, by decide⟩).1 = (344150551 : M) := by
  have hu : (Exchange.line (transferOrd ⟨15, by decide⟩)).val = 457451 := by decide
  have hlo : (Exchange.line ((transferOrd ⟨15, by decide⟩).1, 0)).val = 457448 := by decide
  have hhi : (Exchange.line ((transferOrd ⟨15, by decide⟩).1, 3)).val = 457451 := by decide
  have hpt : fibrePt (transferOrd ⟨15, by decide⟩) = ((1932434949 : M), (998380900 : M)) :=
    fibrePt_of_factored _ (by rw [hu]; exact tFact_hi_15)
  have hlx : lineX (transferOrd ⟨15, by decide⟩).1 = (1485135045 : M) :=
    (lineX_of_factored _ (by rw [hlo]; exact tFact_lo_15)).trans (by decide)
  have hly : lineY (transferOrd ⟨15, by decide⟩).1 = (569901577 : M) :=
    (lineY_of_factored _ (by rw [hhi]; exact tFact_hi_15)).trans (by decide)
  have hlz : lineZ (transferOrd ⟨15, by decide⟩).1 = (1729115189 : M) :=
    (lineZ_of_lineX _ hlx).trans (by decide)
  have hzn : zNode (transferOrd ⟨15, by decide⟩).1 = (344150551 : M) :=
    (zNode_of_lineZ _ hlz).trans (by decide)
  exact ⟨hpt, hlx, hly, hlz, hzn⟩

private theorem tGoodRow_15 :
    GoodRow (transferOrd ⟨15, by decide⟩) (fun k => Run.hint tProof ⟨15, by decide⟩ k) := by
  have hu : (Exchange.line (transferOrd ⟨15, by decide⟩)).val = 457451 := by decide
  have hlo : (Exchange.line ((transferOrd ⟨15, by decide⟩).1, 0)).val = 457448 := by decide
  have hhi : (Exchange.line ((transferOrd ⟨15, by decide⟩).1, 3)).val = 457451 := by decide
  have hw : (fun k => Run.hint tProof ⟨15, by decide⟩ k) = row 1025603267 265555967 338359836 1728236609 312458236 := by
    funext k; fin_cases k
    · exact tHints_15.1
    · exact tHints_15.2.1
    · exact tHints_15.2.2.1
    · exact tHints_15.2.2.2.1
    · exact tHints_15.2.2.2.2
  rw [hw]
  refine verifyRow (transferOrd ⟨15, by decide⟩) _ (by rw [hu]; exact tFact_hi_15)
    (by rw [hlo]; exact tFact_lo_15) (by rw [hhi]; exact tFact_hi_15) ?_
  intro k; fin_cases k <;> exact ⟨by decide, by decide⟩

private theorem tFact_lo_16 : V2.ZK.Honest.Trial.Domain.factored 350364 = point 464349442 1907219331 := by
  have hp_0 : PowerAt 1 2 1268011823 := seed
  have hp_1 : PowerAt 3 26 1840308169 := oddAt hp_0 26 1840308169 (by decide)
  have hp_2 : PowerAt 7 5042 1805511207 := oddAt hp_1 5042 1805511207 (by decide)
  have hp_3 : PowerAt 14 50843527 408652122 := doubleAt hp_2 50843527 408652122 (by decide)
  have hp_4 : PowerAt 28 1465904841 1488825434 := doubleAt hp_3 1465904841 1488825434 (by decide)
  have hp_5 : PowerAt 57 1324336507 1510176907 := oddAt hp_4 1324336507 1510176907 (by decide)
  have hp_6 : PowerAt 114 1901921750 225130802 := doubleAt hp_5 1901921750 225130802 (by decide)
  have hp_7 : PowerAt 228 470360473 1771595164 := doubleAt hp_6 470360473 1771595164 (by decide)
  have hp_8 : PowerAt 456 1050515860 1972726217 := doubleAt hp_7 1050515860 1972726217 (by decide)
  have hp_9 : PowerAt 913 971504276 674197687 := oddAt hp_8 971504276 674197687 (by decide)
  have hp_10 : PowerAt 1827 200692614 1723453654 := oddAt hp_9 200692614 1723453654 (by decide)
  have hp_11 : PowerAt 3654 1271706895 1517073463 := doubleAt hp_10 1271706895 1517073463 (by decide)
  have hp_12 : PowerAt 7309 1155198163 393788202 := oddAt hp_11 1155198163 393788202 (by decide)
  have hp_13 : PowerAt 14618 1593282546 1994557488 := doubleAt hp_12 1593282546 1994557488 (by decide)
  have hp_14 : PowerAt 29237 1767367293 1547710102 := oddAt hp_13 1767367293 1547710102 (by decide)
  have hp_15 : PowerAt 58474 873642475 918180001 := doubleAt hp_14 873642475 918180001 (by decide)
  have hp_16 : PowerAt 116949 620589601 1880887743 := oddAt hp_15 620589601 1880887743 (by decide)
  have hp_17 : PowerAt 233898 899144849 1935437851 := doubleAt hp_16 899144849 1935437851 (by decide)
  have hp_18 : PowerAt 467796 588251625 1574547224 := doubleAt hp_17 588251625 1574547224 (by decide)
  have hp_19 : PowerAt 935592 2038223416 805924522 := doubleAt hp_18 2038223416 805924522 (by decide)
  have hp_20 : PowerAt 1871185 673874051 381496737 := oddAt hp_19 673874051 381496737 (by decide)
  have hp_21 : PowerAt 3742370 1345569518 1247217945 := doubleAt hp_20 1345569518 1247217945 (by decide)
  have hp_22 : PowerAt 7484740 1661254583 1086175651 := doubleAt hp_21 1661254583 1086175651 (by decide)
  have hp_23 : PowerAt 14969480 2079088313 2142621169 := doubleAt hp_22 2079088313 2142621169 (by decide)
  have hp_24 : PowerAt 29938960 205305973 1503769994 := doubleAt hp_23 205305973 1503769994 (by decide)
  have hp_25 : PowerAt 59877920 1775749560 2090445852 := doubleAt hp_24 1775749560 2090445852 (by decide)
  have hp_26 : PowerAt 119755840 1930415605 1245944726 := doubleAt hp_25 1930415605 1245944726 (by decide)
  have hp_27 : PowerAt 239511680 464349442 1907219331 := doubleAt hp_26 464349442 1907219331 (by decide)
  exact fibre 350364 hp_27 (by decide)
private theorem tFact_hi_16 : V2.ZK.Honest.Trial.Domain.factored 350367 = point 960550400 1572663972 := by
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
  have hp_10 : PowerAt 1992 1008494537 585464310 := doubleAt hp_9 1008494537 585464310 (by decide)
  have hp_11 : PowerAt 3985 2089765121 395775642 := oddAt hp_10 2089765121 395775642 (by decide)
  have hp_12 : PowerAt 7971 1183485518 367321814 := oddAt hp_11 1183485518 367321814 (by decide)
  have hp_13 : PowerAt 15942 338002633 1912168633 := doubleAt hp_12 338002633 1912168633 (by decide)
  have hp_14 : PowerAt 31885 463330050 1649536508 := oddAt hp_13 463330050 1649536508 (by decide)
  have hp_15 : PowerAt 63770 462130730 1878651333 := doubleAt hp_14 462130730 1878651333 (by decide)
  have hp_16 : PowerAt 127541 1975811107 926457101 := oddAt hp_15 1975811107 926457101 (by decide)
  have hp_17 : PowerAt 255082 2018024107 891588903 := doubleAt hp_16 2018024107 891588903 (by decide)
  have hp_18 : PowerAt 510165 1736312968 1006145380 := oddAt hp_17 1736312968 1006145380 (by decide)
  have hp_19 : PowerAt 1020330 1403794471 1081653854 := doubleAt hp_18 1403794471 1081653854 (by decide)
  have hp_20 : PowerAt 2040660 1064579711 1729692500 := doubleAt hp_19 1064579711 1729692500 (by decide)
  have hp_21 : PowerAt 4081320 1560628322 1383459661 := doubleAt hp_20 1560628322 1383459661 (by decide)
  have hp_22 : PowerAt 8162641 1659574947 44406165 := oddAt hp_21 1659574947 44406165 (by decide)
  have hp_23 : PowerAt 16325282 82995405 954467813 := doubleAt hp_22 82995405 954467813 (by decide)
  have hp_24 : PowerAt 32650564 1834503059 861224063 := doubleAt hp_23 1834503059 861224063 (by decide)
  have hp_25 : PowerAt 65301128 764422159 2052710579 := doubleAt hp_24 764422159 2052710579 (by decide)
  have hp_26 : PowerAt 130602256 1522097866 2067467718 := doubleAt hp_25 1522097866 2067467718 (by decide)
  have hp_27 : PowerAt 261204512 1454727752 640359695 := doubleAt hp_26 1454727752 640359695 (by decide)
  have hp_28 : PowerAt 522409024 1955586737 1500246023 := doubleAt hp_27 1955586737 1500246023 (by decide)
  have hp_29 : PowerAt 1044818048 960550400 1572663972 := doubleAt hp_28 960550400 1572663972 (by decide)
  exact fibre 350367 hp_29 (by decide)
theorem tGeom_16 :
    fibrePt (transferOrd ⟨16, by decide⟩) = ((960550400 : M), (1572663972 : M)) ∧
    lineX (transferOrd ⟨16, by decide⟩).1 = (327511677 : M) ∧
    lineY (transferOrd ⟨16, by decide⟩).1 = (419413726 : M) ∧
    lineZ (transferOrd ⟨16, by decide⟩).1 = (488088027 : M) ∧
    zNode (transferOrd ⟨16, by decide⟩).1 = (1083692569 : M) := by
  have hu : (Exchange.line (transferOrd ⟨16, by decide⟩)).val = 350367 := by decide
  have hlo : (Exchange.line ((transferOrd ⟨16, by decide⟩).1, 0)).val = 350364 := by decide
  have hhi : (Exchange.line ((transferOrd ⟨16, by decide⟩).1, 3)).val = 350367 := by decide
  have hpt : fibrePt (transferOrd ⟨16, by decide⟩) = ((960550400 : M), (1572663972 : M)) :=
    fibrePt_of_factored _ (by rw [hu]; exact tFact_hi_16)
  have hlx : lineX (transferOrd ⟨16, by decide⟩).1 = (327511677 : M) :=
    (lineX_of_factored _ (by rw [hlo]; exact tFact_lo_16)).trans (by decide)
  have hly : lineY (transferOrd ⟨16, by decide⟩).1 = (419413726 : M) :=
    (lineY_of_factored _ (by rw [hhi]; exact tFact_hi_16)).trans (by decide)
  have hlz : lineZ (transferOrd ⟨16, by decide⟩).1 = (488088027 : M) :=
    (lineZ_of_lineX _ hlx).trans (by decide)
  have hzn : zNode (transferOrd ⟨16, by decide⟩).1 = (1083692569 : M) :=
    (zNode_of_lineZ _ hlz).trans (by decide)
  exact ⟨hpt, hlx, hly, hlz, hzn⟩

private theorem tGoodRow_16 :
    GoodRow (transferOrd ⟨16, by decide⟩) (fun k => Run.hint tProof ⟨16, by decide⟩ k) := by
  have hu : (Exchange.line (transferOrd ⟨16, by decide⟩)).val = 350367 := by decide
  have hlo : (Exchange.line ((transferOrd ⟨16, by decide⟩).1, 0)).val = 350364 := by decide
  have hhi : (Exchange.line ((transferOrd ⟨16, by decide⟩).1, 3)).val = 350367 := by decide
  have hw : (fun k => Run.hint tProof ⟨16, by decide⟩ k) = row 1607421116 77932189 2014709736 2006162573 1368872252 := by
    funext k; fin_cases k
    · exact tHints_16.1
    · exact tHints_16.2.1
    · exact tHints_16.2.2.1
    · exact tHints_16.2.2.2.1
    · exact tHints_16.2.2.2.2
  rw [hw]
  refine verifyRow (transferOrd ⟨16, by decide⟩) _ (by rw [hu]; exact tFact_hi_16)
    (by rw [hlo]; exact tFact_lo_16) (by rw [hhi]; exact tFact_hi_16) ?_
  intro k; fin_cases k <;> exact ⟨by decide, by decide⟩

private theorem tFact_lo_17 : V2.ZK.Honest.Trial.Domain.factored 454612 = point 376890274 170685483 := by
  have hp_0 : PowerAt 1 2 1268011823 := seed
  have hp_1 : PowerAt 2 7 777079998 := doubleAt hp_0 7 777079998 (by decide)
  have hp_2 : PowerAt 5 362 873982426 := oddAt hp_1 362 873982426 (by decide)
  have hp_3 : PowerAt 10 262087 1403084206 := doubleAt hp_2 262087 1403084206 (by decide)
  have hp_4 : PowerAt 21 1605013240 168852095 := oddAt hp_3 1605013240 168852095 (by decide)
  have hp_5 : PowerAt 43 1302319644 1518526673 := oddAt hp_4 1302319644 1518526673 (by decide)
  have hp_6 : PowerAt 87 1648565317 52537112 := oddAt hp_5 1648565317 52537112 (by decide)
  have hp_7 : PowerAt 175 1796779512 105776642 := oddAt hp_6 1796779512 105776642 (by decide)
  have hp_8 : PowerAt 351 1590237515 911535235 := oddAt hp_7 1590237515 911535235 (by decide)
  have hp_9 : PowerAt 703 1528114071 152912801 := oddAt hp_8 1528114071 152912801 (by decide)
  have hp_10 : PowerAt 1406 302276888 815824358 := doubleAt hp_9 302276888 815824358 (by decide)
  have hp_11 : PowerAt 2813 1536737379 755939121 := oddAt hp_10 1536737379 755939121 (by decide)
  have hp_12 : PowerAt 5627 933199339 1599303456 := oddAt hp_11 933199339 1599303456 (by decide)
  have hp_13 : PowerAt 11255 1972422162 385213727 := oddAt hp_12 1972422162 385213727 (by decide)
  have hp_14 : PowerAt 22510 452349496 1544397707 := doubleAt hp_13 452349496 1544397707 (by decide)
  have hp_15 : PowerAt 45021 973306765 922869016 := oddAt hp_14 973306765 922869016 (by decide)
  have hp_16 : PowerAt 90043 1507624358 1583611679 := oddAt hp_15 1507624358 1583611679 (by decide)
  have hp_17 : PowerAt 180086 1280842453 1620401621 := doubleAt hp_16 1280842453 1620401621 (by decide)
  have hp_18 : PowerAt 360172 898737013 2101591486 := doubleAt hp_17 898737013 2101591486 (by decide)
  have hp_19 : PowerAt 720344 916908309 1235257909 := doubleAt hp_18 916908309 1235257909 (by decide)
  have hp_20 : PowerAt 1440689 1949954585 719218666 := oddAt hp_19 1949954585 719218666 (by decide)
  have hp_21 : PowerAt 2881378 188534516 2146738250 := doubleAt hp_20 188534516 2146738250 (by decide)
  have hp_22 : PowerAt 5762756 1163153929 829440950 := doubleAt hp_21 1163153929 829440950 (by decide)
  have hp_23 : PowerAt 11525512 1602078876 641959556 := doubleAt hp_22 1602078876 641959556 (by decide)
  have hp_24 : PowerAt 23051024 697475301 846831711 := doubleAt hp_23 697475301 846831711 (by decide)
  have hp_25 : PowerAt 46102048 598165446 1362442509 := doubleAt hp_24 598165446 1362442509 (by decide)
  have hp_26 : PowerAt 92204096 1287882242 1311560514 := doubleAt hp_25 1287882242 1311560514 (by decide)
  have hp_27 : PowerAt 184408192 376890274 170685483 := doubleAt hp_26 376890274 170685483 (by decide)
  exact fibre 454612 hp_27 (by decide)
private theorem tFact_hi_17 : V2.ZK.Honest.Trial.Domain.factored 454615 = point 1212445621 1410948956 := by
  have hp_0 : PowerAt 1 2 1268011823 := seed
  have hp_1 : PowerAt 3 26 1840308169 := oddAt hp_0 26 1840308169 (by decide)
  have hp_2 : PowerAt 7 5042 1805511207 := oddAt hp_1 5042 1805511207 (by decide)
  have hp_3 : PowerAt 14 50843527 408652122 := doubleAt hp_2 50843527 408652122 (by decide)
  have hp_4 : PowerAt 29 782111509 2035208250 := oddAt hp_3 782111509 2035208250 (by decide)
  have hp_5 : PowerAt 58 1487208781 1372260843 := doubleAt hp_4 1487208781 1372260843 (by decide)
  have hp_6 : PowerAt 117 1804617719 1766370095 := oddAt hp_5 1804617719 1766370095 (by decide)
  have hp_7 : PowerAt 235 1800142309 2130869144 := oddAt hp_6 1800142309 2130869144 (by decide)
  have hp_8 : PowerAt 471 474268017 931879591 := oddAt hp_7 474268017 931879591 (by decide)
  have hp_9 : PowerAt 943 1281474762 1009128160 := oddAt hp_8 1281474762 1009128160 (by decide)
  have hp_10 : PowerAt 1887 669995192 436169798 := oddAt hp_9 669995192 436169798 (by decide)
  have hp_11 : PowerAt 3775 821300633 2108394149 := oddAt hp_10 821300633 2108394149 (by decide)
  have hp_12 : PowerAt 7550 1043562990 768105450 := doubleAt hp_11 1043562990 768105450 (by decide)
  have hp_13 : PowerAt 15101 2008814511 1238891735 := oddAt hp_12 2008814511 1238891735 (by decide)
  have hp_14 : PowerAt 30203 1630361676 1887673666 := oddAt hp_13 1630361676 1887673666 (by decide)
  have hp_15 : PowerAt 60407 939682274 1885797507 := oddAt hp_14 939682274 1885797507 (by decide)
  have hp_16 : PowerAt 120814 397054058 358852461 := doubleAt hp_15 397054058 358852461 (by decide)
  have hp_17 : PowerAt 241629 159030006 2089783204 := oddAt hp_16 159030006 2089783204 (by decide)
  have hp_18 : PowerAt 483259 133894093 427225986 := oddAt hp_17 133894093 427225986 (by decide)
  have hp_19 : PowerAt 966518 1726879909 1495540130 := doubleAt hp_18 1726879909 1495540130 (by decide)
  have hp_20 : PowerAt 1933036 1205934343 1601630495 := doubleAt hp_19 1205934343 1601630495 (by decide)
  have hp_21 : PowerAt 3866072 372982685 1766782125 := doubleAt hp_20 372982685 1766782125 (by decide)
  have hp_22 : PowerAt 7732145 1616385804 995809730 := oddAt hp_21 1616385804 995809730 (by decide)
  have hp_23 : PowerAt 15464290 1169100675 1918844702 := doubleAt hp_22 1169100675 1918844702 (by decide)
  have hp_24 : PowerAt 30928580 1945408092 711697642 := doubleAt hp_23 1945408092 711697642 (by decide)
  have hp_25 : PowerAt 61857160 1211152056 744814572 := doubleAt hp_24 1211152056 744814572 (by decide)
  have hp_26 : PowerAt 123714320 1614940337 1278956706 := doubleAt hp_25 1614940337 1278956706 (by decide)
  have hp_27 : PowerAt 247428640 132477687 897896065 := doubleAt hp_26 132477687 897896065 (by decide)
  have hp_28 : PowerAt 494857280 1208433762 362137306 := doubleAt hp_27 1208433762 362137306 (by decide)
  have hp_29 : PowerAt 989714560 1212445621 1410948956 := doubleAt hp_28 1212445621 1410948956 (by decide)
  exact fibre 454615 hp_29 (by decide)
theorem tGeom_17 :
    fibrePt (transferOrd ⟨17, by decide⟩) = ((1212445621 : M), (1410948956 : M)) ∧
    lineX (transferOrd ⟨17, by decide⟩).1 = (2137259616 : M) ∧
    lineY (transferOrd ⟨17, by decide⟩).1 = (1250068863 : M) ∧
    lineZ (transferOrd ⟨17, by decide⟩).1 = (1939258824 : M) ∧
    zNode (transferOrd ⟨17, by decide⟩).1 = (384103827 : M) := by
  have hu : (Exchange.line (transferOrd ⟨17, by decide⟩)).val = 454615 := by decide
  have hlo : (Exchange.line ((transferOrd ⟨17, by decide⟩).1, 0)).val = 454612 := by decide
  have hhi : (Exchange.line ((transferOrd ⟨17, by decide⟩).1, 3)).val = 454615 := by decide
  have hpt : fibrePt (transferOrd ⟨17, by decide⟩) = ((1212445621 : M), (1410948956 : M)) :=
    fibrePt_of_factored _ (by rw [hu]; exact tFact_hi_17)
  have hlx : lineX (transferOrd ⟨17, by decide⟩).1 = (2137259616 : M) :=
    (lineX_of_factored _ (by rw [hlo]; exact tFact_lo_17)).trans (by decide)
  have hly : lineY (transferOrd ⟨17, by decide⟩).1 = (1250068863 : M) :=
    (lineY_of_factored _ (by rw [hhi]; exact tFact_hi_17)).trans (by decide)
  have hlz : lineZ (transferOrd ⟨17, by decide⟩).1 = (1939258824 : M) :=
    (lineZ_of_lineX _ hlx).trans (by decide)
  have hzn : zNode (transferOrd ⟨17, by decide⟩).1 = (384103827 : M) :=
    (zNode_of_lineZ _ hlz).trans (by decide)
  exact ⟨hpt, hlx, hly, hlz, hzn⟩

private theorem tGoodRow_17 :
    GoodRow (transferOrd ⟨17, by decide⟩) (fun k => Run.hint tProof ⟨17, by decide⟩ k) := by
  have hu : (Exchange.line (transferOrd ⟨17, by decide⟩)).val = 454615 := by decide
  have hlo : (Exchange.line ((transferOrd ⟨17, by decide⟩).1, 0)).val = 454612 := by decide
  have hhi : (Exchange.line ((transferOrd ⟨17, by decide⟩).1, 3)).val = 454615 := by decide
  have hw : (fun k => Run.hint tProof ⟨17, by decide⟩ k) = row 1029343865 1759284909 1151270180 270079479 1175930991 := by
    funext k; fin_cases k
    · exact tHints_17.1
    · exact tHints_17.2.1
    · exact tHints_17.2.2.1
    · exact tHints_17.2.2.2.1
    · exact tHints_17.2.2.2.2
  rw [hw]
  refine verifyRow (transferOrd ⟨17, by decide⟩) _ (by rw [hu]; exact tFact_hi_17)
    (by rw [hlo]; exact tFact_lo_17) (by rw [hhi]; exact tFact_hi_17) ?_
  intro k; fin_cases k <;> exact ⟨by decide, by decide⟩

private theorem tFact_lo_18 : V2.ZK.Honest.Trial.Domain.factored 2094644 = point 349974180 52962097 := by
  have hp_0 : PowerAt 1 2 1268011823 := seed
  have hp_1 : PowerAt 2 7 777079998 := doubleAt hp_0 7 777079998 (by decide)
  have hp_2 : PowerAt 5 362 873982426 := oddAt hp_1 362 873982426 (by decide)
  have hp_3 : PowerAt 11 978122 536515175 := oddAt hp_2 978122 536515175 (by decide)
  have hp_4 : PowerAt 22 37364290 2024302508 := doubleAt hp_3 37364290 2024302508 (by decide)
  have hp_5 : PowerAt 44 621742329 545390881 := doubleAt hp_4 621742329 545390881 (by decide)
  have hp_6 : PowerAt 88 611478089 464063968 := doubleAt hp_5 611478089 464063968 (by decide)
  have hp_7 : PowerAt 177 1360111873 1045548151 := oddAt hp_6 1360111873 1045548151 (by decide)
  have hp_8 : PowerAt 355 490747431 1598080402 := oddAt hp_7 490747431 1598080402 (by decide)
  have hp_9 : PowerAt 710 2001167712 1637791072 := doubleAt hp_8 2001167712 1637791072 (by decide)
  have hp_10 : PowerAt 1421 1572595030 295714212 := oddAt hp_9 1572595030 295714212 (by decide)
  have hp_11 : PowerAt 2843 141907082 1611242899 := oddAt hp_10 141907082 1611242899 (by decide)
  have hp_12 : PowerAt 5687 256213770 393260100 := oddAt hp_11 256213770 393260100 (by decide)
  have hp_13 : PowerAt 11375 1249446032 474591866 := oddAt hp_12 1249446032 474591866 (by decide)
  have hp_14 : PowerAt 22751 1277195691 228406026 := oddAt hp_13 1277195691 228406026 (by decide)
  have hp_15 : PowerAt 45503 357954780 1042785115 := oddAt hp_14 357954780 1042785115 (by decide)
  have hp_16 : PowerAt 91007 861260745 939624361 := oddAt hp_15 861260745 939624361 (by decide)
  have hp_17 : PowerAt 182015 1717313677 1066389869 := oddAt hp_16 1717313677 1066389869 (by decide)
  have hp_18 : PowerAt 364031 41008052 713259268 := oddAt hp_17 41008052 713259268 (by decide)
  have hp_19 : PowerAt 728062 489214711 1121300025 := doubleAt hp_18 489214711 1121300025 (by decide)
  have hp_20 : PowerAt 1456125 2128844227 1295459066 := oddAt hp_19 2128844227 1295459066 (by decide)
  have hp_21 : PowerAt 2912250 1114663950 153710073 := doubleAt hp_20 1114663950 153710073 (by decide)
  have hp_22 : PowerAt 5824500 682640863 481620125 := doubleAt hp_21 682640863 481620125 (by decide)
  have hp_23 : PowerAt 11649000 1161964888 118487765 := doubleAt hp_22 1161964888 118487765 (by decide)
  have hp_24 : PowerAt 23298000 2109936306 681827417 := doubleAt hp_23 2109936306 681827417 (by decide)
  have hp_25 : PowerAt 46596000 406018854 2018302276 := doubleAt hp_24 406018854 2018302276 (by decide)
  have hp_26 : PowerAt 93192000 743882969 1474048571 := doubleAt hp_25 743882969 1474048571 (by decide)
  have hp_27 : PowerAt 186384000 349974180 52962097 := doubleAt hp_26 349974180 52962097 (by decide)
  exact fibre 2094644 hp_27 (by decide)
private theorem tFact_hi_18 : V2.ZK.Honest.Trial.Domain.factored 2094647 = point 2051436107 1461020667 := by
  have hp_0 : PowerAt 1 2 1268011823 := seed
  have hp_1 : PowerAt 3 26 1840308169 := oddAt hp_0 26 1840308169 (by decide)
  have hp_2 : PowerAt 7 5042 1805511207 := oddAt hp_1 5042 1805511207 (by decide)
  have hp_3 : PowerAt 14 50843527 408652122 := doubleAt hp_2 50843527 408652122 (by decide)
  have hp_4 : PowerAt 29 782111509 2035208250 := oddAt hp_3 782111509 2035208250 (by decide)
  have hp_5 : PowerAt 59 329531323 1831382818 := oddAt hp_4 329531323 1831382818 (by decide)
  have hp_6 : PowerAt 118 2029146254 280154270 := doubleAt hp_5 2029146254 280154270 (by decide)
  have hp_7 : PowerAt 236 1882349838 1929949081 := doubleAt hp_6 1882349838 1929949081 (by decide)
  have hp_8 : PowerAt 472 1631040737 1802692420 := doubleAt hp_7 1631040737 1802692420 (by decide)
  have hp_9 : PowerAt 945 1445716057 1113667327 := oddAt hp_8 1445716057 1113667327 (by decide)
  have hp_10 : PowerAt 1891 736188578 759605243 := oddAt hp_9 736188578 759605243 (by decide)
  have hp_11 : PowerAt 3782 1291679124 422186403 := doubleAt hp_10 1291679124 422186403 (by decide)
  have hp_12 : PowerAt 7565 687673597 1073554404 := oddAt hp_11 687673597 1073554404 (by decide)
  have hp_13 : PowerAt 15131 1991069925 176024670 := oddAt hp_12 1991069925 176024670 (by decide)
  have hp_14 : PowerAt 30263 1529039087 1582313377 := oddAt hp_13 1529039087 1582313377 (by decide)
  have hp_15 : PowerAt 60527 1470672090 2136091260 := oddAt hp_14 1470672090 2136091260 (by decide)
  have hp_16 : PowerAt 121055 1435153293 988751815 := oddAt hp_15 1435153293 988751815 (by decide)
  have hp_17 : PowerAt 242111 648268622 816081152 := oddAt hp_16 648268622 816081152 (by decide)
  have hp_18 : PowerAt 484223 749103920 1069533907 := oddAt hp_17 749103920 1069533907 (by decide)
  have hp_19 : PowerAt 968447 179041176 145201176 := oddAt hp_18 179041176 145201176 (by decide)
  have hp_20 : PowerAt 1936895 1464653596 468496225 := oddAt hp_19 1464653596 468496225 (by decide)
  have hp_21 : PowerAt 3873790 1641372469 1611305099 := doubleAt hp_20 1641372469 1611305099 (by decide)
  have hp_22 : PowerAt 7747581 884798545 554690104 := oddAt hp_21 884798545 554690104 (by decide)
  have hp_23 : PowerAt 15495162 2075803171 946403176 := doubleAt hp_22 2075803171 946403176 (by decide)
  have hp_24 : PowerAt 30990324 1729359458 616032704 := doubleAt hp_23 1729359458 616032704 (by decide)
  have hp_25 : PowerAt 61980648 1594943624 18047631 := doubleAt hp_24 1594943624 18047631 (by decide)
  have hp_26 : PowerAt 123961296 899925835 1018492669 := doubleAt hp_25 899925835 1018492669 (by decide)
  have hp_27 : PowerAt 247922592 306464035 1695892662 := doubleAt hp_26 306464035 1695892662 (by decide)
  have hp_28 : PowerAt 495845184 2008970567 1348777186 := doubleAt hp_27 2008970567 1348777186 (by decide)
  have hp_29 : PowerAt 991690368 2051436107 1461020667 := doubleAt hp_28 2051436107 1461020667 (by decide)
  exact fibre 2094647 hp_29 (by decide)
theorem tGeom_18 :
    fibrePt (transferOrd ⟨18, by decide⟩) = ((2051436107 : M), (1461020667 : M)) ∧
    lineX (transferOrd ⟨18, by decide⟩).1 = (730547398 : M) ∧
    lineY (transferOrd ⟨18, by decide⟩).1 = (1655563762 : M) ∧
    lineZ (transferOrd ⟨18, by decide⟩).1 = (681305536 : M) ∧
    zNode (transferOrd ⟨18, by decide⟩).1 = (589724399 : M) := by
  have hu : (Exchange.line (transferOrd ⟨18, by decide⟩)).val = 2094647 := by decide
  have hlo : (Exchange.line ((transferOrd ⟨18, by decide⟩).1, 0)).val = 2094644 := by decide
  have hhi : (Exchange.line ((transferOrd ⟨18, by decide⟩).1, 3)).val = 2094647 := by decide
  have hpt : fibrePt (transferOrd ⟨18, by decide⟩) = ((2051436107 : M), (1461020667 : M)) :=
    fibrePt_of_factored _ (by rw [hu]; exact tFact_hi_18)
  have hlx : lineX (transferOrd ⟨18, by decide⟩).1 = (730547398 : M) :=
    (lineX_of_factored _ (by rw [hlo]; exact tFact_lo_18)).trans (by decide)
  have hly : lineY (transferOrd ⟨18, by decide⟩).1 = (1655563762 : M) :=
    (lineY_of_factored _ (by rw [hhi]; exact tFact_hi_18)).trans (by decide)
  have hlz : lineZ (transferOrd ⟨18, by decide⟩).1 = (681305536 : M) :=
    (lineZ_of_lineX _ hlx).trans (by decide)
  have hzn : zNode (transferOrd ⟨18, by decide⟩).1 = (589724399 : M) :=
    (zNode_of_lineZ _ hlz).trans (by decide)
  exact ⟨hpt, hlx, hly, hlz, hzn⟩

private theorem tGoodRow_18 :
    GoodRow (transferOrd ⟨18, by decide⟩) (fun k => Run.hint tProof ⟨18, by decide⟩ k) := by
  have hu : (Exchange.line (transferOrd ⟨18, by decide⟩)).val = 2094647 := by decide
  have hlo : (Exchange.line ((transferOrd ⟨18, by decide⟩).1, 0)).val = 2094644 := by decide
  have hhi : (Exchange.line ((transferOrd ⟨18, by decide⟩).1, 3)).val = 2094647 := by decide
  have hw : (fun k => Run.hint tProof ⟨18, by decide⟩ k) = row 342664956 264255037 1716530335 1902608957 1282130610 := by
    funext k; fin_cases k
    · exact tHints_18.1
    · exact tHints_18.2.1
    · exact tHints_18.2.2.1
    · exact tHints_18.2.2.2.1
    · exact tHints_18.2.2.2.2
  rw [hw]
  refine verifyRow (transferOrd ⟨18, by decide⟩) _ (by rw [hu]; exact tFact_hi_18)
    (by rw [hlo]; exact tFact_lo_18) (by rw [hhi]; exact tFact_hi_18) ?_
  intro k; fin_cases k <;> exact ⟨by decide, by decide⟩

private theorem tFact_lo_19 : V2.ZK.Honest.Trial.Domain.factored 1490540 = point 1541143227 324170201 := by
  have hp_0 : PowerAt 1 2 1268011823 := seed
  have hp_1 : PowerAt 3 26 1840308169 := oddAt hp_0 26 1840308169 (by decide)
  have hp_2 : PowerAt 6 1351 1206744320 := doubleAt hp_1 1351 1206744320 (by decide)
  have hp_3 : PowerAt 13 13623482 287907154 := oddAt hp_2 13623482 287907154 (by decide)
  have hp_4 : PowerAt 27 786540561 1772609839 := oddAt hp_3 786540561 1772609839 (by decide)
  have hp_5 : PowerAt 54 315105149 1708968384 := doubleAt hp_4 315105149 1708968384 (by decide)
  have hp_6 : PowerAt 108 467798412 1281237586 := doubleAt hp_5 467798412 1281237586 (by decide)
  have hp_7 : PowerAt 217 2139901027 71265922 := oddAt hp_6 2139901027 71265922 (by decide)
  have hp_8 : PowerAt 435 877222603 1715172086 := oddAt hp_7 877222603 1715172086 (by decide)
  have hp_9 : PowerAt 871 1880155467 225704048 := oddAt hp_8 1880155467 225704048 (by decide)
  have hp_10 : PowerAt 1743 22424345 931250166 := oddAt hp_9 22424345 931250166 (by decide)
  have hp_11 : PowerAt 3487 1933030824 105279277 := oddAt hp_10 1933030824 105279277 (by decide)
  have hp_12 : PowerAt 6974 1301963218 340366124 := doubleAt hp_11 1301963218 340366124 (by decide)
  have hp_13 : PowerAt 13949 711346316 1443234730 := oddAt hp_12 711346316 1443234730 (by decide)
  have hp_14 : PowerAt 27898 1146420174 1696141168 := doubleAt hp_13 1146420174 1696141168 (by decide)
  have hp_15 : PowerAt 55797 1762651604 425093284 := oddAt hp_14 1762651604 425093284 (by decide)
  have hp_16 : PowerAt 111595 86318914 669577652 := oddAt hp_15 86318914 669577652 (by decide)
  have hp_17 : PowerAt 223190 1110703217 1742967259 := doubleAt hp_16 1110703217 1742967259 (by decide)
  have hp_18 : PowerAt 446381 180941034 397846828 := oddAt hp_17 180941034 397846828 (by decide)
  have hp_19 : PowerAt 892762 847277557 534692595 := doubleAt hp_18 847277557 534692595 (by decide)
  have hp_20 : PowerAt 1785525 9662874 795341874 := oddAt hp_19 9662874 795341874 (by decide)
  have hp_21 : PowerAt 3571050 1384903925 1082074898 := doubleAt hp_20 1384903925 1082074898 (by decide)
  have hp_22 : PowerAt 7142100 727431861 513215880 := doubleAt hp_21 727431861 513215880 (by decide)
  have hp_23 : PowerAt 14284200 1125305933 615257964 := doubleAt hp_22 1125305933 615257964 (by decide)
  have hp_24 : PowerAt 28568400 879979465 2128008729 := doubleAt hp_23 879979465 2128008729 (by decide)
  have hp_25 : PowerAt 57136800 48998128 784230109 := doubleAt hp_24 48998128 784230109 (by decide)
  have hp_26 : PowerAt 114273600 1394237469 1648855717 := doubleAt hp_25 1394237469 1648855717 (by decide)
  have hp_27 : PowerAt 228547200 1541143227 324170201 := doubleAt hp_26 1541143227 324170201 (by decide)
  exact fibre 1490540 hp_27 (by decide)
private theorem tFact_hi_19 : V2.ZK.Honest.Trial.Domain.factored 1490543 = point 999208822 1236635857 := by
  have hp_0 : PowerAt 1 2 1268011823 := seed
  have hp_1 : PowerAt 3 26 1840308169 := oddAt hp_0 26 1840308169 (by decide)
  have hp_2 : PowerAt 7 5042 1805511207 := oddAt hp_1 5042 1805511207 (by decide)
  have hp_3 : PowerAt 15 189750626 1346701334 := oddAt hp_2 189750626 1346701334 (by decide)
  have hp_4 : PowerAt 30 1662541195 209556625 := doubleAt hp_3 1662541195 209556625 (by decide)
  have hp_5 : PowerAt 61 1141618368 506862428 := oddAt hp_4 1141618368 506862428 (by decide)
  have hp_6 : PowerAt 123 830648882 1820319682 := oddAt hp_5 830648882 1820319682 (by decide)
  have hp_7 : PowerAt 246 1542475593 236234992 := doubleAt hp_6 1542475593 236234992 (by decide)
  have hp_8 : PowerAt 492 1391406444 1044822016 := doubleAt hp_7 1391406444 1044822016 (by decide)
  have hp_9 : PowerAt 985 1374223729 383326453 := oddAt hp_8 1374223729 383326453 (by decide)
  have hp_10 : PowerAt 1971 378691395 1116614318 := oddAt hp_9 378691395 1116614318 (by decide)
  have hp_11 : PowerAt 3943 458215823 229897680 := oddAt hp_10 458215823 229897680 (by decide)
  have hp_12 : PowerAt 7887 770903596 406217774 := oddAt hp_11 770903596 406217774 (by decide)
  have hp_13 : PowerAt 15775 34733683 451923390 := oddAt hp_12 34733683 451923390 (by decide)
  have hp_14 : PowerAt 31550 678294599 1540551148 := doubleAt hp_13 678294599 1540551148 (by decide)
  have hp_15 : PowerAt 63101 803177273 997807712 := oddAt hp_14 803177273 997807712 (by decide)
  have hp_16 : PowerAt 126202 1089608372 304842473 := doubleAt hp_15 1089608372 304842473 (by decide)
  have hp_17 : PowerAt 252405 1658288942 2055393502 := oddAt hp_16 1658288942 2055393502 (by decide)
  have hp_18 : PowerAt 504811 742875413 911702389 := oddAt hp_17 742875413 911702389 (by decide)
  have hp_19 : PowerAt 1009622 194006154 1893946923 := doubleAt hp_18 194006154 1893946923 (by decide)
  have hp_20 : PowerAt 2019245 273792302 1682783627 := oddAt hp_19 273792302 1682783627 (by decide)
  have hp_21 : PowerAt 4038490 167456643 69911957 := doubleAt hp_20 167456643 69911957 (by decide)
  have hp_22 : PowerAt 8076981 853214219 898100837 := oddAt hp_21 853214219 898100837 (by decide)
  have hp_23 : PowerAt 16153962 372102338 1484326770 := doubleAt hp_22 372102338 1484326770 (by decide)
  have hp_24 : PowerAt 32307924 834365726 1619070605 := doubleAt hp_23 834365726 1619070605 (by decide)
  have hp_25 : PowerAt 64615848 413162696 53115336 := doubleAt hp_24 413162696 53115336 (by decide)
  have hp_26 : PowerAt 129231696 1085968357 891151602 := doubleAt hp_25 1085968357 891151602 (by decide)
  have hp_27 : PowerAt 258463392 348292433 1386393652 := doubleAt hp_26 348292433 1386393652 (by decide)
  have hp_28 : PowerAt 516926784 2132699596 531073345 := doubleAt hp_27 2132699596 531073345 (by decide)
  have hp_29 : PowerAt 1033853568 999208822 1236635857 := doubleAt hp_28 999208822 1236635857 (by decide)
  exact fibre 1490543 hp_29 (by decide)
theorem tGeom_19 :
    fibrePt (transferOrd ⟨19, by decide⟩) = ((999208822 : M), (1236635857 : M)) ∧
    lineX (transferOrd ⟨19, by decide⟩).1 = (1256197713 : M) ∧
    lineY (transferOrd ⟨19, by decide⟩).1 = (338703689 : M) ∧
    lineZ (transferOrd ⟨19, by decide⟩).1 = (481500353 : M) ∧
    zNode (transferOrd ⟨19, by decide⟩).1 = (1864384878 : M) := by
  have hu : (Exchange.line (transferOrd ⟨19, by decide⟩)).val = 1490543 := by decide
  have hlo : (Exchange.line ((transferOrd ⟨19, by decide⟩).1, 0)).val = 1490540 := by decide
  have hhi : (Exchange.line ((transferOrd ⟨19, by decide⟩).1, 3)).val = 1490543 := by decide
  have hpt : fibrePt (transferOrd ⟨19, by decide⟩) = ((999208822 : M), (1236635857 : M)) :=
    fibrePt_of_factored _ (by rw [hu]; exact tFact_hi_19)
  have hlx : lineX (transferOrd ⟨19, by decide⟩).1 = (1256197713 : M) :=
    (lineX_of_factored _ (by rw [hlo]; exact tFact_lo_19)).trans (by decide)
  have hly : lineY (transferOrd ⟨19, by decide⟩).1 = (338703689 : M) :=
    (lineY_of_factored _ (by rw [hhi]; exact tFact_hi_19)).trans (by decide)
  have hlz : lineZ (transferOrd ⟨19, by decide⟩).1 = (481500353 : M) :=
    (lineZ_of_lineX _ hlx).trans (by decide)
  have hzn : zNode (transferOrd ⟨19, by decide⟩).1 = (1864384878 : M) :=
    (zNode_of_lineZ _ hlz).trans (by decide)
  exact ⟨hpt, hlx, hly, hlz, hzn⟩

private theorem tGoodRow_19 :
    GoodRow (transferOrd ⟨19, by decide⟩) (fun k => Run.hint tProof ⟨19, by decide⟩ k) := by
  have hu : (Exchange.line (transferOrd ⟨19, by decide⟩)).val = 1490543 := by decide
  have hlo : (Exchange.line ((transferOrd ⟨19, by decide⟩).1, 0)).val = 1490540 := by decide
  have hhi : (Exchange.line ((transferOrd ⟨19, by decide⟩).1, 3)).val = 1490543 := by decide
  have hw : (fun k => Run.hint tProof ⟨19, by decide⟩ k) = row 1313674279 859977687 1950139095 2142169263 2028176291 := by
    funext k; fin_cases k
    · exact tHints_19.1
    · exact tHints_19.2.1
    · exact tHints_19.2.2.1
    · exact tHints_19.2.2.2.1
    · exact tHints_19.2.2.2.2
  rw [hw]
  refine verifyRow (transferOrd ⟨19, by decide⟩) _ (by rw [hu]; exact tFact_hi_19)
    (by rw [hlo]; exact tFact_lo_19) (by rw [hhi]; exact tFact_hi_19) ?_
  intro k; fin_cases k <;> exact ⟨by decide, by decide⟩

private theorem tFact_lo_20 : V2.ZK.Honest.Trial.Domain.factored 1553304 = point 559293093 112539646 := by
  have hp_0 : PowerAt 1 2 1268011823 := seed
  have hp_1 : PowerAt 3 26 1840308169 := oddAt hp_0 26 1840308169 (by decide)
  have hp_2 : PowerAt 6 1351 1206744320 := doubleAt hp_1 1351 1206744320 (by decide)
  have hp_3 : PowerAt 12 3650401 742976494 := doubleAt hp_2 3650401 742976494 (by decide)
  have hp_4 : PowerAt 25 1639521757 1306493026 := oddAt hp_3 1639521757 1306493026 (by decide)
  have hp_5 : PowerAt 51 28745712 1456833181 := oddAt hp_4 28745712 1456833181 (by decide)
  have hp_6 : PowerAt 103 2138693243 755167780 := oddAt hp_5 2138693243 755167780 (by decide)
  have hp_7 : PowerAt 206 891793723 1417325858 := doubleAt hp_6 891793723 1417325858 (by decide)
  have hp_8 : PowerAt 412 2105482584 779799999 := doubleAt hp_7 2105482584 779799999 (by decide)
  have hp_9 : PowerAt 825 1476836674 204865174 := oddAt hp_8 1476836674 204865174 (by decide)
  have hp_10 : PowerAt 1651 1406537522 1218145746 := oddAt hp_9 1406537522 1218145746 (by decide)
  have hp_11 : PowerAt 3302 382717671 969534825 := doubleAt hp_10 382717671 969534825 (by decide)
  have hp_12 : PowerAt 6605 1070684249 1544459989 := oddAt hp_11 1070684249 1544459989 (by decide)
  have hp_13 : PowerAt 13211 907403237 1479397756 := oddAt hp_12 907403237 1479397756 (by decide)
  have hp_14 : PowerAt 26423 1963758539 1732200523 := oddAt hp_13 1963758539 1732200523 (by decide)
  have hp_15 : PowerAt 52847 717434724 893445888 := oddAt hp_14 717434724 893445888 (by decide)
  have hp_16 : PowerAt 105694 852377495 2098952390 := doubleAt hp_15 852377495 2098952390 (by decide)
  have hp_17 : PowerAt 211389 625539042 681650048 := oddAt hp_16 625539042 681650048 (by decide)
  have hp_18 : PowerAt 422778 2080667861 107887488 := doubleAt hp_17 2080667861 107887488 (by decide)
  have hp_19 : PowerAt 845557 497118403 652677855 := oddAt hp_18 497118403 652677855 (by decide)
  have hp_20 : PowerAt 1691114 1622022857 276020143 := doubleAt hp_19 1622022857 276020143 (by decide)
  have hp_21 : PowerAt 3382228 1780419998 1385865181 := doubleAt hp_20 1780419998 1385865181 (by decide)
  have hp_22 : PowerAt 6764456 2045888308 1872229387 := doubleAt hp_21 2045888308 1872229387 (by decide)
  have hp_23 : PowerAt 13528912 237866944 1249581928 := doubleAt hp_22 237866944 1249581928 (by decide)
  have hp_24 : PowerAt 27057824 932458322 1415004120 := doubleAt hp_23 932458322 1415004120 (by decide)
  have hp_25 : PowerAt 54115648 660763895 2085910877 := doubleAt hp_24 660763895 2085910877 (by decide)
  have hp_26 : PowerAt 108231296 559293093 112539646 := doubleAt hp_25 559293093 112539646 (by decide)
  exact fibre 1553304 hp_26 (by decide)
private theorem tFact_hi_20 : V2.ZK.Honest.Trial.Domain.factored 1553307 = point 179070303 1387157492 := by
  have hp_0 : PowerAt 1 2 1268011823 := seed
  have hp_1 : PowerAt 3 26 1840308169 := oddAt hp_0 26 1840308169 (by decide)
  have hp_2 : PowerAt 6 1351 1206744320 := doubleAt hp_1 1351 1206744320 (by decide)
  have hp_3 : PowerAt 13 13623482 287907154 := oddAt hp_2 13623482 287907154 (by decide)
  have hp_4 : PowerAt 27 786540561 1772609839 := oddAt hp_3 786540561 1772609839 (by decide)
  have hp_5 : PowerAt 54 315105149 1708968384 := doubleAt hp_4 315105149 1708968384 (by decide)
  have hp_6 : PowerAt 108 467798412 1281237586 := doubleAt hp_5 467798412 1281237586 (by decide)
  have hp_7 : PowerAt 217 2139901027 71265922 := oddAt hp_6 2139901027 71265922 (by decide)
  have hp_8 : PowerAt 435 877222603 1715172086 := oddAt hp_7 877222603 1715172086 (by decide)
  have hp_9 : PowerAt 871 1880155467 225704048 := oddAt hp_8 1880155467 225704048 (by decide)
  have hp_10 : PowerAt 1742 1907994350 33190293 := doubleAt hp_9 1907994350 33190293 (by decide)
  have hp_11 : PowerAt 3484 421435130 1458547439 := doubleAt hp_10 421435130 1458547439 (by decide)
  have hp_12 : PowerAt 6969 723411290 102200923 := oddAt hp_11 723411290 102200923 (by decide)
  have hp_13 : PowerAt 13939 2096415845 1303637325 := oddAt hp_12 2096415845 1303637325 (by decide)
  have hp_14 : PowerAt 27878 308134102 1574235890 := doubleAt hp_13 308134102 1574235890 (by decide)
  have hp_15 : PowerAt 55757 451998180 1690748752 := oddAt hp_14 451998180 1690748752 (by decide)
  have hp_16 : PowerAt 111515 1813903327 1815231087 := oddAt hp_15 1813903327 1815231087 (by decide)
  have hp_17 : PowerAt 223031 1301697569 2147141425 := oddAt hp_16 1301697569 2147141425 (by decide)
  have hp_18 : PowerAt 446063 1444833467 1673045773 := oddAt hp_17 1444833467 1673045773 (by decide)
  have hp_19 : PowerAt 892126 691714331 549068598 := doubleAt hp_18 691714331 549068598 (by decide)
  have hp_20 : PowerAt 1784253 1876521437 1707654158 := oddAt hp_19 1876521437 1707654158 (by decide)
  have hp_21 : PowerAt 3568506 102160210 406258697 := doubleAt hp_20 102160210 406258697 (by decide)
  have hp_22 : PowerAt 7137013 46479374 25038051 := oddAt hp_21 46479374 25038051 (by decide)
  have hp_23 : PowerAt 14274026 331543749 819675785 := doubleAt hp_22 331543749 819675785 (by decide)
  have hp_24 : PowerAt 28548052 1263686245 1694726678 := doubleAt hp_23 1263686245 1694726678 (by decide)
  have hp_25 : PowerAt 57096104 2065109681 2146332398 := doubleAt hp_24 2065109681 2146332398 (by decide)
  have hp_26 : PowerAt 114192208 1393784044 136264028 := doubleAt hp_25 1393784044 136264028 (by decide)
  have hp_27 : PowerAt 228384416 481554510 2076186654 := doubleAt hp_26 481554510 2076186654 (by decide)
  have hp_28 : PowerAt 456768832 170662835 398125760 := doubleAt hp_27 170662835 398125760 (by decide)
  have hp_29 : PowerAt 913537664 179070303 1387157492 := doubleAt hp_28 179070303 1387157492 (by decide)
  exact fibre 1553307 hp_29 (by decide)
theorem tGeom_20 :
    fibrePt (transferOrd ⟨20, by decide⟩) = ((559293093 : M), (112539646 : M)) ∧
    lineX (transferOrd ⟨20, by decide⟩).1 = (1014350936 : M) ∧
    lineY (transferOrd ⟨20, by decide⟩).1 = (425714320 : M) ∧
    lineZ (transferOrd ⟨20, by decide⟩).1 = (1462461784 : M) ∧
    zNode (transferOrd ⟨20, by decide⟩).1 = (2115450227 : M) := by
  have hu : (Exchange.line (transferOrd ⟨20, by decide⟩)).val = 1553304 := by decide
  have hlo : (Exchange.line ((transferOrd ⟨20, by decide⟩).1, 0)).val = 1553304 := by decide
  have hhi : (Exchange.line ((transferOrd ⟨20, by decide⟩).1, 3)).val = 1553307 := by decide
  have hpt : fibrePt (transferOrd ⟨20, by decide⟩) = ((559293093 : M), (112539646 : M)) :=
    fibrePt_of_factored _ (by rw [hu]; exact tFact_lo_20)
  have hlx : lineX (transferOrd ⟨20, by decide⟩).1 = (1014350936 : M) :=
    (lineX_of_factored _ (by rw [hlo]; exact tFact_lo_20)).trans (by decide)
  have hly : lineY (transferOrd ⟨20, by decide⟩).1 = (425714320 : M) :=
    (lineY_of_factored _ (by rw [hhi]; exact tFact_hi_20)).trans (by decide)
  have hlz : lineZ (transferOrd ⟨20, by decide⟩).1 = (1462461784 : M) :=
    (lineZ_of_lineX _ hlx).trans (by decide)
  have hzn : zNode (transferOrd ⟨20, by decide⟩).1 = (2115450227 : M) :=
    (zNode_of_lineZ _ hlz).trans (by decide)
  exact ⟨hpt, hlx, hly, hlz, hzn⟩

private theorem tGoodRow_20 :
    GoodRow (transferOrd ⟨20, by decide⟩) (fun k => Run.hint tProof ⟨20, by decide⟩ k) := by
  have hu : (Exchange.line (transferOrd ⟨20, by decide⟩)).val = 1553304 := by decide
  have hlo : (Exchange.line ((transferOrd ⟨20, by decide⟩).1, 0)).val = 1553304 := by decide
  have hhi : (Exchange.line ((transferOrd ⟨20, by decide⟩).1, 3)).val = 1553307 := by decide
  have hw : (fun k => Run.hint tProof ⟨20, by decide⟩ k) = row 393345822 1923069507 567933248 906073923 773326389 := by
    funext k; fin_cases k
    · exact tHints_20.1
    · exact tHints_20.2.1
    · exact tHints_20.2.2.1
    · exact tHints_20.2.2.2.1
    · exact tHints_20.2.2.2.2
  rw [hw]
  refine verifyRow (transferOrd ⟨20, by decide⟩) _ (by rw [hu]; exact tFact_lo_20)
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
end V2Model.D1Replay
