import AspisPinnedFirst02Slot0
import AspisPinnedFirst02Slot1
import AspisPinnedFirst02Slot2
import AspisPinnedFirst02Slot3
import AspisPinnedFirstGeometry02
import AspisPinnedSecondValue02
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft OraclePortStoredDecisionDraftC4
open AspisRefine.Pinned AspisRefine.PinnedCertificates
attribute [local irreducible] proofBytes words
open AspisV5FriConcreteEncoderCommutation
def First02FoldCoefficients : Fin 4 → WideExact := ![(word 1193639546 577718903 1536881797 1639956252 830200934 1430538488 595803903 453190660),(word 1855334461 297954132 129985644 619098776 177907567 1608425222 834419298 341702025),(word 1610038022 143360025 1221369742 1114452943 403327257 1785167207 206476853 149145711),(word 1623377703 621030760 499854700 1930445963 1569858678 348687466 760875376 141549022)]
def First02FoldFibre : Fin 4 → WideExact := ![(word 2022502975 500266609 1126891297 1077663485 1677454690 587185973 1682758753 1761254913),(word 1188403971 164734500 592289337 304717693 3389287 1003835986 1973586571 53993408),(word 2127989577 1431615351 1984734250 974646425 1374604519 60061845 774974570 694684013),(word 1583145308 214259152 296128657 2055313758 265355240 1923586501 99379365 1450313953)]
theorem First02FoldWords : FirstFold.fibre
    (TwoFoldExtraction.batchedWord (LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
      (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2) PinnedGamma)
    ⟨18985,by omega⟩ = First02FoldFibre := by
  funext t
  fin_cases t
  · exact First02Slot0Actual
  · exact First02Slot1Actual
  · exact First02Slot2Actual
  · exact First02Slot3Actual
theorem First02FoldPlus0 : (word 1193639546 577718903 1536881797 1639956252 830200934 1430538488 595803903 453190660) + (word 239529550 0 0 0 0 0 0 0) * (word 1610038022 143360025 1221369742 1114452943 403327257 1785167207 206476853 149145711) = (word 1605453473 1406242378 859590317 691190589 1914163812 1869252803 1828172662 1981365984) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (385651684086189646) 1605453473 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (34338962853957653) 1406242378 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (292554146221757897) 859590317 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (266944413572921902) 691190589 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (96608797202145284) 1914163812 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (427600299198005338) 1869252803 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (49457308280310053) 1828172662 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (35724805493450710) 1981365984 2147483647).mpr (by norm_num)
theorem First02FoldProduct0 : (word 0 0 0 0 0 0 0 0) + (word 239529550 0 0 0 0 0 0 0) * (word 1610038022 143360025 1221369742 1114452943 403327257 1785167207 206476853 149145711) = (word 411813927 828523475 1470192167 1198717984 1083962878 438714315 1232368759 1528175324) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (385651682892550100) 411813927 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (34338962276238750) 828523475 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (292554144684876100) 1470192167 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (266944411932965650) 1198717984 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (96608796371944350) 1083962878 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (427600297767466850) 438714315 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (49457307684506150) 1232368759 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (35724805040260050) 1528175324 2147483647).mpr (by norm_num)
theorem First02FoldMinus0 : (word 1193639546 577718903 1536881797 1639956252 830200934 1430538488 595803903 453190660) - (word 411813927 828523475 1470192167 1198717984 1083962878 438714315 1232368759 1528175324) = (word 781825619 1896679075 66689630 441238268 1893721703 991824173 1510918791 1072498983) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (781825619) 781825619 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-250804572) 1896679075 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (66689630) 66689630 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (441238268) 441238268 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-253761944) 1893721703 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (991824173) 991824173 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-636564856) 1510918791 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1074984664) 1072498983 2147483647).mpr (by norm_num)
theorem First02FoldPlus1 : (word 1855334461 297954132 129985644 619098776 177907567 1608425222 834419298 341702025) + (word 239529550 0 0 0 0 0 0 0) * (word 1623377703 621030760 499854700 1930445963 1569858678 348687466 760875376 141549022) = (word 545916050 1506797870 1455187680 946624911 1639665024 1523672844 1906324790 1985797203) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (388846932534958111) 545916050 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (148755218776912132) 1506797870 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (119729971486370644) 1455187680 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (462398853435805426) 946624911 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (376027542882842467) 1639665024 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (83520953430045522) 1523672844 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (182252137253780098) 1906324790 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (33905173884302125) 1985797203 2147483647).mpr (by norm_num)
theorem First02FoldProduct1 : (word 0 0 0 0 0 0 0 0) + (word 239529550 0 0 0 0 0 0 0) * (word 1623377703 621030760 499854700 1930445963 1569858678 348687466 760875376 141549022) = (word 838065236 1208843738 1325202036 327526135 1461757457 2062731269 1071905492 1644095178) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (388846930679623650) 838065236 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (148755218478958000) 1208843738 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (119729971356385000) 1325202036 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (462398852816706650) 327526135 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (376027542704934900) 1461757457 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (83520951821620300) 2062731269 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (182252136419360800) 1071905492 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (33905173542600100) 1644095178 2147483647).mpr (by norm_num)
theorem First02FoldMinus1 : (word 1855334461 297954132 129985644 619098776 177907567 1608425222 834419298 341702025) - (word 838065236 1208843738 1325202036 327526135 1461757457 2062731269 1071905492 1644095178) = (word 1017269225 1236594041 952267255 291572641 863633757 1693177600 1909997453 845090494) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1017269225) 1017269225 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-910889606) 1236594041 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1195216392) 952267255 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (291572641) 291572641 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1283849890) 863633757 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-454306047) 1693177600 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-237486194) 1909997453 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1302393153) 845090494 2147483647).mpr (by norm_num)
theorem First02FoldEvaluation0 : (word 1605453473 1406242378 859590317 691190589 1914163812 1869252803 1828172662 1981365984) + (word 287440375 0 0 0 0 0 0 0) * (word 545916050 1506797870 1455187680 946624911 1639665024 1523672844 1906324790 1985797203) = (word 2022502975 500266609 1126891297 1077663485 1677454690 587185973 1682758753 1761254913) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (156918315735972223) 2022502975 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (433114546208243628) 500266609 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (418279693294170317) 1126891297 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (272098220093372214) 1077663485 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (471305931287107812) 1677454690 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (437965095525929303) 587185973 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (547954714337568912) 1682758753 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (570798294685637109) 1761254913 2147483647).mpr (by norm_num)
theorem First02FoldEvalProduct1 : (word 0 0 0 0 0 0 0 0) + (word 287440375 0 0 0 0 0 0 0) * (word 545916050 1506797870 1455187680 946624911 1639665024 1523672844 1906324790 1985797203) = (word 417049502 1241507878 267300980 386472896 1910774525 865416817 2002069738 1927372576) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (156918314130518750) 417049502 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (433114544802001250) 1241507878 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (418279692434580000) 267300980 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (272098219402181625) 386472896 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (471305929372944000) 1910774525 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (437965093656676500) 865416817 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (547954712509396250) 2002069738 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (570798292704271125) 1927372576 2147483647).mpr (by norm_num)
theorem First02FoldEvaluation1 : (word 1605453473 1406242378 859590317 691190589 1914163812 1869252803 1828172662 1981365984) - (word 417049502 1241507878 267300980 386472896 1910774525 865416817 2002069738 1927372576) = (word 1188403971 164734500 592289337 304717693 3389287 1003835986 1973586571 53993408) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1188403971) 1188403971 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (164734500) 164734500 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (592289337) 592289337 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (304717693) 304717693 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3389287) 3389287 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1003835986) 1003835986 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-173897076) 1973586571 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (53993408) 53993408 2147483647).mpr (by norm_num)
theorem First02FoldEvaluation2 : (word 781825619 1896679075 66689630 441238268 1893721703 991824173 1510918791 1072498983) + (word 1860043272 0 0 0 0 0 0 0) * (word 1017269225 1236594041 952267255 291572641 863633757 1693177600 1909997453 845090494) = (word 2127989577 1431615351 1984734250 974646425 1374604519 60061845 774974570 694684013) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1892164778555729819) 2127989577 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2300118428054021227) 1431615351 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1771258300875347990) 1984734250 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (542337729632559620) 974646425 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1606396161073654607) 1374604519 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3149383604172931373) 60061845 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3552677913500705007) 774974570 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1571904888668355351) 694684013 2147483647).mpr (by norm_num)
theorem First02FoldEvalProduct3 : (word 0 0 0 0 0 0 0 0) + (word 1860043272 0 0 0 0 0 0 0) * (word 1017269225 1236594041 952267255 291572641 863633757 1693177600 1909997453 845090494) = (word 1346163958 1682419923 1918044620 533408157 1628366463 1215721319 1411539426 1769668677) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1892164777773904200) 1346163958 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2300118426157342152) 1682419923 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1771258300808658360) 1918044620 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (542337729191321352) 533408157 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1606396159179932904) 1628366463 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3149383603181107200) 1215721319 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3552677911989786216) 1411539426 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1571904887595856368) 1769668677 2147483647).mpr (by norm_num)
theorem First02FoldEvaluation3 : (word 781825619 1896679075 66689630 441238268 1893721703 991824173 1510918791 1072498983) - (word 1346163958 1682419923 1918044620 533408157 1628366463 1215721319 1411539426 1769668677) = (word 1583145308 214259152 296128657 2055313758 265355240 1923586501 99379365 1450313953) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-564338339) 1583145308 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (214259152) 214259152 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1851354990) 296128657 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-92169889) 2055313758 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (265355240) 265355240 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-223897146) 1923586501 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (99379365) 99379365 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-697169694) 1450313953 2147483647).mpr (by norm_num)
theorem First02FoldNegY : -(word 287440375 0 0 0 0 0 0 0) = (word 1860043272 0 0 0 0 0 0 0) := by
  ext <;> norm_num [word]
  exact (ZMod.intCast_eq_intCast_iff' (-287440375) 1860043272 2147483647).mpr (by norm_num)
theorem First02FoldEvaluation : FirstFold.fibreEvaluate ⟨18985,by omega⟩ First02FoldCoefficients = First02FoldFibre := by
  unfold FirstFold.fibreEvaluate
  rw [FirstGeometry02X,FirstGeometry02Y,First02FoldNegY]
  unfold First02FoldCoefficients
  rw [radix4_evaluate_normalized,First02FoldPlus0,First02FoldPlus1]
  have p0 : (word 239529550 0 0 0 0 0 0 0) * (word 1610038022 143360025 1221369742 1114452943 403327257 1785167207 206476853 149145711) = (word 411813927 828523475 1470192167 1198717984 1083962878 438714315 1232368759 1528175324) := by simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using First02FoldProduct0
  have p1 : (word 239529550 0 0 0 0 0 0 0) * (word 1623377703 621030760 499854700 1930445963 1569858678 348687466 760875376 141549022) = (word 838065236 1208843738 1325202036 327526135 1461757457 2062731269 1071905492 1644095178) := by simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using First02FoldProduct1
  rw [p0,p1,First02FoldMinus0,First02FoldMinus1]
  have ep1 : (word 287440375 0 0 0 0 0 0 0) * (word 545916050 1506797870 1455187680 946624911 1639665024 1523672844 1906324790 1985797203) = (word 417049502 1241507878 267300980 386472896 1910774525 865416817 2002069738 1927372576) := by simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using First02FoldEvalProduct1
  have ep3 : (word 1860043272 0 0 0 0 0 0 0) * (word 1017269225 1236594041 952267255 291572641 863633757 1693177600 1909997453 845090494) = (word 1346163958 1682419923 1918044620 533408157 1628366463 1215721319 1411539426 1769668677) := by simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using First02FoldEvalProduct3
  rw [First02FoldEvaluation0,First02FoldEvaluation2,ep1,ep3,First02FoldEvaluation1,First02FoldEvaluation3]
  rfl
theorem First02FoldHornerCell3 : (word 1623377703 621030760 499854700 1930445963 1569858678 348687466 760875376 141549022) + (word 1361318910 364259840 1651809092 932083656 895105837 2013534656 171579535 1818913953) * (word 0 0 0 0 0 0 0 0) = (word 1623377703 621030760 499854700 1930445963 1569858678 348687466 760875376 141549022) := by
  exact horner_zero_cell _ _
theorem First02FoldHornerCell2 : (word 1610038022 143360025 1221369742 1114452943 403327257 1785167207 206476853 149145711) + (word 1361318910 364259840 1651809092 932083656 895105837 2013534656 171579535 1818913953) * (word 1623377703 621030760 499854700 1930445963 1569858678 348687466 760875376 141549022) = (word 481681912 689728954 1149473880 432052063 637467506 429312112 37068145 904803197) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-8129930847162956790) 481681912 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16951553622340822349) 689728954 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1120947067148486018) 1149473880 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11511647366473935561) 432052063 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4572065661762308495) 637467506 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6937320255614756966) 429312112 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1038325748642390790) 37068145 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8302823180716415001) 904803197 2147483647).mpr (by norm_num)
theorem First02FoldHornerCell1 : (word 1855334461 297954132 129985644 619098776 177907567 1608425222 834419298 341702025) + (word 1361318910 364259840 1651809092 932083656 895105837 2013534656 171579535 1818913953) * (word 481681912 689728954 1149473880 432052063 637467506 429312112 37068145 904803197) = (word 1129807659 1718694999 1891563081 1687254355 1100181084 1567159385 1817168045 142037582) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-5426634242900226724) 1129807659 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7955754437939571537) 1718694999 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2235118666728837258) 1891563081 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3068918834508561020) 1687254355 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-6681783791879955384) 1100181084 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8421212301275472999) 1567159385 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-639263963161426162) 1817168045 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6244261973167909872) 142037582 2147483647).mpr (by norm_num)
theorem First02FoldHornerCell0 : (word 1193639546 577718903 1536881797 1639956252 830200934 1430538488 595803903 453190660) + (word 1361318910 364259840 1651809092 932083656 895105837 2013534656 171579535 1818913953) * (word 1129807659 1718694999 1891563081 1687254355 1100181084 1567159385 1817168045 142037582) = (word 822494792 982000937 1834553996 776282123 1668400313 626251044 813316328 1434431606) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-9232957846834224441) 822494792 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (24194302709482997987) 982000937 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3168844223641481058) 1834553996 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17208690075913815842) 776282123 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-6931357198235466233) 1668400313 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17789203915419676597) 626251044 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1857930299983553424) 813316328 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12138303559042587367) 1434431606 2147483647).mpr (by norm_num)
def First02FoldTail4 : List WideExact := []
theorem First02FoldHorner4 : horner Opening0Point First02FoldTail4 = (word 0 0 0 0 0 0 0 0) := by rfl
def First02FoldTail3 : List WideExact := (word 1623377703 621030760 499854700 1930445963 1569858678 348687466 760875376 141549022) :: First02FoldTail4
theorem First02FoldHorner3 : horner Opening0Point First02FoldTail3 = (word 1623377703 621030760 499854700 1930445963 1569858678 348687466 760875376 141549022) := by
  rw [First02FoldTail3]
  exact horner_step _ _ _ _ _ First02FoldHorner4 First02FoldHornerCell3
def First02FoldTail2 : List WideExact := (word 1610038022 143360025 1221369742 1114452943 403327257 1785167207 206476853 149145711) :: First02FoldTail3
theorem First02FoldHorner2 : horner Opening0Point First02FoldTail2 = (word 481681912 689728954 1149473880 432052063 637467506 429312112 37068145 904803197) := by
  rw [First02FoldTail2]
  exact horner_step _ _ _ _ _ First02FoldHorner3 First02FoldHornerCell2
def First02FoldTail1 : List WideExact := (word 1855334461 297954132 129985644 619098776 177907567 1608425222 834419298 341702025) :: First02FoldTail2
theorem First02FoldHorner1 : horner Opening0Point First02FoldTail1 = (word 1129807659 1718694999 1891563081 1687254355 1100181084 1567159385 1817168045 142037582) := by
  rw [First02FoldTail1]
  exact horner_step _ _ _ _ _ First02FoldHorner2 First02FoldHornerCell1
def First02FoldTail0 : List WideExact := (word 1193639546 577718903 1536881797 1639956252 830200934 1430538488 595803903 453190660) :: First02FoldTail1
theorem First02FoldHorner0 : horner Opening0Point First02FoldTail0 = (word 822494792 982000937 1834553996 776282123 1668400313 626251044 813316328 1434431606) := by
  rw [First02FoldTail0]
  exact horner_step _ _ _ _ _ First02FoldHorner1 First02FoldHornerCell0
theorem First02FoldSpine : List.ofFn First02FoldCoefficients = First02FoldTail0 := by rfl
attribute [local irreducible] word Opening0Point PinnedGamma
theorem First02FoldActual : FirstFold.foldWord Opening0Point
    (TwoFoldExtraction.batchedWord (LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
      (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2) PinnedGamma)
    (pinnedQueries ⟨2,by omega⟩) = (words pinnedParsed pinnedQueries).final (pinnedQueries ⟨2,by omega⟩) := by
  have hc := first_channels _ (⟨18985,by omega⟩ : Fin 262144) First02FoldCoefficients (First02FoldWords.trans First02FoldEvaluation.symm)
  change FirstFold.foldWord Opening0Point _ (⟨18985,by omega⟩ : Fin 262144) = _
  rw [first_curve_horner _ _ _ _ hc,First02FoldSpine,First02FoldHorner0]
  have hv := congrFun Second02Fibre (1 : Fin 4)
  exact hv.symm
#print axioms First02FoldWords
#print axioms First02FoldEvaluation
#print axioms First02FoldActual
end AspisRefine.PinnedArithmetic
