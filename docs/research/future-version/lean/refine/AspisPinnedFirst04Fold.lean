import AspisPinnedFirst04Slot0
import AspisPinnedFirst04Slot1
import AspisPinnedFirst04Slot2
import AspisPinnedFirst04Slot3
import AspisPinnedFirstGeometry04
import AspisPinnedSecondValue04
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
def First04FoldCoefficients : Fin 4 → WideExact := ![(word 884020528 1015254388 1655584668 1689155795 761411287 839843747 1709629039 1670329820),(word 45897549 172687965 715183905 1048757369 1326239047 1577009847 107113916 468248099),(word 1616623801 1404786322 1155916533 1876007454 551726681 355990744 304107251 465859411),(word 793567574 9847907 1105649228 922114142 111390169 553413983 711838340 341557862)]
def First04FoldFibre : Fin 4 → WideExact := ![(word 1873074730 1848839075 1492746644 1722848734 1272704405 1625656751 2077053539 1093065996),(word 1379759048 752222331 361334254 427123042 788635140 1200613513 1099831139 932050808),(word 1804043985 926704965 1338899116 1293813812 1676501886 1029277785 864460104 1525616631),(word 626687996 533251181 1281875011 1165353945 1455287364 1651310586 649687727 983102198)]
theorem First04FoldWords : FirstFold.fibre
    (TwoFoldExtraction.batchedWord (LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
      (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2) PinnedGamma)
    ⟨208154,by omega⟩ = First04FoldFibre := by
  funext t
  fin_cases t
  · exact First04Slot0Actual
  · exact First04Slot1Actual
  · exact First04Slot2Actual
  · exact First04Slot3Actual
theorem First04FoldPlus0 : (word 884020528 1015254388 1655584668 1689155795 761411287 839843747 1709629039 1670329820) + (word 1114215060 0 0 0 0 0 0 0) * (word 1616623801 1404786322 1155916533 1876007454 551726681 355990744 304107251 465859411) = (word 1626416889 1300530703 927040449 1074985888 2104411596 1413135132 1588442339 1012558402) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1801266586312663588) 1626416889 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1565234077069663708) 1300530703 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1287939610827171648) 927040449 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2090275759608213035) 1074985888 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (614742177735427147) 2104411596 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (396650249025248387) 1413135132 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (338840880629029099) 1588442339 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (519067573249259480) 1012558402 2147483647).mpr (by norm_num)
theorem First04FoldProduct0 : (word 0 0 0 0 0 0 0 0) + (word 1114215060 0 0 0 0 0 0 0) * (word 1616623801 1404786322 1155916533 1876007454 551726681 355990744 304107251 465859411) = (word 742396361 285276315 1418939428 1533313740 1343000309 573291385 2026296947 1489712229) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1801266585428643060) 742396361 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1565234076054409320) 285276315 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1287939609171586980) 1418939428 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2090275757919057240) 1533313740 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (614742176974015860) 1343000309 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (396650248185404640) 573291385 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (338840878919400060) 2026296947 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (519067571578929660) 1489712229 2147483647).mpr (by norm_num)
theorem First04FoldMinus0 : (word 884020528 1015254388 1655584668 1689155795 761411287 839843747 1709629039 1670329820) - (word 742396361 285276315 1418939428 1533313740 1343000309 573291385 2026296947 1489712229) = (word 141624167 729978073 236645240 155842055 1565894625 266552362 1830815739 180617591) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (141624167) 141624167 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (729978073) 729978073 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (236645240) 236645240 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (155842055) 155842055 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-581589022) 1565894625 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (266552362) 266552362 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-316667908) 1830815739 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (180617591) 180617591 2147483647).mpr (by norm_num)
theorem First04FoldPlus1 : (word 45897549 172687965 715183905 1048757369 1326239047 1577009847 107113916 468248099) + (word 1114215060 0 0 0 0 0 0 0) * (word 793567574 9847907 1105649228 922114142 111390169 553413983 711838340 341557862) = (word 1686261872 655620300 1446910090 442880359 1111879742 1365444832 1501717790 1211731949) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (884204942124361989) 1686261872 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10972686461567385) 655620300 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1231931021630157585) 1446910090 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1027433465104135889) 442880359 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (124112605161984187) 1111879742 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (616622195850193827) 1365444832 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (793140998820514316) 1501717790 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (380568914170049819) 1211731949 2147483647).mpr (by norm_num)
theorem First04FoldProduct1 : (word 0 0 0 0 0 0 0 0) + (word 1114215060 0 0 0 0 0 0 0) * (word 793567574 9847907 1105649228 922114142 111390169 553413983 711838340 341557862) = (word 1640364323 482932335 731726185 1541606637 1933124342 1935918632 1394603874 743483850) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (884204942078464440) 1640364323 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10972686288879420) 482932335 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1231931020914973680) 731726185 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1027433464055378520) 1541606637 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (124112603835745140) 1933124342 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (616622194273183980) 1935918632 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (793140998713400400) 1394603874 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (380568913701801720) 743483850 2147483647).mpr (by norm_num)
theorem First04FoldMinus1 : (word 45897549 172687965 715183905 1048757369 1326239047 1577009847 107113916 468248099) - (word 1640364323 482932335 731726185 1541606637 1933124342 1935918632 1394603874 743483850) = (word 553016873 1837239277 2130941367 1654634379 1540598352 1788574862 859993689 1872247896) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-1594466774) 553016873 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-310244370) 1837239277 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-16542280) 2130941367 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-492849268) 1654634379 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-606885295) 1540598352 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-358908785) 1788574862 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1287489958) 859993689 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-275235751) 1872247896 2147483647).mpr (by norm_num)
theorem First04FoldEvaluation0 : (word 1626416889 1300530703 927040449 1074985888 2104411596 1413135132 1588442339 1012558402) + (word 1898022049 0 0 0 0 0 0 0) * (word 1686261872 655620300 1446910090 442880359 1111879742 1365444832 1501717790 1211731949) = (word 1873074730 1848839075 1492746644 1722848734 1272704405 1625656751 2077053539 1093065996) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (3200562215070432617) 1873074730 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1244381786472525403) 1848839075 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2746267254667614859) 1492746644 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (840596687526021479) 1722848734 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2110372268256842954) 1272704405 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2591644399242235900) 1625656751 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2850293478383994049) 2077053539 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2299893957692301903) 1093065996 2147483647).mpr (by norm_num)
theorem First04FoldEvalProduct1 : (word 0 0 0 0 0 0 0 0) + (word 1898022049 0 0 0 0 0 0 0) * (word 1686261872 655620300 1446910090 442880359 1111879742 1365444832 1501717790 1211731949) = (word 246657841 548308372 565706195 647862846 1315776456 212521619 488611200 80507594) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (3200562213444015728) 246657841 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1244381785171994700) 548308372 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2746267253740574410) 565706195 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (840596686451035591) 647862846 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2110372266152431358) 1315776456 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2591644397829100768) 212521619 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2850293476795551710) 488611200 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2299893956679743501) 80507594 2147483647).mpr (by norm_num)
theorem First04FoldEvaluation1 : (word 1626416889 1300530703 927040449 1074985888 2104411596 1413135132 1588442339 1012558402) - (word 246657841 548308372 565706195 647862846 1315776456 212521619 488611200 80507594) = (word 1379759048 752222331 361334254 427123042 788635140 1200613513 1099831139 932050808) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1379759048) 1379759048 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (752222331) 752222331 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (361334254) 361334254 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (427123042) 427123042 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (788635140) 788635140 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1200613513) 1200613513 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1099831139) 1099831139 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (932050808) 932050808 2147483647).mpr (by norm_num)
theorem First04FoldEvaluation2 : (word 141624167 729978073 236645240 155842055 1565894625 266552362 1830815739 180617591) + (word 249461598 0 0 0 0 0 0 0) * (word 553016873 1837239277 2130941367 1654634379 1540598352 1788574862 859993689 1872247896) = (word 1804043985 926704965 1338899116 1293813812 1676501886 1029277785 864460104 1525616631) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (137956473001167221) 1804043985 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (458320646678762719) 926704965 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (531588038892769706) 1338899116 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (412767736446919697) 1293813812 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (384320128331981121) 1676501886 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (446180743483701838) 1029277785 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (214535401758670761) 864460104 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (467053952168915399) 1525616631 2147483647).mpr (by norm_num)
theorem First04FoldEvalProduct3 : (word 0 0 0 0 0 0 0 0) + (word 249461598 0 0 0 0 0 0 0) * (word 553016873 1837239277 2130941367 1654634379 1540598352 1788574862 859993689 1872247896) = (word 1662419818 196726892 1102253876 1137971757 110607261 762725423 1181128012 1344999040) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (137956472859543054) 1662419818 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (458320645948784646) 196726892 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (531588038656124466) 1102253876 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (412767736291077642) 1137971757 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (384320126766086496) 110607261 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (446180743217149476) 762725423 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (214535399927855022) 1181128012 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (467053951988297808) 1344999040 2147483647).mpr (by norm_num)
theorem First04FoldEvaluation3 : (word 141624167 729978073 236645240 155842055 1565894625 266552362 1830815739 180617591) - (word 1662419818 196726892 1102253876 1137971757 110607261 762725423 1181128012 1344999040) = (word 626687996 533251181 1281875011 1165353945 1455287364 1651310586 649687727 983102198) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-1520795651) 626687996 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (533251181) 533251181 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-865608636) 1281875011 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-982129702) 1165353945 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1455287364) 1455287364 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-496173061) 1651310586 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (649687727) 649687727 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1164381449) 983102198 2147483647).mpr (by norm_num)
theorem First04FoldNegY : -(word 1898022049 0 0 0 0 0 0 0) = (word 249461598 0 0 0 0 0 0 0) := by
  ext <;> norm_num [word]
  exact (ZMod.intCast_eq_intCast_iff' (-1898022049) 249461598 2147483647).mpr (by norm_num)
theorem First04FoldEvaluation : FirstFold.fibreEvaluate ⟨208154,by omega⟩ First04FoldCoefficients = First04FoldFibre := by
  unfold FirstFold.fibreEvaluate
  rw [FirstGeometry04X,FirstGeometry04Y,First04FoldNegY]
  unfold First04FoldCoefficients
  rw [radix4_evaluate_normalized,First04FoldPlus0,First04FoldPlus1]
  have p0 : (word 1114215060 0 0 0 0 0 0 0) * (word 1616623801 1404786322 1155916533 1876007454 551726681 355990744 304107251 465859411) = (word 742396361 285276315 1418939428 1533313740 1343000309 573291385 2026296947 1489712229) := by simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using First04FoldProduct0
  have p1 : (word 1114215060 0 0 0 0 0 0 0) * (word 793567574 9847907 1105649228 922114142 111390169 553413983 711838340 341557862) = (word 1640364323 482932335 731726185 1541606637 1933124342 1935918632 1394603874 743483850) := by simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using First04FoldProduct1
  rw [p0,p1,First04FoldMinus0,First04FoldMinus1]
  have ep1 : (word 1898022049 0 0 0 0 0 0 0) * (word 1686261872 655620300 1446910090 442880359 1111879742 1365444832 1501717790 1211731949) = (word 246657841 548308372 565706195 647862846 1315776456 212521619 488611200 80507594) := by simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using First04FoldEvalProduct1
  have ep3 : (word 249461598 0 0 0 0 0 0 0) * (word 553016873 1837239277 2130941367 1654634379 1540598352 1788574862 859993689 1872247896) = (word 1662419818 196726892 1102253876 1137971757 110607261 762725423 1181128012 1344999040) := by simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using First04FoldEvalProduct3
  rw [First04FoldEvaluation0,First04FoldEvaluation2,ep1,ep3,First04FoldEvaluation1,First04FoldEvaluation3]
  rfl
theorem First04FoldHornerCell3 : (word 793567574 9847907 1105649228 922114142 111390169 553413983 711838340 341557862) + (word 1361318910 364259840 1651809092 932083656 895105837 2013534656 171579535 1818913953) * (word 0 0 0 0 0 0 0 0) = (word 793567574 9847907 1105649228 922114142 111390169 553413983 711838340 341557862) := by
  exact horner_zero_cell _ _
theorem First04FoldHornerCell2 : (word 1616623801 1404786322 1155916533 1876007454 551726681 355990744 304107251 465859411) + (word 1361318910 364259840 1651809092 932083656 895105837 2013534656 171579535 1818913953) * (word 793567574 9847907 1105649228 922114142 111390169 553413983 711838340 341557862) = (word 1019222276 51031071 1814284650 1766525566 874812225 1587442676 367374669 633429771) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-3656076307256961771) 1019222276 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9411875482117293656) 51031071 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-895349096704008208) 1814284650 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5341251898014640611) 1766525566 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4016586982214851477) 874812225 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8564515635259238595) 1587442676 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-235997897555800326) 367374669 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6238996122566042420) 633429771 2147483647).mpr (by norm_num)
theorem First04FoldHornerCell1 : (word 45897549 172687965 715183905 1048757369 1326239047 1577009847 107113916 468248099) + (word 1361318910 364259840 1651809092 932083656 895105837 2013534656 171579535 1818913953) * (word 1019222276 51031071 1814284650 1766525566 874812225 1587442676 367374669 633429771) = (word 1586414412 177336973 874634460 1531997738 1560497858 1143553195 6484254 778334801) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-11077645366835402023) 1586414412 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13665752658785660739) 177336973 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1906127280434203088) 874634460 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7747056365562644665) 1531997738 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-9340521694201924415) 1560497858 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11675864236933200726) 1143553195 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1616152639609870939) 6484254 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11530656056692323616) 778334801 2147483647).mpr (by norm_num)
theorem First04FoldHornerCell0 : (word 884020528 1015254388 1655584668 1689155795 761411287 839843747 1709629039 1670329820) + (word 1361318910 364259840 1651809092 932083656 895105837 2013534656 171579535 1818913953) * (word 1586414412 177336973 874634460 1531997738 1560497858 1143553195 6484254 778334801) = (word 1506057721 1646339187 1117887330 182795958 1661369238 1891049458 240452117 363337669) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-11708943556985902530) 1506057721 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11642723417244474859) 1646339187 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-792564764061393333) 1117887330 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7217516910094693357) 182795958 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-7077259421210546307) 1661369238 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8417835263305371340) 1891049458 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1115136239150266602) 240452117 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10453755569947914535) 363337669 2147483647).mpr (by norm_num)
def First04FoldTail4 : List WideExact := []
theorem First04FoldHorner4 : horner Opening0Point First04FoldTail4 = (word 0 0 0 0 0 0 0 0) := by rfl
def First04FoldTail3 : List WideExact := (word 793567574 9847907 1105649228 922114142 111390169 553413983 711838340 341557862) :: First04FoldTail4
theorem First04FoldHorner3 : horner Opening0Point First04FoldTail3 = (word 793567574 9847907 1105649228 922114142 111390169 553413983 711838340 341557862) := by
  rw [First04FoldTail3]
  exact horner_step _ _ _ _ _ First04FoldHorner4 First04FoldHornerCell3
def First04FoldTail2 : List WideExact := (word 1616623801 1404786322 1155916533 1876007454 551726681 355990744 304107251 465859411) :: First04FoldTail3
theorem First04FoldHorner2 : horner Opening0Point First04FoldTail2 = (word 1019222276 51031071 1814284650 1766525566 874812225 1587442676 367374669 633429771) := by
  rw [First04FoldTail2]
  exact horner_step _ _ _ _ _ First04FoldHorner3 First04FoldHornerCell2
def First04FoldTail1 : List WideExact := (word 45897549 172687965 715183905 1048757369 1326239047 1577009847 107113916 468248099) :: First04FoldTail2
theorem First04FoldHorner1 : horner Opening0Point First04FoldTail1 = (word 1586414412 177336973 874634460 1531997738 1560497858 1143553195 6484254 778334801) := by
  rw [First04FoldTail1]
  exact horner_step _ _ _ _ _ First04FoldHorner2 First04FoldHornerCell1
def First04FoldTail0 : List WideExact := (word 884020528 1015254388 1655584668 1689155795 761411287 839843747 1709629039 1670329820) :: First04FoldTail1
theorem First04FoldHorner0 : horner Opening0Point First04FoldTail0 = (word 1506057721 1646339187 1117887330 182795958 1661369238 1891049458 240452117 363337669) := by
  rw [First04FoldTail0]
  exact horner_step _ _ _ _ _ First04FoldHorner1 First04FoldHornerCell0
theorem First04FoldSpine : List.ofFn First04FoldCoefficients = First04FoldTail0 := by rfl
attribute [local irreducible] word Opening0Point PinnedGamma
theorem First04FoldActual : FirstFold.foldWord Opening0Point
    (TwoFoldExtraction.batchedWord (LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
      (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2) PinnedGamma)
    (pinnedQueries ⟨4,by omega⟩) = (words pinnedParsed pinnedQueries).final (pinnedQueries ⟨4,by omega⟩) := by
  have hc := first_channels _ (⟨208154,by omega⟩ : Fin 262144) First04FoldCoefficients (First04FoldWords.trans First04FoldEvaluation.symm)
  change FirstFold.foldWord Opening0Point _ (⟨208154,by omega⟩ : Fin 262144) = _
  rw [first_curve_horner _ _ _ _ hc,First04FoldSpine,First04FoldHorner0]
  have hv := congrFun Second04Fibre (2 : Fin 4)
  exact hv.symm
#print axioms First04FoldWords
#print axioms First04FoldEvaluation
#print axioms First04FoldActual
end AspisRefine.PinnedArithmetic
