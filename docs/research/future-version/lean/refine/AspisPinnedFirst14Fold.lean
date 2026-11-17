import AspisPinnedFirst14Slot0
import AspisPinnedFirst14Slot1
import AspisPinnedFirst14Slot2
import AspisPinnedFirst14Slot3
import AspisPinnedFirstGeometry14
import AspisPinnedSecondValue14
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
def First14FoldCoefficients : Fin 4 → WideExact := ![(word 2139417096 170576409 1416296238 1812976179 116824100 1590026041 507120126 1382993795),(word 1765883277 1827757239 1416054259 1675916392 834621731 1932042750 1771932351 1600519554),(word 754895414 1789753034 1273365458 482856121 1422557899 282836646 2039220223 1379059230),(word 275160203 755571160 1737995694 1995073265 1895731358 1440493847 821607897 193012064)]
def First14FoldFibre : Fin 4 → WideExact := ![(word 461007646 1957470566 1999040853 1273329060 89834561 1820537761 798973150 781932681),(word 81332240 1084912082 463258688 835010436 1573874168 2097599132 25216868 974029591),(word 1054406070 168754152 81150227 875964584 421086556 1718923328 221648315 644039596),(word 518471487 1766136130 974251537 2120116989 529984762 723043943 982642171 984489665)]
theorem First14FoldWords : FirstFold.fibre
    (TwoFoldExtraction.batchedWord (LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
      (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2) PinnedGamma)
    ⟨214913,by omega⟩ = First14FoldFibre := by
  funext t
  fin_cases t
  · exact First14Slot0Actual
  · exact First14Slot1Actual
  · exact First14Slot2Actual
  · exact First14Slot3Actual
theorem First14FoldPlus0 : (word 2139417096 170576409 1416296238 1812976179 116824100 1590026041 507120126 1382993795) + (word 1528420409 0 0 0 0 0 0 0) * (word 754895414 1789753034 1273365458 482856121 1422557899 282836646 2039220223 1379059230) = (word 271169943 1521191324 157407947 1054169748 1905596188 885326623 412095009 877981136) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1153797559557521422) 271169943 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2735495064405847315) 1521191324 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1946237755539128560) 157407947 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (738007151759949668) 1054169748 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2174266525932584791) 1905596188 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (432293303749534255) 885326623 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3116785807785851333) 412095009 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2107782273734818865) 877981136 2147483647).mpr (by norm_num)
theorem First14FoldProduct0 : (word 0 0 0 0 0 0 0 0) + (word 1528420409 0 0 0 0 0 0 0) * (word 754895414 1789753034 1273365458 482856121 1422557899 282836646 2039220223 1379059230) = (word 279236494 1350614915 888595356 1388677216 1788772088 1442784229 2052458530 1642470988) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1153797557418104326) 279236494 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2735495064235270906) 1350614915 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1946237754122832322) 888595356 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (738007149946973489) 1388677216 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2174266525815760691) 1788772088 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (432293302159508214) 1442784229 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3116785807278731207) 2052458530 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2107782272351825070) 1642470988 2147483647).mpr (by norm_num)
theorem First14FoldMinus0 : (word 2139417096 170576409 1416296238 1812976179 116824100 1590026041 507120126 1382993795) - (word 279236494 1350614915 888595356 1388677216 1788772088 1442784229 2052458530 1642470988) = (word 1860180602 967445141 527700882 424298963 475535659 147241812 602145243 1888006454) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1860180602) 1860180602 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1180038506) 967445141 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (527700882) 527700882 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (424298963) 424298963 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1671947988) 475535659 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (147241812) 147241812 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1545338404) 602145243 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-259477193) 1888006454 2147483647).mpr (by norm_num)
theorem First14FoldPlus1 : (word 1765883277 1827757239 1416054259 1675916392 834621731 1932042750 1771932351 1600519554) + (word 1528420409 0 0 0 0 0 0 0) * (word 275160203 755571160 1737995694 1995073265 1895731358 1440493847 821607897 193012064) = (word 1651417994 267120138 1211256699 840720362 1045209018 267770128 20619864 1306496068) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (420560471775666304) 1651417994 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1154830383223561679) 267120138 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2656388090879773105) 1211256699 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3049310697352181777) 840720362 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2897474498383107153) 1045209018 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2201680196725766173) 267770128 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1255762279742302224) 20619864 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (295003579401333730) 1306496068 2147483647).mpr (by norm_num)
theorem First14FoldProduct1 : (word 0 0 0 0 0 0 0 0) + (word 1528420409 0 0 0 0 0 0 0) * (word 275160203 755571160 1737995694 1995073265 1895731358 1440493847 821607897 193012064) = (word 2033018364 586846546 1942686087 1312287617 210587287 483211025 396171160 1853460161) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (420560470009783027) 2033018364 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1154830381395804440) 586846546 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2656388089463718846) 1942686087 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3049310695676265385) 1312287617 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2897474497548485422) 210587287 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2201680194793723423) 483211025 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1255762277970369873) 396171160 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (295003577800814176) 1853460161 2147483647).mpr (by norm_num)
theorem First14FoldMinus1 : (word 1765883277 1827757239 1416054259 1675916392 834621731 1932042750 1771932351 1600519554) - (word 2033018364 586846546 1942686087 1312287617 210587287 483211025 396171160 1853460161) = (word 1880348560 1240910693 1620851819 363628775 624034444 1448831725 1375761191 1894543040) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-267135087) 1880348560 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1240910693) 1240910693 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-526631828) 1620851819 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (363628775) 363628775 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (624034444) 624034444 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1448831725) 1448831725 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1375761191) 1375761191 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-252940607) 1894543040 2147483647).mpr (by norm_num)
theorem First14FoldEvaluation0 : (word 271169943 1521191324 157407947 1054169748 1905596188 885326623 412095009 877981136) + (word 166555554 0 0 0 0 0 0 0) * (word 1651417994 267120138 1211256699 840720362 1045209018 267770128 20619864 1306496068) = (word 461007646 1957470566 1999040853 1273329060 89834561 1820537761 798973150 781932681) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (275052839147408619) 461007646 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (44490344090337776) 1957470566 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (201741530695564193) 1999040853 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (140026646706160296) 1273329060 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (174085368944382160) 89834561 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (44598602899017535) 1820537761 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3434353284019665) 798973150 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (217604177282542808) 781932681 2147483647).mpr (by norm_num)
theorem First14FoldEvalProduct1 : (word 0 0 0 0 0 0 0 0) + (word 166555554 0 0 0 0 0 0 0) * (word 1651417994 267120138 1211256699 840720362 1045209018 267770128 20619864 1306496068) = (word 189837703 436279242 1841632906 219159312 331722020 935211138 386878141 2051435192) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (275052838876238676) 189837703 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (44490342569146452) 436279242 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (201741530538156246) 1841632906 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (140026645651990548) 219159312 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (174085367038785972) 331722020 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (44598602013690912) 935211138 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3434352871924656) 386878141 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (217604176404561672) 2051435192 2147483647).mpr (by norm_num)
theorem First14FoldEvaluation1 : (word 271169943 1521191324 157407947 1054169748 1905596188 885326623 412095009 877981136) - (word 189837703 436279242 1841632906 219159312 331722020 935211138 386878141 2051435192) = (word 81332240 1084912082 463258688 835010436 1573874168 2097599132 25216868 974029591) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (81332240) 81332240 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1084912082) 1084912082 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1684224959) 463258688 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (835010436) 835010436 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1573874168) 1573874168 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-49884515) 2097599132 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (25216868) 25216868 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1173454056) 974029591 2147483647).mpr (by norm_num)
theorem First14FoldEvaluation2 : (word 1860180602 967445141 527700882 424298963 475535659 147241812 602145243 1888006454) + (word 1980928093 0 0 0 0 0 0 0) * (word 1880348560 1240910693 1620851819 363628775 624034444 1448831725 1375761191 1894543040) = (word 1054406070 168754152 81150227 875964584 421086556 1718923328 221648315 644039596) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (3724835288996276682) 1054406070 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2458154853635243590) 168754152 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3210790903374952049) 81150227 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (720322456244975038) 875964584 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1236167361594770951) 421086556 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2870031466229392237) 1718923328 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2725283993113184006) 221648315 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3752953533221629174) 644039596 2147483647).mpr (by norm_num)
theorem First14FoldEvalProduct3 : (word 0 0 0 0 0 0 0 0) + (word 1980928093 0 0 0 0 0 0 0) * (word 1880348560 1240910693 1620851819 363628775 624034444 1448831725 1375761191 1894543040) = (word 1341709115 1348792658 1700932992 451665621 2093034544 1571681516 1766986719 903516789) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (3724835287136096080) 1341709115 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2458154852667798449) 1348792658 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3210790902847251167) 1700932992 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (720322455820676075) 451665621 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1236167361119235292) 2093034544 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2870031466082150425) 1571681516 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2725283992511038763) 1766986719 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3752953531333622720) 903516789 2147483647).mpr (by norm_num)
theorem First14FoldEvaluation3 : (word 1860180602 967445141 527700882 424298963 475535659 147241812 602145243 1888006454) - (word 1341709115 1348792658 1700932992 451665621 2093034544 1571681516 1766986719 903516789) = (word 518471487 1766136130 974251537 2120116989 529984762 723043943 982642171 984489665) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (518471487) 518471487 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-381347517) 1766136130 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1173232110) 974251537 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-27366658) 2120116989 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1617498885) 529984762 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1424439704) 723043943 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1164841476) 982642171 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (984489665) 984489665 2147483647).mpr (by norm_num)
theorem First14FoldNegY : -(word 166555554 0 0 0 0 0 0 0) = (word 1980928093 0 0 0 0 0 0 0) := by
  ext <;> norm_num [word]
  exact (ZMod.intCast_eq_intCast_iff' (-166555554) 1980928093 2147483647).mpr (by norm_num)
theorem First14FoldEvaluation : FirstFold.fibreEvaluate ⟨214913,by omega⟩ First14FoldCoefficients = First14FoldFibre := by
  unfold FirstFold.fibreEvaluate
  rw [FirstGeometry14X,FirstGeometry14Y,First14FoldNegY]
  unfold First14FoldCoefficients
  rw [radix4_evaluate_normalized,First14FoldPlus0,First14FoldPlus1]
  have p0 : (word 1528420409 0 0 0 0 0 0 0) * (word 754895414 1789753034 1273365458 482856121 1422557899 282836646 2039220223 1379059230) = (word 279236494 1350614915 888595356 1388677216 1788772088 1442784229 2052458530 1642470988) := by simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using First14FoldProduct0
  have p1 : (word 1528420409 0 0 0 0 0 0 0) * (word 275160203 755571160 1737995694 1995073265 1895731358 1440493847 821607897 193012064) = (word 2033018364 586846546 1942686087 1312287617 210587287 483211025 396171160 1853460161) := by simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using First14FoldProduct1
  rw [p0,p1,First14FoldMinus0,First14FoldMinus1]
  have ep1 : (word 166555554 0 0 0 0 0 0 0) * (word 1651417994 267120138 1211256699 840720362 1045209018 267770128 20619864 1306496068) = (word 189837703 436279242 1841632906 219159312 331722020 935211138 386878141 2051435192) := by simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using First14FoldEvalProduct1
  have ep3 : (word 1980928093 0 0 0 0 0 0 0) * (word 1880348560 1240910693 1620851819 363628775 624034444 1448831725 1375761191 1894543040) = (word 1341709115 1348792658 1700932992 451665621 2093034544 1571681516 1766986719 903516789) := by simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using First14FoldEvalProduct3
  rw [First14FoldEvaluation0,First14FoldEvaluation2,ep1,ep3,First14FoldEvaluation1,First14FoldEvaluation3]
  rfl
theorem First14FoldHornerCell3 : (word 275160203 755571160 1737995694 1995073265 1895731358 1440493847 821607897 193012064) + (word 1361318910 364259840 1651809092 932083656 895105837 2013534656 171579535 1818913953) * (word 0 0 0 0 0 0 0 0) = (word 275160203 755571160 1737995694 1995073265 1895731358 1440493847 821607897 193012064) := by
  exact horner_zero_cell _ _
theorem First14FoldHornerCell2 : (word 754895414 1789753034 1273365458 482856121 1422557899 282836646 2039220223 1379059230) + (word 1361318910 364259840 1651809092 932083656 895105837 2013534656 171579535 1818913953) * (word 275160203 755571160 1737995694 1995073265 1895731358 1440493847 821607897 193012064) = (word 971896893 1950220462 2063729864 1762345207 1362991757 312044496 645864433 1517281956) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-12212143065998919915) 971896893 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21067731361263961232) 1950220462 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1761859604865038147) 2063729864 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12805060615020335971) 1762345207 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-8114147262382991757) 1362991757 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10904854445039666463) 312044496 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-951676788626870800) 645864433 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10623880350898629850) 1517281956 2147483647).mpr (by norm_num)
theorem First14FoldHornerCell1 : (word 1765883277 1827757239 1416054259 1675916392 834621731 1932042750 1771932351 1600519554) + (word 1361318910 364259840 1651809092 932083656 895105837 2013534656 171579535 1818913953) * (word 971896893 1950220462 2063729864 1762345207 1362991757 312044496 645864433 1517281956) = (word 991426863 605776808 1304330006 1311013152 1070081386 1006621294 1604696136 1027261773) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-11502193182111172426) 991426863 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22016286700106959725) 605776808 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4186310880072300999) 1304330006 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10523097377623072383) 1311013152 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-14877172850955595469) 1070081386 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15753806038861499435) 1006621294 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2794718908610288546) 1604696136 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11921919193648492700) 1027261773 2147483647).mpr (by norm_num)
theorem First14FoldHornerCell0 : (word 2139417096 170576409 1416296238 1812976179 116824100 1590026041 507120126 1382993795) + (word 1361318910 364259840 1651809092 932083656 895105837 2013534656 171579535 1818913953) * (word 991426863 605776808 1304330006 1311013152 1070081386 1006621294 1604696136 1027261773) = (word 551791379 302325588 260926797 935086569 144283278 362994600 1644812250 2114065889) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-11215776062267945755) 551791379 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19140932879610060091) 302325588 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4979354659702317397) 260926797 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11837175825238595714) 935086569 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-5967560803057162131) 144283278 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15410877866436852763) 362994600 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (235623550218642205) 1644812250 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10350177064547231608) 2114065889 2147483647).mpr (by norm_num)
def First14FoldTail4 : List WideExact := []
theorem First14FoldHorner4 : horner Opening0Point First14FoldTail4 = (word 0 0 0 0 0 0 0 0) := by rfl
def First14FoldTail3 : List WideExact := (word 275160203 755571160 1737995694 1995073265 1895731358 1440493847 821607897 193012064) :: First14FoldTail4
theorem First14FoldHorner3 : horner Opening0Point First14FoldTail3 = (word 275160203 755571160 1737995694 1995073265 1895731358 1440493847 821607897 193012064) := by
  rw [First14FoldTail3]
  exact horner_step _ _ _ _ _ First14FoldHorner4 First14FoldHornerCell3
def First14FoldTail2 : List WideExact := (word 754895414 1789753034 1273365458 482856121 1422557899 282836646 2039220223 1379059230) :: First14FoldTail3
theorem First14FoldHorner2 : horner Opening0Point First14FoldTail2 = (word 971896893 1950220462 2063729864 1762345207 1362991757 312044496 645864433 1517281956) := by
  rw [First14FoldTail2]
  exact horner_step _ _ _ _ _ First14FoldHorner3 First14FoldHornerCell2
def First14FoldTail1 : List WideExact := (word 1765883277 1827757239 1416054259 1675916392 834621731 1932042750 1771932351 1600519554) :: First14FoldTail2
theorem First14FoldHorner1 : horner Opening0Point First14FoldTail1 = (word 991426863 605776808 1304330006 1311013152 1070081386 1006621294 1604696136 1027261773) := by
  rw [First14FoldTail1]
  exact horner_step _ _ _ _ _ First14FoldHorner2 First14FoldHornerCell1
def First14FoldTail0 : List WideExact := (word 2139417096 170576409 1416296238 1812976179 116824100 1590026041 507120126 1382993795) :: First14FoldTail1
theorem First14FoldHorner0 : horner Opening0Point First14FoldTail0 = (word 551791379 302325588 260926797 935086569 144283278 362994600 1644812250 2114065889) := by
  rw [First14FoldTail0]
  exact horner_step _ _ _ _ _ First14FoldHorner1 First14FoldHornerCell0
theorem First14FoldSpine : List.ofFn First14FoldCoefficients = First14FoldTail0 := by rfl
attribute [local irreducible] word Opening0Point PinnedGamma
theorem First14FoldActual : FirstFold.foldWord Opening0Point
    (TwoFoldExtraction.batchedWord (LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
      (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2) PinnedGamma)
    (pinnedQueries ⟨14,by omega⟩) = (words pinnedParsed pinnedQueries).final (pinnedQueries ⟨14,by omega⟩) := by
  have hc := first_channels _ (⟨214913,by omega⟩ : Fin 262144) First14FoldCoefficients (First14FoldWords.trans First14FoldEvaluation.symm)
  change FirstFold.foldWord Opening0Point _ (⟨214913,by omega⟩ : Fin 262144) = _
  rw [first_curve_horner _ _ _ _ hc,First14FoldSpine,First14FoldHorner0]
  have hv := congrFun Second14Fibre (1 : Fin 4)
  exact hv.symm
#print axioms First14FoldWords
#print axioms First14FoldEvaluation
#print axioms First14FoldActual
end AspisRefine.PinnedArithmetic
