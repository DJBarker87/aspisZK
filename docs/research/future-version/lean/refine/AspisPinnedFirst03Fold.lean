import AspisPinnedFirst03Slot0
import AspisPinnedFirst03Slot1
import AspisPinnedFirst03Slot2
import AspisPinnedFirst03Slot3
import AspisPinnedFirstGeometry03
import AspisPinnedSecondValue03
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
def First03FoldCoefficients : Fin 4 → WideExact := ![(word 832321322 245529369 122510449 1287562340 821210911 577085929 1844041411 755666966),(word 713584774 672049958 250081599 19341075 1096725284 240851832 404945113 1493513271),(word 1818942437 284641762 998889694 1036095638 173676818 939053611 1963753447 1395912298),(word 168628189 2144833002 1130537379 1098319585 25316440 2027442538 2145123313 290774151)]
def First03FoldFibre : Fin 4 → WideExact := ![(word 291912765 234261297 853174559 220170837 1572266338 1015048737 1881610197 2039206268),(word 544075656 429351259 142619977 1043920646 1465713009 1777566297 30410999 666367243),(word 521327762 897117223 1505279190 357834764 1354085249 1237662063 1496039735 2047939649),(word 1971969105 1568871344 136451717 1380839466 1040262695 425550266 1820621066 416638351)]
theorem First03FoldWords : FirstFold.fibre
    (TwoFoldExtraction.batchedWord (LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
      (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2) PinnedGamma)
    ⟨39570,by omega⟩ = First03FoldFibre := by
  funext t
  fin_cases t
  · exact First03Slot0Actual
  · exact First03Slot1Actual
  · exact First03Slot2Actual
  · exact First03Slot3Actual
theorem First03FoldPlus0 : (word 832321322 245529369 122510449 1287562340 821210911 577085929 1844041411 755666966) + (word 1418726478 0 0 0 0 0 0 0) * (word 1818942437 284641762 998889694 1036095638 173676818 939053611 1963753447 1395912298) = (word 1491736034 331806278 497897268 1705787565 445247850 1396307517 956010598 279044932) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (2580581798162068208) 1491736034 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (403828804739503605) 331806278 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1417151257601628181) 497897268 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1469936316658465304) 1705787565 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (246399901132597915) 445247850 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1332260222764297987) 1396307517 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2786029013366711077) 956010598 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1980417738894093410) 279044932 2147483647).mpr (by norm_num)
theorem First03FoldProduct0 : (word 0 0 0 0 0 0 0 0) + (word 1418726478 0 0 0 0 0 0 0) * (word 1818942437 284641762 998889694 1036095638 173676818 939053611 1963753447 1395912298) = (word 659414712 86276909 375386819 418225225 1771520586 819221588 1259452834 1670861613) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (2580581797329746886) 659414712 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (403828804493974236) 86276909 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1417151257479117732) 375386819 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1469936315370902964) 418225225 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (246399900311387004) 1771520586 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1332260222187212058) 819221588 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2786029011522669666) 1259452834 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1980417738138426444) 1670861613 2147483647).mpr (by norm_num)
theorem First03FoldMinus0 : (word 832321322 245529369 122510449 1287562340 821210911 577085929 1844041411 755666966) - (word 659414712 86276909 375386819 418225225 1771520586 819221588 1259452834 1670861613) = (word 172906610 159252460 1894607277 869337115 1197173972 1905347988 584588577 1232289000) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (172906610) 172906610 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (159252460) 159252460 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-252876370) 1894607277 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (869337115) 869337115 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-950309675) 1197173972 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-242135659) 1905347988 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (584588577) 584588577 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-915194647) 1232289000 2147483647).mpr (by norm_num)
theorem First03FoldPlus1 : (word 713584774 672049958 250081599 19341075 1096725284 240851832 404945113 1493513271) + (word 1418726478 0 0 0 0 0 0 0) * (word 168628189 2144833002 1130537379 1098319585 25316440 2027442538 2145123313 290774151) = (word 1312130030 645411934 1253925996 1703775319 623200969 1737152043 2097236323 2124016436) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (239237277385073116) 1312130030 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3042931371497676914) 645411934 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1603923314206102761) 1253925996 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1558215076564812705) 1703775319 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (35917104853423604) 623200969 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2876386411524972996) 1737152043 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3043343243133126727) 2097236323 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (412528988635183449) 2124016436 2147483647).mpr (by norm_num)
theorem First03FoldProduct1 : (word 0 0 0 0 0 0 0 0) + (word 1418726478 0 0 0 0 0 0 0) * (word 168628189 2144833002 1130537379 1098319585 25316440 2027442538 2145123313 290774151) = (word 598545256 2120845623 1003844397 1684434244 1673959332 1496300211 1692291210 630503165) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (239237276671488342) 598545256 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3042931370825626956) 2120845623 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1603923313956021162) 1003844397 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1558215076545471630) 1684434244 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (35917103756698320) 1673959332 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2876386411284121164) 1496300211 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3043343242728181614) 1692291210 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (412528987141670178) 630503165 2147483647).mpr (by norm_num)
theorem First03FoldMinus1 : (word 713584774 672049958 250081599 19341075 1096725284 240851832 404945113 1493513271) - (word 598545256 2120845623 1003844397 1684434244 1673959332 1496300211 1692291210 630503165) = (word 115039518 698687982 1393720849 482390478 1570249599 892035268 860137550 863010106) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (115039518) 115039518 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1448795665) 698687982 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-753762798) 1393720849 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1665093169) 482390478 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-577234048) 1570249599 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1255448379) 892035268 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1287346097) 860137550 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (863010106) 863010106 2147483647).mpr (by norm_num)
theorem First03FoldEvaluation0 : (word 1491736034 331806278 497897268 1705787565 445247850 1396307517 956010598 279044932) + (word 120735976 0 0 0 0 0 0 0) * (word 1312130030 645411934 1253925996 1703775319 623200969 1737152043 2097236323 2124016436) = (word 291912765 234261297 853174559 220170837 1572266338 1015048737 1881610197 2039206268) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (158421301302695314) 291912765 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (77924440105343862) 234261297 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (151393979456729364) 853174559 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (205706977729963909) 220170837 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (75242777681608594) 1572266338 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (209736748768306485) 1015048737 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (253211875316066846) 1881610197 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (256445197719546468) 2039206268 2147483647).mpr (by norm_num)
theorem First03FoldEvalProduct1 : (word 0 0 0 0 0 0 0 0) + (word 120735976 0 0 0 0 0 0 0) * (word 1312130030 645411934 1253925996 1703775319 623200969 1737152043 2097236323 2124016436) = (word 947660378 2049938666 355277291 661866919 1127018488 1766224867 925599599 1760161336) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (158421299810959280) 947660378 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (77924439773537584) 2049938666 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (151393978958832096) 355277291 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (205706976024176344) 661866919 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (75242777236360744) 1127018488 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (209736747371998968) 1766224867 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (253211874360056248) 925599599 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (256445197440501536) 1760161336 2147483647).mpr (by norm_num)
theorem First03FoldEvaluation1 : (word 1491736034 331806278 497897268 1705787565 445247850 1396307517 956010598 279044932) - (word 947660378 2049938666 355277291 661866919 1127018488 1766224867 925599599 1760161336) = (word 544075656 429351259 142619977 1043920646 1465713009 1777566297 30410999 666367243) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (544075656) 544075656 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1718132388) 429351259 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (142619977) 142619977 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1043920646) 1043920646 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-681770638) 1465713009 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-369917350) 1777566297 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (30410999) 30410999 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1481116404) 666367243 2147483647).mpr (by norm_num)
theorem First03FoldEvaluation2 : (word 172906610 159252460 1894607277 869337115 1197173972 1905347988 584588577 1232289000) + (word 2026747671 0 0 0 0 0 0 0) * (word 115039518 698687982 1393720849 482390478 1570249599 892035268 860137550 863010106) = (word 521327762 897117223 1505279190 357834764 1354085249 1237662063 1496039735 2047939649) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (233156075352369188) 521327762 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1416064240433442382) 897117223 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2824720486629499956) 1505279190 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (977683778668413853) 357834764 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3182499718859107901) 1354085249 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1807930403774208816) 1237662063 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1743281776786734627) 1496039735 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1749103723617252126) 2047939649 2147483647).mpr (by norm_num)
theorem First03FoldEvalProduct3 : (word 0 0 0 0 0 0 0 0) + (word 2026747671 0 0 0 0 0 0 0) * (word 115039518 698687982 1393720849 482390478 1570249599 892035268 860137550 863010106) = (word 348421152 737864763 1758155560 1635981296 156911277 1479797722 911451158 815650649) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (233156075179462578) 348421152 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1416064240274189922) 737864763 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2824720484734892679) 1758155560 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (977683777799076738) 1635981296 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3182499717661933929) 156911277 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1807930401868860828) 1479797722 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1743281776202146050) 911451158 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1749103722384963126) 815650649 2147483647).mpr (by norm_num)
theorem First03FoldEvaluation3 : (word 172906610 159252460 1894607277 869337115 1197173972 1905347988 584588577 1232289000) - (word 348421152 737864763 1758155560 1635981296 156911277 1479797722 911451158 815650649) = (word 1971969105 1568871344 136451717 1380839466 1040262695 425550266 1820621066 416638351) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-175514542) 1971969105 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-578612303) 1568871344 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (136451717) 136451717 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-766644181) 1380839466 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1040262695) 1040262695 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (425550266) 425550266 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-326862581) 1820621066 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (416638351) 416638351 2147483647).mpr (by norm_num)
theorem First03FoldNegY : -(word 120735976 0 0 0 0 0 0 0) = (word 2026747671 0 0 0 0 0 0 0) := by
  ext <;> norm_num [word]
  exact (ZMod.intCast_eq_intCast_iff' (-120735976) 2026747671 2147483647).mpr (by norm_num)
theorem First03FoldEvaluation : FirstFold.fibreEvaluate ⟨39570,by omega⟩ First03FoldCoefficients = First03FoldFibre := by
  unfold FirstFold.fibreEvaluate
  rw [FirstGeometry03X,FirstGeometry03Y,First03FoldNegY]
  unfold First03FoldCoefficients
  rw [radix4_evaluate_normalized,First03FoldPlus0,First03FoldPlus1]
  have p0 : (word 1418726478 0 0 0 0 0 0 0) * (word 1818942437 284641762 998889694 1036095638 173676818 939053611 1963753447 1395912298) = (word 659414712 86276909 375386819 418225225 1771520586 819221588 1259452834 1670861613) := by simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using First03FoldProduct0
  have p1 : (word 1418726478 0 0 0 0 0 0 0) * (word 168628189 2144833002 1130537379 1098319585 25316440 2027442538 2145123313 290774151) = (word 598545256 2120845623 1003844397 1684434244 1673959332 1496300211 1692291210 630503165) := by simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using First03FoldProduct1
  rw [p0,p1,First03FoldMinus0,First03FoldMinus1]
  have ep1 : (word 120735976 0 0 0 0 0 0 0) * (word 1312130030 645411934 1253925996 1703775319 623200969 1737152043 2097236323 2124016436) = (word 947660378 2049938666 355277291 661866919 1127018488 1766224867 925599599 1760161336) := by simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using First03FoldEvalProduct1
  have ep3 : (word 2026747671 0 0 0 0 0 0 0) * (word 115039518 698687982 1393720849 482390478 1570249599 892035268 860137550 863010106) = (word 348421152 737864763 1758155560 1635981296 156911277 1479797722 911451158 815650649) := by simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using First03FoldEvalProduct3
  rw [First03FoldEvaluation0,First03FoldEvaluation2,ep1,ep3,First03FoldEvaluation1,First03FoldEvaluation3]
  rfl
theorem First03FoldHornerCell3 : (word 168628189 2144833002 1130537379 1098319585 25316440 2027442538 2145123313 290774151) + (word 1361318910 364259840 1651809092 932083656 895105837 2013534656 171579535 1818913953) * (word 0 0 0 0 0 0 0 0) = (word 168628189 2144833002 1130537379 1098319585 25316440 2027442538 2145123313 290774151) := by
  exact horner_zero_cell _ _
theorem First03FoldHornerCell2 : (word 1818942437 284641762 998889694 1036095638 173676818 939053611 1963753447 1395912298) + (word 1361318910 364259840 1651809092 932083656 895105837 2013534656 171579535 1818913953) * (word 168628189 2144833002 1130537379 1098319585 25316440 2027442538 2145123313 290774151) = (word 1256791266 887486961 1609680635 263040171 895298093 1846551756 1624556356 316053683) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-11403289282737448124) 1256791266 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17159040290613602679) 887486961 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-8914692351425742358) 1609680635 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15215291335010322162) 263040171 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-6659271557804580203) 895298093 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15946219775608713213) 1846551756 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4105536009674401339) 1624556356 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8483981763114977220) 316053683 2147483647).mpr (by norm_num)
theorem First03FoldHornerCell1 : (word 713584774 672049958 250081599 19341075 1096725284 240851832 404945113 1493513271) + (word 1361318910 364259840 1651809092 932083656 895105837 2013534656 171579535 1818913953) * (word 1256791266 887486961 1609680635 263040171 895298093 1846551756 1624556356 316053683) = (word 112196369 52281849 1446496690 2064645007 88549567 19202796 1607033001 109580378) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-5993792857003233084) 112196369 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16560625666391240539) 52281849 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3173892766957590781) 1446496690 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12759569496418142680) 2064645007 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-751930019392654980) 88549567 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18370035101011939255) 19202796 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1366705718938982769) 1607033001 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10821520500101777721) 109580378 2147483647).mpr (by norm_num)
theorem First03FoldHornerCell0 : (word 832321322 245529369 122510449 1287562340 821210911 577085929 1844041411 755666966) + (word 1361318910 364259840 1651809092 932083656 895105837 2013534656 171579535 1818913953) * (word 112196369 52281849 1446496690 2064645007 88549567 19202796 1607033001 109580378) = (word 1257314670 664375803 2048986201 98174361 860718314 802807845 330079260 1472621434) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4797225365865533557) 1257314670 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18288874897851239507) 664375803 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1394755403650735705) 2048986201 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9684092830687979353) 98174361 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-6465190676689619391) 860718314 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8704654311981815343) 802807845 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-662175175620581955) 330079260 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5822499431075484341) 1472621434 2147483647).mpr (by norm_num)
def First03FoldTail4 : List WideExact := []
theorem First03FoldHorner4 : horner Opening0Point First03FoldTail4 = (word 0 0 0 0 0 0 0 0) := by rfl
def First03FoldTail3 : List WideExact := (word 168628189 2144833002 1130537379 1098319585 25316440 2027442538 2145123313 290774151) :: First03FoldTail4
theorem First03FoldHorner3 : horner Opening0Point First03FoldTail3 = (word 168628189 2144833002 1130537379 1098319585 25316440 2027442538 2145123313 290774151) := by
  rw [First03FoldTail3]
  exact horner_step _ _ _ _ _ First03FoldHorner4 First03FoldHornerCell3
def First03FoldTail2 : List WideExact := (word 1818942437 284641762 998889694 1036095638 173676818 939053611 1963753447 1395912298) :: First03FoldTail3
theorem First03FoldHorner2 : horner Opening0Point First03FoldTail2 = (word 1256791266 887486961 1609680635 263040171 895298093 1846551756 1624556356 316053683) := by
  rw [First03FoldTail2]
  exact horner_step _ _ _ _ _ First03FoldHorner3 First03FoldHornerCell2
def First03FoldTail1 : List WideExact := (word 713584774 672049958 250081599 19341075 1096725284 240851832 404945113 1493513271) :: First03FoldTail2
theorem First03FoldHorner1 : horner Opening0Point First03FoldTail1 = (word 112196369 52281849 1446496690 2064645007 88549567 19202796 1607033001 109580378) := by
  rw [First03FoldTail1]
  exact horner_step _ _ _ _ _ First03FoldHorner2 First03FoldHornerCell1
def First03FoldTail0 : List WideExact := (word 832321322 245529369 122510449 1287562340 821210911 577085929 1844041411 755666966) :: First03FoldTail1
theorem First03FoldHorner0 : horner Opening0Point First03FoldTail0 = (word 1257314670 664375803 2048986201 98174361 860718314 802807845 330079260 1472621434) := by
  rw [First03FoldTail0]
  exact horner_step _ _ _ _ _ First03FoldHorner1 First03FoldHornerCell0
theorem First03FoldSpine : List.ofFn First03FoldCoefficients = First03FoldTail0 := by rfl
attribute [local irreducible] word Opening0Point PinnedGamma
theorem First03FoldActual : FirstFold.foldWord Opening0Point
    (TwoFoldExtraction.batchedWord (LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
      (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2) PinnedGamma)
    (pinnedQueries ⟨3,by omega⟩) = (words pinnedParsed pinnedQueries).final (pinnedQueries ⟨3,by omega⟩) := by
  have hc := first_channels _ (⟨39570,by omega⟩ : Fin 262144) First03FoldCoefficients (First03FoldWords.trans First03FoldEvaluation.symm)
  change FirstFold.foldWord Opening0Point _ (⟨39570,by omega⟩ : Fin 262144) = _
  rw [first_curve_horner _ _ _ _ hc,First03FoldSpine,First03FoldHorner0]
  have hv := congrFun Second03Fibre (2 : Fin 4)
  exact hv.symm
#print axioms First03FoldWords
#print axioms First03FoldEvaluation
#print axioms First03FoldActual
end AspisRefine.PinnedArithmetic
