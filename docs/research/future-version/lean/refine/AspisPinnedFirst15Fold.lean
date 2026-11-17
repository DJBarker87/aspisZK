import AspisPinnedFirst15Slot0
import AspisPinnedFirst15Slot1
import AspisPinnedFirst15Slot2
import AspisPinnedFirst15Slot3
import AspisPinnedFirstGeometry15
import AspisPinnedSecondValue15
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
def First15FoldCoefficients : Fin 4 → WideExact := ![(word 2116503068 64220217 305671602 901679572 1905342645 186011346 681290002 864914735),(word 1716721651 595272870 609238719 900440368 1177334615 1072439508 388766260 379078301),(word 1429570143 243732482 2028887630 1267454794 1115575120 1518932352 1254282245 806184712),(word 1846346268 707987112 30728014 647529352 772053393 1690536527 313569674 1207625601)]
def First15FoldFibre : Fin 4 → WideExact := ![(word 1047661522 1003955293 168667887 1515716859 464659675 1761994433 1315635251 1864854350),(word 2100480012 249606432 276004070 637907325 1190695202 152459824 1005421698 321405324),(word 1878378248 1667955675 2054633104 1925503903 1712376015 1838052140 857326234 588406191),(word 1292008843 1630330762 870864994 1675073848 2106156041 1286506281 1694260472 684993075)]
theorem First15FoldWords : FirstFold.fibre
    (TwoFoldExtraction.batchedWord (LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
      (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2) PinnedGamma)
    ⟨175893,by omega⟩ = First15FoldFibre := by
  funext t
  fin_cases t
  · exact First15Slot0Actual
  · exact First15Slot1Actual
  · exact First15Slot2Actual
  · exact First15Slot3Actual
theorem First15FoldPlus0 : (word 2116503068 64220217 305671602 901679572 1905342645 186011346 681290002 864914735) + (word 169566921 0 0 0 0 0 0 0) * (word 1429570143 243732482 2028887630 1267454794 1115575120 1518932352 1254282245 806184712) = (word 1574070767 1700522686 1296077802 1076812092 1901419262 2030968952 86786651 1093129837) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (242407809618542771) 1574070767 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (41328966584648139) 1700522686 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (344032228779758832) 1296077802 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (214918407826948846) 1076812092 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (189164640147948165) 1901419262 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (257560682321939538) 2030968952 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (212684779030907647) 86786651 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (136702260236026487) 1093129837 2147483647).mpr (by norm_num)
theorem First15FoldProduct0 : (word 0 0 0 0 0 0 0 0) + (word 169566921 0 0 0 0 0 0 0) * (word 1429570143 243732482 2028887630 1267454794 1115575120 1518932352 1254282245 806184712) = (word 1605051346 1636302469 990406200 175132520 2143560264 1844957606 1552980296 228215102) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (242407807502039703) 1605051346 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (41328966520427922) 1636302469 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (344032228474087230) 990406200 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (214918406925269274) 175132520 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (189164638242605520) 2143560264 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (257560682135928192) 1844957606 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (212684778349617645) 1552980296 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (136702259371111752) 228215102 2147483647).mpr (by norm_num)
theorem First15FoldMinus0 : (word 2116503068 64220217 305671602 901679572 1905342645 186011346 681290002 864914735) - (word 1605051346 1636302469 990406200 175132520 2143560264 1844957606 1552980296 228215102) = (word 511451722 575401395 1462749049 726547052 1909266028 488537387 1275793353 636699633) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (511451722) 511451722 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1572082252) 575401395 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-684734598) 1462749049 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (726547052) 726547052 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-238217619) 1909266028 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1658946260) 488537387 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-871690294) 1275793353 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (636699633) 636699633 2147483647).mpr (by norm_num)
theorem First15FoldPlus1 : (word 1716721651 595272870 609238719 900440368 1177334615 1072439508 388766260 379078301) + (word 169566921 0 0 0 0 0 0 0) * (word 1846346268 707987112 30728014 647529352 772053393 1690536527 313569674 1207625601) = (word 587007943 354726504 726561984 405349172 176159916 1823460524 115745055 562130294) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (313079253481322479) 587007943 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (120051195284795022) 354726504 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5210455331663613) 726561984 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (109799559376205560) 405349172 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (130914717875947568) 176159916 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (286659074793862875) 1823460524 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (53171044527920014) 115745055 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (204773355261422822) 562130294 2147483647).mpr (by norm_num)
theorem First15FoldProduct1 : (word 0 0 0 0 0 0 0 0) + (word 169566921 0 0 0 0 0 0 0) * (word 1846346268 707987112 30728014 647529352 772053393 1690536527 313569674 1207625601) = (word 1017769939 1906937281 117323265 1652392451 1146308948 751021016 1874462442 183051993) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (313079251764600828) 1017769939 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (120051194689522152) 1906937281 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5210454722424894) 117323265 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (109799558475765192) 1652392451 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (130914716698612953) 1146308948 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (286659073721423367) 751021016 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (53171044139153754) 1874462442 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (204773354882344521) 183051993 2147483647).mpr (by norm_num)
theorem First15FoldMinus1 : (word 1716721651 595272870 609238719 900440368 1177334615 1072439508 388766260 379078301) - (word 1017769939 1906937281 117323265 1652392451 1146308948 751021016 1874462442 183051993) = (word 698951712 835819236 491915454 1395531564 31025667 321418492 661787465 196026308) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (698951712) 698951712 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1311664411) 835819236 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (491915454) 491915454 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-751952083) 1395531564 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (31025667) 31025667 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (321418492) 321418492 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1485696182) 661787465 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (196026308) 196026308 2147483647).mpr (by norm_num)
theorem First15FoldEvaluation0 : (word 1574070767 1700522686 1296077802 1076812092 1901419262 2030968952 86786651 1093129837) + (word 703226774 0 0 0 0 0 0 0) * (word 587007943 354726504 726561984 405349172 176159916 1823460524 115745055 562130294) = (word 1047661522 1003955293 168667887 1515716859 464659675 1761994433 1315635251 1864854350) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (412799703642336649) 1047661522 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (249453176760740782) 1003955293 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (510937841415437418) 168667887 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (285052391645943220) 1515716859 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (123880371338210246) 464659675 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1282306263839838528) 1761994433 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (81395021720889221) 1315635251 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (395305074310421393) 1864854350 2147483647).mpr (by norm_num)
theorem First15FoldEvalProduct1 : (word 0 0 0 0 0 0 0 0) + (word 703226774 0 0 0 0 0 0 0) * (word 587007943 354726504 726561984 405349172 176159916 1823460524 115745055 562130294) = (word 1621074402 1450916254 1020073732 438904767 710724060 1878509128 1228848600 771724513) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (412799702068265882) 1621074402 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (249453175060218096) 1450916254 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (510937840119359616) 1020073732 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (285052390569131128) 438904767 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (123880369436790984) 710724060 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1282306261808869576) 1878509128 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (81395021634102570) 1228848600 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (395305073217291556) 771724513 2147483647).mpr (by norm_num)
theorem First15FoldEvaluation1 : (word 1574070767 1700522686 1296077802 1076812092 1901419262 2030968952 86786651 1093129837) - (word 1621074402 1450916254 1020073732 438904767 710724060 1878509128 1228848600 771724513) = (word 2100480012 249606432 276004070 637907325 1190695202 152459824 1005421698 321405324) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-47003635) 2100480012 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (249606432) 249606432 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (276004070) 276004070 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (637907325) 637907325 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1190695202) 1190695202 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (152459824) 152459824 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1142061949) 1005421698 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (321405324) 321405324 2147483647).mpr (by norm_num)
theorem First15FoldEvaluation2 : (word 511451722 575401395 1462749049 726547052 1909266028 488537387 1275793353 636699633) + (word 1444256873 0 0 0 0 0 0 0) * (word 698951712 835819236 491915454 1395531564 31025667 321418492 661787465 196026308) = (word 1878378248 1667955675 2054633104 1925503903 1712376015 1838052140 857326234 588406191) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1009465814462568298) 1878378248 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1207137676754010423) 1667955675 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (710452276837164391) 2054633104 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2015506053521986424) 1925503903 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (44809034713425319) 1712376015 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (464210866668832903) 1838052140 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (955791096067290298) 857326234 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (283112343254514517) 588406191 2147483647).mpr (by norm_num)
theorem First15FoldEvalProduct3 : (word 0 0 0 0 0 0 0 0) + (word 1444256873 0 0 0 0 0 0 0) * (word 698951712 835819236 491915454 1395531564 31025667 321418492 661787465 196026308) = (word 1366926526 1092554280 591884055 1198956851 1950593634 1349514753 1729016528 2099190205) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1009465813951116576) 1366926526 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1207137676178609028) 1092554280 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (710452275374415342) 591884055 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2015506052795439372) 1198956851 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (44809032804159291) 1950593634 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (464210866180295516) 1349514753 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (955791094791496945) 1729016528 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (283112342617814884) 2099190205 2147483647).mpr (by norm_num)
theorem First15FoldEvaluation3 : (word 511451722 575401395 1462749049 726547052 1909266028 488537387 1275793353 636699633) - (word 1366926526 1092554280 591884055 1198956851 1950593634 1349514753 1729016528 2099190205) = (word 1292008843 1630330762 870864994 1675073848 2106156041 1286506281 1694260472 684993075) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-855474804) 1292008843 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-517152885) 1630330762 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (870864994) 870864994 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-472409799) 1675073848 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-41327606) 2106156041 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-860977366) 1286506281 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-453223175) 1694260472 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1462490572) 684993075 2147483647).mpr (by norm_num)
theorem First15FoldNegY : -(word 703226774 0 0 0 0 0 0 0) = (word 1444256873 0 0 0 0 0 0 0) := by
  ext <;> norm_num [word]
  exact (ZMod.intCast_eq_intCast_iff' (-703226774) 1444256873 2147483647).mpr (by norm_num)
theorem First15FoldEvaluation : FirstFold.fibreEvaluate ⟨175893,by omega⟩ First15FoldCoefficients = First15FoldFibre := by
  unfold FirstFold.fibreEvaluate
  rw [FirstGeometry15X,FirstGeometry15Y,First15FoldNegY]
  unfold First15FoldCoefficients
  rw [radix4_evaluate_normalized,First15FoldPlus0,First15FoldPlus1]
  have p0 : (word 169566921 0 0 0 0 0 0 0) * (word 1429570143 243732482 2028887630 1267454794 1115575120 1518932352 1254282245 806184712) = (word 1605051346 1636302469 990406200 175132520 2143560264 1844957606 1552980296 228215102) := by simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using First15FoldProduct0
  have p1 : (word 169566921 0 0 0 0 0 0 0) * (word 1846346268 707987112 30728014 647529352 772053393 1690536527 313569674 1207625601) = (word 1017769939 1906937281 117323265 1652392451 1146308948 751021016 1874462442 183051993) := by simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using First15FoldProduct1
  rw [p0,p1,First15FoldMinus0,First15FoldMinus1]
  have ep1 : (word 703226774 0 0 0 0 0 0 0) * (word 587007943 354726504 726561984 405349172 176159916 1823460524 115745055 562130294) = (word 1621074402 1450916254 1020073732 438904767 710724060 1878509128 1228848600 771724513) := by simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using First15FoldEvalProduct1
  have ep3 : (word 1444256873 0 0 0 0 0 0 0) * (word 698951712 835819236 491915454 1395531564 31025667 321418492 661787465 196026308) = (word 1366926526 1092554280 591884055 1198956851 1950593634 1349514753 1729016528 2099190205) := by simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using First15FoldEvalProduct3
  rw [First15FoldEvaluation0,First15FoldEvaluation2,ep1,ep3,First15FoldEvaluation1,First15FoldEvaluation3]
  rfl
theorem First15FoldHornerCell3 : (word 1846346268 707987112 30728014 647529352 772053393 1690536527 313569674 1207625601) + (word 1361318910 364259840 1651809092 932083656 895105837 2013534656 171579535 1818913953) * (word 0 0 0 0 0 0 0 0) = (word 1846346268 707987112 30728014 647529352 772053393 1690536527 313569674 1207625601) := by
  exact horner_zero_cell _ _
theorem First15FoldHornerCell2 : (word 1429570143 243732482 2028887630 1267454794 1115575120 1518932352 1254282245 806184712) + (word 1361318910 364259840 1651809092 932083656 895105837 2013534656 171579535 1818913953) * (word 1846346268 707987112 30728014 647529352 772053393 1690536527 313569674 1207625601) = (word 146061823 95708751 768636829 604485407 2039279111 1379336607 959885974 2140430601) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-13541726585118229716) 146061823 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5000025940360500250) 95708751 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-5580104286648304080) 768636829 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6263216310691357444) 604485407 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-5352056902344141612) 2039279111 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10061883289782781576) 1379336607 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2560748201534953361) 959885974 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9391546673859751206) 2140430601 2147483647).mpr (by norm_num)
theorem First15FoldHornerCell1 : (word 1716721651 595272870 609238719 900440368 1177334615 1072439508 388766260 379078301) + (word 1361318910 364259840 1651809092 932083656 895105837 2013534656 171579535 1818913953) * (word 146061823 95708751 768636829 604485407 2039279111 1379336607 959885974 2140430601) = (word 1902440186 673529375 1810300156 1445193463 1860969239 1686920365 1861934784 2143895203) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-19152403929741200692) 1902440186 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14299163386997609326) 673529375 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-9544072318707453079) 1810300156 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7235772639775466804) 1445193463 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-6474651328996881086) 1860969239 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13487334569236698625) 1686920365 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1931714922339448263) 1861934784 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9813486902230661618) 2143895203 2147483647).mpr (by norm_num)
theorem First15FoldHornerCell0 : (word 2116503068 64220217 305671602 901679572 1905342645 186011346 681290002 864914735) + (word 1361318910 364259840 1651809092 932083656 895105837 2013534656 171579535 1818913953) * (word 1902440186 673529375 1810300156 1445193463 1860969239 1686920365 1861934784 2143895203) = (word 367855009 1585833760 2073745840 1505596369 139493545 98770987 844313578 1955308114) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-18584530639927636493) 367855009 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (24687866815923883769) 1585833760 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-8192985707090705438) 2073745840 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14698666913211696242) 1505596369 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-9033526491533831774) 139493545 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (23802082109866060034) 98770987 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1067158053946955449) 844313578 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16632444618883400139) 1955308114 2147483647).mpr (by norm_num)
def First15FoldTail4 : List WideExact := []
theorem First15FoldHorner4 : horner Opening0Point First15FoldTail4 = (word 0 0 0 0 0 0 0 0) := by rfl
def First15FoldTail3 : List WideExact := (word 1846346268 707987112 30728014 647529352 772053393 1690536527 313569674 1207625601) :: First15FoldTail4
theorem First15FoldHorner3 : horner Opening0Point First15FoldTail3 = (word 1846346268 707987112 30728014 647529352 772053393 1690536527 313569674 1207625601) := by
  rw [First15FoldTail3]
  exact horner_step _ _ _ _ _ First15FoldHorner4 First15FoldHornerCell3
def First15FoldTail2 : List WideExact := (word 1429570143 243732482 2028887630 1267454794 1115575120 1518932352 1254282245 806184712) :: First15FoldTail3
theorem First15FoldHorner2 : horner Opening0Point First15FoldTail2 = (word 146061823 95708751 768636829 604485407 2039279111 1379336607 959885974 2140430601) := by
  rw [First15FoldTail2]
  exact horner_step _ _ _ _ _ First15FoldHorner3 First15FoldHornerCell2
def First15FoldTail1 : List WideExact := (word 1716721651 595272870 609238719 900440368 1177334615 1072439508 388766260 379078301) :: First15FoldTail2
theorem First15FoldHorner1 : horner Opening0Point First15FoldTail1 = (word 1902440186 673529375 1810300156 1445193463 1860969239 1686920365 1861934784 2143895203) := by
  rw [First15FoldTail1]
  exact horner_step _ _ _ _ _ First15FoldHorner2 First15FoldHornerCell1
def First15FoldTail0 : List WideExact := (word 2116503068 64220217 305671602 901679572 1905342645 186011346 681290002 864914735) :: First15FoldTail1
theorem First15FoldHorner0 : horner Opening0Point First15FoldTail0 = (word 367855009 1585833760 2073745840 1505596369 139493545 98770987 844313578 1955308114) := by
  rw [First15FoldTail0]
  exact horner_step _ _ _ _ _ First15FoldHorner1 First15FoldHornerCell0
theorem First15FoldSpine : List.ofFn First15FoldCoefficients = First15FoldTail0 := by rfl
attribute [local irreducible] word Opening0Point PinnedGamma
theorem First15FoldActual : FirstFold.foldWord Opening0Point
    (TwoFoldExtraction.batchedWord (LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
      (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2) PinnedGamma)
    (pinnedQueries ⟨15,by omega⟩) = (words pinnedParsed pinnedQueries).final (pinnedQueries ⟨15,by omega⟩) := by
  have hc := first_channels _ (⟨175893,by omega⟩ : Fin 262144) First15FoldCoefficients (First15FoldWords.trans First15FoldEvaluation.symm)
  change FirstFold.foldWord Opening0Point _ (⟨175893,by omega⟩ : Fin 262144) = _
  rw [first_curve_horner _ _ _ _ hc,First15FoldSpine,First15FoldHorner0]
  have hv := congrFun Second15Fibre (1 : Fin 4)
  exact hv.symm
#print axioms First15FoldWords
#print axioms First15FoldEvaluation
#print axioms First15FoldActual
end AspisRefine.PinnedArithmetic
