import AspisPinnedFirst10Slot0
import AspisPinnedFirst10Slot1
import AspisPinnedFirst10Slot2
import AspisPinnedFirst10Slot3
import AspisPinnedFirstGeometry10
import AspisPinnedSecondValue10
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
def First10FoldCoefficients : Fin 4 → WideExact := ![(word 2094263810 988632303 577263952 265792381 421108359 432631568 639373590 1117096787),(word 1533534584 155318250 706186470 169984037 1960555682 707225333 671307510 228855956),(word 653083970 1713595624 1239683880 1900348576 530455757 2085782601 1342479626 1378882626),(word 1143664047 1260862804 202342832 487584225 773183156 1331577974 724172219 782727755)]
def First10FoldFibre : Fin 4 → WideExact := ![(word 1801245340 1954923013 2130120564 778788223 881056390 438966961 146585825 785231579),(word 1233990618 1431935592 38545075 491659409 266634739 1510480928 598551754 2050186969),(word 660287831 527597987 2126796236 1367904519 982478640 353100823 1726416352 1080857450),(word 386564157 40072620 161077580 572301020 1701747314 1575461207 85940429 552111150)]
theorem First10FoldWords : FirstFold.fibre
    (TwoFoldExtraction.batchedWord (LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
      (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2) PinnedGamma)
    ⟨3649,by omega⟩ = First10FoldFibre := by
  funext t
  fin_cases t
  · exact First10Slot0Actual
  · exact First10Slot1Actual
  · exact First10Slot2Actual
  · exact First10Slot3Actual
theorem First10FoldPlus0 : (word 2094263810 988632303 577263952 265792381 421108359 432631568 639373590 1117096787) + (word 512397383 0 0 0 0 0 0 0) * (word 653083970 1713595624 1239683880 1900348576 530455757 2085782601 1342479626 1378882626) = (word 1517617979 619687479 10590996 635223816 1647587388 2048465768 1446310613 1417709274) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (334638519201514320) 1517617979 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (878041914246484295) 619687479 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (635210776436549992) 10590996 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (973733637395968989) 635223816 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (271804142105192290) 1647587388 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1068749546691964751) 2048465768 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (687883047732592348) 1446310613 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (706535850143664545) 1417709274 2147483647).mpr (by norm_num)
theorem First10FoldProduct0 : (word 0 0 0 0 0 0 0 0) + (word 512397383 0 0 0 0 0 0 0) * (word 653083970 1713595624 1239683880 1900348576 530455757 2085782601 1342479626 1378882626) = (word 1570837816 1778538823 1580810691 369431435 1226479029 1615834200 806937023 300612487) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (334638517107250510) 1570837816 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (878041913257851992) 1778538823 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (635210775859286040) 1580810691 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (973733637130176608) 369431435 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (271804141684083931) 1226479029 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1068749546259333183) 1615834200 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (687883047093218758) 806937023 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (706535849026567758) 300612487 2147483647).mpr (by norm_num)
theorem First10FoldMinus0 : (word 2094263810 988632303 577263952 265792381 421108359 432631568 639373590 1117096787) - (word 1570837816 1778538823 1580810691 369431435 1226479029 1615834200 806937023 300612487) = (word 523425994 1357577127 1143936908 2043844593 1342112977 964281015 1979920214 816484300) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (523425994) 523425994 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-789906520) 1357577127 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1003546739) 1143936908 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-103639054) 2043844593 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-805370670) 1342112977 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1183202632) 964281015 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-167563433) 1979920214 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (816484300) 816484300 2147483647).mpr (by norm_num)
theorem First10FoldPlus1 : (word 1533534584 155318250 706186470 169984037 1960555682 707225333 671307510 228855956) + (word 512397383 0 0 0 0 0 0 0) * (word 1143664047 1260862804 202342832 487584225 773183156 1331577974 724172219 782727755) = (word 463214549 1826211737 1192768875 1507170351 1706459742 39503571 2054977335 1953557808) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (586010466247523585) 463214549 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (646062801246960182) 1826211737 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (103679938291795126) 1192768875 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (249836881052067212) 1507170351 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (396177027674636430) 1706459742 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (682297069845267375) 39503571 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (371063950528210387) 2054977335 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (401067653492321121) 1953557808 2147483647).mpr (by norm_num)
theorem First10FoldProduct1 : (word 0 0 0 0 0 0 0 0) + (word 512397383 0 0 0 0 0 0 0) * (word 1143664047 1260862804 202342832 487584225 773183156 1331577974 724172219 782727755) = (word 1077163612 1670893487 486582405 1337186314 1893387707 1479761885 1383669825 1724701852) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (586010464713989001) 1077163612 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (646062801091641932) 1670893487 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (103679937585608656) 486582405 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (249836880882083175) 1337186314 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (396177025714080748) 1893387707 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (682297069138042042) 1479761885 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (371063949856902877) 1383669825 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (401067653263465165) 1724701852 2147483647).mpr (by norm_num)
theorem First10FoldMinus1 : (word 1533534584 155318250 706186470 169984037 1960555682 707225333 671307510 228855956) - (word 1077163612 1670893487 486582405 1337186314 1893387707 1479761885 1383669825 1724701852) = (word 456370972 631908410 219604065 980281370 67167975 1374947095 1435121332 651637751) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (456370972) 456370972 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1515575237) 631908410 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (219604065) 219604065 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1167202277) 980281370 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (67167975) 67167975 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-772536552) 1374947095 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-712362315) 1435121332 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1495845896) 651637751 2147483647).mpr (by norm_num)
theorem First10FoldEvaluation0 : (word 1517617979 619687479 10590996 635223816 1647587388 2048465768 1446310613 1417709274) + (word 777458530 0 0 0 0 0 0 0) * (word 463214549 1826211737 1192768875 1507170351 1706459742 39503571 2054977335 1953557808) = (word 1801245340 1954923013 2130120564 778788223 881056390 438966961 146585825 785231579) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (360130103857770949) 1801245340 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1419803893136454089) 1954923013 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (927328336197844746) 2130120564 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1171762446183267846) 778788223 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1326701684167086648) 881056390 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (30712390287876398) 438966961 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1597659659498728163) 146585825 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1518810183095411514) 785231579 2147483647).mpr (by norm_num)
theorem First10FoldEvalProduct1 : (word 0 0 0 0 0 0 0 0) + (word 777458530 0 0 0 0 0 0 0) * (word 463214549 1826211737 1192768875 1507170351 1706459742 39503571 2054977335 1953557808) = (word 283627361 1335235534 2119529568 143564407 1380952649 537984840 847758859 1515005952) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (360130102340152970) 283627361 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1419803892516766610) 1335235534 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (927328336187253750) 2119529568 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1171762445548044030) 143564407 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1326701682519499260) 1380952649 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (30712388239410630) 537984840 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1597659658052417550) 847758859 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1518810181677702240) 1515005952 2147483647).mpr (by norm_num)
theorem First10FoldEvaluation1 : (word 1517617979 619687479 10590996 635223816 1647587388 2048465768 1446310613 1417709274) - (word 283627361 1335235534 2119529568 143564407 1380952649 537984840 847758859 1515005952) = (word 1233990618 1431935592 38545075 491659409 266634739 1510480928 598551754 2050186969) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1233990618) 1233990618 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-715548055) 1431935592 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2108938572) 38545075 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (491659409) 491659409 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (266634739) 266634739 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1510480928) 1510480928 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (598551754) 598551754 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-97296678) 2050186969 2147483647).mpr (by norm_num)
theorem First10FoldEvaluation2 : (word 523425994 1357577127 1143936908 2043844593 1342112977 964281015 1979920214 816484300) + (word 1370025117 0 0 0 0 0 0 0) * (word 456370972 631908410 219604065 980281370 67167975 1374947095 1435121332 651637751) = (word 660287831 527597987 2126796236 1367904519 982478640 353100823 1726416352 1080857450) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (625239694833129718) 660287831 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (865730394701111097) 527597987 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (300863085989237513) 2126796236 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1343010100671014883) 1367904519 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (92021814150141052) 982478640 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1883712055660466130) 353100823 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1966152272762416058) 1726416352 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (892760086871876167) 1080857450 2147483647).mpr (by norm_num)
theorem First10FoldEvalProduct3 : (word 0 0 0 0 0 0 0 0) + (word 1370025117 0 0 0 0 0 0 0) * (word 456370972 631908410 219604065 980281370 67167975 1374947095 1435121332 651637751) = (word 136861837 1317504507 982859328 1471543573 1787849310 1536303455 1893979785 264373150) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (625239694309703724) 136861837 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (865730393343533970) 1317504507 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (300863084845300605) 982859328 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1343010098627170290) 1471543573 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (92021812808028075) 1787849310 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1883712054696185115) 1536303455 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1966152270782495844) 1893979785 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (892760086055391867) 264373150 2147483647).mpr (by norm_num)
theorem First10FoldEvaluation3 : (word 523425994 1357577127 1143936908 2043844593 1342112977 964281015 1979920214 816484300) - (word 136861837 1317504507 982859328 1471543573 1787849310 1536303455 1893979785 264373150) = (word 386564157 40072620 161077580 572301020 1701747314 1575461207 85940429 552111150) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (386564157) 386564157 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (40072620) 40072620 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (161077580) 161077580 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (572301020) 572301020 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-445736333) 1701747314 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-572022440) 1575461207 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (85940429) 85940429 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (552111150) 552111150 2147483647).mpr (by norm_num)
theorem First10FoldNegY : -(word 777458530 0 0 0 0 0 0 0) = (word 1370025117 0 0 0 0 0 0 0) := by
  ext <;> norm_num [word]
  exact (ZMod.intCast_eq_intCast_iff' (-777458530) 1370025117 2147483647).mpr (by norm_num)
theorem First10FoldEvaluation : FirstFold.fibreEvaluate ⟨3649,by omega⟩ First10FoldCoefficients = First10FoldFibre := by
  unfold FirstFold.fibreEvaluate
  rw [FirstGeometry10X,FirstGeometry10Y,First10FoldNegY]
  unfold First10FoldCoefficients
  rw [radix4_evaluate_normalized,First10FoldPlus0,First10FoldPlus1]
  have p0 : (word 512397383 0 0 0 0 0 0 0) * (word 653083970 1713595624 1239683880 1900348576 530455757 2085782601 1342479626 1378882626) = (word 1570837816 1778538823 1580810691 369431435 1226479029 1615834200 806937023 300612487) := by simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using First10FoldProduct0
  have p1 : (word 512397383 0 0 0 0 0 0 0) * (word 1143664047 1260862804 202342832 487584225 773183156 1331577974 724172219 782727755) = (word 1077163612 1670893487 486582405 1337186314 1893387707 1479761885 1383669825 1724701852) := by simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using First10FoldProduct1
  rw [p0,p1,First10FoldMinus0,First10FoldMinus1]
  have ep1 : (word 777458530 0 0 0 0 0 0 0) * (word 463214549 1826211737 1192768875 1507170351 1706459742 39503571 2054977335 1953557808) = (word 283627361 1335235534 2119529568 143564407 1380952649 537984840 847758859 1515005952) := by simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using First10FoldEvalProduct1
  have ep3 : (word 1370025117 0 0 0 0 0 0 0) * (word 456370972 631908410 219604065 980281370 67167975 1374947095 1435121332 651637751) = (word 136861837 1317504507 982859328 1471543573 1787849310 1536303455 1893979785 264373150) := by simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using First10FoldEvalProduct3
  rw [First10FoldEvaluation0,First10FoldEvaluation2,ep1,ep3,First10FoldEvaluation1,First10FoldEvaluation3]
  rfl
theorem First10FoldHornerCell3 : (word 1143664047 1260862804 202342832 487584225 773183156 1331577974 724172219 782727755) + (word 1361318910 364259840 1651809092 932083656 895105837 2013534656 171579535 1818913953) * (word 0 0 0 0 0 0 0 0) = (word 1143664047 1260862804 202342832 487584225 773183156 1331577974 724172219 782727755) := by
  exact horner_zero_cell _ _
theorem First10FoldHornerCell2 : (word 653083970 1713595624 1239683880 1900348576 530455757 2085782601 1342479626 1378882626) + (word 1361318910 364259840 1651809092 932083656 895105837 2013534656 171579535 1818913953) * (word 1143664047 1260862804 202342832 487584225 773183156 1331577974 724172219 782727755) = (word 203192438 1507171767 813909642 618502789 656748261 199274466 282737123 880126314) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-10364861070076855059) 203192438 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8370771084328285647) 1507171767 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-5227796432385408804) 813909642 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8238445234908032494) 618502789 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4138250409300903797) 656748261 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9979444520278063114) 199274466 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2161099135420874159) 282737123 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7389941475923523628) 880126314 2147483647).mpr (by norm_num)
theorem First10FoldHornerCell1 : (word 1533534584 155318250 706186470 169984037 1960555682 707225333 671307510 228855956) + (word 1361318910 364259840 1651809092 932083656 895105837 2013534656 171579535 1818913953) * (word 203192438 1507171767 813909642 618502789 656748261 199274466 282737123 880126314) = (word 1846809181 2022654275 1272416282 1923384438 154747216 1877164693 654430824 397688375) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-6640413485041513437) 1846809181 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9857114741795208702) 2022654275 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3769877454790189248) 1272416282 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5096373833245432438) 1923384438 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-8012650462662717541) 154747216 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7537818308954543859) 1877164693 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2260010623364748855) 654430824 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5063080188001969408) 397688375 2147483647).mpr (by norm_num)
theorem First10FoldHornerCell0 : (word 2094263810 988632303 577263952 265792381 421108359 432631568 639373590 1117096787) + (word 1361318910 364259840 1651809092 932083656 895105837 2013534656 171579535 1818913953) * (word 1846809181 2022654275 1272416282 1923384438 154747216 1877164693 654430824 397688375) = (word 140492709 1935181430 645833734 2086312483 776270804 797230599 815520856 1339443576) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-11450566001050981920) 140492709 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13413024578667495648) 1935181430 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3925111723191681879) 645833734 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12042202178285050873) 2086312483 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-11943697379707451696) 776270804 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13393695051453094053) 797230599 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-6844047922819907840) 815520856 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12014638617191064865) 1339443576 2147483647).mpr (by norm_num)
def First10FoldTail4 : List WideExact := []
theorem First10FoldHorner4 : horner Opening0Point First10FoldTail4 = (word 0 0 0 0 0 0 0 0) := by rfl
def First10FoldTail3 : List WideExact := (word 1143664047 1260862804 202342832 487584225 773183156 1331577974 724172219 782727755) :: First10FoldTail4
theorem First10FoldHorner3 : horner Opening0Point First10FoldTail3 = (word 1143664047 1260862804 202342832 487584225 773183156 1331577974 724172219 782727755) := by
  rw [First10FoldTail3]
  exact horner_step _ _ _ _ _ First10FoldHorner4 First10FoldHornerCell3
def First10FoldTail2 : List WideExact := (word 653083970 1713595624 1239683880 1900348576 530455757 2085782601 1342479626 1378882626) :: First10FoldTail3
theorem First10FoldHorner2 : horner Opening0Point First10FoldTail2 = (word 203192438 1507171767 813909642 618502789 656748261 199274466 282737123 880126314) := by
  rw [First10FoldTail2]
  exact horner_step _ _ _ _ _ First10FoldHorner3 First10FoldHornerCell2
def First10FoldTail1 : List WideExact := (word 1533534584 155318250 706186470 169984037 1960555682 707225333 671307510 228855956) :: First10FoldTail2
theorem First10FoldHorner1 : horner Opening0Point First10FoldTail1 = (word 1846809181 2022654275 1272416282 1923384438 154747216 1877164693 654430824 397688375) := by
  rw [First10FoldTail1]
  exact horner_step _ _ _ _ _ First10FoldHorner2 First10FoldHornerCell1
def First10FoldTail0 : List WideExact := (word 2094263810 988632303 577263952 265792381 421108359 432631568 639373590 1117096787) :: First10FoldTail1
theorem First10FoldHorner0 : horner Opening0Point First10FoldTail0 = (word 140492709 1935181430 645833734 2086312483 776270804 797230599 815520856 1339443576) := by
  rw [First10FoldTail0]
  exact horner_step _ _ _ _ _ First10FoldHorner1 First10FoldHornerCell0
theorem First10FoldSpine : List.ofFn First10FoldCoefficients = First10FoldTail0 := by rfl
attribute [local irreducible] word Opening0Point PinnedGamma
theorem First10FoldActual : FirstFold.foldWord Opening0Point
    (TwoFoldExtraction.batchedWord (LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
      (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2) PinnedGamma)
    (pinnedQueries ⟨10,by omega⟩) = (words pinnedParsed pinnedQueries).final (pinnedQueries ⟨10,by omega⟩) := by
  have hc := first_channels _ (⟨3649,by omega⟩ : Fin 262144) First10FoldCoefficients (First10FoldWords.trans First10FoldEvaluation.symm)
  change FirstFold.foldWord Opening0Point _ (⟨3649,by omega⟩ : Fin 262144) = _
  rw [first_curve_horner _ _ _ _ hc,First10FoldSpine,First10FoldHorner0]
  have hv := congrFun Second10Fibre (1 : Fin 4)
  exact hv.symm
#print axioms First10FoldWords
#print axioms First10FoldEvaluation
#print axioms First10FoldActual
end AspisRefine.PinnedArithmetic
