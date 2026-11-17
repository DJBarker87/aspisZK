import AspisPinnedFirst11Slot0
import AspisPinnedFirst11Slot1
import AspisPinnedFirst11Slot2
import AspisPinnedFirst11Slot3
import AspisPinnedFirstGeometry11
import AspisPinnedSecondValue11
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
def First11FoldCoefficients : Fin 4 → WideExact := ![(word 451251508 1395961052 1524671928 1744030351 2129299858 404113978 576275251 1050537985),(word 646746775 578241074 739660238 1013287258 2135215170 1279380222 1255427052 1799935539),(word 899245696 457254643 1592089172 403884643 212852149 1673975892 589041330 1610202376),(word 653619767 331780669 1122813179 262197809 1605493161 1214830415 1345347793 952047868)]
def First11FoldFibre : Fin 4 → WideExact := ![(word 1975902255 2026142267 1915820298 425377246 1866527255 360258821 1101126671 2117307243),(word 256339390 2027285704 2108099227 1624273405 526569294 1121732022 1318347682 1134681216),(word 969369170 1839327000 1762121325 2003134141 1729740455 1323458058 1948285925 1629634823),(word 750878864 1838572884 312646862 775852965 99395134 958490658 84824373 1468012305)]
theorem First11FoldWords : FirstFold.fibre
    (TwoFoldExtraction.batchedWord (LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
      (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2) PinnedGamma)
    ⟨126201,by omega⟩ = First11FoldFibre := by
  funext t
  fin_cases t
  · exact First11Slot0Actual
  · exact First11Slot1Actual
  · exact First11Slot2Actual
  · exact First11Slot3Actual
theorem First11FoldPlus0 : (word 451251508 1395961052 1524671928 1744030351 2129299858 404113978 576275251 1050537985) + (word 1587830321 0 0 0 0 0 0 0) * (word 899245696 457254643 1592089172 403884643 212852149 1673975892 589041330 1610202376) = (word 42378999 952972162 938217939 2098567149 122806451 1814737245 135995353 552252406) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1427849582588799924) 42378999 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (726042787969391455) 952972162 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2527967462562056140) 938217939 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (641300284085690754) 2098567149 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (337973098201509687) 122806451 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2657989678344735310) 1814737245 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (935297684672442181) 135995353 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2556728156609580681) 552252406 2147483647).mpr (by norm_num)
theorem First11FoldProduct0 : (word 0 0 0 0 0 0 0 0) + (word 1587830321 0 0 0 0 0 0 0) * (word 899245696 457254643 1592089172 403884643 212852149 1673975892 589041330 1610202376) = (word 1738611138 1704494757 1561029658 354536798 140990240 1410623267 1707203749 1649198068) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1427849582137548416) 1738611138 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (726042786573430403) 1704494757 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2527967461037384212) 1561029658 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (641300282341660403) 354536798 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (337973096072209829) 140990240 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2657989677940621332) 1410623267 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (935297684096166930) 1707203749 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2556728155559042696) 1649198068 2147483647).mpr (by norm_num)
theorem First11FoldMinus0 : (word 451251508 1395961052 1524671928 1744030351 2129299858 404113978 576275251 1050537985) - (word 1738611138 1704494757 1561029658 354536798 140990240 1410623267 1707203749 1649198068) = (word 860124017 1838949942 2111125917 1389493553 1988309618 1140974358 1016555149 1548823564) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-1287359630) 860124017 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-308533705) 1838949942 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-36357730) 2111125917 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1389493553) 1389493553 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1988309618) 1988309618 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1006509289) 1140974358 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1130928498) 1016555149 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-598660083) 1548823564 2147483647).mpr (by norm_num)
theorem First11FoldPlus1 : (word 646746775 578241074 739660238 1013287258 2135215170 1279380222 1255427052 1799935539) + (word 1587830321 0 0 0 0 0 0 0) * (word 653619767 331780669 1122813179 262197809 1605493161 1214830415 1345347793 952047868) = (word 897706020 2027871804 2013528349 2018373284 103976873 1300757720 1725043205 644766563) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1037837285094301982) 897706020 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (526811406738105823) 2027871804 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1782836811174260697) 2013528349 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (416325632243253947) 2018373284 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2549250723329149851) 103976873 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1928944569089393437) 1300757720 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2136184019271258605) 1725043205 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1511690473653741167) 644766563 2147483647).mpr (by norm_num)
theorem First11FoldProduct1 : (word 0 0 0 0 0 0 0 0) + (word 1587830321 0 0 0 0 0 0 0) * (word 653619767 331780669 1122813179 262197809 1605493161 1214830415 1345347793 952047868) = (word 250959245 1449630730 1273868111 1005086026 116245350 21377498 469616153 992314671) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1037837284447555207) 250959245 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (526811406159864749) 1449630730 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1782836810434600459) 1273868111 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (416325631229966689) 1005086026 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2549250721193934681) 116245350 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1928944567810013215) 21377498 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2136184018015831553) 469616153 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1511690471853805628) 992314671 2147483647).mpr (by norm_num)
theorem First11FoldMinus1 : (word 646746775 578241074 739660238 1013287258 2135215170 1279380222 1255427052 1799935539) - (word 250959245 1449630730 1273868111 1005086026 116245350 21377498 469616153 992314671) = (word 395787530 1276093991 1613275774 8201232 2018969820 1258002724 785810899 807620868) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (395787530) 395787530 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-871389656) 1276093991 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-534207873) 1613275774 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8201232) 8201232 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2018969820) 2018969820 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1258002724) 1258002724 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (785810899) 785810899 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (807620868) 807620868 2147483647).mpr (by norm_num)
theorem First11FoldEvaluation0 : (word 42378999 952972162 938217939 2098567149 122806451 1814737245 135995353 552252406) + (word 1245756581 0 0 0 0 0 0 0) * (word 897706020 2027871804 2013528349 2018373284 103976873 1300757720 1725043205 644766563) = (word 1975902255 2026142267 1915820298 425377246 1866527255 360258821 1101126671 2117307243) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1118323182260696619) 1975902255 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2526234646210314286) 2026142267 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2508366192735032708) 1915820298 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2514401803556149153) 425377246 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (129529873934357664) 1866527255 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1620427491791292565) 360258821 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2148983925274077458) 1101126671 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (803222189618253509) 2117307243 2147483647).mpr (by norm_num)
theorem First11FoldEvalProduct1 : (word 0 0 0 0 0 0 0 0) + (word 1245756581 0 0 0 0 0 0 0) * (word 897706020 2027871804 2013528349 2018373284 103976873 1300757720 1725043205 644766563) = (word 1933523256 1073170105 977602359 474293744 1743720804 693005223 965131318 1565054837) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1118323182218317620) 1933523256 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2526234645257342124) 1073170105 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2508366191796814769) 977602359 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2514401801457582004) 474293744 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (129529873811551213) 1743720804 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1620427489976555320) 693005223 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2148983925138082105) 965131318 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (803222189066001103) 1565054837 2147483647).mpr (by norm_num)
theorem First11FoldEvaluation1 : (word 42378999 952972162 938217939 2098567149 122806451 1814737245 135995353 552252406) - (word 1933523256 1073170105 977602359 474293744 1743720804 693005223 965131318 1565054837) = (word 256339390 2027285704 2108099227 1624273405 526569294 1121732022 1318347682 1134681216) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-1891144257) 256339390 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-120197943) 2027285704 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-39384420) 2108099227 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1624273405) 1624273405 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1620914353) 526569294 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1121732022) 1121732022 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-829135965) 1318347682 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1012802431) 1134681216 2147483647).mpr (by norm_num)
theorem First11FoldEvaluation2 : (word 860124017 1838949942 2111125917 1389493553 1988309618 1140974358 1016555149 1548823564) + (word 901727066 0 0 0 0 0 0 0) * (word 395787530 1276093991 1613275774 8201232 2018969820 1258002724 785810899 807620868) = (word 969369170 1839327000 1762121325 2003134141 1729740455 1323458058 1948285925 1629634823) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (356892329046410997) 969369170 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1150688492283610348) 1839327000 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1454734432449025001) 1762121325 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7395274258438865) 2003134141 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1820559734119457738) 1729740455 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1134375106473502142) 1323458058 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (708586957402647483) 1948285925 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (728253597290836852) 1629634823 2147483647).mpr (by norm_num)
theorem First11FoldEvalProduct3 : (word 0 0 0 0 0 0 0 0) + (word 901727066 0 0 0 0 0 0 0) * (word 395787530 1276093991 1613275774 8201232 2018969820 1258002724 785810899 807620868) = (word 109245153 377058 1798479055 613640588 1888914484 182483700 931730776 80811259) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (356892328186286980) 109245153 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1150688490444660406) 377058 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1454734430337899084) 1798479055 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7395272868945312) 613640588 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1820559732131148120) 1888914484 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1134375105332527784) 182483700 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (708586956386092334) 931730776 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (728253595742013288) 80811259 2147483647).mpr (by norm_num)
theorem First11FoldEvaluation3 : (word 860124017 1838949942 2111125917 1389493553 1988309618 1140974358 1016555149 1548823564) - (word 109245153 377058 1798479055 613640588 1888914484 182483700 931730776 80811259) = (word 750878864 1838572884 312646862 775852965 99395134 958490658 84824373 1468012305) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (750878864) 750878864 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1838572884) 1838572884 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (312646862) 312646862 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (775852965) 775852965 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (99395134) 99395134 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (958490658) 958490658 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (84824373) 84824373 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1468012305) 1468012305 2147483647).mpr (by norm_num)
theorem First11FoldNegY : -(word 1245756581 0 0 0 0 0 0 0) = (word 901727066 0 0 0 0 0 0 0) := by
  ext <;> norm_num [word]
  exact (ZMod.intCast_eq_intCast_iff' (-1245756581) 901727066 2147483647).mpr (by norm_num)
theorem First11FoldEvaluation : FirstFold.fibreEvaluate ⟨126201,by omega⟩ First11FoldCoefficients = First11FoldFibre := by
  unfold FirstFold.fibreEvaluate
  rw [FirstGeometry11X,FirstGeometry11Y,First11FoldNegY]
  unfold First11FoldCoefficients
  rw [radix4_evaluate_normalized,First11FoldPlus0,First11FoldPlus1]
  have p0 : (word 1587830321 0 0 0 0 0 0 0) * (word 899245696 457254643 1592089172 403884643 212852149 1673975892 589041330 1610202376) = (word 1738611138 1704494757 1561029658 354536798 140990240 1410623267 1707203749 1649198068) := by simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using First11FoldProduct0
  have p1 : (word 1587830321 0 0 0 0 0 0 0) * (word 653619767 331780669 1122813179 262197809 1605493161 1214830415 1345347793 952047868) = (word 250959245 1449630730 1273868111 1005086026 116245350 21377498 469616153 992314671) := by simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using First11FoldProduct1
  rw [p0,p1,First11FoldMinus0,First11FoldMinus1]
  have ep1 : (word 1245756581 0 0 0 0 0 0 0) * (word 897706020 2027871804 2013528349 2018373284 103976873 1300757720 1725043205 644766563) = (word 1933523256 1073170105 977602359 474293744 1743720804 693005223 965131318 1565054837) := by simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using First11FoldEvalProduct1
  have ep3 : (word 901727066 0 0 0 0 0 0 0) * (word 395787530 1276093991 1613275774 8201232 2018969820 1258002724 785810899 807620868) = (word 109245153 377058 1798479055 613640588 1888914484 182483700 931730776 80811259) := by simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using First11FoldEvalProduct3
  rw [First11FoldEvaluation0,First11FoldEvaluation2,ep1,ep3,First11FoldEvaluation1,First11FoldEvaluation3]
  rfl
theorem First11FoldHornerCell3 : (word 653619767 331780669 1122813179 262197809 1605493161 1214830415 1345347793 952047868) + (word 1361318910 364259840 1651809092 932083656 895105837 2013534656 171579535 1818913953) * (word 0 0 0 0 0 0 0 0) = (word 653619767 331780669 1122813179 262197809 1605493161 1214830415 1345347793 952047868) := by
  exact horner_zero_cell _ _
theorem First11FoldHornerCell2 : (word 899245696 457254643 1592089172 403884643 212852149 1673975892 589041330 1610202376) + (word 1361318910 364259840 1651809092 932083656 895105837 2013534656 171579535 1818913953) * (word 653619767 331780669 1122813179 262197809 1605493161 1214830415 1345347793 952047868) = (word 520171306 1407428561 1471314583 771620712 795459986 2143853741 450596649 286076753) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-9473852342782331854) 520171306 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15991951513174278518) 1407428561 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4417752231993901288) 1471314583 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9963303730964363133) 771620712 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1152573151362201620) 795459986 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14729991834754464155) 2143853741 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2990058756250659319) 450596649 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9030541723765789595) 286076753 2147483647).mpr (by norm_num)
theorem First11FoldHornerCell1 : (word 646746775 578241074 739660238 1013287258 2135215170 1279380222 1255427052 1799935539) + (word 1361318910 364259840 1651809092 932083656 895105837 2013534656 171579535 1818913953) * (word 520171306 1407428561 1471314583 771620712 795459986 2143853741 450596649 286076753) = (word 1267574694 678819807 852803455 2072146789 758966290 591895187 1365217623 1529624811) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-9877742371201401763) 1267574694 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11128925826892050870) 678819807 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4090215582935582130) 852803455 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9210998457196240589) 2072146789 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-7114293872822124225) 758966290 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12244245008180249252) 591895187 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2882546997839967286) 1365217623 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9677106202379829062) 1529624811 2147483647).mpr (by norm_num)
theorem First11FoldHornerCell0 : (word 451251508 1395961052 1524671928 1744030351 2129299858 404113978 576275251 1050537985) + (word 1361318910 364259840 1651809092 932083656 895105837 2013534656 171579535 1818913953) * (word 1267574694 678819807 852803455 2072146789 758966290 591895187 1365217623 1529624811) = (word 1426589173 1452854996 1466459279 1328618026 617451604 1457355003 132490676 1381565056) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-14993643610469022510) 1426589173 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17694380781528066988) 1452854996 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-6486924855563992028) 1466459279 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10435593696120127438) 1328618026 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-10707266451582139250) 617451604 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12860466285513432339) 1457355003 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2422927696944851581) 132490676 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10258739941724669759) 1381565056 2147483647).mpr (by norm_num)
def First11FoldTail4 : List WideExact := []
theorem First11FoldHorner4 : horner Opening0Point First11FoldTail4 = (word 0 0 0 0 0 0 0 0) := by rfl
def First11FoldTail3 : List WideExact := (word 653619767 331780669 1122813179 262197809 1605493161 1214830415 1345347793 952047868) :: First11FoldTail4
theorem First11FoldHorner3 : horner Opening0Point First11FoldTail3 = (word 653619767 331780669 1122813179 262197809 1605493161 1214830415 1345347793 952047868) := by
  rw [First11FoldTail3]
  exact horner_step _ _ _ _ _ First11FoldHorner4 First11FoldHornerCell3
def First11FoldTail2 : List WideExact := (word 899245696 457254643 1592089172 403884643 212852149 1673975892 589041330 1610202376) :: First11FoldTail3
theorem First11FoldHorner2 : horner Opening0Point First11FoldTail2 = (word 520171306 1407428561 1471314583 771620712 795459986 2143853741 450596649 286076753) := by
  rw [First11FoldTail2]
  exact horner_step _ _ _ _ _ First11FoldHorner3 First11FoldHornerCell2
def First11FoldTail1 : List WideExact := (word 646746775 578241074 739660238 1013287258 2135215170 1279380222 1255427052 1799935539) :: First11FoldTail2
theorem First11FoldHorner1 : horner Opening0Point First11FoldTail1 = (word 1267574694 678819807 852803455 2072146789 758966290 591895187 1365217623 1529624811) := by
  rw [First11FoldTail1]
  exact horner_step _ _ _ _ _ First11FoldHorner2 First11FoldHornerCell1
def First11FoldTail0 : List WideExact := (word 451251508 1395961052 1524671928 1744030351 2129299858 404113978 576275251 1050537985) :: First11FoldTail1
theorem First11FoldHorner0 : horner Opening0Point First11FoldTail0 = (word 1426589173 1452854996 1466459279 1328618026 617451604 1457355003 132490676 1381565056) := by
  rw [First11FoldTail0]
  exact horner_step _ _ _ _ _ First11FoldHorner1 First11FoldHornerCell0
theorem First11FoldSpine : List.ofFn First11FoldCoefficients = First11FoldTail0 := by rfl
attribute [local irreducible] word Opening0Point PinnedGamma
theorem First11FoldActual : FirstFold.foldWord Opening0Point
    (TwoFoldExtraction.batchedWord (LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
      (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2) PinnedGamma)
    (pinnedQueries ⟨11,by omega⟩) = (words pinnedParsed pinnedQueries).final (pinnedQueries ⟨11,by omega⟩) := by
  have hc := first_channels _ (⟨126201,by omega⟩ : Fin 262144) First11FoldCoefficients (First11FoldWords.trans First11FoldEvaluation.symm)
  change FirstFold.foldWord Opening0Point _ (⟨126201,by omega⟩ : Fin 262144) = _
  rw [first_curve_horner _ _ _ _ hc,First11FoldSpine,First11FoldHorner0]
  have hv := congrFun Second11Fibre (1 : Fin 4)
  exact hv.symm
#print axioms First11FoldWords
#print axioms First11FoldEvaluation
#print axioms First11FoldActual
end AspisRefine.PinnedArithmetic
