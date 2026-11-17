import AspisPinnedFirst09Slot0
import AspisPinnedFirst09Slot1
import AspisPinnedFirst09Slot2
import AspisPinnedFirst09Slot3
import AspisPinnedFirstGeometry09
import AspisPinnedSecondValue09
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
def First09FoldCoefficients : Fin 4 → WideExact := ![(word 154565095 1155731649 471448794 2130239743 855914848 884999315 823393995 1003623418),(word 92210722 1647537476 862960083 692802549 933619529 424749853 398148819 870232890),(word 437088687 2793040 1216270437 1411869468 1132632429 147557825 545281765 209308672),(word 1875323904 1158980199 2142113505 2085967716 1951064656 2026317408 409081660 660735850)]
def First09FoldFibre : Fin 4 → WideExact := ![(word 1155717355 1780671205 1795900819 1106280313 1971981130 394405526 593189843 1702052509),(word 764061322 1410487121 903968254 1959178182 357543737 274260805 1355485773 1192423386),(word 324357881 500683938 1851273488 1850432237 578007491 2102349688 2093149942 1659853188),(word 521607469 931084332 1629619909 1457584593 516127034 768981241 1399234069 1607648236)]
theorem First09FoldWords : FirstFold.fibre
    (TwoFoldExtraction.batchedWord (LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
      (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2) PinnedGamma)
    ⟨252643,by omega⟩ = First09FoldFibre := by
  funext t
  fin_cases t
  · exact First09Slot0Actual
  · exact First09Slot1Actual
  · exact First09Slot2Actual
  · exact First09Slot3Actual
theorem First09FoldPlus0 : (word 154565095 1155731649 471448794 2130239743 855914848 884999315 823393995 1003623418) + (word 1019811927 0 0 0 0 0 0 0) * (word 437088687 2793040 1216270437 1411869468 1132632429 147557825 545281765 209308672) = (word 2033631162 1595579163 276192713 458987424 91020610 1408074989 974337808 373496124) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (445748256313934944) 2033631162 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2848376660319729) 1595579163 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1240367098581550893) 276192713 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1439841324963784579) 458987424 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1155072060857095531) 91020610 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (150481230742178090) 1408074989 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (556084848346005150) 974337808 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (213455481133754362) 373496124 2147483647).mpr (by norm_num)
theorem First09FoldProduct0 : (word 0 0 0 0 0 0 0 0) + (word 1019811927 0 0 0 0 0 0 0) * (word 437088687 2793040 1216270437 1411869468 1132632429 147557825 545281765 209308672) = (word 1879066067 439847514 1952227566 476231328 1382589409 523075674 150943813 1517356353) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (445748256159369849) 1879066067 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2848375504588080) 439847514 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1240367098110102099) 1952227566 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1439841322833544836) 476231328 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1155072060001180683) 1382589409 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (150481229857178775) 523075674 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (556084847522611155) 150943813 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (213455480130130944) 1517356353 2147483647).mpr (by norm_num)
theorem First09FoldMinus0 : (word 154565095 1155731649 471448794 2130239743 855914848 884999315 823393995 1003623418) - (word 1879066067 439847514 1952227566 476231328 1382589409 523075674 150943813 1517356353) = (word 422982675 715884135 666704875 1654008415 1620809086 361923641 672450182 1633750712) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-1724500972) 422982675 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (715884135) 715884135 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1480778772) 666704875 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1654008415) 1654008415 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-526674561) 1620809086 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (361923641) 361923641 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (672450182) 672450182 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-513732935) 1633750712 2147483647).mpr (by norm_num)
theorem First09FoldPlus1 : (word 92210722 1647537476 862960083 692802549 933619529 424749853 398148819 870232890) + (word 1019811927 0 0 0 0 0 0 0) * (word 1875323904 1158980199 2142113505 2085967716 1951064656 2026317408 409081660 660735850) = (word 1868821190 320698864 273092319 856472976 1784290883 726880108 1827607494 63896359) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1912477684379613730) 1868821190 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1181941831744570949) 320698864 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2184552902249734218) 273092319 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2127294756806551281) 856472976 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1989719007470571641) 1784290883 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2066462660990875069) 726880108 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (417186356383107639) 1827607494 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (673826301296715840) 63896359 2147483647).mpr (by norm_num)
theorem First09FoldProduct1 : (word 0 0 0 0 0 0 0 0) + (word 1019811927 0 0 0 0 0 0 0) * (word 1875323904 1158980199 2142113505 2085967716 1951064656 2026317408 409081660 660735850) = (word 1776610468 820645035 1557615883 163670427 850671354 302130255 1429458675 1341147116) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1912477684287403008) 1776610468 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1181941830097033473) 820645035 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2184552901386774135) 1557615883 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2127294756113748732) 163670427 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1989719006536952112) 850671354 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2066462660566125216) 302130255 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (417186355984958820) 1429458675 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (673826300426482950) 1341147116 2147483647).mpr (by norm_num)
theorem First09FoldMinus1 : (word 92210722 1647537476 862960083 692802549 933619529 424749853 398148819 870232890) - (word 1776610468 820645035 1557615883 163670427 850671354 302130255 1429458675 1341147116) = (word 463083901 826892441 1452827847 529132122 82948175 122619598 1116173791 1676569421) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-1684399746) 463083901 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (826892441) 826892441 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-694655800) 1452827847 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (529132122) 529132122 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (82948175) 82948175 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (122619598) 122619598 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1031309856) 1116173791 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-470914226) 1676569421 2147483647).mpr (by norm_num)
theorem First09FoldEvaluation0 : (word 2033631162 1595579163 276192713 458987424 91020610 1408074989 974337808 373496124) + (word 281408500 0 0 0 0 0 0 0) * (word 1868821190 320698864 273092319 856472976 1784290883 726880108 1827607494 63896359) = (word 1155717355 1780671205 1795900819 1106280313 1971981130 394405526 593189843 1702052509) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (525902169879746162) 1155717355 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (90247387865523163) 1780671205 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (76850500127504213) 1795900819 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (241018775925683424) 1106280313 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (502114621039726110) 1971981130 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (204550242280192989) 394405526 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (514304284449636808) 593189843 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17980978915147624) 1702052509 2147483647).mpr (by norm_num)
theorem First09FoldEvalProduct1 : (word 0 0 0 0 0 0 0 0) + (word 281408500 0 0 0 0 0 0 0) * (word 1868821190 320698864 273092319 856472976 1784290883 726880108 1827607494 63896359) = (word 1269569840 185092042 1519708106 647292889 1880960520 1133814184 1766335682 1328556385) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (525902167846115000) 1269569840 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (90247386269944000) 185092042 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (76850499851311500) 1519708106 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (241018775466696000) 647292889 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (502114620948705500) 1880960520 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (204550240872118000) 1133814184 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (514304283475299000) 1766335682 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17980978541651500) 1328556385 2147483647).mpr (by norm_num)
theorem First09FoldEvaluation1 : (word 2033631162 1595579163 276192713 458987424 91020610 1408074989 974337808 373496124) - (word 1269569840 185092042 1519708106 647292889 1880960520 1133814184 1766335682 1328556385) = (word 764061322 1410487121 903968254 1959178182 357543737 274260805 1355485773 1192423386) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (764061322) 764061322 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1410487121) 1410487121 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1243515393) 903968254 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-188305465) 1959178182 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1789939910) 357543737 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (274260805) 274260805 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-791997874) 1355485773 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-955060261) 1192423386 2147483647).mpr (by norm_num)
theorem First09FoldEvaluation2 : (word 422982675 715884135 666704875 1654008415 1620809086 361923641 672450182 1633750712) + (word 1866075147 0 0 0 0 0 0 0) * (word 463083901 826892441 1452827847 529132122 82948175 122619598 1116173791 1676569421) = (word 324357881 500683938 1851273488 1850432237 578007491 2102349688 2093149942 1659853188) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (864149359054891122) 324357881 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1543043434108147962) 500683938 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2711085938822923384) 1851273488 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (987400303997580349) 1850432237 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (154787529477315811) 578007491 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (228817384724854547) 2102349688 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2082864171790322459) 2093149942 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3128604530382030599) 1659853188 2147483647).mpr (by norm_num)
theorem First09FoldEvalProduct3 : (word 0 0 0 0 0 0 0 0) + (word 1866075147 0 0 0 0 0 0 0) * (word 463083901 826892441 1452827847 529132122 82948175 122619598 1116173791 1676569421) = (word 2048858853 1932283450 1184568613 196423822 1104682052 1740426047 1420699760 26102476) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (864149358631908447) 2048858853 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1543043433392263827) 1932283450 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2711085938156218509) 1184568613 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (987400302343571934) 196423822 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (154787527856506725) 1104682052 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (228817384362930906) 1740426047 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2082864171117872277) 1420699760 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3128604528748279887) 26102476 2147483647).mpr (by norm_num)
theorem First09FoldEvaluation3 : (word 422982675 715884135 666704875 1654008415 1620809086 361923641 672450182 1633750712) - (word 2048858853 1932283450 1184568613 196423822 1104682052 1740426047 1420699760 26102476) = (word 521607469 931084332 1629619909 1457584593 516127034 768981241 1399234069 1607648236) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-1625876178) 521607469 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1216399315) 931084332 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-517863738) 1629619909 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1457584593) 1457584593 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (516127034) 516127034 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1378502406) 768981241 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-748249578) 1399234069 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1607648236) 1607648236 2147483647).mpr (by norm_num)
theorem First09FoldNegY : -(word 281408500 0 0 0 0 0 0 0) = (word 1866075147 0 0 0 0 0 0 0) := by
  ext <;> norm_num [word]
  exact (ZMod.intCast_eq_intCast_iff' (-281408500) 1866075147 2147483647).mpr (by norm_num)
theorem First09FoldEvaluation : FirstFold.fibreEvaluate ⟨252643,by omega⟩ First09FoldCoefficients = First09FoldFibre := by
  unfold FirstFold.fibreEvaluate
  rw [FirstGeometry09X,FirstGeometry09Y,First09FoldNegY]
  unfold First09FoldCoefficients
  rw [radix4_evaluate_normalized,First09FoldPlus0,First09FoldPlus1]
  have p0 : (word 1019811927 0 0 0 0 0 0 0) * (word 437088687 2793040 1216270437 1411869468 1132632429 147557825 545281765 209308672) = (word 1879066067 439847514 1952227566 476231328 1382589409 523075674 150943813 1517356353) := by simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using First09FoldProduct0
  have p1 : (word 1019811927 0 0 0 0 0 0 0) * (word 1875323904 1158980199 2142113505 2085967716 1951064656 2026317408 409081660 660735850) = (word 1776610468 820645035 1557615883 163670427 850671354 302130255 1429458675 1341147116) := by simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using First09FoldProduct1
  rw [p0,p1,First09FoldMinus0,First09FoldMinus1]
  have ep1 : (word 281408500 0 0 0 0 0 0 0) * (word 1868821190 320698864 273092319 856472976 1784290883 726880108 1827607494 63896359) = (word 1269569840 185092042 1519708106 647292889 1880960520 1133814184 1766335682 1328556385) := by simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using First09FoldEvalProduct1
  have ep3 : (word 1866075147 0 0 0 0 0 0 0) * (word 463083901 826892441 1452827847 529132122 82948175 122619598 1116173791 1676569421) = (word 2048858853 1932283450 1184568613 196423822 1104682052 1740426047 1420699760 26102476) := by simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using First09FoldEvalProduct3
  rw [First09FoldEvaluation0,First09FoldEvaluation2,ep1,ep3,First09FoldEvaluation1,First09FoldEvaluation3]
  rfl
theorem First09FoldHornerCell3 : (word 1875323904 1158980199 2142113505 2085967716 1951064656 2026317408 409081660 660735850) + (word 1361318910 364259840 1651809092 932083656 895105837 2013534656 171579535 1818913953) * (word 0 0 0 0 0 0 0 0) = (word 1875323904 1158980199 2142113505 2085967716 1951064656 2026317408 409081660 660735850) := by
  exact horner_zero_cell _ _
theorem First09FoldHornerCell2 : (word 437088687 2793040 1216270437 1411869468 1132632429 147557825 545281765 209308672) + (word 1361318910 364259840 1651809092 932083656 895105837 2013534656 171579535 1818913953) * (word 1875323904 1158980199 2142113505 2085967716 1951064656 2026317408 409081660 660735850) = (word 574081365 1183085163 865432060 396490770 1162474318 1687340826 1627991074 961479480) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-14065349899602617403) 574081365 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21047478336995270230) 1183085163 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1280691353509868035) 865432060 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13607905415264205902) 396490770 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-11197634046792962818) 1162474318 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16369683746543709649) 1687340826 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2418767972380471949) 1627991074 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16004420979603849993) 961479480 2147483647).mpr (by norm_num)
theorem First09FoldHornerCell1 : (word 92210722 1647537476 862960083 692802549 933619529 424749853 398148819 870232890) + (word 1361318910 364259840 1651809092 932083656 895105837 2013534656 171579535 1818913953) * (word 574081365 1183085163 865432060 396490770 1162474318 1687340826 1627991074 961479480) = (word 597939017 1088060836 594005876 1135761703 617805993 1425733551 344965639 144236613) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-12230526847093640696) 597939017 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15539574841992227752) 1088060836 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-7542922705461084177) 594005876 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11978119435651952849) 1135761703 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3207714222182291752) 617805993 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15651190968455172390) 1425733551 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (136305400214929395) 344965639 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9117256651580825350) 144236613 2147483647).mpr (by norm_num)
theorem First09FoldHornerCell0 : (word 154565095 1155731649 471448794 2130239743 855914848 884999315 823393995 1003623418) + (word 1361318910 364259840 1651809092 932083656 895105837 2013534656 171579535 1818913953) * (word 597939017 1088060836 594005876 1135761703 617805993 1425733551 344965639 144236613) = (word 568000494 535208289 1415406463 58628665 2144036003 7397417 413846292 1102567936) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-9296883914806831804) 568000494 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8396223143292428402) 535208289 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3007866479059562303) 1415406463 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7738517324863709492) 58628665 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-6226156748854860340) 2144036003 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6485478174614276116) 7397417 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3523029102393857104) 413846292 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6739862609574903636) 1102567936 2147483647).mpr (by norm_num)
def First09FoldTail4 : List WideExact := []
theorem First09FoldHorner4 : horner Opening0Point First09FoldTail4 = (word 0 0 0 0 0 0 0 0) := by rfl
def First09FoldTail3 : List WideExact := (word 1875323904 1158980199 2142113505 2085967716 1951064656 2026317408 409081660 660735850) :: First09FoldTail4
theorem First09FoldHorner3 : horner Opening0Point First09FoldTail3 = (word 1875323904 1158980199 2142113505 2085967716 1951064656 2026317408 409081660 660735850) := by
  rw [First09FoldTail3]
  exact horner_step _ _ _ _ _ First09FoldHorner4 First09FoldHornerCell3
def First09FoldTail2 : List WideExact := (word 437088687 2793040 1216270437 1411869468 1132632429 147557825 545281765 209308672) :: First09FoldTail3
theorem First09FoldHorner2 : horner Opening0Point First09FoldTail2 = (word 574081365 1183085163 865432060 396490770 1162474318 1687340826 1627991074 961479480) := by
  rw [First09FoldTail2]
  exact horner_step _ _ _ _ _ First09FoldHorner3 First09FoldHornerCell2
def First09FoldTail1 : List WideExact := (word 92210722 1647537476 862960083 692802549 933619529 424749853 398148819 870232890) :: First09FoldTail2
theorem First09FoldHorner1 : horner Opening0Point First09FoldTail1 = (word 597939017 1088060836 594005876 1135761703 617805993 1425733551 344965639 144236613) := by
  rw [First09FoldTail1]
  exact horner_step _ _ _ _ _ First09FoldHorner2 First09FoldHornerCell1
def First09FoldTail0 : List WideExact := (word 154565095 1155731649 471448794 2130239743 855914848 884999315 823393995 1003623418) :: First09FoldTail1
theorem First09FoldHorner0 : horner Opening0Point First09FoldTail0 = (word 568000494 535208289 1415406463 58628665 2144036003 7397417 413846292 1102567936) := by
  rw [First09FoldTail0]
  exact horner_step _ _ _ _ _ First09FoldHorner1 First09FoldHornerCell0
theorem First09FoldSpine : List.ofFn First09FoldCoefficients = First09FoldTail0 := by rfl
attribute [local irreducible] word Opening0Point PinnedGamma
theorem First09FoldActual : FirstFold.foldWord Opening0Point
    (TwoFoldExtraction.batchedWord (LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
      (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2) PinnedGamma)
    (pinnedQueries ⟨9,by omega⟩) = (words pinnedParsed pinnedQueries).final (pinnedQueries ⟨9,by omega⟩) := by
  have hc := first_channels _ (⟨252643,by omega⟩ : Fin 262144) First09FoldCoefficients (First09FoldWords.trans First09FoldEvaluation.symm)
  change FirstFold.foldWord Opening0Point _ (⟨252643,by omega⟩ : Fin 262144) = _
  rw [first_curve_horner _ _ _ _ hc,First09FoldSpine,First09FoldHorner0]
  have hv := congrFun Second09Fibre (3 : Fin 4)
  exact hv.symm
#print axioms First09FoldWords
#print axioms First09FoldEvaluation
#print axioms First09FoldActual
end AspisRefine.PinnedArithmetic
