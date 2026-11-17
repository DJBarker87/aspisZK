import AspisPinnedFirst13Slot0
import AspisPinnedFirst13Slot1
import AspisPinnedFirst13Slot2
import AspisPinnedFirst13Slot3
import AspisPinnedFirstGeometry13
import AspisPinnedSecondValue13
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
def First13FoldCoefficients : Fin 4 → WideExact := ![(word 957678147 794370831 655940059 226356329 1350773174 728823698 724040927 2121034767),(word 1983005394 1506451521 98836793 1302991176 1137688090 1769014669 1670992148 1477437143),(word 710307526 1339558755 2110494754 241090616 1753883111 1583402618 476392971 988882422),(word 1367395811 1633436633 787361255 1070484912 276987078 1406183978 1194488872 203140609)]
def First13FoldFibre : Fin 4 → WideExact := ![(word 988308488 1242913822 1239043384 1955927105 1786568197 2128719637 689220187 1359985171),(word 769712434 19847638 868406952 1550210349 300374517 1406177396 1834642299 1188391375),(word 34540999 2126129107 462749248 1640754886 16015513 501318371 793715910 1477544094),(word 2038150667 1936076404 53560652 53500270 1152650822 1026563035 1726068959 163251134)]
theorem First13FoldWords : FirstFold.fibre
    (TwoFoldExtraction.batchedWord (LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
      (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2) PinnedGamma)
    ⟨216710,by omega⟩ = First13FoldFibre := by
  funext t
  fin_cases t
  · exact First13Slot0Actual
  · exact First13Slot1Actual
  · exact First13Slot2Actual
  · exact First13Slot3Actual
theorem First13FoldPlus0 : (word 957678147 794370831 655940059 226356329 1350773174 728823698 724040927 2121034767) + (word 876200294 0 0 0 0 0 0 0) * (word 710307526 1339558755 2110494754 241090616 1753883111 1583402618 476392971 988882422) = (word 879010461 631380730 1053725168 1753068727 1043471357 693706693 1261931243 1274188273) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (622371664069290791) 879010461 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1173721775755644801) 631380730 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1849216124596197735) 1053725168 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (211243668846197433) 1753068727 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1536752898850607808) 1043471357 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1387377840140793390) 693706693 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (417415661973774401) 1261931243 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (866459071008866835) 1274188273 2147483647).mpr (by norm_num)
theorem First13FoldProduct0 : (word 0 0 0 0 0 0 0 0) + (word 876200294 0 0 0 0 0 0 0) * (word 710307526 1339558755 2110494754 241090616 1753883111 1583402618 476392971 988882422) = (word 2068815961 1984493546 397785109 1526712398 1840181830 2112366642 537890316 1300637153) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (622371663111612644) 2068815961 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1173721774961273970) 1984493546 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1849216123940257676) 397785109 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (211243668619841104) 1526712398 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1536752897499834634) 1840181830 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1387377839411969692) 2112366642 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (417415661249733474) 537890316 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (866459068887832068) 1300637153 2147483647).mpr (by norm_num)
theorem First13FoldMinus0 : (word 957678147 794370831 655940059 226356329 1350773174 728823698 724040927 2121034767) - (word 2068815961 1984493546 397785109 1526712398 1840181830 2112366642 537890316 1300637153) = (word 1036345833 957360932 258154950 847127578 1658074991 763940703 186150611 820397614) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-1111137814) 1036345833 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1190122715) 957360932 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (258154950) 258154950 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1300356069) 847127578 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-489408656) 1658074991 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1383542944) 763940703 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (186150611) 186150611 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (820397614) 820397614 2147483647).mpr (by norm_num)
theorem First13FoldPlus1 : (word 1983005394 1506451521 98836793 1302991176 1137688090 1769014669 1670992148 1477437143) + (word 876200294 0 0 0 0 0 0 0) * (word 1367395811 1633436633 787361255 1070484912 276987078 1406183978 1194488872 203140609) = (word 529041514 180267897 16417250 1755795262 1051799740 745214714 1698324543 7319949) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1198112613595573828) 529041514 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1431217659571421623) 180267897 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (689886163214045763) 16417250 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (937959195919955304) 1755795262 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (242696160315489022) 1051799740 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1232098816710704201) 745214714 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1046611502497120516) 1698324543 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (177991862806576189) 7319949 2147483647).mpr (by norm_num)
theorem First13FoldProduct1 : (word 0 0 0 0 0 0 0 0) + (word 876200294 0 0 0 0 0 0 0) * (word 1367395811 1633436633 787361255 1070484912 276987078 1406183978 1194488872 203140609) = (word 693519767 821300023 2065064104 452804086 2061595297 1123683692 27332395 677366453) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1198112611612568434) 693519767 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1431217658064970102) 821300023 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (689886163115208970) 2065064104 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (937959194616964128) 452804086 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (242696159177800932) 2061595297 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1232098814941689532) 1123683692 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1046611500826128368) 27332395 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (177991861329139046) 677366453 2147483647).mpr (by norm_num)
theorem First13FoldMinus1 : (word 1983005394 1506451521 98836793 1302991176 1137688090 1769014669 1670992148 1477437143) - (word 693519767 821300023 2065064104 452804086 2061595297 1123683692 27332395 677366453) = (word 1289485627 685151498 181256336 850187090 1223576440 645330977 1643659753 800070690) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1289485627) 1289485627 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (685151498) 685151498 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1966227311) 181256336 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (850187090) 850187090 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-923907207) 1223576440 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (645330977) 645330977 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1643659753) 1643659753 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (800070690) 800070690 2147483647).mpr (by norm_num)
theorem First13FoldEvaluation0 : (word 879010461 631380730 1053725168 1753068727 1043471357 693706693 1261931243 1274188273) + (word 555983001 0 0 0 0 0 0 0) * (word 529041514 180267897 16417250 1755795262 1051799740 745214714 1698324543 7319949) = (word 988308488 1242913822 1239043384 1955927105 1786568197 2128719637 689220187 1359985171) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (294138089486313975) 988308488 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (100225886989399627) 1242913822 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9127712976892418) 1239043384 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (976192320661409989) 1955927105 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (584782776939691097) 1786568197 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (414326713772783407) 2128719637 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (944239577351024786) 689220187 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4069768486375222) 1359985171 2147483647).mpr (by norm_num)
theorem First13FoldEvalProduct1 : (word 0 0 0 0 0 0 0 0) + (word 555983001 0 0 0 0 0 0 0) * (word 529041514 180267897 16417250 1755795262 1051799740 745214714 1698324543 7319949) = (word 109298027 611533092 185318216 202858378 743096840 1435012944 1574772591 85796898) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (294138088607303514) 109298027 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (100225886358018897) 611533092 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9127711923167250) 185318216 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (976192318908341262) 202858378 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (584782775896219740) 743096840 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (414326713079076714) 1435012944 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (944239576089093543) 1574772591 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4069767212186949) 85796898 2147483647).mpr (by norm_num)
theorem First13FoldEvaluation1 : (word 879010461 631380730 1053725168 1753068727 1043471357 693706693 1261931243 1274188273) - (word 109298027 611533092 185318216 202858378 743096840 1435012944 1574772591 85796898) = (word 769712434 19847638 868406952 1550210349 300374517 1406177396 1834642299 1188391375) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (769712434) 769712434 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19847638) 19847638 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (868406952) 868406952 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1550210349) 1550210349 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (300374517) 300374517 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-741306251) 1406177396 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-312841348) 1834642299 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1188391375) 1188391375 2147483647).mpr (by norm_num)
theorem First13FoldEvaluation2 : (word 1036345833 957360932 258154950 847127578 1658074991 763940703 186150611 820397614) + (word 1591500646 0 0 0 0 0 0 0) * (word 1289485627 685151498 181256336 850187090 1223576440 645330977 1643659753 800070690) = (word 34540999 2126129107 462749248 1640754886 16015513 501318371 793715910 1477544094) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (2052217209414560875) 34540999 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1090419052632228640) 2126129107 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (288469576093748006) 462749248 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1353073303802987718) 1640754886 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1947322696348455231) 16015513 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1027044667543251845) 501318371 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2615885558889851049) 793715910 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1273313020801063354) 1477544094 2147483647).mpr (by norm_num)
theorem First13FoldEvalProduct3 : (word 0 0 0 0 0 0 0 0) + (word 1591500646 0 0 0 0 0 0 0) * (word 1289485627 685151498 181256336 850187090 1223576440 645330977 1643659753 800070690) = (word 1145678813 1168768175 204594298 793627308 505424169 1884861315 607565299 657146480) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (2052217208378215042) 1145678813 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1090419051674867708) 1168768175 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (288469575835593056) 204594298 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1353073302955860140) 793627308 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1947322694690380240) 505424169 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1027044666779311142) 1884861315 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2615885558703700438) 607565299 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1273313019980665740) 657146480 2147483647).mpr (by norm_num)
theorem First13FoldEvaluation3 : (word 1036345833 957360932 258154950 847127578 1658074991 763940703 186150611 820397614) - (word 1145678813 1168768175 204594298 793627308 505424169 1884861315 607565299 657146480) = (word 2038150667 1936076404 53560652 53500270 1152650822 1026563035 1726068959 163251134) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-109332980) 2038150667 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-211407243) 1936076404 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (53560652) 53560652 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (53500270) 53500270 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1152650822) 1152650822 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1120920612) 1026563035 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-421414688) 1726068959 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (163251134) 163251134 2147483647).mpr (by norm_num)
theorem First13FoldNegY : -(word 555983001 0 0 0 0 0 0 0) = (word 1591500646 0 0 0 0 0 0 0) := by
  ext <;> norm_num [word]
  exact (ZMod.intCast_eq_intCast_iff' (-555983001) 1591500646 2147483647).mpr (by norm_num)
theorem First13FoldEvaluation : FirstFold.fibreEvaluate ⟨216710,by omega⟩ First13FoldCoefficients = First13FoldFibre := by
  unfold FirstFold.fibreEvaluate
  rw [FirstGeometry13X,FirstGeometry13Y,First13FoldNegY]
  unfold First13FoldCoefficients
  rw [radix4_evaluate_normalized,First13FoldPlus0,First13FoldPlus1]
  have p0 : (word 876200294 0 0 0 0 0 0 0) * (word 710307526 1339558755 2110494754 241090616 1753883111 1583402618 476392971 988882422) = (word 2068815961 1984493546 397785109 1526712398 1840181830 2112366642 537890316 1300637153) := by simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using First13FoldProduct0
  have p1 : (word 876200294 0 0 0 0 0 0 0) * (word 1367395811 1633436633 787361255 1070484912 276987078 1406183978 1194488872 203140609) = (word 693519767 821300023 2065064104 452804086 2061595297 1123683692 27332395 677366453) := by simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using First13FoldProduct1
  rw [p0,p1,First13FoldMinus0,First13FoldMinus1]
  have ep1 : (word 555983001 0 0 0 0 0 0 0) * (word 529041514 180267897 16417250 1755795262 1051799740 745214714 1698324543 7319949) = (word 109298027 611533092 185318216 202858378 743096840 1435012944 1574772591 85796898) := by simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using First13FoldEvalProduct1
  have ep3 : (word 1591500646 0 0 0 0 0 0 0) * (word 1289485627 685151498 181256336 850187090 1223576440 645330977 1643659753 800070690) = (word 1145678813 1168768175 204594298 793627308 505424169 1884861315 607565299 657146480) := by simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using First13FoldEvalProduct3
  rw [First13FoldEvaluation0,First13FoldEvaluation2,ep1,ep3,First13FoldEvaluation1,First13FoldEvaluation3]
  rfl
theorem First13FoldHornerCell3 : (word 1367395811 1633436633 787361255 1070484912 276987078 1406183978 1194488872 203140609) + (word 1361318910 364259840 1651809092 932083656 895105837 2013534656 171579535 1818913953) * (word 0 0 0 0 0 0 0 0) = (word 1367395811 1633436633 787361255 1070484912 276987078 1406183978 1194488872 203140609) := by
  exact horner_zero_cell _ _
theorem First13FoldHornerCell2 : (word 710307526 1339558755 2110494754 241090616 1753883111 1583402618 476392971 988882422) + (word 1361318910 364259840 1651809092 932083656 895105837 2013534656 171579535 1818913953) * (word 1367395811 1633436633 787361255 1070484912 276987078 1406183978 1194488872 203140609) = (word 601721720 1431191265 472619442 1440620062 1149500313 366836643 1407742468 900949701) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-7662222096423393209) 601721720 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12842842320988036295) 1431191265 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3701993206143264739) 472619442 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11783643825838115547) 1440620062 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-5321497289666625847) 1149500313 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12331713773539123954) 366836643 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3488217364984907662) 1407742468 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8603582171747665398) 900949701 2147483647).mpr (by norm_num)
theorem First13FoldHornerCell1 : (word 1983005394 1506451521 98836793 1302991176 1137688090 1769014669 1670992148 1477437143) + (word 1361318910 364259840 1651809092 932083656 895105837 2013534656 171579535 1818913953) * (word 601721720 1431191265 472619442 1440620062 1149500313 366836643 1407742468 900949701) = (word 357666961 1375052831 268468720 1802660856 237751360 311208644 521021073 1578913794) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-11489367575033909645) 357666961 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17811196113661295389) 1375052831 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-5440715998409580879) 268468720 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11734209390448859500) 1802660856 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-6926523183911947128) 237751360 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10171374204893312220) 311208644 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1832625349412012887) 521021073 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6997824685100615438) 1578913794 2147483647).mpr (by norm_num)
theorem First13FoldHornerCell0 : (word 957678147 794370831 655940059 226356329 1350773174 728823698 724040927 2121034767) + (word 1361318910 364259840 1651809092 932083656 895105837 2013534656 171579535 1818913953) * (word 357666961 1375052831 268468720 1802660856 237751360 311208644 521021073 1578913794) = (word 154256655 1909662140 2105074355 874911123 1999883821 728504113 110237127 1410464981) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-15139837394269189923) 154256655 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9879544643586932406) 1909662140 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-8179474248906077262) 2105074355 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5568466069386412236) 874911123 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-13817340013966923453) 1999883821 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6400017678476065497) 728504113 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-5592358316475273651) 110237127 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6115493361699048245) 1410464981 2147483647).mpr (by norm_num)
def First13FoldTail4 : List WideExact := []
theorem First13FoldHorner4 : horner Opening0Point First13FoldTail4 = (word 0 0 0 0 0 0 0 0) := by rfl
def First13FoldTail3 : List WideExact := (word 1367395811 1633436633 787361255 1070484912 276987078 1406183978 1194488872 203140609) :: First13FoldTail4
theorem First13FoldHorner3 : horner Opening0Point First13FoldTail3 = (word 1367395811 1633436633 787361255 1070484912 276987078 1406183978 1194488872 203140609) := by
  rw [First13FoldTail3]
  exact horner_step _ _ _ _ _ First13FoldHorner4 First13FoldHornerCell3
def First13FoldTail2 : List WideExact := (word 710307526 1339558755 2110494754 241090616 1753883111 1583402618 476392971 988882422) :: First13FoldTail3
theorem First13FoldHorner2 : horner Opening0Point First13FoldTail2 = (word 601721720 1431191265 472619442 1440620062 1149500313 366836643 1407742468 900949701) := by
  rw [First13FoldTail2]
  exact horner_step _ _ _ _ _ First13FoldHorner3 First13FoldHornerCell2
def First13FoldTail1 : List WideExact := (word 1983005394 1506451521 98836793 1302991176 1137688090 1769014669 1670992148 1477437143) :: First13FoldTail2
theorem First13FoldHorner1 : horner Opening0Point First13FoldTail1 = (word 357666961 1375052831 268468720 1802660856 237751360 311208644 521021073 1578913794) := by
  rw [First13FoldTail1]
  exact horner_step _ _ _ _ _ First13FoldHorner2 First13FoldHornerCell1
def First13FoldTail0 : List WideExact := (word 957678147 794370831 655940059 226356329 1350773174 728823698 724040927 2121034767) :: First13FoldTail1
theorem First13FoldHorner0 : horner Opening0Point First13FoldTail0 = (word 154256655 1909662140 2105074355 874911123 1999883821 728504113 110237127 1410464981) := by
  rw [First13FoldTail0]
  exact horner_step _ _ _ _ _ First13FoldHorner1 First13FoldHornerCell0
theorem First13FoldSpine : List.ofFn First13FoldCoefficients = First13FoldTail0 := by rfl
attribute [local irreducible] word Opening0Point PinnedGamma
theorem First13FoldActual : FirstFold.foldWord Opening0Point
    (TwoFoldExtraction.batchedWord (LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
      (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2) PinnedGamma)
    (pinnedQueries ⟨13,by omega⟩) = (words pinnedParsed pinnedQueries).final (pinnedQueries ⟨13,by omega⟩) := by
  have hc := first_channels _ (⟨216710,by omega⟩ : Fin 262144) First13FoldCoefficients (First13FoldWords.trans First13FoldEvaluation.symm)
  change FirstFold.foldWord Opening0Point _ (⟨216710,by omega⟩ : Fin 262144) = _
  rw [first_curve_horner _ _ _ _ hc,First13FoldSpine,First13FoldHorner0]
  have hv := congrFun Second13Fibre (2 : Fin 4)
  exact hv.symm
#print axioms First13FoldWords
#print axioms First13FoldEvaluation
#print axioms First13FoldActual
end AspisRefine.PinnedArithmetic
