import AspisPinnedFirst06Slot0
import AspisPinnedFirst06Slot1
import AspisPinnedFirst06Slot2
import AspisPinnedFirst06Slot3
import AspisPinnedFirstGeometry06
import AspisPinnedSecondValue06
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
def First06FoldCoefficients : Fin 4 → WideExact := ![(word 526400323 18112541 371135196 394887952 1437804042 541809343 496182061 1617524671),(word 1003622084 185334154 1114024540 1397622256 1820033692 529377626 537634074 2110005656),(word 539601238 690015633 2099660711 1719199486 550034717 639691574 1740432874 1353860677),(word 1547147202 2131119171 1255875774 1581448853 122013404 1720273324 1625074926 1808668022)]
def First06FoldFibre : Fin 4 → WideExact := ![(word 1106373772 74962136 1323614684 479107074 593080302 2105319771 1725335802 1604977981),(word 802630262 673478568 1360062579 783510725 1777487646 1563439085 44204206 1744459693),(word 653354561 1454963164 800927505 390598566 1296808443 1733885484 1105065835 1028394592),(word 1690726344 16529943 147419663 2073819090 2083839777 1059560326 1257606048 2092266418)]
theorem First06FoldWords : FirstFold.fibre
    (TwoFoldExtraction.batchedWord (LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
      (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2) PinnedGamma)
    ⟨190760,by omega⟩ = First06FoldFibre := by
  funext t
  fin_cases t
  · exact First06Slot0Actual
  · exact First06Slot1Actual
  · exact First06Slot2Actual
  · exact First06Slot3Actual
theorem First06FoldPlus0 : (word 526400323 18112541 371135196 394887952 1437804042 541809343 496182061 1617524671) + (word 675735063 0 0 0 0 0 0 0) * (word 539601238 690015633 2099660711 1719199486 550034717 639691574 1740432874 1353860677) = (word 954502017 374220352 268096808 1705050723 1185283974 1834379428 884770004 1674718837) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (364627477081208317) 954502017 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (466267757254352420) 374220352 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1418814363197344989) 268096808 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1161723373376665570) 1705050723 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (371677745581986213) 1185283974 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (432262026599268505) 1834379428 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1176071518255843123) 884770004 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (914851131483342322) 1674718837 2147483647).mpr (by norm_num)
theorem First06FoldProduct0 : (word 0 0 0 0 0 0 0 0) + (word 675735063 0 0 0 0 0 0 0) * (word 539601238 690015633 2099660711 1719199486 550034717 639691574 1740432874 1353860677) = (word 428101694 356107811 2044445259 1310162771 1894963579 1292570085 388587943 57194166) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (364627476554807994) 428101694 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (466267757236239879) 356107811 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1418814362826209793) 2044445259 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1161723372981777618) 1310162771 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (371677744144182171) 1894963579 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (432262026057459162) 1292570085 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1176071517759661062) 388587943 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (914851129865817651) 57194166 2147483647).mpr (by norm_num)
theorem First06FoldMinus0 : (word 526400323 18112541 371135196 394887952 1437804042 541809343 496182061 1617524671) - (word 428101694 356107811 2044445259 1310162771 1894963579 1292570085 388587943 57194166) = (word 98298629 1809488377 474173584 1232208828 1690324110 1396722905 107594118 1560330505) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (98298629) 98298629 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-337995270) 1809488377 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1673310063) 474173584 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-915274819) 1232208828 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-457159537) 1690324110 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-750760742) 1396722905 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (107594118) 107594118 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1560330505) 1560330505 2147483647).mpr (by norm_num)
theorem First06FoldPlus1 : (word 1003622084 185334154 1114024540 1397622256 1820033692 529377626 537634074 2110005656) + (word 675735063 0 0 0 0 0 0 0) * (word 1547147202 2131119171 1255875774 1581448853 122013404 1720273324 1625074926 1808668022) = (word 1664708810 392911148 849059153 2121525494 115072449 1398768185 785096531 1153445989) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1045461613017365810) 1664708810 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1440071947461526927) 392911148 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (848639296378088302) 849059153 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1068640441710854995) 2121525494 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (82448737058818144) 115072449 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1162449003499737038) 1398768185 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1098120108037964412) 785096531 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1222180401902261042) 1153445989 2147483647).mpr (by norm_num)
theorem First06FoldProduct1 : (word 0 0 0 0 0 0 0 0) + (word 675735063 0 0 0 0 0 0 0) * (word 1547147202 2131119171 1255875774 1581448853 122013404 1720273324 1625074926 1808668022) = (word 661086726 207576994 1882518260 723903238 442522404 869390559 247462457 1190923980) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1045461612013743726) 661086726 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1440071947276192773) 207576994 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (848639295264063762) 1882518260 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1068640440313232739) 723903238 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (82448735238784452) 442522404 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1162449002970359412) 869390559 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1098120107500330338) 247462457 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1222180399792255386) 1190923980 2147483647).mpr (by norm_num)
theorem First06FoldMinus1 : (word 1003622084 185334154 1114024540 1397622256 1820033692 529377626 537634074 2110005656) - (word 661086726 207576994 1882518260 723903238 442522404 869390559 247462457 1190923980) = (word 342535358 2125240807 1378989927 673719018 1377511288 1807470714 290171617 919081676) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (342535358) 342535358 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-22242840) 2125240807 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-768493720) 1378989927 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (673719018) 673719018 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1377511288) 1377511288 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-340012933) 1807470714 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (290171617) 290171617 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (919081676) 919081676 2147483647).mpr (by norm_num)
theorem First06FoldEvaluation0 : (word 954502017 374220352 268096808 1705050723 1185283974 1834379428 884770004 1674718837) + (word 605453094 0 0 0 0 0 0 0) * (word 1664708810 392911148 849059153 2121525494 115072449 1398768185 785096531 1153445989) = (word 1106373772 74962136 1323614684 479107074 593080302 2105319771 1725335802 1604977981) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1007903100578060157) 1106373772 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (237889270597912264) 74962136 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (514065491440966190) 1323614684 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1284484176047229159) 479107074 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (69670971466491180) 593080302 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (846888527231393818) 2105319771 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (475339124667386918) 1725335802 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (698357444476658803) 1604977981 2147483647).mpr (by norm_num)
theorem First06FoldEvalProduct1 : (word 0 0 0 0 0 0 0 0) + (word 605453094 0 0 0 0 0 0 0) * (word 1664708810 392911148 849059153 2121525494 115072449 1398768185 785096531 1153445989) = (word 151871755 1848225431 1055517876 921539998 1555279975 270940343 840565798 2077742791) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1007903099623558140) 151871755 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (237889270223691912) 1848225431 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (514065491172869382) 1055517876 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1284484174342178436) 921539998 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (69670970281207206) 1555279975 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (846888525397014390) 270940343 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (475339123782616914) 840565798 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (698357442801939966) 2077742791 2147483647).mpr (by norm_num)
theorem First06FoldEvaluation1 : (word 954502017 374220352 268096808 1705050723 1185283974 1834379428 884770004 1674718837) - (word 151871755 1848225431 1055517876 921539998 1555279975 270940343 840565798 2077742791) = (word 802630262 673478568 1360062579 783510725 1777487646 1563439085 44204206 1744459693) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (802630262) 802630262 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1474005079) 673478568 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-787421068) 1360062579 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (783510725) 783510725 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-369996001) 1777487646 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1563439085) 1563439085 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (44204206) 44204206 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-403023954) 1744459693 2147483647).mpr (by norm_num)
theorem First06FoldEvaluation2 : (word 98298629 1809488377 474173584 1232208828 1690324110 1396722905 107594118 1560330505) + (word 1542030553 0 0 0 0 0 0 0) * (word 342535358 2125240807 1378989927 673719018 1377511288 1807470714 290171617 919081676) = (word 653354561 1454963164 800927505 390598566 1296808443 1733885484 1105065835 1028394592) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (528199987617091603) 653354561 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3277186258685864648) 1454963164 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2126444600187413215) 800927505 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1038895311125365782) 390598566 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2124164494888706374) 1296808443 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2787175066037447747) 1733885484 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (447453499135008319) 1105065835 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1417252026654777333) 1028394592 2147483647).mpr (by norm_num)
theorem First06FoldEvalProduct3 : (word 0 0 0 0 0 0 0 0) + (word 1542030553 0 0 0 0 0 0 0) * (word 342535358 2125240807 1378989927 673719018 1377511288 1807470714 290171617 919081676) = (word 555055932 1792958434 326753921 1305873385 1753967980 337162579 997471717 1615547734) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (528199987518792974) 555055932 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3277186256876376271) 1792958434 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2126444599713239631) 326753921 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1038895309893156954) 1305873385 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2124164493198382264) 1753967980 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2787175064640724842) 337162579 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (447453499027414201) 997471717 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1417252025094446828) 1615547734 2147483647).mpr (by norm_num)
theorem First06FoldEvaluation3 : (word 98298629 1809488377 474173584 1232208828 1690324110 1396722905 107594118 1560330505) - (word 555055932 1792958434 326753921 1305873385 1753967980 337162579 997471717 1615547734) = (word 1690726344 16529943 147419663 2073819090 2083839777 1059560326 1257606048 2092266418) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-456757303) 1690726344 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16529943) 16529943 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (147419663) 147419663 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-73664557) 2073819090 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-63643870) 2083839777 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1059560326) 1059560326 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-889877599) 1257606048 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-55217229) 2092266418 2147483647).mpr (by norm_num)
theorem First06FoldNegY : -(word 605453094 0 0 0 0 0 0 0) = (word 1542030553 0 0 0 0 0 0 0) := by
  ext <;> norm_num [word]
  exact (ZMod.intCast_eq_intCast_iff' (-605453094) 1542030553 2147483647).mpr (by norm_num)
theorem First06FoldEvaluation : FirstFold.fibreEvaluate ⟨190760,by omega⟩ First06FoldCoefficients = First06FoldFibre := by
  unfold FirstFold.fibreEvaluate
  rw [FirstGeometry06X,FirstGeometry06Y,First06FoldNegY]
  unfold First06FoldCoefficients
  rw [radix4_evaluate_normalized,First06FoldPlus0,First06FoldPlus1]
  have p0 : (word 675735063 0 0 0 0 0 0 0) * (word 539601238 690015633 2099660711 1719199486 550034717 639691574 1740432874 1353860677) = (word 428101694 356107811 2044445259 1310162771 1894963579 1292570085 388587943 57194166) := by simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using First06FoldProduct0
  have p1 : (word 675735063 0 0 0 0 0 0 0) * (word 1547147202 2131119171 1255875774 1581448853 122013404 1720273324 1625074926 1808668022) = (word 661086726 207576994 1882518260 723903238 442522404 869390559 247462457 1190923980) := by simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using First06FoldProduct1
  rw [p0,p1,First06FoldMinus0,First06FoldMinus1]
  have ep1 : (word 605453094 0 0 0 0 0 0 0) * (word 1664708810 392911148 849059153 2121525494 115072449 1398768185 785096531 1153445989) = (word 151871755 1848225431 1055517876 921539998 1555279975 270940343 840565798 2077742791) := by simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using First06FoldEvalProduct1
  have ep3 : (word 1542030553 0 0 0 0 0 0 0) * (word 342535358 2125240807 1378989927 673719018 1377511288 1807470714 290171617 919081676) = (word 555055932 1792958434 326753921 1305873385 1753967980 337162579 997471717 1615547734) := by simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using First06FoldEvalProduct3
  rw [First06FoldEvaluation0,First06FoldEvaluation2,ep1,ep3,First06FoldEvaluation1,First06FoldEvaluation3]
  rfl
theorem First06FoldHornerCell3 : (word 1547147202 2131119171 1255875774 1581448853 122013404 1720273324 1625074926 1808668022) + (word 1361318910 364259840 1651809092 932083656 895105837 2013534656 171579535 1818913953) * (word 0 0 0 0 0 0 0 0) = (word 1547147202 2131119171 1255875774 1581448853 122013404 1720273324 1625074926 1808668022) := by
  exact horner_zero_cell _ _
theorem First06FoldHornerCell2 : (word 539601238 690015633 2099660711 1719199486 550034717 639691574 1740432874 1353860677) + (word 1361318910 364259840 1651809092 932083656 895105837 2013534656 171579535 1818913953) * (word 1547147202 2131119171 1255875774 1581448853 122013404 1720273324 1625074926 1808668022) = (word 1313667331 937202198 703191848 52302108 1496639454 1989943275 365912743 1734101041) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-17250885722305731748) 1313667331 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17151869857798370445) 937202198 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-10939981121801217817) 703191848 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12879520743299453272) 52302108 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-13749809771260203480) 1496639454 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19862452318281722268) 1989943275 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-5519499629210514945) 365912743 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13133510894406669065) 1734101041 2147483647).mpr (by norm_num)
theorem First06FoldHornerCell1 : (word 1003622084 185334154 1114024540 1397622256 1820033692 529377626 537634074 2110005656) + (word 1361318910 364259840 1651809092 932083656 895105837 2013534656 171579535 1818913953) * (word 1313667331 937202198 703191848 52302108 1496639454 1989943275 365912743 1734101041) = (word 1723994945 1396831159 1040044202 514259022 785607948 2026856668 609223673 1453931525) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-15475757648882961806) 1723994945 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8529252489001039824) 1396831159 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-7578470369043540488) 1040044202 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6729419256424796667) 514259022 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-5864933117271455681) 785607948 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14738703145001195522) 2026856668 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-471343080467522549) 609223673 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11188921059713428267) 1453931525 2147483647).mpr (by norm_num)
theorem First06FoldHornerCell0 : (word 526400323 18112541 371135196 394887952 1437804042 541809343 496182061 1617524671) + (word 1361318910 364259840 1651809092 932083656 895105837 2013534656 171579535 1818913953) * (word 1723994945 1396831159 1040044202 514259022 785607948 2026856668 609223673 1453931525) = (word 1171302650 963217445 940681125 67124936 2079262504 1808316030 1640258479 1386900644) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-13676571332158256302) 1171302650 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10081435131540185206) 963217445 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-7041371302287795344) 940681125 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8564357495190639422) 67124936 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-8099315951474040561) 2079262504 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16560095759377508294) 1808316030 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2641228940834542811) 1640258479 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12211360196751752661) 1386900644 2147483647).mpr (by norm_num)
def First06FoldTail4 : List WideExact := []
theorem First06FoldHorner4 : horner Opening0Point First06FoldTail4 = (word 0 0 0 0 0 0 0 0) := by rfl
def First06FoldTail3 : List WideExact := (word 1547147202 2131119171 1255875774 1581448853 122013404 1720273324 1625074926 1808668022) :: First06FoldTail4
theorem First06FoldHorner3 : horner Opening0Point First06FoldTail3 = (word 1547147202 2131119171 1255875774 1581448853 122013404 1720273324 1625074926 1808668022) := by
  rw [First06FoldTail3]
  exact horner_step _ _ _ _ _ First06FoldHorner4 First06FoldHornerCell3
def First06FoldTail2 : List WideExact := (word 539601238 690015633 2099660711 1719199486 550034717 639691574 1740432874 1353860677) :: First06FoldTail3
theorem First06FoldHorner2 : horner Opening0Point First06FoldTail2 = (word 1313667331 937202198 703191848 52302108 1496639454 1989943275 365912743 1734101041) := by
  rw [First06FoldTail2]
  exact horner_step _ _ _ _ _ First06FoldHorner3 First06FoldHornerCell2
def First06FoldTail1 : List WideExact := (word 1003622084 185334154 1114024540 1397622256 1820033692 529377626 537634074 2110005656) :: First06FoldTail2
theorem First06FoldHorner1 : horner Opening0Point First06FoldTail1 = (word 1723994945 1396831159 1040044202 514259022 785607948 2026856668 609223673 1453931525) := by
  rw [First06FoldTail1]
  exact horner_step _ _ _ _ _ First06FoldHorner2 First06FoldHornerCell1
def First06FoldTail0 : List WideExact := (word 526400323 18112541 371135196 394887952 1437804042 541809343 496182061 1617524671) :: First06FoldTail1
theorem First06FoldHorner0 : horner Opening0Point First06FoldTail0 = (word 1171302650 963217445 940681125 67124936 2079262504 1808316030 1640258479 1386900644) := by
  rw [First06FoldTail0]
  exact horner_step _ _ _ _ _ First06FoldHorner1 First06FoldHornerCell0
theorem First06FoldSpine : List.ofFn First06FoldCoefficients = First06FoldTail0 := by rfl
attribute [local irreducible] word Opening0Point PinnedGamma
theorem First06FoldActual : FirstFold.foldWord Opening0Point
    (TwoFoldExtraction.batchedWord (LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
      (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2) PinnedGamma)
    (pinnedQueries ⟨6,by omega⟩) = (words pinnedParsed pinnedQueries).final (pinnedQueries ⟨6,by omega⟩) := by
  have hc := first_channels _ (⟨190760,by omega⟩ : Fin 262144) First06FoldCoefficients (First06FoldWords.trans First06FoldEvaluation.symm)
  change FirstFold.foldWord Opening0Point _ (⟨190760,by omega⟩ : Fin 262144) = _
  rw [first_curve_horner _ _ _ _ hc,First06FoldSpine,First06FoldHorner0]
  have hv := congrFun Second06Fibre (0 : Fin 4)
  exact hv.symm
#print axioms First06FoldWords
#print axioms First06FoldEvaluation
#print axioms First06FoldActual
end AspisRefine.PinnedArithmetic
