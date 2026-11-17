import AspisPinnedFirst12Slot0
import AspisPinnedFirst12Slot1
import AspisPinnedFirst12Slot2
import AspisPinnedFirst12Slot3
import AspisPinnedFirstGeometry12
import AspisPinnedSecondValue12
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
def First12FoldCoefficients : Fin 4 → WideExact := ![(word 519896753 1657370076 515473319 729401 1730241476 373056114 1146131541 1607896640),(word 1023997610 537230715 1342329197 1978845386 1580228819 1234161665 1638377634 1978972773),(word 400709324 2031055863 2062134443 1470024737 788396464 605209699 456625758 732579396),(word 307110133 1039571805 840011441 567859543 787799789 1493099995 1241064897 1429843314)]
def First12FoldFibre : Fin 4 → WideExact := ![(word 2131634788 1490779237 1567029635 1161040601 83748141 746822377 750649888 274143816),(word 1298805772 85647717 1920014712 1957827318 922784666 1109049532 764807576 1149146094),(word 269075899 975440882 1504006898 1475948167 398547699 657431101 270868447 386321542),(word 527554200 1930128821 1365809325 1850552459 1220918104 1126405093 650716606 327007814)]
theorem First12FoldWords : FirstFold.fibre
    (TwoFoldExtraction.batchedWord (LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
      (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2) PinnedGamma)
    ⟨219971,by omega⟩ = First12FoldFibre := by
  funext t
  fin_cases t
  · exact First12Slot0Actual
  · exact First12Slot1Actual
  · exact First12Slot2Actual
  · exact First12Slot3Actual
theorem First12FoldPlus0 : (word 519896753 1657370076 515473319 729401 1730241476 373056114 1146131541 1607896640) + (word 1890884281 0 0 0 0 0 0 0) * (word 400709324 2031055863 2062134443 1470024737 788396464 605209699 456625758 732579396) = (word 1715220280 788213477 669780350 485692136 1577008227 2001677778 757728732 711644955) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (757694962521632797) 1715220280 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3840491606836959579) 788213477 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3899257604092863802) 669780350 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2779646667875188498) 485692136 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1490766482703823860) 1577008227 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1144381506920897533) 2001677778 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (863426469248041539) 757728732 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1385222866088770916) 711644955 2147483647).mpr (by norm_num)
theorem First12FoldProduct0 : (word 0 0 0 0 0 0 0 0) + (word 1890884281 0 0 0 0 0 0 0) * (word 400709324 2031055863 2062134443 1470024737 788396464 605209699 456625758 732579396) = (word 1195323527 1278327048 154307031 484962735 1994250398 1628621664 1759080838 1251231962) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (757694962001736044) 1195323527 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3840491605179589503) 1278327048 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3899257603577390483) 154307031 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2779646667874459097) 484962735 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1490766480973582384) 1994250398 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1144381506547841419) 1628621664 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (863426468101909998) 1759080838 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1385222864480874276) 1251231962 2147483647).mpr (by norm_num)
theorem First12FoldMinus0 : (word 519896753 1657370076 515473319 729401 1730241476 373056114 1146131541 1607896640) - (word 1195323527 1278327048 154307031 484962735 1994250398 1628621664 1759080838 1251231962) = (word 1472056873 379043028 361166288 1663250313 1883474725 891918097 1534534350 356664678) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-675426774) 1472056873 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (379043028) 379043028 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (361166288) 361166288 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-484233334) 1663250313 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-264008922) 1883474725 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1255565550) 891918097 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-612949297) 1534534350 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (356664678) 356664678 2147483647).mpr (by norm_num)
theorem First12FoldPlus1 : (word 1023997610 537230715 1342329197 1978845386 1580228819 1234161665 1638377634 1978972773) + (word 1890884281 0 0 0 0 0 0 0) * (word 307110133 1039571805 840011441 567859543 787799789 1493099995 1241064897 1429843314) = (word 1672764044 1688529746 2131946343 1566551729 859607108 744637547 1950378988 1579965868) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (580709724049516983) 1672764044 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1965709985582527920) 1688529746 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1588364430989388118) 2131946343 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1073756685653388969) 1566551729 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1489638239175445528) 859607108 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2823279311740840260) 744637547 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2346710107076561691) 1950378988 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2703668248714520007) 1579965868 2147483647).mpr (by norm_num)
theorem First12FoldProduct1 : (word 0 0 0 0 0 0 0 0) + (word 1890884281 0 0 0 0 0 0 0) * (word 307110133 1039571805 840011441 567859543 787799789 1493099995 1241064897 1429843314) = (word 648766434 1151299031 789617146 1735189990 1426861936 1657959529 312001354 1748476742) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (580709723025519373) 648766434 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1965709985045297205) 1151299031 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1588364429647058921) 789617146 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1073756683674543583) 1735189990 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1489638237595216709) 1426861936 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2823279310506678595) 1657959529 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2346710105438184057) 312001354 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2703668246735547234) 1748476742 2147483647).mpr (by norm_num)
theorem First12FoldMinus1 : (word 1023997610 537230715 1342329197 1978845386 1580228819 1234161665 1638377634 1978972773) - (word 648766434 1151299031 789617146 1735189990 1426861936 1657959529 312001354 1748476742) = (word 375231176 1533415331 552712051 243655396 153366883 1723685783 1326376280 230496031) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (375231176) 375231176 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-614068316) 1533415331 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (552712051) 552712051 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (243655396) 243655396 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (153366883) 153366883 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-423797864) 1723685783 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1326376280) 1326376280 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (230496031) 230496031 2147483647).mpr (by norm_num)
theorem First12FoldEvaluation0 : (word 1715220280 788213477 669780350 485692136 1577008227 2001677778 757728732 711644955) + (word 1922104497 0 0 0 0 0 0 0) * (word 1672764044 1688529746 2131946343 1566551729 859607108 744637547 1950378988 1579965868) = (word 2131634788 1490779237 1567029635 1161040601 83748141 746822377 750649888 274143816) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (3215227293107526148) 2131634788 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3245530618893081239) 1490779237 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4097823653912784821) 1567029635 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3011076123579717449) 1161040601 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1652254689516972903) 83748141 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1431271179725426637) 746822377 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3748832224446837768) 750649888 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3036859500700953351) 274143816 2147483647).mpr (by norm_num)
theorem First12FoldEvalProduct1 : (word 0 0 0 0 0 0 0 0) + (word 1922104497 0 0 0 0 0 0 0) * (word 1672764044 1688529746 2131946343 1566551729 859607108 744637547 1950378988 1579965868) = (word 416414508 702565760 897249285 675348465 654223561 892628246 2140404803 1709982508) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (3215227291392305868) 416414508 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3245530618104867762) 702565760 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4097823653243004471) 897249285 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3011076123094025313) 675348465 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1652254687939964676) 654223561 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1431271177723748859) 892628246 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3748832223689109036) 2140404803 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3036859499989308396) 1709982508 2147483647).mpr (by norm_num)
theorem First12FoldEvaluation1 : (word 1715220280 788213477 669780350 485692136 1577008227 2001677778 757728732 711644955) - (word 416414508 702565760 897249285 675348465 654223561 892628246 2140404803 1709982508) = (word 1298805772 85647717 1920014712 1957827318 922784666 1109049532 764807576 1149146094) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1298805772) 1298805772 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (85647717) 85647717 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-227468935) 1920014712 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-189656329) 1957827318 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (922784666) 922784666 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1109049532) 1109049532 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1382676071) 764807576 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-998337553) 1149146094 2147483647).mpr (by norm_num)
theorem First12FoldEvaluation2 : (word 1472056873 379043028 361166288 1663250313 1883474725 891918097 1534534350 356664678) + (word 225379150 0 0 0 0 0 0 0) * (word 375231176 1533415331 552712051 243655396 153366883 1723685783 1326376280 230496031) = (word 269075899 975440882 1504006898 1475948167 398547699 657431101 270868447 386321542) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (84569284972437273) 269075899 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (345599844276791678) 975440882 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (124569772610302938) 1504006898 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (54914847706643713) 1475948167 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (34565699612164175) 398547699 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (388482837531542547) 657431101 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (298937560101096350) 270868447 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (51948999901818328) 386321542 2147483647).mpr (by norm_num)
theorem First12FoldEvalProduct3 : (word 0 0 0 0 0 0 0 0) + (word 225379150 0 0 0 0 0 0 0) * (word 375231176 1533415331 552712051 243655396 153366883 1723685783 1326376280 230496031) = (word 944502673 596397854 1142840610 1960181501 662556621 1912996651 883817744 29656864) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (84569283500380400) 944502673 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (345599843897748650) 596397854 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (124569772249136650) 1142840610 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (54914846043393400) 1960181501 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (34565697728689450) 662556621 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (388482836639624450) 1912996651 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (298937558566562000) 883817744 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (51948999545153650) 29656864 2147483647).mpr (by norm_num)
theorem First12FoldEvaluation3 : (word 1472056873 379043028 361166288 1663250313 1883474725 891918097 1534534350 356664678) - (word 944502673 596397854 1142840610 1960181501 662556621 1912996651 883817744 29656864) = (word 527554200 1930128821 1365809325 1850552459 1220918104 1126405093 650716606 327007814) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (527554200) 527554200 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-217354826) 1930128821 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-781674322) 1365809325 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-296931188) 1850552459 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1220918104) 1220918104 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1021078554) 1126405093 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (650716606) 650716606 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (327007814) 327007814 2147483647).mpr (by norm_num)
theorem First12FoldNegY : -(word 1922104497 0 0 0 0 0 0 0) = (word 225379150 0 0 0 0 0 0 0) := by
  ext <;> norm_num [word]
  exact (ZMod.intCast_eq_intCast_iff' (-1922104497) 225379150 2147483647).mpr (by norm_num)
theorem First12FoldEvaluation : FirstFold.fibreEvaluate ⟨219971,by omega⟩ First12FoldCoefficients = First12FoldFibre := by
  unfold FirstFold.fibreEvaluate
  rw [FirstGeometry12X,FirstGeometry12Y,First12FoldNegY]
  unfold First12FoldCoefficients
  rw [radix4_evaluate_normalized,First12FoldPlus0,First12FoldPlus1]
  have p0 : (word 1890884281 0 0 0 0 0 0 0) * (word 400709324 2031055863 2062134443 1470024737 788396464 605209699 456625758 732579396) = (word 1195323527 1278327048 154307031 484962735 1994250398 1628621664 1759080838 1251231962) := by simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using First12FoldProduct0
  have p1 : (word 1890884281 0 0 0 0 0 0 0) * (word 307110133 1039571805 840011441 567859543 787799789 1493099995 1241064897 1429843314) = (word 648766434 1151299031 789617146 1735189990 1426861936 1657959529 312001354 1748476742) := by simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using First12FoldProduct1
  rw [p0,p1,First12FoldMinus0,First12FoldMinus1]
  have ep1 : (word 1922104497 0 0 0 0 0 0 0) * (word 1672764044 1688529746 2131946343 1566551729 859607108 744637547 1950378988 1579965868) = (word 416414508 702565760 897249285 675348465 654223561 892628246 2140404803 1709982508) := by simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using First12FoldEvalProduct1
  have ep3 : (word 225379150 0 0 0 0 0 0 0) * (word 375231176 1533415331 552712051 243655396 153366883 1723685783 1326376280 230496031) = (word 944502673 596397854 1142840610 1960181501 662556621 1912996651 883817744 29656864) := by simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using First12FoldEvalProduct3
  rw [First12FoldEvaluation0,First12FoldEvaluation2,ep1,ep3,First12FoldEvaluation1,First12FoldEvaluation3]
  rfl
theorem First12FoldHornerCell3 : (word 307110133 1039571805 840011441 567859543 787799789 1493099995 1241064897 1429843314) + (word 1361318910 364259840 1651809092 932083656 895105837 2013534656 171579535 1818913953) * (word 0 0 0 0 0 0 0 0) = (word 307110133 1039571805 840011441 567859543 787799789 1493099995 1241064897 1429843314) := by
  exact horner_zero_cell _ _
theorem First12FoldHornerCell2 : (word 400709324 2031055863 2062134443 1470024737 788396464 605209699 456625758 732579396) + (word 1361318910 364259840 1651809092 932083656 895105837 2013534656 171579535 1818913953) * (word 307110133 1039571805 840011441 567859543 787799789 1493099995 1241064897 1429843314) = (word 1709176365 595662680 659275058 1158521459 230727926 1565299398 1995126934 1479032688) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-14130587202520624492) 1709176365 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12414238256754892670) 595662680 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-9104613280676059063) 659275058 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8622815162249304329) 1158521459 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-6776673851647997211) 230727926 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13984854792948954134) 1565299398 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1151452204500989965) 1995126934 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8535816990109834951) 1479032688 2147483647).mpr (by norm_num)
theorem First12FoldHornerCell1 : (word 1023997610 537230715 1342329197 1978845386 1580228819 1234161665 1638377634 1978972773) + (word 1361318910 364259840 1651809092 932083656 895105837 2013534656 171579535 1818913953) * (word 1709176365 595662680 659275058 1158521459 230727926 1565299398 1995126934 1479032688) = (word 1758634740 1486168885 1222465592 430674982 1366360019 1074645383 742268740 292015445) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-14429059110537313128) 1758634740 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14557941040641523381) 1486168885 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-8780308739353661239) 1222465592 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11677529964123372768) 430674982 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-5780515399235663849) 1366360019 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17513733496839027166) 1074645383 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1433421314025639565) 742268740 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11116334053993578361) 292015445 2147483647).mpr (by norm_num)
theorem First12FoldHornerCell0 : (word 519896753 1657370076 515473319 729401 1730241476 373056114 1146131541 1607896640) + (word 1361318910 364259840 1651809092 932083656 895105837 2013534656 171579535 1818913953) * (word 1758634740 1486168885 1222465592 430674982 1366360019 1074645383 742268740 292015445) = (word 1509009753 1019170072 265129103 1836435529 421686664 917762589 810258029 228984624) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4475704049560489064) 1509009753 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15190742421552928150) 1019170072 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-121628366784838331) 265129103 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11235438540892221601) 1836435529 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2660766271532150992) 421686664 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14155618504317745675) 917762589 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-15009026539113552) 810258029 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10017353656138756871) 228984624 2147483647).mpr (by norm_num)
def First12FoldTail4 : List WideExact := []
theorem First12FoldHorner4 : horner Opening0Point First12FoldTail4 = (word 0 0 0 0 0 0 0 0) := by rfl
def First12FoldTail3 : List WideExact := (word 307110133 1039571805 840011441 567859543 787799789 1493099995 1241064897 1429843314) :: First12FoldTail4
theorem First12FoldHorner3 : horner Opening0Point First12FoldTail3 = (word 307110133 1039571805 840011441 567859543 787799789 1493099995 1241064897 1429843314) := by
  rw [First12FoldTail3]
  exact horner_step _ _ _ _ _ First12FoldHorner4 First12FoldHornerCell3
def First12FoldTail2 : List WideExact := (word 400709324 2031055863 2062134443 1470024737 788396464 605209699 456625758 732579396) :: First12FoldTail3
theorem First12FoldHorner2 : horner Opening0Point First12FoldTail2 = (word 1709176365 595662680 659275058 1158521459 230727926 1565299398 1995126934 1479032688) := by
  rw [First12FoldTail2]
  exact horner_step _ _ _ _ _ First12FoldHorner3 First12FoldHornerCell2
def First12FoldTail1 : List WideExact := (word 1023997610 537230715 1342329197 1978845386 1580228819 1234161665 1638377634 1978972773) :: First12FoldTail2
theorem First12FoldHorner1 : horner Opening0Point First12FoldTail1 = (word 1758634740 1486168885 1222465592 430674982 1366360019 1074645383 742268740 292015445) := by
  rw [First12FoldTail1]
  exact horner_step _ _ _ _ _ First12FoldHorner2 First12FoldHornerCell1
def First12FoldTail0 : List WideExact := (word 519896753 1657370076 515473319 729401 1730241476 373056114 1146131541 1607896640) :: First12FoldTail1
theorem First12FoldHorner0 : horner Opening0Point First12FoldTail0 = (word 1509009753 1019170072 265129103 1836435529 421686664 917762589 810258029 228984624) := by
  rw [First12FoldTail0]
  exact horner_step _ _ _ _ _ First12FoldHorner1 First12FoldHornerCell0
theorem First12FoldSpine : List.ofFn First12FoldCoefficients = First12FoldTail0 := by rfl
attribute [local irreducible] word Opening0Point PinnedGamma
theorem First12FoldActual : FirstFold.foldWord Opening0Point
    (TwoFoldExtraction.batchedWord (LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
      (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2) PinnedGamma)
    (pinnedQueries ⟨12,by omega⟩) = (words pinnedParsed pinnedQueries).final (pinnedQueries ⟨12,by omega⟩) := by
  have hc := first_channels _ (⟨219971,by omega⟩ : Fin 262144) First12FoldCoefficients (First12FoldWords.trans First12FoldEvaluation.symm)
  change FirstFold.foldWord Opening0Point _ (⟨219971,by omega⟩ : Fin 262144) = _
  rw [first_curve_horner _ _ _ _ hc,First12FoldSpine,First12FoldHorner0]
  have hv := congrFun Second12Fibre (3 : Fin 4)
  exact hv.symm
#print axioms First12FoldWords
#print axioms First12FoldEvaluation
#print axioms First12FoldActual
end AspisRefine.PinnedArithmetic
