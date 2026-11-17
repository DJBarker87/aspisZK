import AspisPinnedFirst01Slot0
import AspisPinnedFirst01Slot1
import AspisPinnedFirst01Slot2
import AspisPinnedFirst01Slot3
import AspisPinnedFirstGeometry01
import AspisPinnedSecondValue01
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
def First01FoldCoefficients : Fin 4 → WideExact := ![(word 741475357 759262354 1866332457 1957997633 2040802111 742799381 1077379250 58903743),(word 928790229 2082184008 679779680 1287498988 198427496 600340129 2089157675 1313751429),(word 1757696399 1652525221 1537003543 949045504 1604279797 1160414154 959183655 1953093598),(word 1763498219 756309317 1423904893 885146813 1057190819 1788636206 314367811 759825749)]
def First01FoldFibre : Fin 4 → WideExact := ![(word 1721220438 929828165 934664940 1526418954 1655759341 1186299533 1817894429 1393164954),(word 85725837 948368208 58967802 859702647 280594759 77594828 1608290150 428297800),(word 856995704 128340458 1248417011 1055493769 981103753 656960858 1906677287 1185086691),(word 301959449 1030512585 928312781 95407868 950783297 1050342305 1124138781 1524032821)]
theorem First01FoldWords : FirstFold.fibre
    (TwoFoldExtraction.batchedWord (LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
      (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2) PinnedGamma)
    ⟨143612,by omega⟩ = First01FoldFibre := by
  funext t
  fin_cases t
  · exact First01Slot0Actual
  · exact First01Slot1Actual
  · exact First01Slot2Actual
  · exact First01Slot3Actual
theorem First01FoldPlus0 : (word 741475357 759262354 1866332457 1957997633 2040802111 742799381 1077379250 58903743) + (word 1574952583 0 0 0 0 0 0 0) * (word 1757696399 1652525221 1537003543 949045504 1604279797 1160414154 959183655 1953093598) = (word 1977214961 2012840010 496816371 119318977 968177050 1705689004 639350466 910731377) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (2768288484476323974) 1977214961 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2602648866045858197) 2012840010 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2420707701994334026) 496816371 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1494701669867334465) 119318977 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2526664612180667762) 968177050 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1827597269934859163) 1705689004 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1510668776091010115) 639350466 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3076029807069767377) 910731377 2147483647).mpr (by norm_num)
theorem First01FoldProduct0 : (word 0 0 0 0 0 0 0 0) + (word 1574952583 0 0 0 0 0 0 0) * (word 1757696399 1652525221 1537003543 949045504 1604279797 1160414154 959183655 1953093598) = (word 1235739604 1253577656 777967561 308804991 1074858586 962889623 1709454863 851827634) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (2768288483734848617) 1235739604 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2602648865286595843) 1253577656 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2420707700128001569) 777967561 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1494701667909336832) 308804991 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2526664610139865651) 1074858586 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1827597269192059782) 962889623 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1510668775013630865) 1709454863 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3076029807010863634) 851827634 2147483647).mpr (by norm_num)
theorem First01FoldMinus0 : (word 741475357 759262354 1866332457 1957997633 2040802111 742799381 1077379250 58903743) - (word 1235739604 1253577656 777967561 308804991 1074858586 962889623 1709454863 851827634) = (word 1653219400 1653168345 1088364896 1649192642 965943525 1927393405 1515408034 1354559756) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-494264247) 1653219400 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-494315302) 1653168345 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1088364896) 1088364896 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1649192642) 1649192642 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (965943525) 965943525 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-220090242) 1927393405 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-632075613) 1515408034 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-792923891) 1354559756 2147483647).mpr (by norm_num)
theorem First01FoldPlus1 : (word 928790229 2082184008 679779680 1287498988 198427496 600340129 2089157675 1313751429) + (word 1574952583 0 0 0 0 0 0 0) * (word 1763498219 756309317 1423904893 885146813 1057190819 1788636206 314367811 759825749) = (word 1249522012 1541751881 1586771825 1193295541 1696649201 1113031513 131521112 137938154) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (2777426076058739906) 1249522012 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1191151314438299819) 1541751881 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2242582689856468299) 1586771825 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1394064260756066967) 1193295541 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1665025411306362973) 1696649201 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2817017213287360227) 1113031513 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (495114398035663488) 131521112 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1196689527331211096) 137938154 2147483647).mpr (by norm_num)
theorem First01FoldProduct1 : (word 0 0 0 0 0 0 0 0) + (word 1574952583 0 0 0 0 0 0 0) * (word 1763498219 756309317 1423904893 885146813 1057190819 1788636206 314367811 759825749) = (word 320731783 1607051520 906992145 2053280200 1498221705 512691384 189847084 971670372) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (2777426075129949677) 320731783 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1191151312356115811) 1607051520 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2242582689176688619) 906992145 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1394064259468567979) 2053280200 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1665025411107935477) 1498221705 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2817017212687020098) 512691384 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (495114395946505813) 189847084 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1196689526017459667) 971670372 2147483647).mpr (by norm_num)
theorem First01FoldMinus1 : (word 928790229 2082184008 679779680 1287498988 198427496 600340129 2089157675 1313751429) - (word 320731783 1607051520 906992145 2053280200 1498221705 512691384 189847084 971670372) = (word 608058446 475132488 1920271182 1381702435 847689438 87648745 1899310591 342081057) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (608058446) 608058446 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (475132488) 475132488 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-227212465) 1920271182 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-765781212) 1381702435 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1299794209) 847689438 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (87648745) 87648745 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1899310591) 1899310591 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (342081057) 342081057 2147483647).mpr (by norm_num)
theorem First01FoldEvaluation0 : (word 1977214961 2012840010 496816371 119318977 968177050 1705689004 639350466 910731377) + (word 90144755 0 0 0 0 0 0 0) * (word 1249522012 1541751881 1586771825 1193295541 1696649201 1113031513 131521112 137938154) = (word 1721220438 929828165 934664940 1526418954 1655759341 1186299533 1817894429 1393164954) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (112637857616062021) 1721220438 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (138980847596374165) 929828165 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (143039157902344246) 934664940 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (107569334305356432) 1526418954 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (152944027513267805) 1655759341 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (100333954752353319) 1186299533 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11855939057918026) 1817894429 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12434402008213647) 1393164954 2147483647).mpr (by norm_num)
theorem First01FoldEvalProduct1 : (word 0 0 0 0 0 0 0 0) + (word 90144755 0 0 0 0 0 0 0) * (word 1249522012 1541751881 1586771825 1193295541 1696649201 1113031513 131521112 137938154) = (word 1891489124 1064471802 437848569 1407099977 687582291 1628094176 1178543963 482433577) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (112637855638847060) 1891489124 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (138980845583534155) 1064471802 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (143039157405527875) 437848569 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (107569334186037455) 1407099977 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (152944026545090755) 687582291 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (100333953046664315) 1628094176 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11855938418567560) 1178543963 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12434401097482270) 482433577 2147483647).mpr (by norm_num)
theorem First01FoldEvaluation1 : (word 1977214961 2012840010 496816371 119318977 968177050 1705689004 639350466 910731377) - (word 1891489124 1064471802 437848569 1407099977 687582291 1628094176 1178543963 482433577) = (word 85725837 948368208 58967802 859702647 280594759 77594828 1608290150 428297800) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (85725837) 85725837 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (948368208) 948368208 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (58967802) 58967802 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1287781000) 859702647 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (280594759) 280594759 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (77594828) 77594828 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-539193497) 1608290150 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (428297800) 428297800 2147483647).mpr (by norm_num)
theorem First01FoldEvaluation2 : (word 1653219400 1653168345 1088364896 1649192642 965943525 1927393405 1515408034 1354559756) + (word 2057338892 0 0 0 0 0 0 0) * (word 608058446 475132488 1920271182 1381702435 847689438 87648745 1899310591 342081057) = (word 856995704 128340458 1248417011 1055493769 981103753 656960858 1906677287 1185086691) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1250982291218101232) 856995704 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (977508548068291641) 128340458 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3950648587003775240) 1248417011 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2842630158345794662) 1055493769 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1743984450100966221) 981103753 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (180323173850883945) 656960858 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3907525548367213206) 1906677287 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (703776664137128600) 1185086691 2147483647).mpr (by norm_num)
theorem First01FoldEvalProduct3 : (word 0 0 0 0 0 0 0 0) + (word 2057338892 0 0 0 0 0 0 0) * (word 608058446 475132488 1920271182 1381702435 847689438 87648745 1899310591 342081057) = (word 1351259951 622655760 160052115 1553784774 15160228 877051100 391269253 1978010582) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1250982289564881832) 1351259951 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (977508546415123296) 622655760 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3950648585915410344) 160052115 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2842630156696602020) 1553784774 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1743984449135022696) 15160228 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (180323171923490540) 877051100 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3907525546851805172) 391269253 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (703776662782568844) 1978010582 2147483647).mpr (by norm_num)
theorem First01FoldEvaluation3 : (word 1653219400 1653168345 1088364896 1649192642 965943525 1927393405 1515408034 1354559756) - (word 1351259951 622655760 160052115 1553784774 15160228 877051100 391269253 1978010582) = (word 301959449 1030512585 928312781 95407868 950783297 1050342305 1124138781 1524032821) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (301959449) 301959449 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1030512585) 1030512585 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (928312781) 928312781 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (95407868) 95407868 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (950783297) 950783297 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1050342305) 1050342305 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1124138781) 1124138781 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-623450826) 1524032821 2147483647).mpr (by norm_num)
theorem First01FoldNegY : -(word 90144755 0 0 0 0 0 0 0) = (word 2057338892 0 0 0 0 0 0 0) := by
  ext <;> norm_num [word]
  exact (ZMod.intCast_eq_intCast_iff' (-90144755) 2057338892 2147483647).mpr (by norm_num)
theorem First01FoldEvaluation : FirstFold.fibreEvaluate ⟨143612,by omega⟩ First01FoldCoefficients = First01FoldFibre := by
  unfold FirstFold.fibreEvaluate
  rw [FirstGeometry01X,FirstGeometry01Y,First01FoldNegY]
  unfold First01FoldCoefficients
  rw [radix4_evaluate_normalized,First01FoldPlus0,First01FoldPlus1]
  have p0 : (word 1574952583 0 0 0 0 0 0 0) * (word 1757696399 1652525221 1537003543 949045504 1604279797 1160414154 959183655 1953093598) = (word 1235739604 1253577656 777967561 308804991 1074858586 962889623 1709454863 851827634) := by simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using First01FoldProduct0
  have p1 : (word 1574952583 0 0 0 0 0 0 0) * (word 1763498219 756309317 1423904893 885146813 1057190819 1788636206 314367811 759825749) = (word 320731783 1607051520 906992145 2053280200 1498221705 512691384 189847084 971670372) := by simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using First01FoldProduct1
  rw [p0,p1,First01FoldMinus0,First01FoldMinus1]
  have ep1 : (word 90144755 0 0 0 0 0 0 0) * (word 1249522012 1541751881 1586771825 1193295541 1696649201 1113031513 131521112 137938154) = (word 1891489124 1064471802 437848569 1407099977 687582291 1628094176 1178543963 482433577) := by simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using First01FoldEvalProduct1
  have ep3 : (word 2057338892 0 0 0 0 0 0 0) * (word 608058446 475132488 1920271182 1381702435 847689438 87648745 1899310591 342081057) = (word 1351259951 622655760 160052115 1553784774 15160228 877051100 391269253 1978010582) := by simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using First01FoldEvalProduct3
  rw [First01FoldEvaluation0,First01FoldEvaluation2,ep1,ep3,First01FoldEvaluation1,First01FoldEvaluation3]
  rfl
theorem First01FoldHornerCell3 : (word 1763498219 756309317 1423904893 885146813 1057190819 1788636206 314367811 759825749) + (word 1361318910 364259840 1651809092 932083656 895105837 2013534656 171579535 1818913953) * (word 0 0 0 0 0 0 0 0) = (word 1763498219 756309317 1423904893 885146813 1057190819 1788636206 314367811 759825749) := by
  exact horner_zero_cell _ _
theorem First01FoldHornerCell2 : (word 1757696399 1652525221 1537003543 949045504 1604279797 1160414154 959183655 1953093598) + (word 1361318910 364259840 1651809092 932083656 895105837 2013534656 171579535 1818913953) * (word 1763498219 756309317 1423904893 885146813 1057190819 1788636206 314367811 759825749) = (word 935948917 762649195 1889760693 1686024327 859660549 181446103 2048669413 2058125133) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-9794124888089238565) 935948917 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11542890822916894289) 762649195 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2189614948539589606) 1889760693 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8422592517051552252) 1686024327 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-6555906695246912042) 859660549 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14073075081936203617) 181446103 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1350509893981296106) 2048669413 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12085553207300553235) 2058125133 2147483647).mpr (by norm_num)
theorem First01FoldHornerCell1 : (word 928790229 2082184008 679779680 1287498988 198427496 600340129 2089157675 1313751429) + (word 1361318910 364259840 1651809092 932083656 895105837 2013534656 171579535 1818913953) * (word 935948917 762649195 1889760693 1686024327 859660549 181446103 2048669413 2058125133) = (word 1185457856 1480709509 532341560 891565694 363165435 430354594 1659570451 1156439154) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-12997884263953322878) 1185457856 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (24653266638755190457) 1480709509 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-7665859830711576313) 532341560 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11776012355602390219) 891565694 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-11183074954574168619) 363165435 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19922061096201219734) 430354594 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (360136078015602014) 1659570451 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11796536928675982532) 1156439154 2147483647).mpr (by norm_num)
theorem First01FoldHornerCell0 : (word 741475357 759262354 1866332457 1957997633 2040802111 742799381 1077379250 58903743) + (word 1361318910 364259840 1651809092 932083656 895105837 2013534656 171579535 1818913953) * (word 1185457856 1480709509 532341560 891565694 363165435 430354594 1659570451 1156439154) = (word 2036278077 345367591 1450071175 1426131683 321857501 1080401078 186977809 33963377) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-9035989807998978826) 2036278077 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15092395944101017560) 345367591 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-6417999514651527771) 1450071175 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10690229609008096384) 1426131683 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-5894953382194622053) 321857501 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13720208034613275564) 1080401078 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1771865482524956005) 186977809 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7508400673807915052) 33963377 2147483647).mpr (by norm_num)
def First01FoldTail4 : List WideExact := []
theorem First01FoldHorner4 : horner Opening0Point First01FoldTail4 = (word 0 0 0 0 0 0 0 0) := by rfl
def First01FoldTail3 : List WideExact := (word 1763498219 756309317 1423904893 885146813 1057190819 1788636206 314367811 759825749) :: First01FoldTail4
theorem First01FoldHorner3 : horner Opening0Point First01FoldTail3 = (word 1763498219 756309317 1423904893 885146813 1057190819 1788636206 314367811 759825749) := by
  rw [First01FoldTail3]
  exact horner_step _ _ _ _ _ First01FoldHorner4 First01FoldHornerCell3
def First01FoldTail2 : List WideExact := (word 1757696399 1652525221 1537003543 949045504 1604279797 1160414154 959183655 1953093598) :: First01FoldTail3
theorem First01FoldHorner2 : horner Opening0Point First01FoldTail2 = (word 935948917 762649195 1889760693 1686024327 859660549 181446103 2048669413 2058125133) := by
  rw [First01FoldTail2]
  exact horner_step _ _ _ _ _ First01FoldHorner3 First01FoldHornerCell2
def First01FoldTail1 : List WideExact := (word 928790229 2082184008 679779680 1287498988 198427496 600340129 2089157675 1313751429) :: First01FoldTail2
theorem First01FoldHorner1 : horner Opening0Point First01FoldTail1 = (word 1185457856 1480709509 532341560 891565694 363165435 430354594 1659570451 1156439154) := by
  rw [First01FoldTail1]
  exact horner_step _ _ _ _ _ First01FoldHorner2 First01FoldHornerCell1
def First01FoldTail0 : List WideExact := (word 741475357 759262354 1866332457 1957997633 2040802111 742799381 1077379250 58903743) :: First01FoldTail1
theorem First01FoldHorner0 : horner Opening0Point First01FoldTail0 = (word 2036278077 345367591 1450071175 1426131683 321857501 1080401078 186977809 33963377) := by
  rw [First01FoldTail0]
  exact horner_step _ _ _ _ _ First01FoldHorner1 First01FoldHornerCell0
theorem First01FoldSpine : List.ofFn First01FoldCoefficients = First01FoldTail0 := by rfl
attribute [local irreducible] word Opening0Point PinnedGamma
theorem First01FoldActual : FirstFold.foldWord Opening0Point
    (TwoFoldExtraction.batchedWord (LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
      (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2) PinnedGamma)
    (pinnedQueries ⟨1,by omega⟩) = (words pinnedParsed pinnedQueries).final (pinnedQueries ⟨1,by omega⟩) := by
  have hc := first_channels _ (⟨143612,by omega⟩ : Fin 262144) First01FoldCoefficients (First01FoldWords.trans First01FoldEvaluation.symm)
  change FirstFold.foldWord Opening0Point _ (⟨143612,by omega⟩ : Fin 262144) = _
  rw [first_curve_horner _ _ _ _ hc,First01FoldSpine,First01FoldHorner0]
  have hv := congrFun Second01Fibre (0 : Fin 4)
  exact hv.symm
#print axioms First01FoldWords
#print axioms First01FoldEvaluation
#print axioms First01FoldActual
end AspisRefine.PinnedArithmetic
