import AspisPinnedFirst08Slot0
import AspisPinnedFirst08Slot1
import AspisPinnedFirst08Slot2
import AspisPinnedFirst08Slot3
import AspisPinnedFirstGeometry08
import AspisPinnedSecondValue08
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
def First08FoldCoefficients : Fin 4 → WideExact := ![(word 1002126223 676928618 1964976146 834701723 68980220 1546267060 1219243860 1657062060),(word 87356408 399974867 651219602 372647689 454150038 1167086413 417978658 1840930508),(word 217673558 244512688 1958646468 126639934 1025582058 447112252 150677315 1241090713),(word 1930652374 1934497742 1529592569 1324488229 1637390197 1071083025 640117235 590455486)]
def First08FoldFibre : Fin 4 → WideExact := ![(word 1381888369 623157880 1722929024 1430147927 57934256 2115044535 2050618721 1115961874),(word 397305574 1295339888 572863309 2035046941 447675271 745108408 428592177 1022928081),(word 162050150 9946752 123211817 1697728632 1070038225 1182793670 1988826525 368276219),(word 2067260799 779269952 1145933140 323367039 847756775 2142121627 408938017 1973598419)]
theorem First08FoldWords : FirstFold.fibre
    (TwoFoldExtraction.batchedWord (LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
      (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2) PinnedGamma)
    ⟨236470,by omega⟩ = First08FoldFibre := by
  funext t
  fin_cases t
  · exact First08Slot0Actual
  · exact First08Slot1Actual
  · exact First08Slot2Actual
  · exact First08Slot3Actual
theorem First08FoldPlus0 : (word 1002126223 676928618 1964976146 834701723 68980220 1546267060 1219243860 1657062060) + (word 754347900 0 0 0 0 0 0 0) * (word 217673558 244512688 1958646468 126639934 1025582058 447112252 150677315 1241090713) = (word 1963338795 959248884 74154343 1732597434 1326546587 356334648 1239605449 2143186801) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (164201592364954423) 1963338795 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (184447633393083818) 959248884 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1477500851943193346) 74154343 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (95530569103740323) 1732597434 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (773645671798958420) 1326546587 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (337278189906737860) 356334648 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (113663117367132360) 1239605449 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (936214174718114760) 2143186801 2147483647).mpr (by norm_num)
theorem First08FoldProduct0 : (word 0 0 0 0 0 0 0 0) + (word 754347900 0 0 0 0 0 0 0) * (word 217673558 244512688 1958646468 126639934 1025582058 447112252 150677315 1241090713) = (word 961212572 282320266 256661844 897895711 1257566367 957551235 20361589 486124741) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (164201591362828200) 961212572 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (184447632716155200) 282320266 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1477500849978217200) 256661844 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (95530568269038600) 897895711 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (773645671729978200) 1257566367 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (337278188360470800) 957551235 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (113663116147888500) 20361589 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (936214173061052700) 486124741 2147483647).mpr (by norm_num)
theorem First08FoldMinus0 : (word 1002126223 676928618 1964976146 834701723 68980220 1546267060 1219243860 1657062060) - (word 961212572 282320266 256661844 897895711 1257566367 957551235 20361589 486124741) = (word 40913651 394608352 1708314302 2084289659 958897500 588715825 1198882271 1170937319) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (40913651) 40913651 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (394608352) 394608352 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1708314302) 1708314302 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-63193988) 2084289659 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1188586147) 958897500 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (588715825) 588715825 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1198882271) 1198882271 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1170937319) 1170937319 2147483647).mpr (by norm_num)
theorem First08FoldPlus1 : (word 87356408 399974867 651219602 372647689 454150038 1167086413 417978658 1840930508) + (word 754347900 0 0 0 0 0 0 0) * (word 1930652374 1934497742 1529592569 1324488229 1637390197 1071083025 640117235 590455486) = (word 1207941093 1047646797 1566435815 173810071 1398618518 1634073089 1272613180 373712594) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1456383564044271008) 1207941093 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1459284309632416667) 1047646797 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1153844942931974702) 1566435815 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (999124914493516789) 173810071 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1235161857041686338) 1398618518 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (807969231801483913) 1634073089 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (482871092394035158) 1272613180 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (445408857748509908) 373712594 2147483647).mpr (by norm_num)
theorem First08FoldProduct1 : (word 0 0 0 0 0 0 0 0) + (word 754347900 0 0 0 0 0 0 0) * (word 1930652374 1934497742 1529592569 1324488229 1637390197 1071083025 640117235 590455486) = (word 1120584685 647671930 915216213 1948646029 944468480 466986676 854634522 680265733) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1456383563956914600) 1120584685 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1459284309232441800) 647671930 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1153844942280755100) 915216213 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (999124914120869100) 1948646029 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1235161856587536300) 944468480 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (807969230634397500) 466986676 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (482871091976056500) 854634522 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (445408855907579400) 680265733 2147483647).mpr (by norm_num)
theorem First08FoldMinus1 : (word 87356408 399974867 651219602 372647689 454150038 1167086413 417978658 1840930508) - (word 1120584685 647671930 915216213 1948646029 944468480 466986676 854634522 680265733) = (word 1114255370 1899786584 1883487036 571485307 1657165205 700099737 1710827783 1160664775) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-1033228277) 1114255370 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-247697063) 1899786584 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-263996611) 1883487036 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1575998340) 571485307 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-490318442) 1657165205 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (700099737) 700099737 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-436655864) 1710827783 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1160664775) 1160664775 2147483647).mpr (by norm_num)
theorem First08FoldEvaluation0 : (word 1963338795 959248884 74154343 1732597434 1326546587 356334648 1239605449 2143186801) + (word 1221887053 0 0 0 0 0 0 0) * (word 1207941093 1047646797 1566435815 173810071 1398618518 1634073089 1272613180 373712594) = (word 1381888369 623157880 1722929024 1430147927 57934256 2115044535 2050618721 1115961874) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1475967584286707724) 1381888369 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1280106058330468125) 623157880 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1914007641778157538) 1722929024 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (212376277168508197) 1430147927 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1708953860556794041) 57934256 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1996652751461151365) 2115044535 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1554989569358763989) 2050618721 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (456634582294832283) 1115961874 2147483647).mpr (by norm_num)
theorem First08FoldEvalProduct1 : (word 0 0 0 0 0 0 0 0) + (word 1221887053 0 0 0 0 0 0 0) * (word 1207941093 1047646797 1566435815 173810071 1398618518 1634073089 1272613180 373712594) = (word 1566033221 1811392643 1648774681 1845034140 878871316 1758709887 811013272 1120258720) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1475967582323368929) 1566033221 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1280106057371219241) 1811392643 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1914007641704003195) 1648774681 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (212376275435910763) 1845034140 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1708953859230247454) 878871316 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1996652751104816717) 1758709887 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1554989568119158540) 811013272 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (456634580151645482) 1120258720 2147483647).mpr (by norm_num)
theorem First08FoldEvaluation1 : (word 1963338795 959248884 74154343 1732597434 1326546587 356334648 1239605449 2143186801) - (word 1566033221 1811392643 1648774681 1845034140 878871316 1758709887 811013272 1120258720) = (word 397305574 1295339888 572863309 2035046941 447675271 745108408 428592177 1022928081) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (397305574) 397305574 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-852143759) 1295339888 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1574620338) 572863309 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-112436706) 2035046941 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (447675271) 447675271 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1402375239) 745108408 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (428592177) 428592177 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1022928081) 1022928081 2147483647).mpr (by norm_num)
theorem First08FoldEvaluation2 : (word 40913651 394608352 1708314302 2084289659 958897500 588715825 1198882271 1170937319) + (word 925596594 0 0 0 0 0 0 0) * (word 1114255370 1899786584 1883487036 571485307 1657165205 700099737 1710827783 1160664775) = (word 162050150 9946752 123211817 1697728632 1070038225 1182793670 1988826525 368276219) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1031350975359123431) 162050150 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1758435991871903248) 9946752 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1743349187073069686) 123211817 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (528964855764534017) 1697728632 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1533866470402209270) 1070038225 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (648009932616211603) 1182793670 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1583536370064253373) 1988826525 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1074307363686713669) 368276219 2147483647).mpr (by norm_num)
theorem First08FoldEvalProduct3 : (word 0 0 0 0 0 0 0 0) + (word 925596594 0 0 0 0 0 0 0) * (word 1114255370 1899786584 1883487036 571485307 1657165205 700099737 1710827783 1160664775) = (word 121136499 1762822047 562381162 1760922620 111140725 594077845 789944254 1344822547) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1031350975318209780) 121136499 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1758435991477294896) 1762822047 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1743349185364755384) 562381162 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (528964853680244358) 1760922620 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1533866469443311770) 111140725 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (648009932027495778) 594077845 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1583536368865371102) 789944254 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1074307362515776350) 1344822547 2147483647).mpr (by norm_num)
theorem First08FoldEvaluation3 : (word 40913651 394608352 1708314302 2084289659 958897500 588715825 1198882271 1170937319) - (word 121136499 1762822047 562381162 1760922620 111140725 594077845 789944254 1344822547) = (word 2067260799 779269952 1145933140 323367039 847756775 2142121627 408938017 1973598419) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-80222848) 2067260799 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1368213695) 779269952 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1145933140) 1145933140 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (323367039) 323367039 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (847756775) 847756775 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-5362020) 2142121627 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (408938017) 408938017 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-173885228) 1973598419 2147483647).mpr (by norm_num)
theorem First08FoldNegY : -(word 1221887053 0 0 0 0 0 0 0) = (word 925596594 0 0 0 0 0 0 0) := by
  ext <;> norm_num [word]
  exact (ZMod.intCast_eq_intCast_iff' (-1221887053) 925596594 2147483647).mpr (by norm_num)
theorem First08FoldEvaluation : FirstFold.fibreEvaluate ⟨236470,by omega⟩ First08FoldCoefficients = First08FoldFibre := by
  unfold FirstFold.fibreEvaluate
  rw [FirstGeometry08X,FirstGeometry08Y,First08FoldNegY]
  unfold First08FoldCoefficients
  rw [radix4_evaluate_normalized,First08FoldPlus0,First08FoldPlus1]
  have p0 : (word 754347900 0 0 0 0 0 0 0) * (word 217673558 244512688 1958646468 126639934 1025582058 447112252 150677315 1241090713) = (word 961212572 282320266 256661844 897895711 1257566367 957551235 20361589 486124741) := by simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using First08FoldProduct0
  have p1 : (word 754347900 0 0 0 0 0 0 0) * (word 1930652374 1934497742 1529592569 1324488229 1637390197 1071083025 640117235 590455486) = (word 1120584685 647671930 915216213 1948646029 944468480 466986676 854634522 680265733) := by simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using First08FoldProduct1
  rw [p0,p1,First08FoldMinus0,First08FoldMinus1]
  have ep1 : (word 1221887053 0 0 0 0 0 0 0) * (word 1207941093 1047646797 1566435815 173810071 1398618518 1634073089 1272613180 373712594) = (word 1566033221 1811392643 1648774681 1845034140 878871316 1758709887 811013272 1120258720) := by simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using First08FoldEvalProduct1
  have ep3 : (word 925596594 0 0 0 0 0 0 0) * (word 1114255370 1899786584 1883487036 571485307 1657165205 700099737 1710827783 1160664775) = (word 121136499 1762822047 562381162 1760922620 111140725 594077845 789944254 1344822547) := by simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using First08FoldEvalProduct3
  rw [First08FoldEvaluation0,First08FoldEvaluation2,ep1,ep3,First08FoldEvaluation1,First08FoldEvaluation3]
  rfl
theorem First08FoldHornerCell3 : (word 1930652374 1934497742 1529592569 1324488229 1637390197 1071083025 640117235 590455486) + (word 1361318910 364259840 1651809092 932083656 895105837 2013534656 171579535 1818913953) * (word 0 0 0 0 0 0 0 0) = (word 1930652374 1934497742 1529592569 1324488229 1637390197 1071083025 640117235 590455486) := by
  exact horner_zero_cell _ _
theorem First08FoldHornerCell2 : (word 217673558 244512688 1958646468 126639934 1025582058 447112252 150677315 1241090713) + (word 1361318910 364259840 1651809092 932083656 895105837 2013534656 171579535 1818913953) * (word 1930652374 1934497742 1529592569 1324488229 1637390197 1071083025 640117235 590455486) = (word 1196265962 1298323463 1302939067 1444239062 987624949 549431087 1034988224 966260251) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-8651670455277624626) 1196265962 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19531545692692995421) 1298323463 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-899206087367031788) 1302939067 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13177944864803940546) 1444239062 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-8188968777738087066) 987624949 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15196680760975474150) 549431087 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2122538703554726358) 1034988224 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12441432098098005234) 966260251 2147483647).mpr (by norm_num)
theorem First08FoldHornerCell1 : (word 87356408 399974867 651219602 372647689 454150038 1167086413 417978658 1840930508) + (word 1361318910 364259840 1651809092 932083656 895105837 2013534656 171579535 1818913953) * (word 1196265962 1298323463 1302939067 1444239062 987624949 549431087 1034988224 966260251) = (word 803855298 1247556544 554001566 1472767328 968088606 1740680681 1064636493 1008326194) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-9370111163460976465) 803855298 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18039395162599888663) 1247556544 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3417043379750636974) 554001566 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10697425367194328571) 1472767328 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-8766449455675917621) 968088606 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13441159569186193171) 1740680681 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1721809572718493268) 1064636493 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9835427702861785963) 1008326194 2147483647).mpr (by norm_num)
theorem First08FoldHornerCell0 : (word 1002126223 676928618 1964976146 834701723 68980220 1546267060 1219243860 1657062060) + (word 1361318910 364259840 1651809092 932083656 895105837 2013534656 171579535 1818913953) * (word 803855298 1247556544 554001566 1472767328 968088606 1740680681 1064636493 1008326194) = (word 513620237 368303539 957573256 667775616 1970551294 771204973 2018351489 562193214) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-16485052016173084672) 513620237 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13565880322052881698) 368303539 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-7667955679836536149) 957573256 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11091657433598294823) 667775616 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-8557015744780076296) 1970551294 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11529034259855110212) 771204973 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3542196305019376882) 2018351489 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9648052351838771774) 562193214 2147483647).mpr (by norm_num)
def First08FoldTail4 : List WideExact := []
theorem First08FoldHorner4 : horner Opening0Point First08FoldTail4 = (word 0 0 0 0 0 0 0 0) := by rfl
def First08FoldTail3 : List WideExact := (word 1930652374 1934497742 1529592569 1324488229 1637390197 1071083025 640117235 590455486) :: First08FoldTail4
theorem First08FoldHorner3 : horner Opening0Point First08FoldTail3 = (word 1930652374 1934497742 1529592569 1324488229 1637390197 1071083025 640117235 590455486) := by
  rw [First08FoldTail3]
  exact horner_step _ _ _ _ _ First08FoldHorner4 First08FoldHornerCell3
def First08FoldTail2 : List WideExact := (word 217673558 244512688 1958646468 126639934 1025582058 447112252 150677315 1241090713) :: First08FoldTail3
theorem First08FoldHorner2 : horner Opening0Point First08FoldTail2 = (word 1196265962 1298323463 1302939067 1444239062 987624949 549431087 1034988224 966260251) := by
  rw [First08FoldTail2]
  exact horner_step _ _ _ _ _ First08FoldHorner3 First08FoldHornerCell2
def First08FoldTail1 : List WideExact := (word 87356408 399974867 651219602 372647689 454150038 1167086413 417978658 1840930508) :: First08FoldTail2
theorem First08FoldHorner1 : horner Opening0Point First08FoldTail1 = (word 803855298 1247556544 554001566 1472767328 968088606 1740680681 1064636493 1008326194) := by
  rw [First08FoldTail1]
  exact horner_step _ _ _ _ _ First08FoldHorner2 First08FoldHornerCell1
def First08FoldTail0 : List WideExact := (word 1002126223 676928618 1964976146 834701723 68980220 1546267060 1219243860 1657062060) :: First08FoldTail1
theorem First08FoldHorner0 : horner Opening0Point First08FoldTail0 = (word 513620237 368303539 957573256 667775616 1970551294 771204973 2018351489 562193214) := by
  rw [First08FoldTail0]
  exact horner_step _ _ _ _ _ First08FoldHorner1 First08FoldHornerCell0
theorem First08FoldSpine : List.ofFn First08FoldCoefficients = First08FoldTail0 := by rfl
attribute [local irreducible] word Opening0Point PinnedGamma
theorem First08FoldActual : FirstFold.foldWord Opening0Point
    (TwoFoldExtraction.batchedWord (LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
      (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2) PinnedGamma)
    (pinnedQueries ⟨8,by omega⟩) = (words pinnedParsed pinnedQueries).final (pinnedQueries ⟨8,by omega⟩) := by
  have hc := first_channels _ (⟨236470,by omega⟩ : Fin 262144) First08FoldCoefficients (First08FoldWords.trans First08FoldEvaluation.symm)
  change FirstFold.foldWord Opening0Point _ (⟨236470,by omega⟩ : Fin 262144) = _
  rw [first_curve_horner _ _ _ _ hc,First08FoldSpine,First08FoldHorner0]
  have hv := congrFun Second08Fibre (2 : Fin 4)
  exact hv.symm
#print axioms First08FoldWords
#print axioms First08FoldEvaluation
#print axioms First08FoldActual
end AspisRefine.PinnedArithmetic
