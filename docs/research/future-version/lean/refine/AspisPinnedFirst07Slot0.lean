import AspisPinnedFirst07Inputs
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft OraclePortStoredDecisionDraftC4
open AspisRefine.Pinned AspisRefine.PinnedCertificates
attribute [local irreducible] proofBytes words
theorem First07Slot0Cell28 : (word 1223054067 643060026 800300810 608800777 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 0 0 0 0 0 0 0 0) = (word 1223054067 643060026 800300810 608800777 0 0 0 0) := by
  exact horner_zero_cell _ _
theorem First07Slot0Cell27 : (word 972461124 1476501911 1641389186 653958404 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1223054067 643060026 800300810 608800777 0 0 0 0) = (word 167648691 1595484199 650940273 274343971 1610941963 67885152 778570977 1440189863) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (920094980099568302) 167648691 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6153972480677154155) 1595484199 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2000752695711128445) 650940273 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3700310561111006831) 274343971 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1319550922982231270) 1610941963 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5147611060335533670) 67885152 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1294577967962883398) 778570977 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3517511795704471800) 1440189863 2147483647).mpr (by norm_num)
theorem First07Slot0Cell26 : (word 1103260462 1667007208 104314118 1462680127 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 167648691 1595484199 650940273 274343971 1610941963 67885152 778570977 1440189863) = (word 1593024919 977322861 1959410912 1756192810 1106667122 1494357253 394396269 2075990563) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4501828611096507357) 1593024919 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15634307264742970411) 977322861 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1114772126907846193) 1959410912 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9086084886527007752) 1756192810 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2919314862335237824) 1106667122 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12455978476393531431) 1494357253 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2728347812500074154) 394396269 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7060575837095244161) 2075990563 2147483647).mpr (by norm_num)
theorem First07Slot0Cell25 : (word 956549486 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1593024919 977322861 1959410912 1756192810 1106667122 1494357253 394396269 2075990563) = (word 758275883 2125956102 334898782 390468544 1198497969 651358291 1257542523 2002884350) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-11143537957024171868) 758275883 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (24294547028225581158) 2125956102 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-133442859668188796) 334898782 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14698967634969076062) 390468544 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-5163000038552702193) 1198497969 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18755007846432413638) 651358291 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1211422486039946961) 1257542523 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14757329954274833452) 2002884350 2147483647).mpr (by norm_num)
theorem First07Slot0Cell24 : (word 1323105033 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 758275883 2125956102 334898782 390468544 1198497969 651358291 1257542523 2002884350) = (word 704214318 751996961 880984248 865788288 1958629540 8737735 1402255102 1382843422) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-8353703605792532601) 704214318 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19876041909242088063) 751996961 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1127549001079555992) 880984248 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12287229294535564699) 865788288 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4933605649936436980) 1958629540 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17510526278338448899) 8737735 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1060770755238919227) 1402255102 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9227829887871276884) 1382843422 2147483647).mpr (by norm_num)
theorem First07Slot0Cell23 : (word 1565957295 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 704214318 751996961 880984248 865788288 1958629540 8737735 1402255102 1382843422) = (word 811510617 1906215610 2004802045 353800465 1594220986 1969385891 1700994821 354594265) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-2213882055994818726) 811510617 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20713566781903719482) 1906215610 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4103982508601134411) 2004802045 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10588576949086598090) 353800465 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (969972144653586605) 1594220986 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14780616534617479366) 1969385891 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4584076499336252529) 1700994821 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8934623445470567544) 354594265 2147483647).mpr (by norm_num)
theorem First07Slot0Cell22 : (word 31006883 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 811510617 1906215610 2004802045 353800465 1594220986 1969385891 1700994821 354594265) = (word 1713052017 1161263799 754497773 75060582 1880776246 1634704196 1674374588 1627208213) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (3885489045945649674) 1713052017 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (25405338997428039748) 1161263799 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3390895624468231607) 754497773 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15736292391813136454) 75060582 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3444331809075161894) 1880776246 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19628649867697563939) 1634704196 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6152415516457263898) 1674374588 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12248383826531137967) 1627208213 2147483647).mpr (by norm_num)
theorem First07Slot0Cell21 : (word 560531515 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1713052017 1161263799 754497773 75060582 1880776246 1634704196 1674374588 1627208213) = (word 188826278 1697376711 1139661987 322007371 210497093 1530901093 1834663239 566452367) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-2033355261171655085) 188826278 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (23380044239163274505) 1697376711 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3068556044516095413) 1139661987 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14883108733371193396) 322007371 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1854225219553910334) 210497093 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19889179867080987381) 1530901093 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4664127607429013141) 1834663239 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11036123953062150150) 566452367 2147483647).mpr (by norm_num)
theorem First07Slot0Cell20 : (word 1413058956 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 188826278 1697376711 1139661987 322007371 210497093 1530901093 1834663239 566452367) = (word 1947618255 318487784 1847762536 1561763931 196099264 1419456006 1682765141 852792235) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-171162978818294923) 1947618255 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20035925493711629498) 318487784 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-970315150184603805) 1847762536 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11412156093063127384) 1561763931 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-282024626970418033) 196099264 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15955770691521780787) 1419456006 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2201837417566041703) 1682765141 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8824556785129378913) 852792235 2147483647).mpr (by norm_num)
theorem First07Slot0Cell19 : (word 856003992 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1947618255 318487784 1847762536 1561763931 196099264 1419456006 1682765141 852792235) = (word 880925261 1001170227 360630943 228502252 1523535652 1528136104 281093042 1787975823) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-878994963840926508) 880925261 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (24835720467434716370) 1001170227 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2610554698738544457) 360630943 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12869387375883332517) 228502252 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2891852481162868255) 1523535652 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18266016968959698517) 1528136104 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3247487192181660391) 281093042 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12325061645863453701) 1787975823 2147483647).mpr (by norm_num)
theorem First07Slot0Cell18 : (word 1094278875 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 880925261 1001170227 360630943 228502252 1523535652 1528136104 281093042 1787975823) = (word 1461105980 836297522 1135368294 1732341638 723326147 67528146 726073748 1259849449) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-9066376680704364453) 1461105980 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13955207038863879541) 836297522 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1062138278877640019) 1135368294 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10847564335139314416) 1732341638 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4506197055413188234) 723326147 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12870924956833741235) 67528146 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (530152765436988241) 726073748 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8768569479529977840) 1259849449 2147483647).mpr (by norm_num)
theorem First07Slot0Cell17 : (word 1368180760 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1461105980 836297522 1135368294 1732341638 723326147 67528146 726073748 1259849449) = (word 865247874 554788152 1880212888 1660700531 1336551726 891000348 58750894 373697721) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-6068899668727381324) 865247874 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18647771547468366428) 554788152 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1768330992797156930) 1880212888 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9799501839698141552) 1660700531 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1697017636098657720) 1336551726 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13810091662548728756) 891000348 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1360601037710086351) 58750894 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9727685039600619701) 373697721 2147483647).mpr (by norm_num)
theorem First07Slot0Cell16 : (word 2115266004 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 865247874 554788152 1880212888 1660700531 1336551726 891000348 58750894 373697721) = (word 1277227835 535913279 856045630 1074908797 925086220 308636963 562375213 1040234105) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-2476062600209994018) 1277227835 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16291486416184240659) 535913279 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2882460005498690569) 856045630 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9994995934152824522) 1074908797 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (23559764843449110) 925086220 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10700076406675132295) 308636963 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2783378732537352641) 562375213 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10382152364832789844) 1040234105 2147483647).mpr (by norm_num)
theorem First07Slot0Cell15 : (word 902868150 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1277227835 535913279 856045630 1074908797 925086220 308636963 562375213 1040234105) = (word 1656047521 196990465 601495918 1020283036 498427470 1726964627 1577917552 1587088922) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-3916124702834752263) 1656047521 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14719575444050474556) 196990465 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2150310101153167908) 601495918 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8310869245858939267) 1020283036 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-369301658469567972) 498427470 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11206455534547155891) 1726964627 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1887824275468406806) 1577917552 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7777507370199583387) 1587088922 2147483647).mpr (by norm_num)
theorem First07Slot0Cell14 : (word 1837459806 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1656047521 196990465 601495918 1020283036 498427470 1726964627 1577917552 1587088922) = (word 5808654 325783084 1125824051 1804875931 159524807 614066001 154451486 851829236) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-6508084251769218470) 5808654 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20942317313927344352) 325783084 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-177101641654921162) 1125824051 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12258489886899071332) 1804875931 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-532816662180918364) 159524807 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17039880288238716319) 614066001 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (818449264051834772) 154451486 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10755129733931996909) 851829236 2147483647).mpr (by norm_num)
theorem First07Slot0Cell13 : (word 1007388951 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 5808654 325783084 1125824051 1804875931 159524807 614066001 154451486 851829236) = (word 1300228527 1380698209 1844940790 289180330 970500705 1616717294 660509461 1566881489) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-8718407634820272948) 1300228527 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12471621881035986003) 1380698209 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2147825092907448563) 1844940790 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6620589668347571253) 289180330 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-5198058344973133969) 970500705 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7874068478495327949) 1616717294 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1468410834251136299) 660509461 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8159482345908083427) 1566881489 2147483647).mpr (by norm_num)
theorem First07Slot0Cell12 : (word 1232266141 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1300228527 1380698209 1844940790 289180330 970500705 1616717294 660509461 1566881489) = (word 2125858277 707139393 1831446855 2045524847 667709888 1483650186 792422836 799080491) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4108157788205859485) 2125858277 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20716909620321556522) 707139393 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (749315953893667712) 1831446855 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12925974907533633546) 2045524847 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2013476552180822460) 667709888 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17225789505354734579) 1483650186 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3340008259301358098) 792422836 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11335578816165764713) 799080491 2147483647).mpr (by norm_num)
theorem First07Slot0Cell11 : (word 1665926145 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 2125858277 707139393 1831446855 2045524847 667709888 1483650186 792422836 799080491) = (word 774027949 655111699 237977720 2049121477 814796784 41388099 1039686458 1535522502) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4294016917895541260) 774027949 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22707941784288662675) 655111699 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2164154938599276945) 237977720 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13684457071424123483) 2049121477 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (521116850123836905) 814796784 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17083066349163449236) 41388099 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1945229441982180220) 1039686458 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13352730042835754063) 1535522502 2147483647).mpr (by norm_num)
theorem First07Slot0Cell10 : (word 738887075 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 774027949 655111699 237977720 2049121477 814796784 41388099 1039686458 1535522502) = (word 1857036414 365995437 300267677 1446316387 605079158 2070819846 1927297767 334439154) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-10577800923327239092) 1857036414 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17890138227843764684) 365995437 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-609109244120288288) 300267677 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9420894551905242629) 1446316387 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4311547205032072923) 605079158 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13004700178441715762) 2070819846 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1023374117345706603) 1927297767 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9225930295803180414) 334439154 2147483647).mpr (by norm_num)
theorem First07Slot0Cell9 : (word 1671987087 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1857036414 365995437 300267677 1446316387 605079158 2070819846 1927297767 334439154) = (word 1354536716 222940047 1715828899 1077533347 436203144 767282423 1885241582 954090432) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-1654136358347346033) 1354536716 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20458696372953154465) 222940047 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1294868849855094764) 1715828899 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13224373216072239073) 1077533347 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3637575114323224561) 436203144 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16453204959523028858) 767282423 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1026227482680014852) 1885241582 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10603407905544766751) 954090432 2147483647).mpr (by norm_num)
theorem First07Slot0Cell8 : (word 1046769610 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1354536716 222940047 1715828899 1077533347 436203144 767282423 1885241582 954090432) = (word 1384609385 409824363 1400652329 511821557 593162420 1054245557 1271054001 1872795838) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1047531600141897096) 1384609385 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (23627987069056219723) 409824363 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3508166028437568852) 1400652329 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10858966235133783663) 511821557 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3501488839546592667) 593162420 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16687039489149630128) 1054245557 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4524578948342721927) 1271054001 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10253319399285612902) 1872795838 2147483647).mpr (by norm_num)
theorem First07Slot0Cell7 : (word 1678277457 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1384609385 409824363 1400652329 511821557 593162420 1054245557 1271054001 1872795838) = (word 1477347024 327570305 1742139900 2099839535 678158624 941707602 2128558735 1843676105) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4475627620649155063) 1477347024 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21184407764692766270) 327570305 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1191708015414434236) 1742139900 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10900353664700733022) 2099839535 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-792050392775541658) 678158624 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16606703266116638730) 941707602 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3056560438076051331) 2128558735 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10107451482339704995) 1843676105 2147483647).mpr (by norm_num)
theorem First07Slot0Cell6 : (word 1540589070 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1477347024 327570305 1742139900 2099839535 678158624 941707602 2128558735 1843676105) = (word 1177479929 810955391 536113759 1278790677 1787177374 313010211 1962645931 481184022) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-6376583957056895583) 1177479929 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (30476544455348409101) 810955391 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1790670832188585754) 536113759 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14608762681901927310) 1278790677 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-375302265508931465) 1787177374 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21566458095608086879) 313010211 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2835422682295088603) 1962645931 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14466906379604245419) 481184022 2147483647).mpr (by norm_num)
theorem First07Slot0Cell5 : (word 1009632312 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1177479929 810955391 536113759 1278790677 1787177374 313010211 1962645931 481184022) = (word 1817191150 1170678127 1770994730 483730303 1372783328 496116534 666205843 1228700075) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1557210479533194642) 1817191150 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21618441427802316170) 1170678127 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5206149370311823776) 1770994730 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11751175220758316104) 483730303 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4779593524878898406) 1372783328 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15577281110893585900) 496116534 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4541350425653756485) 666205843 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9077487963499727679) 1228700075 2147483647).mpr (by norm_num)
theorem First07Slot0Cell4 : (word 1078117572 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1817191150 1170678127 1770994730 483730303 1372783328 496116534 666205843 1228700075) = (word 2136136922 623918589 347462171 249875311 1412674889 722591263 1070228098 661214150) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-65179581851501101) 2136136922 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19769053801374067351) 623918589 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4650330352074835064) 347462171 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11257027864571333894) 249875311 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1686103328089913651) 1412674889 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15694918289617765389) 722591263 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5338909177343059785) 1070228098 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9766119901190741799) 661214150 2147483647).mpr (by norm_num)
theorem First07Slot0Cell3 : (word 394586548 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 2136136922 623918589 347462171 249875311 1412674889 722591263 1070228098 661214150) = (word 1450971751 1576489686 1893935329 1347176240 1723819619 227417870 1672679950 347117002) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1918961186200160343) 1450971751 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14740763354462414460) 1576489686 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4969726036673765857) 1893935329 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9718167964281244322) 1347176240 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4919860493410218056) 1723819619 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12918096537686476372) 227417870 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4168869693030758466) 1672679950 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6780653820176049238) 347117002 2147483647).mpr (by norm_num)
theorem First07Slot0Cell2 : (word 1472993639 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1450971751 1576489686 1893935329 1347176240 1723819619 227417870 1672679950 347117002) = (word 1142143484 1298995250 1647688269 753739233 1517060308 859230046 1026336887 293822857) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (4285426358158487769) 1142143484 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (25750567895279357450) 1298995250 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6701614912754672585) 1647688269 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13634236154998952647) 753739233 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5171255254022653521) 1517060308 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18362554215866106832) 859230046 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6762096340919718623) 1026336887 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11386271715483651566) 293822857 2147483647).mpr (by norm_num)
theorem First07Slot0Cell1 : (word 1469206739 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1142143484 1298995250 1647688269 753739233 1517060308 859230046 1026336887 293822857) = (word 1181797923 1633576283 730296014 2095296375 206969743 773694509 415222262 1785030) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (2966215669103498052) 1181797923 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19667961744140607319) 1633576283 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4642264644397705371) 730296014 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11730027819173991207) 2095296375 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3517589561296560491) 206969743 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14638570430874539947) 773694509 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5319225375939390301) 415222262 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9662003133046231923) 1785030 2147483647).mpr (by norm_num)
theorem First07Slot0Cell0 : (word 828838418 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1181797923 1633576283 730296014 2095296375 206969743 773694509 415222262 1785030) = (word 2056276278 1534790549 169731092 747991997 1671715735 1856511748 1088183008 2092077920) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-5314711150241016708) 2056276278 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14032431318160154547) 1534790549 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-711515974802766823) 169731092 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9868561468309183230) 747991997 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2208838887358129632) 1671715735 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11192390294177933226) 1856511748 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1440026391409828960) 1088183008 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8977632379959290164) 2092077920 2147483647).mpr (by norm_num)
def First07Slot0Tail29 : List WideExact := []
theorem First07Slot0Horner29 : horner PinnedGamma First07Slot0Tail29 = (word 0 0 0 0 0 0 0 0) := by rfl
def First07Slot0Tail28 : List WideExact := (word 1223054067 643060026 800300810 608800777 0 0 0 0) :: First07Slot0Tail29
theorem First07Slot0Horner28 : horner PinnedGamma First07Slot0Tail28 = (word 1223054067 643060026 800300810 608800777 0 0 0 0) := by
  rw [First07Slot0Tail28]
  exact horner_step _ _ _ _ _ First07Slot0Horner29 First07Slot0Cell28
def First07Slot0Tail27 : List WideExact := (word 972461124 1476501911 1641389186 653958404 0 0 0 0) :: First07Slot0Tail28
theorem First07Slot0Horner27 : horner PinnedGamma First07Slot0Tail27 = (word 167648691 1595484199 650940273 274343971 1610941963 67885152 778570977 1440189863) := by
  rw [First07Slot0Tail27]
  exact horner_step _ _ _ _ _ First07Slot0Horner28 First07Slot0Cell27
def First07Slot0Tail26 : List WideExact := (word 1103260462 1667007208 104314118 1462680127 0 0 0 0) :: First07Slot0Tail27
theorem First07Slot0Horner26 : horner PinnedGamma First07Slot0Tail26 = (word 1593024919 977322861 1959410912 1756192810 1106667122 1494357253 394396269 2075990563) := by
  rw [First07Slot0Tail26]
  exact horner_step _ _ _ _ _ First07Slot0Horner27 First07Slot0Cell26
def First07Slot0Tail25 : List WideExact := (word 956549486 0 0 0 0 0 0 0) :: First07Slot0Tail26
theorem First07Slot0Horner25 : horner PinnedGamma First07Slot0Tail25 = (word 758275883 2125956102 334898782 390468544 1198497969 651358291 1257542523 2002884350) := by
  rw [First07Slot0Tail25]
  exact horner_step _ _ _ _ _ First07Slot0Horner26 First07Slot0Cell25
def First07Slot0Tail24 : List WideExact := (word 1323105033 0 0 0 0 0 0 0) :: First07Slot0Tail25
theorem First07Slot0Horner24 : horner PinnedGamma First07Slot0Tail24 = (word 704214318 751996961 880984248 865788288 1958629540 8737735 1402255102 1382843422) := by
  rw [First07Slot0Tail24]
  exact horner_step _ _ _ _ _ First07Slot0Horner25 First07Slot0Cell24
def First07Slot0Tail23 : List WideExact := (word 1565957295 0 0 0 0 0 0 0) :: First07Slot0Tail24
theorem First07Slot0Horner23 : horner PinnedGamma First07Slot0Tail23 = (word 811510617 1906215610 2004802045 353800465 1594220986 1969385891 1700994821 354594265) := by
  rw [First07Slot0Tail23]
  exact horner_step _ _ _ _ _ First07Slot0Horner24 First07Slot0Cell23
def First07Slot0Tail22 : List WideExact := (word 31006883 0 0 0 0 0 0 0) :: First07Slot0Tail23
theorem First07Slot0Horner22 : horner PinnedGamma First07Slot0Tail22 = (word 1713052017 1161263799 754497773 75060582 1880776246 1634704196 1674374588 1627208213) := by
  rw [First07Slot0Tail22]
  exact horner_step _ _ _ _ _ First07Slot0Horner23 First07Slot0Cell22
def First07Slot0Tail21 : List WideExact := (word 560531515 0 0 0 0 0 0 0) :: First07Slot0Tail22
theorem First07Slot0Horner21 : horner PinnedGamma First07Slot0Tail21 = (word 188826278 1697376711 1139661987 322007371 210497093 1530901093 1834663239 566452367) := by
  rw [First07Slot0Tail21]
  exact horner_step _ _ _ _ _ First07Slot0Horner22 First07Slot0Cell21
def First07Slot0Tail20 : List WideExact := (word 1413058956 0 0 0 0 0 0 0) :: First07Slot0Tail21
theorem First07Slot0Horner20 : horner PinnedGamma First07Slot0Tail20 = (word 1947618255 318487784 1847762536 1561763931 196099264 1419456006 1682765141 852792235) := by
  rw [First07Slot0Tail20]
  exact horner_step _ _ _ _ _ First07Slot0Horner21 First07Slot0Cell20
def First07Slot0Tail19 : List WideExact := (word 856003992 0 0 0 0 0 0 0) :: First07Slot0Tail20
theorem First07Slot0Horner19 : horner PinnedGamma First07Slot0Tail19 = (word 880925261 1001170227 360630943 228502252 1523535652 1528136104 281093042 1787975823) := by
  rw [First07Slot0Tail19]
  exact horner_step _ _ _ _ _ First07Slot0Horner20 First07Slot0Cell19
def First07Slot0Tail18 : List WideExact := (word 1094278875 0 0 0 0 0 0 0) :: First07Slot0Tail19
theorem First07Slot0Horner18 : horner PinnedGamma First07Slot0Tail18 = (word 1461105980 836297522 1135368294 1732341638 723326147 67528146 726073748 1259849449) := by
  rw [First07Slot0Tail18]
  exact horner_step _ _ _ _ _ First07Slot0Horner19 First07Slot0Cell18
def First07Slot0Tail17 : List WideExact := (word 1368180760 0 0 0 0 0 0 0) :: First07Slot0Tail18
theorem First07Slot0Horner17 : horner PinnedGamma First07Slot0Tail17 = (word 865247874 554788152 1880212888 1660700531 1336551726 891000348 58750894 373697721) := by
  rw [First07Slot0Tail17]
  exact horner_step _ _ _ _ _ First07Slot0Horner18 First07Slot0Cell17
def First07Slot0Tail16 : List WideExact := (word 2115266004 0 0 0 0 0 0 0) :: First07Slot0Tail17
theorem First07Slot0Horner16 : horner PinnedGamma First07Slot0Tail16 = (word 1277227835 535913279 856045630 1074908797 925086220 308636963 562375213 1040234105) := by
  rw [First07Slot0Tail16]
  exact horner_step _ _ _ _ _ First07Slot0Horner17 First07Slot0Cell16
def First07Slot0Tail15 : List WideExact := (word 902868150 0 0 0 0 0 0 0) :: First07Slot0Tail16
theorem First07Slot0Horner15 : horner PinnedGamma First07Slot0Tail15 = (word 1656047521 196990465 601495918 1020283036 498427470 1726964627 1577917552 1587088922) := by
  rw [First07Slot0Tail15]
  exact horner_step _ _ _ _ _ First07Slot0Horner16 First07Slot0Cell15
def First07Slot0Tail14 : List WideExact := (word 1837459806 0 0 0 0 0 0 0) :: First07Slot0Tail15
theorem First07Slot0Horner14 : horner PinnedGamma First07Slot0Tail14 = (word 5808654 325783084 1125824051 1804875931 159524807 614066001 154451486 851829236) := by
  rw [First07Slot0Tail14]
  exact horner_step _ _ _ _ _ First07Slot0Horner15 First07Slot0Cell14
def First07Slot0Tail13 : List WideExact := (word 1007388951 0 0 0 0 0 0 0) :: First07Slot0Tail14
theorem First07Slot0Horner13 : horner PinnedGamma First07Slot0Tail13 = (word 1300228527 1380698209 1844940790 289180330 970500705 1616717294 660509461 1566881489) := by
  rw [First07Slot0Tail13]
  exact horner_step _ _ _ _ _ First07Slot0Horner14 First07Slot0Cell13
def First07Slot0Tail12 : List WideExact := (word 1232266141 0 0 0 0 0 0 0) :: First07Slot0Tail13
theorem First07Slot0Horner12 : horner PinnedGamma First07Slot0Tail12 = (word 2125858277 707139393 1831446855 2045524847 667709888 1483650186 792422836 799080491) := by
  rw [First07Slot0Tail12]
  exact horner_step _ _ _ _ _ First07Slot0Horner13 First07Slot0Cell12
def First07Slot0Tail11 : List WideExact := (word 1665926145 0 0 0 0 0 0 0) :: First07Slot0Tail12
theorem First07Slot0Horner11 : horner PinnedGamma First07Slot0Tail11 = (word 774027949 655111699 237977720 2049121477 814796784 41388099 1039686458 1535522502) := by
  rw [First07Slot0Tail11]
  exact horner_step _ _ _ _ _ First07Slot0Horner12 First07Slot0Cell11
def First07Slot0Tail10 : List WideExact := (word 738887075 0 0 0 0 0 0 0) :: First07Slot0Tail11
theorem First07Slot0Horner10 : horner PinnedGamma First07Slot0Tail10 = (word 1857036414 365995437 300267677 1446316387 605079158 2070819846 1927297767 334439154) := by
  rw [First07Slot0Tail10]
  exact horner_step _ _ _ _ _ First07Slot0Horner11 First07Slot0Cell10
def First07Slot0Tail9 : List WideExact := (word 1671987087 0 0 0 0 0 0 0) :: First07Slot0Tail10
theorem First07Slot0Horner9 : horner PinnedGamma First07Slot0Tail9 = (word 1354536716 222940047 1715828899 1077533347 436203144 767282423 1885241582 954090432) := by
  rw [First07Slot0Tail9]
  exact horner_step _ _ _ _ _ First07Slot0Horner10 First07Slot0Cell9
def First07Slot0Tail8 : List WideExact := (word 1046769610 0 0 0 0 0 0 0) :: First07Slot0Tail9
theorem First07Slot0Horner8 : horner PinnedGamma First07Slot0Tail8 = (word 1384609385 409824363 1400652329 511821557 593162420 1054245557 1271054001 1872795838) := by
  rw [First07Slot0Tail8]
  exact horner_step _ _ _ _ _ First07Slot0Horner9 First07Slot0Cell8
def First07Slot0Tail7 : List WideExact := (word 1678277457 0 0 0 0 0 0 0) :: First07Slot0Tail8
theorem First07Slot0Horner7 : horner PinnedGamma First07Slot0Tail7 = (word 1477347024 327570305 1742139900 2099839535 678158624 941707602 2128558735 1843676105) := by
  rw [First07Slot0Tail7]
  exact horner_step _ _ _ _ _ First07Slot0Horner8 First07Slot0Cell7
def First07Slot0Tail6 : List WideExact := (word 1540589070 0 0 0 0 0 0 0) :: First07Slot0Tail7
theorem First07Slot0Horner6 : horner PinnedGamma First07Slot0Tail6 = (word 1177479929 810955391 536113759 1278790677 1787177374 313010211 1962645931 481184022) := by
  rw [First07Slot0Tail6]
  exact horner_step _ _ _ _ _ First07Slot0Horner7 First07Slot0Cell6
def First07Slot0Tail5 : List WideExact := (word 1009632312 0 0 0 0 0 0 0) :: First07Slot0Tail6
theorem First07Slot0Horner5 : horner PinnedGamma First07Slot0Tail5 = (word 1817191150 1170678127 1770994730 483730303 1372783328 496116534 666205843 1228700075) := by
  rw [First07Slot0Tail5]
  exact horner_step _ _ _ _ _ First07Slot0Horner6 First07Slot0Cell5
def First07Slot0Tail4 : List WideExact := (word 1078117572 0 0 0 0 0 0 0) :: First07Slot0Tail5
theorem First07Slot0Horner4 : horner PinnedGamma First07Slot0Tail4 = (word 2136136922 623918589 347462171 249875311 1412674889 722591263 1070228098 661214150) := by
  rw [First07Slot0Tail4]
  exact horner_step _ _ _ _ _ First07Slot0Horner5 First07Slot0Cell4
def First07Slot0Tail3 : List WideExact := (word 394586548 0 0 0 0 0 0 0) :: First07Slot0Tail4
theorem First07Slot0Horner3 : horner PinnedGamma First07Slot0Tail3 = (word 1450971751 1576489686 1893935329 1347176240 1723819619 227417870 1672679950 347117002) := by
  rw [First07Slot0Tail3]
  exact horner_step _ _ _ _ _ First07Slot0Horner4 First07Slot0Cell3
def First07Slot0Tail2 : List WideExact := (word 1472993639 0 0 0 0 0 0 0) :: First07Slot0Tail3
theorem First07Slot0Horner2 : horner PinnedGamma First07Slot0Tail2 = (word 1142143484 1298995250 1647688269 753739233 1517060308 859230046 1026336887 293822857) := by
  rw [First07Slot0Tail2]
  exact horner_step _ _ _ _ _ First07Slot0Horner3 First07Slot0Cell2
def First07Slot0Tail1 : List WideExact := (word 1469206739 0 0 0 0 0 0 0) :: First07Slot0Tail2
theorem First07Slot0Horner1 : horner PinnedGamma First07Slot0Tail1 = (word 1181797923 1633576283 730296014 2095296375 206969743 773694509 415222262 1785030) := by
  rw [First07Slot0Tail1]
  exact horner_step _ _ _ _ _ First07Slot0Horner2 First07Slot0Cell1
def First07Slot0Tail0 : List WideExact := (word 828838418 0 0 0 0 0 0 0) :: First07Slot0Tail1
theorem First07Slot0Horner0 : horner PinnedGamma First07Slot0Tail0 = (word 2056276278 1534790549 169731092 747991997 1671715735 1856511748 1088183008 2092077920) := by
  rw [First07Slot0Tail0]
  exact horner_step _ _ _ _ _ First07Slot0Horner1 First07Slot0Cell0
theorem First07Slot0Spine : List.ofFn First07Slot0 = First07Slot0Tail0 := by rfl
attribute [local irreducible] PinnedGamma word
theorem First07Slot0Actual : TwoFoldExtraction.batchedWord
    (LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
      (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2) PinnedGamma
    (AspisR1.childIndex (⟨202807,by omega⟩ : Fin 262144) 0) = (word 2056276278 1534790549 169731092 747991997 1671715735 1856511748 1088183008 2092077920) := by
  rw [first_batched_horner,First07Word0,First07Slot0Spine,First07Slot0Horner0]
#print axioms First07Slot0Actual
end AspisRefine.PinnedArithmetic
