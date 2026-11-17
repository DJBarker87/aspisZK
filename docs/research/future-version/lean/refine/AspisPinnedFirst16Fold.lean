import AspisPinnedFirst16Slot0
import AspisPinnedFirst16Slot1
import AspisPinnedFirst16Slot2
import AspisPinnedFirst16Slot3
import AspisPinnedFirstGeometry16
import AspisPinnedSecondValue16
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
def First16FoldCoefficients : Fin 4 → WideExact := ![(word 1372916831 1737352584 1830550124 2069870124 300000831 261054319 1924477907 1156337405),(word 2005467439 1615851892 2028524737 245898525 2029268725 1723952742 17277874 462591883),(word 2099137257 44300181 1596767647 1496172484 1932663832 674564266 349143807 151576262),(word 733141737 771013455 1900855782 77266499 686755793 1141161203 1908249458 1533576731)]
def First16FoldFibre : Fin 4 → WideExact := ![(word 1481220876 1245358638 1304716313 358542947 409182195 683454104 1081285115 1466877422),(word 1313712266 1439061633 555711716 306030836 214557779 1761291480 250480078 1778935678),(word 1389732861 1697450126 1357487953 1495271298 1005294574 524783004 1987257854 277280932),(word 1307001321 420056292 1956800867 1824668121 1718452423 222172335 83921287 1102255588)]
theorem First16FoldWords : FirstFold.fibre
    (TwoFoldExtraction.batchedWord (LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
      (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2) PinnedGamma)
    ⟨252307,by omega⟩ = First16FoldFibre := by
  funext t
  fin_cases t
  · exact First16Slot0Actual
  · exact First16Slot1Actual
  · exact First16Slot2Actual
  · exact First16Slot3Actual
theorem First16FoldPlus0 : (word 1372916831 1737352584 1830550124 2069870124 300000831 261054319 1924477907 1156337405) + (word 1723906508 0 0 0 0 0 0 0) * (word 2099137257 44300181 1596767647 1496172484 1932663832 674564266 349143807 151576262) = (word 1397466571 268468312 2003955838 1406028715 311869987 1222372792 1739624420 1622906550) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (3618716379900485387) 1397466571 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (76369372068830532) 268468312 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2752678140257696800) 2003955838 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2579261484327995996) 1406028715 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3331731758061019487) 311869987 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1162885728482697447) 1222372792 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (601891283039673863) 1739624420 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (261303305676450501) 1622906550 2147483647).mpr (by norm_num)
theorem First16FoldProduct0 : (word 0 0 0 0 0 0 0 0) + (word 1723906508 0 0 0 0 0 0 0) * (word 2099137257 44300181 1596767647 1496172484 1932663832 674564266 349143807 151576262) = (word 24549740 678599375 173405714 1483642238 11869156 961318473 1962630160 466569145) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (3618716378527568556) 24549740 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (76369370331477948) 678599375 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2752678138427146676) 173405714 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2579261482258125872) 1483642238 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3331731757761018656) 11869156 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1162885728221643128) 961318473 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (601891281115195956) 1962630160 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (261303304520113096) 466569145 2147483647).mpr (by norm_num)
theorem First16FoldMinus0 : (word 1372916831 1737352584 1830550124 2069870124 300000831 261054319 1924477907 1156337405) - (word 24549740 678599375 173405714 1483642238 11869156 961318473 1962630160 466569145) = (word 1348367091 1058753209 1657144410 586227886 288131675 1447219493 2109331394 689768260) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1348367091) 1348367091 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1058753209) 1058753209 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1657144410) 1657144410 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (586227886) 586227886 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (288131675) 288131675 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-700264154) 1447219493 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-38152253) 2109331394 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (689768260) 689768260 2147483647).mpr (by norm_num)
theorem First16FoldPlus1 : (word 2005467439 1615851892 2028524737 245898525 2029268725 1723952742 17277874 462591883) + (word 1723906508 0 0 0 0 0 0 0) * (word 733141737 771013455 1900855782 77266499 686755793 1141161203 1908249458 1533576731) = (word 840312324 1960149625 631656486 601593675 494859551 1173212019 7657344 459793509) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1263867813706191835) 840312324 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1329155114445917032) 1960149625 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3276897655387753993) 631656486 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (133200220722374017) 601593675 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1183902782988669569) 494859551 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1967255226252761866) 1173212019 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3289643659550950538) 7657344 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2643742907550857231) 459793509 2147483647).mpr (by norm_num)
theorem First16FoldProduct1 : (word 0 0 0 0 0 0 0 0) + (word 1723906508 0 0 0 0 0 0 0) * (word 733141737 771013455 1900855782 77266499 686755793 1141161203 1908249458 1533576731) = (word 982328532 344297733 750615396 355695150 613074473 1596742924 2137863117 2144685273) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1263867811700724396) 982328532 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1329155112830065140) 344297733 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3276897653359229256) 750615396 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (133200220476475492) 355695150 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1183902780959400844) 613074473 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1967255224528809124) 1596742924 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3289643659533672664) 2137863117 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2643742907088265348) 2144685273 2147483647).mpr (by norm_num)
theorem First16FoldMinus1 : (word 2005467439 1615851892 2028524737 245898525 2029268725 1723952742 17277874 462591883) - (word 982328532 344297733 750615396 355695150 613074473 1596742924 2137863117 2144685273) = (word 1023138907 1271554159 1277909341 2037687022 1416194252 127209818 26898404 465390257) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1023138907) 1023138907 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1271554159) 1271554159 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1277909341) 1277909341 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-109796625) 2037687022 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1416194252) 1416194252 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (127209818) 127209818 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2120585243) 26898404 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1682093390) 465390257 2147483647).mpr (by norm_num)
theorem First16FoldEvaluation0 : (word 1397466571 268468312 2003955838 1406028715 311869987 1222372792 1739624420 1622906550) + (word 1660148387 0 0 0 0 0 0 0) * (word 840312324 1960149625 631656486 601593675 494859551 1173212019 7657344 459793509) = (word 1481220876 1245358638 1304716313 358542947 409182195 683454104 1081285115 1466877422) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1395043150662287959) 1481220876 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3254139238490873187) 1245358638 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1048643498374943920) 1304716313 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (998734770586680940) 358542947 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (821540285696064224) 409182195 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1947706042174236145) 683454104 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12712329029928548) 1081285115 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (763325453942326533) 1466877422 2147483647).mpr (by norm_num)
theorem First16FoldEvalProduct1 : (word 0 0 0 0 0 0 0 0) + (word 1660148387 0 0 0 0 0 0 0) * (word 840312324 1960149625 631656486 601593675 494859551 1173212019 7657344 459793509) = (word 83754305 976890326 1448244122 1099997879 97312208 1608564959 1489144342 1991454519) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1395043149264821388) 83754305 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3254139238222404875) 976890326 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1048643496370988082) 1448244122 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (998734769180652225) 1099997879 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (821540285384194237) 97312208 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1947706040951863353) 1608564959 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12712327290304128) 1489144342 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (763325452319419983) 1991454519 2147483647).mpr (by norm_num)
theorem First16FoldEvaluation1 : (word 1397466571 268468312 2003955838 1406028715 311869987 1222372792 1739624420 1622906550) - (word 83754305 976890326 1448244122 1099997879 97312208 1608564959 1489144342 1991454519) = (word 1313712266 1439061633 555711716 306030836 214557779 1761291480 250480078 1778935678) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1313712266) 1313712266 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-708422014) 1439061633 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (555711716) 555711716 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (306030836) 306030836 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (214557779) 214557779 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-386192167) 1761291480 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (250480078) 250480078 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-368547969) 1778935678 2147483647).mpr (by norm_num)
theorem First16FoldEvaluation2 : (word 1348367091 1058753209 1657144410 586227886 288131675 1447219493 2109331394 689768260) + (word 487335260 0 0 0 0 0 0 0) * (word 1023138907 1271554159 1277909341 2037687022 1416194252 127209818 26898404 465390257) = (word 1389732861 1697450126 1357487953 1495271298 1005294574 524783004 1987257854 277280932) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (498611666607327911) 1389732861 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (619673177739099549) 1697450126 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (622770282609808070) 1357487953 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (993036735251223606) 1495271298 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (690161394297057195) 1005294574 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (61993831176802173) 524783004 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13108542816256434) 1987257854 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (226801082586330080) 277280932 2147483647).mpr (by norm_num)
theorem First16FoldEvalProduct3 : (word 0 0 0 0 0 0 0 0) + (word 487335260 0 0 0 0 0 0 0) * (word 1023138907 1271554159 1277909341 2037687022 1416194252 127209818 26898404 465390257) = (word 41365770 638696917 1847827190 909043412 717162899 1225047158 2025410107 1734996319) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (498611665258960820) 41365770 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (619673176680346340) 638696917 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (622770280952663660) 1847827190 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (993036734664995720) 909043412 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (690161394008925520) 717162899 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (61993829729582680) 1225047158 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13108540706925040) 2025410107 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (226801081896561820) 1734996319 2147483647).mpr (by norm_num)
theorem First16FoldEvaluation3 : (word 1348367091 1058753209 1657144410 586227886 288131675 1447219493 2109331394 689768260) - (word 41365770 638696917 1847827190 909043412 717162899 1225047158 2025410107 1734996319) = (word 1307001321 420056292 1956800867 1824668121 1718452423 222172335 83921287 1102255588) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1307001321) 1307001321 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (420056292) 420056292 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-190682780) 1956800867 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-322815526) 1824668121 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-429031224) 1718452423 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (222172335) 222172335 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (83921287) 83921287 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1045228059) 1102255588 2147483647).mpr (by norm_num)
theorem First16FoldNegY : -(word 1660148387 0 0 0 0 0 0 0) = (word 487335260 0 0 0 0 0 0 0) := by
  ext <;> norm_num [word]
  exact (ZMod.intCast_eq_intCast_iff' (-1660148387) 487335260 2147483647).mpr (by norm_num)
theorem First16FoldEvaluation : FirstFold.fibreEvaluate ⟨252307,by omega⟩ First16FoldCoefficients = First16FoldFibre := by
  unfold FirstFold.fibreEvaluate
  rw [FirstGeometry16X,FirstGeometry16Y,First16FoldNegY]
  unfold First16FoldCoefficients
  rw [radix4_evaluate_normalized,First16FoldPlus0,First16FoldPlus1]
  have p0 : (word 1723906508 0 0 0 0 0 0 0) * (word 2099137257 44300181 1596767647 1496172484 1932663832 674564266 349143807 151576262) = (word 24549740 678599375 173405714 1483642238 11869156 961318473 1962630160 466569145) := by simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using First16FoldProduct0
  have p1 : (word 1723906508 0 0 0 0 0 0 0) * (word 733141737 771013455 1900855782 77266499 686755793 1141161203 1908249458 1533576731) = (word 982328532 344297733 750615396 355695150 613074473 1596742924 2137863117 2144685273) := by simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using First16FoldProduct1
  rw [p0,p1,First16FoldMinus0,First16FoldMinus1]
  have ep1 : (word 1660148387 0 0 0 0 0 0 0) * (word 840312324 1960149625 631656486 601593675 494859551 1173212019 7657344 459793509) = (word 83754305 976890326 1448244122 1099997879 97312208 1608564959 1489144342 1991454519) := by simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using First16FoldEvalProduct1
  have ep3 : (word 487335260 0 0 0 0 0 0 0) * (word 1023138907 1271554159 1277909341 2037687022 1416194252 127209818 26898404 465390257) = (word 41365770 638696917 1847827190 909043412 717162899 1225047158 2025410107 1734996319) := by simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using First16FoldEvalProduct3
  rw [First16FoldEvaluation0,First16FoldEvaluation2,ep1,ep3,First16FoldEvaluation1,First16FoldEvaluation3]
  rfl
theorem First16FoldHornerCell3 : (word 733141737 771013455 1900855782 77266499 686755793 1141161203 1908249458 1533576731) + (word 1361318910 364259840 1651809092 932083656 895105837 2013534656 171579535 1818913953) * (word 0 0 0 0 0 0 0 0) = (word 733141737 771013455 1900855782 77266499 686755793 1141161203 1908249458 1533576731) := by
  exact horner_zero_cell _ _
theorem First16FoldHornerCell2 : (word 2099137257 44300181 1596767647 1496172484 1932663832 674564266 349143807 151576262) + (word 1361318910 364259840 1651809092 932083656 895105837 2013534656 171579535 1818913953) * (word 733141737 771013455 1900855782 77266499 686755793 1141161203 1908249458 1533576731) = (word 1409010198 1608186184 1974516836 722200257 1583523519 881246796 262833877 1286502996) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-8381852019721212390) 1409010198 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18165567077126560575) 1608186184 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-7289288590263959781) 1974516836 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10164889214859740410) 722200257 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4343085312102227734) 1583523519 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21443384803344406668) 881246796 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2379120733895908205) 262833877 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10670292499538738517) 1286502996 2147483647).mpr (by norm_num)
theorem First16FoldHornerCell1 : (word 2005467439 1615851892 2028524737 245898525 2029268725 1723952742 17277874 462591883) + (word 1361318910 364259840 1651809092 932083656 895105837 2013534656 171579535 1818913953) * (word 1409010198 1608186184 1974516836 722200257 1583523519 881246796 262833877 1286502996) = (word 1487885542 1588304966 883011474 860226000 1291551669 1116007600 1868035674 1956294528) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-8609300211788671292) 1487885542 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17095768250478419704) 1588304966 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2392361925791420271) 883011474 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8752080874202905456) 860226000 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-9707300124578150456) 1291551669 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16484112214534275899) 1116007600 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-686706513289982406) 1868035674 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12239712433922526278) 1956294528 2147483647).mpr (by norm_num)
theorem First16FoldHornerCell0 : (word 1372916831 1737352584 1830550124 2069870124 300000831 261054319 1924477907 1156337405) + (word 1361318910 364259840 1651809092 932083656 895105837 2013534656 171579535 1818913953) * (word 1487885542 1588304966 883011474 860226000 1291551669 1116007600 1868035674 1956294528) = (word 506433252 2065346789 748094019 167038316 1342910799 927755682 1552918241 2035407598) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-15687252050941824984) 506433252 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19879875821700361579) 2065346789 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-9434146039936277005) 748094019 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13331724677134758782) 167038316 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-7542829218306574403) 1342910799 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19708969934391592487) 927755682 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-651828389880583215) 1552918241 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11917680731952358389) 2035407598 2147483647).mpr (by norm_num)
def First16FoldTail4 : List WideExact := []
theorem First16FoldHorner4 : horner Opening0Point First16FoldTail4 = (word 0 0 0 0 0 0 0 0) := by rfl
def First16FoldTail3 : List WideExact := (word 733141737 771013455 1900855782 77266499 686755793 1141161203 1908249458 1533576731) :: First16FoldTail4
theorem First16FoldHorner3 : horner Opening0Point First16FoldTail3 = (word 733141737 771013455 1900855782 77266499 686755793 1141161203 1908249458 1533576731) := by
  rw [First16FoldTail3]
  exact horner_step _ _ _ _ _ First16FoldHorner4 First16FoldHornerCell3
def First16FoldTail2 : List WideExact := (word 2099137257 44300181 1596767647 1496172484 1932663832 674564266 349143807 151576262) :: First16FoldTail3
theorem First16FoldHorner2 : horner Opening0Point First16FoldTail2 = (word 1409010198 1608186184 1974516836 722200257 1583523519 881246796 262833877 1286502996) := by
  rw [First16FoldTail2]
  exact horner_step _ _ _ _ _ First16FoldHorner3 First16FoldHornerCell2
def First16FoldTail1 : List WideExact := (word 2005467439 1615851892 2028524737 245898525 2029268725 1723952742 17277874 462591883) :: First16FoldTail2
theorem First16FoldHorner1 : horner Opening0Point First16FoldTail1 = (word 1487885542 1588304966 883011474 860226000 1291551669 1116007600 1868035674 1956294528) := by
  rw [First16FoldTail1]
  exact horner_step _ _ _ _ _ First16FoldHorner2 First16FoldHornerCell1
def First16FoldTail0 : List WideExact := (word 1372916831 1737352584 1830550124 2069870124 300000831 261054319 1924477907 1156337405) :: First16FoldTail1
theorem First16FoldHorner0 : horner Opening0Point First16FoldTail0 = (word 506433252 2065346789 748094019 167038316 1342910799 927755682 1552918241 2035407598) := by
  rw [First16FoldTail0]
  exact horner_step _ _ _ _ _ First16FoldHorner1 First16FoldHornerCell0
theorem First16FoldSpine : List.ofFn First16FoldCoefficients = First16FoldTail0 := by rfl
attribute [local irreducible] word Opening0Point PinnedGamma
theorem First16FoldActual : FirstFold.foldWord Opening0Point
    (TwoFoldExtraction.batchedWord (LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
      (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2) PinnedGamma)
    (pinnedQueries ⟨16,by omega⟩) = (words pinnedParsed pinnedQueries).final (pinnedQueries ⟨16,by omega⟩) := by
  have hc := first_channels _ (⟨252307,by omega⟩ : Fin 262144) First16FoldCoefficients (First16FoldWords.trans First16FoldEvaluation.symm)
  change FirstFold.foldWord Opening0Point _ (⟨252307,by omega⟩ : Fin 262144) = _
  rw [first_curve_horner _ _ _ _ hc,First16FoldSpine,First16FoldHorner0]
  have hv := congrFun Second16Fibre (3 : Fin 4)
  exact hv.symm
#print axioms First16FoldWords
#print axioms First16FoldEvaluation
#print axioms First16FoldActual
end AspisRefine.PinnedArithmetic
