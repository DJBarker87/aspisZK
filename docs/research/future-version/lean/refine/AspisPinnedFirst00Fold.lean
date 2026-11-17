import AspisPinnedFirst00Slot0
import AspisPinnedFirst00Slot1
import AspisPinnedFirst00Slot2
import AspisPinnedFirst00Slot3
import AspisPinnedFirstGeometry00
import AspisPinnedSecondValue00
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
def First00FoldCoefficients : Fin 4 → WideExact := ![(word 675128286 993758263 1233801649 1924459931 303880189 85641588 533878351 355190461),(word 1463828813 1375938956 171307495 1972558897 1687987570 1083895552 1614042743 323949042),(word 296710877 1431896593 1548327051 915203806 1064208544 1925314601 229242848 1316934750),(word 598799705 549325427 847609444 1605420597 1859564453 1009763138 461893360 828500764)]
def First00FoldFibre : Fin 4 → WideExact := ![(word 669431061 1410474659 1914442063 1884457285 1709514831 1224453512 1524920330 1249109226),(word 1537828247 1441035563 708302782 719211884 5508883 1646955762 662090514 909625237),(word 1131623944 237060679 1280955410 2111505016 87395810 1504673802 383378480 306918303),(word 1509113539 886462151 1031506341 835181892 1560584879 261450570 1712607727 1102592725)]
theorem First00FoldWords : FirstFold.fibre
    (TwoFoldExtraction.batchedWord (LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
      (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2) PinnedGamma)
    ⟨44215,by omega⟩ = First00FoldFibre := by
  funext t
  fin_cases t
  · exact First00Slot0Actual
  · exact First00Slot1Actual
  · exact First00Slot2Actual
  · exact First00Slot3Actual
theorem First00FoldPlus0 : (word 675128286 993758263 1233801649 1924459931 303880189 85641588 533878351 355190461) + (word 574790326 0 0 0 0 0 0 0) * (word 296710877 1431896593 1548327051 915203806 1064208544 1925314601 229242848 1316934750) = (word 1103629654 1425755111 237630599 228092761 857511857 1435704637 1093505422 5625408) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (170546542393704188) 1103629654 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (823040310482517581) 1425755111 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (889963411632710275) 237630599 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (526050295931640687) 228092761 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (611696776241625533) 857511857 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1106652207246991514) 1435704637 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (131766571868966799) 1093505422 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (756961354628418961) 5625408 2147483647).mpr (by norm_num)
theorem First00FoldProduct0 : (word 0 0 0 0 0 0 0 0) + (word 574790326 0 0 0 0 0 0 0) * (word 296710877 1431896593 1548327051 915203806 1064208544 1925314601 229242848 1316934750) = (word 428501368 431996848 1151312597 451116477 553631668 1350063049 559627071 1797918594) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (170546541718575902) 428501368 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (823040309488759318) 431996848 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (889963410398908626) 1151312597 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (526050294007180756) 451116477 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (611696775937745344) 553631668 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1106652207161349926) 1350063049 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (131766571335088448) 559627071 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (756961354273228500) 1797918594 2147483647).mpr (by norm_num)
theorem First00FoldMinus0 : (word 675128286 993758263 1233801649 1924459931 303880189 85641588 533878351 355190461) - (word 428501368 431996848 1151312597 451116477 553631668 1350063049 559627071 1797918594) = (word 246626918 561761415 82489052 1473343454 1897732168 883062186 2121734927 704755514) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (246626918) 246626918 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (561761415) 561761415 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (82489052) 82489052 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1473343454) 1473343454 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-249751479) 1897732168 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1264421461) 883062186 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-25748720) 2121734927 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1442728133) 704755514 2147483647).mpr (by norm_num)
theorem First00FoldPlus1 : (word 1463828813 1375938956 171307495 1972558897 1687987570 1083895552 1614042743 323949042) + (word 574790326 0 0 0 0 0 0 0) * (word 598799705 549325427 847609444 1605420597 1859564453 1009763138 461893360 828500764) = (word 1193659425 1808877989 779334775 297953109 830886693 1898280233 970130413 2026554490) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (344184279109482643) 1193659425 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (315746942641358158) 1808877989 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (487197708808746239) 779334775 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (922780230289303519) 297953109 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1068859659845869248) 830886693 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (580402084357698540) 1898280233 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (265491836585678103) 970130413 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (476214224554758106) 2026554490 2147483647).mpr (by norm_num)
theorem First00FoldProduct1 : (word 0 0 0 0 0 0 0 0) + (word 574790326 0 0 0 0 0 0 0) * (word 598799705 549325427 847609444 1605420597 1859564453 1009763138 461893360 828500764) = (word 1877314259 432939033 608027280 472877859 1290382770 814384681 1503571317 1702605448) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (344184277645653830) 1877314259 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (315746941265419202) 432939033 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (487197708637438744) 608027280 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (922780228316744622) 472877859 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1068859658157881678) 1290382770 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (580402083273802988) 814384681 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (265491834971635360) 1503571317 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (476214224230809064) 1702605448 2147483647).mpr (by norm_num)
theorem First00FoldMinus1 : (word 1463828813 1375938956 171307495 1972558897 1687987570 1083895552 1614042743 323949042) - (word 1877314259 432939033 608027280 472877859 1290382770 814384681 1503571317 1702605448) = (word 1733998201 942999923 1710763862 1499681038 397604800 269510871 110471426 768827241) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-413485446) 1733998201 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (942999923) 942999923 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-436719785) 1710763862 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1499681038) 1499681038 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (397604800) 397604800 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (269510871) 269510871 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (110471426) 110471426 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1378656406) 768827241 2147483647).mpr (by norm_num)
theorem First00FoldEvaluation0 : (word 1103629654 1425755111 237630599 228092761 857511857 1435704637 1093505422 5625408) + (word 157773799 0 0 0 0 0 0 0) * (word 1193659425 1808877989 779334775 297953109 830886693 1898280233 970130413 2026554490) = (word 669431061 1410474659 1914442063 1884457285 1709514831 1224453512 1524920330 1249109226) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (188328183298035229) 669431061 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (285393553677765322) 1410474659 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (122958608382190824) 1914442063 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (47009194158883852) 1884457285 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (131092150950668564) 1709514831 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (299498885362719804) 1224453512 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (153061161877954409) 1524920330 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (319737200773432918) 1249109226 2147483647).mpr (by norm_num)
theorem First00FoldEvalProduct1 : (word 0 0 0 0 0 0 0 0) + (word 157773799 0 0 0 0 0 0 0) * (word 1193659425 1808877989 779334775 297953109 830886693 1898280233 970130413 2026554490) = (word 1713285054 2132203195 1676811464 1656364524 852002974 1936232522 431414908 1243483818) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (188328182194405575) 1713285054 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (285393552252010211) 2132203195 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (122958608144560225) 1676811464 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (47009193930791091) 1656364524 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (131092150093156707) 852002974 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (299498883927015167) 1936232522 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (153061160784448987) 431414908 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (319737200767807510) 1243483818 2147483647).mpr (by norm_num)
theorem First00FoldEvaluation1 : (word 1103629654 1425755111 237630599 228092761 857511857 1435704637 1093505422 5625408) - (word 1713285054 2132203195 1676811464 1656364524 852002974 1936232522 431414908 1243483818) = (word 1537828247 1441035563 708302782 719211884 5508883 1646955762 662090514 909625237) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-609655400) 1537828247 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-706448084) 1441035563 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1439180865) 708302782 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1428271763) 719211884 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5508883) 5508883 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-500527885) 1646955762 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (662090514) 662090514 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1237858410) 909625237 2147483647).mpr (by norm_num)
theorem First00FoldEvaluation2 : (word 246626918 561761415 82489052 1473343454 1897732168 883062186 2121734927 704755514) + (word 1989709848 0 0 0 0 0 0 0) * (word 1733998201 942999923 1710763862 1499681038 397604800 269510871 110471426 768827241) = (word 1131623944 237060679 1280955410 2111505016 87395810 1504673802 383378480 306918303) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (3450153297190610366) 1131623944 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1876296234018103119) 237060679 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3403923703906402028) 1280955410 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2983930131640805678) 2111505016 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (791118188069802568) 87395810 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (536248435054819794) 1504673802 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (219806086356538175) 383378480 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1529743133533124882) 306918303 2147483647).mpr (by norm_num)
theorem First00FoldEvalProduct3 : (word 0 0 0 0 0 0 0 0) + (word 1989709848 0 0 0 0 0 0 0) * (word 1733998201 942999923 1710763862 1499681038 397604800 269510871 110471426 768827241) = (word 884997026 1822782911 1198466358 638161562 337147289 621611616 409127200 1749646436) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (3450153296943983448) 884997026 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1876296233456341704) 1822782911 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3403923703823912976) 1198466358 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2983930130167462224) 638161562 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (791118186172070400) 337147289 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (536248434171757608) 621611616 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (219806084234803248) 409127200 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1529743132828369368) 1749646436 2147483647).mpr (by norm_num)
theorem First00FoldEvaluation3 : (word 246626918 561761415 82489052 1473343454 1897732168 883062186 2121734927 704755514) - (word 884997026 1822782911 1198466358 638161562 337147289 621611616 409127200 1749646436) = (word 1509113539 886462151 1031506341 835181892 1560584879 261450570 1712607727 1102592725) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-638370108) 1509113539 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1261021496) 886462151 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1115977306) 1031506341 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (835181892) 835181892 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1560584879) 1560584879 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (261450570) 261450570 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1712607727) 1712607727 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1044890922) 1102592725 2147483647).mpr (by norm_num)
theorem First00FoldNegY : -(word 157773799 0 0 0 0 0 0 0) = (word 1989709848 0 0 0 0 0 0 0) := by
  ext <;> norm_num [word]
  exact (ZMod.intCast_eq_intCast_iff' (-157773799) 1989709848 2147483647).mpr (by norm_num)
theorem First00FoldEvaluation : FirstFold.fibreEvaluate ⟨44215,by omega⟩ First00FoldCoefficients = First00FoldFibre := by
  unfold FirstFold.fibreEvaluate
  rw [FirstGeometry00X,FirstGeometry00Y,First00FoldNegY]
  unfold First00FoldCoefficients
  rw [radix4_evaluate_normalized,First00FoldPlus0,First00FoldPlus1]
  have p0 : (word 574790326 0 0 0 0 0 0 0) * (word 296710877 1431896593 1548327051 915203806 1064208544 1925314601 229242848 1316934750) = (word 428501368 431996848 1151312597 451116477 553631668 1350063049 559627071 1797918594) := by simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using First00FoldProduct0
  have p1 : (word 574790326 0 0 0 0 0 0 0) * (word 598799705 549325427 847609444 1605420597 1859564453 1009763138 461893360 828500764) = (word 1877314259 432939033 608027280 472877859 1290382770 814384681 1503571317 1702605448) := by simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using First00FoldProduct1
  rw [p0,p1,First00FoldMinus0,First00FoldMinus1]
  have ep1 : (word 157773799 0 0 0 0 0 0 0) * (word 1193659425 1808877989 779334775 297953109 830886693 1898280233 970130413 2026554490) = (word 1713285054 2132203195 1676811464 1656364524 852002974 1936232522 431414908 1243483818) := by simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using First00FoldEvalProduct1
  have ep3 : (word 1989709848 0 0 0 0 0 0 0) * (word 1733998201 942999923 1710763862 1499681038 397604800 269510871 110471426 768827241) = (word 884997026 1822782911 1198466358 638161562 337147289 621611616 409127200 1749646436) := by simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using First00FoldEvalProduct3
  rw [First00FoldEvaluation0,First00FoldEvaluation2,ep1,ep3,First00FoldEvaluation1,First00FoldEvaluation3]
  rfl
theorem First00FoldHornerCell3 : (word 598799705 549325427 847609444 1605420597 1859564453 1009763138 461893360 828500764) + (word 1361318910 364259840 1651809092 932083656 895105837 2013534656 171579535 1818913953) * (word 0 0 0 0 0 0 0 0) = (word 598799705 549325427 847609444 1605420597 1859564453 1009763138 461893360 828500764) := by
  exact horner_zero_cell _ _
theorem First00FoldHornerCell2 : (word 296710877 1431896593 1548327051 915203806 1064208544 1925314601 229242848 1316934750) + (word 1361318910 364259840 1651809092 932083656 895105837 2013534656 171579535 1818913953) * (word 598799705 549325427 847609444 1605420597 1859564453 1009763138 461893360 828500764) = (word 34095210 571372424 1597307550 1860991525 1620268245 33637344 2039036094 707526922) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-13791463512296227222) 34095210 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15435583499920345266) 571372424 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3160262372419174812) 1597307550 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9144769956084906622) 1860991525 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-7590610606768399078) 1620268245 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8197889421534020065) 33637344 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-912847394530433924) 2039036094 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9024439003011711517) 707526922 2147483647).mpr (by norm_num)
theorem First00FoldHornerCell1 : (word 1463828813 1375938956 171307495 1972558897 1687987570 1083895552 1614042743 323949042) + (word 1361318910 364259840 1651809092 932083656 895105837 2013534656 171579535 1818913953) * (word 34095210 571372424 1597307550 1860991525 1620268245 33637344 2039036094 707526922) = (word 1588850468 414532942 1247200305 759256891 1713533271 51540216 902712058 278248208) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-9374038031945532672) 1588850468 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (26820848118137335491) 414532942 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3301481810076552032) 1247200305 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14106773907003846391) 759256891 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-6025023128112148845) 1713533271 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13401635738711889807) 51540216 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1812236898425475907) 902712058 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8313767312953236585) 278248208 2147483647).mpr (by norm_num)
theorem First00FoldHornerCell0 : (word 675128286 993758263 1233801649 1924459931 303880189 85641588 533878351 355190461) + (word 1361318910 364259840 1651809092 932083656 895105837 2013534656 171579535 1818913953) * (word 1588850468 414532942 1247200305 759256891 1713533271 51540216 902712058 278248208) = (word 2074154308 2103561805 1714891708 659077954 972175930 895366718 1013038974 1933119384) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-1996091779446199535) 2074154308 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18161450033643057440) 2103561805 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2697241936248053052) 1714891708 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10178131037050684095) 659077954 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-668978012330157531) 972175930 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11728996948514090258) 895366718 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3016115073550317090) 1013038974 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8541901217610281930) 1933119384 2147483647).mpr (by norm_num)
def First00FoldTail4 : List WideExact := []
theorem First00FoldHorner4 : horner Opening0Point First00FoldTail4 = (word 0 0 0 0 0 0 0 0) := by rfl
def First00FoldTail3 : List WideExact := (word 598799705 549325427 847609444 1605420597 1859564453 1009763138 461893360 828500764) :: First00FoldTail4
theorem First00FoldHorner3 : horner Opening0Point First00FoldTail3 = (word 598799705 549325427 847609444 1605420597 1859564453 1009763138 461893360 828500764) := by
  rw [First00FoldTail3]
  exact horner_step _ _ _ _ _ First00FoldHorner4 First00FoldHornerCell3
def First00FoldTail2 : List WideExact := (word 296710877 1431896593 1548327051 915203806 1064208544 1925314601 229242848 1316934750) :: First00FoldTail3
theorem First00FoldHorner2 : horner Opening0Point First00FoldTail2 = (word 34095210 571372424 1597307550 1860991525 1620268245 33637344 2039036094 707526922) := by
  rw [First00FoldTail2]
  exact horner_step _ _ _ _ _ First00FoldHorner3 First00FoldHornerCell2
def First00FoldTail1 : List WideExact := (word 1463828813 1375938956 171307495 1972558897 1687987570 1083895552 1614042743 323949042) :: First00FoldTail2
theorem First00FoldHorner1 : horner Opening0Point First00FoldTail1 = (word 1588850468 414532942 1247200305 759256891 1713533271 51540216 902712058 278248208) := by
  rw [First00FoldTail1]
  exact horner_step _ _ _ _ _ First00FoldHorner2 First00FoldHornerCell1
def First00FoldTail0 : List WideExact := (word 675128286 993758263 1233801649 1924459931 303880189 85641588 533878351 355190461) :: First00FoldTail1
theorem First00FoldHorner0 : horner Opening0Point First00FoldTail0 = (word 2074154308 2103561805 1714891708 659077954 972175930 895366718 1013038974 1933119384) := by
  rw [First00FoldTail0]
  exact horner_step _ _ _ _ _ First00FoldHorner1 First00FoldHornerCell0
theorem First00FoldSpine : List.ofFn First00FoldCoefficients = First00FoldTail0 := by rfl
attribute [local irreducible] word Opening0Point PinnedGamma
theorem First00FoldActual : FirstFold.foldWord Opening0Point
    (TwoFoldExtraction.batchedWord (LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
      (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2) PinnedGamma)
    (pinnedQueries ⟨0,by omega⟩) = (words pinnedParsed pinnedQueries).final (pinnedQueries ⟨0,by omega⟩) := by
  have hc := first_channels _ (⟨44215,by omega⟩ : Fin 262144) First00FoldCoefficients (First00FoldWords.trans First00FoldEvaluation.symm)
  change FirstFold.foldWord Opening0Point _ (⟨44215,by omega⟩ : Fin 262144) = _
  rw [first_curve_horner _ _ _ _ hc,First00FoldSpine,First00FoldHorner0]
  have hv := congrFun Second00Fibre (3 : Fin 4)
  exact hv.symm
#print axioms First00FoldWords
#print axioms First00FoldEvaluation
#print axioms First00FoldActual
end AspisRefine.PinnedArithmetic
