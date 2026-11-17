import AspisPinnedFirst18Slot0
import AspisPinnedFirst18Slot1
import AspisPinnedFirst18Slot2
import AspisPinnedFirst18Slot3
import AspisPinnedFirstGeometry18
import AspisPinnedSecondValue18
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
def First18FoldCoefficients : Fin 4 → WideExact := ![(word 1709362912 1687609970 1493126551 814859516 74145526 1664809965 1581032557 1317936322),(word 1125160226 1743816236 1107944981 2131550171 1296193097 689056158 1525038488 293188361),(word 675869513 1529135347 1219318 1086274345 1209782625 1606922429 974818133 1158605101),(word 1989813517 485984781 1267006095 963436859 1363993239 243712727 1609355074 1625649345)]
def First18FoldFibre : Fin 4 → WideExact := ![(word 934846549 1018231379 988339825 484284810 415464891 860746438 380150733 1394211410),(word 687704689 65974371 2098347625 818981768 276381704 1549136584 436403857 966331357),(word 750563809 921619727 209139237 163821609 1154061488 91700750 2110807995 967314701),(word 169369307 449647109 529195870 1792349877 598157668 2010172441 1249283996 1943887820)]
theorem First18FoldWords : FirstFold.fibre
    (TwoFoldExtraction.batchedWord (LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
      (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2) PinnedGamma)
    ⟨121402,by omega⟩ = First18FoldFibre := by
  funext t
  fin_cases t
  · exact First18Slot0Actual
  · exact First18Slot1Actual
  · exact First18Slot2Actual
  · exact First18Slot3Actual
theorem First18FoldPlus0 : (word 1709362912 1687609970 1493126551 814859516 74145526 1664809965 1581032557 1317936322) + (word 266517972 0 0 0 0 0 0 0) * (word 675869513 1529135347 1219318 1086274345 1209782625 1606922429 974818133 1158605101) = (word 811275619 542102875 1543343725 651633289 1419665121 1204941511 408277295 106529560) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (180131373650750548) 811275619 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (407542053283566254) 542102875 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (324971653709647) 1543343725 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (289511636279887856) 651633289 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (322428811849982026) 1419665121 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (428273708603203953) 1204941511 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (259806553457018833) 408277295 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (308789083185311494) 106529560 2147483647).mpr (by norm_num)
theorem First18FoldProduct0 : (word 0 0 0 0 0 0 0 0) + (word 266517972 0 0 0 0 0 0 0) * (word 675869513 1529135347 1219318 1086274345 1209782625 1606922429 974818133 1158605101) = (word 1249396354 1001976552 50217174 1984257420 1345519595 1687615193 974728385 936076885) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (180131371941387636) 1249396354 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (407542051595956284) 1001976552 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (324970160583096) 50217174 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (289511635465028340) 1984257420 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (322428811775836500) 1345519595 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (428273706938393988) 1687615193 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (259806551875986276) 974728385 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (308789081867375172) 936076885 2147483647).mpr (by norm_num)
theorem First18FoldMinus0 : (word 1709362912 1687609970 1493126551 814859516 74145526 1664809965 1581032557 1317936322) - (word 1249396354 1001976552 50217174 1984257420 1345519595 1687615193 974728385 936076885) = (word 459966558 685633418 1442909377 978085743 876109578 2124678419 606304172 381859437) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (459966558) 459966558 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (685633418) 685633418 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1442909377) 1442909377 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1169397904) 978085743 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1271374069) 876109578 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-22805228) 2124678419 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (606304172) 606304172 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (381859437) 381859437 2147483647).mpr (by norm_num)
theorem First18FoldPlus1 : (word 1125160226 1743816236 1107944981 2131550171 1296193097 689056158 1525038488 293188361) + (word 266517972 0 0 0 0 0 0 0) * (word 1989813517 485984781 1267006095 963436859 1363993239 243712727 1609355074 1625649345) = (word 1329857867 1273807907 365056936 1102475140 1352432949 1260373242 36783851 421664738) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (530321064334187750) 1329857867 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (129523679998800368) 1273807907 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (337679896058984321) 365056936 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (256773239942280119) 1102475140 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (363528713176184405) 1352432949 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (64953822439685802) 1260373242 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (428922052075428416) 36783851 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (433264766905716701) 421664738 2147483647).mpr (by norm_num)
theorem First18FoldProduct1 : (word 0 0 0 0 0 0 0 0) + (word 266517972 0 0 0 0 0 0 0) * (word 1989813517 485984781 1267006095 963436859 1363993239 243712727 1609355074 1625649345) = (word 204697641 1677475318 1404595602 1118408616 56239852 571317084 659229010 128476377) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (530321063209027524) 204697641 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (129523678254984132) 1677475318 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (337679894951039340) 1404595602 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (256773237810729948) 1118408616 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (363528711879991308) 56239852 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (64953821750629644) 571317084 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (428922050550389928) 659229010 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (433264766612528340) 128476377 2147483647).mpr (by norm_num)
theorem First18FoldMinus1 : (word 1125160226 1743816236 1107944981 2131550171 1296193097 689056158 1525038488 293188361) - (word 204697641 1677475318 1404595602 1118408616 56239852 571317084 659229010 128476377) = (word 920462585 66340918 1850833026 1013141555 1239953245 117739074 865809478 164711984) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (920462585) 920462585 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (66340918) 66340918 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-296650621) 1850833026 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1013141555) 1013141555 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1239953245) 1239953245 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (117739074) 117739074 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (865809478) 865809478 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (164711984) 164711984 2147483647).mpr (by norm_num)
theorem First18FoldEvaluation0 : (word 811275619 542102875 1543343725 651633289 1419665121 1204941511 408277295 106529560) + (word 1624669734 0 0 0 0 0 0 0) * (word 1329857867 1273807907 365056936 1102475140 1352432949 1260373242 36783851 421664738) = (word 934846549 1018231379 988339825 484284810 415464891 860746438 380150733 1394211410) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (2160579827847972997) 934846549 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2069517153974889613) 1018231379 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (593096956649318749) 988339825 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1791157993097046049) 484284810 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2197256880924330687) 415464891 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2047690261025799139) 860746438 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (59761609827942929) 380150733 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (685065937830169252) 1394211410 2147483647).mpr (by norm_num)
theorem First18FoldEvalProduct1 : (word 0 0 0 0 0 0 0 0) + (word 1624669734 0 0 0 0 0 0 0) * (word 1329857867 1273807907 365056936 1102475140 1352432949 1260373242 36783851 421664738) = (word 123570930 476128504 1592479747 1980135168 1143283417 1803288574 2119357085 1287681850) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (2160579827036697378) 123570930 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2069517153432786738) 476128504 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (593096955105975024) 1592479747 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1791157992445412760) 1980135168 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2197256879504665566) 1143283417 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2047690259820857628) 1803288574 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (59761609419665634) 2119357085 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (685065937723639692) 1287681850 2147483647).mpr (by norm_num)
theorem First18FoldEvaluation1 : (word 811275619 542102875 1543343725 651633289 1419665121 1204941511 408277295 106529560) - (word 123570930 476128504 1592479747 1980135168 1143283417 1803288574 2119357085 1287681850) = (word 687704689 65974371 2098347625 818981768 276381704 1549136584 436403857 966331357) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (687704689) 687704689 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (65974371) 65974371 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-49136022) 2098347625 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1328501879) 818981768 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (276381704) 276381704 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-598347063) 1549136584 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1711079790) 436403857 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1181152290) 966331357 2147483647).mpr (by norm_num)
theorem First18FoldEvaluation2 : (word 459966558 685633418 1442909377 978085743 876109578 2124678419 606304172 381859437) + (word 522813913 0 0 0 0 0 0 0) * (word 920462585 66340918 1850833026 1013141555 1239953245 117739074 865809478 164711984) = (word 750563809 921619727 209139237 163821609 1154061488 91700750 2110807995 967314701) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (481230646293911663) 750563809 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (34683955617225552) 921619727 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (967641258075600115) 209139237 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (529684501770540458) 163821609 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (648264808831607263) 1154061488 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (61555628115614981) 91700750 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (452657241711971586) 2110807995 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (86113717254892829) 967314701 2147483647).mpr (by norm_num)
theorem First18FoldEvalProduct3 : (word 0 0 0 0 0 0 0 0) + (word 522813913 0 0 0 0 0 0 0) * (word 920462585 66340918 1850833026 1013141555 1239953245 117739074 865809478 164711984) = (word 290597251 235986309 913713507 1333219513 277951910 114505978 1504503823 585455264) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (481230645833945105) 290597251 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (34683954931592134) 235986309 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (967641256632690738) 913713507 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (529684500792454715) 1333219513 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (648264807955497685) 277951910 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (61555625990936562) 114505978 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (452657241105667414) 1504503823 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (86113716873033392) 585455264 2147483647).mpr (by norm_num)
theorem First18FoldEvaluation3 : (word 459966558 685633418 1442909377 978085743 876109578 2124678419 606304172 381859437) - (word 290597251 235986309 913713507 1333219513 277951910 114505978 1504503823 585455264) = (word 169369307 449647109 529195870 1792349877 598157668 2010172441 1249283996 1943887820) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (169369307) 169369307 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (449647109) 449647109 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (529195870) 529195870 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-355133770) 1792349877 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (598157668) 598157668 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2010172441) 2010172441 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-898199651) 1249283996 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-203595827) 1943887820 2147483647).mpr (by norm_num)
theorem First18FoldNegY : -(word 1624669734 0 0 0 0 0 0 0) = (word 522813913 0 0 0 0 0 0 0) := by
  ext <;> norm_num [word]
  exact (ZMod.intCast_eq_intCast_iff' (-1624669734) 522813913 2147483647).mpr (by norm_num)
theorem First18FoldEvaluation : FirstFold.fibreEvaluate ⟨121402,by omega⟩ First18FoldCoefficients = First18FoldFibre := by
  unfold FirstFold.fibreEvaluate
  rw [FirstGeometry18X,FirstGeometry18Y,First18FoldNegY]
  unfold First18FoldCoefficients
  rw [radix4_evaluate_normalized,First18FoldPlus0,First18FoldPlus1]
  have p0 : (word 266517972 0 0 0 0 0 0 0) * (word 675869513 1529135347 1219318 1086274345 1209782625 1606922429 974818133 1158605101) = (word 1249396354 1001976552 50217174 1984257420 1345519595 1687615193 974728385 936076885) := by simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using First18FoldProduct0
  have p1 : (word 266517972 0 0 0 0 0 0 0) * (word 1989813517 485984781 1267006095 963436859 1363993239 243712727 1609355074 1625649345) = (word 204697641 1677475318 1404595602 1118408616 56239852 571317084 659229010 128476377) := by simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using First18FoldProduct1
  rw [p0,p1,First18FoldMinus0,First18FoldMinus1]
  have ep1 : (word 1624669734 0 0 0 0 0 0 0) * (word 1329857867 1273807907 365056936 1102475140 1352432949 1260373242 36783851 421664738) = (word 123570930 476128504 1592479747 1980135168 1143283417 1803288574 2119357085 1287681850) := by simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using First18FoldEvalProduct1
  have ep3 : (word 522813913 0 0 0 0 0 0 0) * (word 920462585 66340918 1850833026 1013141555 1239953245 117739074 865809478 164711984) = (word 290597251 235986309 913713507 1333219513 277951910 114505978 1504503823 585455264) := by simpa only [show (word 0 0 0 0 0 0 0 0) = (0:WideExact) from rfl,zero_add] using First18FoldEvalProduct3
  rw [First18FoldEvaluation0,First18FoldEvaluation2,ep1,ep3,First18FoldEvaluation1,First18FoldEvaluation3]
  rfl
theorem First18FoldHornerCell3 : (word 1989813517 485984781 1267006095 963436859 1363993239 243712727 1609355074 1625649345) + (word 1361318910 364259840 1651809092 932083656 895105837 2013534656 171579535 1818913953) * (word 0 0 0 0 0 0 0 0) = (word 1989813517 485984781 1267006095 963436859 1363993239 243712727 1609355074 1625649345) := by
  exact horner_zero_cell _ _
theorem First18FoldHornerCell2 : (word 675869513 1529135347 1219318 1086274345 1209782625 1606922429 974818133 1158605101) + (word 1361318910 364259840 1651809092 932083656 895105837 2013534656 171579535 1818913953) * (word 1989813517 485984781 1267006095 963436859 1363993239 243712727 1609355074 1625649345) = (word 585342314 1206629290 2072733207 1828834307 1401586646 2040966117 136925338 1853809502) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-9153384071039921650) 585342314 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20520805176568355963) 1206629290 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3629908444870642920) 2072733207 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11126716567732992121) 1828834307 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4868416057084563184) 1401586646 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18188668808985602062) 2040966117 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2276220335382318062) 136925338 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11589396570953696718) 1853809502 2147483647).mpr (by norm_num)
theorem First18FoldHornerCell1 : (word 1125160226 1743816236 1107944981 2131550171 1296193097 689056158 1525038488 293188361) + (word 1361318910 364259840 1651809092 932083656 895105837 2013534656 171579535 1818913953) * (word 585342314 1206629290 2072733207 1828834307 1401586646 2040966117 136925338 1853809502) = (word 65449210 228629061 823923955 431333109 919700500 1733539256 1949319937 823054213) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-20155892418851969095) 65449210 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16067869837068043593) 228629061 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-8121297232415334767) 823923955 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8218209376056097582) 431333109 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-16959930623725858257) 919700500 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15622389096330556796) 1733539256 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3997494648927671445) 1949319937 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14333425329093849784) 823054213 2147483647).mpr (by norm_num)
theorem First18FoldHornerCell0 : (word 1709362912 1687609970 1493126551 814859516 74145526 1664809965 1581032557 1317936322) + (word 1361318910 364259840 1651809092 932083656 895105837 2013534656 171579535 1818913953) * (word 65449210 228629061 823923955 431333109 919700500 1733539256 1949319937 823054213) = (word 935174641 636225781 2083493281 1903539357 494864509 1104703587 517607753 2047968394) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-12004330841587218291) 935174641 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14611218266532681151) 636225781 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-7819865220893175395) 2083493281 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10940637562914196688) 1903539357 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-911214627750569410) 494864509 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14339125678687572662) 1104703587 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1721574671802010419) 517607753 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7754574712769213262) 2047968394 2147483647).mpr (by norm_num)
def First18FoldTail4 : List WideExact := []
theorem First18FoldHorner4 : horner Opening0Point First18FoldTail4 = (word 0 0 0 0 0 0 0 0) := by rfl
def First18FoldTail3 : List WideExact := (word 1989813517 485984781 1267006095 963436859 1363993239 243712727 1609355074 1625649345) :: First18FoldTail4
theorem First18FoldHorner3 : horner Opening0Point First18FoldTail3 = (word 1989813517 485984781 1267006095 963436859 1363993239 243712727 1609355074 1625649345) := by
  rw [First18FoldTail3]
  exact horner_step _ _ _ _ _ First18FoldHorner4 First18FoldHornerCell3
def First18FoldTail2 : List WideExact := (word 675869513 1529135347 1219318 1086274345 1209782625 1606922429 974818133 1158605101) :: First18FoldTail3
theorem First18FoldHorner2 : horner Opening0Point First18FoldTail2 = (word 585342314 1206629290 2072733207 1828834307 1401586646 2040966117 136925338 1853809502) := by
  rw [First18FoldTail2]
  exact horner_step _ _ _ _ _ First18FoldHorner3 First18FoldHornerCell2
def First18FoldTail1 : List WideExact := (word 1125160226 1743816236 1107944981 2131550171 1296193097 689056158 1525038488 293188361) :: First18FoldTail2
theorem First18FoldHorner1 : horner Opening0Point First18FoldTail1 = (word 65449210 228629061 823923955 431333109 919700500 1733539256 1949319937 823054213) := by
  rw [First18FoldTail1]
  exact horner_step _ _ _ _ _ First18FoldHorner2 First18FoldHornerCell1
def First18FoldTail0 : List WideExact := (word 1709362912 1687609970 1493126551 814859516 74145526 1664809965 1581032557 1317936322) :: First18FoldTail1
theorem First18FoldHorner0 : horner Opening0Point First18FoldTail0 = (word 935174641 636225781 2083493281 1903539357 494864509 1104703587 517607753 2047968394) := by
  rw [First18FoldTail0]
  exact horner_step _ _ _ _ _ First18FoldHorner1 First18FoldHornerCell0
theorem First18FoldSpine : List.ofFn First18FoldCoefficients = First18FoldTail0 := by rfl
attribute [local irreducible] word Opening0Point PinnedGamma
theorem First18FoldActual : FirstFold.foldWord Opening0Point
    (TwoFoldExtraction.batchedWord (LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
      (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2) PinnedGamma)
    (pinnedQueries ⟨18,by omega⟩) = (words pinnedParsed pinnedQueries).final (pinnedQueries ⟨18,by omega⟩) := by
  have hc := first_channels _ (⟨121402,by omega⟩ : Fin 262144) First18FoldCoefficients (First18FoldWords.trans First18FoldEvaluation.symm)
  change FirstFold.foldWord Opening0Point _ (⟨121402,by omega⟩ : Fin 262144) = _
  rw [first_curve_horner _ _ _ _ hc,First18FoldSpine,First18FoldHorner0]
  have hv := congrFun Second18Fibre (2 : Fin 4)
  exact hv.symm
#print axioms First18FoldWords
#print axioms First18FoldEvaluation
#print axioms First18FoldActual
end AspisRefine.PinnedArithmetic
