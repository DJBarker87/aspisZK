import AspisPinnedFirst14Inputs
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft OraclePortStoredDecisionDraftC4
open AspisRefine.Pinned AspisRefine.PinnedCertificates
attribute [local irreducible] proofBytes words
theorem First14Slot1Cell28 : (word 921169893 873500101 1782090420 444112690 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 0 0 0 0 0 0 0 0) = (word 921169893 873500101 1782090420 444112690 0 0 0 0) := by
  exact horner_zero_cell _ _
theorem First14Slot1Cell27 : (word 1927645836 164988249 848280261 755122961 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 921169893 873500101 1782090420 444112690 0 0 0 0) = (word 1309516483 1866827838 1424876699 209182937 1050256956 978995487 1722993278 683310339) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (3199042854794236341) 1309516483 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9227209420200100884) 1866827838 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2792956469663284834) 1424876699 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4418179179193226172) 209182937 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1602057642486945884) 1050256956 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6584283717795717838) 978995487 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3239916796224326700) 1722993278 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4744168932448740350) 683310339 2147483647).mpr (by norm_num)
theorem First14Slot1Cell26 : (word 131562802 193700430 1563509017 563140326 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1309516483 1866827838 1424876699 209182937 1050256956 978995487 1722993278 683310339) = (word 844324516 1687554087 1102810927 287163656 1698259159 127923480 1336844061 750314618) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (3158744679447995274) 844324516 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22486124170743153291) 1687554087 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3482712696893302193) 1102810927 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12917774632095020505) 287163656 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3188163468951559494) 1698259159 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18251275271859394754) 127923480 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5331605132607179231) 1336844061 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9594581506012695137) 750314618 2147483647).mpr (by norm_num)
theorem First14Slot1Cell25 : (word 936643111 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 844324516 1687554087 1102810927 287163656 1698259159 127923480 1336844061 750314618) = (word 629475524 1264260784 1121638997 1474244469 554209679 359237105 1352336147 72865806) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (2353912259101555535) 629475524 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19277347280269429822) 1264260784 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4528563986352404589) 1121638997 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10733987519679012325) 1474244469 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2541762508431835773) 554209679 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14911914076174417981) 359237105 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5539709416994570840) 1352336147 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7868697772821668398) 72865806 2147483647).mpr (by norm_num)
theorem First14Slot1Cell24 : (word 997892756 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 629475524 1264260784 1121638997 1474244469 554209679 359237105 1352336147 72865806) = (word 1554121620 1300588130 850730554 1264055197 1521520976 1497181234 1634311775 449338856) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (358239680198644070) 1554121620 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18108855390218632782) 1300588130 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1983946372925379788) 850730554 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9529380127727264290) 1264055197 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1450363815507991783) 1521520976 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12727093678330198950) 1497181234 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2275727225242229418) 1634311775 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8337189818477908471) 449338856 2147483647).mpr (by norm_num)
theorem First14Slot1Cell23 : (word 157876263 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1554121620 1300588130 850730554 1264055197 1521520976 1497181234 1634311775 449338856) = (word 727516885 634952005 631299156 1219965806 540443095 317981637 1697627153 2028739586) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-417194606607638681) 727516885 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22659076107413630443) 634952005 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3151557057910911855) 631299156 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14593309726674223018) 1219965806 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3079185113011950783) 540443095 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17861154070508921284) 317981637 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3320229285130147374) 1697627153 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11438651815486265743) 2028739586 2147483647).mpr (by norm_num)
theorem First14Slot1Cell22 : (word 1430304122 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 727516885 634952005 631299156 1219965806 540443095 317981637 1697627153 2028739586) = (word 924881845 1562666482 1038626829 956008897 1690397221 796264296 82325716 761900415) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-8427235756337549246) 924881845 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21710784455523434256) 1562666482 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-545119444791624052) 1038626829 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10248562071403175920) 956008897 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3395047481007100533) 1690397221 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16288974977269098116) 796264296 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (834503362098409486) 82325716 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9553559124495535789) 761900415 2147483647).mpr (by norm_num)
theorem First14Slot1Cell21 : (word 344980555 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 924881845 1562666482 1038626829 956008897 1690397221 796264296 82325716 761900415) = (word 1298390486 1245079471 224076787 1301410913 816147497 3418438 1877964471 1447466690) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4242681539832975717) 1298390486 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14739341380654274019) 1245079471 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1765843374001623440) 224076787 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10794536070041446821) 1301410913 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1847615772815424083) 816147497 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11947402577904714387) 3418438 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2113118372165638858) 1877964471 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9111985836808603922) 1447466690 2147483647).mpr (by norm_num)
theorem First14Slot1Cell20 : (word 710966598 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1298390486 1245079471 224076787 1301410913 816147497 3418438 1877964471 1447466690) = (word 815299047 1025660340 168175075 188924425 66297316 2028670374 812767726 531340173) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-5153089002473037773) 815299047 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21412912869531349012) 1025660340 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1387689652093322525) 168175075 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11025388119292553694) 188924425 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-628148200860884784) 66297316 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16900632381920433772) 2028670374 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1502715570577762875) 812767726 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8875954778674309083) 531340173 2147483647).mpr (by norm_num)
theorem First14Slot1Cell19 : (word 1873630526 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 815299047 1025660340 168175075 188924425 66297316 2028670374 812767726 531340173) = (word 1646449841 1188936115 2022242754 1776297736 1415878648 327669544 1249685709 1633361189) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-3937584051662287779) 1646449841 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10857803066325886200) 1188936115 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2604921977746092227) 2022242754 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8957500661050722366) 1776297736 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1637236132283032794) 1415878648 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10774600289030353765) 327669544 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-894628272907655129) 1249685709 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6585618555630353094) 1633361189 2147483647).mpr (by norm_num)
theorem First14Slot1Cell18 : (word 1505341084 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1646449841 1188936115 2022242754 1776297736 1415878648 327669544 1249685709 1633361189) = (word 1949432286 1355843746 1506936207 618294330 1860583060 278359140 1537809681 552485943) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4495688888421333933) 1949432286 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (27521767243653225889) 1355843746 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3871218804304337811) 1506936207 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14215238119699846325) 618294330 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-365441892406862461) 1860583060 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19966866901382352143) 278359140 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4387233251826332229) 1537809681 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13567752006706763539) 552485943 2147483647).mpr (by norm_num)
theorem First14Slot1Cell17 : (word 1250775898 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1949432286 1355843746 1506936207 618294330 1860583060 278359140 1537809681 552485943) = (word 1403675580 1310902583 1155392191 2028110477 1988542106 950996754 1353622762 441607481) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (5425595788914013820) 1403675580 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22906442666328373431) 1310902583 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7541544759295999165) 1155392191 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12693824915888895368) 2028110477 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6449468021898773660) 1988542106 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17526112797195012504) 950996754 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7384572724329847136) 1353622762 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9727863360268125400) 441607481 2147483647).mpr (by norm_num)
theorem First14Slot1Cell16 : (word 393088469 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1403675580 1310902583 1155392191 2028110477 1988542106 950996754 1353622762 441607481) = (word 165298982 96001525 1167313412 1971023585 566992518 123362236 353662873 1959634206) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-1871851326866026271) 165298982 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (24147060473544683215) 96001525 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4198602256453135616) 1167313412 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14933233552404278599) 1971023585 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2293059077211059292) 566992518 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17571973355473599075) 123362236 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3521765266085433829) 353662873 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12699388936428130100) 1959634206 2147483647).mpr (by norm_num)
theorem First14Slot1Cell15 : (word 1653059543 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 165298982 96001525 1167313412 1971023585 566992518 123362236 353662873 1959634206) = (word 1668352461 362908024 917970603 1801334079 457323960 840709520 1442582325 1363356973) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-12788370153936789603) 1668352461 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16840595867130259462) 362908024 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1766767175227358863) 917970603 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7729105195691906251) 1801334079 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-7126707146794696062) 457323960 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10871343289674410831) 840709520 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-982441395891422797) 1442582325 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9737901232331897348) 1363356973 2147483647).mpr (by norm_num)
theorem First14Slot1Cell14 : (word 596931269 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1668352461 362908024 917970603 1801334079 457323960 840709520 1442582325 1363356973) = (word 632311959 791657110 980580663 1095423328 227968725 616113187 166228480 869114050) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-6375232494603398925) 632311959 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21896531347004949523) 791657110 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (984627040598509328) 980580663 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11564718983056625685) 1095423328 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-560946979901256846) 227968725 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16446717054791987220) 616113187 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (930278946700159604) 166228480 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11060713794321680272) 869114050 2147483647).mpr (by norm_num)
theorem First14Slot1Cell13 : (word 607284008 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 632311959 791657110 980580663 1095423328 227968725 616113187 166228480 869114050) = (word 990685033 1685218259 2063043833 1587457898 1344027194 1688525499 550063895 1963987732) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-6130691917111503091) 990685033 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11689715784023406253) 1685218259 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1016542226552028028) 2063043833 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6999736533965508820) 1587457898 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3569232819866753303) 1344027194 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8996045711798967015) 1688525499 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-299558454784570177) 550063895 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7200877598693573383) 1963987732 2147483647).mpr (by norm_num)
theorem First14Slot1Cell12 : (word 1098469957 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 990685033 1685218259 2063043833 1587457898 1344027194 1688525499 550063895 1963987732) = (word 534649238 639681366 1456446038 804723014 1970121256 1182660132 1484841074 966438503) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-10855877263544697010) 534649238 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (25819094793580515194) 639681366 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-956102852544487604) 1456446038 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16074586197976828749) 804723014 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-6204596820666746359) 1970121256 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20011729261601624743) 1182660132 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1451332556081891816) 1484841074 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15333182376843271712) 966438503 2147483647).mpr (by norm_num)
theorem First14Slot1Cell11 : (word 17947440 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 534649238 639681366 1456446038 804723014 1970121256 1182660132 1484841074 966438503) = (word 518782533 601311853 2102247328 2134381362 859028493 1846506829 1264590896 128975136) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-319109498125457647) 518782533 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22838043065193937939) 601311853 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3730640636274144215) 2102247328 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12797832161814250009) 2134381362 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2125449121316045471) 859028493 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16095604845537480354) 1846506829 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5203918812901019394) 1264590896 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10980109474507629141) 128975136 2147483647).mpr (by norm_num)
theorem First14Slot1Cell10 : (word 1128435864 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 518782533 601311853 2102247328 2134381362 859028493 1846506829 1264590896 128975136) = (word 989622812 1194600094 984887507 293874096 963744096 1893301269 104968647 609768307) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-1825086498078951651) 989622812 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (23748837727835685485) 1194600094 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1319801170773045371) 984887507 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13533526840158890947) 293874096 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (913424424241679367) 963744096 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15607269076448652033) 1893301269 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2445435917815632833) 104968647 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13405852355623257103) 609768307 2147483647).mpr (by norm_num)
theorem First14Slot1Cell9 : (word 2112560721 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 989622812 1194600094 984887507 293874096 963744096 1893301269 104968647 609768307) = (word 1098108889 160933776 36258515 1623316992 1869953012 696119838 116771649 1680785860) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-3348665315895180652) 1098108889 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12187470167949867126) 160933776 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-227563995165740206) 36258515 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10287600090662571633) 1623316992 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1479783674507970872) 1869953012 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11146911165661733073) 696119838 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1217324463598350068) 116771649 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8375353567643978335) 1680785860 2147483647).mpr (by norm_num)
theorem First14Slot1Cell8 : (word 1598755170 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1098108889 160933776 36258515 1623316992 1869953012 696119838 116771649 1680785860) = (word 138239376 1956591588 76557374 749501137 758111424 445125165 1982318663 365582900) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-11803500452344346670) 138239376 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13758965236234970090) 1956591588 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (432647480976213775) 76557374 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9774852851835468045) 749501137 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4177274082600866292) 758111424 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10692609524566622911) 445125165 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-580797004867266591) 1982318663 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9268780840929178640) 365582900 2147483647).mpr (by norm_num)
theorem First14Slot1Cell7 : (word 2007865262 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 138239376 1956591588 76557374 749501137 758111424 445125165 1982318663 365582900) = (word 1148663702 1260517906 1087842676 1850927643 1279534114 787072998 1911352152 774632486) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-722666335984283137) 1148663702 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17725631586137131528) 1260517906 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (167820784334453050) 1087842676 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10134870076810482899) 1850927643 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (172824651204404717) 1279534114 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14112955694260105991) 787072998 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1468124255130305762) 1911352152 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6777895283369712754) 774632486 2147483647).mpr (by norm_num)
theorem First14Slot1Cell6 : (word 1157119261 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1148663702 1260517906 1087842676 1850927643 1279534114 787072998 1911352152 774632486) = (word 2056505008 1468888472 1715412293 965861594 1153997002 407332819 1664626798 687355630) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-2481000259188140064) 2056505008 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (25612274295089352200) 1468888472 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2707972218395414656) 1715412293 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14118996913830256401) 965861594 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1396031387949675133) 1153997002 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18667645009530310489) 407332819 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2967695367423488513) 1664626798 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12101651793467199115) 687355630 2147483647).mpr (by norm_num)
theorem First14Slot1Cell5 : (word 229506737 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 2056505008 1468888472 1715412293 965861594 1153997002 407332819 1664626798 687355630) = (word 1744553086 314000659 1614010575 1681667388 1492157597 1380916209 1459961900 1228895891) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (3464844143238353334) 1744553086 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (24675581369945208836) 314000659 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5861671014701869912) 1614010575 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13141342022038018903) 1681667388 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4881806711439045103) 1492157597 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18946359905808883718) 1380916209 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6079794854173717953) 1459961900 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10757710588745962752) 1228895891 2147483647).mpr (by norm_num)
theorem First14Slot1Cell4 : (word 1830956565 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1744553086 314000659 1614010575 1681667388 1492157597 1380916209 1459961900 1228895891) = (word 652007837 268277764 1095796326 1112032224 775157469 1173985784 1962191675 1918470698) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-3262263360503635942) 652007837 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (26007057746851419529) 268277764 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3734098360964753676) 1095796326 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14601259960135586488) 1112032224 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2043151932209397542) 775157469 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18857213774901086699) 1173985784 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3964524125953394651) 1962191675 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13560455734813570270) 1918470698 2147483647).mpr (by norm_num)
theorem First14Slot1Cell3 : (word 954900662 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 652007837 268277764 1095796326 1112032224 775157469 1173985784 1962191675 1918470698) = (word 1647607948 1080278450 566886194 1919422617 845495854 1250803485 201527410 382058220) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-6660583414010033355) 1647607948 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (24830395616454847274) 1080278450 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-6738109480181825) 566886194 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12269428799344248734) 1919422617 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1734908920389139680) 845495854 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18108660808823077114) 1250803485 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2128214458973106405) 201527410 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11448197022168213975) 382058220 2147483647).mpr (by norm_num)
theorem First14Slot1Cell2 : (word 1310870477 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1647607948 1080278450 566886194 1919422617 845495854 1250803485 201527410 382058220) = (word 862439788 803037197 1947084728 614436844 1328945145 1783197351 142084583 1409391381) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-6614898474754148439) 862439788 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14070289877872014297) 803037197 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (211325236911577435) 1947084728 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11013593347107276370) 614436844 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1620525380996653447) 1328945145 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11706999872826257902) 1783197351 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-921733095348152157) 142084583 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9875218054095959572) 1409391381 2147483647).mpr (by norm_num)
theorem First14Slot1Cell1 : (word 1938099589 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 862439788 803037197 1947084728 614436844 1328945145 1783197351 142084583 1409391381) = (word 402549756 812979670 623842957 432972164 1362309236 1195069938 271216015 1839177198) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-5514439378164982071) 402549756 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18338993178443690895) 812979670 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (628947479932052928) 623842957 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12011453073402372005) 432972164 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2765449331661806723) 1362309236 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14221702531385396155) 1195069938 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2837055519794655137) 271216015 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11480136659576313597) 1839177198 2147483647).mpr (by norm_num)
theorem First14Slot1Cell0 : (word 185610229 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 402549756 812979670 623842957 432972164 1362309236 1195069938 271216015 1839177198) = (word 81332240 1084912082 463258688 835010436 1573874168 2097599132 25216868 974029591) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-9561113103539055746) 81332240 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14159985382416298610) 1084912082 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1391011894563143642) 463258688 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9711747178790593101) 835010436 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-5398343284300647627) 1573874168 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11863071900056068230) 2097599132 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (468280052161802992) 25216868 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8614260557877772905) 974029591 2147483647).mpr (by norm_num)
def First14Slot1Tail29 : List WideExact := []
theorem First14Slot1Horner29 : horner PinnedGamma First14Slot1Tail29 = (word 0 0 0 0 0 0 0 0) := by rfl
def First14Slot1Tail28 : List WideExact := (word 921169893 873500101 1782090420 444112690 0 0 0 0) :: First14Slot1Tail29
theorem First14Slot1Horner28 : horner PinnedGamma First14Slot1Tail28 = (word 921169893 873500101 1782090420 444112690 0 0 0 0) := by
  rw [First14Slot1Tail28]
  exact horner_step _ _ _ _ _ First14Slot1Horner29 First14Slot1Cell28
def First14Slot1Tail27 : List WideExact := (word 1927645836 164988249 848280261 755122961 0 0 0 0) :: First14Slot1Tail28
theorem First14Slot1Horner27 : horner PinnedGamma First14Slot1Tail27 = (word 1309516483 1866827838 1424876699 209182937 1050256956 978995487 1722993278 683310339) := by
  rw [First14Slot1Tail27]
  exact horner_step _ _ _ _ _ First14Slot1Horner28 First14Slot1Cell27
def First14Slot1Tail26 : List WideExact := (word 131562802 193700430 1563509017 563140326 0 0 0 0) :: First14Slot1Tail27
theorem First14Slot1Horner26 : horner PinnedGamma First14Slot1Tail26 = (word 844324516 1687554087 1102810927 287163656 1698259159 127923480 1336844061 750314618) := by
  rw [First14Slot1Tail26]
  exact horner_step _ _ _ _ _ First14Slot1Horner27 First14Slot1Cell26
def First14Slot1Tail25 : List WideExact := (word 936643111 0 0 0 0 0 0 0) :: First14Slot1Tail26
theorem First14Slot1Horner25 : horner PinnedGamma First14Slot1Tail25 = (word 629475524 1264260784 1121638997 1474244469 554209679 359237105 1352336147 72865806) := by
  rw [First14Slot1Tail25]
  exact horner_step _ _ _ _ _ First14Slot1Horner26 First14Slot1Cell25
def First14Slot1Tail24 : List WideExact := (word 997892756 0 0 0 0 0 0 0) :: First14Slot1Tail25
theorem First14Slot1Horner24 : horner PinnedGamma First14Slot1Tail24 = (word 1554121620 1300588130 850730554 1264055197 1521520976 1497181234 1634311775 449338856) := by
  rw [First14Slot1Tail24]
  exact horner_step _ _ _ _ _ First14Slot1Horner25 First14Slot1Cell24
def First14Slot1Tail23 : List WideExact := (word 157876263 0 0 0 0 0 0 0) :: First14Slot1Tail24
theorem First14Slot1Horner23 : horner PinnedGamma First14Slot1Tail23 = (word 727516885 634952005 631299156 1219965806 540443095 317981637 1697627153 2028739586) := by
  rw [First14Slot1Tail23]
  exact horner_step _ _ _ _ _ First14Slot1Horner24 First14Slot1Cell23
def First14Slot1Tail22 : List WideExact := (word 1430304122 0 0 0 0 0 0 0) :: First14Slot1Tail23
theorem First14Slot1Horner22 : horner PinnedGamma First14Slot1Tail22 = (word 924881845 1562666482 1038626829 956008897 1690397221 796264296 82325716 761900415) := by
  rw [First14Slot1Tail22]
  exact horner_step _ _ _ _ _ First14Slot1Horner23 First14Slot1Cell22
def First14Slot1Tail21 : List WideExact := (word 344980555 0 0 0 0 0 0 0) :: First14Slot1Tail22
theorem First14Slot1Horner21 : horner PinnedGamma First14Slot1Tail21 = (word 1298390486 1245079471 224076787 1301410913 816147497 3418438 1877964471 1447466690) := by
  rw [First14Slot1Tail21]
  exact horner_step _ _ _ _ _ First14Slot1Horner22 First14Slot1Cell21
def First14Slot1Tail20 : List WideExact := (word 710966598 0 0 0 0 0 0 0) :: First14Slot1Tail21
theorem First14Slot1Horner20 : horner PinnedGamma First14Slot1Tail20 = (word 815299047 1025660340 168175075 188924425 66297316 2028670374 812767726 531340173) := by
  rw [First14Slot1Tail20]
  exact horner_step _ _ _ _ _ First14Slot1Horner21 First14Slot1Cell20
def First14Slot1Tail19 : List WideExact := (word 1873630526 0 0 0 0 0 0 0) :: First14Slot1Tail20
theorem First14Slot1Horner19 : horner PinnedGamma First14Slot1Tail19 = (word 1646449841 1188936115 2022242754 1776297736 1415878648 327669544 1249685709 1633361189) := by
  rw [First14Slot1Tail19]
  exact horner_step _ _ _ _ _ First14Slot1Horner20 First14Slot1Cell19
def First14Slot1Tail18 : List WideExact := (word 1505341084 0 0 0 0 0 0 0) :: First14Slot1Tail19
theorem First14Slot1Horner18 : horner PinnedGamma First14Slot1Tail18 = (word 1949432286 1355843746 1506936207 618294330 1860583060 278359140 1537809681 552485943) := by
  rw [First14Slot1Tail18]
  exact horner_step _ _ _ _ _ First14Slot1Horner19 First14Slot1Cell18
def First14Slot1Tail17 : List WideExact := (word 1250775898 0 0 0 0 0 0 0) :: First14Slot1Tail18
theorem First14Slot1Horner17 : horner PinnedGamma First14Slot1Tail17 = (word 1403675580 1310902583 1155392191 2028110477 1988542106 950996754 1353622762 441607481) := by
  rw [First14Slot1Tail17]
  exact horner_step _ _ _ _ _ First14Slot1Horner18 First14Slot1Cell17
def First14Slot1Tail16 : List WideExact := (word 393088469 0 0 0 0 0 0 0) :: First14Slot1Tail17
theorem First14Slot1Horner16 : horner PinnedGamma First14Slot1Tail16 = (word 165298982 96001525 1167313412 1971023585 566992518 123362236 353662873 1959634206) := by
  rw [First14Slot1Tail16]
  exact horner_step _ _ _ _ _ First14Slot1Horner17 First14Slot1Cell16
def First14Slot1Tail15 : List WideExact := (word 1653059543 0 0 0 0 0 0 0) :: First14Slot1Tail16
theorem First14Slot1Horner15 : horner PinnedGamma First14Slot1Tail15 = (word 1668352461 362908024 917970603 1801334079 457323960 840709520 1442582325 1363356973) := by
  rw [First14Slot1Tail15]
  exact horner_step _ _ _ _ _ First14Slot1Horner16 First14Slot1Cell15
def First14Slot1Tail14 : List WideExact := (word 596931269 0 0 0 0 0 0 0) :: First14Slot1Tail15
theorem First14Slot1Horner14 : horner PinnedGamma First14Slot1Tail14 = (word 632311959 791657110 980580663 1095423328 227968725 616113187 166228480 869114050) := by
  rw [First14Slot1Tail14]
  exact horner_step _ _ _ _ _ First14Slot1Horner15 First14Slot1Cell14
def First14Slot1Tail13 : List WideExact := (word 607284008 0 0 0 0 0 0 0) :: First14Slot1Tail14
theorem First14Slot1Horner13 : horner PinnedGamma First14Slot1Tail13 = (word 990685033 1685218259 2063043833 1587457898 1344027194 1688525499 550063895 1963987732) := by
  rw [First14Slot1Tail13]
  exact horner_step _ _ _ _ _ First14Slot1Horner14 First14Slot1Cell13
def First14Slot1Tail12 : List WideExact := (word 1098469957 0 0 0 0 0 0 0) :: First14Slot1Tail13
theorem First14Slot1Horner12 : horner PinnedGamma First14Slot1Tail12 = (word 534649238 639681366 1456446038 804723014 1970121256 1182660132 1484841074 966438503) := by
  rw [First14Slot1Tail12]
  exact horner_step _ _ _ _ _ First14Slot1Horner13 First14Slot1Cell12
def First14Slot1Tail11 : List WideExact := (word 17947440 0 0 0 0 0 0 0) :: First14Slot1Tail12
theorem First14Slot1Horner11 : horner PinnedGamma First14Slot1Tail11 = (word 518782533 601311853 2102247328 2134381362 859028493 1846506829 1264590896 128975136) := by
  rw [First14Slot1Tail11]
  exact horner_step _ _ _ _ _ First14Slot1Horner12 First14Slot1Cell11
def First14Slot1Tail10 : List WideExact := (word 1128435864 0 0 0 0 0 0 0) :: First14Slot1Tail11
theorem First14Slot1Horner10 : horner PinnedGamma First14Slot1Tail10 = (word 989622812 1194600094 984887507 293874096 963744096 1893301269 104968647 609768307) := by
  rw [First14Slot1Tail10]
  exact horner_step _ _ _ _ _ First14Slot1Horner11 First14Slot1Cell10
def First14Slot1Tail9 : List WideExact := (word 2112560721 0 0 0 0 0 0 0) :: First14Slot1Tail10
theorem First14Slot1Horner9 : horner PinnedGamma First14Slot1Tail9 = (word 1098108889 160933776 36258515 1623316992 1869953012 696119838 116771649 1680785860) := by
  rw [First14Slot1Tail9]
  exact horner_step _ _ _ _ _ First14Slot1Horner10 First14Slot1Cell9
def First14Slot1Tail8 : List WideExact := (word 1598755170 0 0 0 0 0 0 0) :: First14Slot1Tail9
theorem First14Slot1Horner8 : horner PinnedGamma First14Slot1Tail8 = (word 138239376 1956591588 76557374 749501137 758111424 445125165 1982318663 365582900) := by
  rw [First14Slot1Tail8]
  exact horner_step _ _ _ _ _ First14Slot1Horner9 First14Slot1Cell8
def First14Slot1Tail7 : List WideExact := (word 2007865262 0 0 0 0 0 0 0) :: First14Slot1Tail8
theorem First14Slot1Horner7 : horner PinnedGamma First14Slot1Tail7 = (word 1148663702 1260517906 1087842676 1850927643 1279534114 787072998 1911352152 774632486) := by
  rw [First14Slot1Tail7]
  exact horner_step _ _ _ _ _ First14Slot1Horner8 First14Slot1Cell7
def First14Slot1Tail6 : List WideExact := (word 1157119261 0 0 0 0 0 0 0) :: First14Slot1Tail7
theorem First14Slot1Horner6 : horner PinnedGamma First14Slot1Tail6 = (word 2056505008 1468888472 1715412293 965861594 1153997002 407332819 1664626798 687355630) := by
  rw [First14Slot1Tail6]
  exact horner_step _ _ _ _ _ First14Slot1Horner7 First14Slot1Cell6
def First14Slot1Tail5 : List WideExact := (word 229506737 0 0 0 0 0 0 0) :: First14Slot1Tail6
theorem First14Slot1Horner5 : horner PinnedGamma First14Slot1Tail5 = (word 1744553086 314000659 1614010575 1681667388 1492157597 1380916209 1459961900 1228895891) := by
  rw [First14Slot1Tail5]
  exact horner_step _ _ _ _ _ First14Slot1Horner6 First14Slot1Cell5
def First14Slot1Tail4 : List WideExact := (word 1830956565 0 0 0 0 0 0 0) :: First14Slot1Tail5
theorem First14Slot1Horner4 : horner PinnedGamma First14Slot1Tail4 = (word 652007837 268277764 1095796326 1112032224 775157469 1173985784 1962191675 1918470698) := by
  rw [First14Slot1Tail4]
  exact horner_step _ _ _ _ _ First14Slot1Horner5 First14Slot1Cell4
def First14Slot1Tail3 : List WideExact := (word 954900662 0 0 0 0 0 0 0) :: First14Slot1Tail4
theorem First14Slot1Horner3 : horner PinnedGamma First14Slot1Tail3 = (word 1647607948 1080278450 566886194 1919422617 845495854 1250803485 201527410 382058220) := by
  rw [First14Slot1Tail3]
  exact horner_step _ _ _ _ _ First14Slot1Horner4 First14Slot1Cell3
def First14Slot1Tail2 : List WideExact := (word 1310870477 0 0 0 0 0 0 0) :: First14Slot1Tail3
theorem First14Slot1Horner2 : horner PinnedGamma First14Slot1Tail2 = (word 862439788 803037197 1947084728 614436844 1328945145 1783197351 142084583 1409391381) := by
  rw [First14Slot1Tail2]
  exact horner_step _ _ _ _ _ First14Slot1Horner3 First14Slot1Cell2
def First14Slot1Tail1 : List WideExact := (word 1938099589 0 0 0 0 0 0 0) :: First14Slot1Tail2
theorem First14Slot1Horner1 : horner PinnedGamma First14Slot1Tail1 = (word 402549756 812979670 623842957 432972164 1362309236 1195069938 271216015 1839177198) := by
  rw [First14Slot1Tail1]
  exact horner_step _ _ _ _ _ First14Slot1Horner2 First14Slot1Cell1
def First14Slot1Tail0 : List WideExact := (word 185610229 0 0 0 0 0 0 0) :: First14Slot1Tail1
theorem First14Slot1Horner0 : horner PinnedGamma First14Slot1Tail0 = (word 81332240 1084912082 463258688 835010436 1573874168 2097599132 25216868 974029591) := by
  rw [First14Slot1Tail0]
  exact horner_step _ _ _ _ _ First14Slot1Horner1 First14Slot1Cell0
theorem First14Slot1Spine : List.ofFn First14Slot1 = First14Slot1Tail0 := by rfl
attribute [local irreducible] PinnedGamma word
theorem First14Slot1Actual : TwoFoldExtraction.batchedWord
    (LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
      (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2) PinnedGamma
    (AspisR1.childIndex (⟨214913,by omega⟩ : Fin 262144) 1) = (word 81332240 1084912082 463258688 835010436 1573874168 2097599132 25216868 974029591) := by
  rw [first_batched_horner,First14Word1,First14Slot1Spine,First14Slot1Horner0]
#print axioms First14Slot1Actual
end AspisRefine.PinnedArithmetic
