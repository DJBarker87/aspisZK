import AspisPinnedFirst00Inputs
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft OraclePortStoredDecisionDraftC4
open AspisRefine.Pinned AspisRefine.PinnedCertificates
attribute [local irreducible] proofBytes words
theorem First00Slot3Cell28 : (word 576964923 211378692 1891985713 499983532 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 0 0 0 0 0 0 0 0) = (word 576964923 211378692 1891985713 499983532 0 0 0 0) := by
  exact horner_zero_cell _ _
theorem First00Slot3Cell27 : (word 540569912 915596853 20787070 343716728 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 576964923 211378692 1891985713 499983532 0 0 0 0) = (word 1684221226 1767014081 1910477653 1851616008 1656175860 113655859 1757023412 725896257) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (3358571493237397301) 1684221226 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8530059174423349120) 1767014081 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2937256672463756434) 1910477653 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3189539845061369818) 1851616008 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1949460891621358656) 1656175860 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4925587096247196022) 113655859 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3424819544901500478) 1757023412 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4391415215571430018) 725896257 2147483647).mpr (by norm_num)
theorem First00Slot3Cell26 : (word 1829672158 1397702409 584259540 1785136530 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1684221226 1767014081 1910477653 1851616008 1656175860 113655859 1757023412 725896257) = (word 1397954886 347960795 150317235 691874219 1185949131 689906826 1080268549 1366475438) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1107150511462175290) 1397954886 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (28637789499429075505) 347960795 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6005725382362556893) 150317235 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15052487372492164769) 691874219 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3436503719385911793) 1185949131 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20627256975520541353) 689906826 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5877678576316197880) 1080268549 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13037833930560200936) 1366475438 2147483647).mpr (by norm_num)
theorem First00Slot3Cell25 : (word 1327365540 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1397954886 347960795 150317235 691874219 1185949131 689906826 1080268549 1366475438) = (word 558872017 1681433068 1715963226 208449755 1854645936 153957670 71491825 1299906796) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4659648529673453281) 558872017 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15527968303358920732) 1681433068 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1805105892026054877) 1715963226 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9340921969742803652) 208449755 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (210272005611951140) 1854645936 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12789239727722344856) 153957670 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1726237343684835713) 71491825 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7567236474256657909) 1299906796 2147483647).mpr (by norm_num)
theorem First00Slot3Cell24 : (word 832865872 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 558872017 1681433068 1715963226 208449755 1854645936 153957670 71491825 1299906796) = (word 495464495 1263347811 1483267151 387809897 2130932344 598801241 1392540972 1042478012) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-2251432369099271217) 495464495 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16097795237472072043) 1263347811 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3085219661114445424) 1483267151 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9669566656736336670) 387809897 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1991387121607697780) 2130932344 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12458431644852191281) 598801241 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4726293768906614499) 1392540972 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8388937859214341800) 1042478012 2147483647).mpr (by norm_num)
theorem First00Slot3Cell23 : (word 1385033401 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 495464495 1263347811 1483267151 387809897 2130932344 598801241 1392540972 1042478012) = (word 763261702 2144080892 1476414207 527454720 213698458 860219699 872349634 1064577279) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1087423202060130238) 763261702 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22160648940467728991) 2144080892 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4515106664469137361) 1476414207 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12212062513239188911) 527454720 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2020918618986203660) 213698458 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16126863094678399003) 860219699 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6204150578554854296) 872349634 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9820501538372668609) 1064577279 2147483647).mpr (by norm_num)
theorem First00Slot3Cell22 : (word 332015810 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 763261702 2144080892 1476414207 527454720 213698458 860219699 872349634 1064577279) = (word 780489378 1879197054 679022578 1080262976 596506484 217310088 2541176 1062362557) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-3599100527651424164) 780489378 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18416730030241974453) 1879197054 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-879911668977158669) 679022578 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10806069796466442954) 1080262976 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3219605129067322606) 596506484 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15443357368893586460) 217310088 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1650788016086923407) 2541176 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9120976731978198453) 1062362557 2147483647).mpr (by norm_num)
theorem First00Slot3Cell21 : (word 1825193269 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 780489378 1879197054 679022578 1080262976 596506484 217310088 2541176 1062362557) = (word 1866252017 1171404416 376395391 2003845673 1780764242 2036004338 2110131530 1662617341) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-7912919636757353492) 1866252017 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12080644889872961907) 1171404416 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1273617781236371521) 376395391 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8324242342624425355) 2003845673 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-5448028221664993297) 1780764242 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10604812942899886994) 2036004338 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-699181314272786254) 2110131530 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7369623983597892365) 1662617341 2147483647).mpr (by norm_num)
theorem First00Slot3Cell20 : (word 769756088 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1866252017 1171404416 376395391 2003845673 1780764242 2036004338 2110131530 1662617341) = (word 890973519 306545723 145218194 1606071468 1138307429 684951049 1206147343 421841219) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-9244246766718582725) 890973519 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (29363862780671867126) 306545723 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (682916801519251493) 145218194 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18792816133091080000) 1606071468 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-950984108694153366) 1138307429 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (23544538719552111507) 684951049 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1027770461886191995) 1206147343 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15466576097580951352) 421841219 2147483647).mpr (by norm_num)
theorem First00Slot3Cell19 : (word 89571326 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 890973519 306545723 145218194 1606071468 1138307429 684951049 1206147343 421841219) = (word 632342953 333677233 120554603 467595061 1996522153 1016402517 1279107340 209795821) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-3341971770894521113) 632342953 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15349624934793600403) 333677233 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1797713631094898271) 120554603 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9234544866456734705) 467595061 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1250244569447857418) 1996522153 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10982525179749566822) 1016402517 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (849302282992023858) 1279107340 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7926298208551140984) 209795821 2147483647).mpr (by norm_num)
theorem First00Slot3Cell18 : (word 648523913 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 632342953 333677233 120554603 467595061 1996522153 1016402517 1279107340 209795821) = (word 690607896 1393302998 1561257117 1812410763 624688296 1110432801 2040864426 1626993406) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1774510573370289962) 690607896 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13959598514629981197) 1393302998 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3954522662848188875) 1561257117 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9372111721040598433) 1812410763 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4318827177972654024) 624688296 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10390024990560766659) 1110432801 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3761393302117470235) 2040864426 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6554511372381411394) 1626993406 2147483647).mpr (by norm_num)
theorem First00Slot3Cell17 : (word 1317171271 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 690607896 1393302998 1561257117 1812410763 624688296 1110432801 2040864426 1626993406) = (word 1731429187 1922419563 1542642213 925133349 946239261 2098975170 557069900 731055113) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-7241931583191218155) 1731429187 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (29045393938144943002) 1922419563 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-584077847070967408) 1542642213 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14985571230381606620) 925133349 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3039974347201132482) 946239261 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21308544158190633399) 2098975170 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1681416349685450694) 557069900 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13872787791060332041) 731055113 2147483647).mpr (by norm_num)
theorem First00Slot3Cell16 : (word 1042300038 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1731429187 1922419563 1542642213 925133349 946239261 2098975170 557069900 731055113) = (word 1901467456 1684923818 1725097818 1820040977 1153225121 1906132935 1568023699 1261042754) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-3650076561335029288) 1901467456 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20082434514788785682) 1684923818 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (454486143626745312) 1725097818 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14764422008098789344) 1820040977 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1112494146156916558) 1153225121 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17467871368753747672) 1906132935 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1893647765777872731) 1568023699 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12282757181710778135) 1261042754 2147483647).mpr (by norm_num)
theorem First00Slot3Cell15 : (word 531495543 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1901467456 1684923818 1725097818 1820040977 1153225121 1906132935 1568023699 1261042754) = (word 912726977 261272539 601791937 610348924 1434129384 1674241905 734492042 1330116380) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-5531117145826783427) 912726977 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (29366523510717743295) 261272539 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1315992921674607763) 601791937 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18035911194015454240) 610348924 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-662852462941508220) 1434129384 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (23118749054722265055) 1674241905 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2559513146729236031) 734492042 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15778521769928217394) 1330116380 2147483647).mpr (by norm_num)
theorem First00Slot3Cell14 : (word 590833426 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 912726977 261272539 601791937 610348924 1434129384 1674241905 734492042 1330116380) = (word 119292929 567054849 1252131803 990528677 2128118529 1597651661 1766022096 2070892217) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-5949918464712836442) 119292929 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15883276974948555131) 567054849 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (465095197701263519) 1252131803 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10834949364767478414) 990528677 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1254608108212516387) 2128118529 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12796742098578303108) 1597651661 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1524796067108947949) 1766022096 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9316281636865385764) 2070892217 2147483647).mpr (by norm_num)
theorem First00Slot3Cell13 : (word 712314397 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 119292929 567054849 1252131803 990528677 2128118529 1597651661 1766022096 2070892217) = (word 707003920 272394005 965914231 284084803 1796641508 1910075252 2009239464 1425909565) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-7472140070237452882) 707003920 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (27048364726823040573) 272394005 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (832736907358485211) 965914231 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15052714644573704657) 284084803 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2424383279023990172) 1796641508 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19450124269588053375) 1910075252 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3544158052538371511) 2009239464 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13394203964903922726) 1425909565 2147483647).mpr (by norm_num)
theorem First00Slot3Cell12 : (word 1926861377 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 707003920 272394005 965914231 284084803 1796641508 1910075252 2009239464 1425909565) = (word 8146551 1755509811 1490189847 1140214193 2077508882 1641890488 606650906 2066031661) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-1527104736956839475) 8146551 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (23876783324468622419) 1755509811 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2408108261811935918) 1490189847 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13752885868127725573) 1140214193 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2188807195860392954) 2077508882 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18046203158601614947) 1641890488 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4682775054963942373) 606650906 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11076204877112146142) 2066031661 2147483647).mpr (by norm_num)
theorem First00Slot3Cell11 : (word 534665877 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 8146551 1755509811 1490189847 1140214193 2077508882 1641890488 606650906 2066031661) = (word 1061821696 945295313 1958906110 2132062669 419556969 1670007711 278017832 1962263230) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-11644932127237057240) 1061821696 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (23729255028220334169) 945295313 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1571571207858210721) 1958906110 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15426634679425948871) 2132062669 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-7344398938518387133) 419556969 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18239373178147946770) 1670007711 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1461235787382358718) 278017832 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13914446090972802237) 1962263230 2147483647).mpr (by norm_num)
theorem First00Slot3Cell10 : (word 1374579655 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1061821696 945295313 1958906110 2132062669 419556969 1670007711 278017832 1962263230) = (word 1468570853 596565385 1378468709 338163058 372436429 316031364 2079222837 894982549) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-13842728367184470752) 1468570853 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22847542424741957619) 596565385 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2913564353975819754) 1378468709 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13663137577915221750) 338163058 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-7796898782647731693) 372436429 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17219460766800191701) 316031364 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1100030401399317541) 2079222837 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14667644456178317243) 894982549 2147483647).mpr (by norm_num)
theorem First00Slot3Cell9 : (word 644959857 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1468570853 596565385 1378468709 338163058 372436429 316031364 2079222837 894982549) = (word 848108344 885521321 1448083135 1177548478 1770587405 1883314604 1365114087 1663005399) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (4119367507640794463) 848108344 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21615882501035779693) 885521321 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4388699867103389745) 1448083135 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9496785111892967232) 1177548478 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4980974229475889589) 1770587405 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16187794435196839710) 1883314604 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5528080296990121323) 1365114087 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7822243341587910934) 1663005399 2147483647).mpr (by norm_num)
theorem First00Slot3Cell8 : (word 574823810 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 848108344 885521321 1448083135 1177548478 1770587405 1883314604 1365114087 1663005399) = (word 1691551163 1493997923 1641325859 745771581 1187939150 142845283 1032447664 1062526265) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-6660166503638345207) 1691551163 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (25832682533354756499) 1493997923 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (928551175174677604) 1641325859 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15628906560035062478) 745771581 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1807967705287039640) 1187939150 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19481400183148509407) 142845283 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2992294480582565564) 1032447664 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13878262792359895105) 1062526265 2147483647).mpr (by norm_num)
theorem First00Slot3Cell7 : (word 1372686187 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1691551163 1493997923 1641325859 745771581 1187939150 142845283 1032447664 1062526265) = (word 2129826887 1756038980 1459726361 649089873 2008809645 488775908 306451792 1701026047) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (447180232865688621) 2129826887 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21091307072201705262) 1756038980 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4558244274423816720) 1459726361 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11339970374976732508) 649089873 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1856240185930850163) 2008809645 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16444769544694858581) 488775908 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5095104406800117858) 306451792 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9617448350923326554) 1701026047 2147483647).mpr (by norm_num)
theorem First00Slot3Cell6 : (word 976997208 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 2129826887 1756038980 1459726361 649089873 2008809645 488775908 306451792 1701026047) = (word 766164168 1277980089 414935322 1986864109 1051577914 1517890566 1969414944 1160886203) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4147006541833896514) 766164168 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20527978332513918629) 1277980089 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4237346863602155534) 414935322 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13331409686053242615) 1986864109 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-774482303279901355) 1051577914 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17448501306387733767) 1517890566 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4554487898685656550) 1969414944 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11100423857475450458) 1160886203 2147483647).mpr (by norm_num)
theorem First00Slot3Cell5 : (word 1663370759 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 766164168 1277980089 414935322 1986864109 1051577914 1517890566 1969414944 1160886203) = (word 1516473202 1530575833 1969476274 2130105746 1170490663 1086257140 1216584352 1725153768) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-8360238277459010485) 1516473202 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (24944462524382816978) 1530575833 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1160671536506805267) 1969476274 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15035617762454296621) 2130105746 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2461617442043519693) 1170490663 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19075184509592641906) 1086257140 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-204233982899993068) 1216584352 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12744451735189781309) 1725153768 2147483647).mpr (by norm_num)
theorem First00Slot3Cell4 : (word 188221943 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1516473202 1530575833 1969476274 2130105746 1170490663 1086257140 1216584352 1725153768) = (word 1850071169 684589046 341571759 1005617252 299217795 472315599 1177256009 1397248424) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-8364495483066963670) 1850071169 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (28964589566846580336) 684589046 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1099260754270961925) 341571759 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16311194462492982910) 1005617252 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3182656700407884204) 299217795 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21675547636515008339) 472315599 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2258160400530820722) 1177256009 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15519917844296149899) 1397248424 2147483647).mpr (by norm_num)
theorem First00Slot3Cell3 : (word 228380814 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1850071169 684589046 341571759 1005617252 299217795 472315599 1177256009 1397248424) = (word 404083947 1433781646 1501481562 569693413 1777090984 243252480 365737747 2004604113) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-5413430560681455168) 404083947 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16699831965862482984) 1433781646 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (803165257063462211) 1501481562 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9263349356773820049) 569693413 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-621980469349600885) 1777090984 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14160725301360180152) 243252480 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (659709693290951202) 365737747 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7917327778162922875) 2004604113 2147483647).mpr (by norm_num)
theorem First00Slot3Cell2 : (word 192601545 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 404083947 1433781646 1501481562 569693413 1777090984 243252480 365737747 2004604113) = (word 2014960094 1960796320 640107376 1807247308 1259661273 1824053394 829111658 1998300271) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-7132966220401958951) 2014960094 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19008781133531176232) 1960796320 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1300448320531924409) 640107376 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10691182246019923091) 1807247308 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4659231951504884377) 1259661273 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14468627039334371659) 1824053394 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3313854745343484607) 829111658 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9846024343796280955) 1998300271 2147483647).mpr (by norm_num)
theorem First00Slot3Cell1 : (word 1857957514 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 2014960094 1960796320 640107376 1807247308 1259661273 1824053394 829111658 1998300271) = (word 797314788 143619332 537306924 1872038568 1343473300 1168303269 1561465835 453275117) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-13581387392644047192) 797314788 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (24195667821049341342) 143619332 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1841145112808077664) 537306924 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17179793315864724646) 1872038568 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-6023148813345041804) 1343473300 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21238962835238878282) 1168303269 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1090679283160460805) 1561465835 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14658479579646765795) 453275117 2147483647).mpr (by norm_num)
theorem First00Slot3Cell0 : (word 1963386660 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 797314788 143619332 537306924 1872038568 1343473300 1168303269 1561465835 453275117) = (word 1509113539 886462151 1031506341 835181892 1560584879 261450570 1712607727 1102592725) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-3167137111906509923) 1509113539 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19773061229460212201) 886462151 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2080426345145120811) 1031506341 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11508489855098888233) 835181892 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1874792751975591561) 1560584879 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13561075346613219052) 261450570 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1601784929905996831) 1712607727 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10250779404249862070) 1102592725 2147483647).mpr (by norm_num)
def First00Slot3Tail29 : List WideExact := []
theorem First00Slot3Horner29 : horner PinnedGamma First00Slot3Tail29 = (word 0 0 0 0 0 0 0 0) := by rfl
def First00Slot3Tail28 : List WideExact := (word 576964923 211378692 1891985713 499983532 0 0 0 0) :: First00Slot3Tail29
theorem First00Slot3Horner28 : horner PinnedGamma First00Slot3Tail28 = (word 576964923 211378692 1891985713 499983532 0 0 0 0) := by
  rw [First00Slot3Tail28]
  exact horner_step _ _ _ _ _ First00Slot3Horner29 First00Slot3Cell28
def First00Slot3Tail27 : List WideExact := (word 540569912 915596853 20787070 343716728 0 0 0 0) :: First00Slot3Tail28
theorem First00Slot3Horner27 : horner PinnedGamma First00Slot3Tail27 = (word 1684221226 1767014081 1910477653 1851616008 1656175860 113655859 1757023412 725896257) := by
  rw [First00Slot3Tail27]
  exact horner_step _ _ _ _ _ First00Slot3Horner28 First00Slot3Cell27
def First00Slot3Tail26 : List WideExact := (word 1829672158 1397702409 584259540 1785136530 0 0 0 0) :: First00Slot3Tail27
theorem First00Slot3Horner26 : horner PinnedGamma First00Slot3Tail26 = (word 1397954886 347960795 150317235 691874219 1185949131 689906826 1080268549 1366475438) := by
  rw [First00Slot3Tail26]
  exact horner_step _ _ _ _ _ First00Slot3Horner27 First00Slot3Cell26
def First00Slot3Tail25 : List WideExact := (word 1327365540 0 0 0 0 0 0 0) :: First00Slot3Tail26
theorem First00Slot3Horner25 : horner PinnedGamma First00Slot3Tail25 = (word 558872017 1681433068 1715963226 208449755 1854645936 153957670 71491825 1299906796) := by
  rw [First00Slot3Tail25]
  exact horner_step _ _ _ _ _ First00Slot3Horner26 First00Slot3Cell25
def First00Slot3Tail24 : List WideExact := (word 832865872 0 0 0 0 0 0 0) :: First00Slot3Tail25
theorem First00Slot3Horner24 : horner PinnedGamma First00Slot3Tail24 = (word 495464495 1263347811 1483267151 387809897 2130932344 598801241 1392540972 1042478012) := by
  rw [First00Slot3Tail24]
  exact horner_step _ _ _ _ _ First00Slot3Horner25 First00Slot3Cell24
def First00Slot3Tail23 : List WideExact := (word 1385033401 0 0 0 0 0 0 0) :: First00Slot3Tail24
theorem First00Slot3Horner23 : horner PinnedGamma First00Slot3Tail23 = (word 763261702 2144080892 1476414207 527454720 213698458 860219699 872349634 1064577279) := by
  rw [First00Slot3Tail23]
  exact horner_step _ _ _ _ _ First00Slot3Horner24 First00Slot3Cell23
def First00Slot3Tail22 : List WideExact := (word 332015810 0 0 0 0 0 0 0) :: First00Slot3Tail23
theorem First00Slot3Horner22 : horner PinnedGamma First00Slot3Tail22 = (word 780489378 1879197054 679022578 1080262976 596506484 217310088 2541176 1062362557) := by
  rw [First00Slot3Tail22]
  exact horner_step _ _ _ _ _ First00Slot3Horner23 First00Slot3Cell22
def First00Slot3Tail21 : List WideExact := (word 1825193269 0 0 0 0 0 0 0) :: First00Slot3Tail22
theorem First00Slot3Horner21 : horner PinnedGamma First00Slot3Tail21 = (word 1866252017 1171404416 376395391 2003845673 1780764242 2036004338 2110131530 1662617341) := by
  rw [First00Slot3Tail21]
  exact horner_step _ _ _ _ _ First00Slot3Horner22 First00Slot3Cell21
def First00Slot3Tail20 : List WideExact := (word 769756088 0 0 0 0 0 0 0) :: First00Slot3Tail21
theorem First00Slot3Horner20 : horner PinnedGamma First00Slot3Tail20 = (word 890973519 306545723 145218194 1606071468 1138307429 684951049 1206147343 421841219) := by
  rw [First00Slot3Tail20]
  exact horner_step _ _ _ _ _ First00Slot3Horner21 First00Slot3Cell20
def First00Slot3Tail19 : List WideExact := (word 89571326 0 0 0 0 0 0 0) :: First00Slot3Tail20
theorem First00Slot3Horner19 : horner PinnedGamma First00Slot3Tail19 = (word 632342953 333677233 120554603 467595061 1996522153 1016402517 1279107340 209795821) := by
  rw [First00Slot3Tail19]
  exact horner_step _ _ _ _ _ First00Slot3Horner20 First00Slot3Cell19
def First00Slot3Tail18 : List WideExact := (word 648523913 0 0 0 0 0 0 0) :: First00Slot3Tail19
theorem First00Slot3Horner18 : horner PinnedGamma First00Slot3Tail18 = (word 690607896 1393302998 1561257117 1812410763 624688296 1110432801 2040864426 1626993406) := by
  rw [First00Slot3Tail18]
  exact horner_step _ _ _ _ _ First00Slot3Horner19 First00Slot3Cell18
def First00Slot3Tail17 : List WideExact := (word 1317171271 0 0 0 0 0 0 0) :: First00Slot3Tail18
theorem First00Slot3Horner17 : horner PinnedGamma First00Slot3Tail17 = (word 1731429187 1922419563 1542642213 925133349 946239261 2098975170 557069900 731055113) := by
  rw [First00Slot3Tail17]
  exact horner_step _ _ _ _ _ First00Slot3Horner18 First00Slot3Cell17
def First00Slot3Tail16 : List WideExact := (word 1042300038 0 0 0 0 0 0 0) :: First00Slot3Tail17
theorem First00Slot3Horner16 : horner PinnedGamma First00Slot3Tail16 = (word 1901467456 1684923818 1725097818 1820040977 1153225121 1906132935 1568023699 1261042754) := by
  rw [First00Slot3Tail16]
  exact horner_step _ _ _ _ _ First00Slot3Horner17 First00Slot3Cell16
def First00Slot3Tail15 : List WideExact := (word 531495543 0 0 0 0 0 0 0) :: First00Slot3Tail16
theorem First00Slot3Horner15 : horner PinnedGamma First00Slot3Tail15 = (word 912726977 261272539 601791937 610348924 1434129384 1674241905 734492042 1330116380) := by
  rw [First00Slot3Tail15]
  exact horner_step _ _ _ _ _ First00Slot3Horner16 First00Slot3Cell15
def First00Slot3Tail14 : List WideExact := (word 590833426 0 0 0 0 0 0 0) :: First00Slot3Tail15
theorem First00Slot3Horner14 : horner PinnedGamma First00Slot3Tail14 = (word 119292929 567054849 1252131803 990528677 2128118529 1597651661 1766022096 2070892217) := by
  rw [First00Slot3Tail14]
  exact horner_step _ _ _ _ _ First00Slot3Horner15 First00Slot3Cell14
def First00Slot3Tail13 : List WideExact := (word 712314397 0 0 0 0 0 0 0) :: First00Slot3Tail14
theorem First00Slot3Horner13 : horner PinnedGamma First00Slot3Tail13 = (word 707003920 272394005 965914231 284084803 1796641508 1910075252 2009239464 1425909565) := by
  rw [First00Slot3Tail13]
  exact horner_step _ _ _ _ _ First00Slot3Horner14 First00Slot3Cell13
def First00Slot3Tail12 : List WideExact := (word 1926861377 0 0 0 0 0 0 0) :: First00Slot3Tail13
theorem First00Slot3Horner12 : horner PinnedGamma First00Slot3Tail12 = (word 8146551 1755509811 1490189847 1140214193 2077508882 1641890488 606650906 2066031661) := by
  rw [First00Slot3Tail12]
  exact horner_step _ _ _ _ _ First00Slot3Horner13 First00Slot3Cell12
def First00Slot3Tail11 : List WideExact := (word 534665877 0 0 0 0 0 0 0) :: First00Slot3Tail12
theorem First00Slot3Horner11 : horner PinnedGamma First00Slot3Tail11 = (word 1061821696 945295313 1958906110 2132062669 419556969 1670007711 278017832 1962263230) := by
  rw [First00Slot3Tail11]
  exact horner_step _ _ _ _ _ First00Slot3Horner12 First00Slot3Cell11
def First00Slot3Tail10 : List WideExact := (word 1374579655 0 0 0 0 0 0 0) :: First00Slot3Tail11
theorem First00Slot3Horner10 : horner PinnedGamma First00Slot3Tail10 = (word 1468570853 596565385 1378468709 338163058 372436429 316031364 2079222837 894982549) := by
  rw [First00Slot3Tail10]
  exact horner_step _ _ _ _ _ First00Slot3Horner11 First00Slot3Cell10
def First00Slot3Tail9 : List WideExact := (word 644959857 0 0 0 0 0 0 0) :: First00Slot3Tail10
theorem First00Slot3Horner9 : horner PinnedGamma First00Slot3Tail9 = (word 848108344 885521321 1448083135 1177548478 1770587405 1883314604 1365114087 1663005399) := by
  rw [First00Slot3Tail9]
  exact horner_step _ _ _ _ _ First00Slot3Horner10 First00Slot3Cell9
def First00Slot3Tail8 : List WideExact := (word 574823810 0 0 0 0 0 0 0) :: First00Slot3Tail9
theorem First00Slot3Horner8 : horner PinnedGamma First00Slot3Tail8 = (word 1691551163 1493997923 1641325859 745771581 1187939150 142845283 1032447664 1062526265) := by
  rw [First00Slot3Tail8]
  exact horner_step _ _ _ _ _ First00Slot3Horner9 First00Slot3Cell8
def First00Slot3Tail7 : List WideExact := (word 1372686187 0 0 0 0 0 0 0) :: First00Slot3Tail8
theorem First00Slot3Horner7 : horner PinnedGamma First00Slot3Tail7 = (word 2129826887 1756038980 1459726361 649089873 2008809645 488775908 306451792 1701026047) := by
  rw [First00Slot3Tail7]
  exact horner_step _ _ _ _ _ First00Slot3Horner8 First00Slot3Cell7
def First00Slot3Tail6 : List WideExact := (word 976997208 0 0 0 0 0 0 0) :: First00Slot3Tail7
theorem First00Slot3Horner6 : horner PinnedGamma First00Slot3Tail6 = (word 766164168 1277980089 414935322 1986864109 1051577914 1517890566 1969414944 1160886203) := by
  rw [First00Slot3Tail6]
  exact horner_step _ _ _ _ _ First00Slot3Horner7 First00Slot3Cell6
def First00Slot3Tail5 : List WideExact := (word 1663370759 0 0 0 0 0 0 0) :: First00Slot3Tail6
theorem First00Slot3Horner5 : horner PinnedGamma First00Slot3Tail5 = (word 1516473202 1530575833 1969476274 2130105746 1170490663 1086257140 1216584352 1725153768) := by
  rw [First00Slot3Tail5]
  exact horner_step _ _ _ _ _ First00Slot3Horner6 First00Slot3Cell5
def First00Slot3Tail4 : List WideExact := (word 188221943 0 0 0 0 0 0 0) :: First00Slot3Tail5
theorem First00Slot3Horner4 : horner PinnedGamma First00Slot3Tail4 = (word 1850071169 684589046 341571759 1005617252 299217795 472315599 1177256009 1397248424) := by
  rw [First00Slot3Tail4]
  exact horner_step _ _ _ _ _ First00Slot3Horner5 First00Slot3Cell4
def First00Slot3Tail3 : List WideExact := (word 228380814 0 0 0 0 0 0 0) :: First00Slot3Tail4
theorem First00Slot3Horner3 : horner PinnedGamma First00Slot3Tail3 = (word 404083947 1433781646 1501481562 569693413 1777090984 243252480 365737747 2004604113) := by
  rw [First00Slot3Tail3]
  exact horner_step _ _ _ _ _ First00Slot3Horner4 First00Slot3Cell3
def First00Slot3Tail2 : List WideExact := (word 192601545 0 0 0 0 0 0 0) :: First00Slot3Tail3
theorem First00Slot3Horner2 : horner PinnedGamma First00Slot3Tail2 = (word 2014960094 1960796320 640107376 1807247308 1259661273 1824053394 829111658 1998300271) := by
  rw [First00Slot3Tail2]
  exact horner_step _ _ _ _ _ First00Slot3Horner3 First00Slot3Cell2
def First00Slot3Tail1 : List WideExact := (word 1857957514 0 0 0 0 0 0 0) :: First00Slot3Tail2
theorem First00Slot3Horner1 : horner PinnedGamma First00Slot3Tail1 = (word 797314788 143619332 537306924 1872038568 1343473300 1168303269 1561465835 453275117) := by
  rw [First00Slot3Tail1]
  exact horner_step _ _ _ _ _ First00Slot3Horner2 First00Slot3Cell1
def First00Slot3Tail0 : List WideExact := (word 1963386660 0 0 0 0 0 0 0) :: First00Slot3Tail1
theorem First00Slot3Horner0 : horner PinnedGamma First00Slot3Tail0 = (word 1509113539 886462151 1031506341 835181892 1560584879 261450570 1712607727 1102592725) := by
  rw [First00Slot3Tail0]
  exact horner_step _ _ _ _ _ First00Slot3Horner1 First00Slot3Cell0
theorem First00Slot3Spine : List.ofFn First00Slot3 = First00Slot3Tail0 := by rfl
attribute [local irreducible] PinnedGamma word
theorem First00Slot3Actual : TwoFoldExtraction.batchedWord
    (LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
      (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2) PinnedGamma
    (AspisR1.childIndex (⟨44215,by omega⟩ : Fin 262144) 3) = (word 1509113539 886462151 1031506341 835181892 1560584879 261450570 1712607727 1102592725) := by
  rw [first_batched_horner,First00Word3,First00Slot3Spine,First00Slot3Horner0]
#print axioms First00Slot3Actual
end AspisRefine.PinnedArithmetic
