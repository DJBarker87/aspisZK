import AspisPinnedFirst11Inputs
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft OraclePortStoredDecisionDraftC4
open AspisRefine.Pinned AspisRefine.PinnedCertificates
attribute [local irreducible] proofBytes words
theorem First11Slot3Cell28 : (word 1504912113 881536370 2055303202 797301946 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 0 0 0 0 0 0 0 0) = (word 1504912113 881536370 2055303202 797301946 0 0 0 0) := by
  exact horner_zero_cell _ _
theorem First11Slot3Cell27 : (word 1436042106 1049639648 1458641489 1516813744 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1504912113 881536370 2055303202 797301946 0 0 0 0) = (word 1656186218 1836145409 1931425939 1703184722 646147120 1550764111 1967538978 1542074994) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (3420489086044429315) 1656186218 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11522595194413278320) 1836145409 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3816908129399895330) 1931425939 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5687247833873921478) 1703184722 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2486135713482038699) 646147120 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8314275346579606925) 1550764111 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3671764726257077761) 1967538978 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6163339888043821183) 1542074994 2147483647).mpr (by norm_num)
theorem First11Slot3Cell26 : (word 200909051 1320764799 1082332203 438156014 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1656186218 1836145409 1931425939 1703184722 646147120 1550764111 1967538978 1542074994) = (word 895067121 365245137 1431908812 2129317422 2128702274 1420298897 2047863829 2064646864) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-5477709380014892220) 895067121 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (31396696566489563246) 365245137 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (621273774345078627) 1431908812 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17491682463643921694) 2129317422 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1426806627067265690) 2128702274 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (24388122523631354395) 1420298897 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2721193515333234154) 2047863829 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15546286650636173343) 2064646864 2147483647).mpr (by norm_num)
theorem First11Slot3Cell25 : (word 2018929085 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 895067121 365245137 1431908812 2129317422 2128702274 1420298897 2047863829 2064646864) = (word 1292663751 1592850004 1590926043 1246807328 2045807757 1244369906 1556854405 1913278016) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-8711858999410428162) 1292663751 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (32016781543075482609) 1592850004 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2132398842986102773) 1590926043 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17248962627490514143) 1246807328 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1353659135802810322) 2045807757 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22408958120721275536) 1244369906 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3351187106449332399) 1556854405 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16154463274969723065) 1913278016 2147483647).mpr (by norm_num)
theorem First11Slot3Cell24 : (word 2014567534 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1292663751 1592850004 1590926043 1246807328 2045807757 1244369906 1556854405 1913278016) = (word 731165912 102951580 366596326 1303472576 464357913 622201788 1086260586 251541460) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-6042271848743722671) 731165912 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (29281095144350431435) 102951580 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2495829941863833774) 366596326 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17098627414216170408) 1303472576 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1453898294579684431) 464357913 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22538781926843637305) 622201788 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4268177642748365698) 1086260586 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14674244544660467836) 251541460 2147483647).mpr (by norm_num)
theorem First11Slot3Cell23 : (word 1150349853 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 731165912 102951580 366596326 1303472576 464357913 622201788 1086260586 251541460) = (word 86708121 2096689584 51941682 1955643182 1644155864 1005124288 1298267927 1691725014) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-1817654775339137440) 86708121 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12767300892845920421) 2096689584 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1160349282837187109) 51941682 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6978887532580488373) 1955643182 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1387349674695728509) 1644155864 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8886986312448419024) 1005124288 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (683083488205497719) 1298267927 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6373808083909282680) 1691725014 2147483647).mpr (by norm_num)
theorem First11Slot3Cell22 : (word 1080661352 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 86708121 2096689584 51941682 1955643182 1644155864 1005124288 1298267927 1691725014) = (word 138756535 1293542801 1149651836 787681846 1573390741 613043386 6927946 1945795422) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-13766634394311781424) 138756535 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22485944417377953517) 1293542801 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3026910269817632462) 1149651836 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14717462166113695353) 787681846 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-7617228454018960529) 1573390741 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17799396884259928676) 613043386 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1707791330957046624) 6927946 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12263506692307224227) 1945795422 2147483647).mpr (by norm_num)
theorem First11Slot3Cell21 : (word 1024079105 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 138756535 1293542801 1149651836 787681846 1573390741 613043386 6927946 1945795422) = (word 238545128 939229134 301075066 154005240 1372778275 1879385168 415333738 546841372) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-10383639405785244937) 238545128 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15919879017312679054) 939229134 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-941080995135696170) 301075066 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10013194794135840700) 154005240 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-6939670996786855129) 1372778275 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12366209945187250036) 1879385168 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1004751169418841519) 415333738 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9552827141594494914) 546841372 2147483647).mpr (by norm_num)
theorem First11Slot3Cell20 : (word 1824955129 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 238545128 939229134 301075066 154005240 1372778275 1879385168 415333738 546841372) = (word 77139 1908660540 1232890689 1231125671 1383551314 375390194 539389978 1927727992) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-3750172405963177678) 77139 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10586087656317332469) 1908660540 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-773818522345751821) 1232890689 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9454531112039022781) 1231125671 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1554465844055214535) 1383551314 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9453752257519226050) 375390194 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (766302969156175647) 539389978 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7027285931998244050) 1927727992 2147483647).mpr (by norm_num)
theorem First11Slot3Cell19 : (word 408817408 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 77139 1908660540 1232890689 1231125671 1383551314 375390194 539389978 1927727992) = (word 606661722 2051442972 601873477 982756972 682336756 1629984964 5723103 1547438346) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-10802426464218331230) 606661722 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20145727375845263481) 2051442972 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1447097954613978082) 601873477 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11646289843605196953) 982756972 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-7558743414968697821) 682336756 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15306742309736851121) 1629984964 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (762000276829830513) 5723103 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10847951390964495463) 1547438346 2147483647).mpr (by norm_num)
theorem First11Slot3Cell18 : (word 169733586 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 606661722 2051442972 601873477 982756972 682336756 1629984964 5723103 1547438346) = (word 490697600 174959210 245813277 1821885492 1238069992 1367058620 907754588 1092449642) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-12863551442324522169) 490697600 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14487322396808383610) 174959210 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4555284808324477206) 245813277 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11772337565336094441) 1821885492 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-8761092205261176627) 1238069992 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13646309940035898252) 1367058620 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2471888976848941000) 907754588 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10164673848389999459) 1092449642 2147483647).mpr (by norm_num)
theorem First11Slot3Cell17 : (word 1284398442 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 490697600 174959210 245813277 1821885492 1238069992 1367058620 907754588 1092449642) = (word 1102487941 114105521 720676651 1600732521 19865272 1240758219 551242306 597217406) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-9529485824505826492) 1102487941 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16695856182038227763) 114105521 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1040281626672346003) 720676651 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10782591502155665848) 1600732521 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3094514814944085919) 19865272 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12050598799844560963) 1240758219 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-962167869107345557) 551242306 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10129044740548960111) 597217406 2147483647).mpr (by norm_num)
theorem First11Slot3Cell16 : (word 1865734898 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1102487941 114105521 720676651 1600732521 19865272 1240758219 551242306 597217406) = (word 1238217171 1137253683 1381613549 135466427 705687636 691461721 1654474840 396884591) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-6111685733105281685) 1238217171 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13044084632457138551) 1137253683 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-988180309775797903) 1381613549 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8102227711733351263) 135466427 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1605613774866185530) 705687636 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9803033742806097879) 691461721 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1118620978777583602) 1654474840 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8337319279477113601) 396884591 2147483647).mpr (by norm_num)
theorem First11Slot3Cell15 : (word 1944865004 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1238217171 1137253683 1381613549 135466427 705687636 691461721 1654474840 396884591) = (word 671347476 279116157 559390852 537447747 1140008926 1389999097 2067373999 461111174) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (5267969307375879866) 671347476 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19158098528126140226) 279116157 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4176177226580892260) 559390852 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9988910385866560284) 537447747 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4858788368598131535) 1140008926 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14890848821701237695) 1389999097 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5483505243772090816) 2067373999 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7570006334332984886) 461111174 2147483647).mpr (by norm_num)
theorem First11Slot3Cell14 : (word 1704917587 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 671347476 279116157 559390852 537447747 1140008926 1389999097 2067373999 461111174) = (word 136903196 772786013 2109322026 958018353 234587269 1562731413 504584358 1631293497) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1898773760567500994) 136903196 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19298834764926635881) 772786013 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2662409227902133502) 2109322026 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10761177602038918952) 958018353 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4303102157710435146) 234587269 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14233518051203361040) 1562731413 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3732371467841257599) 504584358 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8214534575322024159) 1631293497 2147483647).mpr (by norm_num)
theorem First11Slot3Cell13 : (word 563064536 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 136903196 772786013 2109322026 958018353 234587269 1562731413 504584358 1631293497) = (word 183437433 94251722 1153156918 278920315 1294916315 1240929700 1136846151 1278048468) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-8271165351513738596) 183437433 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19479160387720865904) 94251722 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2499294907355998677) 1153156918 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10569156461970431197) 278920315 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-5836293501751642394) 1294916315 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14176801929727498533) 1240929700 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (834184470421285009) 1136846151 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11345324320773117978) 1278048468 2147483647).mpr (by norm_num)
theorem First11Slot3Cell12 : (word 1748892463 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 183437433 94251722 1153156918 278920315 1294916315 1240929700 1136846151 1278048468) = (word 1135959611 787687289 1288156828 821145968 294497683 2090289692 1556952958 888929452) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-2502989955783053711) 1135959611 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17436684506306973468) 787687289 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1350459259653726087) 1288156828 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9408798499598510249) 821145968 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-78748637357852541) 294497683 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12434554585274021651) 2090289692 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3482848564342822620) 1556952958 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8482553616195637638) 888929452 2147483647).mpr (by norm_num)
theorem First11Slot3Cell11 : (word 1283486059 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1135959611 787687289 1288156828 821145968 294497683 2090289692 1556952958 888929452) = (word 1637065310 442939376 1431099393 352214230 1000946068 1686229353 1023990605 1915944726) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-2660996151998732755) 1637065310 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21374027652407959068) 442939376 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-317103204173480096) 1431099393 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12753503383831397712) 352214230 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (275279356262432601) 1000946068 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16960524830761945716) 1686229353 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1795203897924856431) 1023990605 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11042556048039013028) 1915944726 2147483647).mpr (by norm_num)
theorem First11Slot3Cell10 : (word 1922216327 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1637065310 442939376 1431099393 352214230 1000946068 1686229353 1023990605 1915944726) = (word 965437409 418803461 1052982106 205220207 1648309856 891263500 1277920959 1165942481) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4999428417006961869) 965437409 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21311026220257147937) 418803461 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1284372881133614769) 1052982106 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12563366347662644010) 205220207 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-748665829804552809) 1648309856 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17425717169986367271) 891263500 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3250479922093980214) 1277920959 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11221943136656173864) 1165942481 2147483647).mpr (by norm_num)
theorem First11Slot3Cell9 : (word 56753446 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 965437409 418803461 1052982106 205220207 1648309856 891263500 1277920959 1165942481) = (word 1940903744 1512739153 1917978180 581815512 1289076153 1056687370 2108966767 736554470) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (182635604853269254) 1940903744 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18702927733164230129) 1512739153 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3856744462139405557) 1917978180 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10418998727728323726) 581815512 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2547979931738784058) 1289076153 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14126506894015391406) 1056687370 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5007715999709286680) 2108966767 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8480285323556217024) 736554470 2147483647).mpr (by norm_num)
theorem First11Slot3Cell8 : (word 1864300 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1940903744 1512739153 1917978180 581815512 1289076153 1056687370 2108966767 736554470) = (word 914010264 2115262205 1833517176 759421858 268713366 522548424 1032932782 1545048275) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (5029503583765261022) 914010264 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (27729647911312381761) 2115262205 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5874286603026689890) 1833517176 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15067701355748353669) 759421858 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5917281272774225318) 268713366 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21468225150057482932) 522548424 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7189938784216135479) 1032932782 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11904282858013756529) 1545048275 2147483647).mpr (by norm_num)
theorem First11Slot3Cell7 : (word 1798277829 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 914010264 2115262205 1833517176 759421858 268713366 522548424 1032932782 1545048275) = (word 1305256665 978695229 1131927968 1793339713 1054180874 1175392046 125920686 2079366649) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4795428265602436082) 1305256665 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22092411469597879772) 978695229 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-294213399617577809) 1131927968 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11664897596943506464) 1793339713 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3802926498191314676) 1054180874 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17710858442601387861) 1175392046 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2351885265963466573) 125920686 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10498794928728584510) 2079366649 2147483647).mpr (by norm_num)
theorem First11Slot3Cell6 : (word 302160746 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1305256665 978695229 1131927968 1793339713 1054180874 1175392046 125920686 2079366649) = (word 679673075 1261752295 2108461492 1879772531 956524087 154454376 659339412 1221594277) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-13860898044574525535) 679673075 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19480658656016623672) 1261752295 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1668386421272270098) 2108461492 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12608493697396789507) 1879772531 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-7097459980243967304) 956524087 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15587821022568425505) 154454376 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-922223466279238837) 659339412 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12616786529111532450) 1221594277 2147483647).mpr (by norm_num)
theorem First11Slot3Cell5 : (word 2062587598 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 679673075 1261752295 2108461492 1879772531 956524087 154454376 659339412 1221594277) = (word 1580012225 2038681826 131394936 1494401302 1193928351 895826022 1906709834 176443432) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-5600439577289517310) 1580012225 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22312928461765012591) 2038681826 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1653295920633187765) 131394936 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11217290302278278370) 1494401302 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2997666799541183803) 1193928351 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15198072712977214251) 895826022 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2606577899872795574) 1906709834 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11752511120635704052) 176443432 2147483647).mpr (by norm_num)
theorem First11Slot3Cell4 : (word 1108569047 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1580012225 2038681826 131394936 1494401302 1193928351 895826022 1906709834 176443432) = (word 1172166802 330882265 847684486 1238261816 1197982580 1190063895 875891795 884730586) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-763106450920961249) 1172166802 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21325217582382584837) 330882265 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2315357400925931762) 847684486 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13952286616124746419) 1238261816 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2532388665647042382) 1197982580 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17660509458004014979) 1190063895 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1795492912568421822) 875891795 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9910943290875080197) 884730586 2147483647).mpr (by norm_num)
theorem First11Slot3Cell3 : (word 1923189999 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1172166802 330882265 847684486 1238261816 1197982580 1190063895 875891795 884730586) = (word 1475690879 572866046 42358159 677345833 113173073 991665153 1147361034 97466965) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4033152361229285655) 1475690879 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17265805482793914563) 572866046 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1768180570467248086) 42358159 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10684258098334613987) 677345833 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (361105031828149271) 113173073 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12944749301591024175) 991665153 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1840321631823532414) 1147361034 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9651390707045103846) 97466965 2147483647).mpr (by norm_num)
theorem First11Slot3Cell2 : (word 768259581 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1475690879 572866046 42358159 677345833 113173073 991665153 1147361034 97466965) = (word 142241680 650978492 1100819259 1335560025 851726556 1602742288 198838179 934147278) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (205024855241368966) 142241680 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11175484872206486570) 650978492 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1058494059346927041) 1100819259 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7439595088606234294) 1335560025 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2750485650643677339) 851726556 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9906289683792624664) 1602742288 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (630920888129622330) 198838179 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5387615751293412567) 934147278 2147483647).mpr (by norm_num)
theorem First11Slot3Cell1 : (word 1699448269 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 142241680 650978492 1100819259 1335560025 851726556 1602742288 198838179 934147278) = (word 286681879 482198449 1380707593 544375538 255754506 528171201 679792419 1813895629) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-8467602653480985959) 286681879 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14408041211436104036) 482198449 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2065667793581154082) 1380707593 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9871176104607716916) 544375538 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4758715833263114568) 255754506 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10547533582522025197) 528171201 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-611746085223823671) 679792419 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9862851271703008216) 1813895629 2147483647).mpr (by norm_num)
theorem First11Slot3Cell0 : (word 1483882925 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 286681879 482198449 1380707593 544375538 255754506 528171201 679792419 1813895629) = (word 750878864 1838572884 312646862 775852965 99395134 958490658 84824373 1468012305) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-6894454687691600745) 750878864 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16060234518553137385) 1838572884 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1102656756338821693) 312646862 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7414736470183883922) 775852965 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4438043228673222694) 99395134 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11836493050016305329) 958490658 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1291291531310211992) 84824373 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7941243104707095041) 1468012305 2147483647).mpr (by norm_num)
def First11Slot3Tail29 : List WideExact := []
theorem First11Slot3Horner29 : horner PinnedGamma First11Slot3Tail29 = (word 0 0 0 0 0 0 0 0) := by rfl
def First11Slot3Tail28 : List WideExact := (word 1504912113 881536370 2055303202 797301946 0 0 0 0) :: First11Slot3Tail29
theorem First11Slot3Horner28 : horner PinnedGamma First11Slot3Tail28 = (word 1504912113 881536370 2055303202 797301946 0 0 0 0) := by
  rw [First11Slot3Tail28]
  exact horner_step _ _ _ _ _ First11Slot3Horner29 First11Slot3Cell28
def First11Slot3Tail27 : List WideExact := (word 1436042106 1049639648 1458641489 1516813744 0 0 0 0) :: First11Slot3Tail28
theorem First11Slot3Horner27 : horner PinnedGamma First11Slot3Tail27 = (word 1656186218 1836145409 1931425939 1703184722 646147120 1550764111 1967538978 1542074994) := by
  rw [First11Slot3Tail27]
  exact horner_step _ _ _ _ _ First11Slot3Horner28 First11Slot3Cell27
def First11Slot3Tail26 : List WideExact := (word 200909051 1320764799 1082332203 438156014 0 0 0 0) :: First11Slot3Tail27
theorem First11Slot3Horner26 : horner PinnedGamma First11Slot3Tail26 = (word 895067121 365245137 1431908812 2129317422 2128702274 1420298897 2047863829 2064646864) := by
  rw [First11Slot3Tail26]
  exact horner_step _ _ _ _ _ First11Slot3Horner27 First11Slot3Cell26
def First11Slot3Tail25 : List WideExact := (word 2018929085 0 0 0 0 0 0 0) :: First11Slot3Tail26
theorem First11Slot3Horner25 : horner PinnedGamma First11Slot3Tail25 = (word 1292663751 1592850004 1590926043 1246807328 2045807757 1244369906 1556854405 1913278016) := by
  rw [First11Slot3Tail25]
  exact horner_step _ _ _ _ _ First11Slot3Horner26 First11Slot3Cell25
def First11Slot3Tail24 : List WideExact := (word 2014567534 0 0 0 0 0 0 0) :: First11Slot3Tail25
theorem First11Slot3Horner24 : horner PinnedGamma First11Slot3Tail24 = (word 731165912 102951580 366596326 1303472576 464357913 622201788 1086260586 251541460) := by
  rw [First11Slot3Tail24]
  exact horner_step _ _ _ _ _ First11Slot3Horner25 First11Slot3Cell24
def First11Slot3Tail23 : List WideExact := (word 1150349853 0 0 0 0 0 0 0) :: First11Slot3Tail24
theorem First11Slot3Horner23 : horner PinnedGamma First11Slot3Tail23 = (word 86708121 2096689584 51941682 1955643182 1644155864 1005124288 1298267927 1691725014) := by
  rw [First11Slot3Tail23]
  exact horner_step _ _ _ _ _ First11Slot3Horner24 First11Slot3Cell23
def First11Slot3Tail22 : List WideExact := (word 1080661352 0 0 0 0 0 0 0) :: First11Slot3Tail23
theorem First11Slot3Horner22 : horner PinnedGamma First11Slot3Tail22 = (word 138756535 1293542801 1149651836 787681846 1573390741 613043386 6927946 1945795422) := by
  rw [First11Slot3Tail22]
  exact horner_step _ _ _ _ _ First11Slot3Horner23 First11Slot3Cell22
def First11Slot3Tail21 : List WideExact := (word 1024079105 0 0 0 0 0 0 0) :: First11Slot3Tail22
theorem First11Slot3Horner21 : horner PinnedGamma First11Slot3Tail21 = (word 238545128 939229134 301075066 154005240 1372778275 1879385168 415333738 546841372) := by
  rw [First11Slot3Tail21]
  exact horner_step _ _ _ _ _ First11Slot3Horner22 First11Slot3Cell21
def First11Slot3Tail20 : List WideExact := (word 1824955129 0 0 0 0 0 0 0) :: First11Slot3Tail21
theorem First11Slot3Horner20 : horner PinnedGamma First11Slot3Tail20 = (word 77139 1908660540 1232890689 1231125671 1383551314 375390194 539389978 1927727992) := by
  rw [First11Slot3Tail20]
  exact horner_step _ _ _ _ _ First11Slot3Horner21 First11Slot3Cell20
def First11Slot3Tail19 : List WideExact := (word 408817408 0 0 0 0 0 0 0) :: First11Slot3Tail20
theorem First11Slot3Horner19 : horner PinnedGamma First11Slot3Tail19 = (word 606661722 2051442972 601873477 982756972 682336756 1629984964 5723103 1547438346) := by
  rw [First11Slot3Tail19]
  exact horner_step _ _ _ _ _ First11Slot3Horner20 First11Slot3Cell19
def First11Slot3Tail18 : List WideExact := (word 169733586 0 0 0 0 0 0 0) :: First11Slot3Tail19
theorem First11Slot3Horner18 : horner PinnedGamma First11Slot3Tail18 = (word 490697600 174959210 245813277 1821885492 1238069992 1367058620 907754588 1092449642) := by
  rw [First11Slot3Tail18]
  exact horner_step _ _ _ _ _ First11Slot3Horner19 First11Slot3Cell18
def First11Slot3Tail17 : List WideExact := (word 1284398442 0 0 0 0 0 0 0) :: First11Slot3Tail18
theorem First11Slot3Horner17 : horner PinnedGamma First11Slot3Tail17 = (word 1102487941 114105521 720676651 1600732521 19865272 1240758219 551242306 597217406) := by
  rw [First11Slot3Tail17]
  exact horner_step _ _ _ _ _ First11Slot3Horner18 First11Slot3Cell17
def First11Slot3Tail16 : List WideExact := (word 1865734898 0 0 0 0 0 0 0) :: First11Slot3Tail17
theorem First11Slot3Horner16 : horner PinnedGamma First11Slot3Tail16 = (word 1238217171 1137253683 1381613549 135466427 705687636 691461721 1654474840 396884591) := by
  rw [First11Slot3Tail16]
  exact horner_step _ _ _ _ _ First11Slot3Horner17 First11Slot3Cell16
def First11Slot3Tail15 : List WideExact := (word 1944865004 0 0 0 0 0 0 0) :: First11Slot3Tail16
theorem First11Slot3Horner15 : horner PinnedGamma First11Slot3Tail15 = (word 671347476 279116157 559390852 537447747 1140008926 1389999097 2067373999 461111174) := by
  rw [First11Slot3Tail15]
  exact horner_step _ _ _ _ _ First11Slot3Horner16 First11Slot3Cell15
def First11Slot3Tail14 : List WideExact := (word 1704917587 0 0 0 0 0 0 0) :: First11Slot3Tail15
theorem First11Slot3Horner14 : horner PinnedGamma First11Slot3Tail14 = (word 136903196 772786013 2109322026 958018353 234587269 1562731413 504584358 1631293497) := by
  rw [First11Slot3Tail14]
  exact horner_step _ _ _ _ _ First11Slot3Horner15 First11Slot3Cell14
def First11Slot3Tail13 : List WideExact := (word 563064536 0 0 0 0 0 0 0) :: First11Slot3Tail14
theorem First11Slot3Horner13 : horner PinnedGamma First11Slot3Tail13 = (word 183437433 94251722 1153156918 278920315 1294916315 1240929700 1136846151 1278048468) := by
  rw [First11Slot3Tail13]
  exact horner_step _ _ _ _ _ First11Slot3Horner14 First11Slot3Cell13
def First11Slot3Tail12 : List WideExact := (word 1748892463 0 0 0 0 0 0 0) :: First11Slot3Tail13
theorem First11Slot3Horner12 : horner PinnedGamma First11Slot3Tail12 = (word 1135959611 787687289 1288156828 821145968 294497683 2090289692 1556952958 888929452) := by
  rw [First11Slot3Tail12]
  exact horner_step _ _ _ _ _ First11Slot3Horner13 First11Slot3Cell12
def First11Slot3Tail11 : List WideExact := (word 1283486059 0 0 0 0 0 0 0) :: First11Slot3Tail12
theorem First11Slot3Horner11 : horner PinnedGamma First11Slot3Tail11 = (word 1637065310 442939376 1431099393 352214230 1000946068 1686229353 1023990605 1915944726) := by
  rw [First11Slot3Tail11]
  exact horner_step _ _ _ _ _ First11Slot3Horner12 First11Slot3Cell11
def First11Slot3Tail10 : List WideExact := (word 1922216327 0 0 0 0 0 0 0) :: First11Slot3Tail11
theorem First11Slot3Horner10 : horner PinnedGamma First11Slot3Tail10 = (word 965437409 418803461 1052982106 205220207 1648309856 891263500 1277920959 1165942481) := by
  rw [First11Slot3Tail10]
  exact horner_step _ _ _ _ _ First11Slot3Horner11 First11Slot3Cell10
def First11Slot3Tail9 : List WideExact := (word 56753446 0 0 0 0 0 0 0) :: First11Slot3Tail10
theorem First11Slot3Horner9 : horner PinnedGamma First11Slot3Tail9 = (word 1940903744 1512739153 1917978180 581815512 1289076153 1056687370 2108966767 736554470) := by
  rw [First11Slot3Tail9]
  exact horner_step _ _ _ _ _ First11Slot3Horner10 First11Slot3Cell9
def First11Slot3Tail8 : List WideExact := (word 1864300 0 0 0 0 0 0 0) :: First11Slot3Tail9
theorem First11Slot3Horner8 : horner PinnedGamma First11Slot3Tail8 = (word 914010264 2115262205 1833517176 759421858 268713366 522548424 1032932782 1545048275) := by
  rw [First11Slot3Tail8]
  exact horner_step _ _ _ _ _ First11Slot3Horner9 First11Slot3Cell8
def First11Slot3Tail7 : List WideExact := (word 1798277829 0 0 0 0 0 0 0) :: First11Slot3Tail8
theorem First11Slot3Horner7 : horner PinnedGamma First11Slot3Tail7 = (word 1305256665 978695229 1131927968 1793339713 1054180874 1175392046 125920686 2079366649) := by
  rw [First11Slot3Tail7]
  exact horner_step _ _ _ _ _ First11Slot3Horner8 First11Slot3Cell7
def First11Slot3Tail6 : List WideExact := (word 302160746 0 0 0 0 0 0 0) :: First11Slot3Tail7
theorem First11Slot3Horner6 : horner PinnedGamma First11Slot3Tail6 = (word 679673075 1261752295 2108461492 1879772531 956524087 154454376 659339412 1221594277) := by
  rw [First11Slot3Tail6]
  exact horner_step _ _ _ _ _ First11Slot3Horner7 First11Slot3Cell6
def First11Slot3Tail5 : List WideExact := (word 2062587598 0 0 0 0 0 0 0) :: First11Slot3Tail6
theorem First11Slot3Horner5 : horner PinnedGamma First11Slot3Tail5 = (word 1580012225 2038681826 131394936 1494401302 1193928351 895826022 1906709834 176443432) := by
  rw [First11Slot3Tail5]
  exact horner_step _ _ _ _ _ First11Slot3Horner6 First11Slot3Cell5
def First11Slot3Tail4 : List WideExact := (word 1108569047 0 0 0 0 0 0 0) :: First11Slot3Tail5
theorem First11Slot3Horner4 : horner PinnedGamma First11Slot3Tail4 = (word 1172166802 330882265 847684486 1238261816 1197982580 1190063895 875891795 884730586) := by
  rw [First11Slot3Tail4]
  exact horner_step _ _ _ _ _ First11Slot3Horner5 First11Slot3Cell4
def First11Slot3Tail3 : List WideExact := (word 1923189999 0 0 0 0 0 0 0) :: First11Slot3Tail4
theorem First11Slot3Horner3 : horner PinnedGamma First11Slot3Tail3 = (word 1475690879 572866046 42358159 677345833 113173073 991665153 1147361034 97466965) := by
  rw [First11Slot3Tail3]
  exact horner_step _ _ _ _ _ First11Slot3Horner4 First11Slot3Cell3
def First11Slot3Tail2 : List WideExact := (word 768259581 0 0 0 0 0 0 0) :: First11Slot3Tail3
theorem First11Slot3Horner2 : horner PinnedGamma First11Slot3Tail2 = (word 142241680 650978492 1100819259 1335560025 851726556 1602742288 198838179 934147278) := by
  rw [First11Slot3Tail2]
  exact horner_step _ _ _ _ _ First11Slot3Horner3 First11Slot3Cell2
def First11Slot3Tail1 : List WideExact := (word 1699448269 0 0 0 0 0 0 0) :: First11Slot3Tail2
theorem First11Slot3Horner1 : horner PinnedGamma First11Slot3Tail1 = (word 286681879 482198449 1380707593 544375538 255754506 528171201 679792419 1813895629) := by
  rw [First11Slot3Tail1]
  exact horner_step _ _ _ _ _ First11Slot3Horner2 First11Slot3Cell1
def First11Slot3Tail0 : List WideExact := (word 1483882925 0 0 0 0 0 0 0) :: First11Slot3Tail1
theorem First11Slot3Horner0 : horner PinnedGamma First11Slot3Tail0 = (word 750878864 1838572884 312646862 775852965 99395134 958490658 84824373 1468012305) := by
  rw [First11Slot3Tail0]
  exact horner_step _ _ _ _ _ First11Slot3Horner1 First11Slot3Cell0
theorem First11Slot3Spine : List.ofFn First11Slot3 = First11Slot3Tail0 := by rfl
attribute [local irreducible] PinnedGamma word
theorem First11Slot3Actual : TwoFoldExtraction.batchedWord
    (LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
      (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2) PinnedGamma
    (AspisR1.childIndex (⟨126201,by omega⟩ : Fin 262144) 3) = (word 750878864 1838572884 312646862 775852965 99395134 958490658 84824373 1468012305) := by
  rw [first_batched_horner,First11Word3,First11Slot3Spine,First11Slot3Horner0]
#print axioms First11Slot3Actual
end AspisRefine.PinnedArithmetic
