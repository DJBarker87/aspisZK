import AspisPinnedFirst01Inputs
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft OraclePortStoredDecisionDraftC4
open AspisRefine.Pinned AspisRefine.PinnedCertificates
attribute [local irreducible] proofBytes words
theorem First01Slot3Cell28 : (word 1928337120 1094494502 1468207237 1010017811 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 0 0 0 0 0 0 0 0) = (word 1928337120 1094494502 1468207237 1010017811 0 0 0 0) := by
  exact horner_zero_cell _ _
theorem First01Slot3Cell27 : (word 169492380 666750165 1996393069 1162192383 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1928337120 1094494502 1468207237 1010017811 0 0 0 0) = (word 901404596 1582976561 502129196 107514748 2071120544 1650668620 1377114537 143991955) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1695942270867993263) 901404596 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10648326267567170954) 1582976561 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3322928106090729256) 502129196 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6212874103040731986) 107514748 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2081499164590266804) 2071120544 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8668697061392672818) 1650668620 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2349693953426425154) 1377114537 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6029667155698108392) 143991955 2147483647).mpr (by norm_num)
theorem First01Slot3Cell26 : (word 385536696 127276270 1515554413 947604003 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 901404596 1582976561 502129196 107514748 2071120544 1650668620 1377114537 143991955) = (word 1022170695 749196906 1662627965 1117151042 1347880299 762360940 1707366731 891896553) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (2854139412234974446) 1022170695 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17489893223986277365) 749196906 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3460488367715479761) 1662627965 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13006913777861570794) 1117151042 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3912494210787251176) 1347880299 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14753957480290551832) 762360940 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4474089638995560358) 1707366731 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8547098167796988392) 891896553 2147483647).mpr (by norm_num)
theorem First01Slot3Cell25 : (word 292301397 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1022170695 749196906 1662627965 1117151042 1347880299 762360940 1707366731 891896553) = (word 2003459315 439161352 446528590 1751263529 1916777989 411912761 2133439770 1540054332) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (672384008121797009) 2003459315 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (24383486917205162416) 439161352 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4173197998782226781) 446528590 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12486687810630117463) 1751263529 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2939031791042601558) 1916777989 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17212973362679890447) 411912761 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5181004252723311940) 2133439770 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11072398328677875199) 1540054332 2147483647).mpr (by norm_num)
theorem First01Slot3Cell24 : (word 1982545504 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 2003459315 439161352 446528590 1751263529 1916777989 411912761 2133439770 1540054332) = (word 1935366980 658618101 1440204685 478467406 1041142757 838920769 557097874 985492994) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-3904087060281585596) 1935366980 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (26505397072878209670) 658618101 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4927172148811144607) 1440204685 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14225645516803115735) 478467406 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3018757058284815563) 1041142757 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19780657604921582505) 838920769 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3839989827724369603) 557097874 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11896817218602235275) 985492994 2147483647).mpr (by norm_num)
theorem First01Slot3Cell23 : (word 200845225 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1935366980 658618101 1440204685 478467406 1041142757 838920769 557097874 985492994) = (word 1198030165 186119461 1504910462 2137136383 2014147989 156019052 1706015310 327702027) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-140518370745323837) 1198030165 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16627421511129957784) 186119461 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3931217210329408011) 1504910462 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9995402915578413313) 2137136383 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2234059435063083813) 2014147989 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13519575072558173597) 156019052 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4187136551890212169) 1706015310 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8747787323715588503) 327702027 2147483647).mpr (by norm_num)
theorem First01Slot3Cell22 : (word 419287017 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1198030165 186119461 1504910462 2137136383 2014147989 156019052 1706015310 327702027) = (word 1936223549 1619119659 1145342818 1022945644 1049661762 435449866 1451530854 1977064750) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (2065974515544935293) 1936223549 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (24657445637775695313) 1619119659 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7113067837657655387) 1145342818 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12221755483970608562) 1022945644 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5748772284076725603) 1049661762 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15501646275076595127) 435449866 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5777523317383156916) 1451530854 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11419013487652152484) 1977064750 2147483647).mpr (by norm_num)
theorem First01Slot3Cell21 : (word 1827472552 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1936223549 1619119659 1145342818 1022945644 1049661762 435449866 1451530854 1977064750) = (word 1023594470 640810700 1856922218 1996969142 1104216138 1899510717 386988461 1256211090) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-5738304222642312581) 1023594470 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (24970362975867168031) 640810700 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2113390325178685391) 1856922218 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13717668380566712135) 1996969142 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1412350137547335110) 1104216138 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20456243181653189156) 1899510717 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3067566854813555218) 386988461 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11590253403446349424) 1256211090 2147483647).mpr (by norm_num)
theorem First01Slot3Cell20 : (word 511671518 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1023594470 640810700 1856922218 1996969142 1104216138 1899510717 386988461 1256211090) = (word 851121685 1205277373 1750664373 726488664 1332189347 1450343757 234124779 1681177261) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-9161852378330827140) 851121685 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21840038568858764286) 1205277373 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-415418153424601618) 1750664373 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13857667710884556700) 726488664 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3828441096868180370) 1332189347 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15845072603949070880) 1450343757 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (680951203383608037) 234124779 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14111956271297281983) 1681177261 2147483647).mpr (by norm_num)
theorem First01Slot3Cell19 : (word 58153393 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 851121685 1205277373 1750664373 726488664 1332189347 1450343757 234124779 1681177261) = (word 571595897 2122351765 150712336 2108650956 207465517 1479786974 379025633 1878769808) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-7354042756996564396) 571595897 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19304159140593809318) 2122351765 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (50940034539437230) 150712336 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12394334424197262031) 2108650956 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4231723754359496487) 207465517 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15326571456323513033) 1479786974 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2273204027338482391) 379025633 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11603796404462014939) 1878769808 2147483647).mpr (by norm_num)
theorem First01Slot3Cell18 : (word 391960346 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 571595897 2122351765 150712336 2108650956 207465517 1479786974 379025633 1878769808) = (word 44391360 1574843487 978809416 1000073351 866343217 1956349784 163203421 964518244) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-18943830211597083089) 44391360 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17500112534699797785) 1574843487 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-7170323009442699299) 978809416 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12919466534241670091) 1000073351 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-12028914126345343863) 866343217 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15601620926084634673) 1956349784 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-5621478488880886996) 163203421 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11903096883819366984) 964518244 2147483647).mpr (by norm_num)
theorem First01Slot3Cell17 : (word 1735042656 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 44391360 1574843487 978809416 1000073351 866343217 1956349784 163203421 964518244) = (word 1286146466 630047272 1805010302 425237518 383381378 747374049 1539325702 2130354784) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-9331539848417665601) 1286146466 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14657604559694280389) 630047272 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3557884740573425628) 1805010302 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11448763371631165642) 425237518 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-6449967126938667681) 383381378 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12200069717086261333) 747374049 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1200439139475791590) 1539325702 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10220124847163328402) 2130354784 2147483647).mpr (by norm_num)
theorem First01Slot3Cell16 : (word 2093805584 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1286146466 630047272 1805010302 425237518 383381378 747374049 1539325702 2130354784) = (word 487674168 2045067668 154324633 1933262555 1236225752 1358930224 1673412710 172600813) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-3905678585482390225) 487674168 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (23990006395716633123) 2045067668 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1361727506795144881) 154324633 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11140781069601815587) 1933262555 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1072026094498970892) 1236225752 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18412086920968790571) 1358930224 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3935213941705465840) 1673412710 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10568784814049194581) 172600813 2147483647).mpr (by norm_num)
theorem First01Slot3Cell15 : (word 1798910220 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 487674168 2045067668 154324633 1933262555 1236225752 1358930224 1673412710 172600813) = (word 949028513 1858468978 1445060944 1959235250 551900832 1775195984 1737647501 654453580) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-5030326967934671338) 949028513 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20834630566865209396) 1858468978 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-692382957237072236) 1445060944 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14221666795874191740) 1959235250 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1287742173996692481) 551900832 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16308316182340552954) 1775195984 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-315874830335946106) 1737647501 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10951383754518292553) 654453580 2147483647).mpr (by norm_num)
theorem First01Slot3Cell14 : (word 881459362 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 949028513 1858468978 1445060944 1959235250 551900832 1775195984 1737647501 654453580) = (word 506094611 780321193 232529576 444125666 207900129 284104951 666186546 1227664931) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4967934180361130058) 506094611 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (26369745274810298985) 780321193 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-778184473564580872) 232529576 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15859099137196369047) 444125666 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1610166968976590199) 207900129 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20127709664157048410) 284104951 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (883166909786352626) 666186546 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13868332574738235425) 1227664931 2147483647).mpr (by norm_num)
theorem First01Slot3Cell13 : (word 1944008585 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 506094611 780321193 232529576 444125666 207900129 284104951 666186546 1227664931) = (word 659560016 736041113 841973893 2016839815 713051572 896859836 1582982429 1308524050) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-5870001642660891365) 659560016 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10558641706034491190) 736041113 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1289906506510313782) 841973893 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5789648583997561626) 2016839815 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3306488765370445380) 713051572 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9003009933902529295) 896859836 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-250858137432565399) 1582982429 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4995341766490616916) 1308524050 2147483647).mpr (by norm_num)
theorem First01Slot3Cell12 : (word 1439413579 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 659560016 736041113 841973893 2016839815 713051572 896859836 1582982429 1308524050) = (word 70393319 1272002862 85418908 852248672 1817273721 657735108 687574234 1909654069) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-8209349925326221713) 70393319 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22852584092102809819) 1272002862 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-632589617930554004) 85418908 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12175171450337918083) 852248672 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2812277640933681995) 1817273721 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16385689213865618100) 657735108 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (142269022774799106) 687574234 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11572671019178933311) 1909654069 2147483647).mpr (by norm_num)
theorem First01Slot3Cell11 : (word 1018444158 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 70393319 1272002862 85418908 852248672 1817273721 657735108 687574234 1909654069) = (word 1632735558 1568185040 1540048827 1918511362 711896634 125320355 1034137190 1120962189) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-11112311061431236261) 1632735558 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16165164007396488388) 1568185040 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1382054296813085221) 1540048827 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10636572619603756062) 1918511362 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-6192869168915568223) 711896634 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13089895942308949661) 125320355 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12459988916839888) 1034137190 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8808915745020930598) 1120962189 2147483647).mpr (by norm_num)
theorem First01Slot3Cell10 : (word 1750273840 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1632735558 1568185040 1540048827 1918511362 711896634 125320355 1034137190 1120962189) = (word 338311532 1744220827 1538870736 59598438 168180451 1115334208 655844115 1435936463) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4753685507356282626) 338311532 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22929695739950491907) 1744220827 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2204604246090360333) 1538870736 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12224106234571384494) 59598438 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1236896848315487962) 168180451 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17236126423963704042) 1115334208 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2168774397532655981) 655844115 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11509837090303006489) 1435936463 2147483647).mpr (by norm_num)
theorem First01Slot3Cell9 : (word 1305363262 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 338311532 1744220827 1538870736 59598438 168180451 1115334208 655844115 1435936463) = (word 862033857 269662792 778961784 2071306029 198713221 934509144 1339333180 1936175970) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-5005143145972939237) 862033857 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16616161758383557658) 269662792 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2039346593927761583) 778961784 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9643542764390719762) 2071306029 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4722223098245838515) 198713221 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14030975083129038678) 934509144 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1452718638518921837) 1339333180 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8479572244220917586) 1936175970 2147483647).mpr (by norm_num)
theorem First01Slot3Cell8 : (word 923666785 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 862033857 269662792 778961784 2071306029 198713221 934509144 1339333180 1936175970) = (word 1418864449 1608675134 855909686 1837059222 1290446904 1364300688 1011768244 977028816) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-12312431236914135752) 1418864449 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21825811696259217159) 1608675134 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2391721350773974782) 855909686 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11127991069220940478) 1837059222 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-5317461688864112975) 1290446904 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15948307578055428368) 1364300688 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1467418969185386685) 1011768244 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11586141349940284022) 977028816 2147483647).mpr (by norm_num)
theorem First01Slot3Cell7 : (word 1403176292 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1418864449 1608675134 855909686 1837059222 1290446904 1364300688 1011768244 977028816) = (word 607745970 854238044 882128451 1552682059 566816732 304275649 1698775072 986741275) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-7169414654295852803) 607745970 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21952163004012241780) 854238044 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (406813053792395681) 882128451 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14655688073195888378) 1552682059 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2115947649361009097) 566816732 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17577406770601780245) 304275649 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (628389912647845257) 1698775072 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12550820669521496139) 986741275 2147483647).mpr (by norm_num)
theorem First01Slot3Cell6 : (word 51242007 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 607745970 854238044 882128451 1552682059 566816732 304275649 1698775072 986741275) = (word 1365388959 2120703467 1183895744 102333597 968420081 1645578788 1351710283 2069121921) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-3901312939328885370) 1365388959 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20956354411300356939) 2120703467 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (895452163884859073) 1183895744 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10135622450252582597) 102333597 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-608528746410097079) 968420081 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14839412351625931855) 1645578788 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1595663770074977998) 1351710283 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9296391183763601010) 2069121921 2147483647).mpr (by norm_num)
theorem First01Slot3Cell5 : (word 191946232 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1365388959 2120703467 1183895744 102333597 968420081 1645578788 1351710283 2069121921) = (word 1829746870 691850195 1277021609 847044388 2057667407 860953376 1223775492 807775851) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-6460650216686000383) 1829746870 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (23936589886127937650) 691850195 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-742715603961569926) 1277021609 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15064234831898413977) 847044388 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3531325074891532747) 2057667407 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21199993812841535234) 860953376 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2484341079155738347) 1223775492 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11824011685930665586) 807775851 2147483647).mpr (by norm_num)
theorem First01Slot3Cell4 : (word 930196498 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1829746870 691850195 1277021609 847044388 2057667407 860953376 1223775492 807775851) = (word 2120912935 1974008103 1982251303 1768865304 1392286567 1924030853 2138361646 1172080485) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1624635713244026114) 2120912935 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21565425310106216708) 1974008103 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6198917441189891075) 1982251303 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12861728394176539245) 1768865304 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4778337115968404178) 1392286567 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16323632278525443934) 1924030853 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5905794489842769301) 2138361646 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10517410400552736081) 1172080485 2147483647).mpr (by norm_num)
theorem First01Slot3Cell3 : (word 750921080 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 2120912935 1974008103 1982251303 1768865304 1392286567 1924030853 2138361646 1172080485) = (word 104561394 1551987680 1392196385 614083334 2014251241 1337921983 925415358 460202833) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-2569466786281118770) 104561394 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (33856042381213683075) 1551987680 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2994665826874612153) 1392196385 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20110891055747543368) 614083334 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1652099050422676031) 2014251241 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (26418533550469683492) 1337921983 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4436621088717578494) 925415358 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16999632995681336069) 460202833 2147483647).mpr (by norm_num)
theorem First01Slot3Cell2 : (word 881945594 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 104561394 1551987680 1392196385 614083334 2014251241 1337921983 925415358 460202833) = (word 622247450 682602913 1084326702 767569211 399274506 1185778609 20255996 1051554608) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-199875530141273709) 622247450 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19105698127951530796) 682602913 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2375609659084098146) 1084326702 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12545212232290342171) 767569211 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (425431906180239849) 399274506 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14112406973932297456) 1185778609 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4237033304825210444) 20255996 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10076857125989847769) 1051554608 2147483647).mpr (by norm_num)
theorem First01Slot3Cell1 : (word 1819639025 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 622247450 682602913 1084326702 767569211 399274506 1185778609 20255996 1051554608) = (word 354295802 1253883234 567582774 1286163634 643808992 661927154 1952821963 986083781) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-6739120989672933977) 354295802 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11678186004020870344) 1253883234 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1491336603107773007) 567582774 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7829280726726666755) 1286163634 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4010526092104286376) 643808992 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9454370481840512311) 661927154 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-131435830571197650) 1952821963 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7823734886415431401) 986083781 2147483647).mpr (by norm_num)
theorem First01Slot3Cell0 : (word 503442682 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 354295802 1253883234 567582774 1286163634 643808992 661927154 1952821963 986083781) = (word 301959449 1030512585 928312781 95407868 950783297 1050342305 1124138781 1524032821) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4271983319537562242) 301959449 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21368638377427144958) 1030512585 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-233263355743281824) 928312781 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11188192073556093990) 95407868 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1232254110294638995) 950783297 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15920148788614495659) 1050342305 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1152534434151644977) 1124138781 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9311144063013436625) 1524032821 2147483647).mpr (by norm_num)
def First01Slot3Tail29 : List WideExact := []
theorem First01Slot3Horner29 : horner PinnedGamma First01Slot3Tail29 = (word 0 0 0 0 0 0 0 0) := by rfl
def First01Slot3Tail28 : List WideExact := (word 1928337120 1094494502 1468207237 1010017811 0 0 0 0) :: First01Slot3Tail29
theorem First01Slot3Horner28 : horner PinnedGamma First01Slot3Tail28 = (word 1928337120 1094494502 1468207237 1010017811 0 0 0 0) := by
  rw [First01Slot3Tail28]
  exact horner_step _ _ _ _ _ First01Slot3Horner29 First01Slot3Cell28
def First01Slot3Tail27 : List WideExact := (word 169492380 666750165 1996393069 1162192383 0 0 0 0) :: First01Slot3Tail28
theorem First01Slot3Horner27 : horner PinnedGamma First01Slot3Tail27 = (word 901404596 1582976561 502129196 107514748 2071120544 1650668620 1377114537 143991955) := by
  rw [First01Slot3Tail27]
  exact horner_step _ _ _ _ _ First01Slot3Horner28 First01Slot3Cell27
def First01Slot3Tail26 : List WideExact := (word 385536696 127276270 1515554413 947604003 0 0 0 0) :: First01Slot3Tail27
theorem First01Slot3Horner26 : horner PinnedGamma First01Slot3Tail26 = (word 1022170695 749196906 1662627965 1117151042 1347880299 762360940 1707366731 891896553) := by
  rw [First01Slot3Tail26]
  exact horner_step _ _ _ _ _ First01Slot3Horner27 First01Slot3Cell26
def First01Slot3Tail25 : List WideExact := (word 292301397 0 0 0 0 0 0 0) :: First01Slot3Tail26
theorem First01Slot3Horner25 : horner PinnedGamma First01Slot3Tail25 = (word 2003459315 439161352 446528590 1751263529 1916777989 411912761 2133439770 1540054332) := by
  rw [First01Slot3Tail25]
  exact horner_step _ _ _ _ _ First01Slot3Horner26 First01Slot3Cell25
def First01Slot3Tail24 : List WideExact := (word 1982545504 0 0 0 0 0 0 0) :: First01Slot3Tail25
theorem First01Slot3Horner24 : horner PinnedGamma First01Slot3Tail24 = (word 1935366980 658618101 1440204685 478467406 1041142757 838920769 557097874 985492994) := by
  rw [First01Slot3Tail24]
  exact horner_step _ _ _ _ _ First01Slot3Horner25 First01Slot3Cell24
def First01Slot3Tail23 : List WideExact := (word 200845225 0 0 0 0 0 0 0) :: First01Slot3Tail24
theorem First01Slot3Horner23 : horner PinnedGamma First01Slot3Tail23 = (word 1198030165 186119461 1504910462 2137136383 2014147989 156019052 1706015310 327702027) := by
  rw [First01Slot3Tail23]
  exact horner_step _ _ _ _ _ First01Slot3Horner24 First01Slot3Cell23
def First01Slot3Tail22 : List WideExact := (word 419287017 0 0 0 0 0 0 0) :: First01Slot3Tail23
theorem First01Slot3Horner22 : horner PinnedGamma First01Slot3Tail22 = (word 1936223549 1619119659 1145342818 1022945644 1049661762 435449866 1451530854 1977064750) := by
  rw [First01Slot3Tail22]
  exact horner_step _ _ _ _ _ First01Slot3Horner23 First01Slot3Cell22
def First01Slot3Tail21 : List WideExact := (word 1827472552 0 0 0 0 0 0 0) :: First01Slot3Tail22
theorem First01Slot3Horner21 : horner PinnedGamma First01Slot3Tail21 = (word 1023594470 640810700 1856922218 1996969142 1104216138 1899510717 386988461 1256211090) := by
  rw [First01Slot3Tail21]
  exact horner_step _ _ _ _ _ First01Slot3Horner22 First01Slot3Cell21
def First01Slot3Tail20 : List WideExact := (word 511671518 0 0 0 0 0 0 0) :: First01Slot3Tail21
theorem First01Slot3Horner20 : horner PinnedGamma First01Slot3Tail20 = (word 851121685 1205277373 1750664373 726488664 1332189347 1450343757 234124779 1681177261) := by
  rw [First01Slot3Tail20]
  exact horner_step _ _ _ _ _ First01Slot3Horner21 First01Slot3Cell20
def First01Slot3Tail19 : List WideExact := (word 58153393 0 0 0 0 0 0 0) :: First01Slot3Tail20
theorem First01Slot3Horner19 : horner PinnedGamma First01Slot3Tail19 = (word 571595897 2122351765 150712336 2108650956 207465517 1479786974 379025633 1878769808) := by
  rw [First01Slot3Tail19]
  exact horner_step _ _ _ _ _ First01Slot3Horner20 First01Slot3Cell19
def First01Slot3Tail18 : List WideExact := (word 391960346 0 0 0 0 0 0 0) :: First01Slot3Tail19
theorem First01Slot3Horner18 : horner PinnedGamma First01Slot3Tail18 = (word 44391360 1574843487 978809416 1000073351 866343217 1956349784 163203421 964518244) := by
  rw [First01Slot3Tail18]
  exact horner_step _ _ _ _ _ First01Slot3Horner19 First01Slot3Cell18
def First01Slot3Tail17 : List WideExact := (word 1735042656 0 0 0 0 0 0 0) :: First01Slot3Tail18
theorem First01Slot3Horner17 : horner PinnedGamma First01Slot3Tail17 = (word 1286146466 630047272 1805010302 425237518 383381378 747374049 1539325702 2130354784) := by
  rw [First01Slot3Tail17]
  exact horner_step _ _ _ _ _ First01Slot3Horner18 First01Slot3Cell17
def First01Slot3Tail16 : List WideExact := (word 2093805584 0 0 0 0 0 0 0) :: First01Slot3Tail17
theorem First01Slot3Horner16 : horner PinnedGamma First01Slot3Tail16 = (word 487674168 2045067668 154324633 1933262555 1236225752 1358930224 1673412710 172600813) := by
  rw [First01Slot3Tail16]
  exact horner_step _ _ _ _ _ First01Slot3Horner17 First01Slot3Cell16
def First01Slot3Tail15 : List WideExact := (word 1798910220 0 0 0 0 0 0 0) :: First01Slot3Tail16
theorem First01Slot3Horner15 : horner PinnedGamma First01Slot3Tail15 = (word 949028513 1858468978 1445060944 1959235250 551900832 1775195984 1737647501 654453580) := by
  rw [First01Slot3Tail15]
  exact horner_step _ _ _ _ _ First01Slot3Horner16 First01Slot3Cell15
def First01Slot3Tail14 : List WideExact := (word 881459362 0 0 0 0 0 0 0) :: First01Slot3Tail15
theorem First01Slot3Horner14 : horner PinnedGamma First01Slot3Tail14 = (word 506094611 780321193 232529576 444125666 207900129 284104951 666186546 1227664931) := by
  rw [First01Slot3Tail14]
  exact horner_step _ _ _ _ _ First01Slot3Horner15 First01Slot3Cell14
def First01Slot3Tail13 : List WideExact := (word 1944008585 0 0 0 0 0 0 0) :: First01Slot3Tail14
theorem First01Slot3Horner13 : horner PinnedGamma First01Slot3Tail13 = (word 659560016 736041113 841973893 2016839815 713051572 896859836 1582982429 1308524050) := by
  rw [First01Slot3Tail13]
  exact horner_step _ _ _ _ _ First01Slot3Horner14 First01Slot3Cell13
def First01Slot3Tail12 : List WideExact := (word 1439413579 0 0 0 0 0 0 0) :: First01Slot3Tail13
theorem First01Slot3Horner12 : horner PinnedGamma First01Slot3Tail12 = (word 70393319 1272002862 85418908 852248672 1817273721 657735108 687574234 1909654069) := by
  rw [First01Slot3Tail12]
  exact horner_step _ _ _ _ _ First01Slot3Horner13 First01Slot3Cell12
def First01Slot3Tail11 : List WideExact := (word 1018444158 0 0 0 0 0 0 0) :: First01Slot3Tail12
theorem First01Slot3Horner11 : horner PinnedGamma First01Slot3Tail11 = (word 1632735558 1568185040 1540048827 1918511362 711896634 125320355 1034137190 1120962189) := by
  rw [First01Slot3Tail11]
  exact horner_step _ _ _ _ _ First01Slot3Horner12 First01Slot3Cell11
def First01Slot3Tail10 : List WideExact := (word 1750273840 0 0 0 0 0 0 0) :: First01Slot3Tail11
theorem First01Slot3Horner10 : horner PinnedGamma First01Slot3Tail10 = (word 338311532 1744220827 1538870736 59598438 168180451 1115334208 655844115 1435936463) := by
  rw [First01Slot3Tail10]
  exact horner_step _ _ _ _ _ First01Slot3Horner11 First01Slot3Cell10
def First01Slot3Tail9 : List WideExact := (word 1305363262 0 0 0 0 0 0 0) :: First01Slot3Tail10
theorem First01Slot3Horner9 : horner PinnedGamma First01Slot3Tail9 = (word 862033857 269662792 778961784 2071306029 198713221 934509144 1339333180 1936175970) := by
  rw [First01Slot3Tail9]
  exact horner_step _ _ _ _ _ First01Slot3Horner10 First01Slot3Cell9
def First01Slot3Tail8 : List WideExact := (word 923666785 0 0 0 0 0 0 0) :: First01Slot3Tail9
theorem First01Slot3Horner8 : horner PinnedGamma First01Slot3Tail8 = (word 1418864449 1608675134 855909686 1837059222 1290446904 1364300688 1011768244 977028816) := by
  rw [First01Slot3Tail8]
  exact horner_step _ _ _ _ _ First01Slot3Horner9 First01Slot3Cell8
def First01Slot3Tail7 : List WideExact := (word 1403176292 0 0 0 0 0 0 0) :: First01Slot3Tail8
theorem First01Slot3Horner7 : horner PinnedGamma First01Slot3Tail7 = (word 607745970 854238044 882128451 1552682059 566816732 304275649 1698775072 986741275) := by
  rw [First01Slot3Tail7]
  exact horner_step _ _ _ _ _ First01Slot3Horner8 First01Slot3Cell7
def First01Slot3Tail6 : List WideExact := (word 51242007 0 0 0 0 0 0 0) :: First01Slot3Tail7
theorem First01Slot3Horner6 : horner PinnedGamma First01Slot3Tail6 = (word 1365388959 2120703467 1183895744 102333597 968420081 1645578788 1351710283 2069121921) := by
  rw [First01Slot3Tail6]
  exact horner_step _ _ _ _ _ First01Slot3Horner7 First01Slot3Cell6
def First01Slot3Tail5 : List WideExact := (word 191946232 0 0 0 0 0 0 0) :: First01Slot3Tail6
theorem First01Slot3Horner5 : horner PinnedGamma First01Slot3Tail5 = (word 1829746870 691850195 1277021609 847044388 2057667407 860953376 1223775492 807775851) := by
  rw [First01Slot3Tail5]
  exact horner_step _ _ _ _ _ First01Slot3Horner6 First01Slot3Cell5
def First01Slot3Tail4 : List WideExact := (word 930196498 0 0 0 0 0 0 0) :: First01Slot3Tail5
theorem First01Slot3Horner4 : horner PinnedGamma First01Slot3Tail4 = (word 2120912935 1974008103 1982251303 1768865304 1392286567 1924030853 2138361646 1172080485) := by
  rw [First01Slot3Tail4]
  exact horner_step _ _ _ _ _ First01Slot3Horner5 First01Slot3Cell4
def First01Slot3Tail3 : List WideExact := (word 750921080 0 0 0 0 0 0 0) :: First01Slot3Tail4
theorem First01Slot3Horner3 : horner PinnedGamma First01Slot3Tail3 = (word 104561394 1551987680 1392196385 614083334 2014251241 1337921983 925415358 460202833) := by
  rw [First01Slot3Tail3]
  exact horner_step _ _ _ _ _ First01Slot3Horner4 First01Slot3Cell3
def First01Slot3Tail2 : List WideExact := (word 881945594 0 0 0 0 0 0 0) :: First01Slot3Tail3
theorem First01Slot3Horner2 : horner PinnedGamma First01Slot3Tail2 = (word 622247450 682602913 1084326702 767569211 399274506 1185778609 20255996 1051554608) := by
  rw [First01Slot3Tail2]
  exact horner_step _ _ _ _ _ First01Slot3Horner3 First01Slot3Cell2
def First01Slot3Tail1 : List WideExact := (word 1819639025 0 0 0 0 0 0 0) :: First01Slot3Tail2
theorem First01Slot3Horner1 : horner PinnedGamma First01Slot3Tail1 = (word 354295802 1253883234 567582774 1286163634 643808992 661927154 1952821963 986083781) := by
  rw [First01Slot3Tail1]
  exact horner_step _ _ _ _ _ First01Slot3Horner2 First01Slot3Cell1
def First01Slot3Tail0 : List WideExact := (word 503442682 0 0 0 0 0 0 0) :: First01Slot3Tail1
theorem First01Slot3Horner0 : horner PinnedGamma First01Slot3Tail0 = (word 301959449 1030512585 928312781 95407868 950783297 1050342305 1124138781 1524032821) := by
  rw [First01Slot3Tail0]
  exact horner_step _ _ _ _ _ First01Slot3Horner1 First01Slot3Cell0
theorem First01Slot3Spine : List.ofFn First01Slot3 = First01Slot3Tail0 := by rfl
attribute [local irreducible] PinnedGamma word
theorem First01Slot3Actual : TwoFoldExtraction.batchedWord
    (LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
      (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2) PinnedGamma
    (AspisR1.childIndex (⟨143612,by omega⟩ : Fin 262144) 3) = (word 301959449 1030512585 928312781 95407868 950783297 1050342305 1124138781 1524032821) := by
  rw [first_batched_horner,First01Word3,First01Slot3Spine,First01Slot3Horner0]
#print axioms First01Slot3Actual
end AspisRefine.PinnedArithmetic
