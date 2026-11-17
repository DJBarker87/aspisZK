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
theorem First01Slot1Cell28 : (word 863981527 785048527 1003383184 1530164956 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 0 0 0 0 0 0 0 0) = (word 863981527 785048527 1003383184 1530164956 0 0 0 0) := by
  exact horner_zero_cell _ _
theorem First01Slot1Cell27 : (word 1941266427 1788550484 773578797 1676281 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 863981527 785048527 1003383184 1530164956 0 0 0 0) = (word 1185522236 1145364809 1832788693 1570644065 1525477736 1992630266 899672750 1175173392) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-2411766418071993396) 1185522236 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8925770554448246585) 1145364809 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (771376894486850672) 1832788693 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5052368416189637572) 1570644065 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-936024215383454838) 1525477736 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6140938685561119124) 1992630266 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-53000084486848186) 899672750 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5665215613200364004) 1175173392 2147483647).mpr (by norm_num)
theorem First01Slot1Cell26 : (word 672680959 1404688680 2027342863 596870711 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1185522236 1145364809 1832788693 1570644065 1525477736 1992630266 899672750 1175173392) = (word 1566981845 782334064 368780230 1717695180 933899411 1698594775 1114874752 236570186) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-5955613757400715992) 1566981845 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (24810272496088637862) 782334064 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1090680809804096240) 368780230 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15826015452080855137) 1717695180 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1616649710279775931) 933899411 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18738057198560647255) 1698594775 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2571282985287783167) 1114874752 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14507830292320710837) 236570186 2147483647).mpr (by norm_num)
theorem First01Slot1Cell25 : (word 393391624 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1566981845 782334064 368780230 1717695180 933899411 1698594775 1114874752 236570186) = (word 163430473 240500344 1646646108 791962358 1697673178 116399677 44951264 536692086) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-3808935600708002359) 163430473 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17375239863985716546) 240500344 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (893888194957172277) 1646646108 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12401493937938659556) 791962358 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1210886659245380058) 1697673178 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13960189865924952266) 116399677 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (184797040953054980) 44951264 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10297156338118005552) 536692086 2147483647).mpr (by norm_num)
theorem First01Slot1Cell24 : (word 552088266 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 163430473 240500344 1646646108 791962358 1697673178 116399677 44951264 536692086) = (word 2003038015 1327086485 1951127608 1974266921 455139259 940460577 2111680718 1319013277) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (34485988771161498) 2003038015 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12538150894301663221) 1327086485 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4111349051766535132) 1951127608 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6555417799806279845) 1974266921 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (822896415222650847) 455139259 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7279556124276289196) 940460577 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4429689306896587493) 2111680718 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6964053676983056324) 1319013277 2147483647).mpr (by norm_num)
theorem First01Slot1Cell23 : (word 1668129412 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 2003038015 1327086485 1951127608 1974266921 455139259 940460577 2111680718 1319013277) = (word 519945035 1110533121 17899176 1906581661 274863583 1480630947 115201627 896911308) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-3132412555726758773) 519945035 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (30951422554653216340) 1110533121 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2519777888872498528) 17899176 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15825745412643582309) 1906581661 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1030947821924434613) 274863583 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (23156632085548424764) 1480630947 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3456377363060673678) 115201627 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14557472014591375475) 896911308 2147483647).mpr (by norm_num)
theorem First01Slot1Cell22 : (word 1094164352 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 519945035 1110533121 17899176 1906581661 274863583 1480630947 115201627 896911308) = (word 1867150896 53392357 235240410 130336901 532713837 43992413 888534265 893566743) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-13286185637245977321) 1867150896 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11372346958829670726) 53392357 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4868480946616787172) 235240410 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9503998620085178299) 130336901 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-7488346478808106924) 532713837 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9847114387361321121) 43992413 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4571779670376552511) 888534265 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8999102235216201594) 893566743 2147483647).mpr (by norm_num)
theorem First01Slot1Cell21 : (word 323889420 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1867150896 53392357 235240410 130336901 532713837 43992413 888534265 893566743) = (word 871182997 1366768827 8170527 1488907666 1683379526 1179348690 2090570142 1679694636) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (741196091778313919) 871182997 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10578843448257284247) 1366768827 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3689675987749171864) 8170527 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5449562754471785642) 1488907666 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3472015651931434392) 1683379526 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9251418573895902838) 1179348690 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2912216560200779406) 2090570142 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4070752814473784048) 1679694636 2147483647).mpr (by norm_num)
theorem First01Slot1Cell20 : (word 519432993 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 871182997 1366768827 8170527 1488907666 1683379526 1179348690 2090570142 1679694636) = (word 1462971322 256590725 1164669288 1330255862 713987614 436377173 382285838 1402218063) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-8711472312597223536) 1462971322 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (25201606067586274588) 256590725 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-104296424802319488) 1164669288 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15253652416284483543) 1330255862 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2332021522425145201) 713987614 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19976743730736220455) 436377173 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (842648937522648721) 382285838 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12043943241377827115) 1402218063 2147483647).mpr (by norm_num)
theorem First01Slot1Cell19 : (word 965016469 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1462971322 256590725 1164669288 1330255862 713987614 436377173 382285838 1402218063) = (word 567725443 1557211533 1732127196 125628367 1045626640 616508472 719985399 1242891806) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-6325522337048799329) 567725443 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15940275997998493801) 1557211533 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1512456684021449518) 1732127196 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8644898104925699521) 125628367 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1739792916477577230) 1045626640 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11912474450636567402) 616508472 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1361036915274636093) 719985399 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9024135293524815779) 1242891806 2147483647).mpr (by norm_num)
theorem First01Slot1Cell18 : (word 504618476 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 567725443 1557211533 1732127196 125628367 1045626640 616508472 719985399 1242891806) = (word 223254042 1653252389 1626058962 783498221 1369386283 1727926014 665168829 448141561) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-1437562028088290253) 223254042 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18149841728734510938) 1653252389 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1674865039572406032) 1626058962 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10059706563255121991) 783498221 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1410858984767230281) 1369386283 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14217768447103646934) 1727926014 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4146704407348482140) 665168829 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8655248229102443559) 448141561 2147483647).mpr (by norm_num)
theorem First01Slot1Cell17 : (word 263755237 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 223254042 1653252389 1626058962 783498221 1369386283 1727926014 665168829 448141561) = (word 1358462333 1627184364 1078756534 1307204507 1387143533 738801139 1364491714 915688596) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-2043537233739206127) 1358462333 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18524993732278803868) 1627184364 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (481402112453899103) 1078756534 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12611178592548850527) 1307204507 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1329067279017461574) 1387143533 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14112029022805898927) 738801139 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2730296970559918208) 1364491714 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10726706864509843059) 915688596 2147483647).mpr (by norm_num)
theorem First01Slot1Cell16 : (word 1745493565 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1358462333 1627184364 1078756534 1307204507 1387143533 738801139 1364491714 915688596) = (word 1160468541 1246303272 1339385634 332028491 1408270195 157689306 2052970285 694112587) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-2573283099889131793) 1160468541 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22638418470687043796) 1246303272 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2684597558601461919) 1339385634 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13472323158973070647) 332028491 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (539073432516175511) 1408270195 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17645865892684282563) 157689306 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3129491400719169403) 2052970285 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11079486924390061049) 694112587 2147483647).mpr (by norm_num)
theorem First01Slot1Cell15 : (word 1336144694 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1160468541 1246303272 1339385634 332028491 1408270195 157689306 2052970285 694112587) = (word 220917713 1034637513 1020322426 1862400044 1052514431 999596856 998983710 942716889) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (5341620110457598319) 220917713 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22982787174286805615) 1034637513 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5912906836451993496) 1020322426 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11284494029557649690) 1862400044 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5507329074149731140) 1052514431 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17073779239262626737) 999596856 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6919272434247853280) 998983710 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8471200952539494163) 942716889 2147483647).mpr (by norm_num)
theorem First01Slot1Cell14 : (word 1673484188 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 220917713 1034637513 1020322426 1862400044 1052514431 999596856 998983710 942716889) = (word 1055346852 379937374 938800014 1997856264 886461354 1520003324 1905975601 108062983) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-7530648929719039167) 1055346852 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19850141209535292885) 379937374 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-703458709879434369) 938800014 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11621726127801993561) 1997856264 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3478015164620530586) 886461354 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13991558231827245264) 1520003324 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (264142358797748491) 1905975601 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11026529337118864639) 108062983 2147483647).mpr (by norm_num)
theorem First01Slot1Cell13 : (word 76393603 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1055346852 379937374 938800014 1997856264 886461354 1520003324 1905975601 108062983) = (word 344095801 1931974853 1899573067 231399526 1184381481 1548229707 1676190350 1782989636) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-875622845968799513) 344095801 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22525274247423845782) 1931974853 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2159951554554482254) 1899573067 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12871484468829452936) 231399526 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3314084734754897189) 1184381481 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15701268859149083291) 1548229707 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2012329757455035405) 1676190350 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11402261459301585533) 1782989636 2147483647).mpr (by norm_num)
theorem First01Slot1Cell12 : (word 706925258 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 344095801 1931974853 1899573067 231399526 1184381481 1548229707 1676190350 1782989636) = (word 1984238611 929778587 1041270012 832440020 1493851797 343343593 2090542639 1313196342) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-3782877766026523993) 1984238611 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (26790275463417098342) 929778587 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22177451210895472) 1041270012 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14992326174460290143) 832440020 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2676091128229321730) 1493851797 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21016560198045883800) 343343593 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4226129813012656342) 2090542639 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12528468311430244890) 1313196342 2147483647).mpr (by norm_num)
theorem First01Slot1Cell11 : (word 344709216 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1984238611 929778587 1041270012 832440020 1493851797 343343593 2090542639 1313196342) = (word 1898423281 2021521322 1730689404 480370269 1266599373 1522799876 2061623458 1050973589) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (989172650216727904) 1898423281 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (25497385277737149954) 2021521322 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5624983680155406278) 1730689404 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13154397003423564184) 480370269 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4473590926279966543) 1266599373 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19654648444930058176) 1522799876 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5762582114619901140) 2061623458 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10441876189316552559) 1050973589 2147483647).mpr (by norm_num)
theorem First01Slot1Cell10 : (word 831497245 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1898423281 2021521322 1730689404 480370269 1266599373 1522799876 2061623458 1050973589) = (word 906720905 1166777463 1951172767 23571316 1118974097 543324594 1167084745 940899663) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1913219132211411253) 906720905 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (28494845113881038624) 1166777463 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3834040541354527105) 1951172767 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16723204646037759845) 23571316 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3379029482750393790) 1118974097 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (23241291393976445672) 543324594 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5905899417069968467) 1167084745 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12894140353295326369) 940899663 2147483647).mpr (by norm_num)
theorem First01Slot1Cell9 : (word 213189099 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 906720905 1166777463 1951172767 23571316 1118974097 543324594 1167084745 940899663) = (word 194028262 1911276714 1557554197 559095037 991969270 32506532 1672704445 1931145135) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (3128775258161109467) 194028262 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20010124602419660809) 1911276714 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4186825125810746763) 1557554197 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10164949597641821536) 559095037 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2550229828583802605) 991969270 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14997979890365035554) 32506532 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6242706590947760281) 1672704445 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8569114055221164036) 1931145135 2147483647).mpr (by norm_num)
theorem First01Slot1Cell8 : (word 149032628 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 194028262 1911276714 1557554197 559095037 991969270 32506532 1672704445 1931145135) = (word 403638073 410962513 2008338048 493108247 1198975236 848165985 660195236 520490642) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4414316278553730621) 403638073 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (24734799947447629643) 410962513 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (766378175502441657) 2008338048 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11716728382626455375) 493108247 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3317524822932891771) 1198975236 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18592447515701982041) 848165985 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3850506008002185731) 660195236 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10124271438375733273) 520490642 2147483647).mpr (by norm_num)
theorem First01Slot1Cell7 : (word 1375608358 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 403638073 410962513 2008338048 493108247 1198975236 848165985 660195236 520490642) = (word 1292001400 883993785 1822212347 1532815599 1439447863 1948547269 2078694819 2022990144) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (2060303137290521317) 1292001400 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16592905870458027202) 883993785 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3589967851386601344) 1822212347 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8661602548399244717) 1532815599 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2096859577614673373) 1439447863 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10969119763123417126) 1948547269 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5113736238686737819) 2078694819 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8398909159343819388) 2022990144 2147483647).mpr (by norm_num)
theorem First01Slot1Cell6 : (word 2125609916 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1292001400 883993785 1822212347 1532815599 1439447863 1948547269 2078694819 2022990144) = (word 1093661366 1854331218 1575748045 251153464 482458594 1244366574 556000335 1431137212) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-6882266482848996218) 1093661366 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (32479205875719615993) 1854331218 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1222801866912135722) 1575748045 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17989122384743621941) 251153464 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1170251868417499230) 482458594 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (24271716216012184655) 1244366574 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3603902457041428461) 556000335 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16303847762448325992) 1431137212 2147483647).mpr (by norm_num)
theorem First01Slot1Cell5 : (word 720474305 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1093661366 1854331218 1575748045 251153464 482458594 1244366574 556000335 1431137212) = (word 682774330 1929330055 2090823589 773617012 1928202748 1419069136 870893186 472129709) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4754742034606405476) 682774330 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18112842634472177842) 1929330055 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-665024820234897216) 2090823589 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11397639884505307973) 773617012 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3517030695869609073) 1928202748 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15779745917300338736) 1419069136 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1995325948920537536) 870893186 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9756816007557924797) 472129709 2147483647).mpr (by norm_num)
theorem First01Slot1Cell4 : (word 364338337 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 682774330 1929330055 2090823589 773617012 1928202748 1419069136 870893186 472129709) = (word 1579809982 71131771 1612738029 1187696797 291201682 1349098509 347304128 368152086) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (955170568505071514) 1579809982 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22613230114125166721) 71131771 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3429553086193990964) 1612738029 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14467895558523206628) 1187696797 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1108905371714724723) 291201682 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16966570890244317024) 1349098509 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5371971596478662998) 347304128 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12054215919495230221) 368152086 2147483647).mpr (by norm_num)
theorem First01Slot1Cell3 : (word 1852448249 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1579809982 71131771 1612738029 1187696797 291201682 1349098509 347304128 368152086) = (word 1792750271 1414120507 1376513534 471419400 183433445 1812893934 914588654 463871658) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-1108779941553402441) 1792750271 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14426106001572896325) 1414120507 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1975724268452155516) 1376513534 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8744717631277389137) 471419400 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1608823417699014693) 183433445 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10631324727810618854) 1812893934 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1983669165062664893) 914588654 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9000023524598422332) 463871658 2147483647).mpr (by norm_num)
theorem First01Slot1Cell2 : (word 1854863240 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1792750271 1414120507 1376513534 471419400 183433445 1812893934 914588654 463871658) = (word 1752841634 1918445615 1364531081 1310056419 1604543010 57763967 366826918 36184800) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (36511995460505268) 1752841634 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17419858672415776214) 1918445615 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (859447929981262044) 1364531081 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11753980831660036428) 1310056419 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1342800714809619933) 1604543010 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15348859414579590106) 57763967 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2268670962077889845) 366826918 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9521660706619960048) 36184800 2147483647).mpr (by norm_num)
theorem First01Slot1Cell1 : (word 1762503605 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1752841634 1918445615 1364531081 1310056419 1604543010 57763967 366826918 36184800) = (word 982985380 1459957451 2103071741 1862581697 924867087 661916362 1402725377 832200988) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1732226412347323687) 982985380 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16651068466305710511) 1459957451 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5392426296220243378) 2103071741 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10986165236244371353) 1862581697 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2751292402340937301) 924867087 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13033508030207190472) 661916362 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4223696084140079509) 1402725377 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8931566685512779762) 832200988 2147483647).mpr (by norm_num)
theorem First01Slot1Cell0 : (word 1560034033 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 982985380 1459957451 2103071741 1862581697 924867087 661916362 1402725377 832200988) = (word 85725837 948368208 58967802 859702647 280594759 77594828 1608290150 428297800) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-2263249226841625366) 85725837 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (26103987997499127228) 948368208 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2506804242269854879) 58967802 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13601210186633813056) 859702647 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-33237568344181744) 280594759 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18381338890199940126) 77594828 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3600562676493518347) 1608290150 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12894097680135174969) 428297800 2147483647).mpr (by norm_num)
def First01Slot1Tail29 : List WideExact := []
theorem First01Slot1Horner29 : horner PinnedGamma First01Slot1Tail29 = (word 0 0 0 0 0 0 0 0) := by rfl
def First01Slot1Tail28 : List WideExact := (word 863981527 785048527 1003383184 1530164956 0 0 0 0) :: First01Slot1Tail29
theorem First01Slot1Horner28 : horner PinnedGamma First01Slot1Tail28 = (word 863981527 785048527 1003383184 1530164956 0 0 0 0) := by
  rw [First01Slot1Tail28]
  exact horner_step _ _ _ _ _ First01Slot1Horner29 First01Slot1Cell28
def First01Slot1Tail27 : List WideExact := (word 1941266427 1788550484 773578797 1676281 0 0 0 0) :: First01Slot1Tail28
theorem First01Slot1Horner27 : horner PinnedGamma First01Slot1Tail27 = (word 1185522236 1145364809 1832788693 1570644065 1525477736 1992630266 899672750 1175173392) := by
  rw [First01Slot1Tail27]
  exact horner_step _ _ _ _ _ First01Slot1Horner28 First01Slot1Cell27
def First01Slot1Tail26 : List WideExact := (word 672680959 1404688680 2027342863 596870711 0 0 0 0) :: First01Slot1Tail27
theorem First01Slot1Horner26 : horner PinnedGamma First01Slot1Tail26 = (word 1566981845 782334064 368780230 1717695180 933899411 1698594775 1114874752 236570186) := by
  rw [First01Slot1Tail26]
  exact horner_step _ _ _ _ _ First01Slot1Horner27 First01Slot1Cell26
def First01Slot1Tail25 : List WideExact := (word 393391624 0 0 0 0 0 0 0) :: First01Slot1Tail26
theorem First01Slot1Horner25 : horner PinnedGamma First01Slot1Tail25 = (word 163430473 240500344 1646646108 791962358 1697673178 116399677 44951264 536692086) := by
  rw [First01Slot1Tail25]
  exact horner_step _ _ _ _ _ First01Slot1Horner26 First01Slot1Cell25
def First01Slot1Tail24 : List WideExact := (word 552088266 0 0 0 0 0 0 0) :: First01Slot1Tail25
theorem First01Slot1Horner24 : horner PinnedGamma First01Slot1Tail24 = (word 2003038015 1327086485 1951127608 1974266921 455139259 940460577 2111680718 1319013277) := by
  rw [First01Slot1Tail24]
  exact horner_step _ _ _ _ _ First01Slot1Horner25 First01Slot1Cell24
def First01Slot1Tail23 : List WideExact := (word 1668129412 0 0 0 0 0 0 0) :: First01Slot1Tail24
theorem First01Slot1Horner23 : horner PinnedGamma First01Slot1Tail23 = (word 519945035 1110533121 17899176 1906581661 274863583 1480630947 115201627 896911308) := by
  rw [First01Slot1Tail23]
  exact horner_step _ _ _ _ _ First01Slot1Horner24 First01Slot1Cell23
def First01Slot1Tail22 : List WideExact := (word 1094164352 0 0 0 0 0 0 0) :: First01Slot1Tail23
theorem First01Slot1Horner22 : horner PinnedGamma First01Slot1Tail22 = (word 1867150896 53392357 235240410 130336901 532713837 43992413 888534265 893566743) := by
  rw [First01Slot1Tail22]
  exact horner_step _ _ _ _ _ First01Slot1Horner23 First01Slot1Cell22
def First01Slot1Tail21 : List WideExact := (word 323889420 0 0 0 0 0 0 0) :: First01Slot1Tail22
theorem First01Slot1Horner21 : horner PinnedGamma First01Slot1Tail21 = (word 871182997 1366768827 8170527 1488907666 1683379526 1179348690 2090570142 1679694636) := by
  rw [First01Slot1Tail21]
  exact horner_step _ _ _ _ _ First01Slot1Horner22 First01Slot1Cell21
def First01Slot1Tail20 : List WideExact := (word 519432993 0 0 0 0 0 0 0) :: First01Slot1Tail21
theorem First01Slot1Horner20 : horner PinnedGamma First01Slot1Tail20 = (word 1462971322 256590725 1164669288 1330255862 713987614 436377173 382285838 1402218063) := by
  rw [First01Slot1Tail20]
  exact horner_step _ _ _ _ _ First01Slot1Horner21 First01Slot1Cell20
def First01Slot1Tail19 : List WideExact := (word 965016469 0 0 0 0 0 0 0) :: First01Slot1Tail20
theorem First01Slot1Horner19 : horner PinnedGamma First01Slot1Tail19 = (word 567725443 1557211533 1732127196 125628367 1045626640 616508472 719985399 1242891806) := by
  rw [First01Slot1Tail19]
  exact horner_step _ _ _ _ _ First01Slot1Horner20 First01Slot1Cell19
def First01Slot1Tail18 : List WideExact := (word 504618476 0 0 0 0 0 0 0) :: First01Slot1Tail19
theorem First01Slot1Horner18 : horner PinnedGamma First01Slot1Tail18 = (word 223254042 1653252389 1626058962 783498221 1369386283 1727926014 665168829 448141561) := by
  rw [First01Slot1Tail18]
  exact horner_step _ _ _ _ _ First01Slot1Horner19 First01Slot1Cell18
def First01Slot1Tail17 : List WideExact := (word 263755237 0 0 0 0 0 0 0) :: First01Slot1Tail18
theorem First01Slot1Horner17 : horner PinnedGamma First01Slot1Tail17 = (word 1358462333 1627184364 1078756534 1307204507 1387143533 738801139 1364491714 915688596) := by
  rw [First01Slot1Tail17]
  exact horner_step _ _ _ _ _ First01Slot1Horner18 First01Slot1Cell17
def First01Slot1Tail16 : List WideExact := (word 1745493565 0 0 0 0 0 0 0) :: First01Slot1Tail17
theorem First01Slot1Horner16 : horner PinnedGamma First01Slot1Tail16 = (word 1160468541 1246303272 1339385634 332028491 1408270195 157689306 2052970285 694112587) := by
  rw [First01Slot1Tail16]
  exact horner_step _ _ _ _ _ First01Slot1Horner17 First01Slot1Cell16
def First01Slot1Tail15 : List WideExact := (word 1336144694 0 0 0 0 0 0 0) :: First01Slot1Tail16
theorem First01Slot1Horner15 : horner PinnedGamma First01Slot1Tail15 = (word 220917713 1034637513 1020322426 1862400044 1052514431 999596856 998983710 942716889) := by
  rw [First01Slot1Tail15]
  exact horner_step _ _ _ _ _ First01Slot1Horner16 First01Slot1Cell15
def First01Slot1Tail14 : List WideExact := (word 1673484188 0 0 0 0 0 0 0) :: First01Slot1Tail15
theorem First01Slot1Horner14 : horner PinnedGamma First01Slot1Tail14 = (word 1055346852 379937374 938800014 1997856264 886461354 1520003324 1905975601 108062983) := by
  rw [First01Slot1Tail14]
  exact horner_step _ _ _ _ _ First01Slot1Horner15 First01Slot1Cell14
def First01Slot1Tail13 : List WideExact := (word 76393603 0 0 0 0 0 0 0) :: First01Slot1Tail14
theorem First01Slot1Horner13 : horner PinnedGamma First01Slot1Tail13 = (word 344095801 1931974853 1899573067 231399526 1184381481 1548229707 1676190350 1782989636) := by
  rw [First01Slot1Tail13]
  exact horner_step _ _ _ _ _ First01Slot1Horner14 First01Slot1Cell13
def First01Slot1Tail12 : List WideExact := (word 706925258 0 0 0 0 0 0 0) :: First01Slot1Tail13
theorem First01Slot1Horner12 : horner PinnedGamma First01Slot1Tail12 = (word 1984238611 929778587 1041270012 832440020 1493851797 343343593 2090542639 1313196342) := by
  rw [First01Slot1Tail12]
  exact horner_step _ _ _ _ _ First01Slot1Horner13 First01Slot1Cell12
def First01Slot1Tail11 : List WideExact := (word 344709216 0 0 0 0 0 0 0) :: First01Slot1Tail12
theorem First01Slot1Horner11 : horner PinnedGamma First01Slot1Tail11 = (word 1898423281 2021521322 1730689404 480370269 1266599373 1522799876 2061623458 1050973589) := by
  rw [First01Slot1Tail11]
  exact horner_step _ _ _ _ _ First01Slot1Horner12 First01Slot1Cell11
def First01Slot1Tail10 : List WideExact := (word 831497245 0 0 0 0 0 0 0) :: First01Slot1Tail11
theorem First01Slot1Horner10 : horner PinnedGamma First01Slot1Tail10 = (word 906720905 1166777463 1951172767 23571316 1118974097 543324594 1167084745 940899663) := by
  rw [First01Slot1Tail10]
  exact horner_step _ _ _ _ _ First01Slot1Horner11 First01Slot1Cell10
def First01Slot1Tail9 : List WideExact := (word 213189099 0 0 0 0 0 0 0) :: First01Slot1Tail10
theorem First01Slot1Horner9 : horner PinnedGamma First01Slot1Tail9 = (word 194028262 1911276714 1557554197 559095037 991969270 32506532 1672704445 1931145135) := by
  rw [First01Slot1Tail9]
  exact horner_step _ _ _ _ _ First01Slot1Horner10 First01Slot1Cell9
def First01Slot1Tail8 : List WideExact := (word 149032628 0 0 0 0 0 0 0) :: First01Slot1Tail9
theorem First01Slot1Horner8 : horner PinnedGamma First01Slot1Tail8 = (word 403638073 410962513 2008338048 493108247 1198975236 848165985 660195236 520490642) := by
  rw [First01Slot1Tail8]
  exact horner_step _ _ _ _ _ First01Slot1Horner9 First01Slot1Cell8
def First01Slot1Tail7 : List WideExact := (word 1375608358 0 0 0 0 0 0 0) :: First01Slot1Tail8
theorem First01Slot1Horner7 : horner PinnedGamma First01Slot1Tail7 = (word 1292001400 883993785 1822212347 1532815599 1439447863 1948547269 2078694819 2022990144) := by
  rw [First01Slot1Tail7]
  exact horner_step _ _ _ _ _ First01Slot1Horner8 First01Slot1Cell7
def First01Slot1Tail6 : List WideExact := (word 2125609916 0 0 0 0 0 0 0) :: First01Slot1Tail7
theorem First01Slot1Horner6 : horner PinnedGamma First01Slot1Tail6 = (word 1093661366 1854331218 1575748045 251153464 482458594 1244366574 556000335 1431137212) := by
  rw [First01Slot1Tail6]
  exact horner_step _ _ _ _ _ First01Slot1Horner7 First01Slot1Cell6
def First01Slot1Tail5 : List WideExact := (word 720474305 0 0 0 0 0 0 0) :: First01Slot1Tail6
theorem First01Slot1Horner5 : horner PinnedGamma First01Slot1Tail5 = (word 682774330 1929330055 2090823589 773617012 1928202748 1419069136 870893186 472129709) := by
  rw [First01Slot1Tail5]
  exact horner_step _ _ _ _ _ First01Slot1Horner6 First01Slot1Cell5
def First01Slot1Tail4 : List WideExact := (word 364338337 0 0 0 0 0 0 0) :: First01Slot1Tail5
theorem First01Slot1Horner4 : horner PinnedGamma First01Slot1Tail4 = (word 1579809982 71131771 1612738029 1187696797 291201682 1349098509 347304128 368152086) := by
  rw [First01Slot1Tail4]
  exact horner_step _ _ _ _ _ First01Slot1Horner5 First01Slot1Cell4
def First01Slot1Tail3 : List WideExact := (word 1852448249 0 0 0 0 0 0 0) :: First01Slot1Tail4
theorem First01Slot1Horner3 : horner PinnedGamma First01Slot1Tail3 = (word 1792750271 1414120507 1376513534 471419400 183433445 1812893934 914588654 463871658) := by
  rw [First01Slot1Tail3]
  exact horner_step _ _ _ _ _ First01Slot1Horner4 First01Slot1Cell3
def First01Slot1Tail2 : List WideExact := (word 1854863240 0 0 0 0 0 0 0) :: First01Slot1Tail3
theorem First01Slot1Horner2 : horner PinnedGamma First01Slot1Tail2 = (word 1752841634 1918445615 1364531081 1310056419 1604543010 57763967 366826918 36184800) := by
  rw [First01Slot1Tail2]
  exact horner_step _ _ _ _ _ First01Slot1Horner3 First01Slot1Cell2
def First01Slot1Tail1 : List WideExact := (word 1762503605 0 0 0 0 0 0 0) :: First01Slot1Tail2
theorem First01Slot1Horner1 : horner PinnedGamma First01Slot1Tail1 = (word 982985380 1459957451 2103071741 1862581697 924867087 661916362 1402725377 832200988) := by
  rw [First01Slot1Tail1]
  exact horner_step _ _ _ _ _ First01Slot1Horner2 First01Slot1Cell1
def First01Slot1Tail0 : List WideExact := (word 1560034033 0 0 0 0 0 0 0) :: First01Slot1Tail1
theorem First01Slot1Horner0 : horner PinnedGamma First01Slot1Tail0 = (word 85725837 948368208 58967802 859702647 280594759 77594828 1608290150 428297800) := by
  rw [First01Slot1Tail0]
  exact horner_step _ _ _ _ _ First01Slot1Horner1 First01Slot1Cell0
theorem First01Slot1Spine : List.ofFn First01Slot1 = First01Slot1Tail0 := by rfl
attribute [local irreducible] PinnedGamma word
theorem First01Slot1Actual : TwoFoldExtraction.batchedWord
    (LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
      (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2) PinnedGamma
    (AspisR1.childIndex (⟨143612,by omega⟩ : Fin 262144) 1) = (word 85725837 948368208 58967802 859702647 280594759 77594828 1608290150 428297800) := by
  rw [first_batched_horner,First01Word1,First01Slot1Spine,First01Slot1Horner0]
#print axioms First01Slot1Actual
end AspisRefine.PinnedArithmetic
