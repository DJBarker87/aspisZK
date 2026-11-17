import AspisPinnedFirst06Inputs
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft OraclePortStoredDecisionDraftC4
open AspisRefine.Pinned AspisRefine.PinnedCertificates
attribute [local irreducible] proofBytes words
theorem First06Slot1Cell28 : (word 239528923 2027559923 200181794 356803571 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 0 0 0 0 0 0 0 0) = (word 239528923 2027559923 200181794 356803571 0 0 0 0) := by
  exact horner_zero_cell _ _
theorem First06Slot1Cell27 : (word 1055980119 1880830128 124847968 1413317110 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 239528923 2027559923 200181794 356803571 0 0 0 0) = (word 1360658981 1241590539 534612113 317561164 498643272 81325874 516824963 957584414) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-2174046029782873897) 1360658981 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4544981138176418435) 1241590539 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1489497697861432039) 534612113 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4208504925469957998) 317561164 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3052391519002477283) 498643272 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5217537042757982873) 81325874 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-884663404057589537) 516824963 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2632957676090247681) 957584414 2147483647).mpr (by norm_num)
theorem First06Slot1Cell26 : (word 108774779 1965366767 457295082 1227742854 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1360658981 1241590539 534612113 317561164 498643272 81325874 516824963 957584414) = (word 114594540 813011771 2077762192 1470546647 1792634937 2033860340 904137334 452101504) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-2290289408887877865) 114594540 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11488890811212634260) 813011771 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1418143585604968041) 2077762192 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6932696906900110496) 1470546647 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-603733315817883461) 1792634937 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10459691929383316010) 2033860340 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1670104767684754326) 904137334 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5360843982717284121) 452101504 2147483647).mpr (by norm_num)
theorem First06Slot1Cell25 : (word 1835771751 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 114594540 813011771 2077762192 1470546647 1792634937 2033860340 904137334 452101504) = (word 644154659 1772356883 1149091764 1204428899 1619261583 197873696 1478948527 1076808790) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-2270071809747002955) 644154659 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22707930057997711592) 1772356883 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1730114065993862285) 1149091764 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14152642251183459863) 1204428899 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-31537410644635961) 1619261583 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15275312942385573820) 197873696 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3624671004242747529) 1478948527 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13276282564448953094) 1076808790 2147483647).mpr (by norm_num)
theorem First06Slot1Cell24 : (word 510618182 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 644154659 1772356883 1149091764 1204428899 1619261583 197873696 1478948527 1076808790) = (word 1296719324 853934551 566702780 2145513993 1630563770 2044309161 1250944289 1348016219) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-2587348288712043268) 1296719324 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (23059122800348435915) 853934551 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2738775714089338555) 566702780 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12579050964570237342) 2145513993 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-415554800076644478) 1630563770 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17069942902505894244) 2044309161 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3741349459913081371) 1250944289 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10408770551646672131) 1348016219 2147483647).mpr (by norm_num)
theorem First06Slot1Cell23 : (word 25145271 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1296719324 853934551 566702780 2145513993 1630563770 2044309161 1250944289 1348016219) = (word 1564802694 1756504156 1226519997 1092075657 867251202 1429543855 1124845049 631726862) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-10520024059360427309) 1564802694 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (23952818908591758480) 1756504156 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-495730307872483861) 1226519997 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16174064772586413079) 1092075657 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2818768705412021653) 867251202 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18618022717226752418) 1429543855 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-246812630887072887) 1124845049 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14269267113907201374) 631726862 2147483647).mpr (by norm_num)
theorem First06Slot1Cell22 : (word 1255593683 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1564802694 1756504156 1226519997 1092075657 867251202 1429543855 1124845049 631726862) = (word 1093576566 1432716750 1515276586 851392357 1124779016 1401713530 1143924201 361765709) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-2096567298262324950) 1093576566 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20887188637414399741) 1432716750 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1371204544616352417) 1515276586 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13629513984585740767) 851392357 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (366571770290773470) 1124779016 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17261543920436891132) 1401713530 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2289839355556043875) 1143924201 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11116038938270623297) 361765709 2147483647).mpr (by norm_num)
theorem First06Slot1Cell21 : (word 326909168 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1093576566 1432716750 1515276586 851392357 1124779016 1401713530 1143924201 361765709) = (word 722399687 336646883 1299853388 1731889877 1680884430 126244305 460824408 1135308164) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (798242328264775537) 722399687 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20271810391063458452) 336646883 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2531008907505715690) 1299853388 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12686644664432493213) 1731889877 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1951011795745996038) 1680884430 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15700502534630116880) 126244305 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3764899486350468882) 460824408 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10457455921266867200) 1135308164 2147483647).mpr (by norm_num)
theorem First06Slot1Cell20 : (word 453987246 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 722399687 336646883 1299853388 1731889877 1680884430 126244305 460824408 1135308164) = (word 809768029 1893996196 1001277711 200955576 1418165269 307605818 1305196510 998736246) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-5427208426660382979) 809768029 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17825937854977486480) 1893996196 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3047612261286261414) 1001277711 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9501814511175197389) 200955576 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1188217178801682805) 1418165269 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11590369435334158856) 307605818 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2641021808244826415) 1305196510 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9856850971797380604) 998736246 2147483647).mpr (by norm_num)
theorem First06Slot1Cell19 : (word 1426267488 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 809768029 1893996196 1001277711 200955576 1418165269 307605818 1305196510 998736246) = (word 1578940426 221820262 476212205 493580824 1696103004 844579644 1602510775 480128502) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (246387869915416350) 1578940426 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19168807245184902176) 221820262 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2925236635974065531) 476212205 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10965400796733216315) 493580824 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (709401740363423773) 1696103004 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15514131708902160906) 844579644 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4467281039840407255) 1602510775 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8023552084574693820) 480128502 2147483647).mpr (by norm_num)
theorem First06Slot1Cell18 : (word 1760040689 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1578940426 221820262 476212205 493580824 1696103004 844579644 1602510775 480128502) = (word 2107635513 1200952882 1619433343 235074355 1937993417 1829055149 1165526586 1251729851) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (3329947611115504590) 2107635513 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17607715260475555508) 1200952882 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5616009189117030986) 1619433343 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10374710231531664183) 235074355 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6311501998643839879) 1937993417 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13509654945322584954) 1829055149 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5070807077597365730) 1165526586 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7602420148348743689) 1251729851 2147483647).mpr (by norm_num)
theorem First06Slot1Cell17 : (word 1485302326 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 2107635513 1200952882 1619433343 235074355 1937993417 1829055149 1165526586 1251729851) = (word 1081317828 1968926743 833636633 351302246 1266352887 657756540 2072689629 511947934) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (359241122217396729) 1081317828 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (23856158331243019484) 1968926743 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4649120239083474085) 833636633 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15550719894836342702) 351302246 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3224253874680188757) 1266352887 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19824111962107267040) 657756540 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5993830165274034766) 2072689629 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12335664954616154309) 511947934 2147483647).mpr (by norm_num)
theorem First06Slot1Cell16 : (word 2046787351 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1081317828 1968926743 833636633 351302246 1266352887 657756540 2072689629 511947934) = (word 251168711 297494332 347577107 1960722930 564764065 2010360674 1213168356 1557165738) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (3380876539009824045) 251168711 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22118434484624980292) 297494332 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3653624825044208187) 347577107 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12641157016090406727) 1960722930 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3727589084096594069) 564764065 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17832351729469960329) 2010360674 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4963199017145980024) 1213168356 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8669493258041164362) 1557165738 2147483647).mpr (by norm_num)
theorem First06Slot1Cell15 : (word 18622866 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 251168711 297494332 347577107 1960722930 564764065 2010360674 1213168356 1557165738) = (word 738309810 900852661 1321149401 57322306 1480079002 95658556 1413936723 271934046) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-13563434523903412638) 738309810 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19651878128126455198) 900852661 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4357238601840382285) 1321149401 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12280071735026615011) 57322306 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-6271660944451237015) 1480079002 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14703172308870844312) 95658556 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2869416241243921391) 1413936723 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11898169237085605528) 271934046 2147483647).mpr (by norm_num)
theorem First06Slot1Cell14 : (word 1547692560 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 738309810 900852661 1321149401 57322306 1480079002 95658556 1413936723 271934046) = (word 1629181135 1041196308 1546574416 1226866482 1538869143 1350844886 1708783712 581261837) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (6698128563229574125) 1629181135 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17107734000895107635) 1041196308 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6033919232703809322) 1546574416 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8452824866536788052) 1226866482 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5714826662665453170) 1538869143 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12161070639418615603) 1350844886 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6811960553255736399) 1708783712 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6268822802059931596) 581261837 2147483647).mpr (by norm_num)
theorem First06Slot1Cell13 : (word 1075181556 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1629181135 1041196308 1546574416 1226866482 1538869143 1350844886 1708783712 581261837) = (word 503422236 1366080977 139149375 646439081 966131561 301946157 192341668 1699032808) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1447908385982880537) 503422236 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (25290229720920283628) 1366080977 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4628780978386618545) 139149375 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14764741827369767864) 646439081 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4270223640493046747) 966131561 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18927225174747598625) 301946157 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5128152337472368608) 192341668 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12314562267511846048) 1699032808 2147483647).mpr (by norm_num)
theorem First06Slot1Cell12 : (word 1255326606 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 503422236 1366080977 139149375 646439081 966131561 301946157 192341668 1699032808) = (word 1213899026 1411582457 2046299357 664196657 1244868151 170146391 4436857 2107082581) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-10202729665785142725) 1213899026 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11522596143176487342) 1411582457 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1853547499375408095) 2046299357 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7870028077255289986) 664196657 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-6373598858083413246) 1244868151 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10400186635277464844) 170146391 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-856190071365743580) 4436857 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6657258584798190722) 2107082581 2147483647).mpr (by norm_num)
theorem First06Slot1Cell11 : (word 1235211450 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1213899026 1411582457 2046299357 664196657 1244868151 170146391 4436857 2107082581) = (word 954097238 296574626 622048145 998383745 902860337 1465427424 1244641060 1767744391) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-6899889358713583623) 954097238 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19236084682399728746) 296574626 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1810790046070031273) 622048145 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10526951268643218352) 998383745 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4450576715527762411) 902860337 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15102747391925234789) 1465427424 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3491814482202911129) 1244641060 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10463535379384483723) 1767744391 2147483647).mpr (by norm_num)
theorem First06Slot1Cell10 : (word 1221002383 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 954097238 296574626 622048145 998383745 902860337 1465427424 1244641060 1767744391) = (word 777575794 1662169098 2084967282 494372319 11650209 909056766 1543118960 155556033) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-8383917238196097518) 777575794 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19627434001138803087) 1662169098 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-766318278090221497) 2084967282 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11501637459926284595) 494372319 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2702254687487102650) 11650209 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15418212835749928246) 909056766 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (623629198944827785) 1543118960 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10402781291577172943) 155556033 2147483647).mpr (by norm_num)
theorem First06Slot1Cell9 : (word 1715622463 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 777575794 1662169098 2084967282 494372319 11650209 909056766 1543118960 155556033) = (word 840656843 1406551432 1574641498 78533333 1049940084 1248367196 1642372006 1048668501) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (4509159433358796432) 840656843 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20674211682556520842) 1406551432 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2123477598899726362) 1574641498 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10466374978141831589) 78533333 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2648255756978344779) 1049940084 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15505825266181672575) 1248367196 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4509003610599601628) 1642372006 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8872943841762302592) 1048668501 2147483647).mpr (by norm_num)
theorem First06Slot1Cell8 : (word 2057403693 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 840656843 1406551432 1574641498 78533333 1049940084 1248367196 1642372006 1048668501) = (word 228844775 56462202 1575844404 264962693 932843023 1037223274 1245908889 1823589011) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1179989034578186586) 228844775 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22440445557705316039) 56462202 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2354986188702501704) 1575844404 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12472272170180816792) 264962693 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1620412326834361653) 932843023 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17645198114196429058) 1037223274 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5035476631620147446) 1245908889 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9889880344854916869) 1823589011 2147483647).mpr (by norm_num)
theorem First06Slot1Cell7 : (word 2079981957 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 228844775 56462202 1575844404 264962693 932843023 1037223274 1245908889 1823589011) = (word 474375722 63612862 1846454137 1611061691 2043439080 1674420056 1406064061 821500218) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-3936744386728384898) 474375722 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20008805431432415915) 63612862 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (851142898235665296) 1846454137 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9478827499735464690) 1611061691 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1435283655640304212) 2043439080 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14179898618759832065) 1674420056 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3695802772876858280) 1406064061 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9288812128610164323) 821500218 2147483647).mpr (by norm_num)
theorem First06Slot1Cell6 : (word 1844022734 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 474375722 63612862 1846454137 1611061691 2043439080 1674420056 1406064061 821500218) = (word 623602088 544498486 1601541517 1411828483 307256056 1876068033 504983613 1082787750) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-1959183862071541672) 623602088 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (25091613886062641002) 544498486 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3544120857713907524) 1601541517 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14094569949216561566) 1411828483 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1974409195642115472) 307256056 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16398086341825338739) 1876068033 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4647388546596585911) 504983613 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13399165336832654304) 1082787750 2147483647).mpr (by norm_num)
theorem First06Slot1Cell5 : (word 1984543205 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 623602088 544498486 1601541517 1411828483 307256056 1876068033 504983613 1082787750) = (word 1908730722 82198550 1237037890 1904082890 1326873102 878565257 1321748105 677035964) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-7778084479311574876) 1908730722 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17939317041890311287) 82198550 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2028583637359155353) 1237037890 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11032254553940106663) 1904082890 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4002042921130216518) 1326873102 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13297321274709291272) 878565257 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-151899887921817901) 1321748105 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11358615004121591653) 677035964 2147483647).mpr (by norm_num)
theorem First06Slot1Cell4 : (word 299055347 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1908730722 82198550 1237037890 1904082890 1326873102 878565257 1321748105 677035964) = (word 230884091 1751031594 1748237506 1713937492 357778618 1268345481 15543830 1358047950) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-1344417628573946777) 230884091 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22153509018657388798) 1751031594 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4708906472493363656) 1748237506 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12283622491371878700) 1713937492 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3786981695517304102) 357778618 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15627097520333403578) 1268345481 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3540009683369321979) 15543830 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11476972432135643023) 1358047950 2147483647).mpr (by norm_num)
theorem First06Slot1Cell3 : (word 1508193421 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 230884091 1751031594 1748237506 1713937492 357778618 1268345481 15543830 1358047950) = (word 1841891676 1441797991 895619877 1650166554 431617063 581005250 1407529411 1004189520) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-11681091582806708433) 1841891676 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18128747101885274243) 1441797991 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3723596397287845494) 895619877 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11507987731287531355) 1650166554 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-8554894895764200621) 431617063 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13860910565664865870) 581005250 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1427455751965384537) 1407529411 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11920858471995272208) 1004189520 2147483647).mpr (by norm_num)
theorem First06Slot1Cell2 : (word 1783037129 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1841891676 1441797991 895619877 1650166554 431617063 581005250 1407529411 1004189520) = (word 607179911 137985990 66394270 1175946596 398728529 1473174737 517855553 2126137317) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4425150470788257191) 607179911 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21703013651378098150) 137985990 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1285565601154505321) 66394270 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12271705234345807769) 1175946596 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-314717297186942785) 398728529 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17387842136777609269) 1473174737 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1216314042878749414) 517855553 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10606662929284950122) 2126137317 2147483647).mpr (by norm_num)
theorem First06Slot1Cell1 : (word 948273933 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 607179911 137985990 66394270 1175946596 398728529 1473174737 517855553 2126137317) = (word 1485464297 1564981412 2063647407 733349495 1375630532 1003573889 1159313993 676927336) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-14878422282295840922) 1485464297 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13941660427131962380) 1564981412 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4475268425505606519) 2063647407 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9098442535053669350) 733349495 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-7682511031520068881) 1375630532 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11730631187972631723) 1003573889 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3120177181109261435) 1159313993 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9050646884819165343) 676927336 2147483647).mpr (by norm_num)
theorem First06Slot1Cell0 : (word 673806352 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1485464297 1564981412 2063647407 733349495 1375630532 1003573889 1159313993 676927336) = (word 802630262 673478568 1360062579 783510725 1777487646 1563439085 44204206 1744459693) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (2245288836295126492) 802630262 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (23299917261730519305) 673478568 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4548610310496392830) 1360062579 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13488338130391205025) 783510725 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2927100118357508869) 1777487646 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17822952117938192095) 1563439085 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5825630338397825234) 44204206 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11369152514171316152) 1744459693 2147483647).mpr (by norm_num)
def First06Slot1Tail29 : List WideExact := []
theorem First06Slot1Horner29 : horner PinnedGamma First06Slot1Tail29 = (word 0 0 0 0 0 0 0 0) := by rfl
def First06Slot1Tail28 : List WideExact := (word 239528923 2027559923 200181794 356803571 0 0 0 0) :: First06Slot1Tail29
theorem First06Slot1Horner28 : horner PinnedGamma First06Slot1Tail28 = (word 239528923 2027559923 200181794 356803571 0 0 0 0) := by
  rw [First06Slot1Tail28]
  exact horner_step _ _ _ _ _ First06Slot1Horner29 First06Slot1Cell28
def First06Slot1Tail27 : List WideExact := (word 1055980119 1880830128 124847968 1413317110 0 0 0 0) :: First06Slot1Tail28
theorem First06Slot1Horner27 : horner PinnedGamma First06Slot1Tail27 = (word 1360658981 1241590539 534612113 317561164 498643272 81325874 516824963 957584414) := by
  rw [First06Slot1Tail27]
  exact horner_step _ _ _ _ _ First06Slot1Horner28 First06Slot1Cell27
def First06Slot1Tail26 : List WideExact := (word 108774779 1965366767 457295082 1227742854 0 0 0 0) :: First06Slot1Tail27
theorem First06Slot1Horner26 : horner PinnedGamma First06Slot1Tail26 = (word 114594540 813011771 2077762192 1470546647 1792634937 2033860340 904137334 452101504) := by
  rw [First06Slot1Tail26]
  exact horner_step _ _ _ _ _ First06Slot1Horner27 First06Slot1Cell26
def First06Slot1Tail25 : List WideExact := (word 1835771751 0 0 0 0 0 0 0) :: First06Slot1Tail26
theorem First06Slot1Horner25 : horner PinnedGamma First06Slot1Tail25 = (word 644154659 1772356883 1149091764 1204428899 1619261583 197873696 1478948527 1076808790) := by
  rw [First06Slot1Tail25]
  exact horner_step _ _ _ _ _ First06Slot1Horner26 First06Slot1Cell25
def First06Slot1Tail24 : List WideExact := (word 510618182 0 0 0 0 0 0 0) :: First06Slot1Tail25
theorem First06Slot1Horner24 : horner PinnedGamma First06Slot1Tail24 = (word 1296719324 853934551 566702780 2145513993 1630563770 2044309161 1250944289 1348016219) := by
  rw [First06Slot1Tail24]
  exact horner_step _ _ _ _ _ First06Slot1Horner25 First06Slot1Cell24
def First06Slot1Tail23 : List WideExact := (word 25145271 0 0 0 0 0 0 0) :: First06Slot1Tail24
theorem First06Slot1Horner23 : horner PinnedGamma First06Slot1Tail23 = (word 1564802694 1756504156 1226519997 1092075657 867251202 1429543855 1124845049 631726862) := by
  rw [First06Slot1Tail23]
  exact horner_step _ _ _ _ _ First06Slot1Horner24 First06Slot1Cell23
def First06Slot1Tail22 : List WideExact := (word 1255593683 0 0 0 0 0 0 0) :: First06Slot1Tail23
theorem First06Slot1Horner22 : horner PinnedGamma First06Slot1Tail22 = (word 1093576566 1432716750 1515276586 851392357 1124779016 1401713530 1143924201 361765709) := by
  rw [First06Slot1Tail22]
  exact horner_step _ _ _ _ _ First06Slot1Horner23 First06Slot1Cell22
def First06Slot1Tail21 : List WideExact := (word 326909168 0 0 0 0 0 0 0) :: First06Slot1Tail22
theorem First06Slot1Horner21 : horner PinnedGamma First06Slot1Tail21 = (word 722399687 336646883 1299853388 1731889877 1680884430 126244305 460824408 1135308164) := by
  rw [First06Slot1Tail21]
  exact horner_step _ _ _ _ _ First06Slot1Horner22 First06Slot1Cell21
def First06Slot1Tail20 : List WideExact := (word 453987246 0 0 0 0 0 0 0) :: First06Slot1Tail21
theorem First06Slot1Horner20 : horner PinnedGamma First06Slot1Tail20 = (word 809768029 1893996196 1001277711 200955576 1418165269 307605818 1305196510 998736246) := by
  rw [First06Slot1Tail20]
  exact horner_step _ _ _ _ _ First06Slot1Horner21 First06Slot1Cell20
def First06Slot1Tail19 : List WideExact := (word 1426267488 0 0 0 0 0 0 0) :: First06Slot1Tail20
theorem First06Slot1Horner19 : horner PinnedGamma First06Slot1Tail19 = (word 1578940426 221820262 476212205 493580824 1696103004 844579644 1602510775 480128502) := by
  rw [First06Slot1Tail19]
  exact horner_step _ _ _ _ _ First06Slot1Horner20 First06Slot1Cell19
def First06Slot1Tail18 : List WideExact := (word 1760040689 0 0 0 0 0 0 0) :: First06Slot1Tail19
theorem First06Slot1Horner18 : horner PinnedGamma First06Slot1Tail18 = (word 2107635513 1200952882 1619433343 235074355 1937993417 1829055149 1165526586 1251729851) := by
  rw [First06Slot1Tail18]
  exact horner_step _ _ _ _ _ First06Slot1Horner19 First06Slot1Cell18
def First06Slot1Tail17 : List WideExact := (word 1485302326 0 0 0 0 0 0 0) :: First06Slot1Tail18
theorem First06Slot1Horner17 : horner PinnedGamma First06Slot1Tail17 = (word 1081317828 1968926743 833636633 351302246 1266352887 657756540 2072689629 511947934) := by
  rw [First06Slot1Tail17]
  exact horner_step _ _ _ _ _ First06Slot1Horner18 First06Slot1Cell17
def First06Slot1Tail16 : List WideExact := (word 2046787351 0 0 0 0 0 0 0) :: First06Slot1Tail17
theorem First06Slot1Horner16 : horner PinnedGamma First06Slot1Tail16 = (word 251168711 297494332 347577107 1960722930 564764065 2010360674 1213168356 1557165738) := by
  rw [First06Slot1Tail16]
  exact horner_step _ _ _ _ _ First06Slot1Horner17 First06Slot1Cell16
def First06Slot1Tail15 : List WideExact := (word 18622866 0 0 0 0 0 0 0) :: First06Slot1Tail16
theorem First06Slot1Horner15 : horner PinnedGamma First06Slot1Tail15 = (word 738309810 900852661 1321149401 57322306 1480079002 95658556 1413936723 271934046) := by
  rw [First06Slot1Tail15]
  exact horner_step _ _ _ _ _ First06Slot1Horner16 First06Slot1Cell15
def First06Slot1Tail14 : List WideExact := (word 1547692560 0 0 0 0 0 0 0) :: First06Slot1Tail15
theorem First06Slot1Horner14 : horner PinnedGamma First06Slot1Tail14 = (word 1629181135 1041196308 1546574416 1226866482 1538869143 1350844886 1708783712 581261837) := by
  rw [First06Slot1Tail14]
  exact horner_step _ _ _ _ _ First06Slot1Horner15 First06Slot1Cell14
def First06Slot1Tail13 : List WideExact := (word 1075181556 0 0 0 0 0 0 0) :: First06Slot1Tail14
theorem First06Slot1Horner13 : horner PinnedGamma First06Slot1Tail13 = (word 503422236 1366080977 139149375 646439081 966131561 301946157 192341668 1699032808) := by
  rw [First06Slot1Tail13]
  exact horner_step _ _ _ _ _ First06Slot1Horner14 First06Slot1Cell13
def First06Slot1Tail12 : List WideExact := (word 1255326606 0 0 0 0 0 0 0) :: First06Slot1Tail13
theorem First06Slot1Horner12 : horner PinnedGamma First06Slot1Tail12 = (word 1213899026 1411582457 2046299357 664196657 1244868151 170146391 4436857 2107082581) := by
  rw [First06Slot1Tail12]
  exact horner_step _ _ _ _ _ First06Slot1Horner13 First06Slot1Cell12
def First06Slot1Tail11 : List WideExact := (word 1235211450 0 0 0 0 0 0 0) :: First06Slot1Tail12
theorem First06Slot1Horner11 : horner PinnedGamma First06Slot1Tail11 = (word 954097238 296574626 622048145 998383745 902860337 1465427424 1244641060 1767744391) := by
  rw [First06Slot1Tail11]
  exact horner_step _ _ _ _ _ First06Slot1Horner12 First06Slot1Cell11
def First06Slot1Tail10 : List WideExact := (word 1221002383 0 0 0 0 0 0 0) :: First06Slot1Tail11
theorem First06Slot1Horner10 : horner PinnedGamma First06Slot1Tail10 = (word 777575794 1662169098 2084967282 494372319 11650209 909056766 1543118960 155556033) := by
  rw [First06Slot1Tail10]
  exact horner_step _ _ _ _ _ First06Slot1Horner11 First06Slot1Cell10
def First06Slot1Tail9 : List WideExact := (word 1715622463 0 0 0 0 0 0 0) :: First06Slot1Tail10
theorem First06Slot1Horner9 : horner PinnedGamma First06Slot1Tail9 = (word 840656843 1406551432 1574641498 78533333 1049940084 1248367196 1642372006 1048668501) := by
  rw [First06Slot1Tail9]
  exact horner_step _ _ _ _ _ First06Slot1Horner10 First06Slot1Cell9
def First06Slot1Tail8 : List WideExact := (word 2057403693 0 0 0 0 0 0 0) :: First06Slot1Tail9
theorem First06Slot1Horner8 : horner PinnedGamma First06Slot1Tail8 = (word 228844775 56462202 1575844404 264962693 932843023 1037223274 1245908889 1823589011) := by
  rw [First06Slot1Tail8]
  exact horner_step _ _ _ _ _ First06Slot1Horner9 First06Slot1Cell8
def First06Slot1Tail7 : List WideExact := (word 2079981957 0 0 0 0 0 0 0) :: First06Slot1Tail8
theorem First06Slot1Horner7 : horner PinnedGamma First06Slot1Tail7 = (word 474375722 63612862 1846454137 1611061691 2043439080 1674420056 1406064061 821500218) := by
  rw [First06Slot1Tail7]
  exact horner_step _ _ _ _ _ First06Slot1Horner8 First06Slot1Cell7
def First06Slot1Tail6 : List WideExact := (word 1844022734 0 0 0 0 0 0 0) :: First06Slot1Tail7
theorem First06Slot1Horner6 : horner PinnedGamma First06Slot1Tail6 = (word 623602088 544498486 1601541517 1411828483 307256056 1876068033 504983613 1082787750) := by
  rw [First06Slot1Tail6]
  exact horner_step _ _ _ _ _ First06Slot1Horner7 First06Slot1Cell6
def First06Slot1Tail5 : List WideExact := (word 1984543205 0 0 0 0 0 0 0) :: First06Slot1Tail6
theorem First06Slot1Horner5 : horner PinnedGamma First06Slot1Tail5 = (word 1908730722 82198550 1237037890 1904082890 1326873102 878565257 1321748105 677035964) := by
  rw [First06Slot1Tail5]
  exact horner_step _ _ _ _ _ First06Slot1Horner6 First06Slot1Cell5
def First06Slot1Tail4 : List WideExact := (word 299055347 0 0 0 0 0 0 0) :: First06Slot1Tail5
theorem First06Slot1Horner4 : horner PinnedGamma First06Slot1Tail4 = (word 230884091 1751031594 1748237506 1713937492 357778618 1268345481 15543830 1358047950) := by
  rw [First06Slot1Tail4]
  exact horner_step _ _ _ _ _ First06Slot1Horner5 First06Slot1Cell4
def First06Slot1Tail3 : List WideExact := (word 1508193421 0 0 0 0 0 0 0) :: First06Slot1Tail4
theorem First06Slot1Horner3 : horner PinnedGamma First06Slot1Tail3 = (word 1841891676 1441797991 895619877 1650166554 431617063 581005250 1407529411 1004189520) := by
  rw [First06Slot1Tail3]
  exact horner_step _ _ _ _ _ First06Slot1Horner4 First06Slot1Cell3
def First06Slot1Tail2 : List WideExact := (word 1783037129 0 0 0 0 0 0 0) :: First06Slot1Tail3
theorem First06Slot1Horner2 : horner PinnedGamma First06Slot1Tail2 = (word 607179911 137985990 66394270 1175946596 398728529 1473174737 517855553 2126137317) := by
  rw [First06Slot1Tail2]
  exact horner_step _ _ _ _ _ First06Slot1Horner3 First06Slot1Cell2
def First06Slot1Tail1 : List WideExact := (word 948273933 0 0 0 0 0 0 0) :: First06Slot1Tail2
theorem First06Slot1Horner1 : horner PinnedGamma First06Slot1Tail1 = (word 1485464297 1564981412 2063647407 733349495 1375630532 1003573889 1159313993 676927336) := by
  rw [First06Slot1Tail1]
  exact horner_step _ _ _ _ _ First06Slot1Horner2 First06Slot1Cell1
def First06Slot1Tail0 : List WideExact := (word 673806352 0 0 0 0 0 0 0) :: First06Slot1Tail1
theorem First06Slot1Horner0 : horner PinnedGamma First06Slot1Tail0 = (word 802630262 673478568 1360062579 783510725 1777487646 1563439085 44204206 1744459693) := by
  rw [First06Slot1Tail0]
  exact horner_step _ _ _ _ _ First06Slot1Horner1 First06Slot1Cell0
theorem First06Slot1Spine : List.ofFn First06Slot1 = First06Slot1Tail0 := by rfl
attribute [local irreducible] PinnedGamma word
theorem First06Slot1Actual : TwoFoldExtraction.batchedWord
    (LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
      (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2) PinnedGamma
    (AspisR1.childIndex (⟨190760,by omega⟩ : Fin 262144) 1) = (word 802630262 673478568 1360062579 783510725 1777487646 1563439085 44204206 1744459693) := by
  rw [first_batched_horner,First06Word1,First06Slot1Spine,First06Slot1Horner0]
#print axioms First06Slot1Actual
end AspisRefine.PinnedArithmetic
