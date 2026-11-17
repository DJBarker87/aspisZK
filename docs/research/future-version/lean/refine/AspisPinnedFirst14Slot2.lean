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
theorem First14Slot2Cell28 : (word 409054939 220474254 1291879999 751219431 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 0 0 0 0 0 0 0 0) = (word 409054939 220474254 1291879999 751219431 0 0 0 0) := by
  exact horner_zero_cell _ _
theorem First14Slot2Cell27 : (word 331481330 1148859940 718054579 1395347343 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 409054939 220474254 1291879999 751219431 0 0 0 0) = (word 368538930 113105533 1236622334 358849705 1235834232 1502661699 894598735 1500083096) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (827892200833347086) 368538930 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6912275630992338523) 113105533 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1608785084021620985) 1236622334 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2882673361796791388) 358849705 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (574657852702336237) 1235834232 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3957113344111661317) 1502661699 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1675799228587129157) 894598735 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3901112977107083373) 1500083096 2147483647).mpr (by norm_num)
theorem First14Slot2Cell26 : (word 1163670079 1506828888 569559494 172032925 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 368538930 113105533 1236622334 358849705 1235834232 1502661699 894598735 1500083096) = (word 1135602081 110206149 872329609 317625805 624223852 297013254 57399095 1406965304) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4593147353607950336) 1135602081 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17579676626262851393) 110206149 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (546838404282788934) 872329609 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10064498084137010797) 317625805 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1424134085173052612) 624223852 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12975275428751159168) 297013254 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2794606944769996491) 57399095 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9347669776877053425) 1406965304 2147483647).mpr (by norm_num)
theorem First14Slot2Cell25 : (word 955318940 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1135602081 110206149 872329609 317625805 624223852 297013254 57399095 1406965304) = (word 821161056 1026758861 100584973 1592610006 758851565 1262164063 1525417564 1267561693) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4545990588719226601) 821161056 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10092271173025215097) 1026758861 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1272633289310221205) 100584973 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5504758257591493605) 1592610006 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1615365410007219074) 758851565 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8216431850985215461) 1262164063 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1695760366742203449) 1525417564 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5654607273857322534) 1267561693 2147483647).mpr (by norm_num)
theorem First14Slot2Cell24 : (word 1973616432 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 821161056 1026758861 100584973 1592610006 758851565 1262164063 1525417564 1267561693) = (word 520651727 1255021208 1332022661 1346177488 20873763 1030057131 599666480 1875540519) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-9003254447120548799) 520651727 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19861112863276689597) 1255021208 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1760455653802780748) 1332022661 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12261704877765845648) 1346177488 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3236478181387857496) 20873763 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15843028373043015661) 1030057131 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1031546387019349213) 599666480 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10366191872066601210) 1875540519 2147483647).mpr (by norm_num)
theorem First14Slot2Cell23 : (word 747905896 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 520651727 1255021208 1332022661 1346177488 20873763 1030057131 599666480 1875540519) = (word 1271849216 1853194936 1403425578 1938842906 86630610 1299421822 1598640820 1596584420) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-11708506147013471840) 1271849216 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18923434253481569362) 1853194936 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3627158962097154333) 1403425578 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10555598417966816109) 1938842906 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-7680423126800887524) 86630610 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14876463466462050579) 1299421822 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1244088567755367775) 1598640820 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10803746889691608262) 1596584420 2147483647).mpr (by norm_num)
theorem First14Slot2Cell22 : (word 956120260 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1271849216 1853194936 1403425578 1938842906 86630610 1299421822 1598640820 1596584420) = (word 292404852 696261267 1076819527 285115209 1016366125 737188339 1210661082 903885964) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-9463798782352550870) 292404852 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (26881268777713218430) 696261267 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2172997725187012066) 1076819527 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15105509819219142906) 285115209 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4778292669238193174) 1016366125 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21222346529765245562) 737188339 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-261715686275099926) 1210661082 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13879999457931616410) 903885964 2147483647).mpr (by norm_num)
theorem First14Slot2Cell21 : (word 557107484 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 292404852 696261267 1076819527 285115209 1016366125 737188339 1210661082 903885964) = (word 1904725179 1597998219 1751262961 697850138 719602069 610434616 1707364178 1591659239) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-409179749783227811) 1904725179 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16579761192488221340) 1597998219 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1768366748270929553) 1751262961 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8713469663528315932) 697850138 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (637793815573329252) 719602069 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12155922096026646714) 610434616 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3551917969362545196) 1707364178 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7331018345734784566) 1591659239 2147483647).mpr (by norm_num)
theorem First14Slot2Cell20 : (word 770293744 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1904725179 1597998219 1751262961 697850138 719602069 610434616 1707364178 1591659239) = (word 1510658033 962124517 211823295 1254812403 512928172 1149974766 1167799487 1578088323) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-1179430203906643203) 1510658033 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (26228025409570571924) 962124517 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3134991136710244118) 211823295 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13597187312355448653) 1254812403 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1034035274434176631) 512928172 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20957080030021564009) 1149974766 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4786854310765825914) 1167799487 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11512329462113350196) 1578088323 2147483647).mpr (by norm_num)
theorem First14Slot2Cell19 : (word 1690879328 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1510658033 962124517 211823295 1254812403 512928172 1149974766 1167799487 1578088323) = (word 1638225620 518816080 702835074 1650244469 1291064740 406220045 1224380836 316874688) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-9140312173818992172) 1638225620 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18375414425640719660) 518816080 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1324086915084542572) 702835074 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11531213660283111422) 1650244469 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3224700340415433371) 1291064740 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15755083200473060261) 406220045 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-805131331451003135) 1224380836 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9823787408795691659) 316874688 2147483647).mpr (by norm_num)
theorem First14Slot2Cell18 : (word 1628777929 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1638225620 518816080 702835074 1650244469 1291064740 406220045 1224380836 316874688) = (word 133766631 992942998 728586250 281897932 680067943 1718196492 381369027 1975814294) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-127619081787152471) 133766631 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18117677886240539515) 992942998 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4499271825830451267) 728586250 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10395889763277221496) 281897932 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3799938568488538985) 680067943 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13099025618439728190) 1718196492 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2994301771551043473) 381369027 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8931734332114779770) 1975814294 2147483647).mpr (by norm_num)
theorem First14Slot2Cell17 : (word 2116473407 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 133766631 992942998 728586250 281897932 680067943 1718196492 381369027 1975814294) = (word 2005027719 1781440002 544908379 1017216252 2031589833 1113709519 1369866317 583869004) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-11285126075224690614) 2005027719 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14515685975877383942) 1781440002 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4048178120554533513) 544908379 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9968283898258690610) 1017216252 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-7482750457047695978) 2031589833 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12672678789531373406) 1113709519 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-920552025359160657) 1369866317 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8996302783814209243) 583869004 2147483647).mpr (by norm_num)
theorem First14Slot2Cell16 : (word 460695506 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 2005027719 1781440002 544908379 1017216252 2031589833 1113709519 1369866317 583869004) = (word 1936506793 2062741921 339595765 1083088548 500466240 1071929867 492001911 2120332081) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-301227243612858156) 1936506793 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21485243648115022614) 2062741921 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4398455987282438431) 339595765 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14904348657366129243) 1083088548 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3288819530981968479) 500466240 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18111917635098603462) 1071929867 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3897119141846886410) 492001911 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10805713697473199225) 2120332081 2147483647).mpr (by norm_num)
theorem First14Slot2Cell15 : (word 1912038115 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1936506793 2062741921 339595765 1083088548 500466240 1071929867 492001911 2120332081) = (word 1369514951 812442716 1541221535 559693984 1606142402 1460256431 1150743796 1282346547) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-13005121970854422823) 1369514951 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18081962321022603901) 812442716 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2778694368519979971) 1541221535 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12863646879695670080) 559693984 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-7088808251164406564) 1606142402 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17532231867672805039) 1460256431 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1808388079543102538) 1150743796 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10696254883189594087) 1282346547 2147483647).mpr (by norm_num)
theorem First14Slot2Cell14 : (word 302997978 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1369514951 812442716 1541221535 559693984 1606142402 1460256431 1150743796 1282346547) = (word 935567639 763708986 1679481353 1039614708 1924939052 85237721 467622093 289425567) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-1566812541886103423) 935567639 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22269538226984890407) 763708986 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3237046750858592332) 1679481353 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13353545774740577454) 1039614708 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1425835781681385727) 1924939052 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17303091469922517965) 85237721 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4708780162667082644) 467622093 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11384465454098860694) 289425567 2147483647).mpr (by norm_num)
theorem First14Slot2Cell13 : (word 538473353 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 935567639 763708986 1679481353 1039614708 1924939052 85237721 467622093 289425567) = (word 1666372967 1694774586 674765726 2108158151 1112568111 649897409 1593908647 1502203703) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (2503401944733128651) 1666372967 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16520737563745013414) 1694774586 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6077267883611293115) 674765726 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9219509050889429889) 2108158151 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3416645603021272841) 1112568111 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10893316578382903890) 649897409 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5636433298320251189) 1593908647 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8431013418722908964) 1502203703 2147483647).mpr (by norm_num)
theorem First14Slot2Cell12 : (word 127629591 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1666372967 1694774586 674765726 2108158151 1112568111 649897409 1593908647 1502203703) = (word 1622864175 861262597 243272952 903882993 1506978498 453314247 219738301 935016460) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-8521210750281332415) 1622864175 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (25628779104320775522) 861262597 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (732513907107379695) 243272952 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14980318414492833913) 903882993 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2443757898251723652) 1506978498 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20239719477891115904) 453314247 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (690164060686190496) 219738301 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12889872027677567848) 935016460 2147483647).mpr (by norm_num)
theorem First14Slot2Cell11 : (word 1173422486 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1622864175 861262597 243272952 903882993 1506978498 453314247 219738301 935016460) = (word 1932045381 2113453248 477343208 194728504 904316500 1015610077 1708396000 305308643) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4549101831851344818) 1932045381 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11993435691579490383) 2113453248 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2512760924238344297) 477343208 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8936749147031070262) 194728504 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-274980471878147867) 904316500 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10502993410666051875) 1015610077 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1443474771907153040) 1708396000 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7193343859328998304) 305308643 2147483647).mpr (by norm_num)
theorem First14Slot2Cell10 : (word 2040583689 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1932045381 2113453248 477343208 194728504 904316500 1015610077 1708396000 305308643) = (word 356184919 1324794804 195609175 2146844223 2013395812 574934214 640584344 665763367) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (3325346629945323790) 356184919 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18805650882358711298) 1324794804 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3227284204963595921) 195609175 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12498583949159593594) 2146844223 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4188429515594229372) 2013395812 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17148005149228197146) 574934214 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3787119656592044049) 640584344 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7939058979891860989) 665763367 2147483647).mpr (by norm_num)
theorem First14Slot2Cell9 : (word 1842738905 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 356184919 1324794804 195609175 2146844223 2013395812 574934214 640584344 665763367) = (word 857542887 87396970 1827426751 633138729 723606647 1846521535 1033814512 720644039) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-8344740348199042258) 857542887 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16762769564838850096) 87396970 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (591715769021099273) 1827426751 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11669765211066614500) 633138729 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3146628809219407634) 723606647 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12080289930828582749) 1846521535 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-195862531333525041) 1033814512 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10086778590302390374) 720644039 2147483647).mpr (by norm_num)
theorem First14Slot2Cell8 : (word 2090283408 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 857542887 87396970 1827426751 633138729 723606647 1846521535 1033814512 720644039) = (word 1164391728 800132610 80850283 1261972750 585767518 405436449 1589485798 214850513) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-143478305471680843) 1164391728 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18913572015384038122) 800132610 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1778471108131217745) 80850283 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10700531914679800546) 1261972750 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1796796155679152435) 585767518 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13600192369125182032) 405436449 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3654341175291148550) 1589485798 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10172022130678025047) 214850513 2147483647).mpr (by norm_num)
theorem First14Slot2Cell7 : (word 518207139 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1164391728 800132610 80850283 1261972750 585767518 405436449 1589485798 214850513) = (word 1858220487 1242134081 1879286674 1084757503 944317259 854307496 858136259 1292349763) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-406068638730716075) 1858220487 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15501511377403025743) 1242134081 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2030294514927241053) 1879286674 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8744117345786881330) 1084757503 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2638335696683573918) 944317259 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11946783289568965232) 854307496 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1288322904377002253) 858136259 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6684367792625444627) 1292349763 2147483647).mpr (by norm_num)
theorem First14Slot2Cell6 : (word 2121000067 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1858220487 1242134081 1879286674 1084757503 944317259 854307496 858136259 1292349763) = (word 1710058225 2070441704 2065801902 2025882486 666953759 615117009 843880383 1182890265) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-2756466553247544730) 1710058225 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22517570972464936934) 2070441704 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2938551783499364384) 2065801902 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12778217406851305829) 2025882486 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (121489756237441931) 666953759 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17632357417843196288) 615117009 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3801534892031414287) 843880383 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11686621553791010898) 1182890265 2147483647).mpr (by norm_num)
theorem First14Slot2Cell5 : (word 1835758788 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1710058225 2070441704 2065801902 2025882486 666953759 615117009 843880383 1182890265) = (word 1078265970 102734189 1640773189 649071976 1888297231 395666092 1221875316 1722810139) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-5854499035103903703) 1078265970 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (25362007698405569062) 102734189 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1356932490830454899) 1640773189 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14404449796458956762) 649071976 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2653523890055967513) 1888297231 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19477622246417665583) 395666092 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2072114439012815935) 1221875316 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13636302877050027177) 1722810139 2147483647).mpr (by norm_num)
theorem First14Slot2Cell4 : (word 1567225870 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1078265970 102734189 1640773189 649071976 1888297231 395666092 1221875316 1722810139) = (word 1321239778 1325959999 1190601478 949485119 163143134 82505550 442794822 1143600109) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-1508747963824811662) 1321239778 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22466403039924659754) 1325959999 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5061421532555481827) 1190601478 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10951657312017697187) 949485119 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1836357861358256736) 163143134 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15706883578232492160) 82505550 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6035529451345772327) 442794822 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10254978505767383727) 1143600109 2147483647).mpr (by norm_num)
theorem First14Slot2Cell3 : (word 357255843 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1321239778 1325959999 1190601478 949485119 163143134 82505550 442794822 1143600109) = (word 1900550891 316461968 1950726501 749562344 1425658497 173268387 127272188 114282651) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4546843424263020817) 1900550891 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14884539775665819500) 316461968 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (571938106180492299) 1950726501 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8017623520297403821) 749562344 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2468719320532836149) 1425658497 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12176941319781449318) 173268387 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1148826536350260656) 127272188 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7612567428350166301) 114282651 2147483647).mpr (by norm_num)
theorem First14Slot2Cell2 : (word 1982011199 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1900550891 316461968 1950726501 749562344 1425658497 173268387 127272188 114282651) = (word 633729971 923294346 1614166187 1595105068 1138187692 1018853602 1912343304 1554702884) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (5261007165354688361) 633729971 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14055621340617582656) 923294346 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7472961631082488485) 1614166187 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7869142451635208303) 1595105068 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5876689155496016478) 1138187692 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9729875411288689819) 1018853602 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6332616906091534331) 1912343304 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7521479256613293842) 1554702884 2147483647).mpr (by norm_num)
theorem First14Slot2Cell1 : (word 844731006 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 633729971 923294346 1614166187 1595105068 1138187692 1018853602 1912343304 1554702884) = (word 1767356469 648980777 26612057 1819135906 826459176 1286644163 553849658 733180188) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-5322454181992069127) 1767356469 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (27913567652144797021) 648980777 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1195429244229388344) 26612057 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14238872962994833558) 1819135906 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1280628421540565584) 826459176 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19820878168043868772) 1286644163 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3109364989206836546) 553849658 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13249561476625311020) 733180188 2147483647).mpr (by norm_num)
theorem First14Slot2Cell0 : (word 646400693 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1767356469 648980777 26612057 1819135906 826459176 1286644163 553849658 733180188) = (word 1054406070 168754152 81150227 875964584 421086556 1718923328 221648315 644039596) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-8008065824694882151) 1054406070 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14185606512823775223) 168754152 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-170216936828848159) 81150227 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10786577340601395908) 875964584 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1525307290583876823) 421086556 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12112303611888113746) 1718923328 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1469914507034594139) 221648315 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9394542092075861798) 644039596 2147483647).mpr (by norm_num)
def First14Slot2Tail29 : List WideExact := []
theorem First14Slot2Horner29 : horner PinnedGamma First14Slot2Tail29 = (word 0 0 0 0 0 0 0 0) := by rfl
def First14Slot2Tail28 : List WideExact := (word 409054939 220474254 1291879999 751219431 0 0 0 0) :: First14Slot2Tail29
theorem First14Slot2Horner28 : horner PinnedGamma First14Slot2Tail28 = (word 409054939 220474254 1291879999 751219431 0 0 0 0) := by
  rw [First14Slot2Tail28]
  exact horner_step _ _ _ _ _ First14Slot2Horner29 First14Slot2Cell28
def First14Slot2Tail27 : List WideExact := (word 331481330 1148859940 718054579 1395347343 0 0 0 0) :: First14Slot2Tail28
theorem First14Slot2Horner27 : horner PinnedGamma First14Slot2Tail27 = (word 368538930 113105533 1236622334 358849705 1235834232 1502661699 894598735 1500083096) := by
  rw [First14Slot2Tail27]
  exact horner_step _ _ _ _ _ First14Slot2Horner28 First14Slot2Cell27
def First14Slot2Tail26 : List WideExact := (word 1163670079 1506828888 569559494 172032925 0 0 0 0) :: First14Slot2Tail27
theorem First14Slot2Horner26 : horner PinnedGamma First14Slot2Tail26 = (word 1135602081 110206149 872329609 317625805 624223852 297013254 57399095 1406965304) := by
  rw [First14Slot2Tail26]
  exact horner_step _ _ _ _ _ First14Slot2Horner27 First14Slot2Cell26
def First14Slot2Tail25 : List WideExact := (word 955318940 0 0 0 0 0 0 0) :: First14Slot2Tail26
theorem First14Slot2Horner25 : horner PinnedGamma First14Slot2Tail25 = (word 821161056 1026758861 100584973 1592610006 758851565 1262164063 1525417564 1267561693) := by
  rw [First14Slot2Tail25]
  exact horner_step _ _ _ _ _ First14Slot2Horner26 First14Slot2Cell25
def First14Slot2Tail24 : List WideExact := (word 1973616432 0 0 0 0 0 0 0) :: First14Slot2Tail25
theorem First14Slot2Horner24 : horner PinnedGamma First14Slot2Tail24 = (word 520651727 1255021208 1332022661 1346177488 20873763 1030057131 599666480 1875540519) := by
  rw [First14Slot2Tail24]
  exact horner_step _ _ _ _ _ First14Slot2Horner25 First14Slot2Cell24
def First14Slot2Tail23 : List WideExact := (word 747905896 0 0 0 0 0 0 0) :: First14Slot2Tail24
theorem First14Slot2Horner23 : horner PinnedGamma First14Slot2Tail23 = (word 1271849216 1853194936 1403425578 1938842906 86630610 1299421822 1598640820 1596584420) := by
  rw [First14Slot2Tail23]
  exact horner_step _ _ _ _ _ First14Slot2Horner24 First14Slot2Cell23
def First14Slot2Tail22 : List WideExact := (word 956120260 0 0 0 0 0 0 0) :: First14Slot2Tail23
theorem First14Slot2Horner22 : horner PinnedGamma First14Slot2Tail22 = (word 292404852 696261267 1076819527 285115209 1016366125 737188339 1210661082 903885964) := by
  rw [First14Slot2Tail22]
  exact horner_step _ _ _ _ _ First14Slot2Horner23 First14Slot2Cell22
def First14Slot2Tail21 : List WideExact := (word 557107484 0 0 0 0 0 0 0) :: First14Slot2Tail22
theorem First14Slot2Horner21 : horner PinnedGamma First14Slot2Tail21 = (word 1904725179 1597998219 1751262961 697850138 719602069 610434616 1707364178 1591659239) := by
  rw [First14Slot2Tail21]
  exact horner_step _ _ _ _ _ First14Slot2Horner22 First14Slot2Cell21
def First14Slot2Tail20 : List WideExact := (word 770293744 0 0 0 0 0 0 0) :: First14Slot2Tail21
theorem First14Slot2Horner20 : horner PinnedGamma First14Slot2Tail20 = (word 1510658033 962124517 211823295 1254812403 512928172 1149974766 1167799487 1578088323) := by
  rw [First14Slot2Tail20]
  exact horner_step _ _ _ _ _ First14Slot2Horner21 First14Slot2Cell20
def First14Slot2Tail19 : List WideExact := (word 1690879328 0 0 0 0 0 0 0) :: First14Slot2Tail20
theorem First14Slot2Horner19 : horner PinnedGamma First14Slot2Tail19 = (word 1638225620 518816080 702835074 1650244469 1291064740 406220045 1224380836 316874688) := by
  rw [First14Slot2Tail19]
  exact horner_step _ _ _ _ _ First14Slot2Horner20 First14Slot2Cell19
def First14Slot2Tail18 : List WideExact := (word 1628777929 0 0 0 0 0 0 0) :: First14Slot2Tail19
theorem First14Slot2Horner18 : horner PinnedGamma First14Slot2Tail18 = (word 133766631 992942998 728586250 281897932 680067943 1718196492 381369027 1975814294) := by
  rw [First14Slot2Tail18]
  exact horner_step _ _ _ _ _ First14Slot2Horner19 First14Slot2Cell18
def First14Slot2Tail17 : List WideExact := (word 2116473407 0 0 0 0 0 0 0) :: First14Slot2Tail18
theorem First14Slot2Horner17 : horner PinnedGamma First14Slot2Tail17 = (word 2005027719 1781440002 544908379 1017216252 2031589833 1113709519 1369866317 583869004) := by
  rw [First14Slot2Tail17]
  exact horner_step _ _ _ _ _ First14Slot2Horner18 First14Slot2Cell17
def First14Slot2Tail16 : List WideExact := (word 460695506 0 0 0 0 0 0 0) :: First14Slot2Tail17
theorem First14Slot2Horner16 : horner PinnedGamma First14Slot2Tail16 = (word 1936506793 2062741921 339595765 1083088548 500466240 1071929867 492001911 2120332081) := by
  rw [First14Slot2Tail16]
  exact horner_step _ _ _ _ _ First14Slot2Horner17 First14Slot2Cell16
def First14Slot2Tail15 : List WideExact := (word 1912038115 0 0 0 0 0 0 0) :: First14Slot2Tail16
theorem First14Slot2Horner15 : horner PinnedGamma First14Slot2Tail15 = (word 1369514951 812442716 1541221535 559693984 1606142402 1460256431 1150743796 1282346547) := by
  rw [First14Slot2Tail15]
  exact horner_step _ _ _ _ _ First14Slot2Horner16 First14Slot2Cell15
def First14Slot2Tail14 : List WideExact := (word 302997978 0 0 0 0 0 0 0) :: First14Slot2Tail15
theorem First14Slot2Horner14 : horner PinnedGamma First14Slot2Tail14 = (word 935567639 763708986 1679481353 1039614708 1924939052 85237721 467622093 289425567) := by
  rw [First14Slot2Tail14]
  exact horner_step _ _ _ _ _ First14Slot2Horner15 First14Slot2Cell14
def First14Slot2Tail13 : List WideExact := (word 538473353 0 0 0 0 0 0 0) :: First14Slot2Tail14
theorem First14Slot2Horner13 : horner PinnedGamma First14Slot2Tail13 = (word 1666372967 1694774586 674765726 2108158151 1112568111 649897409 1593908647 1502203703) := by
  rw [First14Slot2Tail13]
  exact horner_step _ _ _ _ _ First14Slot2Horner14 First14Slot2Cell13
def First14Slot2Tail12 : List WideExact := (word 127629591 0 0 0 0 0 0 0) :: First14Slot2Tail13
theorem First14Slot2Horner12 : horner PinnedGamma First14Slot2Tail12 = (word 1622864175 861262597 243272952 903882993 1506978498 453314247 219738301 935016460) := by
  rw [First14Slot2Tail12]
  exact horner_step _ _ _ _ _ First14Slot2Horner13 First14Slot2Cell12
def First14Slot2Tail11 : List WideExact := (word 1173422486 0 0 0 0 0 0 0) :: First14Slot2Tail12
theorem First14Slot2Horner11 : horner PinnedGamma First14Slot2Tail11 = (word 1932045381 2113453248 477343208 194728504 904316500 1015610077 1708396000 305308643) := by
  rw [First14Slot2Tail11]
  exact horner_step _ _ _ _ _ First14Slot2Horner12 First14Slot2Cell11
def First14Slot2Tail10 : List WideExact := (word 2040583689 0 0 0 0 0 0 0) :: First14Slot2Tail11
theorem First14Slot2Horner10 : horner PinnedGamma First14Slot2Tail10 = (word 356184919 1324794804 195609175 2146844223 2013395812 574934214 640584344 665763367) := by
  rw [First14Slot2Tail10]
  exact horner_step _ _ _ _ _ First14Slot2Horner11 First14Slot2Cell10
def First14Slot2Tail9 : List WideExact := (word 1842738905 0 0 0 0 0 0 0) :: First14Slot2Tail10
theorem First14Slot2Horner9 : horner PinnedGamma First14Slot2Tail9 = (word 857542887 87396970 1827426751 633138729 723606647 1846521535 1033814512 720644039) := by
  rw [First14Slot2Tail9]
  exact horner_step _ _ _ _ _ First14Slot2Horner10 First14Slot2Cell9
def First14Slot2Tail8 : List WideExact := (word 2090283408 0 0 0 0 0 0 0) :: First14Slot2Tail9
theorem First14Slot2Horner8 : horner PinnedGamma First14Slot2Tail8 = (word 1164391728 800132610 80850283 1261972750 585767518 405436449 1589485798 214850513) := by
  rw [First14Slot2Tail8]
  exact horner_step _ _ _ _ _ First14Slot2Horner9 First14Slot2Cell8
def First14Slot2Tail7 : List WideExact := (word 518207139 0 0 0 0 0 0 0) :: First14Slot2Tail8
theorem First14Slot2Horner7 : horner PinnedGamma First14Slot2Tail7 = (word 1858220487 1242134081 1879286674 1084757503 944317259 854307496 858136259 1292349763) := by
  rw [First14Slot2Tail7]
  exact horner_step _ _ _ _ _ First14Slot2Horner8 First14Slot2Cell7
def First14Slot2Tail6 : List WideExact := (word 2121000067 0 0 0 0 0 0 0) :: First14Slot2Tail7
theorem First14Slot2Horner6 : horner PinnedGamma First14Slot2Tail6 = (word 1710058225 2070441704 2065801902 2025882486 666953759 615117009 843880383 1182890265) := by
  rw [First14Slot2Tail6]
  exact horner_step _ _ _ _ _ First14Slot2Horner7 First14Slot2Cell6
def First14Slot2Tail5 : List WideExact := (word 1835758788 0 0 0 0 0 0 0) :: First14Slot2Tail6
theorem First14Slot2Horner5 : horner PinnedGamma First14Slot2Tail5 = (word 1078265970 102734189 1640773189 649071976 1888297231 395666092 1221875316 1722810139) := by
  rw [First14Slot2Tail5]
  exact horner_step _ _ _ _ _ First14Slot2Horner6 First14Slot2Cell5
def First14Slot2Tail4 : List WideExact := (word 1567225870 0 0 0 0 0 0 0) :: First14Slot2Tail5
theorem First14Slot2Horner4 : horner PinnedGamma First14Slot2Tail4 = (word 1321239778 1325959999 1190601478 949485119 163143134 82505550 442794822 1143600109) := by
  rw [First14Slot2Tail4]
  exact horner_step _ _ _ _ _ First14Slot2Horner5 First14Slot2Cell4
def First14Slot2Tail3 : List WideExact := (word 357255843 0 0 0 0 0 0 0) :: First14Slot2Tail4
theorem First14Slot2Horner3 : horner PinnedGamma First14Slot2Tail3 = (word 1900550891 316461968 1950726501 749562344 1425658497 173268387 127272188 114282651) := by
  rw [First14Slot2Tail3]
  exact horner_step _ _ _ _ _ First14Slot2Horner4 First14Slot2Cell3
def First14Slot2Tail2 : List WideExact := (word 1982011199 0 0 0 0 0 0 0) :: First14Slot2Tail3
theorem First14Slot2Horner2 : horner PinnedGamma First14Slot2Tail2 = (word 633729971 923294346 1614166187 1595105068 1138187692 1018853602 1912343304 1554702884) := by
  rw [First14Slot2Tail2]
  exact horner_step _ _ _ _ _ First14Slot2Horner3 First14Slot2Cell2
def First14Slot2Tail1 : List WideExact := (word 844731006 0 0 0 0 0 0 0) :: First14Slot2Tail2
theorem First14Slot2Horner1 : horner PinnedGamma First14Slot2Tail1 = (word 1767356469 648980777 26612057 1819135906 826459176 1286644163 553849658 733180188) := by
  rw [First14Slot2Tail1]
  exact horner_step _ _ _ _ _ First14Slot2Horner2 First14Slot2Cell1
def First14Slot2Tail0 : List WideExact := (word 646400693 0 0 0 0 0 0 0) :: First14Slot2Tail1
theorem First14Slot2Horner0 : horner PinnedGamma First14Slot2Tail0 = (word 1054406070 168754152 81150227 875964584 421086556 1718923328 221648315 644039596) := by
  rw [First14Slot2Tail0]
  exact horner_step _ _ _ _ _ First14Slot2Horner1 First14Slot2Cell0
theorem First14Slot2Spine : List.ofFn First14Slot2 = First14Slot2Tail0 := by rfl
attribute [local irreducible] PinnedGamma word
theorem First14Slot2Actual : TwoFoldExtraction.batchedWord
    (LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
      (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2) PinnedGamma
    (AspisR1.childIndex (⟨214913,by omega⟩ : Fin 262144) 2) = (word 1054406070 168754152 81150227 875964584 421086556 1718923328 221648315 644039596) := by
  rw [first_batched_horner,First14Word2,First14Slot2Spine,First14Slot2Horner0]
#print axioms First14Slot2Actual
end AspisRefine.PinnedArithmetic
