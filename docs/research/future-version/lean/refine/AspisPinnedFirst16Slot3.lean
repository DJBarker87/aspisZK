import AspisPinnedFirst16Inputs
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft OraclePortStoredDecisionDraftC4
open AspisRefine.Pinned AspisRefine.PinnedCertificates
attribute [local irreducible] proofBytes words
theorem First16Slot3Cell28 : (word 996107283 974348495 2059760624 639500223 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 0 0 0 0 0 0 0 0) = (word 996107283 974348495 2059760624 639500223 0 0 0 0) := by
  exact horner_zero_cell _ _
theorem First16Slot3Cell27 : (word 585884150 1287364193 1545949233 1689036705 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 996107283 974348495 2059760624 639500223 0 0 0 0) = (word 1620906033 1835206951 2146366663 1425158769 1451782137 541623512 915195433 1554821685) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (3195516242428136962) 1620906033 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10855867913623270514) 1835206951 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3039471379558839948) 2146366663 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5160436310774060921) 1425158769 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1560194592378885771) 1451782137 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7558431743301034391) 541623512 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3513606065738947061) 915195433 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5685408964953468811) 1554821685 2147483647).mpr (by norm_num)
theorem First16Slot3Cell26 : (word 884992656 735836609 943728608 2086793370 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1620906033 1835206951 2146366663 1425158769 1451782137 541623512 915195433 1554821685) = (word 1586404245 1757704475 1561095268 540008034 759294651 2044839531 1916129012 564402284) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4331203596465624823) 1586404245 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (26337945606378362142) 1757704475 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3241828234749401391) 1561095268 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14742749395694802289) 540008034 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1381180931026990026) 759294651 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20080421923539504053) 2044839531 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4348595808032206146) 1916129012 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13490044252242546909) 564402284 2147483647).mpr (by norm_num)
theorem First16Slot3Cell25 : (word 1981927127 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1586404245 1757704475 1561095268 540008034 759294651 2044839531 1916129012 564402284) = (word 693565817 367506121 1539625464 117219024 458169671 1017942534 744435971 872203913) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1882738335375773796) 693565817 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (25127388450888801647) 367506121 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2070113989593908879) 1539625464 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15491772505726710981) 117219024 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3075781437248528239) 458169671 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20626953983085854537) 1017942534 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4264183052240181561) 744435971 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12013926655027884351) 872203913 2147483647).mpr (by norm_num)
theorem First16Slot3Cell24 : (word 965303985 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 693565817 367506121 1539625464 117219024 458169671 1017942534 744435971 872203913) = (word 1006964636 1162461978 871322303 1483096743 1546781331 435135709 970011266 921474480) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (62023900725009099) 1006964636 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14559370392548357792) 1162461978 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1508195510816797464) 871322303 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7618397849968069040) 1483096743 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (709270623452550868) 1546781331 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10910293696970577979) 435135709 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3415131558188104292) 970011266 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7155673101241448483) 921474480 2147483647).mpr (by norm_num)
theorem First16Slot3Cell23 : (word 1823432132 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1006964636 1162461978 871322303 1483096743 1546781331 435135709 970011266 921474480) = (word 1216957334 776058535 2084518513 1410329199 1081968433 2042428996 1539804111 1285561025) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4135362358915575833) 1216957334 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19319994922031178905) 776058535 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2488080211970644711) 2084518513 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11442786848317245031) 1410329199 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-425055753610872037) 1081968433 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14347710189669605749) 2042428996 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2371605946862683577) 1539804111 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9935619443895519299) 1285561025 2147483647).mpr (by norm_num)
theorem First16Slot3Cell22 : (word 1408400557 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1216957334 776058535 2084518513 1410329199 1081968433 2042428996 1539804111 1285561025) = (word 1864097471 2138843257 137718648 1722060824 1965443799 10619056 1300857764 1414426339) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-3918039489240680687) 1864097471 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (27737572684339141033) 2138843257 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1445029432532786750) 137718648 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15809872568402618729) 1722060824 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16389365231113923) 1965443799 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20447024996687883998) 10619056 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3543536716091436007) 1300857764 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14695124162103430078) 1414426339 2147483647).mpr (by norm_num)
theorem First16Slot3Cell21 : (word 1210279762 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1864097471 2138843257 137718648 1722060824 1965443799 10619056 1300857764 1414426339) = (word 1250137974 479457418 1726932820 1897493705 1815065829 1737712830 1457917478 1624155604) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-6947057410794756279) 1250137974 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22643735242145695247) 479457418 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2833717470521991495) 1726932820 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14347873159911157641) 1897493705 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1305909944516689600) 1815065829 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18817954276146792782) 1737712830 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1789196559816920209) 1457917478 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11031773414244036321) 1624155604 2147483647).mpr (by norm_num)
theorem First16Slot3Cell20 : (word 939798099 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1250137974 479457418 1726932820 1897493705 1815065829 1737712830 1457917478 1624155604) = (word 488192777 1129201061 485734974 2022326197 790214983 1506120285 2067193866 801773781) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-6873188129480758421) 488192777 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (28593823062482937975) 1129201061 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2201154235248907779) 485734974 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16447469933900067372) 2022326197 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-702149951889159014) 790214983 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20525689690699974221) 1506120285 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3284749335925576654) 2067193866 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15501639165124563825) 801773781 2147483647).mpr (by norm_num)
theorem First16Slot3Cell19 : (word 1118525752 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 488192777 1129201061 485734974 2022326197 790214983 1506120285 2067193866 801773781) = (word 297180246 1163949681 1539447793 809563252 23959868 364039222 1964383049 2075369584) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-6711637051634112251) 297180246 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (23984758524622831826) 1163949681 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1245967869408756148) 1539447793 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14012136688585194569) 809563252 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1660195763960807491) 23959868 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17736370515304140332) 364039222 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-224779888063462522) 1964383049 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12023524703394814055) 2075369584 2147483647).mpr (by norm_num)
theorem First16Slot3Cell18 : (word 687325791 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 297180246 1163949681 1539447793 809563252 23959868 364039222 1964383049 2075369584) = (word 1142220201 355666301 1464336849 553521515 753947838 1784351646 1299312585 392322437) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-6065275839188220378) 1142220201 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (24951127992473132043) 355666301 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1064143646022880298) 1464336849 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10706824300902580598) 553521515 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3798850918126925232) 753947838 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18423966843879088933) 1784351646 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2223390194424073365) 1299312585 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10219057032804145422) 392322437 2147483647).mpr (by norm_num)
theorem First16Slot3Cell17 : (word 1563388791 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1142220201 355666301 1464336849 553521515 753947838 1784351646 1299312585 392322437) = (word 1463582282 1840114734 579784078 1724753877 2131488171 1273814270 1777460431 1824456340) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1940361112010712573) 1463582282 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18607105204981234936) 1840114734 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2530169257859538556) 579784078 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10999873304977660632) 1724753877 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3586520455395158775) 2131488171 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14005348420226834589) 1273814270 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3876685842673590871) 1777460431 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9466738197808399899) 1824456340 2147483647).mpr (by norm_num)
theorem First16Slot3Cell16 : (word 653532809 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1463582282 1840114734 579784078 1724753877 2131488171 1273814270 1777460431 1824456340) = (word 902567489 635265234 152606746 613538800 1349476817 1285108512 1057552646 1127807454) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-9009858145784235326) 902567489 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (28479357472024780630) 635265234 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1240397193293793984) 152606746 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17916190279926000551) 613538800 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2368016311240808858) 1349476817 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22814745823245282870) 1285108512 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1957674064637254821) 1057552646 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14527324509809287299) 1127807454 2147483647).mpr (by norm_num)
theorem First16Slot3Cell15 : (word 1815046028 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 902567489 635265234 152606746 613538800 1349476817 1285108512 1057552646 1127807454) = (word 1630779859 1946554787 1030058348 1686021908 561564616 725527364 928807392 1106126626) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4943164454311885416) 1630779859 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15466673463866736253) 1946554787 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (573683803306405034) 1030058348 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10450291635050831187) 1686021908 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-635092677148711262) 561564616 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12849084438916394705) 725527364 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1259841863924630240) 928807392 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8173157733912305617) 1106126626 2147483647).mpr (by norm_num)
theorem First16Slot3Cell14 : (word 1669614477 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1630779859 1946554787 1030058348 1686021908 561564616 725527364 928807392 1106126626) = (word 865446648 105726428 336828357 152196490 1658290324 1379702194 2005172979 1930545260) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-6803951654301423888) 865446648 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20911555334166001735) 105726428 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (23929788572471229) 336828357 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12892601480757568525) 152196490 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2888421363901335440) 1658290324 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17241517243837201540) 1379702194 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (386539432750742482) 2005172979 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11248931751971082434) 1930545260 2147483647).mpr (by norm_num)
theorem First16Slot3Cell13 : (word 2046652557 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 865446648 105726428 336828357 152196490 1658290324 1379702194 2005172979 1930545260) = (word 1580615074 746593257 2076532918 790765823 1043762395 672679103 622134472 308158239) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4090446327178157014) 1580615074 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21788435859212596722) 746593257 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1780942863804597380) 2076532918 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12102009738292374915) 790765823 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (858294093139411199) 1043762395 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17120493085636679994) 672679103 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3608335116758040944) 622134472 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9471394883584118831) 308158239 2147483647).mpr (by norm_num)
theorem First16Slot3Cell12 : (word 10664785 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1580615074 746593257 2076532918 790765823 1043762395 672679103 622134472 308158239) = (word 1418846177 1616222265 1611253308 2082497971 354610788 968903089 496433051 1215782090) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (3658014737956478421) 1418846177 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17841561650782645408) 1616222265 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5315466297205661021) 1611253308 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9878392239610278627) 2082497971 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4151748805322537806) 354610788 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12895642891796560873) 968903089 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5533366838219638773) 496433051 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9135302904778400154) 1215782090 2147483647).mpr (by norm_num)
theorem First16Slot3Cell11 : (word 172597396 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1418846177 1616222265 1611253308 2082497971 354610788 968903089 496433051 1215782090) = (word 1619700422 5391670 1429309453 1966368880 608149583 271946682 1686715608 808382088) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-9083787668354311092) 1619700422 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21177409432992594391) 5391670 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-979358528510604585) 1429309453 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12785672574513495424) 1966368880 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4765038720552189119) 608149583 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16501398602350073475) 271946682 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-299853131353959804) 1686715608 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12621909198466899824) 808382088 2147483647).mpr (by norm_num)
theorem First16Slot3Cell10 : (word 519956703 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1619700422 5391670 1429309453 1966368880 608149583 271946682 1686715608 808382088) = (word 1955922473 174576531 749139448 3305405 162559989 2021317099 1641625367 120652792) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-927691486628894938) 1955922473 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (23048190091418703362) 174576531 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4144915873529565162) 749139448 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10507950227112785309) 3305405 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3343315548844116070) 162559989 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15516036566728493007) 2021317099 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3427431234940688894) 1641625367 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10561940802941610383) 120652792 2147483647).mpr (by norm_num)
theorem First16Slot3Cell9 : (word 1367313830 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1955922473 174576531 749139448 3305405 162559989 2021317099 1641625367 120652792) = (word 1372294414 1670067995 1412564914 906430413 2106035735 1847811102 726495088 497730915) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (4725236846154791245) 1372294414 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15629133494146271970) 1670067995 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2721576623633076392) 1412564914 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9918825296763128239) 906430413 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6443311167072965466) 2106035735 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13544253453810116249) 1847811102 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3465025203009024847) 726495088 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7224081158033151566) 497730915 2147483647).mpr (by norm_num)
theorem First16Slot3Cell8 : (word 376304148 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1372294414 1670067995 1412564914 906430413 2106035735 1847811102 726495088 497730915) = (word 1148362936 663407536 980932408 973672656 1069596703 8732041 9155883 141754608) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-953696324695684037) 1148362936 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20851878151447988805) 663407536 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3253911357999245552) 980932408 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15220299243963438530) 973672656 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1471810098583496998) 1069596703 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16843616510831502738) 8732041 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4073243326898082487) 9155883 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12166233742947694251) 141754608 2147483647).mpr (by norm_num)
theorem First16Slot3Cell7 : (word 121410343 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1148362936 663407536 980932408 973672656 1069596703 8732041 9155883 141754608) = (word 1500234356 654990650 919289299 2066260569 788856590 1138218863 981914032 1558666410) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (318856968952489218) 1500234356 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9768661529685121385) 654990650 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3752906147122724175) 919289299 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6169670483528285469) 2066260569 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1722281329484592017) 788856590 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7034160793014443900) 1138218863 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2668683040119893892) 981914032 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5723762763047212249) 1558666410 2147483647).mpr (by norm_num)
theorem First16Slot3Cell6 : (word 542653238 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1500234356 654990650 919289299 2066260569 788856590 1138218863 981914032 1558666410) = (word 150159096 800815862 719007435 2115258333 1518746043 424618571 856064859 1858461083) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-10103920858316411916) 150159096 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21742657806482315978) 800815862 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-352405452335403884) 719007435 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12830250987247099204) 2115258333 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3356858734386994124) 1518746043 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16613830978572307399) 424618571 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-267080837366793070) 856064859 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12408408952312615219) 1858461083 2147483647).mpr (by norm_num)
theorem First16Slot3Cell5 : (word 1038308172 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 150159096 800815862 719007435 2115258333 1518746043 424618571 856064859 1858461083) = (word 1435181908 1754799916 897613018 2081545068 960083554 261225525 201262160 616425592) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-12705900934527189375) 1435181908 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20786281293151778239) 1754799916 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1024804701114062401) 897613018 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11505248989989315947) 2081545068 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-6350362292886192100) 960083554 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14443123706663365432) 261225525 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-388659050590987518) 201262160 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11497454703069860912) 616425592 2147483647).mpr (by norm_num)
theorem First16Slot3Cell4 : (word 1385969116 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1435181908 1754799916 897613018 2081545068 960083554 261225525 201262160 616425592) = (word 1868231546 278053780 708547886 651005402 186894737 1634035799 960059344 1063583962) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-6749552420039071791) 1868231546 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16130546576159168069) 278053780 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (960730920339451345) 708547886 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10820199020811217531) 651005402 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2843609177718204280) 186894737 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12746725669025249641) 1634035799 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-65421701071359694) 960059344 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9926213317123310593) 1063583962 2147483647).mpr (by norm_num)
theorem First16Slot3Cell3 : (word 147031578 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1868231546 278053780 708547886 651005402 186894737 1634035799 960059344 1063583962) = (word 1927667494 1828647570 1302750798 1130839379 1693191361 163858146 1399979857 260311123) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-3776603196823682982) 1927667494 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15607467155980630320) 1828647570 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (297821434424737862) 1302750798 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9953378719037143782) 1130839379 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (488894947653205511) 1693191361 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13561867194603235879) 163858146 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (902754654325279275) 1399979857 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8629022690466014075) 260311123 2147483647).mpr (by norm_num)
theorem First16Slot3Cell2 : (word 1149052738 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1927667494 1828647570 1302750798 1130839379 1693191361 163858146 1399979857 260311123) = (word 1901607336 1259404184 1673810833 14446006 974609962 1905661054 973662586 65954122) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (3907636244701695164) 1901607336 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22202155031065865943) 1259404184 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6524452897792281825) 1673810833 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12965858059841468232) 14446006 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5178525898669537901) 974609962 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17175209318780297402) 1905661054 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5828042785949101415) 973662586 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9932913840913958978) 65954122 2147483647).mpr (by norm_num)
theorem First16Slot3Cell1 : (word 252626101 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1901607336 1259404184 1673810833 14446006 974609962 1905661054 973662586 65954122) = (word 365639041 1933218113 1259036012 1227180176 1387819739 845374531 1188066344 2116823648) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (5463341072852178427) 365639041 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17928488011706466183) 1933218113 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4168609127688805783) 1259036012 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12342674447181893254) 1227180176 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5386015646649319799) 1387819739 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15295759650232236935) 845374531 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5376415185514183143) 1188066344 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9360688665268615393) 2116823648 2147483647).mpr (by norm_num)
theorem First16Slot3Cell0 : (word 1161393733 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 365639041 1933218113 1259036012 1227180176 1387819739 845374531 1188066344 2116823648) = (word 1307001321 420056292 1956800867 1824668121 1718452423 222172335 83921287 1102255588) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-10335675073993202340) 1307001321 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (24891289050056117721) 420056292 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1208052209105099889) 1956800867 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14257086450415405225) 1824668121 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-6333369851029566097) 1718452423 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19315440907525922389) 222172335 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1389087388985358921) 83921287 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12656253537507540687) 1102255588 2147483647).mpr (by norm_num)
def First16Slot3Tail29 : List WideExact := []
theorem First16Slot3Horner29 : horner PinnedGamma First16Slot3Tail29 = (word 0 0 0 0 0 0 0 0) := by rfl
def First16Slot3Tail28 : List WideExact := (word 996107283 974348495 2059760624 639500223 0 0 0 0) :: First16Slot3Tail29
theorem First16Slot3Horner28 : horner PinnedGamma First16Slot3Tail28 = (word 996107283 974348495 2059760624 639500223 0 0 0 0) := by
  rw [First16Slot3Tail28]
  exact horner_step _ _ _ _ _ First16Slot3Horner29 First16Slot3Cell28
def First16Slot3Tail27 : List WideExact := (word 585884150 1287364193 1545949233 1689036705 0 0 0 0) :: First16Slot3Tail28
theorem First16Slot3Horner27 : horner PinnedGamma First16Slot3Tail27 = (word 1620906033 1835206951 2146366663 1425158769 1451782137 541623512 915195433 1554821685) := by
  rw [First16Slot3Tail27]
  exact horner_step _ _ _ _ _ First16Slot3Horner28 First16Slot3Cell27
def First16Slot3Tail26 : List WideExact := (word 884992656 735836609 943728608 2086793370 0 0 0 0) :: First16Slot3Tail27
theorem First16Slot3Horner26 : horner PinnedGamma First16Slot3Tail26 = (word 1586404245 1757704475 1561095268 540008034 759294651 2044839531 1916129012 564402284) := by
  rw [First16Slot3Tail26]
  exact horner_step _ _ _ _ _ First16Slot3Horner27 First16Slot3Cell26
def First16Slot3Tail25 : List WideExact := (word 1981927127 0 0 0 0 0 0 0) :: First16Slot3Tail26
theorem First16Slot3Horner25 : horner PinnedGamma First16Slot3Tail25 = (word 693565817 367506121 1539625464 117219024 458169671 1017942534 744435971 872203913) := by
  rw [First16Slot3Tail25]
  exact horner_step _ _ _ _ _ First16Slot3Horner26 First16Slot3Cell25
def First16Slot3Tail24 : List WideExact := (word 965303985 0 0 0 0 0 0 0) :: First16Slot3Tail25
theorem First16Slot3Horner24 : horner PinnedGamma First16Slot3Tail24 = (word 1006964636 1162461978 871322303 1483096743 1546781331 435135709 970011266 921474480) := by
  rw [First16Slot3Tail24]
  exact horner_step _ _ _ _ _ First16Slot3Horner25 First16Slot3Cell24
def First16Slot3Tail23 : List WideExact := (word 1823432132 0 0 0 0 0 0 0) :: First16Slot3Tail24
theorem First16Slot3Horner23 : horner PinnedGamma First16Slot3Tail23 = (word 1216957334 776058535 2084518513 1410329199 1081968433 2042428996 1539804111 1285561025) := by
  rw [First16Slot3Tail23]
  exact horner_step _ _ _ _ _ First16Slot3Horner24 First16Slot3Cell23
def First16Slot3Tail22 : List WideExact := (word 1408400557 0 0 0 0 0 0 0) :: First16Slot3Tail23
theorem First16Slot3Horner22 : horner PinnedGamma First16Slot3Tail22 = (word 1864097471 2138843257 137718648 1722060824 1965443799 10619056 1300857764 1414426339) := by
  rw [First16Slot3Tail22]
  exact horner_step _ _ _ _ _ First16Slot3Horner23 First16Slot3Cell22
def First16Slot3Tail21 : List WideExact := (word 1210279762 0 0 0 0 0 0 0) :: First16Slot3Tail22
theorem First16Slot3Horner21 : horner PinnedGamma First16Slot3Tail21 = (word 1250137974 479457418 1726932820 1897493705 1815065829 1737712830 1457917478 1624155604) := by
  rw [First16Slot3Tail21]
  exact horner_step _ _ _ _ _ First16Slot3Horner22 First16Slot3Cell21
def First16Slot3Tail20 : List WideExact := (word 939798099 0 0 0 0 0 0 0) :: First16Slot3Tail21
theorem First16Slot3Horner20 : horner PinnedGamma First16Slot3Tail20 = (word 488192777 1129201061 485734974 2022326197 790214983 1506120285 2067193866 801773781) := by
  rw [First16Slot3Tail20]
  exact horner_step _ _ _ _ _ First16Slot3Horner21 First16Slot3Cell20
def First16Slot3Tail19 : List WideExact := (word 1118525752 0 0 0 0 0 0 0) :: First16Slot3Tail20
theorem First16Slot3Horner19 : horner PinnedGamma First16Slot3Tail19 = (word 297180246 1163949681 1539447793 809563252 23959868 364039222 1964383049 2075369584) := by
  rw [First16Slot3Tail19]
  exact horner_step _ _ _ _ _ First16Slot3Horner20 First16Slot3Cell19
def First16Slot3Tail18 : List WideExact := (word 687325791 0 0 0 0 0 0 0) :: First16Slot3Tail19
theorem First16Slot3Horner18 : horner PinnedGamma First16Slot3Tail18 = (word 1142220201 355666301 1464336849 553521515 753947838 1784351646 1299312585 392322437) := by
  rw [First16Slot3Tail18]
  exact horner_step _ _ _ _ _ First16Slot3Horner19 First16Slot3Cell18
def First16Slot3Tail17 : List WideExact := (word 1563388791 0 0 0 0 0 0 0) :: First16Slot3Tail18
theorem First16Slot3Horner17 : horner PinnedGamma First16Slot3Tail17 = (word 1463582282 1840114734 579784078 1724753877 2131488171 1273814270 1777460431 1824456340) := by
  rw [First16Slot3Tail17]
  exact horner_step _ _ _ _ _ First16Slot3Horner18 First16Slot3Cell17
def First16Slot3Tail16 : List WideExact := (word 653532809 0 0 0 0 0 0 0) :: First16Slot3Tail17
theorem First16Slot3Horner16 : horner PinnedGamma First16Slot3Tail16 = (word 902567489 635265234 152606746 613538800 1349476817 1285108512 1057552646 1127807454) := by
  rw [First16Slot3Tail16]
  exact horner_step _ _ _ _ _ First16Slot3Horner17 First16Slot3Cell16
def First16Slot3Tail15 : List WideExact := (word 1815046028 0 0 0 0 0 0 0) :: First16Slot3Tail16
theorem First16Slot3Horner15 : horner PinnedGamma First16Slot3Tail15 = (word 1630779859 1946554787 1030058348 1686021908 561564616 725527364 928807392 1106126626) := by
  rw [First16Slot3Tail15]
  exact horner_step _ _ _ _ _ First16Slot3Horner16 First16Slot3Cell15
def First16Slot3Tail14 : List WideExact := (word 1669614477 0 0 0 0 0 0 0) :: First16Slot3Tail15
theorem First16Slot3Horner14 : horner PinnedGamma First16Slot3Tail14 = (word 865446648 105726428 336828357 152196490 1658290324 1379702194 2005172979 1930545260) := by
  rw [First16Slot3Tail14]
  exact horner_step _ _ _ _ _ First16Slot3Horner15 First16Slot3Cell14
def First16Slot3Tail13 : List WideExact := (word 2046652557 0 0 0 0 0 0 0) :: First16Slot3Tail14
theorem First16Slot3Horner13 : horner PinnedGamma First16Slot3Tail13 = (word 1580615074 746593257 2076532918 790765823 1043762395 672679103 622134472 308158239) := by
  rw [First16Slot3Tail13]
  exact horner_step _ _ _ _ _ First16Slot3Horner14 First16Slot3Cell13
def First16Slot3Tail12 : List WideExact := (word 10664785 0 0 0 0 0 0 0) :: First16Slot3Tail13
theorem First16Slot3Horner12 : horner PinnedGamma First16Slot3Tail12 = (word 1418846177 1616222265 1611253308 2082497971 354610788 968903089 496433051 1215782090) := by
  rw [First16Slot3Tail12]
  exact horner_step _ _ _ _ _ First16Slot3Horner13 First16Slot3Cell12
def First16Slot3Tail11 : List WideExact := (word 172597396 0 0 0 0 0 0 0) :: First16Slot3Tail12
theorem First16Slot3Horner11 : horner PinnedGamma First16Slot3Tail11 = (word 1619700422 5391670 1429309453 1966368880 608149583 271946682 1686715608 808382088) := by
  rw [First16Slot3Tail11]
  exact horner_step _ _ _ _ _ First16Slot3Horner12 First16Slot3Cell11
def First16Slot3Tail10 : List WideExact := (word 519956703 0 0 0 0 0 0 0) :: First16Slot3Tail11
theorem First16Slot3Horner10 : horner PinnedGamma First16Slot3Tail10 = (word 1955922473 174576531 749139448 3305405 162559989 2021317099 1641625367 120652792) := by
  rw [First16Slot3Tail10]
  exact horner_step _ _ _ _ _ First16Slot3Horner11 First16Slot3Cell10
def First16Slot3Tail9 : List WideExact := (word 1367313830 0 0 0 0 0 0 0) :: First16Slot3Tail10
theorem First16Slot3Horner9 : horner PinnedGamma First16Slot3Tail9 = (word 1372294414 1670067995 1412564914 906430413 2106035735 1847811102 726495088 497730915) := by
  rw [First16Slot3Tail9]
  exact horner_step _ _ _ _ _ First16Slot3Horner10 First16Slot3Cell9
def First16Slot3Tail8 : List WideExact := (word 376304148 0 0 0 0 0 0 0) :: First16Slot3Tail9
theorem First16Slot3Horner8 : horner PinnedGamma First16Slot3Tail8 = (word 1148362936 663407536 980932408 973672656 1069596703 8732041 9155883 141754608) := by
  rw [First16Slot3Tail8]
  exact horner_step _ _ _ _ _ First16Slot3Horner9 First16Slot3Cell8
def First16Slot3Tail7 : List WideExact := (word 121410343 0 0 0 0 0 0 0) :: First16Slot3Tail8
theorem First16Slot3Horner7 : horner PinnedGamma First16Slot3Tail7 = (word 1500234356 654990650 919289299 2066260569 788856590 1138218863 981914032 1558666410) := by
  rw [First16Slot3Tail7]
  exact horner_step _ _ _ _ _ First16Slot3Horner8 First16Slot3Cell7
def First16Slot3Tail6 : List WideExact := (word 542653238 0 0 0 0 0 0 0) :: First16Slot3Tail7
theorem First16Slot3Horner6 : horner PinnedGamma First16Slot3Tail6 = (word 150159096 800815862 719007435 2115258333 1518746043 424618571 856064859 1858461083) := by
  rw [First16Slot3Tail6]
  exact horner_step _ _ _ _ _ First16Slot3Horner7 First16Slot3Cell6
def First16Slot3Tail5 : List WideExact := (word 1038308172 0 0 0 0 0 0 0) :: First16Slot3Tail6
theorem First16Slot3Horner5 : horner PinnedGamma First16Slot3Tail5 = (word 1435181908 1754799916 897613018 2081545068 960083554 261225525 201262160 616425592) := by
  rw [First16Slot3Tail5]
  exact horner_step _ _ _ _ _ First16Slot3Horner6 First16Slot3Cell5
def First16Slot3Tail4 : List WideExact := (word 1385969116 0 0 0 0 0 0 0) :: First16Slot3Tail5
theorem First16Slot3Horner4 : horner PinnedGamma First16Slot3Tail4 = (word 1868231546 278053780 708547886 651005402 186894737 1634035799 960059344 1063583962) := by
  rw [First16Slot3Tail4]
  exact horner_step _ _ _ _ _ First16Slot3Horner5 First16Slot3Cell4
def First16Slot3Tail3 : List WideExact := (word 147031578 0 0 0 0 0 0 0) :: First16Slot3Tail4
theorem First16Slot3Horner3 : horner PinnedGamma First16Slot3Tail3 = (word 1927667494 1828647570 1302750798 1130839379 1693191361 163858146 1399979857 260311123) := by
  rw [First16Slot3Tail3]
  exact horner_step _ _ _ _ _ First16Slot3Horner4 First16Slot3Cell3
def First16Slot3Tail2 : List WideExact := (word 1149052738 0 0 0 0 0 0 0) :: First16Slot3Tail3
theorem First16Slot3Horner2 : horner PinnedGamma First16Slot3Tail2 = (word 1901607336 1259404184 1673810833 14446006 974609962 1905661054 973662586 65954122) := by
  rw [First16Slot3Tail2]
  exact horner_step _ _ _ _ _ First16Slot3Horner3 First16Slot3Cell2
def First16Slot3Tail1 : List WideExact := (word 252626101 0 0 0 0 0 0 0) :: First16Slot3Tail2
theorem First16Slot3Horner1 : horner PinnedGamma First16Slot3Tail1 = (word 365639041 1933218113 1259036012 1227180176 1387819739 845374531 1188066344 2116823648) := by
  rw [First16Slot3Tail1]
  exact horner_step _ _ _ _ _ First16Slot3Horner2 First16Slot3Cell1
def First16Slot3Tail0 : List WideExact := (word 1161393733 0 0 0 0 0 0 0) :: First16Slot3Tail1
theorem First16Slot3Horner0 : horner PinnedGamma First16Slot3Tail0 = (word 1307001321 420056292 1956800867 1824668121 1718452423 222172335 83921287 1102255588) := by
  rw [First16Slot3Tail0]
  exact horner_step _ _ _ _ _ First16Slot3Horner1 First16Slot3Cell0
theorem First16Slot3Spine : List.ofFn First16Slot3 = First16Slot3Tail0 := by rfl
attribute [local irreducible] PinnedGamma word
theorem First16Slot3Actual : TwoFoldExtraction.batchedWord
    (LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
      (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2) PinnedGamma
    (AspisR1.childIndex (⟨252307,by omega⟩ : Fin 262144) 3) = (word 1307001321 420056292 1956800867 1824668121 1718452423 222172335 83921287 1102255588) := by
  rw [first_batched_horner,First16Word3,First16Slot3Spine,First16Slot3Horner0]
#print axioms First16Slot3Actual
end AspisRefine.PinnedArithmetic
