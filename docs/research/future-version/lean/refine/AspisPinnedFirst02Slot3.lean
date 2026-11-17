import AspisPinnedFirst02Inputs
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft OraclePortStoredDecisionDraftC4
open AspisRefine.Pinned AspisRefine.PinnedCertificates
attribute [local irreducible] proofBytes words
theorem First02Slot3Cell28 : (word 328636364 960660620 788483218 1449848877 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 0 0 0 0 0 0 0 0) = (word 328636364 960660620 788483218 1449848877 0 0 0 0) := by
  exact horner_zero_cell _ _
theorem First02Slot3Cell27 : (word 674337782 562330235 1704113708 724520539 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 328636364 960660620 788483218 1449848877 0 0 0 0) = (word 1135960823 1931602101 1696034088 635815548 1858067217 272704490 1885129421 1690042079) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-3532173825775043141) 1135960823 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7773456969425235161) 1931602101 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-494815848736535054) 1696034088 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4555715347465074826) 635815548 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2393680748211078403) 1858067217 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5233869253085250355) 272704490 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-838440977556158961) 1885129421 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5052400918474032931) 1690042079 2147483647).mpr (by norm_num)
theorem First02Slot3Cell26 : (word 1679273955 654784509 800498804 1053000374 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1135960823 1931602101 1696034088 635815548 1858067217 272704490 1885129421 1690042079) = (word 1379537790 1988847495 471740272 1954615890 1809967047 1781273742 1453877719 1605012881) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-799218986693108131) 1379537790 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (28375367166910286671) 1988847495 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4426605258894033760) 471740272 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14782223009136971596) 1954615890 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (925235310268495502) 1809967047 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21649062367670713727) 1781273742 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6395015994366564226) 1453877719 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11971284717227308419) 1605012881 2147483647).mpr (by norm_num)
theorem First02Slot3Cell25 : (word 2060679031 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1379537790 1988847495 471740272 1954615890 1809967047 1781273742 1453877719 1605012881) = (word 1622619179 1258310788 635761336 1740345237 1486892387 1082455310 849253392 2021415718) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-11146278244077648334) 1622619179 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (26539756852632091650) 1258310788 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-799955187780749125) 635761336 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18096991546383578038) 1740345237 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4141436767396766979) 1486892387 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21828366318657148418) 1082455310 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-247387119397361) 849253392 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14858080008585828620) 2021415718 2147483647).mpr (by norm_num)
theorem First02Slot3Cell24 : (word 383746998 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1622619179 1258310788 635761336 1740345237 1486892387 1082455310 849253392 2021415718) = (word 427735836 1625845957 1301821534 1500366841 1803562579 782585878 1421977138 2073083518) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-11927165404548802917) 427735836 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22498912182396259815) 1625845957 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-185656295058087116) 1301821534 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14463718862056251550) 1500366841 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4708192988974684291) 1803562579 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18407158069612943000) 782585878 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (92705176098369655) 1421977138 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12865357858740035806) 2073083518 2147483647).mpr (by norm_num)
theorem First02Slot3Cell23 : (word 475026168 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 427735836 1625845957 1301821534 1500366841 1803562579 782585878 1421977138 2073083518) = (word 80970688 1726396101 1056139215 1426815211 163726327 1820736106 621407726 1828990426) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-9488915742709362446) 80970688 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (27027906482648245058) 1726396101 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (257071939838856365) 1056139215 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15081312419155561837) 1426815211 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4795563019195332023) 163726327 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20105940084945645168) 1820736106 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2334173302374834541) 621407726 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13503822283100504116) 1828990426 2147483647).mpr (by norm_num)
theorem First02Slot3Cell22 : (word 565189400 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 80970688 1726396101 1056139215 1426815211 163726327 1820736106 621407726 1828990426) = (word 813670758 269142610 316339934 2079642582 2090918366 1068550483 1267416983 1798784013) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-14502775975906374340) 813670758 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19457632592331538125) 269142610 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-6072123677885595776) 316339934 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12633559176116567439) 2079642582 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-9996641846205920392) 2090918366 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15968402432648181375) 1068550483 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2887109322650852132) 1267416983 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12066345825539635417) 1798784013 2147483647).mpr (by norm_num)
theorem First02Slot3Cell21 : (word 17396917 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 813670758 269142610 316339934 2079642582 2090918366 1068550483 1267416983 1798784013) = (word 1586603443 1533023871 727418824 192225563 1227455479 610003074 1374122949 1403020908) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-11280807958475400230) 1586603443 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22701082091037864629) 1533023871 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (704621857408345111) 727418824 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13668163080345288009) 192225563 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3091895405525681933) 1227455479 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16361516115685038094) 610003074 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (535143975494682253) 1374122949 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12556149556118525804) 1403020908 2147483647).mpr (by norm_num)
theorem First02Slot3Cell20 : (word 1843933458 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1586603443 1533023871 727418824 192225563 1227455479 610003074 1374122949 1403020908) = (word 1809051842 1724174869 27807921 675343878 2119591925 308667250 1633862416 1482957780) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-1589547937498506338) 1809051842 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19744951043020849497) 1724174869 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2705342895712481953) 27807921 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11679300229627544232) 675343878 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (840881285340566992) 2119591925 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16980087497022970932) 308667250 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3808569119388549169) 1633862416 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8603911875493997387) 1482957780 2147483647).mpr (by norm_num)
theorem First02Slot3Cell19 : (word 1634831792 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1809051842 1724174869 27807921 675343878 2119591925 308667250 1633862416 1482957780) = (word 1274142817 689877342 1607370074 1647027960 327563758 1678821335 47624231 1633466755) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-3137081918860546265) 1274142817 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21614605403052683049) 689877342 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3945229148239035222) 1607370074 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13541274423492025414) 1647027960 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1332093007881380573) 327563758 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18505593680743538948) 1678821335 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3725313137460690695) 47624231 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9396997266021747470) 1633466755 2147483647).mpr (by norm_num)
theorem First02Slot3Cell18 : (word 2048399061 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1274142817 689877342 1607370074 1647027960 327563758 1678821335 47624231 1633466755) = (word 27811420 3635760 637522985 287547568 1447072547 379158776 2011212756 1871539523) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-11472560760604471085) 27811420 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18143141951768408887) 3635760 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2299849168042771090) 637522985 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11632616320608299739) 287547568 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-6066915335273670182) 1447072547 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14319849817501915617) 379158776 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-988488799467057540) 2011212756 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12312125638249186095) 1871539523 2147483647).mpr (by norm_num)
theorem First02Slot3Cell17 : (word 1704872907 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 27811420 3635760 637522985 287547568 1447072547 379158776 2011212756 1871539523) = (word 1002818466 2120185883 91898640 137326582 236319621 1836734061 375122073 1376278001) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-3178418662201765503) 1002818466 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20816231962326548155) 2120185883 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2030319827677083855) 91898640 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9184096227535782460) 137326582 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (169958350050448149) 236319621 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14549276159224808257) 1836734061 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4074379472814846850) 375122073 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7856162746721300774) 1376278001 2147483647).mpr (by norm_num)
theorem First02Slot3Cell16 : (word 1222113919 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1002818466 2120185883 91898640 137326582 236319621 1836734061 375122073 1376278001) = (word 2109966896 367372807 294417114 1528100006 1633398007 1160539951 1062185943 1227016165) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-9615714473110713105) 2109966896 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12110806221729117653) 367372807 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4531175316461165890) 294417114 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10798601911794419249) 1528100006 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-6518669274347103409) 1633398007 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13497163184750809693) 1160539951 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2202707850072761835) 1062185943 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7876836771357687109) 1227016165 2147483647).mpr (by norm_num)
theorem First02Slot3Cell15 : (word 923759813 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 2109966896 367372807 294417114 1528100006 1633398007 1160539951 1062185943 1227016165) = (word 1946122686 1025480541 369558788 1504701942 1037285247 478699138 1344853607 1469881802) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-5891356691206499035) 1946122686 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19402446246942141241) 1025480541 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2827937205543588148) 369558788 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12794765387032930123) 1504701942 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1075627388193795245) 1037285247 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15662079439742867957) 478699138 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1626863909287839281) 1344853607 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10813631312262931715) 1469881802 2147483647).mpr (by norm_num)
theorem First02Slot3Cell14 : (word 1678556187 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1946122686 1025480541 369558788 1504701942 1037285247 478699138 1344853607 1469881802) = (word 1203155249 402116299 487659844 1253394095 1905833040 732758402 748193989 2023818187) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-6452022441915248217) 1203155249 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20792789075635087303) 402116299 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1813219498480461366) 487659844 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12135151317008242437) 1253394095 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-584062910959011696) 1905833040 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16955196005904750496) 732758402 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1228572216921096429) 748193989 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10205504701078604513) 2023818187 2147483647).mpr (by norm_num)
theorem First02Slot3Cell13 : (word 1054325689 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1203155249 402116299 487659844 1253394095 1905833040 732758402 748193989 2023818187) = (word 1617564232 1984460659 1011322 430753531 1901570649 2058730130 856836037 1939304875) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-9708548525215615697) 1617564232 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19103811983628810207) 1984460659 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1420805694451351545) 1011322 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11650929047680840318) 430753531 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2955739716804053612) 1901570649 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14795715137894078850) 2058730130 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1492906999193700802) 856836037 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10547368448883155512) 1939304875 2147483647).mpr (by norm_num)
theorem First02Slot3Cell12 : (word 2121767139 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1617564232 1984460659 1011322 430753531 1901570649 2058730130 856836037 1939304875) = (word 1694844556 1217402740 308677333 935048022 2099853116 1201775916 205349564 1128477316) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-10249187824012221797) 1694844556 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19692387690876846822) 1217402740 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1140940074019395395) 308677333 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15873311811528362327) 935048022 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4319652358724374244) 2099853116 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19065670180046891297) 1201775916 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (373124270259318180) 205349564 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11591265510213963103) 1128477316 2147483647).mpr (by norm_num)
theorem First02Slot3Cell11 : (word 727741081 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1694844556 1217402740 308677333 935048022 2099853116 1201775916 205349564 1128477316) = (word 1182995737 677153921 486482482 1902748568 462680243 1229786045 1556105411 1798799538) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-6367614944355044041) 1182995737 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14988391264856678299) 677153921 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2086431673097266455) 486482482 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12317253867884136786) 1902748568 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1196471492715912789) 462680243 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13434679347791915099) 1229786045 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1523463486724074707) 1556105411 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9675769548697568873) 1798799538 2147483647).mpr (by norm_num)
theorem First02Slot3Cell10 : (word 1202535666 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1182995737 677153921 486482482 1902748568 462680243 1229786045 1556105411 1798799538) = (word 1199084536 396818641 1022091794 220639632 1929175371 1869844010 349549030 706483378) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-11280737201424234134) 1199084536 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22752631797045251240) 396818641 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1973325346431224840) 1022091794 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12837365544987900328) 220639632 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4215688638274525629) 1929175371 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17698121715637999178) 1869844010 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1172526899841138712) 349549030 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11948269350252348761) 706483378 2147483647).mpr (by norm_num)
theorem First02Slot3Cell9 : (word 1493676673 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1199084536 396818641 1022091794 220639632 1929175371 1869844010 349549030 706483378) = (word 1282904406 730577097 1635093382 321832919 257216519 1191371697 274564852 1690331968) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-897029395814983602) 1282904406 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14282620560312605010) 730577097 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3064243388894726469) 1635093382 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11056598130627505406) 321832919 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1948733427989494418) 257216519 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11698559284396662863) 1191371697 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3779609701901519092) 274564852 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8982023582036217223) 1690331968 2147483647).mpr (by norm_num)
theorem First02Slot3Cell8 : (word 551769186 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1282904406 730577097 1635093382 321832919 257216519 1191371697 274564852 1690331968) = (word 198712625 1238072500 2130384699 1799389962 1143433857 2127427913 183568482 91502472) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-5828890501798895807) 198712625 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15877992742066294821) 1238072500 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-393150650296002534) 2130384699 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9219118092592790762) 1799389962 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3261142109407987341) 1143433857 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13310379636536773059) 2127427913 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1718782777370630329) 183568482 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9082239108870244051) 91502472 2147483647).mpr (by norm_num)
theorem First02Slot3Cell7 : (word 355507324 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 198712625 1238072500 2130384699 1799389962 1143433857 2127427913 183568482 91502472) = (word 2038871682 24658986 1161881327 424952222 1983415078 1727061792 235564910 1266601386) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4308869656562691389) 2038871682 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18721630675711497301) 24658986 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-346885319408112728) 1161881327 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13064832536410393002) 424952222 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2437550083045041939) 1983415078 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12916404487428525113) 1727061792 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1253676409763563347) 235564910 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12824209831431589853) 1266601386 2147483647).mpr (by norm_num)
theorem First02Slot3Cell6 : (word 1015659919 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 2038871682 24658986 1161881327 424952222 1983415078 1727061792 235564910 1266601386) = (word 900182723 1821491194 2143671558 858962534 1498189111 2021063716 1791690570 911492990) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-2692764975689829959) 900182723 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16235262591909447001) 1821491194 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4103934763736080173) 2143671558 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11787920961993736978) 858962534 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2044941875584589213) 1498189111 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13459924794822653839) 2021063716 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4109356876124932781) 1791690570 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10216680159768110729) 911492990 2147483647).mpr (by norm_num)
theorem First02Slot3Cell5 : (word 617433504 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 900182723 1821491194 2143671558 858962534 1498189111 2021063716 1791690570 911492990) = (word 442478555 178905613 291766120 250512501 1561660573 170830001 872011378 978715353) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-172632299372130258) 442478555 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (28820067026454117759) 178905613 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2277250496327526626) 291766120 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17162421082072034907) 250512501 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1181292481175320092) 1561660573 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21951418926014952001) 170830001 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5194096939566599974) 872011378 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14322964470401022525) 978715353 2147483647).mpr (by norm_num)
theorem First02Slot3Cell4 : (word 1373566400 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 442478555 178905613 291766120 250512501 1561660573 170830001 872011378 978715353) = (word 261208220 86770953 1713217386 1142049839 532422846 365499937 1708960184 1198327101) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-1266897456764055127) 261208220 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11946532022477311454) 86770953 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2969546152630925934) 1713217386 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6493002999250205831) 1142049839 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1194798756421341815) 532422846 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8702660044413269944) 365499937 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3218681666159939040) 1708960184 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5106732782532395115) 1198327101 2147483647).mpr (by norm_num)
theorem First02Slot3Cell3 : (word 1203655153 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 261208220 86770953 1713217386 1142049839 532422846 365499937 1708960184 1198327101) = (word 877843009 1451230258 425572188 1086565360 1692863414 1309952331 1157379432 1514565478) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-1533612193505621354) 877843009 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22104083159655976739) 1451230258 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2028233807493218190) 425572188 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9009416270800743220) 1086565360 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (578861655477582975) 1692863414 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14257192325139453829) 1309952331 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3752690308074421632) 1157379432 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9404587407266730638) 1514565478 2147483647).mpr (by norm_num)
theorem First02Slot3Cell2 : (word 335646662 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 877843009 1451230258 425572188 1086565360 1692863414 1309952331 1157379432 1514565478) = (word 1426684140 587042321 1663567167 627755722 716565741 937740629 456629656 970418108) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-8112065912578692386) 1426684140 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20722009492283642461) 587042321 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-106413368585477622) 1663567167 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13794135667662229547) 627755722 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3106443134571214829) 716565741 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16997129680914016906) 937740629 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1041847386093967421) 456629656 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11128262334193621110) 970418108 2147483647).mpr (by norm_num)
theorem First02Slot3Cell1 : (word 1296281363 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1426684140 587042321 1663567167 627755722 716565741 937740629 456629656 970418108) = (word 722233370 176929653 98034691 1387861853 926127895 216351191 732733584 1187459900) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-1437341141716347799) 722233370 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16231796513003921814) 176929653 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2446264855086375465) 98034691 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9328393587832839749) 1387861853 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (566385854906051897) 926127895 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12568152068668205669) 216351191 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3324350580161753621) 732733584 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8879324032996200167) 1187459900 2147483647).mpr (by norm_num)
theorem First02Slot3Cell0 : (word 1233554664 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 722233370 176929653 98034691 1387861853 926127895 216351191 732733584 1187459900) = (word 1583145308 214259152 296128657 2055313758 265355240 1923586501 99379365 1450313953) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-7429947180395932529) 1583145308 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13022612110051515486) 214259152 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (330328292814713063) 296128657 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7235578321032821010) 2055313758 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2250251274798366942) 265355240 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9496563103632094748) 1923586501 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-203290746922409892) 99379365 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6923416307191264250) 1450313953 2147483647).mpr (by norm_num)
def First02Slot3Tail29 : List WideExact := []
theorem First02Slot3Horner29 : horner PinnedGamma First02Slot3Tail29 = (word 0 0 0 0 0 0 0 0) := by rfl
def First02Slot3Tail28 : List WideExact := (word 328636364 960660620 788483218 1449848877 0 0 0 0) :: First02Slot3Tail29
theorem First02Slot3Horner28 : horner PinnedGamma First02Slot3Tail28 = (word 328636364 960660620 788483218 1449848877 0 0 0 0) := by
  rw [First02Slot3Tail28]
  exact horner_step _ _ _ _ _ First02Slot3Horner29 First02Slot3Cell28
def First02Slot3Tail27 : List WideExact := (word 674337782 562330235 1704113708 724520539 0 0 0 0) :: First02Slot3Tail28
theorem First02Slot3Horner27 : horner PinnedGamma First02Slot3Tail27 = (word 1135960823 1931602101 1696034088 635815548 1858067217 272704490 1885129421 1690042079) := by
  rw [First02Slot3Tail27]
  exact horner_step _ _ _ _ _ First02Slot3Horner28 First02Slot3Cell27
def First02Slot3Tail26 : List WideExact := (word 1679273955 654784509 800498804 1053000374 0 0 0 0) :: First02Slot3Tail27
theorem First02Slot3Horner26 : horner PinnedGamma First02Slot3Tail26 = (word 1379537790 1988847495 471740272 1954615890 1809967047 1781273742 1453877719 1605012881) := by
  rw [First02Slot3Tail26]
  exact horner_step _ _ _ _ _ First02Slot3Horner27 First02Slot3Cell26
def First02Slot3Tail25 : List WideExact := (word 2060679031 0 0 0 0 0 0 0) :: First02Slot3Tail26
theorem First02Slot3Horner25 : horner PinnedGamma First02Slot3Tail25 = (word 1622619179 1258310788 635761336 1740345237 1486892387 1082455310 849253392 2021415718) := by
  rw [First02Slot3Tail25]
  exact horner_step _ _ _ _ _ First02Slot3Horner26 First02Slot3Cell25
def First02Slot3Tail24 : List WideExact := (word 383746998 0 0 0 0 0 0 0) :: First02Slot3Tail25
theorem First02Slot3Horner24 : horner PinnedGamma First02Slot3Tail24 = (word 427735836 1625845957 1301821534 1500366841 1803562579 782585878 1421977138 2073083518) := by
  rw [First02Slot3Tail24]
  exact horner_step _ _ _ _ _ First02Slot3Horner25 First02Slot3Cell24
def First02Slot3Tail23 : List WideExact := (word 475026168 0 0 0 0 0 0 0) :: First02Slot3Tail24
theorem First02Slot3Horner23 : horner PinnedGamma First02Slot3Tail23 = (word 80970688 1726396101 1056139215 1426815211 163726327 1820736106 621407726 1828990426) := by
  rw [First02Slot3Tail23]
  exact horner_step _ _ _ _ _ First02Slot3Horner24 First02Slot3Cell23
def First02Slot3Tail22 : List WideExact := (word 565189400 0 0 0 0 0 0 0) :: First02Slot3Tail23
theorem First02Slot3Horner22 : horner PinnedGamma First02Slot3Tail22 = (word 813670758 269142610 316339934 2079642582 2090918366 1068550483 1267416983 1798784013) := by
  rw [First02Slot3Tail22]
  exact horner_step _ _ _ _ _ First02Slot3Horner23 First02Slot3Cell22
def First02Slot3Tail21 : List WideExact := (word 17396917 0 0 0 0 0 0 0) :: First02Slot3Tail22
theorem First02Slot3Horner21 : horner PinnedGamma First02Slot3Tail21 = (word 1586603443 1533023871 727418824 192225563 1227455479 610003074 1374122949 1403020908) := by
  rw [First02Slot3Tail21]
  exact horner_step _ _ _ _ _ First02Slot3Horner22 First02Slot3Cell21
def First02Slot3Tail20 : List WideExact := (word 1843933458 0 0 0 0 0 0 0) :: First02Slot3Tail21
theorem First02Slot3Horner20 : horner PinnedGamma First02Slot3Tail20 = (word 1809051842 1724174869 27807921 675343878 2119591925 308667250 1633862416 1482957780) := by
  rw [First02Slot3Tail20]
  exact horner_step _ _ _ _ _ First02Slot3Horner21 First02Slot3Cell20
def First02Slot3Tail19 : List WideExact := (word 1634831792 0 0 0 0 0 0 0) :: First02Slot3Tail20
theorem First02Slot3Horner19 : horner PinnedGamma First02Slot3Tail19 = (word 1274142817 689877342 1607370074 1647027960 327563758 1678821335 47624231 1633466755) := by
  rw [First02Slot3Tail19]
  exact horner_step _ _ _ _ _ First02Slot3Horner20 First02Slot3Cell19
def First02Slot3Tail18 : List WideExact := (word 2048399061 0 0 0 0 0 0 0) :: First02Slot3Tail19
theorem First02Slot3Horner18 : horner PinnedGamma First02Slot3Tail18 = (word 27811420 3635760 637522985 287547568 1447072547 379158776 2011212756 1871539523) := by
  rw [First02Slot3Tail18]
  exact horner_step _ _ _ _ _ First02Slot3Horner19 First02Slot3Cell18
def First02Slot3Tail17 : List WideExact := (word 1704872907 0 0 0 0 0 0 0) :: First02Slot3Tail18
theorem First02Slot3Horner17 : horner PinnedGamma First02Slot3Tail17 = (word 1002818466 2120185883 91898640 137326582 236319621 1836734061 375122073 1376278001) := by
  rw [First02Slot3Tail17]
  exact horner_step _ _ _ _ _ First02Slot3Horner18 First02Slot3Cell17
def First02Slot3Tail16 : List WideExact := (word 1222113919 0 0 0 0 0 0 0) :: First02Slot3Tail17
theorem First02Slot3Horner16 : horner PinnedGamma First02Slot3Tail16 = (word 2109966896 367372807 294417114 1528100006 1633398007 1160539951 1062185943 1227016165) := by
  rw [First02Slot3Tail16]
  exact horner_step _ _ _ _ _ First02Slot3Horner17 First02Slot3Cell16
def First02Slot3Tail15 : List WideExact := (word 923759813 0 0 0 0 0 0 0) :: First02Slot3Tail16
theorem First02Slot3Horner15 : horner PinnedGamma First02Slot3Tail15 = (word 1946122686 1025480541 369558788 1504701942 1037285247 478699138 1344853607 1469881802) := by
  rw [First02Slot3Tail15]
  exact horner_step _ _ _ _ _ First02Slot3Horner16 First02Slot3Cell15
def First02Slot3Tail14 : List WideExact := (word 1678556187 0 0 0 0 0 0 0) :: First02Slot3Tail15
theorem First02Slot3Horner14 : horner PinnedGamma First02Slot3Tail14 = (word 1203155249 402116299 487659844 1253394095 1905833040 732758402 748193989 2023818187) := by
  rw [First02Slot3Tail14]
  exact horner_step _ _ _ _ _ First02Slot3Horner15 First02Slot3Cell14
def First02Slot3Tail13 : List WideExact := (word 1054325689 0 0 0 0 0 0 0) :: First02Slot3Tail14
theorem First02Slot3Horner13 : horner PinnedGamma First02Slot3Tail13 = (word 1617564232 1984460659 1011322 430753531 1901570649 2058730130 856836037 1939304875) := by
  rw [First02Slot3Tail13]
  exact horner_step _ _ _ _ _ First02Slot3Horner14 First02Slot3Cell13
def First02Slot3Tail12 : List WideExact := (word 2121767139 0 0 0 0 0 0 0) :: First02Slot3Tail13
theorem First02Slot3Horner12 : horner PinnedGamma First02Slot3Tail12 = (word 1694844556 1217402740 308677333 935048022 2099853116 1201775916 205349564 1128477316) := by
  rw [First02Slot3Tail12]
  exact horner_step _ _ _ _ _ First02Slot3Horner13 First02Slot3Cell12
def First02Slot3Tail11 : List WideExact := (word 727741081 0 0 0 0 0 0 0) :: First02Slot3Tail12
theorem First02Slot3Horner11 : horner PinnedGamma First02Slot3Tail11 = (word 1182995737 677153921 486482482 1902748568 462680243 1229786045 1556105411 1798799538) := by
  rw [First02Slot3Tail11]
  exact horner_step _ _ _ _ _ First02Slot3Horner12 First02Slot3Cell11
def First02Slot3Tail10 : List WideExact := (word 1202535666 0 0 0 0 0 0 0) :: First02Slot3Tail11
theorem First02Slot3Horner10 : horner PinnedGamma First02Slot3Tail10 = (word 1199084536 396818641 1022091794 220639632 1929175371 1869844010 349549030 706483378) := by
  rw [First02Slot3Tail10]
  exact horner_step _ _ _ _ _ First02Slot3Horner11 First02Slot3Cell10
def First02Slot3Tail9 : List WideExact := (word 1493676673 0 0 0 0 0 0 0) :: First02Slot3Tail10
theorem First02Slot3Horner9 : horner PinnedGamma First02Slot3Tail9 = (word 1282904406 730577097 1635093382 321832919 257216519 1191371697 274564852 1690331968) := by
  rw [First02Slot3Tail9]
  exact horner_step _ _ _ _ _ First02Slot3Horner10 First02Slot3Cell9
def First02Slot3Tail8 : List WideExact := (word 551769186 0 0 0 0 0 0 0) :: First02Slot3Tail9
theorem First02Slot3Horner8 : horner PinnedGamma First02Slot3Tail8 = (word 198712625 1238072500 2130384699 1799389962 1143433857 2127427913 183568482 91502472) := by
  rw [First02Slot3Tail8]
  exact horner_step _ _ _ _ _ First02Slot3Horner9 First02Slot3Cell8
def First02Slot3Tail7 : List WideExact := (word 355507324 0 0 0 0 0 0 0) :: First02Slot3Tail8
theorem First02Slot3Horner7 : horner PinnedGamma First02Slot3Tail7 = (word 2038871682 24658986 1161881327 424952222 1983415078 1727061792 235564910 1266601386) := by
  rw [First02Slot3Tail7]
  exact horner_step _ _ _ _ _ First02Slot3Horner8 First02Slot3Cell7
def First02Slot3Tail6 : List WideExact := (word 1015659919 0 0 0 0 0 0 0) :: First02Slot3Tail7
theorem First02Slot3Horner6 : horner PinnedGamma First02Slot3Tail6 = (word 900182723 1821491194 2143671558 858962534 1498189111 2021063716 1791690570 911492990) := by
  rw [First02Slot3Tail6]
  exact horner_step _ _ _ _ _ First02Slot3Horner7 First02Slot3Cell6
def First02Slot3Tail5 : List WideExact := (word 617433504 0 0 0 0 0 0 0) :: First02Slot3Tail6
theorem First02Slot3Horner5 : horner PinnedGamma First02Slot3Tail5 = (word 442478555 178905613 291766120 250512501 1561660573 170830001 872011378 978715353) := by
  rw [First02Slot3Tail5]
  exact horner_step _ _ _ _ _ First02Slot3Horner6 First02Slot3Cell5
def First02Slot3Tail4 : List WideExact := (word 1373566400 0 0 0 0 0 0 0) :: First02Slot3Tail5
theorem First02Slot3Horner4 : horner PinnedGamma First02Slot3Tail4 = (word 261208220 86770953 1713217386 1142049839 532422846 365499937 1708960184 1198327101) := by
  rw [First02Slot3Tail4]
  exact horner_step _ _ _ _ _ First02Slot3Horner5 First02Slot3Cell4
def First02Slot3Tail3 : List WideExact := (word 1203655153 0 0 0 0 0 0 0) :: First02Slot3Tail4
theorem First02Slot3Horner3 : horner PinnedGamma First02Slot3Tail3 = (word 877843009 1451230258 425572188 1086565360 1692863414 1309952331 1157379432 1514565478) := by
  rw [First02Slot3Tail3]
  exact horner_step _ _ _ _ _ First02Slot3Horner4 First02Slot3Cell3
def First02Slot3Tail2 : List WideExact := (word 335646662 0 0 0 0 0 0 0) :: First02Slot3Tail3
theorem First02Slot3Horner2 : horner PinnedGamma First02Slot3Tail2 = (word 1426684140 587042321 1663567167 627755722 716565741 937740629 456629656 970418108) := by
  rw [First02Slot3Tail2]
  exact horner_step _ _ _ _ _ First02Slot3Horner3 First02Slot3Cell2
def First02Slot3Tail1 : List WideExact := (word 1296281363 0 0 0 0 0 0 0) :: First02Slot3Tail2
theorem First02Slot3Horner1 : horner PinnedGamma First02Slot3Tail1 = (word 722233370 176929653 98034691 1387861853 926127895 216351191 732733584 1187459900) := by
  rw [First02Slot3Tail1]
  exact horner_step _ _ _ _ _ First02Slot3Horner2 First02Slot3Cell1
def First02Slot3Tail0 : List WideExact := (word 1233554664 0 0 0 0 0 0 0) :: First02Slot3Tail1
theorem First02Slot3Horner0 : horner PinnedGamma First02Slot3Tail0 = (word 1583145308 214259152 296128657 2055313758 265355240 1923586501 99379365 1450313953) := by
  rw [First02Slot3Tail0]
  exact horner_step _ _ _ _ _ First02Slot3Horner1 First02Slot3Cell0
theorem First02Slot3Spine : List.ofFn First02Slot3 = First02Slot3Tail0 := by rfl
attribute [local irreducible] PinnedGamma word
theorem First02Slot3Actual : TwoFoldExtraction.batchedWord
    (LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
      (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2) PinnedGamma
    (AspisR1.childIndex (⟨18985,by omega⟩ : Fin 262144) 3) = (word 1583145308 214259152 296128657 2055313758 265355240 1923586501 99379365 1450313953) := by
  rw [first_batched_horner,First02Word3,First02Slot3Spine,First02Slot3Horner0]
#print axioms First02Slot3Actual
end AspisRefine.PinnedArithmetic
