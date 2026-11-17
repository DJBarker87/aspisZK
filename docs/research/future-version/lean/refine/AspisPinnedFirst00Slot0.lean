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
theorem First00Slot0Cell28 : (word 409022457 1304670245 1326931185 462621732 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 0 0 0 0 0 0 0 0) = (word 409022457 1304670245 1326931185 462621732 0 0 0 0) := by
  exact horner_zero_cell _ _
theorem First00Slot0Cell27 : (word 1918173085 2068984933 2794920 324458405 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 409022457 1304670245 1326931185 462621732 0 0 0 0) = (word 1190402387 1462983052 608084937 439439220 1185885365 743057510 1283022308 455613115) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (980085121484860640) 1190402387 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7848714143943811503) 1462983052 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (914534853320145556) 608084937 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4291941803513428682) 439439220 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-610846383558918193) 1185885365 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5945225217374079673) 743057510 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1709565598268533807) 1283022308 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4156217852036933247) 455613115 2147483647).mpr (by norm_num)
theorem First00Slot0Cell26 : (word 1882554993 1771558810 907145534 269773124 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1190402387 1462983052 608084937 439439220 1185885365 743057510 1283022308 455613115) = (word 1749205630 30860583 2145301952 304971851 971046462 1629149350 619389181 1336765945) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1192136167826136944) 1749205630 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16668465294325470053) 30860583 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2903186120936936694) 2145301952 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10543261870105239210) 304971851 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2511400667787848458) 971046462 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13864117717575687532) 1629149350 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3418487443417550989) 619389181 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7488023067492864859) 1336765945 2147483647).mpr (by norm_num)
theorem First00Slot0Cell25 : (word 2091193231 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1749205630 30860583 2145301952 304971851 971046462 1629149350 619389181 1336765945) = (word 1521337237 1377271810 1502831494 744689405 307030761 1475658745 508740781 1567530352) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-606875370280067212) 1521337237 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19532905670543268751) 1377271810 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3435706144276298356) 1502831494 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11129162136058436348) 744689405 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1981524384490018573) 307030761 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14995706861972216853) 1475658745 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4997543013738419939) 508740781 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10720386880918105931) 1567530352 2147483647).mpr (by norm_num)
theorem First00Slot0Cell24 : (word 2073562048 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1521337237 1377271810 1502831494 744689405 307030761 1475658745 508740781 1567530352) = (word 2115566703 2096497883 2135072907 50211767 736735671 567373770 1942577238 680954667) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-7017680770472830105) 2115566703 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18785676003858301761) 2096497883 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1043339029938438352) 2135072907 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11886424960183569064) 50211767 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3800485818919434969) 736735671 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16176608152908970230) 567373770 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (921684560007424484) 1942577238 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10865777688358980783) 680954667 2147483647).mpr (by norm_num)
theorem First00Slot0Cell23 : (word 764079352 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 2115566703 2096497883 2135072907 50211767 736735671 567373770 1942577238 680954667) = (word 179347593 1092633064 247418400 634637752 790482630 925398971 1213594631 1637559688) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (7231053079338870682) 179347593 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (25783772884223363130) 1092633064 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5937616688759570504) 247418400 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13444010331146706272) 634637752 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5907524868540617122) 790482630 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20895575694419982578) 925398971 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7688307421037545035) 1213594631 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10131631291152833425) 1637559688 2147483647).mpr (by norm_num)
theorem First00Slot0Cell22 : (word 680090812 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 179347593 1092633064 247418400 634637752 790482630 925398971 1213594631 1637559688) = (word 290173786 1358365094 1364806386 1899919315 325713632 547212934 98695745 375206130) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-8401511333832685709) 290173786 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16681923219186438162) 1358365094 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2175881782552044325) 1364806386 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9810282349579221038) 1899919315 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4631333264383698685) 325713632 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13604280241827976425) 547212934 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-123384435196383940) 98695745 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8110399419825870422) 375206130 2147483647).mpr (by norm_num)
theorem First00Slot0Cell21 : (word 1318660700 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 290173786 1358365094 1364806386 1899919315 325713632 547212934 98695745 375206130) = (word 1417461352 1026097592 2100984287 1663559049 1396399861 221866109 1395072594 1843536523) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-6376670646436776256) 1417461352 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13900525121784239567) 1026097592 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1210119552813177723) 2100984287 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8459778743292497316) 1663559049 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4332251388286738859) 1396399861 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9649936663171988466) 221866109 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-718200680001159744) 1395072594 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8945540362615144297) 1843536523 2147483647).mpr (by norm_num)
theorem First00Slot0Cell20 : (word 447108279 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1417461352 1026097592 2100984287 1663559049 1396399861 221866109 1395072594 1843536523) = (word 1615311811 790233018 1977390902 1158508328 708042532 1381029208 1859167352 918593172) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4659566743849801139) 1615311811 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (28253214421809813006) 790233018 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3779304382969349270) 1977390902 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13853216149515037124) 1158508328 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-638004050647242304) 708042532 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20128708034696430261) 1381029208 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4715664575724115091) 1859167352 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13461319238604042628) 918593172 2147483647).mpr (by norm_num)
theorem First00Slot0Cell19 : (word 1270769767 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1615311811 790233018 1977390902 1158508328 708042532 1381029208 1859167352 918593172) = (word 1384519870 149142049 521227655 418236790 1656487663 145333370 58845850 647229908) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (649404523730685132) 1384519870 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (26572904436287922820) 149142049 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3340503730752166051) 521227655 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13967944719586398724) 418236790 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3192917282592191547) 1656487663 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19672451583349911421) 145333370 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4748947357816757677) 58845850 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12542693089970667519) 647229908 2147483647).mpr (by norm_num)
theorem First00Slot0Cell18 : (word 1518336140 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1384519870 149142049 521227655 418236790 1656487663 145333370 58845850 647229908) = (word 616247150 1312572341 762393329 1831771215 1449183892 655106026 1486841841 251090702) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-192331437275232185) 616247150 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8989361355039113895) 1312572341 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4667581032791542400) 762393329 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6167661471539838322) 1831771215 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2508920511484778177) 1449183892 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7098087461544865288) 655106026 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3469166580885454513) 1486841841 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5099632582172886380) 251090702 2147483647).mpr (by norm_num)
theorem First00Slot0Cell17 : (word 851758858 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 616247150 1312572341 762393329 1831771215 1449183892 655106026 1486841841 251090702) = (word 2024875715 1330947034 1616259555 616339076 1563891177 1008517540 1519670644 2119282735) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-1949166036288090334) 2024875715 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20671927092740473729) 1330947034 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2333004423725656976) 1616259555 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12184417067282012409) 616339076 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1084081464902957367) 1563891177 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14646221653350619044) 1008517540 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2179991792111488892) 1519670644 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10203483493860479955) 2119282735 2147483647).mpr (by norm_num)
theorem First00Slot0Cell16 : (word 380619623 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 2024875715 1330947034 1616259555 616339076 1563891177 1008517540 1519670644 2119282735) = (word 1260799610 1106085749 1855618893 1466360524 1233516545 560894301 629779970 997734676) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-3821926308011920912) 1260799610 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (27450677844548827985) 1106085749 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3518709331785715792) 1855618893 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15400970032975473022) 1466360524 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (244645596759828546) 1233516545 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22167231255435471510) 560894301 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5153647755540746073) 629779970 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12985392252830185001) 997734676 2147483647).mpr (by norm_num)
theorem First00Slot0Cell15 : (word 1762374893 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1260799610 1106085749 1855618893 1466360524 1233516545 560894301 629779970 997734676) = (word 1727961832 1017141720 303449097 1039088211 774463272 48718530 1389379667 17890647) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-3129571281182422039) 1727961832 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20883562243641161574) 1017141720 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3023264325074464323) 303449097 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11695591960060431481) 1039088211 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-404790674443627237) 774463272 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15122629820609635161) 48718530 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3462304558787008773) 1389379667 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11243421289840356645) 17890647 2147483647).mpr (by norm_num)
theorem First00Slot0Cell14 : (word 419765019 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1727961832 1017141720 303449097 1039088211 774463272 48718530 1389379667 17890647) = (word 103467388 2000980538 1463386309 925054406 1988558014 1568331787 1081494712 1570095320) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (2768371970324320820) 103467388 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14942170204699494643) 2000980538 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4317663929869445077) 1463386309 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8535746217084786137) 925054406 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4820150478597636633) 1988558014 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11918415512342456451) 1568331787 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2934458440313190377) 1081494712 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6130632440817712485) 1570095320 2147483647).mpr (by norm_num)
theorem First00Slot0Cell13 : (word 260345198 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 103467388 2000980538 1463386309 925054406 1988558014 1568331787 1081494712 1570095320) = (word 595963961 98653999 77895426 270473810 1406335800 778613556 1637346118 1135733084) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-7241116992239768753) 595963961 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (24524477715882996242) 98653999 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-270313236972877844) 77895426 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15579851955683563697) 270473810 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4424863456652196105) 1406335800 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18924997362803966342) 778613556 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2704370475924469257) 1637346118 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13174660288257348068) 1135733084 2147483647).mpr (by norm_num)
theorem First00Slot0Cell12 : (word 1562590686 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 595963961 98653999 77895426 270473810 1406335800 778613556 1637346118 1135733084) = (word 9028118 540992839 45087362 622761872 1907048901 2093805011 1446432973 1153634102) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-1577826567678794779) 9028118 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15990210004001857205) 540992839 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2232521759640843541) 45087362 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8756429478958492447) 622761872 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1915760184039241292) 1907048901 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12180013610591631904) 2093805011 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3009816442170034326) 1446432973 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6553495096746945810) 1153634102 2147483647).mpr (by norm_num)
theorem First00Slot0Cell11 : (word 139466608 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 9028118 540992839 45087362 622761872 1907048901 2093805011 1446432973 1153634102) = (word 735695506 653284677 1371857499 928883616 452497744 1978617176 1985114521 1354351575) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-6284654406670943655) 735695506 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18021348267781977016) 653284677 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-729766743479275435) 1371857499 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12588166788769469854) 928883616 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1537300580846551352) 452497744 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14100976151200388899) 1978617176 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1105253751413089469) 1985114521 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9758142305077952098) 1354351575 2147483647).mpr (by norm_num)
theorem First00Slot0Cell10 : (word 793344289 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 735695506 653284677 1371857499 928883616 452497744 1978617176 1985114521 1354351575) = (word 860542102 1183614976 1493943200 433407681 474452099 1696339669 1668155462 1359774537) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4251236200292438479) 860542102 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (24930518880503630416) 1183614976 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-656014056758376897) 1493943200 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13574670971265052695) 433407681 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-713118815489977323) 474452099 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18872970522218959213) 1696339669 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2119647413732444183) 1668155462 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12087490855327086975) 1359774537 2147483647).mpr (by norm_num)
theorem First00Slot0Cell9 : (word 1290167810 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 860542102 1183614976 1493943200 433407681 474452099 1696339669 1668155462 1359774537) = (word 1964997554 1281948563 1154421988 1094757864 1039464443 525373551 411814593 1541641683) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-2877954047262813282) 1964997554 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (23146743625382459949) 1281948563 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-185287239403331477) 1154421988 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12922704570308843320) 1094757864 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-848881318044065253) 1039464443 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18396228642460368756) 525373551 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2846714177677470676) 411814593 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10998325344894699663) 1541641683 2147483647).mpr (by norm_num)
theorem First00Slot0Cell8 : (word 447760132 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1964997554 1281948563 1154421988 1094757864 1039464443 525373551 411814593 1541641683) = (word 1050620649 1733389522 431924437 2057991032 990033118 532770851 170903487 1055988067) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-6182653099241793692) 1050620649 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18322990706752274143) 1733389522 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1917816432515857680) 431924437 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11330185474522260517) 2057991032 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1976978407272875099) 990033118 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15377870658552666201) 532770851 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1985824492723742217) 170903487 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10161843587313359763) 1055988067 2147483647).mpr (by norm_num)
theorem First00Slot0Cell7 : (word 1532255589 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1050620649 1733389522 431924437 2057991032 990033118 532770851 170903487 1055988067) = (word 488600635 101284667 229184762 627981551 878061168 350967556 346970115 559205019) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-11045286970523586509) 488600635 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15383106689256517416) 101284667 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1383525214900478289) 229184762 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10999358378104526999) 627981551 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-5818455064182472051) 878061168 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12654864482056347292) 350967556 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1873119830242252509) 346970115 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10016244794697914228) 559205019 2147483647).mpr (by norm_num)
theorem First00Slot0Cell6 : (word 957303834 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 488600635 101284667 229184762 627981551 878061168 350967556 346970115 559205019) = (word 1487980167 1816257933 199121372 966255895 651061404 590603089 1311075846 705533657) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-2742365235245583402) 1487980167 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7841566242830563237) 1816257933 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1176696302167485377) 199121372 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4897652217502759834) 966255895 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-155533237649700372) 651061404 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5743690778963116710) 590603089 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (919534103611555644) 1311075846 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4387332093223876674) 705533657 2147483647).mpr (by norm_num)
theorem First00Slot0Cell5 : (word 425844574 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1487980167 1816257933 199121372 966255895 651061404 590603089 1311075846 705533657) = (word 1504261749 1084235265 892781597 1131679081 1966421837 111053997 855758054 907644644) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-3007124010122076884) 1504261749 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16993879801715709621) 1084235265 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (813021117620283217) 892781597 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10922250948890643114) 1131679081 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-110561563659285090) 1966421837 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14936490821527823906) 111053997 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (902711723435470295) 855758054 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7952786380652649659) 907644644 2147483647).mpr (by norm_num)
theorem First00Slot0Cell4 : (word 1311116385 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1504261749 1084235265 892781597 1131679081 1966421837 111053997 855758054 907644644) = (word 1856766249 1627807063 527455803 124810438 1150177837 967592824 238615842 431486338) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-1377865127131720901) 1856766249 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18613196909353346402) 1627807063 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4979559377959284860) 527455803 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11091810297383774046) 124810438 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1947200673166827721) 1150177837 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14127030667335283807) 967592824 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4200715660753443803) 238615842 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9150238414388304585) 431486338 2147483647).mpr (by norm_num)
theorem First00Slot0Cell3 : (word 256684996 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1856766249 1627807063 527455803 124810438 1150177837 967592824 238615842 431486338) = (word 1976127885 882489065 2129864118 589055043 953494813 550049721 1689859511 1416863270) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-59050586373560846) 1976127885 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11151658300856363679) 882489065 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2564440506402976667) 2129864118 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9594731146806925816) 589055043 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1422462036655864254) 953494813 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11393718856167709145) 550049721 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2470916308940901154) 1689859511 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6542947338088427077) 1416863270 2147483647).mpr (by norm_num)
theorem First00Slot0Cell2 : (word 1015855832 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1976127885 882489065 2129864118 589055043 953494813 550049721 1689859511 1416863270) = (word 700933622 854983823 1982777588 657339610 679742358 907679286 114260574 1083807638) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (2001027404016729681) 700933622 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (26142198682890438182) 854983823 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5363421245944717962) 1982777588 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12699954945243191647) 657339610 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3796553786368190586) 679742358 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19752593114017790113) 907679286 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6671887340192980477) 114260574 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11247627979442512760) 1083807638 2147483647).mpr (by norm_num)
theorem First00Slot0Cell1 : (word 371826749 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 700933622 854983823 1982777588 657339610 679742358 907679286 114260574 1083807638) = (word 1991031603 708990053 1446151059 1125445526 647794676 227067995 1764272582 1634611818) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-3461403548577727595) 1991031603 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15582507360453784733) 708990053 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (867353319878662420) 1446151059 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8856740686880440863) 1125445526 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2293390065503300561) 647794676 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11543853285897192843) 227067995 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2678406058729369993) 1764272582 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9086511692337817069) 1634611818 2147483647).mpr (by norm_num)
theorem First00Slot0Cell0 : (word 1394404348 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1991031603 708990053 1446151059 1125445526 647794676 227067995 1764272582 1634611818) = (word 669431061 1410474659 1914442063 1884457285 1709514831 1224453512 1524920330 1249109226) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-2025660642100255660) 669431061 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (24926652070136094371) 1410474659 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3738331210965426291) 1914442063 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11785154546667878918) 1884457285 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1807960411035061115) 1709514831 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18911260666274191042) 1224453512 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4231886563269612345) 1524920330 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10716219080844809204) 1249109226 2147483647).mpr (by norm_num)
def First00Slot0Tail29 : List WideExact := []
theorem First00Slot0Horner29 : horner PinnedGamma First00Slot0Tail29 = (word 0 0 0 0 0 0 0 0) := by rfl
def First00Slot0Tail28 : List WideExact := (word 409022457 1304670245 1326931185 462621732 0 0 0 0) :: First00Slot0Tail29
theorem First00Slot0Horner28 : horner PinnedGamma First00Slot0Tail28 = (word 409022457 1304670245 1326931185 462621732 0 0 0 0) := by
  rw [First00Slot0Tail28]
  exact horner_step _ _ _ _ _ First00Slot0Horner29 First00Slot0Cell28
def First00Slot0Tail27 : List WideExact := (word 1918173085 2068984933 2794920 324458405 0 0 0 0) :: First00Slot0Tail28
theorem First00Slot0Horner27 : horner PinnedGamma First00Slot0Tail27 = (word 1190402387 1462983052 608084937 439439220 1185885365 743057510 1283022308 455613115) := by
  rw [First00Slot0Tail27]
  exact horner_step _ _ _ _ _ First00Slot0Horner28 First00Slot0Cell27
def First00Slot0Tail26 : List WideExact := (word 1882554993 1771558810 907145534 269773124 0 0 0 0) :: First00Slot0Tail27
theorem First00Slot0Horner26 : horner PinnedGamma First00Slot0Tail26 = (word 1749205630 30860583 2145301952 304971851 971046462 1629149350 619389181 1336765945) := by
  rw [First00Slot0Tail26]
  exact horner_step _ _ _ _ _ First00Slot0Horner27 First00Slot0Cell26
def First00Slot0Tail25 : List WideExact := (word 2091193231 0 0 0 0 0 0 0) :: First00Slot0Tail26
theorem First00Slot0Horner25 : horner PinnedGamma First00Slot0Tail25 = (word 1521337237 1377271810 1502831494 744689405 307030761 1475658745 508740781 1567530352) := by
  rw [First00Slot0Tail25]
  exact horner_step _ _ _ _ _ First00Slot0Horner26 First00Slot0Cell25
def First00Slot0Tail24 : List WideExact := (word 2073562048 0 0 0 0 0 0 0) :: First00Slot0Tail25
theorem First00Slot0Horner24 : horner PinnedGamma First00Slot0Tail24 = (word 2115566703 2096497883 2135072907 50211767 736735671 567373770 1942577238 680954667) := by
  rw [First00Slot0Tail24]
  exact horner_step _ _ _ _ _ First00Slot0Horner25 First00Slot0Cell24
def First00Slot0Tail23 : List WideExact := (word 764079352 0 0 0 0 0 0 0) :: First00Slot0Tail24
theorem First00Slot0Horner23 : horner PinnedGamma First00Slot0Tail23 = (word 179347593 1092633064 247418400 634637752 790482630 925398971 1213594631 1637559688) := by
  rw [First00Slot0Tail23]
  exact horner_step _ _ _ _ _ First00Slot0Horner24 First00Slot0Cell23
def First00Slot0Tail22 : List WideExact := (word 680090812 0 0 0 0 0 0 0) :: First00Slot0Tail23
theorem First00Slot0Horner22 : horner PinnedGamma First00Slot0Tail22 = (word 290173786 1358365094 1364806386 1899919315 325713632 547212934 98695745 375206130) := by
  rw [First00Slot0Tail22]
  exact horner_step _ _ _ _ _ First00Slot0Horner23 First00Slot0Cell22
def First00Slot0Tail21 : List WideExact := (word 1318660700 0 0 0 0 0 0 0) :: First00Slot0Tail22
theorem First00Slot0Horner21 : horner PinnedGamma First00Slot0Tail21 = (word 1417461352 1026097592 2100984287 1663559049 1396399861 221866109 1395072594 1843536523) := by
  rw [First00Slot0Tail21]
  exact horner_step _ _ _ _ _ First00Slot0Horner22 First00Slot0Cell21
def First00Slot0Tail20 : List WideExact := (word 447108279 0 0 0 0 0 0 0) :: First00Slot0Tail21
theorem First00Slot0Horner20 : horner PinnedGamma First00Slot0Tail20 = (word 1615311811 790233018 1977390902 1158508328 708042532 1381029208 1859167352 918593172) := by
  rw [First00Slot0Tail20]
  exact horner_step _ _ _ _ _ First00Slot0Horner21 First00Slot0Cell20
def First00Slot0Tail19 : List WideExact := (word 1270769767 0 0 0 0 0 0 0) :: First00Slot0Tail20
theorem First00Slot0Horner19 : horner PinnedGamma First00Slot0Tail19 = (word 1384519870 149142049 521227655 418236790 1656487663 145333370 58845850 647229908) := by
  rw [First00Slot0Tail19]
  exact horner_step _ _ _ _ _ First00Slot0Horner20 First00Slot0Cell19
def First00Slot0Tail18 : List WideExact := (word 1518336140 0 0 0 0 0 0 0) :: First00Slot0Tail19
theorem First00Slot0Horner18 : horner PinnedGamma First00Slot0Tail18 = (word 616247150 1312572341 762393329 1831771215 1449183892 655106026 1486841841 251090702) := by
  rw [First00Slot0Tail18]
  exact horner_step _ _ _ _ _ First00Slot0Horner19 First00Slot0Cell18
def First00Slot0Tail17 : List WideExact := (word 851758858 0 0 0 0 0 0 0) :: First00Slot0Tail18
theorem First00Slot0Horner17 : horner PinnedGamma First00Slot0Tail17 = (word 2024875715 1330947034 1616259555 616339076 1563891177 1008517540 1519670644 2119282735) := by
  rw [First00Slot0Tail17]
  exact horner_step _ _ _ _ _ First00Slot0Horner18 First00Slot0Cell17
def First00Slot0Tail16 : List WideExact := (word 380619623 0 0 0 0 0 0 0) :: First00Slot0Tail17
theorem First00Slot0Horner16 : horner PinnedGamma First00Slot0Tail16 = (word 1260799610 1106085749 1855618893 1466360524 1233516545 560894301 629779970 997734676) := by
  rw [First00Slot0Tail16]
  exact horner_step _ _ _ _ _ First00Slot0Horner17 First00Slot0Cell16
def First00Slot0Tail15 : List WideExact := (word 1762374893 0 0 0 0 0 0 0) :: First00Slot0Tail16
theorem First00Slot0Horner15 : horner PinnedGamma First00Slot0Tail15 = (word 1727961832 1017141720 303449097 1039088211 774463272 48718530 1389379667 17890647) := by
  rw [First00Slot0Tail15]
  exact horner_step _ _ _ _ _ First00Slot0Horner16 First00Slot0Cell15
def First00Slot0Tail14 : List WideExact := (word 419765019 0 0 0 0 0 0 0) :: First00Slot0Tail15
theorem First00Slot0Horner14 : horner PinnedGamma First00Slot0Tail14 = (word 103467388 2000980538 1463386309 925054406 1988558014 1568331787 1081494712 1570095320) := by
  rw [First00Slot0Tail14]
  exact horner_step _ _ _ _ _ First00Slot0Horner15 First00Slot0Cell14
def First00Slot0Tail13 : List WideExact := (word 260345198 0 0 0 0 0 0 0) :: First00Slot0Tail14
theorem First00Slot0Horner13 : horner PinnedGamma First00Slot0Tail13 = (word 595963961 98653999 77895426 270473810 1406335800 778613556 1637346118 1135733084) := by
  rw [First00Slot0Tail13]
  exact horner_step _ _ _ _ _ First00Slot0Horner14 First00Slot0Cell13
def First00Slot0Tail12 : List WideExact := (word 1562590686 0 0 0 0 0 0 0) :: First00Slot0Tail13
theorem First00Slot0Horner12 : horner PinnedGamma First00Slot0Tail12 = (word 9028118 540992839 45087362 622761872 1907048901 2093805011 1446432973 1153634102) := by
  rw [First00Slot0Tail12]
  exact horner_step _ _ _ _ _ First00Slot0Horner13 First00Slot0Cell12
def First00Slot0Tail11 : List WideExact := (word 139466608 0 0 0 0 0 0 0) :: First00Slot0Tail12
theorem First00Slot0Horner11 : horner PinnedGamma First00Slot0Tail11 = (word 735695506 653284677 1371857499 928883616 452497744 1978617176 1985114521 1354351575) := by
  rw [First00Slot0Tail11]
  exact horner_step _ _ _ _ _ First00Slot0Horner12 First00Slot0Cell11
def First00Slot0Tail10 : List WideExact := (word 793344289 0 0 0 0 0 0 0) :: First00Slot0Tail11
theorem First00Slot0Horner10 : horner PinnedGamma First00Slot0Tail10 = (word 860542102 1183614976 1493943200 433407681 474452099 1696339669 1668155462 1359774537) := by
  rw [First00Slot0Tail10]
  exact horner_step _ _ _ _ _ First00Slot0Horner11 First00Slot0Cell10
def First00Slot0Tail9 : List WideExact := (word 1290167810 0 0 0 0 0 0 0) :: First00Slot0Tail10
theorem First00Slot0Horner9 : horner PinnedGamma First00Slot0Tail9 = (word 1964997554 1281948563 1154421988 1094757864 1039464443 525373551 411814593 1541641683) := by
  rw [First00Slot0Tail9]
  exact horner_step _ _ _ _ _ First00Slot0Horner10 First00Slot0Cell9
def First00Slot0Tail8 : List WideExact := (word 447760132 0 0 0 0 0 0 0) :: First00Slot0Tail9
theorem First00Slot0Horner8 : horner PinnedGamma First00Slot0Tail8 = (word 1050620649 1733389522 431924437 2057991032 990033118 532770851 170903487 1055988067) := by
  rw [First00Slot0Tail8]
  exact horner_step _ _ _ _ _ First00Slot0Horner9 First00Slot0Cell8
def First00Slot0Tail7 : List WideExact := (word 1532255589 0 0 0 0 0 0 0) :: First00Slot0Tail8
theorem First00Slot0Horner7 : horner PinnedGamma First00Slot0Tail7 = (word 488600635 101284667 229184762 627981551 878061168 350967556 346970115 559205019) := by
  rw [First00Slot0Tail7]
  exact horner_step _ _ _ _ _ First00Slot0Horner8 First00Slot0Cell7
def First00Slot0Tail6 : List WideExact := (word 957303834 0 0 0 0 0 0 0) :: First00Slot0Tail7
theorem First00Slot0Horner6 : horner PinnedGamma First00Slot0Tail6 = (word 1487980167 1816257933 199121372 966255895 651061404 590603089 1311075846 705533657) := by
  rw [First00Slot0Tail6]
  exact horner_step _ _ _ _ _ First00Slot0Horner7 First00Slot0Cell6
def First00Slot0Tail5 : List WideExact := (word 425844574 0 0 0 0 0 0 0) :: First00Slot0Tail6
theorem First00Slot0Horner5 : horner PinnedGamma First00Slot0Tail5 = (word 1504261749 1084235265 892781597 1131679081 1966421837 111053997 855758054 907644644) := by
  rw [First00Slot0Tail5]
  exact horner_step _ _ _ _ _ First00Slot0Horner6 First00Slot0Cell5
def First00Slot0Tail4 : List WideExact := (word 1311116385 0 0 0 0 0 0 0) :: First00Slot0Tail5
theorem First00Slot0Horner4 : horner PinnedGamma First00Slot0Tail4 = (word 1856766249 1627807063 527455803 124810438 1150177837 967592824 238615842 431486338) := by
  rw [First00Slot0Tail4]
  exact horner_step _ _ _ _ _ First00Slot0Horner5 First00Slot0Cell4
def First00Slot0Tail3 : List WideExact := (word 256684996 0 0 0 0 0 0 0) :: First00Slot0Tail4
theorem First00Slot0Horner3 : horner PinnedGamma First00Slot0Tail3 = (word 1976127885 882489065 2129864118 589055043 953494813 550049721 1689859511 1416863270) := by
  rw [First00Slot0Tail3]
  exact horner_step _ _ _ _ _ First00Slot0Horner4 First00Slot0Cell3
def First00Slot0Tail2 : List WideExact := (word 1015855832 0 0 0 0 0 0 0) :: First00Slot0Tail3
theorem First00Slot0Horner2 : horner PinnedGamma First00Slot0Tail2 = (word 700933622 854983823 1982777588 657339610 679742358 907679286 114260574 1083807638) := by
  rw [First00Slot0Tail2]
  exact horner_step _ _ _ _ _ First00Slot0Horner3 First00Slot0Cell2
def First00Slot0Tail1 : List WideExact := (word 371826749 0 0 0 0 0 0 0) :: First00Slot0Tail2
theorem First00Slot0Horner1 : horner PinnedGamma First00Slot0Tail1 = (word 1991031603 708990053 1446151059 1125445526 647794676 227067995 1764272582 1634611818) := by
  rw [First00Slot0Tail1]
  exact horner_step _ _ _ _ _ First00Slot0Horner2 First00Slot0Cell1
def First00Slot0Tail0 : List WideExact := (word 1394404348 0 0 0 0 0 0 0) :: First00Slot0Tail1
theorem First00Slot0Horner0 : horner PinnedGamma First00Slot0Tail0 = (word 669431061 1410474659 1914442063 1884457285 1709514831 1224453512 1524920330 1249109226) := by
  rw [First00Slot0Tail0]
  exact horner_step _ _ _ _ _ First00Slot0Horner1 First00Slot0Cell0
theorem First00Slot0Spine : List.ofFn First00Slot0 = First00Slot0Tail0 := by rfl
attribute [local irreducible] PinnedGamma word
theorem First00Slot0Actual : TwoFoldExtraction.batchedWord
    (LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
      (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2) PinnedGamma
    (AspisR1.childIndex (⟨44215,by omega⟩ : Fin 262144) 0) = (word 669431061 1410474659 1914442063 1884457285 1709514831 1224453512 1524920330 1249109226) := by
  rw [first_batched_horner,First00Word0,First00Slot0Spine,First00Slot0Horner0]
#print axioms First00Slot0Actual
end AspisRefine.PinnedArithmetic
