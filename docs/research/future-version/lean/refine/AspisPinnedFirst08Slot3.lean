import AspisPinnedFirst08Inputs
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft OraclePortStoredDecisionDraftC4
open AspisRefine.Pinned AspisRefine.PinnedCertificates
attribute [local irreducible] proofBytes words
theorem First08Slot3Cell28 : (word 1901329684 305165812 548324297 170391570 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 0 0 0 0 0 0 0 0) = (word 1901329684 305165812 548324297 170391570 0 0 0 0) := by
  exact horner_zero_cell _ _
theorem First08Slot3Cell27 : (word 141755417 1193630140 364616131 1113997174 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1901329684 305165812 548324297 170391570 0 0 0 0) = (word 2123863361 1332833388 1646625247 419149602 1857372951 1145166106 1707155454 160824316) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (3071111516680488435) 2123863361 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4358889020839012219) 1332833388 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3450163998616624670) 1646625247 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2943811519060028716) 419149602 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3697851298781229763) 1857372951 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4659066273398862059) 1145166106 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2109796313577168603) 1707155454 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2284262195660280641) 160824316 2147483647).mpr (by norm_num)
theorem First08Slot3Cell26 : (word 94727835 1476273833 1644292593 450306263 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 2123863361 1332833388 1646625247 419149602 1857372951 1145166106 1707155454 160824316) = (word 1008406922 1758419591 871394960 1712278896 1765623692 371966982 151045129 710777312) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (7745138340019735799) 1008406922 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (23789316783680657245) 1758419591 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7663679373856913148) 871394960 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14312750248635471972) 1712278896 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8318632743585568443) 1765623692 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18632873632887553104) 371966982 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7892660696808163803) 151045129 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10622188180222929440) 710777312 2147483647).mpr (by norm_num)
theorem First08Slot3Cell25 : (word 1491963469 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1008406922 1758419591 871394960 1712278896 1765623692 371966982 151045129 710777312) = (word 245931366 601239935 2128148170 1300487425 1667502411 1613870623 1499840459 650686327) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-6105966594303582736) 245931366 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16210474195541809330) 601239935 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1812472444247249567) 2128148170 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11400950776534875224) 1300487425 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2576452020740891591) 1667502411 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12566293901858099882) 1613870623 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1212937928984710798) 1499840459 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9943432109027514833) 650686327 2147483647).mpr (by norm_num)
theorem First08Slot3Cell24 : (word 759640923 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 245931366 601239935 2128148170 1300487425 1667502411 1613870623 1499840459 650686327) = (word 392235192 1479767875 1252959242 637468126 51500856 1604779183 1283087446 1940379584) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-153071667598283658) 392235192 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (25256447576326118587) 1479767875 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3031500037479369112) 1252959242 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13850028398498586358) 637468126 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1805354614065071694) 51500856 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16803898660642364178) 1604779183 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5015526192896599894) 1283087446 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12893706682857196522) 1940379584 2147483647).mpr (by norm_num)
theorem First08Slot3Cell23 : (word 1460265112 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 392235192 1479767875 1252959242 637468126 51500856 1604779183 1283087446 1940379584) = (word 1509425657 1691473735 100922981 1751928463 1508059422 128671800 1042596197 714659574) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-9315138190584837211) 1509425657 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21501923934914050936) 1691473735 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3792582323820043915) 100922981 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12166348879746118364) 1751928463 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-6277180007460817653) 1508059422 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17634662734609354638) 128671800 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-81816059301455887) 1042596197 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10980846459268709274) 714659574 2147483647).mpr (by norm_num)
theorem First08Slot3Cell22 : (word 401713399 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1509425657 1691473735 100922981 1751928463 1508059422 128671800 1042596197 714659574) = (word 1087754403 929517103 1422086834 1681172214 291538220 1794779031 1150998327 284003475) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4935878790164949028) 1087754403 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17924636580386249259) 929517103 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2343103364813460097) 1422086834 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11699676214753588197) 1681172214 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-339115245554756554) 291538220 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14536733338560918445) 1794779031 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (995970253403327457) 1150998327 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9136190873302270510) 284003475 2147483647).mpr (by norm_num)
theorem First08Slot3Cell21 : (word 1299501752 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1087754403 929517103 1422086834 1681172214 291538220 1794779031 1150998327 284003475) = (word 1272740755 1420740993 112620398 2098382390 2129196791 1438792306 1771064855 184315905) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-2938254832564565508) 1272740755 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20088809081360037540) 1420740993 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-47769833017057216) 112620398 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12361067340546972594) 2098382390 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (73927569058803073) 2129196791 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15014272321920133166) 1438792306 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (852649823942597913) 1771064855 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11424867141881552826) 184315905 2147483647).mpr (by norm_num)
theorem First08Slot3Cell20 : (word 1325687677 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1272740755 1420740993 112620398 2098382390 2129196791 1438792306 1771064855 184315905) = (word 1348777724 1633801256 1898676190 994503333 571708738 772354554 813321098 1386046868) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-3121021990249109269) 1348777724 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22964797730144854122) 1633801256 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2751520371588777336) 1898676190 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15835598768931092550) 994503333 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2339743589290128502) 571708738 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17595828025380262205) 772354554 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1711936323108356482) 813321098 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12169165656370595377) 1386046868 2147483647).mpr (by norm_num)
theorem First08Slot3Cell19 : (word 1364820801 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1348777724 1633801256 1898676190 994503333 571708738 772354554 813321098 1386046868) = (word 2067431502 1289434476 611960309 1469049501 671111800 1155870551 1586722485 1381659060) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4279057019383642192) 2067431502 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21790267287496690716) 1289434476 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1015499613031511788) 611960309 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12119215721547806113) 1469049501 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2242412265443842401) 671111800 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17213869392385624399) 1155870551 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2754979692554233815) 1586722485 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11204656877061050769) 1381659060 2147483647).mpr (by norm_num)
theorem First08Slot3Cell18 : (word 2089855618 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 2067431502 1289434476 611960309 1469049501 671111800 1155870551 1586722485 1381659060) = (word 1143392473 1497762758 1154145345 1673787950 1849940547 1614678705 1099851918 1420850167) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-6218407398348998139) 1143392473 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (23131243206745828729) 1497762758 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (717591754972336245) 1154145345 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13960087243533817703) 1673787950 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-653440821237459918) 1849940547 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19295813447403244156) 1614678705 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (941663095601462621) 1099851918 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11619894282871907171) 1420850167 2147483647).mpr (by norm_num)
theorem First08Slot3Cell17 : (word 1833602263 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1143392473 1497762758 1154145345 1673787950 1849940547 1614678705 1099851918 1420850167) = (word 547403218 535576962 198579105 960684157 115964278 588979804 321179633 958578719) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-8097173962622068873) 547403218 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (24958496318283544872) 535576962 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (729930542217403317) 198579105 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16231296659051549657) 960684157 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2712285272112796766) 115964278 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19423692408179489709) 588979804 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1772447051669492105) 321179633 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14086838054151372534) 958578719 2147483647).mpr (by norm_num)
theorem First08Slot3Cell16 : (word 476411938 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 547403218 535576962 198579105 960684157 115964278 588979804 321179633 958578719) = (word 384602176 816619045 646750108 400547746 1293423585 127558916 1262451778 267566902) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-7549126523933665943) 384602176 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9051304669937351387) 816619045 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2063030229130062403) 646750108 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5757238471417936859) 400547746 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3989233318648264443) 1293423585 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7541811830071925045) 127558916 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1660806824899102137) 1262451778 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5589019183792939145) 267566902 2147483647).mpr (by norm_num)
theorem First08Slot3Cell15 : (word 1256124918 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 384602176 816619045 646750108 400547746 1293423585 127558916 1262451778 267566902) = (word 116667544 707519432 1270987295 199319206 257508621 2129971490 596369116 132720429) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (2893385254798980985) 116667544 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14094854324739239196) 707519432 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3725987113541762827) 1270987295 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7409040997230638996) 199319206 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3251053556905354516) 257508621 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10031342314976694209) 2129971490 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4132661610132507438) 596369116 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5444942716926984721) 132720429 2147483647).mpr (by norm_num)
theorem First08Slot3Cell14 : (word 538583236 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 116667544 707519432 1270987295 199319206 257508621 2129971490 596369116 132720429) = (word 1526496750 1549881730 168170438 1247626540 1097049422 1132422264 1573536727 464843057) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-516675389891563266) 1526496750 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11949247525601988319) 1549881730 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1279779515470744281) 168170438 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8509265147732119048) 1247626540 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-428301222009182031) 1097049422 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9452776186156507327) 1132422264 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1247333328523849148) 1573536727 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7384805744744119754) 464843057 2147483647).mpr (by norm_num)
theorem First08Slot3Cell13 : (word 2100279698 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1526496750 1549881730 168170438 1247626540 1097049422 1132422264 1573536727 464843057) = (word 1364324325 736600242 1447977818 496242205 1503679461 158970367 1958685217 23643334) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-2295928330327982796) 1364324325 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19238413860783159738) 736600242 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1561921349615895800) 1447977818 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12874325046645913924) 496242205 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1499899011174164349) 1503679461 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16156427948021997247) 158970367 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1354015757384175057) 1958685217 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9492926441255172137) 23643334 2147483647).mpr (by norm_num)
theorem First08Slot3Cell12 : (word 1053396465 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1364324325 736600242 1447977818 496242205 1503679461 158970367 1958685217 23643334) = (word 1390302761 670479311 829097163 2198045 1063359167 507094135 112509158 748571732) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (9070316495709265040) 1390302761 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21185363667989013445) 670479311 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7913957758817466236) 829097163 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10275097220205286692) 2198045 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8794518505640215237) 1063359167 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14860551170191201112) 507094135 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7865111823063172564) 112509158 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7778795442937438679) 748571732 2147483647).mpr (by norm_num)
theorem First08Slot3Cell11 : (word 1348633126 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1390302761 670479311 829097163 2198045 1063359167 507094135 112509158 748571732) = (word 513650910 17114562 800500528 934916174 940592898 591494971 357471799 525017236) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-38674225758700320) 513650910 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9730375363807325202) 17114562 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3091935595562607898) 800500528 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6723666523964779044) 934916174 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1342724525720841555) 940592898 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8673800598170267609) 591494971 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3202827037855785413) 357471799 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5348019755911162191) 525017236 2147483647).mpr (by norm_num)
theorem First08Slot3Cell10 : (word 2050812620 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 513650910 17114562 800500528 934916174 940592898 591494971 357471799 525017236) = (word 1307219121 246757323 779920031 655383618 509264093 1738489272 1421751318 1606061407) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-2473607803033182444) 1307219121 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10766350971037659508) 246757323 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1639566839283109866) 779920031 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6270502686249304656) 655383618 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (126979009896809316) 509264093 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7194017726098222004) 1738489272 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1594727901066623727) 1421751318 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6271132058822343323) 1606061407 2147483647).mpr (by norm_num)
theorem First08Slot3Cell9 : (word 1613503305 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1307219121 246757323 779920031 655383618 509264093 1738489272 1421751318 1606061407) = (word 1253253187 1201299247 1038414802 1826385746 452120467 355404143 445211416 2103707932) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-5848042981826496388) 1253253187 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19736698419608859106) 1201299247 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-419219842289651642) 1038414802 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11475505490819682413) 1826385746 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-980142683141495621) 452120467 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16048609756444544597) 355404143 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1251538716704156526) 445211416 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10085567168242894156) 2103707932 2147483647).mpr (by norm_num)
theorem First08Slot3Cell8 : (word 1973481516 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1253253187 1201299247 1038414802 1826385746 452120467 355404143 445211416 2103707932) = (word 2069815381 239054995 2081429492 148789691 1522232443 2090428501 557072996 1175607193) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-13045417207277542397) 2069815381 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19399297644287189941) 239054995 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1786422046060354885) 2081429492 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10816426645307982917) 148789691 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-7156168856135069745) 1522232443 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15358516004180235893) 2090428501 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1121710725659197871) 557072996 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11091039081222358279) 1175607193 2147483647).mpr (by norm_num)
theorem First08Slot3Cell7 : (word 1748453624 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 2069815381 239054995 2081429492 148789691 1522232443 2090428501 557072996 1175607193) = (word 1502169496 891097780 1542470902 1568019302 2088548203 1064676611 1525612788 1634557101) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (527111929368931989) 1502169496 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20138833378799914540) 891097780 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4427311571631229984) 1542470902 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13033973152448913495) 1568019302 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3280714557771601511) 2088548203 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16174035895346412824) 1064676611 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5785500978687675386) 1525612788 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11580866430681111385) 1634557101 2147483647).mpr (by norm_num)
theorem First08Slot3Cell6 : (word 1578206945 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1502169496 891097780 1542470902 1568019302 2088548203 1064676611 1525612788 1634557101) = (word 3276436 1167807955 1370457563 1663384729 911531972 568243471 224674442 717599947) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4680177395857578068) 3276436 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (28102298213598134051) 1167807955 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3928794833608753583) 1370457563 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15907054447560413467) 1663384729 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (603337949602768494) 911531972 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20693331536081305153) 568243471 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4567302638384684911) 224674442 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14171345847567006938) 717599947 2147483647).mpr (by norm_num)
theorem First08Slot3Cell5 : (word 972441895 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 3276436 1167807955 1370457563 1663384729 911531972 568243471 224674442 717599947) = (word 660310226 453531816 316818122 828215262 392499357 2059559693 1044968845 293884079) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-6668596885517581338) 660310226 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15348781510711095736) 453531816 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-558645036256613327) 316818122 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9072039260215892116) 828215262 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4329249479882556532) 392499357 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10360913267251981210) 2059559693 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (360054204586958533) 1044968845 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9351900462429966549) 293884079 2147483647).mpr (by norm_num)
theorem First08Slot3Cell4 : (word 2115398419 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 660310226 453531816 316818122 828215262 392499357 2059559693 1044968845 293884079) = (word 309463800 2037779537 1167331352 568507015 1115627988 587866675 460546752 54768990) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-3428149214082203119) 309463800 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13123189841342246156) 2037779537 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1437543608176972624) 1167331352 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9599694114638580902) 568507015 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-158249700919373732) 1115627988 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10814559410863477048) 587866675 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-411489576048184850) 460546752 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7860416418730743600) 54768990 2147483647).mpr (by norm_num)
theorem First08Slot3Cell3 : (word 1101804586 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 309463800 2037779537 1167331352 568507015 1115627988 587866675 460546752 54768990) = (word 584081272 1122469087 72308697 1270243015 1267203781 239203902 2029196367 97171953) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (523076697156464768) 584081272 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13407839936003118616) 1122469087 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1516025971981636779) 72308697 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9164946412613763677) 1270243015 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-356836316141356992) 1267203781 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10636096153580205065) 239203902 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2695742861980249244) 2029196367 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7069450959827714445) 97171953 2147483647).mpr (by norm_num)
theorem First08Slot3Cell2 : (word 775970867 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 584081272 1122469087 72308697 1270243015 1267203781 239203902 2029196367 97171953) = (word 1258151552 1546439771 1260268054 750502661 632866705 1328867591 81279537 638141749) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1151655952412761223) 1258151552 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18356765541238841943) 1546439771 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3058051014197077938) 1260268054 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10067520886846372147) 750502661 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3456122523841432913) 632866705 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13298247330237722122) 1328867591 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2666581391463220965) 81279537 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7227158197297035526) 638141749 2147483647).mpr (by norm_num)
theorem First08Slot3Cell1 : (word 1711323710 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1258151552 1546439771 1260268054 750502661 632866705 1328867591 81279537 638141749) = (word 1590058673 2018192958 861959195 1390655399 18024626 618955489 1676483778 1415270631) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-3831912695051731127) 1590058673 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13778622973036211469) 2018192958 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11700941322276920) 861959195 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10293863149176974248) 1390655399 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2071618723385260748) 18024626 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12119015693333412286) 618955489 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1023056344909339676) 1676483778 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8910142665531388366) 1415270631 2147483647).mpr (by norm_num)
theorem First08Slot3Cell0 : (word 882015427 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1590058673 2018192958 861959195 1390655399 18024626 618955489 1676483778 1415270631) = (word 2067260799 779269952 1145933140 323367039 847756775 2142121627 408938017 1973598419) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-6370468386596926465) 2067260799 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (23350592850793776709) 779269952 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-783510760376714470) 1145933140 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12886110988631072037) 323367039 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2733805756910888548) 847756775 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19461614840634873708) 2142121627 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (414187473508297601) 408938017 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10813071543236770371) 1973598419 2147483647).mpr (by norm_num)
def First08Slot3Tail29 : List WideExact := []
theorem First08Slot3Horner29 : horner PinnedGamma First08Slot3Tail29 = (word 0 0 0 0 0 0 0 0) := by rfl
def First08Slot3Tail28 : List WideExact := (word 1901329684 305165812 548324297 170391570 0 0 0 0) :: First08Slot3Tail29
theorem First08Slot3Horner28 : horner PinnedGamma First08Slot3Tail28 = (word 1901329684 305165812 548324297 170391570 0 0 0 0) := by
  rw [First08Slot3Tail28]
  exact horner_step _ _ _ _ _ First08Slot3Horner29 First08Slot3Cell28
def First08Slot3Tail27 : List WideExact := (word 141755417 1193630140 364616131 1113997174 0 0 0 0) :: First08Slot3Tail28
theorem First08Slot3Horner27 : horner PinnedGamma First08Slot3Tail27 = (word 2123863361 1332833388 1646625247 419149602 1857372951 1145166106 1707155454 160824316) := by
  rw [First08Slot3Tail27]
  exact horner_step _ _ _ _ _ First08Slot3Horner28 First08Slot3Cell27
def First08Slot3Tail26 : List WideExact := (word 94727835 1476273833 1644292593 450306263 0 0 0 0) :: First08Slot3Tail27
theorem First08Slot3Horner26 : horner PinnedGamma First08Slot3Tail26 = (word 1008406922 1758419591 871394960 1712278896 1765623692 371966982 151045129 710777312) := by
  rw [First08Slot3Tail26]
  exact horner_step _ _ _ _ _ First08Slot3Horner27 First08Slot3Cell26
def First08Slot3Tail25 : List WideExact := (word 1491963469 0 0 0 0 0 0 0) :: First08Slot3Tail26
theorem First08Slot3Horner25 : horner PinnedGamma First08Slot3Tail25 = (word 245931366 601239935 2128148170 1300487425 1667502411 1613870623 1499840459 650686327) := by
  rw [First08Slot3Tail25]
  exact horner_step _ _ _ _ _ First08Slot3Horner26 First08Slot3Cell25
def First08Slot3Tail24 : List WideExact := (word 759640923 0 0 0 0 0 0 0) :: First08Slot3Tail25
theorem First08Slot3Horner24 : horner PinnedGamma First08Slot3Tail24 = (word 392235192 1479767875 1252959242 637468126 51500856 1604779183 1283087446 1940379584) := by
  rw [First08Slot3Tail24]
  exact horner_step _ _ _ _ _ First08Slot3Horner25 First08Slot3Cell24
def First08Slot3Tail23 : List WideExact := (word 1460265112 0 0 0 0 0 0 0) :: First08Slot3Tail24
theorem First08Slot3Horner23 : horner PinnedGamma First08Slot3Tail23 = (word 1509425657 1691473735 100922981 1751928463 1508059422 128671800 1042596197 714659574) := by
  rw [First08Slot3Tail23]
  exact horner_step _ _ _ _ _ First08Slot3Horner24 First08Slot3Cell23
def First08Slot3Tail22 : List WideExact := (word 401713399 0 0 0 0 0 0 0) :: First08Slot3Tail23
theorem First08Slot3Horner22 : horner PinnedGamma First08Slot3Tail22 = (word 1087754403 929517103 1422086834 1681172214 291538220 1794779031 1150998327 284003475) := by
  rw [First08Slot3Tail22]
  exact horner_step _ _ _ _ _ First08Slot3Horner23 First08Slot3Cell22
def First08Slot3Tail21 : List WideExact := (word 1299501752 0 0 0 0 0 0 0) :: First08Slot3Tail22
theorem First08Slot3Horner21 : horner PinnedGamma First08Slot3Tail21 = (word 1272740755 1420740993 112620398 2098382390 2129196791 1438792306 1771064855 184315905) := by
  rw [First08Slot3Tail21]
  exact horner_step _ _ _ _ _ First08Slot3Horner22 First08Slot3Cell21
def First08Slot3Tail20 : List WideExact := (word 1325687677 0 0 0 0 0 0 0) :: First08Slot3Tail21
theorem First08Slot3Horner20 : horner PinnedGamma First08Slot3Tail20 = (word 1348777724 1633801256 1898676190 994503333 571708738 772354554 813321098 1386046868) := by
  rw [First08Slot3Tail20]
  exact horner_step _ _ _ _ _ First08Slot3Horner21 First08Slot3Cell20
def First08Slot3Tail19 : List WideExact := (word 1364820801 0 0 0 0 0 0 0) :: First08Slot3Tail20
theorem First08Slot3Horner19 : horner PinnedGamma First08Slot3Tail19 = (word 2067431502 1289434476 611960309 1469049501 671111800 1155870551 1586722485 1381659060) := by
  rw [First08Slot3Tail19]
  exact horner_step _ _ _ _ _ First08Slot3Horner20 First08Slot3Cell19
def First08Slot3Tail18 : List WideExact := (word 2089855618 0 0 0 0 0 0 0) :: First08Slot3Tail19
theorem First08Slot3Horner18 : horner PinnedGamma First08Slot3Tail18 = (word 1143392473 1497762758 1154145345 1673787950 1849940547 1614678705 1099851918 1420850167) := by
  rw [First08Slot3Tail18]
  exact horner_step _ _ _ _ _ First08Slot3Horner19 First08Slot3Cell18
def First08Slot3Tail17 : List WideExact := (word 1833602263 0 0 0 0 0 0 0) :: First08Slot3Tail18
theorem First08Slot3Horner17 : horner PinnedGamma First08Slot3Tail17 = (word 547403218 535576962 198579105 960684157 115964278 588979804 321179633 958578719) := by
  rw [First08Slot3Tail17]
  exact horner_step _ _ _ _ _ First08Slot3Horner18 First08Slot3Cell17
def First08Slot3Tail16 : List WideExact := (word 476411938 0 0 0 0 0 0 0) :: First08Slot3Tail17
theorem First08Slot3Horner16 : horner PinnedGamma First08Slot3Tail16 = (word 384602176 816619045 646750108 400547746 1293423585 127558916 1262451778 267566902) := by
  rw [First08Slot3Tail16]
  exact horner_step _ _ _ _ _ First08Slot3Horner17 First08Slot3Cell16
def First08Slot3Tail15 : List WideExact := (word 1256124918 0 0 0 0 0 0 0) :: First08Slot3Tail16
theorem First08Slot3Horner15 : horner PinnedGamma First08Slot3Tail15 = (word 116667544 707519432 1270987295 199319206 257508621 2129971490 596369116 132720429) := by
  rw [First08Slot3Tail15]
  exact horner_step _ _ _ _ _ First08Slot3Horner16 First08Slot3Cell15
def First08Slot3Tail14 : List WideExact := (word 538583236 0 0 0 0 0 0 0) :: First08Slot3Tail15
theorem First08Slot3Horner14 : horner PinnedGamma First08Slot3Tail14 = (word 1526496750 1549881730 168170438 1247626540 1097049422 1132422264 1573536727 464843057) := by
  rw [First08Slot3Tail14]
  exact horner_step _ _ _ _ _ First08Slot3Horner15 First08Slot3Cell14
def First08Slot3Tail13 : List WideExact := (word 2100279698 0 0 0 0 0 0 0) :: First08Slot3Tail14
theorem First08Slot3Horner13 : horner PinnedGamma First08Slot3Tail13 = (word 1364324325 736600242 1447977818 496242205 1503679461 158970367 1958685217 23643334) := by
  rw [First08Slot3Tail13]
  exact horner_step _ _ _ _ _ First08Slot3Horner14 First08Slot3Cell13
def First08Slot3Tail12 : List WideExact := (word 1053396465 0 0 0 0 0 0 0) :: First08Slot3Tail13
theorem First08Slot3Horner12 : horner PinnedGamma First08Slot3Tail12 = (word 1390302761 670479311 829097163 2198045 1063359167 507094135 112509158 748571732) := by
  rw [First08Slot3Tail12]
  exact horner_step _ _ _ _ _ First08Slot3Horner13 First08Slot3Cell12
def First08Slot3Tail11 : List WideExact := (word 1348633126 0 0 0 0 0 0 0) :: First08Slot3Tail12
theorem First08Slot3Horner11 : horner PinnedGamma First08Slot3Tail11 = (word 513650910 17114562 800500528 934916174 940592898 591494971 357471799 525017236) := by
  rw [First08Slot3Tail11]
  exact horner_step _ _ _ _ _ First08Slot3Horner12 First08Slot3Cell11
def First08Slot3Tail10 : List WideExact := (word 2050812620 0 0 0 0 0 0 0) :: First08Slot3Tail11
theorem First08Slot3Horner10 : horner PinnedGamma First08Slot3Tail10 = (word 1307219121 246757323 779920031 655383618 509264093 1738489272 1421751318 1606061407) := by
  rw [First08Slot3Tail10]
  exact horner_step _ _ _ _ _ First08Slot3Horner11 First08Slot3Cell10
def First08Slot3Tail9 : List WideExact := (word 1613503305 0 0 0 0 0 0 0) :: First08Slot3Tail10
theorem First08Slot3Horner9 : horner PinnedGamma First08Slot3Tail9 = (word 1253253187 1201299247 1038414802 1826385746 452120467 355404143 445211416 2103707932) := by
  rw [First08Slot3Tail9]
  exact horner_step _ _ _ _ _ First08Slot3Horner10 First08Slot3Cell9
def First08Slot3Tail8 : List WideExact := (word 1973481516 0 0 0 0 0 0 0) :: First08Slot3Tail9
theorem First08Slot3Horner8 : horner PinnedGamma First08Slot3Tail8 = (word 2069815381 239054995 2081429492 148789691 1522232443 2090428501 557072996 1175607193) := by
  rw [First08Slot3Tail8]
  exact horner_step _ _ _ _ _ First08Slot3Horner9 First08Slot3Cell8
def First08Slot3Tail7 : List WideExact := (word 1748453624 0 0 0 0 0 0 0) :: First08Slot3Tail8
theorem First08Slot3Horner7 : horner PinnedGamma First08Slot3Tail7 = (word 1502169496 891097780 1542470902 1568019302 2088548203 1064676611 1525612788 1634557101) := by
  rw [First08Slot3Tail7]
  exact horner_step _ _ _ _ _ First08Slot3Horner8 First08Slot3Cell7
def First08Slot3Tail6 : List WideExact := (word 1578206945 0 0 0 0 0 0 0) :: First08Slot3Tail7
theorem First08Slot3Horner6 : horner PinnedGamma First08Slot3Tail6 = (word 3276436 1167807955 1370457563 1663384729 911531972 568243471 224674442 717599947) := by
  rw [First08Slot3Tail6]
  exact horner_step _ _ _ _ _ First08Slot3Horner7 First08Slot3Cell6
def First08Slot3Tail5 : List WideExact := (word 972441895 0 0 0 0 0 0 0) :: First08Slot3Tail6
theorem First08Slot3Horner5 : horner PinnedGamma First08Slot3Tail5 = (word 660310226 453531816 316818122 828215262 392499357 2059559693 1044968845 293884079) := by
  rw [First08Slot3Tail5]
  exact horner_step _ _ _ _ _ First08Slot3Horner6 First08Slot3Cell5
def First08Slot3Tail4 : List WideExact := (word 2115398419 0 0 0 0 0 0 0) :: First08Slot3Tail5
theorem First08Slot3Horner4 : horner PinnedGamma First08Slot3Tail4 = (word 309463800 2037779537 1167331352 568507015 1115627988 587866675 460546752 54768990) := by
  rw [First08Slot3Tail4]
  exact horner_step _ _ _ _ _ First08Slot3Horner5 First08Slot3Cell4
def First08Slot3Tail3 : List WideExact := (word 1101804586 0 0 0 0 0 0 0) :: First08Slot3Tail4
theorem First08Slot3Horner3 : horner PinnedGamma First08Slot3Tail3 = (word 584081272 1122469087 72308697 1270243015 1267203781 239203902 2029196367 97171953) := by
  rw [First08Slot3Tail3]
  exact horner_step _ _ _ _ _ First08Slot3Horner4 First08Slot3Cell3
def First08Slot3Tail2 : List WideExact := (word 775970867 0 0 0 0 0 0 0) :: First08Slot3Tail3
theorem First08Slot3Horner2 : horner PinnedGamma First08Slot3Tail2 = (word 1258151552 1546439771 1260268054 750502661 632866705 1328867591 81279537 638141749) := by
  rw [First08Slot3Tail2]
  exact horner_step _ _ _ _ _ First08Slot3Horner3 First08Slot3Cell2
def First08Slot3Tail1 : List WideExact := (word 1711323710 0 0 0 0 0 0 0) :: First08Slot3Tail2
theorem First08Slot3Horner1 : horner PinnedGamma First08Slot3Tail1 = (word 1590058673 2018192958 861959195 1390655399 18024626 618955489 1676483778 1415270631) := by
  rw [First08Slot3Tail1]
  exact horner_step _ _ _ _ _ First08Slot3Horner2 First08Slot3Cell1
def First08Slot3Tail0 : List WideExact := (word 882015427 0 0 0 0 0 0 0) :: First08Slot3Tail1
theorem First08Slot3Horner0 : horner PinnedGamma First08Slot3Tail0 = (word 2067260799 779269952 1145933140 323367039 847756775 2142121627 408938017 1973598419) := by
  rw [First08Slot3Tail0]
  exact horner_step _ _ _ _ _ First08Slot3Horner1 First08Slot3Cell0
theorem First08Slot3Spine : List.ofFn First08Slot3 = First08Slot3Tail0 := by rfl
attribute [local irreducible] PinnedGamma word
theorem First08Slot3Actual : TwoFoldExtraction.batchedWord
    (LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
      (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2) PinnedGamma
    (AspisR1.childIndex (⟨236470,by omega⟩ : Fin 262144) 3) = (word 2067260799 779269952 1145933140 323367039 847756775 2142121627 408938017 1973598419) := by
  rw [first_batched_horner,First08Word3,First08Slot3Spine,First08Slot3Horner0]
#print axioms First08Slot3Actual
end AspisRefine.PinnedArithmetic
