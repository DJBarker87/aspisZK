import AspisPinnedFirst15Inputs
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft OraclePortStoredDecisionDraftC4
open AspisRefine.Pinned AspisRefine.PinnedCertificates
attribute [local irreducible] proofBytes words
theorem First15Slot3Cell28 : (word 324720563 1514332112 139382403 144308169 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 0 0 0 0 0 0 0 0) = (word 324720563 1514332112 139382403 144308169 0 0 0 0) := by
  exact horner_zero_cell _ _
theorem First15Slot3Cell27 : (word 1815644954 1083411868 898902774 344917656 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 324720563 1514332112 139382403 144308169 0 0 0 0) = (word 1484211355 7912945 1136314695 1096058901 1222421639 1406655177 236387087 233492918) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-1022660240537439040) 1484211355 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3195586637476576181) 7912945 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-782392743892482716) 1136314695 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3098959443636853169) 1096058901 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1791715806710098791) 1222421639 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3984367484181493901) 1406655177 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-384324741361449551) 236387087 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1765896670260190817) 233492918 2147483647).mpr (by norm_num)
theorem First15Slot3Cell26 : (word 1090320951 382567642 781259104 1427647960 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1484211355 7912945 1136314695 1096058901 1222421639 1406655177 236387087 233492918) = (word 1468104347 1943548846 1057546880 1551518394 640904979 1711213294 492611819 950386478) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-734242350558963286) 1468104347 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13049973765715431341) 1943548846 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3224094962828988397) 1057546880 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9271845720038694299) 1551518394 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2620916299025658905) 640904979 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9658899138269966270) 1711213294 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2545478705199051296) 492611819 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8643374502610133131) 950386478 2147483647).mpr (by norm_num)
theorem First15Slot3Cell25 : (word 1893026667 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1468104347 1943548846 1057546880 1551518394 640904979 1711213294 492611819 950386478) = (word 126450142 1881468373 407825023 782362956 1813298791 648356244 717461717 1143640694) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-8325204374513279894) 126450142 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19019399218168068142) 1881468373 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1648680241149673885) 407825023 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13852321296998154146) 782362956 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4199152101627952234) 1813298791 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16439503298624188228) 648356244 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-703951963472168449) 717461717 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12039621071649893197) 1143640694 2147483647).mpr (by norm_num)
theorem First15Slot3Cell24 : (word 1607917066 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 126450142 1881468373 407825023 782362956 1813298791 648356244 717461717 1143640694) = (word 1343097662 369387240 887058782 384817503 1401483766 1558516295 1724760040 1375813372) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-6505233736473476484) 1343097662 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16200766527695947840) 369387240 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-55106527586484337) 887058782 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11116722104381393319) 384817503 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3860014389219557571) 1401483766 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13156986116013232113) 1558516295 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1250171909066899060) 1724760040 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8587645006735891382) 1375813372 2147483647).mpr (by norm_num)
theorem First15Slot3Cell23 : (word 409451662 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1343097662 369387240 887058782 384817503 1401483766 1558516295 1724760040 1375813372) = (word 420172306 137070548 1645651224 1160165547 2134958070 1392576750 117405086 1550980784) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-1556793865468313186) 420172306 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21923909507991783611) 137070548 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2699779503787839177) 1645651224 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12712458381517866386) 1160165547 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2354117667417873631) 2134958070 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17280815704963904580) 1392576750 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4108181200168358795) 117405086 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10265998657811761128) 1550980784 2147483647).mpr (by norm_num)
theorem First15Slot3Cell22 : (word 209720228 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 420172306 137070548 1645651224 1160165547 2134958070 1392576750 117405086 1550980784) = (word 1833111875 1624541255 1320078379 1418999508 920039038 18304804 1653185505 2052675527) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-7501533644155475077) 1833111875 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18437429899738658470) 1624541255 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1632883548591257164) 1320078379 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11570019673100666787) 1418999508 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2928259065339627851) 920039038 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12628266245340664997) 18304804 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2867335001944618981) 1653185505 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11713049280842243903) 2052675527 2147483647).mpr (by norm_num)
theorem First15Slot3Cell21 : (word 1394107207 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1833111875 1624541255 1320078379 1418999508 920039038 18304804 1653185505 2052675527) = (word 35670250 1288848413 878666548 1355986608 482433893 743220033 77579404 1070348842) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-6174345067994569428) 35670250 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (27033831110419896260) 1288848413 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2306156799329118316) 878666548 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13677564758473164113) 1355986608 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1707521372459759954) 482433893 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21182244991377849358) 743220033 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3112215030242616930) 77579404 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12107542970706621898) 1070348842 2147483647).mpr (by norm_num)
theorem First15Slot3Cell20 : (word 7774828 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 35670250 1288848413 878666548 1355986608 482433893 743220033 77579404 1070348842) = (word 147971335 182919947 1943734344 1819374134 910939108 1063442785 337835164 157825801) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-9742351323743293732) 147971335 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12723580900575586355) 182919947 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2908310266232712744) 1943734344 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8258752490014997233) 1819374134 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-6761322128178026188) 910939108 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9744382273254119750) 1063442785 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1569051345725440926) 337835164 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8313260012770883368) 157825801 2147483647).mpr (by norm_num)
theorem First15Slot3Cell19 : (word 1590955366 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 147971335 182919947 1943734344 1819374134 910939108 1063442785 337835164 157825801) = (word 1918756258 693541282 1560587805 2138569238 753268642 1073341499 1336422047 854917305) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-2433832703017397879) 1918756258 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16132032210056617465) 693541282 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1490109582472171667) 1560587805 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8930229871806439571) 2138569238 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-388663853959899375) 753268642 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9412011399527106361) 1073341499 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2025013207851309326) 1336422047 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10047225807129488240) 854917305 2147483647).mpr (by norm_num)
theorem First15Slot3Cell18 : (word 2074166104 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1918756258 693541282 1560587805 2138569238 753268642 1073341499 1336422047 854917305) = (word 647374069 295110341 1853638793 1666666045 1698281132 820316341 2093654722 24531735) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-3683097061419376771) 647374069 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (24471915730241821530) 295110341 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2657189710660358300) 1853638793 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13605125584852685557) 1666666045 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1256383578503811650) 1698281132 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17909000442605596329) 820316341 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2318308873631567740) 2093654722 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12967360413641191397) 24531735 2147483647).mpr (by norm_num)
theorem First15Slot3Cell17 : (word 883131817 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 647374069 295110341 1853638793 1666666045 1698281132 820316341 2093654722 24531735) = (word 1433706372 1556170994 720161373 396488987 948233452 1067878285 1016907639 926773063) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (4816978468602506937) 1433706372 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (25821361472076347910) 1556170994 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6198705339410437896) 720161373 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12742004251043597922) 396488987 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6531144574222357029) 948233452 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16232344807272138839) 1067878285 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6446197749077625360) 1016907639 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11545129559750630128) 926773063 2147483647).mpr (by norm_num)
theorem First15Slot3Cell16 : (word 241435222 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1433706372 1556170994 720161373 396488987 948233452 1067878285 1016907639 926773063) = (word 774672948 367215935 1298638617 2032459490 1027771559 376541082 1827956495 1300798948) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-2019918023762316368) 774672948 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17054341960414323180) 367215935 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1377093777783443484) 1298638617 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11292403465402680482) 2032459490 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (177674062017075563) 1027771559 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15010995707489158518) 376541082 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2392254878590068937) 1827956495 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8490366827835223704) 1300798948 2147483647).mpr (by norm_num)
theorem First15Slot3Cell15 : (word 1328733349 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 774672948 367215935 1298638617 2032459490 1027771559 376541082 1827956495 1300798948) = (word 1016459900 809944311 304710710 1169027627 1782750484 1390299610 699945346 902980434) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4878118077201707115) 1016459900 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (25296793392462052818) 809944311 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2227824912516767309) 304710710 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11905599471271776993) 1169027627 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-76651993897942465) 1782750484 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16952572526722483213) 1390299610 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2640811485238671718) 699945346 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11733685068531862146) 902980434 2147483647).mpr (by norm_num)
theorem First15Slot3Cell14 : (word 1811469960 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1016459900 809944311 304710710 1169027627 1782750484 1390299610 699945346 902980434) = (word 1308587602 641256301 942671966 1612494367 1852257509 1978136244 384528033 465213516) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-5981301209720215079) 1308587602 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16040553415994101433) 641256301 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1063328100712751570) 942671966 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11819868619549671000) 1612494367 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-985130579731219716) 1852257509 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12940164128638406980) 1978136244 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1022919830229427788) 384528033 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9678757171710845838) 465213516 2147483647).mpr (by norm_num)
theorem First15Slot3Cell13 : (word 1354535772 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1308587602 641256301 942671966 1612494367 1852257509 1978136244 384528033 465213516) = (word 1892984995 202977663 651510656 355181748 1268622936 1619653653 1056919771 2115727672) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4887203927164300083) 1892984995 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17284248963190175685) 202977663 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1817573886810824668) 651510656 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13327261557764374820) 355181748 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (160774471910115145) 1268622936 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13281615655945528815) 1619653653 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1445438093147561032) 1056919771 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11743421820729649500) 2115727672 2147483647).mpr (by norm_num)
theorem First15Slot3Cell12 : (word 390729095 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1892984995 202977663 651510656 355181748 1268622936 1619653653 1056919771 2115727672) = (word 1472414613 1370291087 2106694790 1121096032 1588165289 1499422876 1567351064 730063438) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-6864834058479937536) 1472414613 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19550631208864539787) 1370291087 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1203711098598505163) 2106694790 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12274974275632341307) 1121096032 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-830110379832785754) 1588165289 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16789045553385310372) 1499422876 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2316360016663226053) 1567351064 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10391240313453260359) 730063438 2147483647).mpr (by norm_num)
theorem First15Slot3Cell11 : (word 1907304757 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1472414613 1370291087 2106694790 1121096032 1588165289 1499422876 1567351064 730063438) = (word 877310529 1361264409 2113030033 1315284327 504007037 65207873 1449141619 354853339) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1319449666247160139) 877310529 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (27179087011749574606) 1361264409 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4419219143002805958) 2113030033 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15797326358644712484) 1315284327 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3263959205873366599) 504007037 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20273511975229523656) 65207873 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5800598011987913505) 1449141619 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13514262430142563760) 354853339 2147483647).mpr (by norm_num)
theorem First15Slot3Cell10 : (word 1807181875 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 877310529 1361264409 2113030033 1315284327 504007037 65207873 1449141619 354853339) = (word 1455469407 211962031 920776072 1169851038 685728250 1516722312 1645689835 686021748) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (2730826033312105409) 1455469407 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22354437983099974362) 211962031 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3801488845763951002) 920776072 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10308636743378353564) 1169851038 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2502983708427328802) 685728250 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15322912623114813652) 1516722312 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4771340833543213440) 1645689835 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9685395125488909656) 686021748 2147483647).mpr (by norm_num)
theorem First15Slot3Cell9 : (word 60948844 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1455469407 211962031 920776072 1169851038 685728250 1516722312 1645689835 686021748) = (word 1387495908 1554676658 1722536487 377984434 999795145 1965438675 30134057 771903783) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-1197587551927344906) 1387495908 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20406546993070292720) 1554676658 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2043477629116615168) 1722536487 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11641789028661441230) 377984434 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2834975822197551822) 999795145 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15403102686599484991) 1965438675 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2453137257955407995) 30134057 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10120297159361120218) 771903783 2147483647).mpr (by norm_num)
theorem First15Slot3Cell8 : (word 1152759238 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1387495908 1554676658 1722536487 377984434 999795145 1965438675 30134057 771903783) = (word 2060254160 260847905 901391010 426229802 1120500561 2103889728 1350663890 1424753947) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-2764273804857944940) 2060254160 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15939642690889727991) 260847905 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (663902075826787275) 901391010 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12237254134847296654) 426229802 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1369004107829291191) 1120500561 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14049131094313646759) 2103889728 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2477343310545349015) 1350663890 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10451965145173350209) 1424753947 2147483647).mpr (by norm_num)
theorem First15Slot3Cell7 : (word 1216581077 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 2060254160 260847905 901391010 426229802 1120500561 2103889728 1350663890 1424753947) = (word 900568355 1291310082 661635006 157928847 791759735 1101603660 1565705672 451900363) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-2959412213341652839) 900568355 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20820376323616024597) 1291310082 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2074251367217450620) 661635006 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13377940148706726445) 157928847 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2029189562636372263) 791759735 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17573412170495330499) 1101603660 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3127918621863547636) 1565705672 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11000896639792144734) 451900363 2147483647).mpr (by norm_num)
theorem First15Slot3Cell6 : (word 606437714 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 900568355 1291310082 661635006 157928847 791759735 1101603660 1565705672 451900363) = (word 931501513 1497501681 1971224513 183132776 2038208347 841362881 1180572986 1039638876) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1795760592165662796) 931501513 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16873562944144420796) 1497501681 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1824860484828403167) 1971224513 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10231567189990619673) 183132776 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2527755584335498940) 2038208347 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13990858806462195156) 841362881 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3252954398683593637) 1180572986 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7204056298768546633) 1039638876 2147483647).mpr (by norm_num)
theorem First15Slot3Cell5 : (word 725382068 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 931501513 1497501681 1971224513 183132776 2038208347 841362881 1180572986 1039638876) = (word 253636242 1306541414 255927442 175679730 589907376 2105532388 1628027413 1485074874) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (2339696350774272947) 253636242 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (23056763407762724112) 1306541414 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5087946100724800646) 255927442 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13134659695667661345) 175679730 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2548422374947923044) 589907376 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17390304214526350538) 2105532388 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7072887401197721304) 1628027413 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10656802993161850368) 1485074874 2147483647).mpr (by norm_num)
theorem First15Slot3Cell4 : (word 2034525076 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 253636242 1306541414 255927442 175679730 589907376 2105532388 1628027413 1485074874) = (word 1813346144 956070250 94465645 1213707832 816398801 1106199321 1235036534 15212614) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-7158310474713116087) 1813346144 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18605951505015061701) 956070250 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3428466159261178357) 94465645 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12230580076434962087) 1213707832 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3836960753422139194) 816398801 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16242822156685873587) 1106199321 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-135460606485484833) 1235036534 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9269800878131264178) 15212614 2147483647).mpr (by norm_num)
theorem First15Slot3Cell3 : (word 1049668966 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1813346144 956070250 94465645 1213707832 816398801 1106199321 1235036534 15212614) = (word 1271017892 790740487 1897102544 2066356242 1357245596 1803718938 1696405961 1250548365) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-222077025036524186) 1271017892 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14952072510431092879) 790740487 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2359119242493226985) 1897102544 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10554143779243844702) 2066356242 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3388110343075787724) 1357245596 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12717429714462427956) 1803718938 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1215203614623174474) 1696405961 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7792485849257535836) 1250548365 2147483647).mpr (by norm_num)
theorem First15Slot3Cell2 : (word 2016008868 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1271017892 790740487 1897102544 2066356242 1357245596 1803718938 1696405961 1250548365) = (word 984618195 1501942145 105411665 1750498162 1106827777 1468382234 397670835 1875404403) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-5327406797608348328) 984618195 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (29635367436402941477) 1501942145 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1850059852792921356) 105411665 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16788891886149057279) 1750498162 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-78145951702442838) 1106827777 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21285514313148862234) 1468382234 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3084490774014286250) 397670835 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15728852339881684660) 1875404403 2147483647).mpr (by norm_num)
theorem First15Slot3Cell1 : (word 2119401819 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 984618195 1501942145 105411665 1750498162 1106827777 1468382234 397670835 1875404403) = (word 51759921 1991793900 1887197499 1492957988 1965728055 398555954 2105189758 492522712) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-15713512503634230287) 51759921 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17536939489513499087) 1991793900 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3795328829064230871) 1887197499 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13152689130019045626) 1492957988 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-8367618493257211239) 1965728055 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15351741606410111968) 398555954 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3060461778121225973) 2105189758 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11645291265366591340) 492522712 2147483647).mpr (by norm_num)
theorem First15Slot3Cell0 : (word 1292398186 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 51759921 1991793900 1887197499 1492957988 1965728055 398555954 2105189758 492522712) = (word 1292008843 1630330762 870864994 1675073848 2106156041 1286506281 1694260472 684993075) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1786294231207123780) 1292008843 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (28617322306518290812) 1630330762 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4322022734817298131) 870864994 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14813433202595582767) 1675073848 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2116554369851350545) 2106156041 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19454817993906961246) 1286506281 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6024476749403120025) 1694260472 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12421763535612033522) 684993075 2147483647).mpr (by norm_num)
def First15Slot3Tail29 : List WideExact := []
theorem First15Slot3Horner29 : horner PinnedGamma First15Slot3Tail29 = (word 0 0 0 0 0 0 0 0) := by rfl
def First15Slot3Tail28 : List WideExact := (word 324720563 1514332112 139382403 144308169 0 0 0 0) :: First15Slot3Tail29
theorem First15Slot3Horner28 : horner PinnedGamma First15Slot3Tail28 = (word 324720563 1514332112 139382403 144308169 0 0 0 0) := by
  rw [First15Slot3Tail28]
  exact horner_step _ _ _ _ _ First15Slot3Horner29 First15Slot3Cell28
def First15Slot3Tail27 : List WideExact := (word 1815644954 1083411868 898902774 344917656 0 0 0 0) :: First15Slot3Tail28
theorem First15Slot3Horner27 : horner PinnedGamma First15Slot3Tail27 = (word 1484211355 7912945 1136314695 1096058901 1222421639 1406655177 236387087 233492918) := by
  rw [First15Slot3Tail27]
  exact horner_step _ _ _ _ _ First15Slot3Horner28 First15Slot3Cell27
def First15Slot3Tail26 : List WideExact := (word 1090320951 382567642 781259104 1427647960 0 0 0 0) :: First15Slot3Tail27
theorem First15Slot3Horner26 : horner PinnedGamma First15Slot3Tail26 = (word 1468104347 1943548846 1057546880 1551518394 640904979 1711213294 492611819 950386478) := by
  rw [First15Slot3Tail26]
  exact horner_step _ _ _ _ _ First15Slot3Horner27 First15Slot3Cell26
def First15Slot3Tail25 : List WideExact := (word 1893026667 0 0 0 0 0 0 0) :: First15Slot3Tail26
theorem First15Slot3Horner25 : horner PinnedGamma First15Slot3Tail25 = (word 126450142 1881468373 407825023 782362956 1813298791 648356244 717461717 1143640694) := by
  rw [First15Slot3Tail25]
  exact horner_step _ _ _ _ _ First15Slot3Horner26 First15Slot3Cell25
def First15Slot3Tail24 : List WideExact := (word 1607917066 0 0 0 0 0 0 0) :: First15Slot3Tail25
theorem First15Slot3Horner24 : horner PinnedGamma First15Slot3Tail24 = (word 1343097662 369387240 887058782 384817503 1401483766 1558516295 1724760040 1375813372) := by
  rw [First15Slot3Tail24]
  exact horner_step _ _ _ _ _ First15Slot3Horner25 First15Slot3Cell24
def First15Slot3Tail23 : List WideExact := (word 409451662 0 0 0 0 0 0 0) :: First15Slot3Tail24
theorem First15Slot3Horner23 : horner PinnedGamma First15Slot3Tail23 = (word 420172306 137070548 1645651224 1160165547 2134958070 1392576750 117405086 1550980784) := by
  rw [First15Slot3Tail23]
  exact horner_step _ _ _ _ _ First15Slot3Horner24 First15Slot3Cell23
def First15Slot3Tail22 : List WideExact := (word 209720228 0 0 0 0 0 0 0) :: First15Slot3Tail23
theorem First15Slot3Horner22 : horner PinnedGamma First15Slot3Tail22 = (word 1833111875 1624541255 1320078379 1418999508 920039038 18304804 1653185505 2052675527) := by
  rw [First15Slot3Tail22]
  exact horner_step _ _ _ _ _ First15Slot3Horner23 First15Slot3Cell22
def First15Slot3Tail21 : List WideExact := (word 1394107207 0 0 0 0 0 0 0) :: First15Slot3Tail22
theorem First15Slot3Horner21 : horner PinnedGamma First15Slot3Tail21 = (word 35670250 1288848413 878666548 1355986608 482433893 743220033 77579404 1070348842) := by
  rw [First15Slot3Tail21]
  exact horner_step _ _ _ _ _ First15Slot3Horner22 First15Slot3Cell21
def First15Slot3Tail20 : List WideExact := (word 7774828 0 0 0 0 0 0 0) :: First15Slot3Tail21
theorem First15Slot3Horner20 : horner PinnedGamma First15Slot3Tail20 = (word 147971335 182919947 1943734344 1819374134 910939108 1063442785 337835164 157825801) := by
  rw [First15Slot3Tail20]
  exact horner_step _ _ _ _ _ First15Slot3Horner21 First15Slot3Cell20
def First15Slot3Tail19 : List WideExact := (word 1590955366 0 0 0 0 0 0 0) :: First15Slot3Tail20
theorem First15Slot3Horner19 : horner PinnedGamma First15Slot3Tail19 = (word 1918756258 693541282 1560587805 2138569238 753268642 1073341499 1336422047 854917305) := by
  rw [First15Slot3Tail19]
  exact horner_step _ _ _ _ _ First15Slot3Horner20 First15Slot3Cell19
def First15Slot3Tail18 : List WideExact := (word 2074166104 0 0 0 0 0 0 0) :: First15Slot3Tail19
theorem First15Slot3Horner18 : horner PinnedGamma First15Slot3Tail18 = (word 647374069 295110341 1853638793 1666666045 1698281132 820316341 2093654722 24531735) := by
  rw [First15Slot3Tail18]
  exact horner_step _ _ _ _ _ First15Slot3Horner19 First15Slot3Cell18
def First15Slot3Tail17 : List WideExact := (word 883131817 0 0 0 0 0 0 0) :: First15Slot3Tail18
theorem First15Slot3Horner17 : horner PinnedGamma First15Slot3Tail17 = (word 1433706372 1556170994 720161373 396488987 948233452 1067878285 1016907639 926773063) := by
  rw [First15Slot3Tail17]
  exact horner_step _ _ _ _ _ First15Slot3Horner18 First15Slot3Cell17
def First15Slot3Tail16 : List WideExact := (word 241435222 0 0 0 0 0 0 0) :: First15Slot3Tail17
theorem First15Slot3Horner16 : horner PinnedGamma First15Slot3Tail16 = (word 774672948 367215935 1298638617 2032459490 1027771559 376541082 1827956495 1300798948) := by
  rw [First15Slot3Tail16]
  exact horner_step _ _ _ _ _ First15Slot3Horner17 First15Slot3Cell16
def First15Slot3Tail15 : List WideExact := (word 1328733349 0 0 0 0 0 0 0) :: First15Slot3Tail16
theorem First15Slot3Horner15 : horner PinnedGamma First15Slot3Tail15 = (word 1016459900 809944311 304710710 1169027627 1782750484 1390299610 699945346 902980434) := by
  rw [First15Slot3Tail15]
  exact horner_step _ _ _ _ _ First15Slot3Horner16 First15Slot3Cell15
def First15Slot3Tail14 : List WideExact := (word 1811469960 0 0 0 0 0 0 0) :: First15Slot3Tail15
theorem First15Slot3Horner14 : horner PinnedGamma First15Slot3Tail14 = (word 1308587602 641256301 942671966 1612494367 1852257509 1978136244 384528033 465213516) := by
  rw [First15Slot3Tail14]
  exact horner_step _ _ _ _ _ First15Slot3Horner15 First15Slot3Cell14
def First15Slot3Tail13 : List WideExact := (word 1354535772 0 0 0 0 0 0 0) :: First15Slot3Tail14
theorem First15Slot3Horner13 : horner PinnedGamma First15Slot3Tail13 = (word 1892984995 202977663 651510656 355181748 1268622936 1619653653 1056919771 2115727672) := by
  rw [First15Slot3Tail13]
  exact horner_step _ _ _ _ _ First15Slot3Horner14 First15Slot3Cell13
def First15Slot3Tail12 : List WideExact := (word 390729095 0 0 0 0 0 0 0) :: First15Slot3Tail13
theorem First15Slot3Horner12 : horner PinnedGamma First15Slot3Tail12 = (word 1472414613 1370291087 2106694790 1121096032 1588165289 1499422876 1567351064 730063438) := by
  rw [First15Slot3Tail12]
  exact horner_step _ _ _ _ _ First15Slot3Horner13 First15Slot3Cell12
def First15Slot3Tail11 : List WideExact := (word 1907304757 0 0 0 0 0 0 0) :: First15Slot3Tail12
theorem First15Slot3Horner11 : horner PinnedGamma First15Slot3Tail11 = (word 877310529 1361264409 2113030033 1315284327 504007037 65207873 1449141619 354853339) := by
  rw [First15Slot3Tail11]
  exact horner_step _ _ _ _ _ First15Slot3Horner12 First15Slot3Cell11
def First15Slot3Tail10 : List WideExact := (word 1807181875 0 0 0 0 0 0 0) :: First15Slot3Tail11
theorem First15Slot3Horner10 : horner PinnedGamma First15Slot3Tail10 = (word 1455469407 211962031 920776072 1169851038 685728250 1516722312 1645689835 686021748) := by
  rw [First15Slot3Tail10]
  exact horner_step _ _ _ _ _ First15Slot3Horner11 First15Slot3Cell10
def First15Slot3Tail9 : List WideExact := (word 60948844 0 0 0 0 0 0 0) :: First15Slot3Tail10
theorem First15Slot3Horner9 : horner PinnedGamma First15Slot3Tail9 = (word 1387495908 1554676658 1722536487 377984434 999795145 1965438675 30134057 771903783) := by
  rw [First15Slot3Tail9]
  exact horner_step _ _ _ _ _ First15Slot3Horner10 First15Slot3Cell9
def First15Slot3Tail8 : List WideExact := (word 1152759238 0 0 0 0 0 0 0) :: First15Slot3Tail9
theorem First15Slot3Horner8 : horner PinnedGamma First15Slot3Tail8 = (word 2060254160 260847905 901391010 426229802 1120500561 2103889728 1350663890 1424753947) := by
  rw [First15Slot3Tail8]
  exact horner_step _ _ _ _ _ First15Slot3Horner9 First15Slot3Cell8
def First15Slot3Tail7 : List WideExact := (word 1216581077 0 0 0 0 0 0 0) :: First15Slot3Tail8
theorem First15Slot3Horner7 : horner PinnedGamma First15Slot3Tail7 = (word 900568355 1291310082 661635006 157928847 791759735 1101603660 1565705672 451900363) := by
  rw [First15Slot3Tail7]
  exact horner_step _ _ _ _ _ First15Slot3Horner8 First15Slot3Cell7
def First15Slot3Tail6 : List WideExact := (word 606437714 0 0 0 0 0 0 0) :: First15Slot3Tail7
theorem First15Slot3Horner6 : horner PinnedGamma First15Slot3Tail6 = (word 931501513 1497501681 1971224513 183132776 2038208347 841362881 1180572986 1039638876) := by
  rw [First15Slot3Tail6]
  exact horner_step _ _ _ _ _ First15Slot3Horner7 First15Slot3Cell6
def First15Slot3Tail5 : List WideExact := (word 725382068 0 0 0 0 0 0 0) :: First15Slot3Tail6
theorem First15Slot3Horner5 : horner PinnedGamma First15Slot3Tail5 = (word 253636242 1306541414 255927442 175679730 589907376 2105532388 1628027413 1485074874) := by
  rw [First15Slot3Tail5]
  exact horner_step _ _ _ _ _ First15Slot3Horner6 First15Slot3Cell5
def First15Slot3Tail4 : List WideExact := (word 2034525076 0 0 0 0 0 0 0) :: First15Slot3Tail5
theorem First15Slot3Horner4 : horner PinnedGamma First15Slot3Tail4 = (word 1813346144 956070250 94465645 1213707832 816398801 1106199321 1235036534 15212614) := by
  rw [First15Slot3Tail4]
  exact horner_step _ _ _ _ _ First15Slot3Horner5 First15Slot3Cell4
def First15Slot3Tail3 : List WideExact := (word 1049668966 0 0 0 0 0 0 0) :: First15Slot3Tail4
theorem First15Slot3Horner3 : horner PinnedGamma First15Slot3Tail3 = (word 1271017892 790740487 1897102544 2066356242 1357245596 1803718938 1696405961 1250548365) := by
  rw [First15Slot3Tail3]
  exact horner_step _ _ _ _ _ First15Slot3Horner4 First15Slot3Cell3
def First15Slot3Tail2 : List WideExact := (word 2016008868 0 0 0 0 0 0 0) :: First15Slot3Tail3
theorem First15Slot3Horner2 : horner PinnedGamma First15Slot3Tail2 = (word 984618195 1501942145 105411665 1750498162 1106827777 1468382234 397670835 1875404403) := by
  rw [First15Slot3Tail2]
  exact horner_step _ _ _ _ _ First15Slot3Horner3 First15Slot3Cell2
def First15Slot3Tail1 : List WideExact := (word 2119401819 0 0 0 0 0 0 0) :: First15Slot3Tail2
theorem First15Slot3Horner1 : horner PinnedGamma First15Slot3Tail1 = (word 51759921 1991793900 1887197499 1492957988 1965728055 398555954 2105189758 492522712) := by
  rw [First15Slot3Tail1]
  exact horner_step _ _ _ _ _ First15Slot3Horner2 First15Slot3Cell1
def First15Slot3Tail0 : List WideExact := (word 1292398186 0 0 0 0 0 0 0) :: First15Slot3Tail1
theorem First15Slot3Horner0 : horner PinnedGamma First15Slot3Tail0 = (word 1292008843 1630330762 870864994 1675073848 2106156041 1286506281 1694260472 684993075) := by
  rw [First15Slot3Tail0]
  exact horner_step _ _ _ _ _ First15Slot3Horner1 First15Slot3Cell0
theorem First15Slot3Spine : List.ofFn First15Slot3 = First15Slot3Tail0 := by rfl
attribute [local irreducible] PinnedGamma word
theorem First15Slot3Actual : TwoFoldExtraction.batchedWord
    (LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
      (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2) PinnedGamma
    (AspisR1.childIndex (⟨175893,by omega⟩ : Fin 262144) 3) = (word 1292008843 1630330762 870864994 1675073848 2106156041 1286506281 1694260472 684993075) := by
  rw [first_batched_horner,First15Word3,First15Slot3Spine,First15Slot3Horner0]
#print axioms First15Slot3Actual
end AspisRefine.PinnedArithmetic
