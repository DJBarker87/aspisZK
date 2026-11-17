import AspisPinnedFirst03Inputs
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft OraclePortStoredDecisionDraftC4
open AspisRefine.Pinned AspisRefine.PinnedCertificates
attribute [local irreducible] proofBytes words
theorem First03Slot3Cell28 : (word 306491134 1503769605 192076327 1351555324 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 0 0 0 0 0 0 0 0) = (word 306491134 1503769605 192076327 1351555324 0 0 0 0) := by
  exact horner_zero_cell _ _
theorem First03Slot3Cell27 : (word 2039960141 117215001 1990840805 157555439 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 306491134 1503769605 192076327 1351555324 0 0 0 0) = (word 1924155894 1482086246 1226541991 787220681 1456322919 1477947802 1423289742 371436275) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-5099604291195557853) 1924155894 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6204420309553105049) 1482086246 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1766793513805717930) 1226541991 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4778014370046030662) 787220681 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3728913888359661502) 1456322919 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5240365119592245498) 1477947802 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2168554587617349792) 1423289742 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4307104332925884878) 371436275 2147483647).mpr (by norm_num)
theorem First03Slot3Cell26 : (word 1496851466 577591794 1608622039 1261554949 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1924155894 1482086246 1226541991 787220681 1456322919 1477947802 1423289742 371436275) = (word 869423565 1668318061 2098672964 730406035 1855145215 1969905288 832454061 145348680) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (2312808453822798779) 869423565 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21987578592168074993) 1668318061 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4331443796196618982) 2098672964 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14328895358276743102) 730406035 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4409583190347303910) 1855145215 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17943300241543630212) 1969905288 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4709306221363501967) 832454061 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10966802055234455435) 145348680 2147483647).mpr (by norm_num)
theorem First03Slot3Cell25 : (word 1710738076 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 869423565 1668318061 2098672964 730406035 1855145215 1969905288 832454061 145348680) = (word 1232576072 2133427733 1089374874 2126198683 1655896071 1037074608 2107828263 1981736908) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (2225156422347583060) 1232576072 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21746762559597411177) 2133427733 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3507063346813164425) 1089374874 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14779721476475124440) 2126198683 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2445173567731857208) 1655896071 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16483614094886003022) 1037074608 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5313961905950617537) 2107828263 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12223340673605752993) 1981736908 2147483647).mpr (by norm_num)
theorem First03Slot3Cell24 : (word 2061188332 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1232576072 2133427733 1089374874 2126198683 1655896071 1037074608 2107828263 1981736908) = (word 1838048903 1774622616 1695836511 1837109684 1452642803 934241985 361513593 1513166584) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-9835641737563023709) 1838048903 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (32495235032883531617) 1774622616 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (424488200083094998) 1695836511 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18648946196535793196) 1837109684 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3656457547447909507) 1452642803 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (25074668140238547735) 934241985 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1832788556904235906) 361513593 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15933998563951851626) 1513166584 2147483647).mpr (by norm_num)
theorem First03Slot3Cell23 : (word 1338954941 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1838048903 1774622616 1695836511 1837109684 1452642803 934241985 361513593 1513166584) = (word 299950175 631239588 713973442 875916776 1908110141 2113153271 836023184 2059933744) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-8303899970761940369) 299950175 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (23282970619973762760) 631239588 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1574540626364110347) 713973442 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14884724543570778541) 875916776 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3470572676768114133) 1908110141 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18501325243896845922) 2113153271 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1881743803629050758) 836023184 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13796625143807159613) 2059933744 2147483647).mpr (by norm_num)
theorem First03Slot3Cell22 : (word 1217567695 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 299950175 631239588 713973442 875916776 1908110141 2113153271 836023184 2059933744) = (word 1637621123 602151083 1855298075 789627503 74151717 2097349870 1633547660 1775295377) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-11522342041272236134) 1637621123 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20480739844144738278) 602151083 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1752079094814154901) 1855298075 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13887630895291774204) 789627503 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-5420232041153394740) 74151717 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16142727867580942844) 2097349870 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (615731769941355516) 1633547660 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12278188097233425796) 1775295377 2147483647).mpr (by norm_num)
theorem First03Slot3Cell21 : (word 455425441 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1637621123 602151083 1855298075 789627503 74151717 2097349870 1633547660 1775295377) = (word 1285210421 544040831 1876215425 1009678330 1804601653 1788006168 143352128 1651550211) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4980261133000268943) 1285210421 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (25735180295872836408) 544040831 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-345797360528535490) 1876215425 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14042614543355195626) 1009678330 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-984437153014291978) 1804601653 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20439547361622169348) 1788006168 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2433818888169721467) 143352128 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13053836957507883239) 1651550211 2147483647).mpr (by norm_num)
theorem First03Slot3Cell20 : (word 1886913395 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1285210421 544040831 1876215425 1009678330 1804601653 1788006168 143352128 1651550211) = (word 44116610 1181116347 1896563489 1539578619 940205463 11056184 2032022309 441199188) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-7021934993483562020) 44116610 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20436240770922327630) 1181116347 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1695262735022797358) 1896563489 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13456970954207040359) 1539578619 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2394663450530709239) 940205463 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15626799852072836317) 11056184 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3069933718445031998) 2032022309 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12959107299394988918) 441199188 2147483647).mpr (by norm_num)
theorem First03Slot3Cell19 : (word 1283994366 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 44116610 1181116347 1896563489 1539578619 940205463 11056184 2032022309 441199188) = (word 1244960438 42881365 1998000871 1268508666 2059850650 2097642433 392365470 780242782) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (2007857484889974585) 1244960438 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (25060212999569984362) 42881365 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3535044404659688087) 1998000871 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10983760393268074548) 1268508666 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2220147542122281664) 2059850650 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16052078208417176468) 2097642433 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4945872050961808579) 392365470 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10230183506744425463) 780242782 2147483647).mpr (by norm_num)
theorem First03Slot3Cell18 : (word 656672971 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1244960438 42881365 1998000871 1268508666 2059850650 2097642433 392365470 780242782) = (word 2110296224 857105987 1061915378 210847214 1247960474 1956068844 2114846918 1905749415) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-2365766458435020608) 2110296224 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20547978336923827043) 857105987 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3746340967633924204) 1061915378 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13619252198978267772) 210847214 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1702253212404490508) 1247960474 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14445647169147158217) 1956068844 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4340166110282728604) 2114846918 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13046635452956246529) 1905749415 2147483647).mpr (by norm_num)
theorem First03Slot3Cell17 : (word 1171972430 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 2110296224 857105987 1061915378 210847214 1247960474 1956068844 2114846918 1905749415) = (word 1059790825 148373416 705686632 762989356 1741054340 365355984 1406370940 11727269) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-2452140171618246425) 1059790825 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (26965524875001097120) 148373416 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2497900294679774781) 705686632 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15870439635730303394) 762989356 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2158579275838308528) 1741054340 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22610796639637701709) 365355984 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4547647185601858161) 1406370940 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12462875996964053570) 11727269 2147483647).mpr (by norm_num)
theorem First03Slot3Cell16 : (word 991523754 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1059790825 148373416 705686632 762989356 1741054340 365355984 1406370940 11727269) = (word 771244270 790828060 18044765 1122959282 153490399 1350324902 1303236919 1719423044) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (5035826449789128186) 771244270 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15878534787966389651) 790828060 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6323242944804552562) 18044765 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8643581331227715799) 1122959282 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6787805543969837442) 153490399 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10784013758849829859) 1350324902 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5417584094262300967) 1303236919 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6664946801352574120) 1719423044 2147483647).mpr (by norm_num)
theorem First03Slot3Cell15 : (word 573147155 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 771244270 790828060 18044765 1122959282 153490399 1350324902 1303236919 1719423044) = (word 117928463 1537695541 1709464132 1752481199 121751994 1500151838 833753048 297424972) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-11092959188007278263) 117928463 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17195212432799435261) 1537695541 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3677711405446328231) 1709464132 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10439897389064048372) 1752481199 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-5292185650741311654) 121751994 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14572797379770092568) 1500151838 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2166422001653945725) 833753048 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9104657463961312471) 297424972 2147483647).mpr (by norm_num)
theorem First03Slot3Cell14 : (word 1521163407 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 117928463 1537695541 1709464132 1752481199 121751994 1500151838 833753048 297424972) = (word 1315977596 860221318 1954482844 1689073735 2094568039 244680068 1761715579 1158046104) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4933762835644631089) 1315977596 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19079957525847781107) 860221318 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2088858490386168301) 1954482844 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11444770017531739362) 1689073735 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3467745192237833685) 2094568039 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13667755941120591431) 244680068 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-110984697599345287) 1761715579 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11134709206991078279) 1158046104 2147483647).mpr (by norm_num)
theorem First03Slot3Cell13 : (word 543087964 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1315977596 860221318 1954482844 1689073735 2094568039 244680068 1761715579 1158046104) = (word 464038816 634232816 456952993 1270765828 1792000977 151337040 1645245658 2084472858) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (51677349740641043) 464038816 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (28806235342437155602) 634232816 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6424710662800948226) 456952993 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14439400804252662771) 1270765828 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3412055398207432500) 1792000977 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19697533026269254770) 151337040 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6595418648804929591) 1645245658 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13161332324940489743) 2084472858 2147483647).mpr (by norm_num)
theorem First03Slot3Cell12 : (word 72816783 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 464038816 634232816 456952993 1270765828 1792000977 151337040 1645245658 2084472858) = (word 1691476142 1549947950 195549001 2121527117 1985728933 1251253235 1439754661 1838188700) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-8263669916965615436) 1691476142 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22743351655923783808) 1549947950 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1420903826058622536) 195549001 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11509172960195925923) 2121527117 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2638195437301574862) 1985728933 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16438355022541165143) 1251253235 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2289989175048507290) 1439754661 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10168598766342654771) 1838188700 2147483647).mpr (by norm_num)
theorem First03Slot3Cell11 : (word 608030150 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1691476142 1549947950 195549001 2121527117 1985728933 1251253235 1439754661 1838188700) = (word 184060201 324188338 917074158 1348956397 1328417749 2089650019 115790309 1636000140) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-11769727722158982354) 184060201 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (25908995901906762668) 324188338 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (380258108567161718) 917074158 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17055911046092547956) 1348956397 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3512336956494531701) 1328417749 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21054928053162558554) 2089650019 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (151343023227369098) 115790309 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14190611113261205067) 1636000140 2147483647).mpr (by norm_num)
theorem First03Slot3Cell10 : (word 848787952 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 184060201 324188338 917074158 1348956397 1328417749 2089650019 115790309 1636000140) = (word 2106609660 1918080804 1054209834 869521641 280940170 1849873676 941068409 584856442) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-12762910508650184967) 2106609660 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16010100855763434323) 1918080804 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2975350987139900650) 1054209834 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11550016373480491906) 869521641 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-6760149982841368645) 280940170 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12111396596530949880) 1849873676 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1212307859136739424) 941068409 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11515898540286726669) 584856442 2147483647).mpr (by norm_num)
theorem First03Slot3Cell9 : (word 2001117741 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 2106609660 1918080804 1054209834 869521641 280940170 1849873676 941068409 584856442) = (word 835332856 1123723584 2137750617 1496988273 254577710 1566377314 1845006147 169402097) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-2625678486418047919) 835332856 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18850795757978760065) 1123723584 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (98085274037423175) 2137750617 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13533672019846476912) 1496988273 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-29201067912984419) 254577710 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17261150205244681230) 1566377314 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1047820707735754880) 1845006147 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10684042374504394513) 169402097 2147483647).mpr (by norm_num)
theorem First03Slot3Cell8 : (word 926249923 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 835332856 1123723584 2137750617 1496988273 254577710 1566377314 1845006147 169402097) = (word 857384782 284038554 1150734531 1403125954 1115159714 481499046 204366622 657405480) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1568538145573668106) 857384782 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (25191996391826009879) 284038554 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1676736734304199273) 1150734531 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13299699385739637887) 1403125954 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2461707413156561135) 1115159714 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17787655540910731953) 481499046 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3540533089747428081) 204366622 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12221614576465570493) 657405480 2147483647).mpr (by norm_num)
theorem First03Slot3Cell7 : (word 332668718 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 857384782 284038554 1150734531 1403125954 1115159714 481499046 204366622 657405480) = (word 925832573 1994214549 1881378925 1727204045 793410623 412772958 4447237 509952193) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-3740142539714435804) 925832573 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13470606702726013369) 1994214549 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2199815858263748273) 1881378925 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7900784425009977254) 1727204045 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-480330956476026581) 793410623 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9102564638183443901) 412772958 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1774573893386944745) 4447237 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8157790939486136697) 509952193 2147483647).mpr (by norm_num)
theorem First03Slot3Cell6 : (word 2094321680 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 925832573 1994214549 1881378925 1727204045 793410623 412772958 4447237 509952193) = (word 224960718 1135031425 1012892048 1374777518 1252798182 52017675 75090686 110206211) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4467736379708027407) 224960718 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17189264272061768429) 1135031425 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (966802883411047773) 1012892048 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10724858568743632021) 1374777518 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3145965534743520032) 1252798182 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12821552342826163759) 52017675 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1432077889875625084) 75090686 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10460358742606891851) 110206211 2147483647).mpr (by norm_num)
theorem First03Slot3Cell5 : (word 400993640 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 224960718 1135031425 1012892048 1374777518 1252798182 52017675 75090686 110206211) = (word 497096338 635181689 910942099 2142424627 1778398552 812874086 525743548 1772021620) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-2231769377465515156) 497096338 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11290314258769614967) 635181689 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1933596576624728036) 910942099 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7131276449134414311) 2142424627 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1047417447485632874) 1778398552 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7388839275579481356) 812874086 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1600364641017065321) 525743548 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6775921968086324529) 1772021620 2147483647).mpr (by norm_num)
theorem First03Slot3Cell4 : (word 1291423646 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 497096338 635181689 910942099 2142424627 1778398552 812874086 525743548 1772021620) = (word 214171099 820011391 1088320967 450542198 1533829425 1184036662 1641639069 180020383) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-12487396770325968827) 214171099 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20473653749622919746) 820011391 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-329082068015203693) 1088320967 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12327806751397143706) 450542198 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-5687675330206515621) 1533829425 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14395135939226066807) 1184036662 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-20508995468188093) 1641639069 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12358640621977958471) 180020383 2147483647).mpr (by norm_num)
theorem First03Slot3Cell3 : (word 1483488762 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 214171099 820011391 1088320967 450542198 1533829425 1184036662 1641639069 180020383) = (word 1537080842 432220810 1133135962 1841800674 1353354359 1716321116 2071319583 390709554) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (3461577614245363978) 1537080842 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18800632570812867353) 432220810 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3380943229996448881) 1133135962 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10778335256380373058) 1841800674 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3886442981444269533) 1353354359 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13316777015679883026) 1716321116 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4861925832400290957) 2071319583 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8318949188958425284) 390709554 2147483647).mpr (by norm_num)
theorem First03Slot3Cell2 : (word 1076759241 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1537080842 432220810 1133135962 1841800674 1353354359 1716321116 2071319583 390709554) = (word 2051141942 98779242 33603232 106832693 390780196 1107204664 2086388023 2116687914) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-144134670076734297) 2051141942 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (25848736011602947966) 98779242 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3661468955427500388) 33603232 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15035040486761938910) 106832693 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4558739843861121451) 390780196 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18633678976497637785) 1107204664 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3554513072732466074) 2086388023 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12921716277881587500) 2116687914 2147483647).mpr (by norm_num)
theorem First03Slot3Cell1 : (word 1447453990 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 2051141942 98779242 33603232 106832693 390780196 1107204664 2086388023 2116687914) = (word 1194417434 923767658 403270574 1278796066 670697004 129804241 109376048 1292564216) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4599336545301193332) 1194417434 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20188083367213440429) 923767658 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (956803382897208439) 403270574 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10635001219280184986) 1278796066 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1097259138779809645) 670697004 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17672605757733420338) 129804241 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2049620029881812242) 109376048 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8156367564485197003) 1292564216 2147483647).mpr (by norm_num)
theorem First03Slot3Cell0 : (word 1764395299 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1194417434 923767658 403270574 1278796066 670697004 129804241 109376048 1292564216) = (word 1971969105 1568871344 136451717 1380839466 1040262695 425550266 1820621066 416638351) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-8562410573739756946) 1971969105 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11799671071949545225) 1568871344 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-252411456750644151) 136451717 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7516411373273653125) 1380839466 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4078944785409782912) 1040262695 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9900672799550267087) 425550266 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-690032183822552506) 1820621066 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7168886754447680643) 416638351 2147483647).mpr (by norm_num)
def First03Slot3Tail29 : List WideExact := []
theorem First03Slot3Horner29 : horner PinnedGamma First03Slot3Tail29 = (word 0 0 0 0 0 0 0 0) := by rfl
def First03Slot3Tail28 : List WideExact := (word 306491134 1503769605 192076327 1351555324 0 0 0 0) :: First03Slot3Tail29
theorem First03Slot3Horner28 : horner PinnedGamma First03Slot3Tail28 = (word 306491134 1503769605 192076327 1351555324 0 0 0 0) := by
  rw [First03Slot3Tail28]
  exact horner_step _ _ _ _ _ First03Slot3Horner29 First03Slot3Cell28
def First03Slot3Tail27 : List WideExact := (word 2039960141 117215001 1990840805 157555439 0 0 0 0) :: First03Slot3Tail28
theorem First03Slot3Horner27 : horner PinnedGamma First03Slot3Tail27 = (word 1924155894 1482086246 1226541991 787220681 1456322919 1477947802 1423289742 371436275) := by
  rw [First03Slot3Tail27]
  exact horner_step _ _ _ _ _ First03Slot3Horner28 First03Slot3Cell27
def First03Slot3Tail26 : List WideExact := (word 1496851466 577591794 1608622039 1261554949 0 0 0 0) :: First03Slot3Tail27
theorem First03Slot3Horner26 : horner PinnedGamma First03Slot3Tail26 = (word 869423565 1668318061 2098672964 730406035 1855145215 1969905288 832454061 145348680) := by
  rw [First03Slot3Tail26]
  exact horner_step _ _ _ _ _ First03Slot3Horner27 First03Slot3Cell26
def First03Slot3Tail25 : List WideExact := (word 1710738076 0 0 0 0 0 0 0) :: First03Slot3Tail26
theorem First03Slot3Horner25 : horner PinnedGamma First03Slot3Tail25 = (word 1232576072 2133427733 1089374874 2126198683 1655896071 1037074608 2107828263 1981736908) := by
  rw [First03Slot3Tail25]
  exact horner_step _ _ _ _ _ First03Slot3Horner26 First03Slot3Cell25
def First03Slot3Tail24 : List WideExact := (word 2061188332 0 0 0 0 0 0 0) :: First03Slot3Tail25
theorem First03Slot3Horner24 : horner PinnedGamma First03Slot3Tail24 = (word 1838048903 1774622616 1695836511 1837109684 1452642803 934241985 361513593 1513166584) := by
  rw [First03Slot3Tail24]
  exact horner_step _ _ _ _ _ First03Slot3Horner25 First03Slot3Cell24
def First03Slot3Tail23 : List WideExact := (word 1338954941 0 0 0 0 0 0 0) :: First03Slot3Tail24
theorem First03Slot3Horner23 : horner PinnedGamma First03Slot3Tail23 = (word 299950175 631239588 713973442 875916776 1908110141 2113153271 836023184 2059933744) := by
  rw [First03Slot3Tail23]
  exact horner_step _ _ _ _ _ First03Slot3Horner24 First03Slot3Cell23
def First03Slot3Tail22 : List WideExact := (word 1217567695 0 0 0 0 0 0 0) :: First03Slot3Tail23
theorem First03Slot3Horner22 : horner PinnedGamma First03Slot3Tail22 = (word 1637621123 602151083 1855298075 789627503 74151717 2097349870 1633547660 1775295377) := by
  rw [First03Slot3Tail22]
  exact horner_step _ _ _ _ _ First03Slot3Horner23 First03Slot3Cell22
def First03Slot3Tail21 : List WideExact := (word 455425441 0 0 0 0 0 0 0) :: First03Slot3Tail22
theorem First03Slot3Horner21 : horner PinnedGamma First03Slot3Tail21 = (word 1285210421 544040831 1876215425 1009678330 1804601653 1788006168 143352128 1651550211) := by
  rw [First03Slot3Tail21]
  exact horner_step _ _ _ _ _ First03Slot3Horner22 First03Slot3Cell21
def First03Slot3Tail20 : List WideExact := (word 1886913395 0 0 0 0 0 0 0) :: First03Slot3Tail21
theorem First03Slot3Horner20 : horner PinnedGamma First03Slot3Tail20 = (word 44116610 1181116347 1896563489 1539578619 940205463 11056184 2032022309 441199188) := by
  rw [First03Slot3Tail20]
  exact horner_step _ _ _ _ _ First03Slot3Horner21 First03Slot3Cell20
def First03Slot3Tail19 : List WideExact := (word 1283994366 0 0 0 0 0 0 0) :: First03Slot3Tail20
theorem First03Slot3Horner19 : horner PinnedGamma First03Slot3Tail19 = (word 1244960438 42881365 1998000871 1268508666 2059850650 2097642433 392365470 780242782) := by
  rw [First03Slot3Tail19]
  exact horner_step _ _ _ _ _ First03Slot3Horner20 First03Slot3Cell19
def First03Slot3Tail18 : List WideExact := (word 656672971 0 0 0 0 0 0 0) :: First03Slot3Tail19
theorem First03Slot3Horner18 : horner PinnedGamma First03Slot3Tail18 = (word 2110296224 857105987 1061915378 210847214 1247960474 1956068844 2114846918 1905749415) := by
  rw [First03Slot3Tail18]
  exact horner_step _ _ _ _ _ First03Slot3Horner19 First03Slot3Cell18
def First03Slot3Tail17 : List WideExact := (word 1171972430 0 0 0 0 0 0 0) :: First03Slot3Tail18
theorem First03Slot3Horner17 : horner PinnedGamma First03Slot3Tail17 = (word 1059790825 148373416 705686632 762989356 1741054340 365355984 1406370940 11727269) := by
  rw [First03Slot3Tail17]
  exact horner_step _ _ _ _ _ First03Slot3Horner18 First03Slot3Cell17
def First03Slot3Tail16 : List WideExact := (word 991523754 0 0 0 0 0 0 0) :: First03Slot3Tail17
theorem First03Slot3Horner16 : horner PinnedGamma First03Slot3Tail16 = (word 771244270 790828060 18044765 1122959282 153490399 1350324902 1303236919 1719423044) := by
  rw [First03Slot3Tail16]
  exact horner_step _ _ _ _ _ First03Slot3Horner17 First03Slot3Cell16
def First03Slot3Tail15 : List WideExact := (word 573147155 0 0 0 0 0 0 0) :: First03Slot3Tail16
theorem First03Slot3Horner15 : horner PinnedGamma First03Slot3Tail15 = (word 117928463 1537695541 1709464132 1752481199 121751994 1500151838 833753048 297424972) := by
  rw [First03Slot3Tail15]
  exact horner_step _ _ _ _ _ First03Slot3Horner16 First03Slot3Cell15
def First03Slot3Tail14 : List WideExact := (word 1521163407 0 0 0 0 0 0 0) :: First03Slot3Tail15
theorem First03Slot3Horner14 : horner PinnedGamma First03Slot3Tail14 = (word 1315977596 860221318 1954482844 1689073735 2094568039 244680068 1761715579 1158046104) := by
  rw [First03Slot3Tail14]
  exact horner_step _ _ _ _ _ First03Slot3Horner15 First03Slot3Cell14
def First03Slot3Tail13 : List WideExact := (word 543087964 0 0 0 0 0 0 0) :: First03Slot3Tail14
theorem First03Slot3Horner13 : horner PinnedGamma First03Slot3Tail13 = (word 464038816 634232816 456952993 1270765828 1792000977 151337040 1645245658 2084472858) := by
  rw [First03Slot3Tail13]
  exact horner_step _ _ _ _ _ First03Slot3Horner14 First03Slot3Cell13
def First03Slot3Tail12 : List WideExact := (word 72816783 0 0 0 0 0 0 0) :: First03Slot3Tail13
theorem First03Slot3Horner12 : horner PinnedGamma First03Slot3Tail12 = (word 1691476142 1549947950 195549001 2121527117 1985728933 1251253235 1439754661 1838188700) := by
  rw [First03Slot3Tail12]
  exact horner_step _ _ _ _ _ First03Slot3Horner13 First03Slot3Cell12
def First03Slot3Tail11 : List WideExact := (word 608030150 0 0 0 0 0 0 0) :: First03Slot3Tail12
theorem First03Slot3Horner11 : horner PinnedGamma First03Slot3Tail11 = (word 184060201 324188338 917074158 1348956397 1328417749 2089650019 115790309 1636000140) := by
  rw [First03Slot3Tail11]
  exact horner_step _ _ _ _ _ First03Slot3Horner12 First03Slot3Cell11
def First03Slot3Tail10 : List WideExact := (word 848787952 0 0 0 0 0 0 0) :: First03Slot3Tail11
theorem First03Slot3Horner10 : horner PinnedGamma First03Slot3Tail10 = (word 2106609660 1918080804 1054209834 869521641 280940170 1849873676 941068409 584856442) := by
  rw [First03Slot3Tail10]
  exact horner_step _ _ _ _ _ First03Slot3Horner11 First03Slot3Cell10
def First03Slot3Tail9 : List WideExact := (word 2001117741 0 0 0 0 0 0 0) :: First03Slot3Tail10
theorem First03Slot3Horner9 : horner PinnedGamma First03Slot3Tail9 = (word 835332856 1123723584 2137750617 1496988273 254577710 1566377314 1845006147 169402097) := by
  rw [First03Slot3Tail9]
  exact horner_step _ _ _ _ _ First03Slot3Horner10 First03Slot3Cell9
def First03Slot3Tail8 : List WideExact := (word 926249923 0 0 0 0 0 0 0) :: First03Slot3Tail9
theorem First03Slot3Horner8 : horner PinnedGamma First03Slot3Tail8 = (word 857384782 284038554 1150734531 1403125954 1115159714 481499046 204366622 657405480) := by
  rw [First03Slot3Tail8]
  exact horner_step _ _ _ _ _ First03Slot3Horner9 First03Slot3Cell8
def First03Slot3Tail7 : List WideExact := (word 332668718 0 0 0 0 0 0 0) :: First03Slot3Tail8
theorem First03Slot3Horner7 : horner PinnedGamma First03Slot3Tail7 = (word 925832573 1994214549 1881378925 1727204045 793410623 412772958 4447237 509952193) := by
  rw [First03Slot3Tail7]
  exact horner_step _ _ _ _ _ First03Slot3Horner8 First03Slot3Cell7
def First03Slot3Tail6 : List WideExact := (word 2094321680 0 0 0 0 0 0 0) :: First03Slot3Tail7
theorem First03Slot3Horner6 : horner PinnedGamma First03Slot3Tail6 = (word 224960718 1135031425 1012892048 1374777518 1252798182 52017675 75090686 110206211) := by
  rw [First03Slot3Tail6]
  exact horner_step _ _ _ _ _ First03Slot3Horner7 First03Slot3Cell6
def First03Slot3Tail5 : List WideExact := (word 400993640 0 0 0 0 0 0 0) :: First03Slot3Tail6
theorem First03Slot3Horner5 : horner PinnedGamma First03Slot3Tail5 = (word 497096338 635181689 910942099 2142424627 1778398552 812874086 525743548 1772021620) := by
  rw [First03Slot3Tail5]
  exact horner_step _ _ _ _ _ First03Slot3Horner6 First03Slot3Cell5
def First03Slot3Tail4 : List WideExact := (word 1291423646 0 0 0 0 0 0 0) :: First03Slot3Tail5
theorem First03Slot3Horner4 : horner PinnedGamma First03Slot3Tail4 = (word 214171099 820011391 1088320967 450542198 1533829425 1184036662 1641639069 180020383) := by
  rw [First03Slot3Tail4]
  exact horner_step _ _ _ _ _ First03Slot3Horner5 First03Slot3Cell4
def First03Slot3Tail3 : List WideExact := (word 1483488762 0 0 0 0 0 0 0) :: First03Slot3Tail4
theorem First03Slot3Horner3 : horner PinnedGamma First03Slot3Tail3 = (word 1537080842 432220810 1133135962 1841800674 1353354359 1716321116 2071319583 390709554) := by
  rw [First03Slot3Tail3]
  exact horner_step _ _ _ _ _ First03Slot3Horner4 First03Slot3Cell3
def First03Slot3Tail2 : List WideExact := (word 1076759241 0 0 0 0 0 0 0) :: First03Slot3Tail3
theorem First03Slot3Horner2 : horner PinnedGamma First03Slot3Tail2 = (word 2051141942 98779242 33603232 106832693 390780196 1107204664 2086388023 2116687914) := by
  rw [First03Slot3Tail2]
  exact horner_step _ _ _ _ _ First03Slot3Horner3 First03Slot3Cell2
def First03Slot3Tail1 : List WideExact := (word 1447453990 0 0 0 0 0 0 0) :: First03Slot3Tail2
theorem First03Slot3Horner1 : horner PinnedGamma First03Slot3Tail1 = (word 1194417434 923767658 403270574 1278796066 670697004 129804241 109376048 1292564216) := by
  rw [First03Slot3Tail1]
  exact horner_step _ _ _ _ _ First03Slot3Horner2 First03Slot3Cell1
def First03Slot3Tail0 : List WideExact := (word 1764395299 0 0 0 0 0 0 0) :: First03Slot3Tail1
theorem First03Slot3Horner0 : horner PinnedGamma First03Slot3Tail0 = (word 1971969105 1568871344 136451717 1380839466 1040262695 425550266 1820621066 416638351) := by
  rw [First03Slot3Tail0]
  exact horner_step _ _ _ _ _ First03Slot3Horner1 First03Slot3Cell0
theorem First03Slot3Spine : List.ofFn First03Slot3 = First03Slot3Tail0 := by rfl
attribute [local irreducible] PinnedGamma word
theorem First03Slot3Actual : TwoFoldExtraction.batchedWord
    (LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
      (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2) PinnedGamma
    (AspisR1.childIndex (⟨39570,by omega⟩ : Fin 262144) 3) = (word 1971969105 1568871344 136451717 1380839466 1040262695 425550266 1820621066 416638351) := by
  rw [first_batched_horner,First03Word3,First03Slot3Spine,First03Slot3Horner0]
#print axioms First03Slot3Actual
end AspisRefine.PinnedArithmetic
