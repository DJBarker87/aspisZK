import AspisPinnedFirst21Inputs
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft OraclePortStoredDecisionDraftC4
open AspisRefine.Pinned AspisRefine.PinnedCertificates
attribute [local irreducible] proofBytes words
theorem First21Slot1Cell28 : (word 1546007900 227600622 1970856552 1970194433 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 0 0 0 0 0 0 0 0) = (word 1546007900 227600622 1970856552 1970194433 0 0 0 0) := by
  exact horner_zero_cell _ _
theorem First21Slot1Cell27 : (word 896687813 2033228576 498806847 1930322846 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1546007900 227600622 1970856552 1970194433 0 0 0 0) = (word 159104894 650991742 1305150254 457077471 462075909 299041114 566847158 466787663) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-227253350795937042) 159104894 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13136839578875755646) 650991742 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3357620582804467435) 1305150254 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6200234474205553167) 457077471 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1591871310917257977) 462075909 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8085433425557228447) 299041114 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1993139941260347975) 566847158 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7976836734621829071) 466787663 2147483647).mpr (by norm_num)
theorem First21Slot1Cell26 : (word 670297840 335072181 1305470286 1624022777 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 159104894 650991742 1305150254 457077471 462075909 299041114 566847158 466787663) = (word 1129974256 954721440 1579829791 601561170 1376222734 658059265 801550254 1508274407) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (169173958919715917) 1129974256 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11814999547614676387) 954721440 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1368613060199953784) 1579829791 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5695929782739604582) 601561170 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-11889024291833839) 1376222734 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8053761317035558273) 658059265 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2652087054387280238) 801550254 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5564997999893987458) 1508274407 2147483647).mpr (by norm_num)
theorem First21Slot1Cell25 : (word 1901634852 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1129974256 954721440 1579829791 601561170 1376222734 658059265 801550254 1508274407) = (word 2136982483 510716824 667520203 1482745049 694171638 693222265 1290118055 578728418) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-3052447609636997712) 2136982483 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20075628246731522183) 510716824 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2790465978433411263) 667520203 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11114369139859557670) 1482745049 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-554600475915918246) 694171638 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15344521631392094518) 693222265 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4162909970261238407) 1290118055 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10013249407217190735) 578728418 2147483647).mpr (by norm_num)
theorem First21Slot1Cell24 : (word 326874178 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 2136982483 510716824 667520203 1482745049 694171638 693222265 1290118055 578728418) = (word 372571932 1341734569 1281449906 2092887861 1597653126 1889939611 285803416 423764182) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-1192985044515182012) 372571932 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18337364319068647235) 1341734569 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3387385739067821294) 1281449906 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10605455607502906325) 2092887861 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3249217013050715445) 1597653126 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14364996838022496145) 1889939611 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2176179315914462330) 285803416 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9095518192445330846) 423764182 2147483647).mpr (by norm_num)
theorem First21Slot1Cell23 : (word 1270042741 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 372571932 1341734569 1281449906 2092887861 1597653126 1889939611 285803416 423764182) = (word 1130179108 5422208 1673562129 1555588645 1623579920 1501926552 265899181 1186175462) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-7795749201681495209) 1130179108 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18638863071786673680) 5422208 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-718375433351928481) 1673562129 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13794391427449969229) 1555588645 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3658274893967951786) 1623579920 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13514484446738998421) 1501926552 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-46671109363012882) 265899181 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12827681659573334241) 1186175462 2147483647).mpr (by norm_num)
theorem First21Slot1Cell22 : (word 2083357532 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1130179108 5422208 1673562129 1555588645 1623579920 1501926552 265899181 1186175462) = (word 1355812383 42371725 1068619639 2000631499 1234109687 917676206 495248405 50355263) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-6144289145396536582) 1355812383 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19015291084407227788) 42371725 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2142616292630831906) 1068619639 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11872851117433260138) 2000631499 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1068458409051365506) 1234109687 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13274900738019870949) 917676206 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2465587582626813541) 495248405 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12126586307059894334) 50355263 2147483647).mpr (by norm_num)
theorem First21Slot1Cell21 : (word 392589789 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1355812383 42371725 1068619639 2000631499 1234109687 917676206 495248405 50355263) = (word 582229245 1025420663 516833828 1233560895 1385907322 104261387 836769082 1275052840) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-1823572543990046688) 582229245 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15291083646504861269) 1025420663 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3458901266632886627) 516833828 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9655570791542534217) 1233560895 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2443304429907774364) 1385907322 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10131670165515996765) 104261387 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1866753315506749626) 836769082 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9537696082067610379) 1275052840 2147483647).mpr (by norm_num)
theorem First21Slot1Cell20 : (word 824510961 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 582229245 1025420663 516833828 1233560895 1385907322 104261387 836769082 1275052840) = (word 1777966751 189561123 199659256 1380181292 223838990 1807492673 588308427 1740991413) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-6367441553782930600) 1777966751 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16558629488136836492) 189561123 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1116377560300271620) 199659256 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9391471859064207711) 1380181292 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2512268887788994165) 223838990 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12352875293585682684) 1807492673 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1336386886661916213) 588308427 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8263969668313014898) 1740991413 2147483647).mpr (by norm_num)
theorem First21Slot1Cell19 : (word 53881010 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1777966751 189561123 199659256 1380181292 223838990 1807492673 588308427 1740991413) = (word 1561279752 818180919 1287991184 1138323044 697397048 38308252 514496665 1120241582) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-12249863044438441954) 1561279752 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15402467414692288048) 818180919 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2774464818126065236) 1287991184 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10787410122137159086) 1138323044 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4588099019424016711) 697397048 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13731614483156536412) 38308252 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2497623145662560605) 514496665 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10159221329455999930) 1120241582 2147483647).mpr (by norm_num)
theorem First21Slot1Cell18 : (word 383462838 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1561279752 818180919 1287991184 1138323044 697397048 38308252 514496665 1120241582) = (word 80163817 471166235 2096404363 422187641 1765292228 1812673800 826339580 825174158) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-3288409706769628589) 80163817 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16312050584231695854) 471166235 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2676582916312159125) 2096404363 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8585154961986347152) 422187641 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-367328727468982315) 1765292228 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12451405212717065954) 1812673800 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2493494064231193012) 826339580 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8333747501351850535) 825174158 2147483647).mpr (by norm_num)
theorem First21Slot1Cell17 : (word 2126572377 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 80163817 471166235 2096404363 422187641 1765292228 1812673800 826339580 825174158) = (word 444480545 520353511 180745113 1053578875 2069079277 159385181 2147335748 2092784949) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-138670805418013477) 444480545 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20067379963916494688) 520353511 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2513981377553041948) 180745113 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11882389263888605776) 1053578875 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (835156738132246444) 2069079277 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13775593142334426214) 159385181 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5156810611775792744) 2147335748 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10951814188988894014) 2092784949 2147483647).mpr (by norm_num)
theorem First21Slot1Cell16 : (word 1318576216 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 444480545 520353511 180745113 1053578875 2069079277 159385181 2147335748 2092784949) = (word 575310551 7566688 1409666025 129436074 1130426717 1212882078 1298871900 44310764) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-6594286804590803797) 575310551 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (24175189221434484821) 7566688 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2347202402129537949) 1409666025 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12043648650445833313) 129436074 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-890419555118628582) 1130426717 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17513773886849696637) 1212882078 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3233123061631712709) 1298871900 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9909456447519405220) 44310764 2147483647).mpr (by norm_num)
theorem First21Slot1Cell15 : (word 528197834 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 575310551 7566688 1409666025 129436074 1130426717 1212882078 1298871900 44310764) = (word 989497968 710254098 710615272 1381701789 1290634502 499563 1827712082 116175824) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (5908300075976461108) 989497968 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15596820751279164002) 710254098 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4438096197167386355) 710615272 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8341760375428174561) 1381701789 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5820554738422250913) 1290634502 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10598332962646650894) 499563 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5606712178566665799) 1827712082 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6928067465526235776) 116175824 2147483647).mpr (by norm_num)
theorem First21Slot1Cell14 : (word 884315497 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 989497968 710254098 710615272 1381701789 1290634502 499563 1827712082 116175824) = (word 1934373386 1910266860 473497628 468807219 619946004 1076886302 1983262391 2039514923) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (2992751764504799819) 1934373386 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19415676471521816101) 1910266860 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5071366077636069107) 473497628 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9701890649391454696) 468807219 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5088507876368423467) 619946004 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13276565465354751798) 1076886302 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4244923234721738837) 1983262391 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7816255861203841172) 2039514923 2147483647).mpr (by norm_num)
theorem First21Slot1Cell13 : (word 1050851344 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1934373386 1910266860 473497628 468807219 619946004 1076886302 1983262391 2039514923) = (word 677489203 1323232348 1635482419 1799310796 1534707417 103643116 1073169516 418401176) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-6112564157556847709) 677489203 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (24585842867626967216) 1323232348 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-54056330025266408) 1635482419 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14425899278739775453) 1799310796 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1748398817117411898) 1534707417 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21902376644332730592) 103643116 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1812654058031781350) 1073169516 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10820064727688748160) 418401176 2147483647).mpr (by norm_num)
theorem First21Slot1Cell12 : (word 1920115582 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 677489203 1323232348 1635482419 1799310796 1534707417 103643116 1073169516 418401176) = (word 689744287 880062936 1926883866 1055429515 1875926021 397004761 645919465 1007467007) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-625041523692152440) 689744287 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21557580506152623954) 880062936 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4002456862594350971) 1926883866 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11460063203578605057) 1055429515 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1161352432254743617) 1875926021 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14428527604047869188) 397004761 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3989323794073655603) 645919465 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10584263776079905366) 1007467007 2147483647).mpr (by norm_num)
theorem First21Slot1Cell11 : (word 251221085 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 689744287 880062936 1926883866 1055429515 1875926021 397004761 645919465 1007467007) = (word 262801977 1674074161 751354962 526609245 2117889733 336021467 428592082 781892931) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-1223707010103443377) 262801977 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20346204942534434044) 1674074161 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4317872224333754495) 751354962 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10999325603107734179) 526609245 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (552306994110271028) 2117889733 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13873557206138731084) 336021467 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5151303817741046978) 428592082 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10435292586153838238) 781892931 2147483647).mpr (by norm_num)
theorem First21Slot1Cell10 : (word 1034265650 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 262801977 1674074161 751354962 526609245 2117889733 336021467 428592082 781892931) = (word 435805541 1878155474 1366685524 142239944 2001037909 574765457 662985959 621575145) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-2485006949898066251) 435805541 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14386110106954033912) 1878155474 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2462200224397851446) 1366685524 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9841035172640040467) 142239944 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1232684095600055899) 2001037909 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11219269763737617598) 574765457 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3242989846410660028) 662985959 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7527497037435004559) 621575145 2147483647).mpr (by norm_num)
theorem First21Slot1Cell9 : (word 330154661 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 435805541 1878155474 1366685524 142239944 2001037909 574765457 662985959 621575145) = (word 1191276855 1546206913 2002044320 1074361040 146033288 874778222 135114094 1908326058) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1283861762984054342) 1191276855 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16896011621547367588) 1546206913 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3626030480025994907) 2002044320 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10858767589164008352) 1074361040 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (796435535879554747) 146033288 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13185768724833601749) 874778222 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5190430941578621579) 135114094 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8191255485645873083) 1908326058 2147483647).mpr (by norm_num)
theorem First21Slot1Cell8 : (word 732551038 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1191276855 1546206913 2002044320 1074361040 146033288 874778222 135114094 1908326058) = (word 1890858159 217575589 1310647623 1192894739 252898639 1789638310 879512392 1266489930) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-9474049123928154199) 1890858159 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19310016144785671649) 217575589 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1658526070516257119) 1310647623 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10997967118503829355) 1192894739 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-6545864585578932318) 252898639 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15698158117658662750) 1789638310 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (589552693694907694) 879512392 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11312753715460384550) 1266489930 2147483647).mpr (by norm_num)
theorem First21Slot1Cell7 : (word 627227263 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1890858159 217575589 1310647623 1192894739 252898639 1789638310 879512392 1266489930) = (word 1828538936 88785578 30494788 1180792531 1120263634 156095730 780753112 973878988) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-5588415053744742914) 1828538936 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19276753261494874299) 88785578 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (236589658547437103) 30494788 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11636287872145336955) 1180792531 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-582416386640302321) 1120263634 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15475636513358008858) 156095730 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1015859677488429787) 780753112 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11171983301658705804) 973878988 2147483647).mpr (by norm_num)
theorem First21Slot1Cell6 : (word 1318713588 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1828538936 88785578 30494788 1180792531 1120263634 156095730 780753112 973878988) = (word 102185631 1006387676 347044510 1105150672 1671261580 1192620395 720809111 768079489) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-3746979477782585705) 102185631 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13088671087237244886) 1006387676 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3198530163585879588) 347044510 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7799542480376180143) 1105150672 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1598871118825702381) 1671261580 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10467242854707082643) 1192620395 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1452453674925579967) 720809111 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6652210525862439435) 768079489 2147483647).mpr (by norm_num)
theorem First21Slot1Cell5 : (word 467593208 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 102185631 1006387676 347044510 1105150672 1671261580 1192620395 720809111 768079489) = (word 551796259 2013239171 5616635 2049751465 1634387596 464917014 1845128233 1915998360) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-6131101109821909480) 551796259 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14905846882474864121) 2013239171 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-180973448416487228) 5616635 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10573335909299955629) 2049751465 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2486114496210555270) 1634387596 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11305131232191203369) 464917014 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (595427937188292366) 1845128233 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8751090582502216589) 1915998360 2147483647).mpr (by norm_num)
theorem First21Slot1Cell4 : (word 1463879087 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 551796259 2013239171 5616635 2049751465 1634387596 464917014 1845128233 1915998360) = (word 689099860 555940939 667146800 1677501308 615228752 1536494762 277182915 46955821) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-12387629515744593110) 689099860 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (25667543213215850279) 555940939 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1323166961043143457) 667146800 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15091882722611322041) 1677501308 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-5767066276841316924) 615228752 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20045471676068358165) 1536494762 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-531896896964733803) 277182915 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12417465715821713052) 46955821 2147483647).mpr (by norm_num)
theorem First21Slot1Cell3 : (word 590863762 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 689099860 555940939 667146800 1677501308 615228752 1536494762 277182915 46955821) = (word 2064374823 297792366 1929943845 1285722327 822728476 1962194572 1709890042 1973716590) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-5186665283854445222) 2064374823 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11751019201590456323) 297792366 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-829782621946867470) 1929943845 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9041150624694096807) 1285722327 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1494063462555202376) 822728476 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8721885876543552654) 1962194572 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1049028837678471598) 1709890042 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8581053946229454906) 1973716590 2147483647).mpr (by norm_num)
theorem First21Slot1Cell2 : (word 1833533072 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 2064374823 297792366 1929943845 1285722327 822728476 1962194572 1709890042 1973716590) = (word 1625615906 734789122 952731099 614669188 2131327003 2052883451 570262407 1650811140) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-5527649779362742652) 1625615906 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (29097208113154483393) 734789122 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1808009456657291216) 952731099 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15898886434478274957) 614669188 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (274342519799293433) 2131327003 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22295059608982296265) 2052883451 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3547678234210844265) 570262407 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14959150829992556585) 1650811140 2147483647).mpr (by norm_num)
theorem First21Slot1Cell1 : (word 1043310599 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1625615906 734789122 952731099 614669188 2131327003 2052883451 570262407 1650811140) = (word 1311332248 592464366 1503528834 876638878 1010777221 333693172 1202281291 2135835271) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-6544872359028755182) 1311332248 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19862111058110414942) 592464366 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1831907297329515404) 1503528834 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14490388525269125997) 876638878 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1046849080198853656) 1010777221 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16768042352550585749) 333693172 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2840027401869967243) 1202281291 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12099582874810420604) 2135835271 2147483647).mpr (by norm_num)
theorem First21Slot1Cell0 : (word 1990371621 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1311332248 592464366 1503528834 876638878 1010777221 333693172 1202281291 2135835271) = (word 197181715 612880047 1900464390 976378021 867478913 243058154 6338705 1332517271) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-5692288751334660608) 197181715 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22859157489495030123) 612880047 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2215236781585634507) 1900464390 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11053343514588323305) 976378021 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1597298840429778132) 867478913 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17150552036584375675) 243058154 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3584582012123659230) 6338705 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10620551227075005297) 1332517271 2147483647).mpr (by norm_num)
def First21Slot1Tail29 : List WideExact := []
theorem First21Slot1Horner29 : horner PinnedGamma First21Slot1Tail29 = (word 0 0 0 0 0 0 0 0) := by rfl
def First21Slot1Tail28 : List WideExact := (word 1546007900 227600622 1970856552 1970194433 0 0 0 0) :: First21Slot1Tail29
theorem First21Slot1Horner28 : horner PinnedGamma First21Slot1Tail28 = (word 1546007900 227600622 1970856552 1970194433 0 0 0 0) := by
  rw [First21Slot1Tail28]
  exact horner_step _ _ _ _ _ First21Slot1Horner29 First21Slot1Cell28
def First21Slot1Tail27 : List WideExact := (word 896687813 2033228576 498806847 1930322846 0 0 0 0) :: First21Slot1Tail28
theorem First21Slot1Horner27 : horner PinnedGamma First21Slot1Tail27 = (word 159104894 650991742 1305150254 457077471 462075909 299041114 566847158 466787663) := by
  rw [First21Slot1Tail27]
  exact horner_step _ _ _ _ _ First21Slot1Horner28 First21Slot1Cell27
def First21Slot1Tail26 : List WideExact := (word 670297840 335072181 1305470286 1624022777 0 0 0 0) :: First21Slot1Tail27
theorem First21Slot1Horner26 : horner PinnedGamma First21Slot1Tail26 = (word 1129974256 954721440 1579829791 601561170 1376222734 658059265 801550254 1508274407) := by
  rw [First21Slot1Tail26]
  exact horner_step _ _ _ _ _ First21Slot1Horner27 First21Slot1Cell26
def First21Slot1Tail25 : List WideExact := (word 1901634852 0 0 0 0 0 0 0) :: First21Slot1Tail26
theorem First21Slot1Horner25 : horner PinnedGamma First21Slot1Tail25 = (word 2136982483 510716824 667520203 1482745049 694171638 693222265 1290118055 578728418) := by
  rw [First21Slot1Tail25]
  exact horner_step _ _ _ _ _ First21Slot1Horner26 First21Slot1Cell25
def First21Slot1Tail24 : List WideExact := (word 326874178 0 0 0 0 0 0 0) :: First21Slot1Tail25
theorem First21Slot1Horner24 : horner PinnedGamma First21Slot1Tail24 = (word 372571932 1341734569 1281449906 2092887861 1597653126 1889939611 285803416 423764182) := by
  rw [First21Slot1Tail24]
  exact horner_step _ _ _ _ _ First21Slot1Horner25 First21Slot1Cell24
def First21Slot1Tail23 : List WideExact := (word 1270042741 0 0 0 0 0 0 0) :: First21Slot1Tail24
theorem First21Slot1Horner23 : horner PinnedGamma First21Slot1Tail23 = (word 1130179108 5422208 1673562129 1555588645 1623579920 1501926552 265899181 1186175462) := by
  rw [First21Slot1Tail23]
  exact horner_step _ _ _ _ _ First21Slot1Horner24 First21Slot1Cell23
def First21Slot1Tail22 : List WideExact := (word 2083357532 0 0 0 0 0 0 0) :: First21Slot1Tail23
theorem First21Slot1Horner22 : horner PinnedGamma First21Slot1Tail22 = (word 1355812383 42371725 1068619639 2000631499 1234109687 917676206 495248405 50355263) := by
  rw [First21Slot1Tail22]
  exact horner_step _ _ _ _ _ First21Slot1Horner23 First21Slot1Cell22
def First21Slot1Tail21 : List WideExact := (word 392589789 0 0 0 0 0 0 0) :: First21Slot1Tail22
theorem First21Slot1Horner21 : horner PinnedGamma First21Slot1Tail21 = (word 582229245 1025420663 516833828 1233560895 1385907322 104261387 836769082 1275052840) := by
  rw [First21Slot1Tail21]
  exact horner_step _ _ _ _ _ First21Slot1Horner22 First21Slot1Cell21
def First21Slot1Tail20 : List WideExact := (word 824510961 0 0 0 0 0 0 0) :: First21Slot1Tail21
theorem First21Slot1Horner20 : horner PinnedGamma First21Slot1Tail20 = (word 1777966751 189561123 199659256 1380181292 223838990 1807492673 588308427 1740991413) := by
  rw [First21Slot1Tail20]
  exact horner_step _ _ _ _ _ First21Slot1Horner21 First21Slot1Cell20
def First21Slot1Tail19 : List WideExact := (word 53881010 0 0 0 0 0 0 0) :: First21Slot1Tail20
theorem First21Slot1Horner19 : horner PinnedGamma First21Slot1Tail19 = (word 1561279752 818180919 1287991184 1138323044 697397048 38308252 514496665 1120241582) := by
  rw [First21Slot1Tail19]
  exact horner_step _ _ _ _ _ First21Slot1Horner20 First21Slot1Cell19
def First21Slot1Tail18 : List WideExact := (word 383462838 0 0 0 0 0 0 0) :: First21Slot1Tail19
theorem First21Slot1Horner18 : horner PinnedGamma First21Slot1Tail18 = (word 80163817 471166235 2096404363 422187641 1765292228 1812673800 826339580 825174158) := by
  rw [First21Slot1Tail18]
  exact horner_step _ _ _ _ _ First21Slot1Horner19 First21Slot1Cell18
def First21Slot1Tail17 : List WideExact := (word 2126572377 0 0 0 0 0 0 0) :: First21Slot1Tail18
theorem First21Slot1Horner17 : horner PinnedGamma First21Slot1Tail17 = (word 444480545 520353511 180745113 1053578875 2069079277 159385181 2147335748 2092784949) := by
  rw [First21Slot1Tail17]
  exact horner_step _ _ _ _ _ First21Slot1Horner18 First21Slot1Cell17
def First21Slot1Tail16 : List WideExact := (word 1318576216 0 0 0 0 0 0 0) :: First21Slot1Tail17
theorem First21Slot1Horner16 : horner PinnedGamma First21Slot1Tail16 = (word 575310551 7566688 1409666025 129436074 1130426717 1212882078 1298871900 44310764) := by
  rw [First21Slot1Tail16]
  exact horner_step _ _ _ _ _ First21Slot1Horner17 First21Slot1Cell16
def First21Slot1Tail15 : List WideExact := (word 528197834 0 0 0 0 0 0 0) :: First21Slot1Tail16
theorem First21Slot1Horner15 : horner PinnedGamma First21Slot1Tail15 = (word 989497968 710254098 710615272 1381701789 1290634502 499563 1827712082 116175824) := by
  rw [First21Slot1Tail15]
  exact horner_step _ _ _ _ _ First21Slot1Horner16 First21Slot1Cell15
def First21Slot1Tail14 : List WideExact := (word 884315497 0 0 0 0 0 0 0) :: First21Slot1Tail15
theorem First21Slot1Horner14 : horner PinnedGamma First21Slot1Tail14 = (word 1934373386 1910266860 473497628 468807219 619946004 1076886302 1983262391 2039514923) := by
  rw [First21Slot1Tail14]
  exact horner_step _ _ _ _ _ First21Slot1Horner15 First21Slot1Cell14
def First21Slot1Tail13 : List WideExact := (word 1050851344 0 0 0 0 0 0 0) :: First21Slot1Tail14
theorem First21Slot1Horner13 : horner PinnedGamma First21Slot1Tail13 = (word 677489203 1323232348 1635482419 1799310796 1534707417 103643116 1073169516 418401176) := by
  rw [First21Slot1Tail13]
  exact horner_step _ _ _ _ _ First21Slot1Horner14 First21Slot1Cell13
def First21Slot1Tail12 : List WideExact := (word 1920115582 0 0 0 0 0 0 0) :: First21Slot1Tail13
theorem First21Slot1Horner12 : horner PinnedGamma First21Slot1Tail12 = (word 689744287 880062936 1926883866 1055429515 1875926021 397004761 645919465 1007467007) := by
  rw [First21Slot1Tail12]
  exact horner_step _ _ _ _ _ First21Slot1Horner13 First21Slot1Cell12
def First21Slot1Tail11 : List WideExact := (word 251221085 0 0 0 0 0 0 0) :: First21Slot1Tail12
theorem First21Slot1Horner11 : horner PinnedGamma First21Slot1Tail11 = (word 262801977 1674074161 751354962 526609245 2117889733 336021467 428592082 781892931) := by
  rw [First21Slot1Tail11]
  exact horner_step _ _ _ _ _ First21Slot1Horner12 First21Slot1Cell11
def First21Slot1Tail10 : List WideExact := (word 1034265650 0 0 0 0 0 0 0) :: First21Slot1Tail11
theorem First21Slot1Horner10 : horner PinnedGamma First21Slot1Tail10 = (word 435805541 1878155474 1366685524 142239944 2001037909 574765457 662985959 621575145) := by
  rw [First21Slot1Tail10]
  exact horner_step _ _ _ _ _ First21Slot1Horner11 First21Slot1Cell10
def First21Slot1Tail9 : List WideExact := (word 330154661 0 0 0 0 0 0 0) :: First21Slot1Tail10
theorem First21Slot1Horner9 : horner PinnedGamma First21Slot1Tail9 = (word 1191276855 1546206913 2002044320 1074361040 146033288 874778222 135114094 1908326058) := by
  rw [First21Slot1Tail9]
  exact horner_step _ _ _ _ _ First21Slot1Horner10 First21Slot1Cell9
def First21Slot1Tail8 : List WideExact := (word 732551038 0 0 0 0 0 0 0) :: First21Slot1Tail9
theorem First21Slot1Horner8 : horner PinnedGamma First21Slot1Tail8 = (word 1890858159 217575589 1310647623 1192894739 252898639 1789638310 879512392 1266489930) := by
  rw [First21Slot1Tail8]
  exact horner_step _ _ _ _ _ First21Slot1Horner9 First21Slot1Cell8
def First21Slot1Tail7 : List WideExact := (word 627227263 0 0 0 0 0 0 0) :: First21Slot1Tail8
theorem First21Slot1Horner7 : horner PinnedGamma First21Slot1Tail7 = (word 1828538936 88785578 30494788 1180792531 1120263634 156095730 780753112 973878988) := by
  rw [First21Slot1Tail7]
  exact horner_step _ _ _ _ _ First21Slot1Horner8 First21Slot1Cell7
def First21Slot1Tail6 : List WideExact := (word 1318713588 0 0 0 0 0 0 0) :: First21Slot1Tail7
theorem First21Slot1Horner6 : horner PinnedGamma First21Slot1Tail6 = (word 102185631 1006387676 347044510 1105150672 1671261580 1192620395 720809111 768079489) := by
  rw [First21Slot1Tail6]
  exact horner_step _ _ _ _ _ First21Slot1Horner7 First21Slot1Cell6
def First21Slot1Tail5 : List WideExact := (word 467593208 0 0 0 0 0 0 0) :: First21Slot1Tail6
theorem First21Slot1Horner5 : horner PinnedGamma First21Slot1Tail5 = (word 551796259 2013239171 5616635 2049751465 1634387596 464917014 1845128233 1915998360) := by
  rw [First21Slot1Tail5]
  exact horner_step _ _ _ _ _ First21Slot1Horner6 First21Slot1Cell5
def First21Slot1Tail4 : List WideExact := (word 1463879087 0 0 0 0 0 0 0) :: First21Slot1Tail5
theorem First21Slot1Horner4 : horner PinnedGamma First21Slot1Tail4 = (word 689099860 555940939 667146800 1677501308 615228752 1536494762 277182915 46955821) := by
  rw [First21Slot1Tail4]
  exact horner_step _ _ _ _ _ First21Slot1Horner5 First21Slot1Cell4
def First21Slot1Tail3 : List WideExact := (word 590863762 0 0 0 0 0 0 0) :: First21Slot1Tail4
theorem First21Slot1Horner3 : horner PinnedGamma First21Slot1Tail3 = (word 2064374823 297792366 1929943845 1285722327 822728476 1962194572 1709890042 1973716590) := by
  rw [First21Slot1Tail3]
  exact horner_step _ _ _ _ _ First21Slot1Horner4 First21Slot1Cell3
def First21Slot1Tail2 : List WideExact := (word 1833533072 0 0 0 0 0 0 0) :: First21Slot1Tail3
theorem First21Slot1Horner2 : horner PinnedGamma First21Slot1Tail2 = (word 1625615906 734789122 952731099 614669188 2131327003 2052883451 570262407 1650811140) := by
  rw [First21Slot1Tail2]
  exact horner_step _ _ _ _ _ First21Slot1Horner3 First21Slot1Cell2
def First21Slot1Tail1 : List WideExact := (word 1043310599 0 0 0 0 0 0 0) :: First21Slot1Tail2
theorem First21Slot1Horner1 : horner PinnedGamma First21Slot1Tail1 = (word 1311332248 592464366 1503528834 876638878 1010777221 333693172 1202281291 2135835271) := by
  rw [First21Slot1Tail1]
  exact horner_step _ _ _ _ _ First21Slot1Horner2 First21Slot1Cell1
def First21Slot1Tail0 : List WideExact := (word 1990371621 0 0 0 0 0 0 0) :: First21Slot1Tail1
theorem First21Slot1Horner0 : horner PinnedGamma First21Slot1Tail0 = (word 197181715 612880047 1900464390 976378021 867478913 243058154 6338705 1332517271) := by
  rw [First21Slot1Tail0]
  exact horner_step _ _ _ _ _ First21Slot1Horner1 First21Slot1Cell0
theorem First21Slot1Spine : List.ofFn First21Slot1 = First21Slot1Tail0 := by rfl
attribute [local irreducible] PinnedGamma word
theorem First21Slot1Actual : TwoFoldExtraction.batchedWord
    (LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
      (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2) PinnedGamma
    (AspisR1.childIndex (⟨187875,by omega⟩ : Fin 262144) 1) = (word 197181715 612880047 1900464390 976378021 867478913 243058154 6338705 1332517271) := by
  rw [first_batched_horner,First21Word1,First21Slot1Spine,First21Slot1Horner0]
#print axioms First21Slot1Actual
end AspisRefine.PinnedArithmetic
