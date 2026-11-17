import AspisPinnedFirst18Inputs
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft OraclePortStoredDecisionDraftC4
open AspisRefine.Pinned AspisRefine.PinnedCertificates
attribute [local irreducible] proofBytes words
theorem First18Slot0Cell28 : (word 2010326521 111223004 1078555477 407648312 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 0 0 0 0 0 0 0 0) = (word 2010326521 111223004 1078555477 407648312 0 0 0 0) := by
  exact horner_zero_cell _ _
theorem First18Slot0Cell27 : (word 1412395122 1050403972 1746823744 1472949830 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 2010326521 111223004 1078555477 407648312 0 0 0 0) = (word 1414663244 98449166 1900495047 1784147852 1296630692 1767017482 703168955 1425719585) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (3820253904110191341) 1414663244 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6584248639917281419) 98449166 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4334788147443841810) 1900495047 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3508557916669354464) 1784147852 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4372729271587366766) 1296630692 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5536378204268803776) 1767017482 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2993588534571616232) 703168955 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3505392742311096544) 1425719585 2147483647).mpr (by norm_num)
theorem First18Slot0Cell26 : (word 520213756 1612723490 1431473500 773949076 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1414663244 98449166 1900495047 1784147852 1296630692 1767017482 703168955 1425719585) = (word 1805255804 1781063050 242250743 1620612570 1443356285 1840476847 2006657530 1392781905) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-6977631076939918980) 1805255804 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (23319607153850390327) 1781063050 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1608551370234462737) 242250743 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13784753843029804204) 1620612570 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1249197354197454018) 1443356285 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16678888264782107048) 1840476847 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2360113031462620514) 2006657530 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13987852003490299836) 1392781905 2147483647).mpr (by norm_num)
theorem First18Slot0Cell25 : (word 562136829 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1805255804 1781063050 242250743 1620612570 1443356285 1840476847 2006657530 1392781905) = (word 1913114804 1052333047 1509471950 413277405 707438533 703869971 1644480605 82042458) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-7730477004531160968) 1913114804 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (26813438149141750804) 1052333047 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (118804775455985198) 1509471950 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17723338626805675953) 413277405 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1145122147699311405) 707438533 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22535911381239393294) 703869971 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (745726984546554594) 1644480605 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13799009965368934767) 82042458 2147483647).mpr (by norm_num)
theorem First18Slot0Cell24 : (word 1289152905 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1913114804 1052333047 1509471950 413277405 707438533 703869971 1644480605 82042458) = (word 2024692677 626853318 557388209 43112485 1727436635 251486239 1699131378 2113654022) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (7196704657923551809) 2024692677 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19885166687392131652) 626853318 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5786251437354731427) 557388209 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10653505560644690537) 43112485 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7110520448040521217) 1727436635 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15498251829096197186) 251486239 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6091609224959439696) 1699131378 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8159417825308681845) 2113654022 2147483647).mpr (by norm_num)
theorem First18Slot0Cell23 : (word 478130882 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 2024692677 626853318 557388209 43112485 1727436635 251486239 1699131378 2113654022) = (word 1370318046 2101356284 1992982488 1773206095 358318589 1656774384 1249091329 549832411) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-1850123990211276594) 1370318046 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21865820420902102867) 2101356284 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4898281746918153536) 1992982488 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11535147027961140247) 1773206095 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2528208091819770434) 358318589 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18120214475260854478) 1656774384 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5406901533442917992) 1249091329 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8697998196902381644) 549832411 2147483647).mpr (by norm_num)
theorem First18Slot0Cell22 : (word 1772518356 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1370318046 2101356284 1992982488 1773206095 358318589 1656774384 1249091329 549832411) = (word 1037843031 1753188894 643903063 1892424356 1558420093 1612067954 754285019 676272721) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-3355506455825446648) 1037843031 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (25299237822501069973) 1753188894 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (72313149497236861) 643903063 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15408298832448032340) 1892424356 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1227153406528647799) 1558420093 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19717655155660805796) 1612067954 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1700757313457020499) 754285019 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13773895544143458372) 676272721 2147483647).mpr (by norm_num)
theorem First18Slot0Cell21 : (word 711162883 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1037843031 1753188894 643903063 1892424356 1558420093 1612067954 754285019 676272721) = (word 1048243540 1249745317 1571270689 88255216 45563853 2028753444 1780835378 1633284195) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-7745696318639085347) 1048243540 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19812876841506743450) 1249745317 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-297251906002630093) 1571270689 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14640975287603709957) 88255216 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2836262421554783464) 45563853 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15957391114571627721) 2028753444 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-120378886268863458) 1780835378 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12281931481063199017) 1633284195 2147483647).mpr (by norm_num)
theorem First18Slot0Cell20 : (word 12658529 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1048243540 1249745317 1571270689 88255216 45563853 2028753444 1780835378 1633284195) = (word 1268352301 1780973874 1312714737 1926306834 20089454 250632876 130915026 746283988) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-3399688468468219269) 1268352301 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (23764310612239182846) 1780973874 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1264867574712509271) 1312714737 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13264751357650624999) 1926306834 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1485683376576858944) 20089454 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19730617833744097764) 250632876 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2564876843016326917) 130915026 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11172162030052599673) 746283988 2147483647).mpr (by norm_num)
theorem First18Slot0Cell19 : (word 1553174336 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1268352301 1780973874 1312714737 1926306834 20089454 250632876 130915026 746283988) = (word 24428940 83850112 223021036 1256487169 586650681 1393596248 136273201 1783574705) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-7265013372643850267) 24428940 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15517068737773571041) 83850112 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-823423574535188818) 223021036 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9380863800825441574) 1256487169 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4459794976229796856) 586650681 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12301724880547583010) 1393596248 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-846349442169894436) 136273201 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9442468557359835760) 1783574705 2147483647).mpr (by norm_num)
theorem First18Slot0Cell18 : (word 1012797779 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 24428940 83850112 223021036 1256487169 586650681 1393596248 136273201 1783574705) = (word 1183720575 74779700 1024010923 1363302655 1790486269 539632567 1333042823 459196672) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-14423711795226818707) 1183720575 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11482990886917078387) 74779700 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4551580280143603975) 1024010923 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7884402397184543892) 1363302655 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-8153028011730180465) 1790486269 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8965320672122483816) 539632567 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3178144567796256301) 1333042823 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8398295024701624150) 459196672 2147483647).mpr (by norm_num)
theorem First18Slot0Cell17 : (word 1004787094 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1183720575 74779700 1024010923 1363302655 1790486269 539632567 1333042823 459196672) = (word 1730905056 198806288 221089579 74645099 756503901 1615850820 540400180 143679213) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1207804528471411773) 1730905056 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19421402990505635022) 198806288 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5543095050534354945) 221089579 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10505872345629607920) 74645099 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4692764672298269734) 756503901 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13040280466586806597) 1615850820 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4693362909486612685) 540400180 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9280486333832924318) 143679213 2147483647).mpr (by norm_num)
theorem First18Slot0Cell16 : (word 39317791 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1730905056 198806288 221089579 74645099 756503901 1615850820 540400180 143679213) = (word 622586505 1652090470 369255525 960759267 98424507 442574389 331874281 757429772) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1242702438001933304) 622586505 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8730961122798317729) 1652090470 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2239427274952297961) 369255525 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7720171083059226749) 960759267 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3777546131001885272) 98424507 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8640013243518167466) 442574389 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1899185643830999385) 331874281 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5426400327983731033) 757429772 2147483647).mpr (by norm_num)
theorem First18Slot0Cell15 : (word 1475644652 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 622586505 1652090470 369255525 960759267 98424507 442574389 331874281 757429772) = (word 606779109 228000004 47525588 2065556161 1165566702 1881100014 136164540 2042604863) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-6712346448924979721) 606779109 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10618059367550887816) 228000004 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2192601039277880093) 47525588 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7290149490433344020) 2065556161 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4580642987945717762) 1165566702 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9570388080930430059) 1881100014 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1466491480463785677) 136164540 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6180231518170283418) 2042604863 2147483647).mpr (by norm_num)
theorem First18Slot0Cell14 : (word 1791991090 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 606779109 228000004 47525588 2065556161 1165566702 1881100014 136164540 2042604863) = (word 208247851 1190133346 2121587698 1219418574 1858866552 282329483 236278614 730203954) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-18513179533842994795) 208247851 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15582675717210401885) 1190133346 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4662272022982931620) 2121587698 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11784087476411031436) 1219418574 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-9198721325762550247) 1858866552 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12484100003319718890) 282329483 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4158523235169638134) 236278614 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11836776509039488037) 730203954 2147483647).mpr (by norm_num)
theorem First18Slot0Cell13 : (word 921411137 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 208247851 1190133346 2121587698 1219418574 1858866552 282329483 236278614 730203954) = (word 702031680 484562407 1310538526 817873274 695309758 1595899805 1931473190 1878748742) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-1699987458440607123) 702031680 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18457975645596157895) 484562407 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3555438832829485454) 1310538526 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10251440025769534641) 817873274 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-922380236844466785) 695309758 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11992008005278705694) 1595899805 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4552188864932262359) 1931473190 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10146398022458470344) 1878748742 2147483647).mpr (by norm_num)
theorem First18Slot0Cell12 : (word 528473837 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 702031680 484562407 1310538526 817873274 695309758 1595899805 1931473190 1878748742) = (word 401077912 126455693 1250573617 1382435643 2055998210 1926218985 1488872279 36360181) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-5890978608928136636) 401077912 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (25257096336225016046) 126455693 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-361235262462691249) 1250573617 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13097971656752339858) 1382435643 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1680563450319656417) 2055998210 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18996942633823788940) 1926218985 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2441842075251510907) 1488872279 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11898417831704492030) 36360181 2147483647).mpr (by norm_num)
theorem First18Slot0Cell11 : (word 111769443 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 401077912 126455693 1250573617 1382435643 2055998210 1926218985 1488872279 36360181) = (word 1988879008 721754910 175745025 1975373588 1082251927 281910876 928570588 1530396209) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1140275548239805821) 1988879008 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21217694367205839329) 721754910 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3737170182930396938) 175745025 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13180369539728778891) 1975373588 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4215911002480181542) 1082251927 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13997395612980225037) 281910876 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4280017982656971136) 928570588 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11424459780612182759) 1530396209 2147483647).mpr (by norm_num)
theorem First18Slot0Cell10 : (word 283499657 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1988879008 721754910 175745025 1975373588 1082251927 281910876 928570588 1530396209) = (word 1753280534 764524103 356018069 538750253 215958823 687289194 1658481043 224040903) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-9226127456336575443) 1753280534 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18727299799203724895) 764524103 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1368572628301519993) 356018069 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11208653244500961200) 538750253 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1949854931523612003) 215958823 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15025452711592914979) 687289194 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-108645381488876960) 1658481043 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10109784513396621534) 224040903 2147483647).mpr (by norm_num)
theorem First18Slot0Cell9 : (word 1458553612 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1753280534 764524103 356018069 538750253 215958823 687289194 1658481043 224040903) = (word 540591326 973859402 1815697087 476063295 469077493 1928297871 64027728 490304848) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (2890634618581390112) 540591326 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15262599683205013295) 973859402 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2886662850998853020) 1815697087 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8583615355851760861) 476063295 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4737563287568721033) 469077493 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12843301073384265982) 1928297871 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2650654400736850955) 64027728 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6066617852743879608) 490304848 2147483647).mpr (by norm_num)
theorem First18Slot0Cell8 : (word 1518786401 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 540591326 973859402 1815697087 476063295 469077493 1928297871 64027728 490304848) = (word 350596263 2033128435 552890958 1066952617 1426791613 1326003352 305610968 860813421) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-2488613805534718260) 350596263 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13521548571104686687) 2033128435 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-686157619932437569) 552890958 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9593074726575899233) 1066952617 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1909566384748403261) 1426791613 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10732166481315402619) 1326003352 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1610559746396621243) 305610968 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9086919870223254903) 860813421 2147483647).mpr (by norm_num)
theorem First18Slot0Cell7 : (word 970870128 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 350596263 2033128435 552890958 1066952617 1426791613 1326003352 305610968 860813421) = (word 1793740347 1157706442 751685269 1136583153 2062915914 1035617356 2031154678 271627288) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-8049061067733445880) 1793740347 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14985536900940598771) 1157706442 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1674678468110377735) 751685269 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11916321498459034470) 1136583153 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-5064723341243801757) 2062915914 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12849028454327807407) 1035617356 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-379964840957131268) 2031154678 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9622815767973755948) 271627288 2147483647).mpr (by norm_num)
theorem First18Slot0Cell6 : (word 1387655740 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1793740347 1157706442 751685269 1136583153 2062915914 1035617356 2031154678 271627288) = (word 439051109 1949502212 1970874647 1897935949 23631513 652740884 1429917209 893610887) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (3471129592491902834) 439051109 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (24039892247467349437) 1949502212 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6168764414985073660) 1970874647 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14683095043675687423) 1897935949 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6600661846619066531) 23631513 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18434470485912665751) 652740884 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5565827759579543649) 1429917209 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10859431955999130589) 893610887 2147483647).mpr (by norm_num)
theorem First18Slot0Cell5 : (word 2022441889 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 439051109 1949502212 1970874647 1897935949 23631513 652740884 1429917209 893610887) = (word 742931770 174750575 1704959441 1097637390 572392920 1954055011 56107115 1568192267) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-5014872999359607276) 742931770 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (24755367375203796090) 174750575 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-951346287687018845) 1704959441 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12523730975174305820) 1097637390 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3489177460661674323) 572392920 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17809064545594605486) 1954055011 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1171840985380008469) 56107115 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12142721950945475706) 1568192267 2147483647).mpr (by norm_num)
theorem First18Slot0Cell4 : (word 132681821 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 742931770 174750575 1704959441 1097637390 572392920 1954055011 56107115 1568192267) = (word 2127122286 1220285092 1115062483 776000262 1079772569 2007181798 846667566 951028342) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-9470846937811404374) 2127122286 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16569372516629846425) 1220285092 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1906089516693842570) 1115062483 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10521581006672658088) 776000262 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-5009035855002379073) 1079772569 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12504400990445899006) 2007181798 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (130567275019723441) 846667566 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11314623237098589870) 951028342 2147483647).mpr (by norm_num)
theorem First18Slot0Cell3 : (word 854341288 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 2127122286 1220285092 1115062483 776000262 1079772569 2007181798 846667566 951028342) = (word 1821495031 1315507063 1457335823 1701861734 373747305 1231873418 1046790054 747391100) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-3112164644082216581) 1821495031 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19798253586037997048) 1315507063 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1633008862989251646) 1457335823 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14116224045026544495) 1701861734 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (791285878911697352) 373747305 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17309954964096435423) 1231873418 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2369090530054461716) 1046790054 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11499255688213899323) 747391100 2147483647).mpr (by norm_num)
theorem First18Slot0Cell2 : (word 255301997 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1821495031 1315507063 1457335823 1701861734 373747305 1231873418 1046790054 747391100) = (word 1123961833 68976078 699715896 1367431124 2099021611 368330820 1761168450 1539271130) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-3903753024306667187) 1123961833 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21626719387749279843) 68976078 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1019249527588822305) 699715896 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12995822377262413984) 1367431124 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-278314331671227906) 2099021611 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17056943542364498097) 368330820 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1361890369266809884) 1761168450 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11837470202901111035) 1539271130 2147483647).mpr (by norm_num)
theorem First18Slot0Cell1 : (word 230863887 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1123961833 68976078 699715896 1367431124 2099021611 368330820 1761168450 1539271130) = (word 144063830 691865188 1592451796 948256906 2075865326 1754208455 1785345527 407224469) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-3557467892036169283) 144063830 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (23534582463533007425) 691865188 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4569260008819677002) 1592451796 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12089215651503813981) 948256906 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2086548688923090682) 2075865326 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16478411391266517263) 1754208455 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4307218103728444896) 1785345527 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10612576210619129063) 407224469 2147483647).mpr (by norm_num)
theorem First18Slot0Cell0 : (word 1582503706 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 144063830 691865188 1592451796 948256906 2075865326 1754208455 1785345527 407224469) = (word 934846549 1018231379 988339825 484284810 415464891 860746438 380150733 1394211410) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1749811350578100231) 934846549 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (24269481877162946545) 1018231379 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3648100604391689753) 988339825 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14103452692272286343) 484284810 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3451543444243532999) 415464891 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16559220598714244086) 860746438 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5496635749524091293) 380150733 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11868179165221060140) 1394211410 2147483647).mpr (by norm_num)
def First18Slot0Tail29 : List WideExact := []
theorem First18Slot0Horner29 : horner PinnedGamma First18Slot0Tail29 = (word 0 0 0 0 0 0 0 0) := by rfl
def First18Slot0Tail28 : List WideExact := (word 2010326521 111223004 1078555477 407648312 0 0 0 0) :: First18Slot0Tail29
theorem First18Slot0Horner28 : horner PinnedGamma First18Slot0Tail28 = (word 2010326521 111223004 1078555477 407648312 0 0 0 0) := by
  rw [First18Slot0Tail28]
  exact horner_step _ _ _ _ _ First18Slot0Horner29 First18Slot0Cell28
def First18Slot0Tail27 : List WideExact := (word 1412395122 1050403972 1746823744 1472949830 0 0 0 0) :: First18Slot0Tail28
theorem First18Slot0Horner27 : horner PinnedGamma First18Slot0Tail27 = (word 1414663244 98449166 1900495047 1784147852 1296630692 1767017482 703168955 1425719585) := by
  rw [First18Slot0Tail27]
  exact horner_step _ _ _ _ _ First18Slot0Horner28 First18Slot0Cell27
def First18Slot0Tail26 : List WideExact := (word 520213756 1612723490 1431473500 773949076 0 0 0 0) :: First18Slot0Tail27
theorem First18Slot0Horner26 : horner PinnedGamma First18Slot0Tail26 = (word 1805255804 1781063050 242250743 1620612570 1443356285 1840476847 2006657530 1392781905) := by
  rw [First18Slot0Tail26]
  exact horner_step _ _ _ _ _ First18Slot0Horner27 First18Slot0Cell26
def First18Slot0Tail25 : List WideExact := (word 562136829 0 0 0 0 0 0 0) :: First18Slot0Tail26
theorem First18Slot0Horner25 : horner PinnedGamma First18Slot0Tail25 = (word 1913114804 1052333047 1509471950 413277405 707438533 703869971 1644480605 82042458) := by
  rw [First18Slot0Tail25]
  exact horner_step _ _ _ _ _ First18Slot0Horner26 First18Slot0Cell25
def First18Slot0Tail24 : List WideExact := (word 1289152905 0 0 0 0 0 0 0) :: First18Slot0Tail25
theorem First18Slot0Horner24 : horner PinnedGamma First18Slot0Tail24 = (word 2024692677 626853318 557388209 43112485 1727436635 251486239 1699131378 2113654022) := by
  rw [First18Slot0Tail24]
  exact horner_step _ _ _ _ _ First18Slot0Horner25 First18Slot0Cell24
def First18Slot0Tail23 : List WideExact := (word 478130882 0 0 0 0 0 0 0) :: First18Slot0Tail24
theorem First18Slot0Horner23 : horner PinnedGamma First18Slot0Tail23 = (word 1370318046 2101356284 1992982488 1773206095 358318589 1656774384 1249091329 549832411) := by
  rw [First18Slot0Tail23]
  exact horner_step _ _ _ _ _ First18Slot0Horner24 First18Slot0Cell23
def First18Slot0Tail22 : List WideExact := (word 1772518356 0 0 0 0 0 0 0) :: First18Slot0Tail23
theorem First18Slot0Horner22 : horner PinnedGamma First18Slot0Tail22 = (word 1037843031 1753188894 643903063 1892424356 1558420093 1612067954 754285019 676272721) := by
  rw [First18Slot0Tail22]
  exact horner_step _ _ _ _ _ First18Slot0Horner23 First18Slot0Cell22
def First18Slot0Tail21 : List WideExact := (word 711162883 0 0 0 0 0 0 0) :: First18Slot0Tail22
theorem First18Slot0Horner21 : horner PinnedGamma First18Slot0Tail21 = (word 1048243540 1249745317 1571270689 88255216 45563853 2028753444 1780835378 1633284195) := by
  rw [First18Slot0Tail21]
  exact horner_step _ _ _ _ _ First18Slot0Horner22 First18Slot0Cell21
def First18Slot0Tail20 : List WideExact := (word 12658529 0 0 0 0 0 0 0) :: First18Slot0Tail21
theorem First18Slot0Horner20 : horner PinnedGamma First18Slot0Tail20 = (word 1268352301 1780973874 1312714737 1926306834 20089454 250632876 130915026 746283988) := by
  rw [First18Slot0Tail20]
  exact horner_step _ _ _ _ _ First18Slot0Horner21 First18Slot0Cell20
def First18Slot0Tail19 : List WideExact := (word 1553174336 0 0 0 0 0 0 0) :: First18Slot0Tail20
theorem First18Slot0Horner19 : horner PinnedGamma First18Slot0Tail19 = (word 24428940 83850112 223021036 1256487169 586650681 1393596248 136273201 1783574705) := by
  rw [First18Slot0Tail19]
  exact horner_step _ _ _ _ _ First18Slot0Horner20 First18Slot0Cell19
def First18Slot0Tail18 : List WideExact := (word 1012797779 0 0 0 0 0 0 0) :: First18Slot0Tail19
theorem First18Slot0Horner18 : horner PinnedGamma First18Slot0Tail18 = (word 1183720575 74779700 1024010923 1363302655 1790486269 539632567 1333042823 459196672) := by
  rw [First18Slot0Tail18]
  exact horner_step _ _ _ _ _ First18Slot0Horner19 First18Slot0Cell18
def First18Slot0Tail17 : List WideExact := (word 1004787094 0 0 0 0 0 0 0) :: First18Slot0Tail18
theorem First18Slot0Horner17 : horner PinnedGamma First18Slot0Tail17 = (word 1730905056 198806288 221089579 74645099 756503901 1615850820 540400180 143679213) := by
  rw [First18Slot0Tail17]
  exact horner_step _ _ _ _ _ First18Slot0Horner18 First18Slot0Cell17
def First18Slot0Tail16 : List WideExact := (word 39317791 0 0 0 0 0 0 0) :: First18Slot0Tail17
theorem First18Slot0Horner16 : horner PinnedGamma First18Slot0Tail16 = (word 622586505 1652090470 369255525 960759267 98424507 442574389 331874281 757429772) := by
  rw [First18Slot0Tail16]
  exact horner_step _ _ _ _ _ First18Slot0Horner17 First18Slot0Cell16
def First18Slot0Tail15 : List WideExact := (word 1475644652 0 0 0 0 0 0 0) :: First18Slot0Tail16
theorem First18Slot0Horner15 : horner PinnedGamma First18Slot0Tail15 = (word 606779109 228000004 47525588 2065556161 1165566702 1881100014 136164540 2042604863) := by
  rw [First18Slot0Tail15]
  exact horner_step _ _ _ _ _ First18Slot0Horner16 First18Slot0Cell15
def First18Slot0Tail14 : List WideExact := (word 1791991090 0 0 0 0 0 0 0) :: First18Slot0Tail15
theorem First18Slot0Horner14 : horner PinnedGamma First18Slot0Tail14 = (word 208247851 1190133346 2121587698 1219418574 1858866552 282329483 236278614 730203954) := by
  rw [First18Slot0Tail14]
  exact horner_step _ _ _ _ _ First18Slot0Horner15 First18Slot0Cell14
def First18Slot0Tail13 : List WideExact := (word 921411137 0 0 0 0 0 0 0) :: First18Slot0Tail14
theorem First18Slot0Horner13 : horner PinnedGamma First18Slot0Tail13 = (word 702031680 484562407 1310538526 817873274 695309758 1595899805 1931473190 1878748742) := by
  rw [First18Slot0Tail13]
  exact horner_step _ _ _ _ _ First18Slot0Horner14 First18Slot0Cell13
def First18Slot0Tail12 : List WideExact := (word 528473837 0 0 0 0 0 0 0) :: First18Slot0Tail13
theorem First18Slot0Horner12 : horner PinnedGamma First18Slot0Tail12 = (word 401077912 126455693 1250573617 1382435643 2055998210 1926218985 1488872279 36360181) := by
  rw [First18Slot0Tail12]
  exact horner_step _ _ _ _ _ First18Slot0Horner13 First18Slot0Cell12
def First18Slot0Tail11 : List WideExact := (word 111769443 0 0 0 0 0 0 0) :: First18Slot0Tail12
theorem First18Slot0Horner11 : horner PinnedGamma First18Slot0Tail11 = (word 1988879008 721754910 175745025 1975373588 1082251927 281910876 928570588 1530396209) := by
  rw [First18Slot0Tail11]
  exact horner_step _ _ _ _ _ First18Slot0Horner12 First18Slot0Cell11
def First18Slot0Tail10 : List WideExact := (word 283499657 0 0 0 0 0 0 0) :: First18Slot0Tail11
theorem First18Slot0Horner10 : horner PinnedGamma First18Slot0Tail10 = (word 1753280534 764524103 356018069 538750253 215958823 687289194 1658481043 224040903) := by
  rw [First18Slot0Tail10]
  exact horner_step _ _ _ _ _ First18Slot0Horner11 First18Slot0Cell10
def First18Slot0Tail9 : List WideExact := (word 1458553612 0 0 0 0 0 0 0) :: First18Slot0Tail10
theorem First18Slot0Horner9 : horner PinnedGamma First18Slot0Tail9 = (word 540591326 973859402 1815697087 476063295 469077493 1928297871 64027728 490304848) := by
  rw [First18Slot0Tail9]
  exact horner_step _ _ _ _ _ First18Slot0Horner10 First18Slot0Cell9
def First18Slot0Tail8 : List WideExact := (word 1518786401 0 0 0 0 0 0 0) :: First18Slot0Tail9
theorem First18Slot0Horner8 : horner PinnedGamma First18Slot0Tail8 = (word 350596263 2033128435 552890958 1066952617 1426791613 1326003352 305610968 860813421) := by
  rw [First18Slot0Tail8]
  exact horner_step _ _ _ _ _ First18Slot0Horner9 First18Slot0Cell8
def First18Slot0Tail7 : List WideExact := (word 970870128 0 0 0 0 0 0 0) :: First18Slot0Tail8
theorem First18Slot0Horner7 : horner PinnedGamma First18Slot0Tail7 = (word 1793740347 1157706442 751685269 1136583153 2062915914 1035617356 2031154678 271627288) := by
  rw [First18Slot0Tail7]
  exact horner_step _ _ _ _ _ First18Slot0Horner8 First18Slot0Cell7
def First18Slot0Tail6 : List WideExact := (word 1387655740 0 0 0 0 0 0 0) :: First18Slot0Tail7
theorem First18Slot0Horner6 : horner PinnedGamma First18Slot0Tail6 = (word 439051109 1949502212 1970874647 1897935949 23631513 652740884 1429917209 893610887) := by
  rw [First18Slot0Tail6]
  exact horner_step _ _ _ _ _ First18Slot0Horner7 First18Slot0Cell6
def First18Slot0Tail5 : List WideExact := (word 2022441889 0 0 0 0 0 0 0) :: First18Slot0Tail6
theorem First18Slot0Horner5 : horner PinnedGamma First18Slot0Tail5 = (word 742931770 174750575 1704959441 1097637390 572392920 1954055011 56107115 1568192267) := by
  rw [First18Slot0Tail5]
  exact horner_step _ _ _ _ _ First18Slot0Horner6 First18Slot0Cell5
def First18Slot0Tail4 : List WideExact := (word 132681821 0 0 0 0 0 0 0) :: First18Slot0Tail5
theorem First18Slot0Horner4 : horner PinnedGamma First18Slot0Tail4 = (word 2127122286 1220285092 1115062483 776000262 1079772569 2007181798 846667566 951028342) := by
  rw [First18Slot0Tail4]
  exact horner_step _ _ _ _ _ First18Slot0Horner5 First18Slot0Cell4
def First18Slot0Tail3 : List WideExact := (word 854341288 0 0 0 0 0 0 0) :: First18Slot0Tail4
theorem First18Slot0Horner3 : horner PinnedGamma First18Slot0Tail3 = (word 1821495031 1315507063 1457335823 1701861734 373747305 1231873418 1046790054 747391100) := by
  rw [First18Slot0Tail3]
  exact horner_step _ _ _ _ _ First18Slot0Horner4 First18Slot0Cell3
def First18Slot0Tail2 : List WideExact := (word 255301997 0 0 0 0 0 0 0) :: First18Slot0Tail3
theorem First18Slot0Horner2 : horner PinnedGamma First18Slot0Tail2 = (word 1123961833 68976078 699715896 1367431124 2099021611 368330820 1761168450 1539271130) := by
  rw [First18Slot0Tail2]
  exact horner_step _ _ _ _ _ First18Slot0Horner3 First18Slot0Cell2
def First18Slot0Tail1 : List WideExact := (word 230863887 0 0 0 0 0 0 0) :: First18Slot0Tail2
theorem First18Slot0Horner1 : horner PinnedGamma First18Slot0Tail1 = (word 144063830 691865188 1592451796 948256906 2075865326 1754208455 1785345527 407224469) := by
  rw [First18Slot0Tail1]
  exact horner_step _ _ _ _ _ First18Slot0Horner2 First18Slot0Cell1
def First18Slot0Tail0 : List WideExact := (word 1582503706 0 0 0 0 0 0 0) :: First18Slot0Tail1
theorem First18Slot0Horner0 : horner PinnedGamma First18Slot0Tail0 = (word 934846549 1018231379 988339825 484284810 415464891 860746438 380150733 1394211410) := by
  rw [First18Slot0Tail0]
  exact horner_step _ _ _ _ _ First18Slot0Horner1 First18Slot0Cell0
theorem First18Slot0Spine : List.ofFn First18Slot0 = First18Slot0Tail0 := by rfl
attribute [local irreducible] PinnedGamma word
theorem First18Slot0Actual : TwoFoldExtraction.batchedWord
    (LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
      (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2) PinnedGamma
    (AspisR1.childIndex (⟨121402,by omega⟩ : Fin 262144) 0) = (word 934846549 1018231379 988339825 484284810 415464891 860746438 380150733 1394211410) := by
  rw [first_batched_horner,First18Word0,First18Slot0Spine,First18Slot0Horner0]
#print axioms First18Slot0Actual
end AspisRefine.PinnedArithmetic
