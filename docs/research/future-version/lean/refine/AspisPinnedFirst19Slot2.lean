import AspisPinnedFirst19Inputs
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft OraclePortStoredDecisionDraftC4
open AspisRefine.Pinned AspisRefine.PinnedCertificates
attribute [local irreducible] proofBytes words
theorem First19Slot2Cell28 : (word 1502668324 1248574791 1748138084 200383463 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 0 0 0 0 0 0 0 0) = (word 1502668324 1248574791 1748138084 200383463 0 0 0 0) := by
  exact horner_zero_cell _ _
theorem First19Slot2Cell27 : (word 100750986 1546355159 1794916907 2067865389 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1502668324 1248574791 1748138084 200383463 0 0 0 0) = (word 232768048 1586996632 1394805621 2015188715 182303938 502874000 401482052 566884075) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (4444868891960742085) 232768048 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9550448516732788976) 1586996632 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3566286691937750465) 1394805621 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5198614490388821567) 2015188715 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2572238032610059016) 182303938 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7958809309521019330) 502874000 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3806476277230566720) 401482052 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4727482997280025968) 566884075 2147483647).mpr (by norm_num)
theorem First19Slot2Cell26 : (word 1890206571 2104374008 1976187615 246386569 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 232768048 1586996632 1394805621 2015188715 182303938 502874000 401482052 566884075) = (word 1292019008 894005424 1689667542 750268141 1033848775 819186581 575396669 1916077312) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-7275715188627360233) 1292019008 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16317458912697838546) 894005424 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1802205664710510375) 1689667542 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9340296131272860475) 750268141 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-5072583327841900773) 1033848775 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11513353162514006060) 819186581 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-922491648415986234) 575396669 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9690973784575214175) 1916077312 2147483647).mpr (by norm_num)
theorem First19Slot2Cell25 : (word 360637392 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1292019008 894005424 1689667542 750268141 1033848775 819186581 575396669 1916077312) = (word 325920610 1678731356 1803834691 1567074331 1737383440 1928683964 1421611774 2124612437) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-6324023479604344042) 325920610 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20334227442692261913) 1678731356 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1288494244452960227) 1803834691 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11301926036640801894) 1567074331 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2819573927157652182) 1737383440 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15911700745591845549) 1928683964 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2930450072231868765) 1421611774 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10838667489023206916) 2124612437 2147483647).mpr (by norm_num)
theorem First19Slot2Cell24 : (word 2090625984 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 325920610 1678731356 1803834691 1567074331 1737383440 1928683964 1421611774 2124612437) = (word 137455838 1701698088 1802591183 1462300024 1406938046 158509064 603183493 377428617) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-10922541955277996812) 137455838 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (30091158655856234342) 1701698088 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1330375405380682092) 1802591183 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17896149815204586132) 1462300024 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-5943635957066219885) 1406938046 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22589024262659111998) 158509064 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1960689573604904950) 603183493 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16306449669761191773) 377428617 2147483647).mpr (by norm_num)
theorem First19Slot2Cell23 : (word 826830377 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 137455838 1701698088 1802591183 1462300024 1406938046 158509064 603183493 377428617) = (word 111613662 1499295126 1786031748 1522197736 542922117 946782676 130260874 220885137) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-1332806019257647387) 111613662 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18711330950478130393) 1499295126 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2535770809097712201) 1786031748 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10370224843854840780) 1522197736 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1011152636823666316) 542922117 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12533469328031291884) 946782676 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3419027887252961290) 130260874 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9700303521289446206) 220885137 2147483647).mpr (by norm_num)
theorem First19Slot2Cell22 : (word 667480005 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 111613662 1499295126 1786031748 1522197736 542922117 946782676 130260874 220885137) = (word 734168997 2011041716 41526992 763488374 380569595 2013436739 1678204813 193107772) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-3992441406373066685) 734168997 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15037991605791011920) 2011041716 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-619829467712467444) 41526992 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9421328248429828148) 763488374 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3309678665829468568) 380569595 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10448562060638886806) 2013436739 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (708067931809922941) 1678204813 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9518547858363596169) 193107772 2147483647).mpr (by norm_num)
theorem First19Slot2Cell21 : (word 808931872 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 734168997 2011041716 41526992 763488374 380569595 2013436739 1678204813 193107772) = (word 481181284 119807127 2050736792 42105341 509221237 433386901 1398213771 1783903825) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-2898314341203836552) 481181284 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17182940073440049833) 119807127 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2212143806329783106) 2050736792 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12713392078372234369) 42105341 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-738895673702988580) 509221237 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15491248994626896845) 433386901 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-538543293306658537) 1398213771 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8787461232999107442) 1783903825 2147483647).mpr (by norm_num)
theorem First19Slot2Cell20 : (word 437597800 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 481181284 119807127 2050736792 42105341 509221237 433386901 1398213771 1783903825) = (word 1185687227 421850837 1622505471 119121868 1382626069 1090136938 1164546888 984212613) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-597294752429232241) 1185687227 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20817545864137891707) 421850837 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2346932749263274546) 1622505471 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8222755343074031348) 119121868 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (258107931373812606) 1382626069 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14489111874371769968) 1090136938 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5274385065588347068) 1164546888 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8431673296979968034) 984212613 2147483647).mpr (by norm_num)
theorem First19Slot2Cell19 : (word 1956624938 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1185687227 421850837 1622505471 119121868 1382626069 1090136938 1164546888 984212613) = (word 1170505338 267906978 1948737546 200478752 1369872168 466955171 1190539409 721565996) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (2189056137700200591) 1170505338 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19386905997952921354) 267906978 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4402786359600984654) 1948737546 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10619972476952616631) 200478752 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3534767423738252971) 1369872168 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14542031003296584531) 466955171 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5851253579696736334) 1190539409 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9028812054972639158) 721565996 2147483647).mpr (by norm_num)
theorem First19Slot2Cell18 : (word 1216603233 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1170505338 267906978 1948737546 200478752 1369872168 466955171 1190539409 721565996) = (word 319888895 1442401518 190211181 1322615419 446822015 1163167533 235787706 1425715968) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (5218006936040829611) 319888895 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19301431339613446614) 1442401518 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6300312556975684260) 190211181 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9225771840415495490) 1322615419 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5430576895603729578) 446822015 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13414031586664651226) 1163167533 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7261276412055870687) 235787706 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8211257246635668755) 1425715968 2147483647).mpr (by norm_num)
theorem First19Slot2Cell17 : (word 723380753 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 319888895 1442401518 190211181 1322615419 446822015 1163167533 235787706 1425715968) = (word 1607944561 1838128714 672411452 125096422 1982726950 1453087472 1256694804 1147163970) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-13151617992139790535) 1607944561 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12800941481615652191) 1838128714 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4653068828644066782) 672411452 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9555381124146774241) 125096422 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-8327241488529449168) 1982726950 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11284611036942327560) 1453087472 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3318613208389661096) 1256694804 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8693758710445733448) 1147163970 2147483647).mpr (by norm_num)
theorem First19Slot2Cell16 : (word 1460241527 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1607944561 1838128714 672411452 125096422 1982726950 1453087472 1256694804 1147163970) = (word 1164216072 842684812 722645399 1862524936 841116256 1444352791 852339192 361724630) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-1306950214163433568) 1164216072 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20662496351244417950) 842684812 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2974864618230448735) 722645399 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14515794333688329202) 1862524936 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1390927948584273709) 841116256 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18282213490257568375) 1444352791 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4204518227840779229) 852339192 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10231160070219413267) 361724630 2147483647).mpr (by norm_num)
theorem First19Slot2Cell15 : (word 1691687637 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1164216072 842684812 722645399 1862524936 841116256 1444352791 852339192 361724630) = (word 632035962 263184863 69958895 1253199282 443211277 697597675 1331818774 1253055019) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-5074950306194273456) 632035962 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17234226645260785206) 263184863 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (279713690019168434) 69958895 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11668718167379874557) 1253199282 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-552487833294567535) 443211277 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13134147594354213788) 697597675 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-27230106344526755) 1331818774 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10454593100197380120) 1253055019 2147483647).mpr (by norm_num)
theorem First19Slot2Cell14 : (word 1846830840 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 632035962 263184863 69958895 1253199282 443211277 697597675 1331818774 1253055019) = (word 717939977 1187418665 251664309 1474693715 1111938023 1763696777 215165370 1137983710) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-7319023979389276133) 717939977 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15611151073341516741) 1187418665 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1061939732013276972) 251664309 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8361216605280273898) 1474693715 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2268878338799948400) 1111938023 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11832999135730031741) 1763696777 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-615758983152900917) 215165370 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7579092845126455114) 1137983710 2147483647).mpr (by norm_num)
theorem First19Slot2Cell13 : (word 919913180 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 717939977 1187418665 251664309 1474693715 1111938023 1763696777 215165370 1137983710) = (word 717946786 1017722817 931017723 1478796428 47558245 1513476617 1107847941 1873425368) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-11636684497591296656) 717946786 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14218107093827157402) 1017722817 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2938041708039225672) 931017723 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11708249963554964972) 1478796428 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-5947574995337494965) 47558245 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12285551352393218637) 1513476617 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2263581074319990525) 1107847941 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10271625913545386277) 1873425368 2147483647).mpr (by norm_num)
theorem First19Slot2Cell12 : (word 980113307 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 717946786 1017722817 931017723 1478796428 47558245 1513476617 1107847941 1873425368) = (word 704480847 1815302304 208426340 902678779 519108617 1900612913 1534913048 1789617475) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-12100808642750910204) 704480847 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20842973379729364197) 1815302304 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3937256742232770128) 208426340 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12045094109576969836) 902678779 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-6695995040372957167) 519108617 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16625248903638781336) 1900612913 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1716107850694092776) 1534913048 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11616107101339909511) 1789617475 2147483647).mpr (by norm_num)
theorem First19Slot2Cell11 : (word 975476381 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 704480847 1815302304 208426340 902678779 519108617 1900612913 1534913048 1789617475) = (word 270748459 593924857 1532073637 436659303 994926654 201444532 945839698 1692193279) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-11153789374427579428) 270748459 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21220850912488545283) 593924857 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4260386249483652072) 1532073637 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14065577407178404898) 436659303 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-6138558871260727862) 994926654 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18700362745172704003) 201444532 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1586097694497684167) 945839698 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11200852824839289188) 1692193279 2147483647).mpr (by norm_num)
theorem First19Slot2Cell10 : (word 38716480 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 270748459 593924857 1532073637 436659303 994926654 201444532 945839698 1692193279) = (word 988088969 289155429 1592286815 1977411221 888702011 674091477 1285534944 1330854731) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-3695760664770838521) 988088969 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18413080545550097147) 289155429 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1563347635384098199) 1592286815 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8359181991728994077) 1977411221 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1963125026874631205) 888702011 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12996729879535976420) 674091477 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3690371372148722292) 1285534944 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8230963108388976797) 1330854731 2147483647).mpr (by norm_num)
theorem First19Slot2Cell9 : (word 1491341789 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 988088969 289155429 1592286815 1977411221 888702011 674091477 1285534944 1330854731) = (word 1250074486 252358313 896921252 2013308942 1492611427 1958929202 845381926 935228128) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-5789637789625321150) 1250074486 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (23605573653225995853) 252358313 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1755432567227340135) 896921252 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11687189868988738949) 2013308942 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-966040502736022828) 1492611427 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16031127422242840647) 1958929202 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2244734439812084989) 845381926 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12054612652633703984) 935228128 2147483647).mpr (by norm_num)
theorem First19Slot2Cell8 : (word 1434809102 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1250074486 252358313 896921252 2013308942 1492611427 1958929202 845381926 935228128) = (word 1012280158 1818316833 1350378419 1126963583 276688789 607779978 1537367381 1081461063) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-7723848820777850231) 1012280158 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20456976723331104826) 1818316833 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (661079142449800127) 1350378419 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13776848935904195394) 1126963583 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1071998094419234622) 276688789 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15097906271437515009) 607779978 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (519411199074875870) 1537367381 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12868346304581513139) 1081461063 2147483647).mpr (by norm_num)
theorem First19Slot2Cell7 : (word 461872345 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1012280158 1818316833 1350378419 1126963583 276688789 607779978 1537367381 1081461063) = (word 1570381834 1429479636 1792099622 752799268 1984423091 1645587945 1366518956 1043816798) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-3274773096074131045) 1570381834 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22491204955732607315) 1429479636 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (304578475029503010) 1792099622 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11902099306586656157) 752799268 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1487485791997190759) 1984423091 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17615281698359579430) 1645587945 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2023756710904579241) 1366518956 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10265650507255745502) 1043816798 2147483647).mpr (by norm_num)
theorem First19Slot2Cell6 : (word 1661271991 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1570381834 1429479636 1792099622 752799268 1984423091 1645587945 1366518956 1043816798) = (word 722868404 456485506 982635359 80581682 783064124 165512413 1163261391 1396563024) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-33883075716392535) 722868404 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (25935521207729943612) 456485506 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4276971341218586066) 982635359 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16112267863025846188) 80581682 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2514263609046184287) 783064124 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20250593258902414923) 165512413 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5744550376437479819) 1163261391 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13218371160659177275) 1396563024 2147483647).mpr (by norm_num)
theorem First19Slot2Cell5 : (word 297824549 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 722868404 456485506 982635359 80581682 783064124 165512413 1163261391 1396563024) = (word 326918656 311921110 1162984394 56864942 1790544884 325671798 1239378146 1869521393) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-1093282814111735845) 326918656 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15855596131674407033) 311921110 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2300907037467659845) 1162984394 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7234706857285517712) 56864942 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (481372774244102139) 1790544884 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11986876583244036599) 325671798 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3751501693137675022) 1239378146 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6272806600261740852) 1869521393 2147483647).mpr (by norm_num)
theorem First19Slot2Cell4 : (word 2029987398 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 326918656 311921110 1162984394 56864942 1790544884 325671798 1239378146 1869521393) = (word 488208443 983360745 1312683998 242780701 1031848164 217123904 1307127744 1691244007) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-2502428707284694135) 488208443 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19285249255305311451) 983360745 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3174018079682541213) 1312683998 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9260573939991589949) 242780701 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-89224197142037821) 1031848164 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13812517283308844458) 217123904 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5138756612836040684) 1307127744 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8123429175090865743) 1691244007 2147483647).mpr (by norm_num)
theorem First19Slot2Cell3 : (word 943216185 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 488208443 983360745 1312683998 242780701 1031848164 217123904 1307127744 1691244007) = (word 1618954779 242349627 537206765 1325097255 1427339660 1354560241 1879985567 84832509) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-2642525207082332298) 1618954779 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19860293532828178106) 242349627 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1845526450821390046) 537206765 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9418390830664757255) 1325097255 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1134743105110388932) 1427339660 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14884238381669028617) 1354560241 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4072713905330449967) 1879985567 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8242098748303003314) 84832509 2147483647).mpr (by norm_num)
theorem First19Slot2Cell2 : (word 1024506978 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1618954779 242349627 537206765 1325097255 1427339660 1354560241 1879985567 84832509) = (word 1738508856 2096596770 1103998786 433785273 2028646772 1672461915 1706398307 1102704327) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (2274091744750544239) 1738508856 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20357035561982236453) 2096596770 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4611537929059089569) 1103998786 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12325332575341135965) 433785273 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6284240958703696317) 2028646772 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15054457975334200016) 1672461915 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3734624194421160077) 1706398307 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9718244176083920792) 1102704327 2147483647).mpr (by norm_num)
theorem First19Slot2Cell1 : (word 121927031 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1738508856 2096596770 1103998786 433785273 2028646772 1672461915 1706398307 1102704327) = (word 136616605 1154800765 1339504854 684454281 1668331586 764278031 1119170810 705931554) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-337111690711667403) 136616605 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (25867377742672959093) 1154800765 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3562788211240736469) 1339504854 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17066178589946114946) 684454281 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2281043404796259962) 1668331586 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21828326684380782107) 764278031 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5120917839654609328) 1119170810 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12511574535860884383) 705931554 2147483647).mpr (by norm_num)
theorem First19Slot2Cell0 : (word 1220255078 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 136616605 1154800765 1339504854 684454281 1668331586 764278031 1119170810 705931554) = (word 615528848 323627333 784561603 1882641930 1948615378 1443796121 712849933 1585673928) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-375309628254521907) 615528848 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19050182759034812590) 323627333 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2638648829704321920) 784561603 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10823849550969225829) 1882641930 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (564170874723030523) 1948615378 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13496887476051078474) 1443796121 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4234971227295445571) 712849933 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9112369708238646998) 1585673928 2147483647).mpr (by norm_num)
def First19Slot2Tail29 : List WideExact := []
theorem First19Slot2Horner29 : horner PinnedGamma First19Slot2Tail29 = (word 0 0 0 0 0 0 0 0) := by rfl
def First19Slot2Tail28 : List WideExact := (word 1502668324 1248574791 1748138084 200383463 0 0 0 0) :: First19Slot2Tail29
theorem First19Slot2Horner28 : horner PinnedGamma First19Slot2Tail28 = (word 1502668324 1248574791 1748138084 200383463 0 0 0 0) := by
  rw [First19Slot2Tail28]
  exact horner_step _ _ _ _ _ First19Slot2Horner29 First19Slot2Cell28
def First19Slot2Tail27 : List WideExact := (word 100750986 1546355159 1794916907 2067865389 0 0 0 0) :: First19Slot2Tail28
theorem First19Slot2Horner27 : horner PinnedGamma First19Slot2Tail27 = (word 232768048 1586996632 1394805621 2015188715 182303938 502874000 401482052 566884075) := by
  rw [First19Slot2Tail27]
  exact horner_step _ _ _ _ _ First19Slot2Horner28 First19Slot2Cell27
def First19Slot2Tail26 : List WideExact := (word 1890206571 2104374008 1976187615 246386569 0 0 0 0) :: First19Slot2Tail27
theorem First19Slot2Horner26 : horner PinnedGamma First19Slot2Tail26 = (word 1292019008 894005424 1689667542 750268141 1033848775 819186581 575396669 1916077312) := by
  rw [First19Slot2Tail26]
  exact horner_step _ _ _ _ _ First19Slot2Horner27 First19Slot2Cell26
def First19Slot2Tail25 : List WideExact := (word 360637392 0 0 0 0 0 0 0) :: First19Slot2Tail26
theorem First19Slot2Horner25 : horner PinnedGamma First19Slot2Tail25 = (word 325920610 1678731356 1803834691 1567074331 1737383440 1928683964 1421611774 2124612437) := by
  rw [First19Slot2Tail25]
  exact horner_step _ _ _ _ _ First19Slot2Horner26 First19Slot2Cell25
def First19Slot2Tail24 : List WideExact := (word 2090625984 0 0 0 0 0 0 0) :: First19Slot2Tail25
theorem First19Slot2Horner24 : horner PinnedGamma First19Slot2Tail24 = (word 137455838 1701698088 1802591183 1462300024 1406938046 158509064 603183493 377428617) := by
  rw [First19Slot2Tail24]
  exact horner_step _ _ _ _ _ First19Slot2Horner25 First19Slot2Cell24
def First19Slot2Tail23 : List WideExact := (word 826830377 0 0 0 0 0 0 0) :: First19Slot2Tail24
theorem First19Slot2Horner23 : horner PinnedGamma First19Slot2Tail23 = (word 111613662 1499295126 1786031748 1522197736 542922117 946782676 130260874 220885137) := by
  rw [First19Slot2Tail23]
  exact horner_step _ _ _ _ _ First19Slot2Horner24 First19Slot2Cell23
def First19Slot2Tail22 : List WideExact := (word 667480005 0 0 0 0 0 0 0) :: First19Slot2Tail23
theorem First19Slot2Horner22 : horner PinnedGamma First19Slot2Tail22 = (word 734168997 2011041716 41526992 763488374 380569595 2013436739 1678204813 193107772) := by
  rw [First19Slot2Tail22]
  exact horner_step _ _ _ _ _ First19Slot2Horner23 First19Slot2Cell22
def First19Slot2Tail21 : List WideExact := (word 808931872 0 0 0 0 0 0 0) :: First19Slot2Tail22
theorem First19Slot2Horner21 : horner PinnedGamma First19Slot2Tail21 = (word 481181284 119807127 2050736792 42105341 509221237 433386901 1398213771 1783903825) := by
  rw [First19Slot2Tail21]
  exact horner_step _ _ _ _ _ First19Slot2Horner22 First19Slot2Cell21
def First19Slot2Tail20 : List WideExact := (word 437597800 0 0 0 0 0 0 0) :: First19Slot2Tail21
theorem First19Slot2Horner20 : horner PinnedGamma First19Slot2Tail20 = (word 1185687227 421850837 1622505471 119121868 1382626069 1090136938 1164546888 984212613) := by
  rw [First19Slot2Tail20]
  exact horner_step _ _ _ _ _ First19Slot2Horner21 First19Slot2Cell20
def First19Slot2Tail19 : List WideExact := (word 1956624938 0 0 0 0 0 0 0) :: First19Slot2Tail20
theorem First19Slot2Horner19 : horner PinnedGamma First19Slot2Tail19 = (word 1170505338 267906978 1948737546 200478752 1369872168 466955171 1190539409 721565996) := by
  rw [First19Slot2Tail19]
  exact horner_step _ _ _ _ _ First19Slot2Horner20 First19Slot2Cell19
def First19Slot2Tail18 : List WideExact := (word 1216603233 0 0 0 0 0 0 0) :: First19Slot2Tail19
theorem First19Slot2Horner18 : horner PinnedGamma First19Slot2Tail18 = (word 319888895 1442401518 190211181 1322615419 446822015 1163167533 235787706 1425715968) := by
  rw [First19Slot2Tail18]
  exact horner_step _ _ _ _ _ First19Slot2Horner19 First19Slot2Cell18
def First19Slot2Tail17 : List WideExact := (word 723380753 0 0 0 0 0 0 0) :: First19Slot2Tail18
theorem First19Slot2Horner17 : horner PinnedGamma First19Slot2Tail17 = (word 1607944561 1838128714 672411452 125096422 1982726950 1453087472 1256694804 1147163970) := by
  rw [First19Slot2Tail17]
  exact horner_step _ _ _ _ _ First19Slot2Horner18 First19Slot2Cell17
def First19Slot2Tail16 : List WideExact := (word 1460241527 0 0 0 0 0 0 0) :: First19Slot2Tail17
theorem First19Slot2Horner16 : horner PinnedGamma First19Slot2Tail16 = (word 1164216072 842684812 722645399 1862524936 841116256 1444352791 852339192 361724630) := by
  rw [First19Slot2Tail16]
  exact horner_step _ _ _ _ _ First19Slot2Horner17 First19Slot2Cell16
def First19Slot2Tail15 : List WideExact := (word 1691687637 0 0 0 0 0 0 0) :: First19Slot2Tail16
theorem First19Slot2Horner15 : horner PinnedGamma First19Slot2Tail15 = (word 632035962 263184863 69958895 1253199282 443211277 697597675 1331818774 1253055019) := by
  rw [First19Slot2Tail15]
  exact horner_step _ _ _ _ _ First19Slot2Horner16 First19Slot2Cell15
def First19Slot2Tail14 : List WideExact := (word 1846830840 0 0 0 0 0 0 0) :: First19Slot2Tail15
theorem First19Slot2Horner14 : horner PinnedGamma First19Slot2Tail14 = (word 717939977 1187418665 251664309 1474693715 1111938023 1763696777 215165370 1137983710) := by
  rw [First19Slot2Tail14]
  exact horner_step _ _ _ _ _ First19Slot2Horner15 First19Slot2Cell14
def First19Slot2Tail13 : List WideExact := (word 919913180 0 0 0 0 0 0 0) :: First19Slot2Tail14
theorem First19Slot2Horner13 : horner PinnedGamma First19Slot2Tail13 = (word 717946786 1017722817 931017723 1478796428 47558245 1513476617 1107847941 1873425368) := by
  rw [First19Slot2Tail13]
  exact horner_step _ _ _ _ _ First19Slot2Horner14 First19Slot2Cell13
def First19Slot2Tail12 : List WideExact := (word 980113307 0 0 0 0 0 0 0) :: First19Slot2Tail13
theorem First19Slot2Horner12 : horner PinnedGamma First19Slot2Tail12 = (word 704480847 1815302304 208426340 902678779 519108617 1900612913 1534913048 1789617475) := by
  rw [First19Slot2Tail12]
  exact horner_step _ _ _ _ _ First19Slot2Horner13 First19Slot2Cell12
def First19Slot2Tail11 : List WideExact := (word 975476381 0 0 0 0 0 0 0) :: First19Slot2Tail12
theorem First19Slot2Horner11 : horner PinnedGamma First19Slot2Tail11 = (word 270748459 593924857 1532073637 436659303 994926654 201444532 945839698 1692193279) := by
  rw [First19Slot2Tail11]
  exact horner_step _ _ _ _ _ First19Slot2Horner12 First19Slot2Cell11
def First19Slot2Tail10 : List WideExact := (word 38716480 0 0 0 0 0 0 0) :: First19Slot2Tail11
theorem First19Slot2Horner10 : horner PinnedGamma First19Slot2Tail10 = (word 988088969 289155429 1592286815 1977411221 888702011 674091477 1285534944 1330854731) := by
  rw [First19Slot2Tail10]
  exact horner_step _ _ _ _ _ First19Slot2Horner11 First19Slot2Cell10
def First19Slot2Tail9 : List WideExact := (word 1491341789 0 0 0 0 0 0 0) :: First19Slot2Tail10
theorem First19Slot2Horner9 : horner PinnedGamma First19Slot2Tail9 = (word 1250074486 252358313 896921252 2013308942 1492611427 1958929202 845381926 935228128) := by
  rw [First19Slot2Tail9]
  exact horner_step _ _ _ _ _ First19Slot2Horner10 First19Slot2Cell9
def First19Slot2Tail8 : List WideExact := (word 1434809102 0 0 0 0 0 0 0) :: First19Slot2Tail9
theorem First19Slot2Horner8 : horner PinnedGamma First19Slot2Tail8 = (word 1012280158 1818316833 1350378419 1126963583 276688789 607779978 1537367381 1081461063) := by
  rw [First19Slot2Tail8]
  exact horner_step _ _ _ _ _ First19Slot2Horner9 First19Slot2Cell8
def First19Slot2Tail7 : List WideExact := (word 461872345 0 0 0 0 0 0 0) :: First19Slot2Tail8
theorem First19Slot2Horner7 : horner PinnedGamma First19Slot2Tail7 = (word 1570381834 1429479636 1792099622 752799268 1984423091 1645587945 1366518956 1043816798) := by
  rw [First19Slot2Tail7]
  exact horner_step _ _ _ _ _ First19Slot2Horner8 First19Slot2Cell7
def First19Slot2Tail6 : List WideExact := (word 1661271991 0 0 0 0 0 0 0) :: First19Slot2Tail7
theorem First19Slot2Horner6 : horner PinnedGamma First19Slot2Tail6 = (word 722868404 456485506 982635359 80581682 783064124 165512413 1163261391 1396563024) := by
  rw [First19Slot2Tail6]
  exact horner_step _ _ _ _ _ First19Slot2Horner7 First19Slot2Cell6
def First19Slot2Tail5 : List WideExact := (word 297824549 0 0 0 0 0 0 0) :: First19Slot2Tail6
theorem First19Slot2Horner5 : horner PinnedGamma First19Slot2Tail5 = (word 326918656 311921110 1162984394 56864942 1790544884 325671798 1239378146 1869521393) := by
  rw [First19Slot2Tail5]
  exact horner_step _ _ _ _ _ First19Slot2Horner6 First19Slot2Cell5
def First19Slot2Tail4 : List WideExact := (word 2029987398 0 0 0 0 0 0 0) :: First19Slot2Tail5
theorem First19Slot2Horner4 : horner PinnedGamma First19Slot2Tail4 = (word 488208443 983360745 1312683998 242780701 1031848164 217123904 1307127744 1691244007) := by
  rw [First19Slot2Tail4]
  exact horner_step _ _ _ _ _ First19Slot2Horner5 First19Slot2Cell4
def First19Slot2Tail3 : List WideExact := (word 943216185 0 0 0 0 0 0 0) :: First19Slot2Tail4
theorem First19Slot2Horner3 : horner PinnedGamma First19Slot2Tail3 = (word 1618954779 242349627 537206765 1325097255 1427339660 1354560241 1879985567 84832509) := by
  rw [First19Slot2Tail3]
  exact horner_step _ _ _ _ _ First19Slot2Horner4 First19Slot2Cell3
def First19Slot2Tail2 : List WideExact := (word 1024506978 0 0 0 0 0 0 0) :: First19Slot2Tail3
theorem First19Slot2Horner2 : horner PinnedGamma First19Slot2Tail2 = (word 1738508856 2096596770 1103998786 433785273 2028646772 1672461915 1706398307 1102704327) := by
  rw [First19Slot2Tail2]
  exact horner_step _ _ _ _ _ First19Slot2Horner3 First19Slot2Cell2
def First19Slot2Tail1 : List WideExact := (word 121927031 0 0 0 0 0 0 0) :: First19Slot2Tail2
theorem First19Slot2Horner1 : horner PinnedGamma First19Slot2Tail1 = (word 136616605 1154800765 1339504854 684454281 1668331586 764278031 1119170810 705931554) := by
  rw [First19Slot2Tail1]
  exact horner_step _ _ _ _ _ First19Slot2Horner2 First19Slot2Cell1
def First19Slot2Tail0 : List WideExact := (word 1220255078 0 0 0 0 0 0 0) :: First19Slot2Tail1
theorem First19Slot2Horner0 : horner PinnedGamma First19Slot2Tail0 = (word 615528848 323627333 784561603 1882641930 1948615378 1443796121 712849933 1585673928) := by
  rw [First19Slot2Tail0]
  exact horner_step _ _ _ _ _ First19Slot2Horner1 First19Slot2Cell0
theorem First19Slot2Spine : List.ofFn First19Slot2 = First19Slot2Tail0 := by rfl
attribute [local irreducible] PinnedGamma word
theorem First19Slot2Actual : TwoFoldExtraction.batchedWord
    (LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
      (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2) PinnedGamma
    (AspisR1.childIndex (⟨165038,by omega⟩ : Fin 262144) 2) = (word 615528848 323627333 784561603 1882641930 1948615378 1443796121 712849933 1585673928) := by
  rw [first_batched_horner,First19Word2,First19Slot2Spine,First19Slot2Horner0]
#print axioms First19Slot2Actual
end AspisRefine.PinnedArithmetic
