import AspisPinnedFirst05Inputs
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft OraclePortStoredDecisionDraftC4
open AspisRefine.Pinned AspisRefine.PinnedCertificates
attribute [local irreducible] proofBytes words
theorem First05Slot2Cell28 : (word 1107803906 251096270 1502632877 1506910259 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 0 0 0 0 0 0 0 0) = (word 1107803906 251096270 1502632877 1506910259 0 0 0 0) := by
  exact horner_zero_cell _ _
theorem First05Slot2Cell27 : (word 943808894 1017880814 1382139927 1907039775 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1107803906 251096270 1502632877 1506910259 0 0 0 0) = (word 851891864 1922217139 918336587 2000968132 156462521 386940567 293153285 419911630) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-354433634542994017) 851891864 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10073433593398077371) 1922217139 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2368681582467626392) 918336587 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4796239263960466782) 2000968132 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (939476685722487702) 156462521 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6217750224786192592) 386940567 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1425414340678843504) 293153285 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6116278901636632906) 419911630 2147483647).mpr (by norm_num)
theorem First05Slot2Cell26 : (word 605280762 2108449078 1397235234 683576180 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 851891864 1922217139 918336587 2000968132 156462521 386940567 293153285 419911630) = (word 943941751 1516307470 1180195588 1025313382 1778463008 815315274 341276369 296881918) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-7138552511486107687) 943941751 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14534044669429050061) 1516307470 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1481010549785128572) 1180195588 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9423451186600567946) 1025313382 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4467631512233074813) 1778463008 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11469225695721486662) 815315274 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1535652737298534688) 341276369 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8932352863708241863) 296881918 2147483647).mpr (by norm_num)
theorem First05Slot2Cell25 : (word 1225283035 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 943941751 1516307470 1180195588 1025313382 1778463008 815315274 341276369 296881918) = (word 712898597 2141286220 1560658972 920755792 1232739246 241447744 927698398 431371103) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-961781946806970543) 712898597 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15667304754449910261) 2141286220 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3146676440543480066) 1560658972 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11082221279037207355) 920755792 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (624001576593805165) 1232739246 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12082597967337893266) 241447744 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3214171120791289512) 927698398 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9141386261309472415) 431371103 2147483647).mpr (by norm_num)
theorem First05Slot2Cell24 : (word 303987054 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 712898597 2141286220 1560658972 920755792 1232739246 241447744 927698398 431371103) = (word 818450198 152105722 523717124 975768193 684675779 157575447 960327478 684406692) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (623580319344869656) 818450198 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19307382378433724161) 152105722 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2962166134909949236) 523717124 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11143024845458052705) 975768193 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (390531551990410754) 684675779 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14608169818527833849) 157575447 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4030969319836593339) 960327478 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9123086063052769986) 684406692 2147483647).mpr (by norm_num)
theorem First05Slot2Cell23 : (word 162046065 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 818450198 152105722 523717124 975768193 684675779 157575447 960327478 684406692) = (word 747577951 1922722696 747965029 1858179016 2005654207 1401930471 1781287607 2139819120) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-1808766975518494122) 747577951 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13017624735608644114) 1922722696 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2100262275499280274) 747965029 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6444768371918551655) 1858179016 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1087767812150840480) 2005654207 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9184023353942825404) 1401930471 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1798117662476461502) 1781287607 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5951581991556776924) 2139819120 2147483647).mpr (by norm_num)
theorem First05Slot2Cell22 : (word 1617586774 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 747577951 1922722696 747965029 1858179016 2005654207 1401930471 1781287607 2139819120) = (word 271195269 288625001 1580938688 1527837271 944228874 144072104 192901467 541612874) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-12091724327795885324) 271195269 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (29622174152508431486) 288625001 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-859952877750613267) 1580938688 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18117573491152902177) 1527837271 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-5380639021722531991) 944228874 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (23104459623990513256) 144072104 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (944994116708915986) 192901467 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15335173622040192245) 541612874 2147483647).mpr (by norm_num)
theorem First05Slot2Cell21 : (word 1276642855 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 271195269 288625001 1580938688 1527837271 944228874 144072104 192901467 541612874) = (word 1499832354 753234610 473728620 1073267696 137074667 1155984258 748017648 1277250340) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-3021024218654487762) 1499832354 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13786762770164521804) 753234610 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2074977435545562228) 473728620 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6820392127469123309) 1073267696 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1029851947722530381) 137074667 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8098539001568253664) 1155984258 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2143206693546848684) 748017648 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7944727927162051385) 1277250340 2147483647).mpr (by norm_num)
theorem First05Slot2Cell20 : (word 6577991 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1499832354 753234610 473728620 1073267696 137074667 1155984258 748017648 1277250340) = (word 925455843 1533888049 1739697555 2130701583 960544317 1365676296 660342691 1119270785) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-7627030448352615050) 925455843 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15014284678636133747) 1533888049 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1346604452612546353) 1739697555 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9589912467775127525) 2130701583 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2834686169790388647) 960544317 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13072055053136955238) 1365676296 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-842090850577321479) 660342691 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8593101674379546268) 1119270785 2147483647).mpr (by norm_num)
theorem First05Slot2Cell19 : (word 264186950 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 925455843 1533888049 1739697555 2130701583 960544317 1365676296 660342691 1119270785) = (word 1453803584 2016360940 1023127723 880861534 1420825390 453610397 7424359 1366693776) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-8677478992946627943) 1453803584 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (23191207844111173781) 2016360940 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-630958706242163745) 1023127723 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14305548371483547765) 880861534 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4378181119964287936) 1420825390 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17229540816806103917) 453610397 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (505351360115018914) 7424359 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13850415867554756571) 1366693776 2147483647).mpr (by norm_num)
theorem First05Slot2Cell18 : (word 496114706 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1453803584 2016360940 1023127723 880861534 1420825390 453610397 7424359 1366693776) = (word 1540801202 510291592 424339391 1936599634 1619419058 1211122824 1418140150 1230882326) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-6708687406439409150) 1540801202 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15951523637973748237) 510291592 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1181446778885519507) 424339391 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11270571549550964760) 1936599634 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3716389836581705361) 1619419058 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14067924878161978941) 1211122824 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1628683553859607510) 1418140150 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9466446420759191642) 1230882326 2147483647).mpr (by norm_num)
theorem First05Slot2Cell17 : (word 423564037 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1540801202 510291592 424339391 1936599634 1619419058 1211122824 1418140150 1230882326) = (word 935525941 1625776981 1248411328 559604921 274691484 388303626 1704505509 437144883) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-7121857140399090461) 935525941 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22406635660488125051) 1625776981 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1838511051954575009) 1248411328 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13851581082784595328) 559604921 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-83289472221887417) 274691484 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16992914732606234417) 388303626 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1194916540629011487) 1704505509 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12083087769898765459) 437144883 2147483647).mpr (by norm_num)
theorem First05Slot2Cell16 : (word 1913307674 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 935525941 1625776981 1248411328 559604921 274691484 388303626 1704505509 437144883) = (word 822368026 386101910 1085685329 387150247 1529848493 1226019841 924818479 1562612982) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (2622442039093675218) 822368026 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19466104578644669597) 386101910 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2259531356146978489) 1085685329 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9813312353003088502) 387150247 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2293199547226749184) 1529848493 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15111111840490892206) 1226019841 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3712196757046091166) 924818479 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7659937586156696488) 1562612982 2147483647).mpr (by norm_num)
theorem First05Slot2Cell15 : (word 1607576300 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 822368026 386101910 1085685329 387150247 1529848493 1226019841 924818479 1562612982) = (word 1267630491 869213711 488145427 1102420483 1196830617 992049298 365919344 1433800658) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4154019524991346916) 1267630491 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18405432066225516582) 869213711 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1771726912522789272) 488145427 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10840350440870397804) 1102420483 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-619943201586076233) 1196830617 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14148496812963420872) 992049298 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3372501636369116082) 365919344 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9501348435442199473) 1433800658 2147483647).mpr (by norm_num)
theorem First05Slot2Cell14 : (word 2073044670 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1267630491 869213711 488145427 1102420483 1196830617 992049298 365919344 1433800658) = (word 1658002919 1397766258 1722811109 1895216583 1420588337 20026314 1412568865 1688551137) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-8555792980788924753) 1658002919 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15079162102948582491) 1397766258 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-51689044897216327) 1722811109 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10472949398064590283) 1895216583 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3366659207752449377) 1420588337 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12729963002768244728) 20026314 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (145345255169415591) 1412568865 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9242921589351798386) 1688551137 2147483647).mpr (by norm_num)
theorem First05Slot2Cell13 : (word 616930564 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1658002919 1397766258 1722811109 1895216583 1420588337 20026314 1412568865 1688551137) = (word 1737923977 746778151 1213793131 1001462661 1518723939 1473257481 1889463042 1738064886) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-5144877346206831893) 1737923977 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (27742570523786222674) 746778151 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3747840207724151243) 1213793131 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14173503115433365384) 1001462661 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-699438085188898341) 1518723939 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20319027694967242740) 1473257481 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3968599450694734505) 1889463042 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13218073105302861066) 1738064886 2147483647).mpr (by norm_num)
theorem First05Slot2Cell12 : (word 491824525 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1737923977 746778151 1213793131 1001462661 1518723939 1473257481 1889463042 1738064886) = (word 488315486 1280126315 1282187473 472447855 1659029784 490934469 413118547 798021178) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-3897542100655747545) 488315486 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (27252953263644953650) 1280126315 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2872996616723153514) 1282187473 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15467504214293987624) 472447855 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1267841823207995969) 1659029784 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21237861894857620227) 490934469 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4120808694218724601) 413118547 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13102724497040236851) 798021178 2147483647).mpr (by norm_num)
theorem First05Slot2Cell11 : (word 206000125 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 488315486 1280126315 1282187473 472447855 1659029784 490934469 413118547 798021178) = (word 381730235 30938356 795795181 2019850932 66721844 1898436354 1644896632 373431119) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-1230525354315602352) 381730235 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15116740499161296424) 30938356 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2747402351549441833) 795795181 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9374857257615891632) 2019850932 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-390313736267665215) 66721844 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11379206139407349661) 1898436354 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3828734589992850898) 1644896632 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7902323434991696054) 373431119 2147483647).mpr (by norm_num)
theorem First05Slot2Cell10 : (word 1064672995 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 381730235 30938356 795795181 2019850932 66721844 1898436354 1644896632 373431119) = (word 983620957 919572063 855782819 489611171 1106287180 1100943981 165261023 991245145) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-5402141098983202103) 983620957 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19389915183687265306) 919572063 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1810044446859896497) 855782819 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10930346706047211211) 489611171 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-697967847429638549) 1106287180 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13265067616741955836) 1100943981 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-928623792675097674) 165261023 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10679827698150831597) 991245145 2147483647).mpr (by norm_num)
theorem First05Slot2Cell9 : (word 818354128 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 983620957 919572063 855782819 489611171 1106287180 1100943981 165261023 991245145) = (word 1715641230 1183715254 914488715 186875381 224040189 1050619926 1180624221 1593175132) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4487424263479907137) 1715641230 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12530250892378981915) 1183715254 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (634504680422346817) 914488715 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9072585703968400561) 186875381 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1815188289301494463) 224040189 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10700367610494615752) 1050619926 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1479998340023902225) 1180624221 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7781243633121680548) 1593175132 2147483647).mpr (by norm_num)
theorem First05Slot2Cell8 : (word 126050292 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1715641230 1183715254 914488715 186875381 224040189 1050619926 1180624221 1593175132) = (word 84498492 1937332982 1308129911 766963657 619662265 1933514391 598203118 1246113464) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-3857726405624454223) 84498492 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18299861161321760105) 1937332982 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (248744664227711631) 1308129911 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10591811255293155159) 766963657 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1033489647099007375) 619662265 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16290994424783346777) 1933514391 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1973436317121494830) 598203118 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8590077598772101782) 1246113464 2147483647).mpr (by norm_num)
theorem First05Slot2Cell7 : (word 921574209 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 84498492 1937332982 1308129911 766963657 619662265 1933514391 598203118 1246113464) = (word 1402048604 727186544 619029839 338352669 1003918406 617447437 996286629 1906092187) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-8563415847912060146) 1402048604 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18321935818828991825) 727186544 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3657955791787459549) 619029839 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12603217921240177217) 338352669 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-6488432140438623849) 1003918406 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15238417326913751141) 617447437 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-320156370156062287) 996286629 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11038812412801789387) 1906092187 2147483647).mpr (by norm_num)
theorem First05Slot2Cell6 : (word 202896732 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1402048604 727186544 619029839 338352669 1003918406 617447437 996286629 1906092187) = (word 2009907209 1352269457 1352390945 426482397 757057846 1786272444 444592650 2058595662) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-5714326059203724648) 2009907209 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17409999600196026820) 1352269457 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1191178787007234954) 1352390945 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9856529434941112386) 426482397 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1581362952806331477) 757057846 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14709583558565067290) 1786272444 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2259084135593947119) 444592650 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8240938303801018842) 2058595662 2147483647).mpr (by norm_num)
theorem First05Slot2Cell5 : (word 1742712456 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 2009907209 1352269457 1352390945 426482397 757057846 1786272444 444592650 2058595662) = (word 1235856916 1634675359 1466070843 999678997 1084434361 975513940 413837365 1022149951) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-8327985240172686594) 1235856916 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19859952569651935060) 1634675359 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-581902669551427066) 1466070843 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13453576767716227710) 999678997 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3892184042461017790) 1084434361 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18075767571745938340) 975513940 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1421744402915954228) 413837365 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11724287613639766606) 1022149951 2147483647).mpr (by norm_num)
theorem First05Slot2Cell4 : (word 2123908758 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1235856916 1634675359 1466070843 999678997 1084434361 975513940 413837365 1022149951) = (word 421457540 2134540844 885924541 221993463 2139720341 1946451173 1641400704 1213397698) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4423556771819933334) 421457540 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18258880207097257099) 2134540844 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1151510056296524326) 885924541 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11850041100554452675) 221993463 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2070692322588052997) 2139720341 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14813983925048233242) 1946451173 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2193016291289692187) 1641400704 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10445756782623418842) 1213397698 2147483647).mpr (by norm_num)
theorem First05Slot2Cell3 : (word 1603919705 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 421457540 2134540844 885924541 221993463 2139720341 1946451173 1641400704 1213397698) = (word 2026912651 835758518 687709002 641363218 764158006 648165836 354026085 1663659218) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-3043037770197610238) 2026912651 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (23934537480315833251) 835758518 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (802972584016880811) 687709002 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16186100002785412267) 641363218 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-972510004109493861) 764158006 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19791730934505374959) 648165836 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3772000806642406629) 354026085 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11819440492966002637) 1663659218 2147483647).mpr (by norm_num)
theorem First05Slot2Cell2 : (word 1025037882 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 2026912651 835758518 687709002 641363218 764158006 648165836 354026085 1663659218) = (word 908302122 2118989948 1384418484 1133849345 1570855647 553452969 1910993267 1792560371) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-6502476135977290148) 908302122 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14754983431222116855) 2118989948 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1158212260915508448) 1384418484 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9479058905653602123) 1133849345 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1931410648391165343) 1570855647 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13361623390111201866) 553452969 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1234428206273285536) 1910993267 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8274827330651430327) 1792560371 2147483647).mpr (by norm_num)
theorem First05Slot2Cell1 : (word 1458336142 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 908302122 2118989948 1384418484 1133849345 1570855647 553452969 1910993267 1792560371) = (word 418469359 202584049 1735724841 1101107262 579385027 99607004 909211818 1419917491) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4951352799932788681) 418469359 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (28745972168424604966) 202584049 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1855855968621062354) 1735724841 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15575088068986005523) 1101107262 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1893472627749116567) 579385027 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22146336123124757275) 99607004 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3948580869150154215) 909211818 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12902230397118995537) 1419917491 2147483647).mpr (by norm_num)
theorem First05Slot2Cell0 : (word 747997668 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 418469359 202584049 1735724841 1101107262 579385027 99607004 909211818 1419917491) = (word 88196212 89806259 1479904264 89732921 14951110 1026172750 107882706 1407611522) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-3916340421282428369) 88196212 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18615735873436226404) 89806259 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1587926573454108268) 1479904264 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7753158934972052805) 89732921 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1557132070925616765) 14951110 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12159924552841343331) 1026172750 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2950205002767642926) 107882706 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8737290811276018458) 1407611522 2147483647).mpr (by norm_num)
def First05Slot2Tail29 : List WideExact := []
theorem First05Slot2Horner29 : horner PinnedGamma First05Slot2Tail29 = (word 0 0 0 0 0 0 0 0) := by rfl
def First05Slot2Tail28 : List WideExact := (word 1107803906 251096270 1502632877 1506910259 0 0 0 0) :: First05Slot2Tail29
theorem First05Slot2Horner28 : horner PinnedGamma First05Slot2Tail28 = (word 1107803906 251096270 1502632877 1506910259 0 0 0 0) := by
  rw [First05Slot2Tail28]
  exact horner_step _ _ _ _ _ First05Slot2Horner29 First05Slot2Cell28
def First05Slot2Tail27 : List WideExact := (word 943808894 1017880814 1382139927 1907039775 0 0 0 0) :: First05Slot2Tail28
theorem First05Slot2Horner27 : horner PinnedGamma First05Slot2Tail27 = (word 851891864 1922217139 918336587 2000968132 156462521 386940567 293153285 419911630) := by
  rw [First05Slot2Tail27]
  exact horner_step _ _ _ _ _ First05Slot2Horner28 First05Slot2Cell27
def First05Slot2Tail26 : List WideExact := (word 605280762 2108449078 1397235234 683576180 0 0 0 0) :: First05Slot2Tail27
theorem First05Slot2Horner26 : horner PinnedGamma First05Slot2Tail26 = (word 943941751 1516307470 1180195588 1025313382 1778463008 815315274 341276369 296881918) := by
  rw [First05Slot2Tail26]
  exact horner_step _ _ _ _ _ First05Slot2Horner27 First05Slot2Cell26
def First05Slot2Tail25 : List WideExact := (word 1225283035 0 0 0 0 0 0 0) :: First05Slot2Tail26
theorem First05Slot2Horner25 : horner PinnedGamma First05Slot2Tail25 = (word 712898597 2141286220 1560658972 920755792 1232739246 241447744 927698398 431371103) := by
  rw [First05Slot2Tail25]
  exact horner_step _ _ _ _ _ First05Slot2Horner26 First05Slot2Cell25
def First05Slot2Tail24 : List WideExact := (word 303987054 0 0 0 0 0 0 0) :: First05Slot2Tail25
theorem First05Slot2Horner24 : horner PinnedGamma First05Slot2Tail24 = (word 818450198 152105722 523717124 975768193 684675779 157575447 960327478 684406692) := by
  rw [First05Slot2Tail24]
  exact horner_step _ _ _ _ _ First05Slot2Horner25 First05Slot2Cell24
def First05Slot2Tail23 : List WideExact := (word 162046065 0 0 0 0 0 0 0) :: First05Slot2Tail24
theorem First05Slot2Horner23 : horner PinnedGamma First05Slot2Tail23 = (word 747577951 1922722696 747965029 1858179016 2005654207 1401930471 1781287607 2139819120) := by
  rw [First05Slot2Tail23]
  exact horner_step _ _ _ _ _ First05Slot2Horner24 First05Slot2Cell23
def First05Slot2Tail22 : List WideExact := (word 1617586774 0 0 0 0 0 0 0) :: First05Slot2Tail23
theorem First05Slot2Horner22 : horner PinnedGamma First05Slot2Tail22 = (word 271195269 288625001 1580938688 1527837271 944228874 144072104 192901467 541612874) := by
  rw [First05Slot2Tail22]
  exact horner_step _ _ _ _ _ First05Slot2Horner23 First05Slot2Cell22
def First05Slot2Tail21 : List WideExact := (word 1276642855 0 0 0 0 0 0 0) :: First05Slot2Tail22
theorem First05Slot2Horner21 : horner PinnedGamma First05Slot2Tail21 = (word 1499832354 753234610 473728620 1073267696 137074667 1155984258 748017648 1277250340) := by
  rw [First05Slot2Tail21]
  exact horner_step _ _ _ _ _ First05Slot2Horner22 First05Slot2Cell21
def First05Slot2Tail20 : List WideExact := (word 6577991 0 0 0 0 0 0 0) :: First05Slot2Tail21
theorem First05Slot2Horner20 : horner PinnedGamma First05Slot2Tail20 = (word 925455843 1533888049 1739697555 2130701583 960544317 1365676296 660342691 1119270785) := by
  rw [First05Slot2Tail20]
  exact horner_step _ _ _ _ _ First05Slot2Horner21 First05Slot2Cell20
def First05Slot2Tail19 : List WideExact := (word 264186950 0 0 0 0 0 0 0) :: First05Slot2Tail20
theorem First05Slot2Horner19 : horner PinnedGamma First05Slot2Tail19 = (word 1453803584 2016360940 1023127723 880861534 1420825390 453610397 7424359 1366693776) := by
  rw [First05Slot2Tail19]
  exact horner_step _ _ _ _ _ First05Slot2Horner20 First05Slot2Cell19
def First05Slot2Tail18 : List WideExact := (word 496114706 0 0 0 0 0 0 0) :: First05Slot2Tail19
theorem First05Slot2Horner18 : horner PinnedGamma First05Slot2Tail18 = (word 1540801202 510291592 424339391 1936599634 1619419058 1211122824 1418140150 1230882326) := by
  rw [First05Slot2Tail18]
  exact horner_step _ _ _ _ _ First05Slot2Horner19 First05Slot2Cell18
def First05Slot2Tail17 : List WideExact := (word 423564037 0 0 0 0 0 0 0) :: First05Slot2Tail18
theorem First05Slot2Horner17 : horner PinnedGamma First05Slot2Tail17 = (word 935525941 1625776981 1248411328 559604921 274691484 388303626 1704505509 437144883) := by
  rw [First05Slot2Tail17]
  exact horner_step _ _ _ _ _ First05Slot2Horner18 First05Slot2Cell17
def First05Slot2Tail16 : List WideExact := (word 1913307674 0 0 0 0 0 0 0) :: First05Slot2Tail17
theorem First05Slot2Horner16 : horner PinnedGamma First05Slot2Tail16 = (word 822368026 386101910 1085685329 387150247 1529848493 1226019841 924818479 1562612982) := by
  rw [First05Slot2Tail16]
  exact horner_step _ _ _ _ _ First05Slot2Horner17 First05Slot2Cell16
def First05Slot2Tail15 : List WideExact := (word 1607576300 0 0 0 0 0 0 0) :: First05Slot2Tail16
theorem First05Slot2Horner15 : horner PinnedGamma First05Slot2Tail15 = (word 1267630491 869213711 488145427 1102420483 1196830617 992049298 365919344 1433800658) := by
  rw [First05Slot2Tail15]
  exact horner_step _ _ _ _ _ First05Slot2Horner16 First05Slot2Cell15
def First05Slot2Tail14 : List WideExact := (word 2073044670 0 0 0 0 0 0 0) :: First05Slot2Tail15
theorem First05Slot2Horner14 : horner PinnedGamma First05Slot2Tail14 = (word 1658002919 1397766258 1722811109 1895216583 1420588337 20026314 1412568865 1688551137) := by
  rw [First05Slot2Tail14]
  exact horner_step _ _ _ _ _ First05Slot2Horner15 First05Slot2Cell14
def First05Slot2Tail13 : List WideExact := (word 616930564 0 0 0 0 0 0 0) :: First05Slot2Tail14
theorem First05Slot2Horner13 : horner PinnedGamma First05Slot2Tail13 = (word 1737923977 746778151 1213793131 1001462661 1518723939 1473257481 1889463042 1738064886) := by
  rw [First05Slot2Tail13]
  exact horner_step _ _ _ _ _ First05Slot2Horner14 First05Slot2Cell13
def First05Slot2Tail12 : List WideExact := (word 491824525 0 0 0 0 0 0 0) :: First05Slot2Tail13
theorem First05Slot2Horner12 : horner PinnedGamma First05Slot2Tail12 = (word 488315486 1280126315 1282187473 472447855 1659029784 490934469 413118547 798021178) := by
  rw [First05Slot2Tail12]
  exact horner_step _ _ _ _ _ First05Slot2Horner13 First05Slot2Cell12
def First05Slot2Tail11 : List WideExact := (word 206000125 0 0 0 0 0 0 0) :: First05Slot2Tail12
theorem First05Slot2Horner11 : horner PinnedGamma First05Slot2Tail11 = (word 381730235 30938356 795795181 2019850932 66721844 1898436354 1644896632 373431119) := by
  rw [First05Slot2Tail11]
  exact horner_step _ _ _ _ _ First05Slot2Horner12 First05Slot2Cell11
def First05Slot2Tail10 : List WideExact := (word 1064672995 0 0 0 0 0 0 0) :: First05Slot2Tail11
theorem First05Slot2Horner10 : horner PinnedGamma First05Slot2Tail10 = (word 983620957 919572063 855782819 489611171 1106287180 1100943981 165261023 991245145) := by
  rw [First05Slot2Tail10]
  exact horner_step _ _ _ _ _ First05Slot2Horner11 First05Slot2Cell10
def First05Slot2Tail9 : List WideExact := (word 818354128 0 0 0 0 0 0 0) :: First05Slot2Tail10
theorem First05Slot2Horner9 : horner PinnedGamma First05Slot2Tail9 = (word 1715641230 1183715254 914488715 186875381 224040189 1050619926 1180624221 1593175132) := by
  rw [First05Slot2Tail9]
  exact horner_step _ _ _ _ _ First05Slot2Horner10 First05Slot2Cell9
def First05Slot2Tail8 : List WideExact := (word 126050292 0 0 0 0 0 0 0) :: First05Slot2Tail9
theorem First05Slot2Horner8 : horner PinnedGamma First05Slot2Tail8 = (word 84498492 1937332982 1308129911 766963657 619662265 1933514391 598203118 1246113464) := by
  rw [First05Slot2Tail8]
  exact horner_step _ _ _ _ _ First05Slot2Horner9 First05Slot2Cell8
def First05Slot2Tail7 : List WideExact := (word 921574209 0 0 0 0 0 0 0) :: First05Slot2Tail8
theorem First05Slot2Horner7 : horner PinnedGamma First05Slot2Tail7 = (word 1402048604 727186544 619029839 338352669 1003918406 617447437 996286629 1906092187) := by
  rw [First05Slot2Tail7]
  exact horner_step _ _ _ _ _ First05Slot2Horner8 First05Slot2Cell7
def First05Slot2Tail6 : List WideExact := (word 202896732 0 0 0 0 0 0 0) :: First05Slot2Tail7
theorem First05Slot2Horner6 : horner PinnedGamma First05Slot2Tail6 = (word 2009907209 1352269457 1352390945 426482397 757057846 1786272444 444592650 2058595662) := by
  rw [First05Slot2Tail6]
  exact horner_step _ _ _ _ _ First05Slot2Horner7 First05Slot2Cell6
def First05Slot2Tail5 : List WideExact := (word 1742712456 0 0 0 0 0 0 0) :: First05Slot2Tail6
theorem First05Slot2Horner5 : horner PinnedGamma First05Slot2Tail5 = (word 1235856916 1634675359 1466070843 999678997 1084434361 975513940 413837365 1022149951) := by
  rw [First05Slot2Tail5]
  exact horner_step _ _ _ _ _ First05Slot2Horner6 First05Slot2Cell5
def First05Slot2Tail4 : List WideExact := (word 2123908758 0 0 0 0 0 0 0) :: First05Slot2Tail5
theorem First05Slot2Horner4 : horner PinnedGamma First05Slot2Tail4 = (word 421457540 2134540844 885924541 221993463 2139720341 1946451173 1641400704 1213397698) := by
  rw [First05Slot2Tail4]
  exact horner_step _ _ _ _ _ First05Slot2Horner5 First05Slot2Cell4
def First05Slot2Tail3 : List WideExact := (word 1603919705 0 0 0 0 0 0 0) :: First05Slot2Tail4
theorem First05Slot2Horner3 : horner PinnedGamma First05Slot2Tail3 = (word 2026912651 835758518 687709002 641363218 764158006 648165836 354026085 1663659218) := by
  rw [First05Slot2Tail3]
  exact horner_step _ _ _ _ _ First05Slot2Horner4 First05Slot2Cell3
def First05Slot2Tail2 : List WideExact := (word 1025037882 0 0 0 0 0 0 0) :: First05Slot2Tail3
theorem First05Slot2Horner2 : horner PinnedGamma First05Slot2Tail2 = (word 908302122 2118989948 1384418484 1133849345 1570855647 553452969 1910993267 1792560371) := by
  rw [First05Slot2Tail2]
  exact horner_step _ _ _ _ _ First05Slot2Horner3 First05Slot2Cell2
def First05Slot2Tail1 : List WideExact := (word 1458336142 0 0 0 0 0 0 0) :: First05Slot2Tail2
theorem First05Slot2Horner1 : horner PinnedGamma First05Slot2Tail1 = (word 418469359 202584049 1735724841 1101107262 579385027 99607004 909211818 1419917491) := by
  rw [First05Slot2Tail1]
  exact horner_step _ _ _ _ _ First05Slot2Horner2 First05Slot2Cell1
def First05Slot2Tail0 : List WideExact := (word 747997668 0 0 0 0 0 0 0) :: First05Slot2Tail1
theorem First05Slot2Horner0 : horner PinnedGamma First05Slot2Tail0 = (word 88196212 89806259 1479904264 89732921 14951110 1026172750 107882706 1407611522) := by
  rw [First05Slot2Tail0]
  exact horner_step _ _ _ _ _ First05Slot2Horner1 First05Slot2Cell0
theorem First05Slot2Spine : List.ofFn First05Slot2 = First05Slot2Tail0 := by rfl
attribute [local irreducible] PinnedGamma word
theorem First05Slot2Actual : TwoFoldExtraction.batchedWord
    (LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
      (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2) PinnedGamma
    (AspisR1.childIndex (⟨79656,by omega⟩ : Fin 262144) 2) = (word 88196212 89806259 1479904264 89732921 14951110 1026172750 107882706 1407611522) := by
  rw [first_batched_horner,First05Word2,First05Slot2Spine,First05Slot2Horner0]
#print axioms First05Slot2Actual
end AspisRefine.PinnedArithmetic
