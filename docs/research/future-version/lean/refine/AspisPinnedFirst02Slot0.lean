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
theorem First02Slot0Cell28 : (word 1593246676 1005816296 363416148 790642176 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 0 0 0 0 0 0 0 0) = (word 1593246676 1005816296 363416148 790642176 0 0 0 0) := by
  exact horner_zero_cell _ _
theorem First02Slot0Cell27 : (word 1288184516 652045392 1303308311 1843595804 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1593246676 1005816296 363416148 790642176 0 0 0 0) = (word 1882562876 1223919900 849730935 1966045571 223228375 512807832 754268889 2041250828) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-544210845764125952) 1882562876 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5888651210726188788) 1223919900 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1516658763175385919) 849730935 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4509315831423228876) 1966045571 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (774236005360265920) 223228375 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5939925027787054824) 512807832 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (222256520187478168) 754268889 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3640380857000168920) 2041250828 2147483647).mpr (by norm_num)
theorem First02Slot0Cell26 : (word 814502306 303042363 573153291 1353167929 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1882562876 1223919900 849730935 1966045571 223228375 512807832 754268889 2041250828) = (word 387632630 1005233459 1050124390 1666358731 393339395 1631776825 213667995 1866249318) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-12506357579729219101) 387632630 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20872434342000268362) 1005233459 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1456347194150643580) 1050124390 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11865944427438146204) 1666358731 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-5823520070204884143) 393339395 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17164702265137194157) 1631776825 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1315422035953912998) 213667995 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11611116126082614066) 1866249318 2147483647).mpr (by norm_num)
theorem First02Slot0Cell25 : (word 459204701 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 387632630 1005233459 1050124390 1666358731 393339395 1631776825 213667995 1866249318) = (word 225404318 1926770544 446009149 1452048539 854308035 1682515751 157755955 886631078) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-14992304896134471329) 225404318 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17440650997788895250) 1926770544 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4831794108874783353) 446009149 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11400247907436256885) 1452048539 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-9254003162920691081) 854308035 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13811472806710393974) 1682515751 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2770453699908309984) 157755955 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11760482063099996771) 886631078 2147483647).mpr (by norm_num)
theorem First02Slot0Cell24 : (word 90396379 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 225404318 1926770544 446009149 1452048539 854308035 1682515751 157755955 886631078) = (word 696132280 797329740 182000840 809742136 463425026 1073743520 1181566446 1242465427) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-11387900683919160985) 696132280 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13999064768782594768) 797329740 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4182676877154922060) 182000840 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11690215768880559258) 809742136 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-7428135860663786897) 463425026 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12199736513849962284) 1073743520 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2734406319706315250) 1181566446 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10081686359488844777) 1242465427 2147483647).mpr (by norm_num)
theorem First02Slot0Cell23 : (word 461244717 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 696132280 797329740 182000840 809742136 463425026 1073743520 1181566446 1242465427) = (word 879037755 1779431748 1131764727 128671015 296368257 1132760957 842541020 1426311446) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-6806805524763226020) 879037755 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15352651455810032369) 1779431748 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1589185241072717035) 1131764727 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9326114591028106631) 128671015 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2748151384163417407) 296368257 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12753652001217735074) 1132760957 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-396876185671556752) 842541020 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7755490152214017709) 1426311446 2147483647).mpr (by norm_num)
theorem First02Slot0Cell22 : (word 1287153125 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 879037755 1779431748 1131764727 128671015 296368257 1132760957 842541020 1426311446) = (word 3247260 704403527 1629622443 1315255522 427832043 1202414356 967696569 1754013926) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4866034922172658029) 3247260 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17048905139895178873) 704403527 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1366564984656488474) 1629622443 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10471623199631071549) 1315255522 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3555565792471809172) 427832043 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15111185308030334238) 1202414356 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1349992490877688496) 967696569 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8548001449673157846) 1754013926 2147483647).mpr (by norm_num)
theorem First02Slot0Cell21 : (word 1534808671 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 3247260 704403527 1629622443 1315255522 427832043 1202414356 967696569 1754013926) = (word 1817637832 8191177 1281843299 1475747485 1169498345 1522400038 1475079128 1949158876) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-9445797015972519815) 1817637832 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21109417506571128322) 8191177 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2399312142399470655) 1281843299 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10858823978190997723) 1475747485 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-5824505317746099617) 1169498345 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14970696079907539355) 1522400038 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (406960337403792206) 1475079128 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11372042312252822884) 1949158876 2147483647).mpr (by norm_num)
theorem First02Slot0Cell20 : (word 261501613 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1817637832 8191177 1281843299 1475747485 1169498345 1522400038 1475079128 1949158876) = (word 539296017 2123827305 2018552092 1160170156 775102422 1823062538 2064660216 1201992492) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-7213418116857238479) 539296017 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (25532598052530619159) 2123827305 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1809300076067606386) 2018552092 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14135983123125278503) 1160170156 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-358264524255215818) 775102422 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19269185530857123259) 1823062538 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2539872681383253370) 2064660216 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13374763078691556057) 1201992492 2147483647).mpr (by norm_num)
theorem First02Slot0Cell19 : (word 946712651 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 539296017 2123827305 2018552092 1160170156 775102422 1823062538 2064660216 1201992492) = (word 1385225382 1532247958 1642322861 1167278335 71747303 1906885080 2016657018 45332595) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-3487768004054289998) 1385225382 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (29976087705114858923) 1532247958 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-393784710363226651) 1642322861 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16841906588873543517) 1167278335 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1838292767511633416) 71747303 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22847514036318463974) 1906885080 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3190520540878453612) 2016657018 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14454033971346252238) 45332595 2147483647).mpr (by norm_num)
theorem First02Slot0Cell18 : (word 15083665 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1385225382 1532247958 1642322861 1167278335 71747303 1906885080 2016657018 45332595) = (word 1397815087 1511456560 80123323 420611240 193412906 414156381 1042340538 882631046) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (2285373025763355102) 1397815087 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (24349242330146093411) 1511456560 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1273802637085223995) 80123323 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14158382265882159445) 420611240 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3280006779626153366) 193412906 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18956583756657911134) 414156381 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2989852437351017683) 1042340538 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11686191339501813581) 882631046 2147483647).mpr (by norm_num)
theorem First02Slot0Cell17 : (word 1547160855 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1397815087 1511456560 80123323 420611240 193412906 414156381 1042340538 882631046) = (word 1380157218 293418432 1693431900 1044605418 883380494 233938596 1163084124 522633552) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-3032600545053412507) 1380157218 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12927059254026759664) 293418432 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (24497745666615097) 1693431900 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8148814159876102989) 1044605418 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-780391811224939138) 883380494 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12275811247906667533) 233938596 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (468944712373318630) 1163084124 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5691608253141447221) 522633552 2147483647).mpr (by norm_num)
theorem First02Slot0Cell16 : (word 708451801 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1380157218 293418432 1693431900 1044605418 883380494 233938596 1163084124 522633552) = (word 765247013 379414903 1134495276 1689238215 843283272 422408475 661722591 2094532587) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (2802443495557836575) 765247013 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18952452165590066122) 379414903 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5206095446360948152) 1134495276 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8923353336661638556) 1689238215 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4338199168609335542) 843283272 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12924430130728916900) 422408475 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5110516465645694610) 661722591 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8531517371981755448) 2094532587 2147483647).mpr (by norm_num)
theorem First02Slot0Cell15 : (word 58211175 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 765247013 379414903 1134495276 1689238215 843283272 422408475 661722591 2094532587) = (word 1265598736 642251383 202915156 743901883 880340416 1185683997 727635104 1442624769) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-11427457759476680282) 1265598736 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19655431015007763894) 642251383 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-654120280267945168) 202915156 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10007573459926971557) 743901883 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-5526436224214196560) 880340416 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14087786651592448887) 1185683997 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (190154545183568774) 727635104 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10780072145049858047) 1442624769 2147483647).mpr (by norm_num)
theorem First02Slot0Cell14 : (word 1890470700 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1265598736 642251383 202915156 743901883 880340416 1185683997 727635104 1442624769) = (word 1947983148 764195725 716373724 1669461864 1149354533 345682626 2028847664 1481722924) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-7558262085308347437) 1947983148 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14498813651112193829) 764195725 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-533534773713175306) 716373724 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9860814638869948944) 1669461864 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2498357812068243319) 1149354533 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12704421259945728793) 345682626 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16995114596761666) 2028847664 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8247430949447911082) 1481722924 2147483647).mpr (by norm_num)
theorem First02Slot0Cell13 : (word 1796387876 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1947983148 764195725 716373724 1669461864 1149354533 345682626 2028847664 1481722924) = (word 1635918890 670757440 628506269 1303129599 1574947760 113676539 2107347040 199572135) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-3969427542633439537) 1635918890 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (25640860509973359786) 670757440 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3501839985370475721) 628506269 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13263939539489405060) 1303129599 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1755534012885367276) 1574947760 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19466699077007661471) 113676539 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3041572466782626890) 2107347040 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11382498751977862663) 199572135 2147483647).mpr (by norm_num)
theorem First02Slot0Cell12 : (word 594960168 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1635918890 670757440 628506269 1303129599 1574947760 113676539 2107347040 199572135) = (word 2055962258 2088572762 518009631 1955410726 1755843701 545705605 1667095900 957349054) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (4379517165359671105) 2055962258 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21681716514688023231) 2088572762 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6674342285919921465) 518009631 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11264749130844755927) 1955410726 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7188581530176985811) 1755843701 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15558220724697235423) 545705605 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5366729560151356712) 1667095900 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8590118233168905906) 957349054 2147483647).mpr (by norm_num)
theorem First02Slot0Cell11 : (word 1648593195 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 2055962258 2088572762 518009631 1955410726 1755843701 545705605 1667095900 957349054) = (word 947575746 893838817 670742905 1418138045 907638817 631012129 552100159 1769569244) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4339295012691155095) 947575746 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (25541342415732653735) 893838817 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3370437526932050771) 670742905 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15995190949316814562) 1418138045 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (871562481777550646) 907638817 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20617982526166198112) 631012129 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2433516909428028358) 552100159 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12522322716200077190) 1769569244 2147483647).mpr (by norm_num)
theorem First02Slot0Cell10 : (word 938476044 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 947575746 893838817 670742905 1418138045 907638817 631012129 552100159 1769569244) = (word 9066016 788523729 750903482 1923093192 1122775287 868226025 1221329286 1944092347) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-10648206575974062832) 9066016 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17197105962871103817) 788523729 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1007092086489107824) 750903482 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10265644226745354421) 1923093192 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-5204735079785296146) 1122775287 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13590811523215232449) 868226025 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-393437563610231735) 1221329286 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9816426867273143878) 1944092347 2147483647).mpr (by norm_num)
theorem First02Slot0Cell9 : (word 1060827289 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 9066016 788523729 750903482 1923093192 1122775287 868226025 1221329286 1944092347) = (word 48631409 1181211749 1971630425 1914915844 484085155 368874627 1376681172 2035788978) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-12787559048835555108) 48631409 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22212511331004873124) 1181211749 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2310291488478311145) 1971630425 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12092149581136226318) 1914915844 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-6635389950923254361) 484085155 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15797281406570603780) 368874627 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-744514819348458138) 1376681172 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11878456174341139143) 2035788978 2147483647).mpr (by norm_num)
theorem First02Slot0Cell8 : (word 1679221445 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 48631409 1181211749 1971630425 1914915844 484085155 368874627 1376681172 2035788978) = (word 755481396 1078319670 1455700470 6152730 1168497666 129849407 2076855265 1750273974) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-10063971206541046734) 755481396 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (26491371206911809198) 1078319670 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1433537721958260764) 1455700470 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12135331182548822851) 6152730 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-6323663998589193774) 1168497666 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18164465176019144334) 129849407 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1167534254043854706) 2076855265 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12928895435606178792) 1750273974 2147483647).mpr (by norm_num)
theorem First02Slot0Cell7 : (word 167050192 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 755481396 1078319670 1455700470 6152730 1168497666 129849407 2076855265 1750273974) = (word 795331768 756332164 1645647555 2070992796 1753734556 1932592517 447028558 470974123) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (734108055637566962) 795331768 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (24421692339524609770) 756332164 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3695822229318283594) 1645647555 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10963964533330227276) 2070992796 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1675891622782693506) 1753734556 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18295221570142316374) 1932592517 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6204065415370544141) 447028558 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8894341301671323157) 470974123 2147483647).mpr (by norm_num)
theorem First02Slot0Cell6 : (word 845560862 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 795331768 756332164 1645647555 2070992796 1753734556 1932592517 447028558 470974123) = (word 926718529 1680694053 414086564 1910476912 1562331896 1990868788 355079965 773780965) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-5517752335022778550) 926718529 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20655435155268151669) 1680694053 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1370966898679818081) 414086564 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14144967665026172450) 1910476912 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1077602237325763066) 1562331896 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14409718163597363852) 1990868788 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1705811703583838643) 355079965 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13530060104100354541) 773780965 2147483647).mpr (by norm_num)
theorem First02Slot0Cell5 : (word 1356532273 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 926718529 1680694053 414086564 1910476912 1562331896 1990868788 355079965 773780965) = (word 2093027013 766973306 1846222692 1588674498 1937362787 152546110 1537555904 871063301) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-10575402856019931004) 2093027013 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17435926899825401649) 766973306 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1891810609430970663) 1846222692 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14478045240949771487) 1588674498 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4815235724269838809) 1937362787 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14652023704484759391) 152546110 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1643103587913420347) 1537555904 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12273882299275161899) 871063301 2147483647).mpr (by norm_num)
theorem First02Slot0Cell4 : (word 2045592531 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 2093027013 766973306 1846222692 1588674498 1937362787 152546110 1537555904 871063301) = (word 1138573522 587843624 2082054053 622296590 1855121420 264629803 1828516537 184777299) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (2203187338127256166) 1138573522 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (26494447420911085830) 587843624 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7783923018892150311) 2082054053 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13674786388494142082) 622296590 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5531481965264067831) 1855121420 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18722245700235583389) 264629803 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6903035429334019692) 1828516537 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12184784999518658436) 184777299 2147483647).mpr (by norm_num)
theorem First02Slot0Cell3 : (word 130744092 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1138573522 587843624 2082054053 622296590 1855121420 264629803 1828516537 184777299) = (word 688414305 521452764 1907429403 1943286401 1049933464 285100123 311241497 1066708842) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (8968482985822877403) 688414305 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (23698867090514389178) 521452764 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8608522145351456138) 1907429403 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11259153426251192761) 1943286401 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8527132409045961496) 1049933464 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15743000370727192957) 285100123 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9031938947518652890) 311241497 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9421340908149147681) 1066708842 2147483647).mpr (by norm_num)
theorem First02Slot0Cell2 : (word 1253443816 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 688414305 521452764 1907429403 1943286401 1049933464 285100123 311241497 1066708842) = (word 1869629938 1441376168 2012238707 313205188 6479218 28443113 142832972 85564623) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-5850304193443581110) 1869629938 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18842190327466415897) 1441376168 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1900204766088302366) 2012238707 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9615527640161628895) 313205188 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2401240148050660395) 6479218 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12117678778945943707) 28443113 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2121171414779404536) 142832972 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10818756972091914370) 85564623 2147483647).mpr (by norm_num)
theorem First02Slot0Cell1 : (word 562587164 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1869629938 1441376168 2012238707 313205188 6479218 28443113 142832972 85564623) = (word 904866016 1420782813 2067137289 1497275706 16936350 1551547723 696905342 39558925) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (4900409562821797838) 904866016 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12309746174377945857) 1420782813 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4233497582421488587) 2067137289 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6620651471987543642) 1497275706 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3132367295898295986) 16936350 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10214040288825679420) 1551547723 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4461560479654126401) 696905342 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5970454423638703543) 39558925 2147483647).mpr (by norm_num)
theorem First02Slot0Cell0 : (word 2107797230 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 904866016 1420782813 2067137289 1497275706 16936350 1551547723 696905342 39558925) = (word 2022502975 500266609 1126891297 1077663485 1677454690 587185973 1682758753 1761254913) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-1219152790381425598) 2022502975 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18749023410652554116) 500266609 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9017117456919831) 1126891297 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11384593348275695697) 1077663485 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-512932611359209377) 1677454690 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13877954280088859499) 587185973 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1461640578717140904) 1682758753 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10953417418343835592) 1761254913 2147483647).mpr (by norm_num)
def First02Slot0Tail29 : List WideExact := []
theorem First02Slot0Horner29 : horner PinnedGamma First02Slot0Tail29 = (word 0 0 0 0 0 0 0 0) := by rfl
def First02Slot0Tail28 : List WideExact := (word 1593246676 1005816296 363416148 790642176 0 0 0 0) :: First02Slot0Tail29
theorem First02Slot0Horner28 : horner PinnedGamma First02Slot0Tail28 = (word 1593246676 1005816296 363416148 790642176 0 0 0 0) := by
  rw [First02Slot0Tail28]
  exact horner_step _ _ _ _ _ First02Slot0Horner29 First02Slot0Cell28
def First02Slot0Tail27 : List WideExact := (word 1288184516 652045392 1303308311 1843595804 0 0 0 0) :: First02Slot0Tail28
theorem First02Slot0Horner27 : horner PinnedGamma First02Slot0Tail27 = (word 1882562876 1223919900 849730935 1966045571 223228375 512807832 754268889 2041250828) := by
  rw [First02Slot0Tail27]
  exact horner_step _ _ _ _ _ First02Slot0Horner28 First02Slot0Cell27
def First02Slot0Tail26 : List WideExact := (word 814502306 303042363 573153291 1353167929 0 0 0 0) :: First02Slot0Tail27
theorem First02Slot0Horner26 : horner PinnedGamma First02Slot0Tail26 = (word 387632630 1005233459 1050124390 1666358731 393339395 1631776825 213667995 1866249318) := by
  rw [First02Slot0Tail26]
  exact horner_step _ _ _ _ _ First02Slot0Horner27 First02Slot0Cell26
def First02Slot0Tail25 : List WideExact := (word 459204701 0 0 0 0 0 0 0) :: First02Slot0Tail26
theorem First02Slot0Horner25 : horner PinnedGamma First02Slot0Tail25 = (word 225404318 1926770544 446009149 1452048539 854308035 1682515751 157755955 886631078) := by
  rw [First02Slot0Tail25]
  exact horner_step _ _ _ _ _ First02Slot0Horner26 First02Slot0Cell25
def First02Slot0Tail24 : List WideExact := (word 90396379 0 0 0 0 0 0 0) :: First02Slot0Tail25
theorem First02Slot0Horner24 : horner PinnedGamma First02Slot0Tail24 = (word 696132280 797329740 182000840 809742136 463425026 1073743520 1181566446 1242465427) := by
  rw [First02Slot0Tail24]
  exact horner_step _ _ _ _ _ First02Slot0Horner25 First02Slot0Cell24
def First02Slot0Tail23 : List WideExact := (word 461244717 0 0 0 0 0 0 0) :: First02Slot0Tail24
theorem First02Slot0Horner23 : horner PinnedGamma First02Slot0Tail23 = (word 879037755 1779431748 1131764727 128671015 296368257 1132760957 842541020 1426311446) := by
  rw [First02Slot0Tail23]
  exact horner_step _ _ _ _ _ First02Slot0Horner24 First02Slot0Cell23
def First02Slot0Tail22 : List WideExact := (word 1287153125 0 0 0 0 0 0 0) :: First02Slot0Tail23
theorem First02Slot0Horner22 : horner PinnedGamma First02Slot0Tail22 = (word 3247260 704403527 1629622443 1315255522 427832043 1202414356 967696569 1754013926) := by
  rw [First02Slot0Tail22]
  exact horner_step _ _ _ _ _ First02Slot0Horner23 First02Slot0Cell22
def First02Slot0Tail21 : List WideExact := (word 1534808671 0 0 0 0 0 0 0) :: First02Slot0Tail22
theorem First02Slot0Horner21 : horner PinnedGamma First02Slot0Tail21 = (word 1817637832 8191177 1281843299 1475747485 1169498345 1522400038 1475079128 1949158876) := by
  rw [First02Slot0Tail21]
  exact horner_step _ _ _ _ _ First02Slot0Horner22 First02Slot0Cell21
def First02Slot0Tail20 : List WideExact := (word 261501613 0 0 0 0 0 0 0) :: First02Slot0Tail21
theorem First02Slot0Horner20 : horner PinnedGamma First02Slot0Tail20 = (word 539296017 2123827305 2018552092 1160170156 775102422 1823062538 2064660216 1201992492) := by
  rw [First02Slot0Tail20]
  exact horner_step _ _ _ _ _ First02Slot0Horner21 First02Slot0Cell20
def First02Slot0Tail19 : List WideExact := (word 946712651 0 0 0 0 0 0 0) :: First02Slot0Tail20
theorem First02Slot0Horner19 : horner PinnedGamma First02Slot0Tail19 = (word 1385225382 1532247958 1642322861 1167278335 71747303 1906885080 2016657018 45332595) := by
  rw [First02Slot0Tail19]
  exact horner_step _ _ _ _ _ First02Slot0Horner20 First02Slot0Cell19
def First02Slot0Tail18 : List WideExact := (word 15083665 0 0 0 0 0 0 0) :: First02Slot0Tail19
theorem First02Slot0Horner18 : horner PinnedGamma First02Slot0Tail18 = (word 1397815087 1511456560 80123323 420611240 193412906 414156381 1042340538 882631046) := by
  rw [First02Slot0Tail18]
  exact horner_step _ _ _ _ _ First02Slot0Horner19 First02Slot0Cell18
def First02Slot0Tail17 : List WideExact := (word 1547160855 0 0 0 0 0 0 0) :: First02Slot0Tail18
theorem First02Slot0Horner17 : horner PinnedGamma First02Slot0Tail17 = (word 1380157218 293418432 1693431900 1044605418 883380494 233938596 1163084124 522633552) := by
  rw [First02Slot0Tail17]
  exact horner_step _ _ _ _ _ First02Slot0Horner18 First02Slot0Cell17
def First02Slot0Tail16 : List WideExact := (word 708451801 0 0 0 0 0 0 0) :: First02Slot0Tail17
theorem First02Slot0Horner16 : horner PinnedGamma First02Slot0Tail16 = (word 765247013 379414903 1134495276 1689238215 843283272 422408475 661722591 2094532587) := by
  rw [First02Slot0Tail16]
  exact horner_step _ _ _ _ _ First02Slot0Horner17 First02Slot0Cell16
def First02Slot0Tail15 : List WideExact := (word 58211175 0 0 0 0 0 0 0) :: First02Slot0Tail16
theorem First02Slot0Horner15 : horner PinnedGamma First02Slot0Tail15 = (word 1265598736 642251383 202915156 743901883 880340416 1185683997 727635104 1442624769) := by
  rw [First02Slot0Tail15]
  exact horner_step _ _ _ _ _ First02Slot0Horner16 First02Slot0Cell15
def First02Slot0Tail14 : List WideExact := (word 1890470700 0 0 0 0 0 0 0) :: First02Slot0Tail15
theorem First02Slot0Horner14 : horner PinnedGamma First02Slot0Tail14 = (word 1947983148 764195725 716373724 1669461864 1149354533 345682626 2028847664 1481722924) := by
  rw [First02Slot0Tail14]
  exact horner_step _ _ _ _ _ First02Slot0Horner15 First02Slot0Cell14
def First02Slot0Tail13 : List WideExact := (word 1796387876 0 0 0 0 0 0 0) :: First02Slot0Tail14
theorem First02Slot0Horner13 : horner PinnedGamma First02Slot0Tail13 = (word 1635918890 670757440 628506269 1303129599 1574947760 113676539 2107347040 199572135) := by
  rw [First02Slot0Tail13]
  exact horner_step _ _ _ _ _ First02Slot0Horner14 First02Slot0Cell13
def First02Slot0Tail12 : List WideExact := (word 594960168 0 0 0 0 0 0 0) :: First02Slot0Tail13
theorem First02Slot0Horner12 : horner PinnedGamma First02Slot0Tail12 = (word 2055962258 2088572762 518009631 1955410726 1755843701 545705605 1667095900 957349054) := by
  rw [First02Slot0Tail12]
  exact horner_step _ _ _ _ _ First02Slot0Horner13 First02Slot0Cell12
def First02Slot0Tail11 : List WideExact := (word 1648593195 0 0 0 0 0 0 0) :: First02Slot0Tail12
theorem First02Slot0Horner11 : horner PinnedGamma First02Slot0Tail11 = (word 947575746 893838817 670742905 1418138045 907638817 631012129 552100159 1769569244) := by
  rw [First02Slot0Tail11]
  exact horner_step _ _ _ _ _ First02Slot0Horner12 First02Slot0Cell11
def First02Slot0Tail10 : List WideExact := (word 938476044 0 0 0 0 0 0 0) :: First02Slot0Tail11
theorem First02Slot0Horner10 : horner PinnedGamma First02Slot0Tail10 = (word 9066016 788523729 750903482 1923093192 1122775287 868226025 1221329286 1944092347) := by
  rw [First02Slot0Tail10]
  exact horner_step _ _ _ _ _ First02Slot0Horner11 First02Slot0Cell10
def First02Slot0Tail9 : List WideExact := (word 1060827289 0 0 0 0 0 0 0) :: First02Slot0Tail10
theorem First02Slot0Horner9 : horner PinnedGamma First02Slot0Tail9 = (word 48631409 1181211749 1971630425 1914915844 484085155 368874627 1376681172 2035788978) := by
  rw [First02Slot0Tail9]
  exact horner_step _ _ _ _ _ First02Slot0Horner10 First02Slot0Cell9
def First02Slot0Tail8 : List WideExact := (word 1679221445 0 0 0 0 0 0 0) :: First02Slot0Tail9
theorem First02Slot0Horner8 : horner PinnedGamma First02Slot0Tail8 = (word 755481396 1078319670 1455700470 6152730 1168497666 129849407 2076855265 1750273974) := by
  rw [First02Slot0Tail8]
  exact horner_step _ _ _ _ _ First02Slot0Horner9 First02Slot0Cell8
def First02Slot0Tail7 : List WideExact := (word 167050192 0 0 0 0 0 0 0) :: First02Slot0Tail8
theorem First02Slot0Horner7 : horner PinnedGamma First02Slot0Tail7 = (word 795331768 756332164 1645647555 2070992796 1753734556 1932592517 447028558 470974123) := by
  rw [First02Slot0Tail7]
  exact horner_step _ _ _ _ _ First02Slot0Horner8 First02Slot0Cell7
def First02Slot0Tail6 : List WideExact := (word 845560862 0 0 0 0 0 0 0) :: First02Slot0Tail7
theorem First02Slot0Horner6 : horner PinnedGamma First02Slot0Tail6 = (word 926718529 1680694053 414086564 1910476912 1562331896 1990868788 355079965 773780965) := by
  rw [First02Slot0Tail6]
  exact horner_step _ _ _ _ _ First02Slot0Horner7 First02Slot0Cell6
def First02Slot0Tail5 : List WideExact := (word 1356532273 0 0 0 0 0 0 0) :: First02Slot0Tail6
theorem First02Slot0Horner5 : horner PinnedGamma First02Slot0Tail5 = (word 2093027013 766973306 1846222692 1588674498 1937362787 152546110 1537555904 871063301) := by
  rw [First02Slot0Tail5]
  exact horner_step _ _ _ _ _ First02Slot0Horner6 First02Slot0Cell5
def First02Slot0Tail4 : List WideExact := (word 2045592531 0 0 0 0 0 0 0) :: First02Slot0Tail5
theorem First02Slot0Horner4 : horner PinnedGamma First02Slot0Tail4 = (word 1138573522 587843624 2082054053 622296590 1855121420 264629803 1828516537 184777299) := by
  rw [First02Slot0Tail4]
  exact horner_step _ _ _ _ _ First02Slot0Horner5 First02Slot0Cell4
def First02Slot0Tail3 : List WideExact := (word 130744092 0 0 0 0 0 0 0) :: First02Slot0Tail4
theorem First02Slot0Horner3 : horner PinnedGamma First02Slot0Tail3 = (word 688414305 521452764 1907429403 1943286401 1049933464 285100123 311241497 1066708842) := by
  rw [First02Slot0Tail3]
  exact horner_step _ _ _ _ _ First02Slot0Horner4 First02Slot0Cell3
def First02Slot0Tail2 : List WideExact := (word 1253443816 0 0 0 0 0 0 0) :: First02Slot0Tail3
theorem First02Slot0Horner2 : horner PinnedGamma First02Slot0Tail2 = (word 1869629938 1441376168 2012238707 313205188 6479218 28443113 142832972 85564623) := by
  rw [First02Slot0Tail2]
  exact horner_step _ _ _ _ _ First02Slot0Horner3 First02Slot0Cell2
def First02Slot0Tail1 : List WideExact := (word 562587164 0 0 0 0 0 0 0) :: First02Slot0Tail2
theorem First02Slot0Horner1 : horner PinnedGamma First02Slot0Tail1 = (word 904866016 1420782813 2067137289 1497275706 16936350 1551547723 696905342 39558925) := by
  rw [First02Slot0Tail1]
  exact horner_step _ _ _ _ _ First02Slot0Horner2 First02Slot0Cell1
def First02Slot0Tail0 : List WideExact := (word 2107797230 0 0 0 0 0 0 0) :: First02Slot0Tail1
theorem First02Slot0Horner0 : horner PinnedGamma First02Slot0Tail0 = (word 2022502975 500266609 1126891297 1077663485 1677454690 587185973 1682758753 1761254913) := by
  rw [First02Slot0Tail0]
  exact horner_step _ _ _ _ _ First02Slot0Horner1 First02Slot0Cell0
theorem First02Slot0Spine : List.ofFn First02Slot0 = First02Slot0Tail0 := by rfl
attribute [local irreducible] PinnedGamma word
theorem First02Slot0Actual : TwoFoldExtraction.batchedWord
    (LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
      (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2) PinnedGamma
    (AspisR1.childIndex (⟨18985,by omega⟩ : Fin 262144) 0) = (word 2022502975 500266609 1126891297 1077663485 1677454690 587185973 1682758753 1761254913) := by
  rw [first_batched_horner,First02Word0,First02Slot0Spine,First02Slot0Horner0]
#print axioms First02Slot0Actual
end AspisRefine.PinnedArithmetic
