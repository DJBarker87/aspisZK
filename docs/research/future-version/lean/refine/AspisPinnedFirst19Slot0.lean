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
theorem First19Slot0Cell28 : (word 1801274406 354474017 482253957 410055169 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 0 0 0 0 0 0 0 0) = (word 1801274406 354474017 482253957 410055169 0 0 0 0) := by
  exact horner_zero_cell _ _
theorem First19Slot0Cell27 : (word 1444324196 743644530 1096566307 454284240 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1801274406 354474017 482253957 410055169 0 0 0 0) = (word 811708596 1104675572 1529654234 526250748 992253503 2106775695 1791240295 1747505938) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1903300551543483691) 811708596 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4679053644542858740) 1104675572 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2943914363162388178) 1529654234 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3207594838267960822) 526250748 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2958021801177420783) 992253503 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4738462135666740261) 2106775695 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1505089445076785831) 1791240295 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2663446266720806537) 1747505938 2147483647).mpr (by norm_num)
theorem First19Slot0Cell26 : (word 1023876542 1534737528 791152525 877064648 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 811708596 1104675572 1529654234 526250748 992253503 2106775695 1791240295 1747505938) = (word 19929790 2106272777 389867131 51057145 1969444599 824305415 1865127779 316981350) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4953516422317935455) 19929790 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (26219993884151965947) 2106272777 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-310720978305108826) 389867131 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15149604412094064657) 51057145 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1631449805762102047) 1969444599 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20666181366592297496) 824305415 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3086068694925951266) 1865127779 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12952166505422131907) 316981350 2147483647).mpr (by norm_num)
theorem First19Slot0Cell25 : (word 1777492285 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 19929790 2106272777 389867131 51057145 1969444599 824305415 1865127779 316981350) = (word 1457042938 695199374 1485587709 1953088232 386581839 139807976 365085420 1866628609) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (2707433590583672055) 1457042938 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18894545174875215125) 695199374 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2722314728867958616) 1485587709 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12003569615209710839) 1953088232 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2391805634307160116) 386581839 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15083455522796398369) 139807976 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4566164016925652725) 365085420 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7451614980311323984) 1866628609 2147483647).mpr (by norm_num)
theorem First19Slot0Cell24 : (word 432458308 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1457042938 695199374 1485587709 1953088232 386581839 139807976 365085420 1866628609) = (word 937450875 1215497401 141495400 1781035916 100736584 1573515768 545925066 771146853) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-10402567471979885186) 937450875 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19384052461285083823) 1215497401 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (26889143249272151) 141495400 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9817252057028800020) 1781035916 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4976461331522584393) 100736584 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14303692057246964141) 1573515768 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (156610287795003222) 545925066 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10960828005462402660) 771146853 2147483647).mpr (by norm_num)
theorem First19Slot0Cell23 : (word 1281561477 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 937450875 1215497401 141495400 1781035916 100736584 1573515768 545925066 771146853) = (word 1202969973 685124236 1412264233 889326396 787261280 291996595 290177806 1009753826) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-10655166655179431755) 1202969973 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13724946040273276704) 685124236 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3862565239004160408) 1412264233 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10484594711250109580) 889326396 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-5331681003227806047) 787261280 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11962997097631665852) 291996595 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3532119040018023894) 290177806 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9388783715973876937) 1009753826 2147483647).mpr (by norm_num)
theorem First19Slot0Cell22 : (word 44150719 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1202969973 685124236 1412264233 889326396 787261280 291996595 290177806 1009753826) = (word 2064803843 1613525077 81838580 1129920765 1349406997 1720107461 1282879955 725873455) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-2833289385192578205) 2064803843 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14624693755312192858) 1613525077 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2338066092686822529) 81838580 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7985042072731653649) 1129920765 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-603891871421220352) 1349406997 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10959166199813452435) 1720107461 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2635552055704451216) 1282879955 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7911382223594336959) 725873455 2147483647).mpr (by norm_num)
theorem First19Slot0Cell21 : (word 1821627687 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 2064803843 1613525077 81838580 1129920765 1349406997 1720107461 1282879955 725873455) = (word 1118614119 2071486794 21559419 1399634566 1465252648 1456476632 1025879660 335080284) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4194763124637022187) 1118614119 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19376625778642463823) 2071486794 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1249089236303194213) 21559419 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14621884298879696362) 1399634566 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (860071744016666053) 1465252648 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17505556145781054643) 1456476632 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (976463342905032179) 1025879660 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10711083684174108577) 335080284 2147483647).mpr (by norm_num)
theorem First19Slot0Cell20 : (word 428707663 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1118614119 2071486794 21559419 1399634566 1465252648 1456476632 1025879660 335080284) = (word 1118107924 797041930 1938789582 1771240602 295262567 1572696604 1700828471 171899968) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-5057837386482380366) 1118107924 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17226885923918938643) 797041930 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-9158165412141206) 1938789582 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13655307965640486938) 1771240602 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1161897485055483746) 295262567 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15061947214931681208) 1572696604 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-54040077803679860) 1700828471 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9991230365771957780) 171899968 2147483647).mpr (by norm_num)
theorem First19Slot0Cell19 : (word 608701472 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1118107924 797041930 1938789582 1771240602 295262567 1572696604 1700828471 171899968) = (word 400624668 2023231263 838242296 222329028 1772723591 1457548857 1146225483 1174533423) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (469917581832492290) 400624668 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (24276288080626493524) 2023231263 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1852217926414615344) 838242296 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13074058486732534504) 222329028 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2603612783168050551) 1772723591 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17061469534890976747) 1457548857 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2918087639960895692) 1146225483 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12289259470049608812) 1174533423 2147483647).mpr (by norm_num)
theorem First19Slot0Cell18 : (word 1175777297 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 400624668 2023231263 838242296 222329028 1772723591 1457548857 1146225483 1174533423) = (word 1780807606 1013433405 1226939656 365257527 1052981649 148135004 1423252184 2087331935) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-3720161977345618193) 1780807606 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19846391439580638335) 1013433405 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (377772753037910118) 1226939656 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13522007954843614725) 365257527 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2014195421946383949) 1052981649 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16654233583159142895) 148135004 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2902809445140752185) 1423252184 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10039019644134007299) 2087331935 2147483647).mpr (by norm_num)
theorem First19Slot0Cell17 : (word 601461707 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1780807606 1013433405 1226939656 365257527 1052981649 148135004 1423252184 2087331935) = (word 1382705953 1819149446 1087551425 2137129643 762901864 954640270 444518316 535625016) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-3129385056040777372) 1382705953 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22575784810740149033) 1819149446 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3336155615951710218) 1087551425 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11225463352951065542) 2137129643 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (171727726778303102) 762901864 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18209264724409715702) 954640270 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4554491099058877599) 444518316 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9516713336440925311) 535625016 2147483647).mpr (by norm_num)
theorem First19Slot0Cell16 : (word 201354188 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1382705953 1819149446 1087551425 2137129643 762901864 954640270 444518316 535625016) = (word 2023072405 1227226099 21071202 1450345479 1073636031 1896157194 1861757612 2040997895) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-6915573744978641420) 2023072405 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18396107355433322391) 1227226099 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-77968684455590504) 21071202 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12546777576753089679) 1450345479 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2962624822934693399) 1073636031 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14603567524440209779) 1896157194 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-381474253694913459) 1861757612 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11414150291954122135) 2040997895 2147483647).mpr (by norm_num)
theorem First19Slot0Cell15 : (word 992855736 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 2023072405 1227226099 21071202 1450345479 1073636031 1896157194 1861757612 2040997895) = (word 1492185285 1138617846 496854348 265018341 1685262004 1845315650 653844174 1782306550) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-11071109328651294890) 1492185285 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (25415922582796824597) 1138617846 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1226143345099298035) 496854348 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16544945627924329242) 265018341 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2928956197895763201) 1685262004 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21998146962814864389) 1845315650 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-447522259802475250) 653844174 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13322908167457399340) 1782306550 2147483647).mpr (by norm_num)
theorem First19Slot0Cell14 : (word 103595676 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1492185285 1138617846 496854348 265018341 1685262004 1845315650 653844174 1782306550) = (word 1668997497 1591734609 1801962363 431382076 904525758 581862147 41049730 371281732) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-7522285433783062790) 1668997497 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17726200375429543592) 1591734609 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (194087937435283349) 1801962363 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13303819254835252217) 431382076 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2536863761766844404) 904525758 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16221604328386925726) 581862147 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1632330447866558136) 41049730 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10411939987424806592) 371281732 2147483647).mpr (by norm_num)
theorem First19Slot0Cell13 : (word 26606344 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1668997497 1591734609 1801962363 431382076 904525758 581862147 41049730 371281732) = (word 481882021 383803797 104373580 1843965211 1478201306 452735988 944285941 498276341) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1855744225203131536) 481882021 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14119525110473498371) 383803797 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3783661168002078137) 104373580 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9325048373555116268) 1843965211 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1614998832490761751) 1478201306 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11844646634748833082) 452735988 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4212796045099987351) 944285941 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7939324574059383982) 498276341 2147483647).mpr (by norm_num)
theorem First19Slot0Cell12 : (word 1237111476 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 481882021 383803797 104373580 1843965211 1478201306 452735988 944285941 498276341) = (word 1618822577 23980246 1368895547 2123326048 261817538 389561226 152647740 274710732) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-5232815566867486268) 1618822577 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14686177645055334223) 23980246 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1465310625808517051) 1368895547 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8985380350665059002) 2123326048 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-353916841045934146) 261817538 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9920519373080933354) 389561226 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (402817857306166994) 152647740 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8032831490056981870) 274710732 2147483647).mpr (by norm_num)
theorem First19Slot0Cell11 : (word 926044248 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1618822577 23980246 1368895547 2123326048 261817538 389561226 152647740 274710732) = (word 558698919 77785247 1822887937 1149361743 2049635213 586187717 964915987 1843759759) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-3310626683044725629) 558698919 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13501272028554369499) 77785247 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2334926511990663532) 1822887937 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7361173753045292352) 1149361743 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (636482589158307960) 2049635213 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8896566260201069570) 586187717 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (713422245631248274) 964915987 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8624172078394186990) 1843759759 2147483647).mpr (by norm_num)
theorem First19Slot0Cell10 : (word 1495141490 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 558698919 77785247 1822887937 1149361743 2049635213 586187717 964915987 1843759759) = (word 256124142 1021079983 1482923333 1966490276 1047347284 236958321 772992242 1878602485) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4934468501978372390) 256124142 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (23235050757583895180) 1021079983 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3630539422071461000) 1482923333 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11628975867206658754) 1966490276 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-790062406664782982) 1047347284 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15444858917396504504) 236958321 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4891562127632779588) 772992242 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11718682261270754328) 1878602485 2147483647).mpr (by norm_num)
theorem First19Slot0Cell9 : (word 4725508 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 256124142 1021079983 1482923333 1966490276 1047347284 236958321 772992242 1878602485) = (word 1330308555 1159433135 883967122 575112404 1744231639 667880752 977744031 1351636084) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-10910876408450296224) 1330308555 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22140966006317810974) 1159433135 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-659565668902976631) 883967122 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11178469610259461901) 575112404 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-6218452563624222677) 1744231639 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15251446017908736635) 667880752 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (654104705749712664) 977744031 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11811154399084742592) 1351636084 2147483647).mpr (by norm_num)
theorem First19Slot0Cell8 : (word 292840761 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1330308555 1159433135 883967122 575112404 1744231639 667880752 977744031 1351636084) = (word 1224198160 1451477359 700942281 1406044690 993521000 1949675454 1033743401 1352771925) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-2892935284767108430) 1224198160 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19178912707456887407) 1451477359 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3166096383411687427) 700942281 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11722327773202768911) 1406044690 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (336440609644568449) 993521000 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15484694848135253987) 1949675454 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3804211298943049758) 1033743401 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9400314363471489308) 1352771925 2147483647).mpr (by norm_num)
theorem First19Slot0Cell7 : (word 2052184665 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1224198160 1451477359 700942281 1406044690 993521000 1949675454 1033743401 1352771925) = (word 2072487734 1130926385 1618025232 1679318057 1277925748 1660935194 131979581 1644229863) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-9317798018169792747) 2072487734 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21185856505209028784) 1130926385 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1725538823547008025) 1618025232 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14643880016377894291) 1679318057 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3886881978157527401) 1277925748 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17781809992818786339) 1660935194 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-402261186310564333) 131979581 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12449480341351437331) 1644229863 2147483647).mpr (by norm_num)
theorem First19Slot0Cell6 : (word 1537540470 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 2072487734 1130926385 1618025232 1679318057 1277925748 1660935194 131979581 1644229863) = (word 1439617103 2138315487 286512204 1011517967 886778787 5861814 307630333 1143582147) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-9686976251148047495) 1439617103 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21547409595361955105) 2138315487 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (637228011181313356) 286512204 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14733674692914805736) 1011517967 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3669831981678009055) 886778787 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17629235036140745209) 5861814 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1049585493227098137) 307630333 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14003003816778160689) 1143582147 2147483647).mpr (by norm_num)
theorem First19Slot0Cell5 : (word 1279281994 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1439617103 2138315487 286512204 1011517967 886778787 5861814 307630333 1143582147) = (word 1494948537 918675736 1891806538 2136204131 417685342 265447880 565308166 787391376) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-6922049398692431555) 1494948537 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13524940241237796378) 918675736 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (188148603347913978) 1891806538 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9518469968927332191) 2136204131 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3762748580883509461) 417685342 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12661757560880314096) 265447880 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-10894920562813755) 565308166 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7395161523245341468) 787391376 2147483647).mpr (by norm_num)
theorem First19Slot0Cell4 : (word 309769849 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1494948537 918675736 1891806538 2136204131 417685342 265447880 565308166 787391376) = (word 248364025 2101061579 215237164 798745402 392479199 785586830 1823591898 1338742879) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4300498417057358585) 248364025 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20038944632016102358) 2101061579 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2119579431537196453) 215237164 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10362228161638290431) 798745402 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-985153129769291526) 392479199 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14009704845867100642) 785586830 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1770508292050490888) 1823591898 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11065887252548140214) 1338742879 2147483647).mpr (by norm_num)
theorem First19Slot0Cell3 : (word 574513339 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 248364025 2101061579 215237164 798745402 392479199 785586830 1823591898 1338742879) = (word 501453486 1248404602 668454096 1040561381 880821130 1946123385 2012151359 268816830) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-6897254450418449550) 501453486 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20015580558839899013) 1248404602 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2663174573263762651) 668454096 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11511575894531705425) 1040561381 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4314044214989200318) 880821130 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16765486028284332808) 1946123385 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-274806578281997183) 2012151359 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8682688308960533429) 268816830 2147483647).mpr (by norm_num)
theorem First19Slot0Cell2 : (word 245236172 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 501453486 1248404602 668454096 1040561381 880821130 1946123385 2012151359 268816830) = (word 2143451480 18665321 1911882660 803480313 1321591874 1759171003 1795526704 1796098866) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-969929204127876021) 2143451480 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21425732549180510956) 18665321 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (75634414613928306) 1911882660 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13435355267843502617) 803480313 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1432117269529761311) 1321591874 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16541137331311015985) 1759171003 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1766000972955475746) 1795526704 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10409777876544020362) 1796098866 2147483647).mpr (by norm_num)
theorem First19Slot0Cell1 : (word 1620385370 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 2143451480 18665321 1911882660 803480313 1321591874 1759171003 1795526704 1796098866) = (word 209575171 1332208007 732136538 1677559465 1422241270 2010968353 1988120214 1008476695) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-1578148299183273972) 209575171 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (28176277807778456254) 1332208007 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4297754661933949481) 732136538 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15154078910647456177) 1677559465 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3322446714191627928) 1422241270 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21354041809652373847) 2010968353 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5720996085132308308) 1988120214 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13725069495136527899) 1008476695 2147483647).mpr (by norm_num)
theorem First19Slot0Cell0 : (word 1983801668 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 209575171 1332208007 732136538 1677559465 1422241270 2010968353 1988120214 1008476695) = (word 865679141 923476199 1721512898 1858398368 209659517 1355086710 718297663 268247395) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-6947102783213708928) 865679141 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (25721896097703399537) 923476199 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1160968117131321225) 1721512898 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15926881855030532938) 1858398368 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2200871445316941740) 209659517 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19226580105520212472) 1355086710 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (811712535400597951) 718297663 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13346908275678487719) 268247395 2147483647).mpr (by norm_num)
def First19Slot0Tail29 : List WideExact := []
theorem First19Slot0Horner29 : horner PinnedGamma First19Slot0Tail29 = (word 0 0 0 0 0 0 0 0) := by rfl
def First19Slot0Tail28 : List WideExact := (word 1801274406 354474017 482253957 410055169 0 0 0 0) :: First19Slot0Tail29
theorem First19Slot0Horner28 : horner PinnedGamma First19Slot0Tail28 = (word 1801274406 354474017 482253957 410055169 0 0 0 0) := by
  rw [First19Slot0Tail28]
  exact horner_step _ _ _ _ _ First19Slot0Horner29 First19Slot0Cell28
def First19Slot0Tail27 : List WideExact := (word 1444324196 743644530 1096566307 454284240 0 0 0 0) :: First19Slot0Tail28
theorem First19Slot0Horner27 : horner PinnedGamma First19Slot0Tail27 = (word 811708596 1104675572 1529654234 526250748 992253503 2106775695 1791240295 1747505938) := by
  rw [First19Slot0Tail27]
  exact horner_step _ _ _ _ _ First19Slot0Horner28 First19Slot0Cell27
def First19Slot0Tail26 : List WideExact := (word 1023876542 1534737528 791152525 877064648 0 0 0 0) :: First19Slot0Tail27
theorem First19Slot0Horner26 : horner PinnedGamma First19Slot0Tail26 = (word 19929790 2106272777 389867131 51057145 1969444599 824305415 1865127779 316981350) := by
  rw [First19Slot0Tail26]
  exact horner_step _ _ _ _ _ First19Slot0Horner27 First19Slot0Cell26
def First19Slot0Tail25 : List WideExact := (word 1777492285 0 0 0 0 0 0 0) :: First19Slot0Tail26
theorem First19Slot0Horner25 : horner PinnedGamma First19Slot0Tail25 = (word 1457042938 695199374 1485587709 1953088232 386581839 139807976 365085420 1866628609) := by
  rw [First19Slot0Tail25]
  exact horner_step _ _ _ _ _ First19Slot0Horner26 First19Slot0Cell25
def First19Slot0Tail24 : List WideExact := (word 432458308 0 0 0 0 0 0 0) :: First19Slot0Tail25
theorem First19Slot0Horner24 : horner PinnedGamma First19Slot0Tail24 = (word 937450875 1215497401 141495400 1781035916 100736584 1573515768 545925066 771146853) := by
  rw [First19Slot0Tail24]
  exact horner_step _ _ _ _ _ First19Slot0Horner25 First19Slot0Cell24
def First19Slot0Tail23 : List WideExact := (word 1281561477 0 0 0 0 0 0 0) :: First19Slot0Tail24
theorem First19Slot0Horner23 : horner PinnedGamma First19Slot0Tail23 = (word 1202969973 685124236 1412264233 889326396 787261280 291996595 290177806 1009753826) := by
  rw [First19Slot0Tail23]
  exact horner_step _ _ _ _ _ First19Slot0Horner24 First19Slot0Cell23
def First19Slot0Tail22 : List WideExact := (word 44150719 0 0 0 0 0 0 0) :: First19Slot0Tail23
theorem First19Slot0Horner22 : horner PinnedGamma First19Slot0Tail22 = (word 2064803843 1613525077 81838580 1129920765 1349406997 1720107461 1282879955 725873455) := by
  rw [First19Slot0Tail22]
  exact horner_step _ _ _ _ _ First19Slot0Horner23 First19Slot0Cell22
def First19Slot0Tail21 : List WideExact := (word 1821627687 0 0 0 0 0 0 0) :: First19Slot0Tail22
theorem First19Slot0Horner21 : horner PinnedGamma First19Slot0Tail21 = (word 1118614119 2071486794 21559419 1399634566 1465252648 1456476632 1025879660 335080284) := by
  rw [First19Slot0Tail21]
  exact horner_step _ _ _ _ _ First19Slot0Horner22 First19Slot0Cell21
def First19Slot0Tail20 : List WideExact := (word 428707663 0 0 0 0 0 0 0) :: First19Slot0Tail21
theorem First19Slot0Horner20 : horner PinnedGamma First19Slot0Tail20 = (word 1118107924 797041930 1938789582 1771240602 295262567 1572696604 1700828471 171899968) := by
  rw [First19Slot0Tail20]
  exact horner_step _ _ _ _ _ First19Slot0Horner21 First19Slot0Cell20
def First19Slot0Tail19 : List WideExact := (word 608701472 0 0 0 0 0 0 0) :: First19Slot0Tail20
theorem First19Slot0Horner19 : horner PinnedGamma First19Slot0Tail19 = (word 400624668 2023231263 838242296 222329028 1772723591 1457548857 1146225483 1174533423) := by
  rw [First19Slot0Tail19]
  exact horner_step _ _ _ _ _ First19Slot0Horner20 First19Slot0Cell19
def First19Slot0Tail18 : List WideExact := (word 1175777297 0 0 0 0 0 0 0) :: First19Slot0Tail19
theorem First19Slot0Horner18 : horner PinnedGamma First19Slot0Tail18 = (word 1780807606 1013433405 1226939656 365257527 1052981649 148135004 1423252184 2087331935) := by
  rw [First19Slot0Tail18]
  exact horner_step _ _ _ _ _ First19Slot0Horner19 First19Slot0Cell18
def First19Slot0Tail17 : List WideExact := (word 601461707 0 0 0 0 0 0 0) :: First19Slot0Tail18
theorem First19Slot0Horner17 : horner PinnedGamma First19Slot0Tail17 = (word 1382705953 1819149446 1087551425 2137129643 762901864 954640270 444518316 535625016) := by
  rw [First19Slot0Tail17]
  exact horner_step _ _ _ _ _ First19Slot0Horner18 First19Slot0Cell17
def First19Slot0Tail16 : List WideExact := (word 201354188 0 0 0 0 0 0 0) :: First19Slot0Tail17
theorem First19Slot0Horner16 : horner PinnedGamma First19Slot0Tail16 = (word 2023072405 1227226099 21071202 1450345479 1073636031 1896157194 1861757612 2040997895) := by
  rw [First19Slot0Tail16]
  exact horner_step _ _ _ _ _ First19Slot0Horner17 First19Slot0Cell16
def First19Slot0Tail15 : List WideExact := (word 992855736 0 0 0 0 0 0 0) :: First19Slot0Tail16
theorem First19Slot0Horner15 : horner PinnedGamma First19Slot0Tail15 = (word 1492185285 1138617846 496854348 265018341 1685262004 1845315650 653844174 1782306550) := by
  rw [First19Slot0Tail15]
  exact horner_step _ _ _ _ _ First19Slot0Horner16 First19Slot0Cell15
def First19Slot0Tail14 : List WideExact := (word 103595676 0 0 0 0 0 0 0) :: First19Slot0Tail15
theorem First19Slot0Horner14 : horner PinnedGamma First19Slot0Tail14 = (word 1668997497 1591734609 1801962363 431382076 904525758 581862147 41049730 371281732) := by
  rw [First19Slot0Tail14]
  exact horner_step _ _ _ _ _ First19Slot0Horner15 First19Slot0Cell14
def First19Slot0Tail13 : List WideExact := (word 26606344 0 0 0 0 0 0 0) :: First19Slot0Tail14
theorem First19Slot0Horner13 : horner PinnedGamma First19Slot0Tail13 = (word 481882021 383803797 104373580 1843965211 1478201306 452735988 944285941 498276341) := by
  rw [First19Slot0Tail13]
  exact horner_step _ _ _ _ _ First19Slot0Horner14 First19Slot0Cell13
def First19Slot0Tail12 : List WideExact := (word 1237111476 0 0 0 0 0 0 0) :: First19Slot0Tail13
theorem First19Slot0Horner12 : horner PinnedGamma First19Slot0Tail12 = (word 1618822577 23980246 1368895547 2123326048 261817538 389561226 152647740 274710732) := by
  rw [First19Slot0Tail12]
  exact horner_step _ _ _ _ _ First19Slot0Horner13 First19Slot0Cell12
def First19Slot0Tail11 : List WideExact := (word 926044248 0 0 0 0 0 0 0) :: First19Slot0Tail12
theorem First19Slot0Horner11 : horner PinnedGamma First19Slot0Tail11 = (word 558698919 77785247 1822887937 1149361743 2049635213 586187717 964915987 1843759759) := by
  rw [First19Slot0Tail11]
  exact horner_step _ _ _ _ _ First19Slot0Horner12 First19Slot0Cell11
def First19Slot0Tail10 : List WideExact := (word 1495141490 0 0 0 0 0 0 0) :: First19Slot0Tail11
theorem First19Slot0Horner10 : horner PinnedGamma First19Slot0Tail10 = (word 256124142 1021079983 1482923333 1966490276 1047347284 236958321 772992242 1878602485) := by
  rw [First19Slot0Tail10]
  exact horner_step _ _ _ _ _ First19Slot0Horner11 First19Slot0Cell10
def First19Slot0Tail9 : List WideExact := (word 4725508 0 0 0 0 0 0 0) :: First19Slot0Tail10
theorem First19Slot0Horner9 : horner PinnedGamma First19Slot0Tail9 = (word 1330308555 1159433135 883967122 575112404 1744231639 667880752 977744031 1351636084) := by
  rw [First19Slot0Tail9]
  exact horner_step _ _ _ _ _ First19Slot0Horner10 First19Slot0Cell9
def First19Slot0Tail8 : List WideExact := (word 292840761 0 0 0 0 0 0 0) :: First19Slot0Tail9
theorem First19Slot0Horner8 : horner PinnedGamma First19Slot0Tail8 = (word 1224198160 1451477359 700942281 1406044690 993521000 1949675454 1033743401 1352771925) := by
  rw [First19Slot0Tail8]
  exact horner_step _ _ _ _ _ First19Slot0Horner9 First19Slot0Cell8
def First19Slot0Tail7 : List WideExact := (word 2052184665 0 0 0 0 0 0 0) :: First19Slot0Tail8
theorem First19Slot0Horner7 : horner PinnedGamma First19Slot0Tail7 = (word 2072487734 1130926385 1618025232 1679318057 1277925748 1660935194 131979581 1644229863) := by
  rw [First19Slot0Tail7]
  exact horner_step _ _ _ _ _ First19Slot0Horner8 First19Slot0Cell7
def First19Slot0Tail6 : List WideExact := (word 1537540470 0 0 0 0 0 0 0) :: First19Slot0Tail7
theorem First19Slot0Horner6 : horner PinnedGamma First19Slot0Tail6 = (word 1439617103 2138315487 286512204 1011517967 886778787 5861814 307630333 1143582147) := by
  rw [First19Slot0Tail6]
  exact horner_step _ _ _ _ _ First19Slot0Horner7 First19Slot0Cell6
def First19Slot0Tail5 : List WideExact := (word 1279281994 0 0 0 0 0 0 0) :: First19Slot0Tail6
theorem First19Slot0Horner5 : horner PinnedGamma First19Slot0Tail5 = (word 1494948537 918675736 1891806538 2136204131 417685342 265447880 565308166 787391376) := by
  rw [First19Slot0Tail5]
  exact horner_step _ _ _ _ _ First19Slot0Horner6 First19Slot0Cell5
def First19Slot0Tail4 : List WideExact := (word 309769849 0 0 0 0 0 0 0) :: First19Slot0Tail5
theorem First19Slot0Horner4 : horner PinnedGamma First19Slot0Tail4 = (word 248364025 2101061579 215237164 798745402 392479199 785586830 1823591898 1338742879) := by
  rw [First19Slot0Tail4]
  exact horner_step _ _ _ _ _ First19Slot0Horner5 First19Slot0Cell4
def First19Slot0Tail3 : List WideExact := (word 574513339 0 0 0 0 0 0 0) :: First19Slot0Tail4
theorem First19Slot0Horner3 : horner PinnedGamma First19Slot0Tail3 = (word 501453486 1248404602 668454096 1040561381 880821130 1946123385 2012151359 268816830) := by
  rw [First19Slot0Tail3]
  exact horner_step _ _ _ _ _ First19Slot0Horner4 First19Slot0Cell3
def First19Slot0Tail2 : List WideExact := (word 245236172 0 0 0 0 0 0 0) :: First19Slot0Tail3
theorem First19Slot0Horner2 : horner PinnedGamma First19Slot0Tail2 = (word 2143451480 18665321 1911882660 803480313 1321591874 1759171003 1795526704 1796098866) := by
  rw [First19Slot0Tail2]
  exact horner_step _ _ _ _ _ First19Slot0Horner3 First19Slot0Cell2
def First19Slot0Tail1 : List WideExact := (word 1620385370 0 0 0 0 0 0 0) :: First19Slot0Tail2
theorem First19Slot0Horner1 : horner PinnedGamma First19Slot0Tail1 = (word 209575171 1332208007 732136538 1677559465 1422241270 2010968353 1988120214 1008476695) := by
  rw [First19Slot0Tail1]
  exact horner_step _ _ _ _ _ First19Slot0Horner2 First19Slot0Cell1
def First19Slot0Tail0 : List WideExact := (word 1983801668 0 0 0 0 0 0 0) :: First19Slot0Tail1
theorem First19Slot0Horner0 : horner PinnedGamma First19Slot0Tail0 = (word 865679141 923476199 1721512898 1858398368 209659517 1355086710 718297663 268247395) := by
  rw [First19Slot0Tail0]
  exact horner_step _ _ _ _ _ First19Slot0Horner1 First19Slot0Cell0
theorem First19Slot0Spine : List.ofFn First19Slot0 = First19Slot0Tail0 := by rfl
attribute [local irreducible] PinnedGamma word
theorem First19Slot0Actual : TwoFoldExtraction.batchedWord
    (LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
      (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2) PinnedGamma
    (AspisR1.childIndex (⟨165038,by omega⟩ : Fin 262144) 0) = (word 865679141 923476199 1721512898 1858398368 209659517 1355086710 718297663 268247395) := by
  rw [first_batched_horner,First19Word0,First19Slot0Spine,First19Slot0Horner0]
#print axioms First19Slot0Actual
end AspisRefine.PinnedArithmetic
