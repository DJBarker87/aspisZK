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
theorem First00Slot2Cell28 : (word 1865633615 945347994 1517871896 327029392 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 0 0 0 0 0 0 0 0) = (word 1865633615 945347994 1517871896 327029392 0 0 0 0) := by
  exact horner_zero_cell _ _
theorem First00Slot2Cell27 : (word 1120806679 1105945918 1377623905 1039550567 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1865633615 945347994 1517871896 327029392 0 0 0 0) = (word 2002692414 227267851 1584160579 1481562242 769390838 645162599 361013295 269203581) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (4222847420677588616) 2002692414 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8944636392790056504) 227267851 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4011620119138801862) 1584160579 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5010151537595356147) 1481562242 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3350126882247926697) 769390838 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7655851727017889083) 645162599 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3538565262591499127) 361013295 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4569795499723677413) 269203581 2147483647).mpr (by norm_num)
theorem First00Slot2Cell26 : (word 325305344 2024518767 710427312 243100611 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 2002692414 227267851 1584160579 1481562242 769390838 645162599 361013295 269203581) = (word 1203312762 731955269 1224900088 1722193203 1039515971 192760393 1205884873 1270935356) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (433041051430954853) 1203312762 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15489526934231386854) 731955269 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4488600630044987644) 1224900088 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8993897403551914271) 1722193203 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3364550458580610977) 1039515971 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11113309316735072868) 192760393 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3236344899042065077) 1205884873 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9020049858385780766) 1270935356 2147483647).mpr (by norm_num)
theorem First00Slot2Cell25 : (word 9487069 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1203312762 731955269 1224900088 1722193203 1039515971 192760393 1205884873 1270935356) = (word 1297482246 1593705017 1088698440 1716023195 1847680650 618686417 1593889274 1161796612) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4811843957025392845) 1297482246 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21720120471058597178) 1593705017 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2492972077790959229) 1088698440 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10999849027666300615) 1716023195 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-529599828773804283) 1847680650 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15464074343753550960) 618686417 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2476049634427366894) 1593889274 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10575896522815526989) 1161796612 2147483647).mpr (by norm_num)
theorem First00Slot2Cell24 : (word 2028822132 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1297482246 1593705017 1088698440 1716023195 1847680650 618686417 1593889274 1161796612) = (word 295172651 860456672 913367641 510955789 208490017 39709589 1371166275 373212121) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4051133120579567004) 295172651 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (25982690390087526492) 860456672 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3239645203157864973) 913367641 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15030350574007058589) 510955789 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (238277791325371738) 208490017 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19518741990204041911) 39709589 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3452957402119510358) 1371166275 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12641974001034076951) 373212121 2147483647).mpr (by norm_num)
theorem First00Slot2Cell23 : (word 1082438912 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 295172651 860456672 913367641 510955789 208490017 39709589 1371166275 373212121) = (word 1675250011 1365764895 1476587158 1876110301 84910838 477056526 1389215497 2110427144) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1756896211255085508) 1675250011 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14235831606006267973) 1365764895 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1663204271939200932) 1476587158 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6191950763614713609) 1876110301 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1556267326605472047) 84910838 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10101851232316249523) 477056526 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2782500696020411329) 1389215497 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5183123791142600903) 2110427144 2147483647).mpr (by norm_num)
theorem First00Slot2Cell22 : (word 1874661514 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1675250011 1365764895 1476587158 1876110301 84910838 477056526 1389215497 2110427144) = (word 1293227820 269131178 1115882948 313783039 1336831398 193609425 1379721669 1794358811) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-9946152824982945337) 1293227820 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (26047846744153229422) 269131178 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-681571713138433666) 1115882948 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13140021109921315795) 313783039 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4587473555582459023) 1336831398 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20260635989828027552) 193609425 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (518229258277659710) 1379721669 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12871039975637221573) 1794358811 2147483647).mpr (by norm_num)
theorem First00Slot2Cell21 : (word 109736769 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1293227820 269131178 1115882948 313783039 1336831398 193609425 1379721669 1794358811) = (word 679916949 1771842432 875589633 1554739699 779765435 1356255549 1240877927 46049779) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-1630945818409482561) 679916949 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20161810980109673205) 1771842432 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4052320463311271941) 875589633 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9562004583619055854) 1554739699 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1571060689309480956) 779765435 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15151944994480834007) 1356255549 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5001625262771903500) 1240877927 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8366288395437644801) 46049779 2147483647).mpr (by norm_num)
theorem First00Slot2Cell20 : (word 1155834426 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 679916949 1771842432 875589633 1554739699 779765435 1356255549 1240877927 46049779) = (word 725935400 829659638 980821960 770051180 373472060 1235056370 586529842 1281695689) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-2412342927696486558) 725935400 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18922008338348811593) 829659638 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (31723630141685462) 980821960 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12494597350550575163) 770051180 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-333743678054588557) 373472060 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14647514814542290099) 1235056370 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (781991849073137999) 586529842 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10220038693565718961) 1281695689 2147483647).mpr (by norm_num)
theorem First00Slot2Cell19 : (word 1034655373 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 725935400 829659638 980821960 770051180 373472060 1235056370 586529842 1281695689) = (word 1489437413 1896216347 12430257 1068001504 1452828942 656730086 829220625 134869435) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-6833946599304650918) 1489437413 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15137668171548220697) 1896216347 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1533710473960139061) 12430257 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9296884515590771315) 1068001504 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3672116437708415501) 1452828942 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12304975427022932986) 656730086 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (159289619672798448) 829220625 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8683021802299546899) 134869435 2147483647).mpr (by norm_num)
theorem First00Slot2Cell18 : (word 994259979 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1489437413 1896216347 12430257 1068001504 1452828942 656730086 829220625 134869435) = (word 235953661 1141047259 1341271218 566953474 839484849 563008319 1836241620 2048860760) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-1438894322635222140) 235953661 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14133061012042911648) 1141047259 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2381558936367541818) 1341271218 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11058604649398069587) 566953474 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1302199653774972498) 839484849 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12660159745297677008) 563008319 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1405113863626744730) 1836241620 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7567825385888579624) 2048860760 2147483647).mpr (by norm_num)
theorem First00Slot2Cell17 : (word 893886765 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 235953661 1141047259 1341271218 566953474 839484849 563008319 1836241620 2048860760) = (word 1830801867 1662981089 219548911 344042312 726034602 2098149985 628205810 1046051008) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-5446718857885706832) 1830801867 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (24407473318628527239) 1662981089 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (66142410647803031) 219548911 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11552484935472010135) 344042312 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2948684216291945981) 726034602 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18181338964171754355) 2098149985 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3162534401605795937) 628205810 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10292802867436369253) 1046051008 2147483647).mpr (by norm_num)
theorem First00Slot2Cell16 : (word 1038196666 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1830801867 1662981089 219548911 344042312 726034602 2098149985 628205810 1046051008) = (word 1004840782 781486785 1066637256 211347512 1877499845 58501699 11187588 120136614) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-6075097147479240538) 1004840782 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14655108223922715693) 781486785 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1366373768980577487) 1066637256 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12579692585652637874) 211347512 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2120428108539302903) 1877499845 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15146848625794209050) 58501699 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-255239755116033043) 11187588 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9175994523337737942) 120136614 2147483647).mpr (by norm_num)
theorem First00Slot2Cell15 : (word 1202554491 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1004840782 781486785 1066637256 211347512 1877499845 58501699 11187588 120136614) = (word 749418003 464443794 903248443 930435232 624922767 523581289 2075702813 270439722) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (3717181326260898977) 749418003 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9625908224075147393) 464443794 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5798777020471291974) 903248443 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6596754713631034803) 930435232 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3727223580292549724) 624922767 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7140242735055158664) 523581289 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5176532291916872890) 2075702813 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5107883682515444446) 270439722 2147483647).mpr (by norm_num)
theorem First00Slot2Cell14 : (word 370902014 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 749418003 464443794 903248443 930435232 624922767 523581289 2075702813 270439722) = (word 1251650081 261715477 334427912 351562538 597630044 1962657194 587299375 1636300159) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (3198531704236260058) 1251650081 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19586693181233013432) 261715477 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3374020003912817765) 334427912 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9215638035912941369) 351562538 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4593755449695568863) 597630044 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13631817634354815444) 1962657194 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3919847975718045760) 587299375 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7579675376333824077) 1636300159 2147483647).mpr (by norm_num)
theorem First00Slot2Cell13 : (word 1660004669 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1251650081 261715477 334427912 351562538 597630044 1962657194 587299375 1636300159) = (word 672865177 1400006117 462605214 470483721 1817515341 745962649 1243244026 308888320) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-8490452336512899472) 672865177 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13579092228743963907) 1400006117 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1939783376853939961) 462605214 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9913527196471994907) 470483721 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3221633426150905249) 1817515341 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12522801840252952765) 745962649 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-473649264669499143) 1243244026 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8526857768768785169) 308888320 2147483647).mpr (by norm_num)
theorem First00Slot2Cell12 : (word 772220308 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 672865177 1400006117 462605214 470483721 1817515341 745962649 1243244026 308888320) = (word 1324254512 672177254 1707574471 942470500 2101087299 938742672 1873677090 1872236082) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1370699415469366650) 1324254512 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16161087732498640141) 672177254 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3373927493837935211) 1707574471 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10663420729765448722) 942470500 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2635663549578643506) 2101087299 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12782997581955820136) 938742672 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3826260714830091120) 1873677090 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7390489849749796728) 1872236082 2147483647).mpr (by norm_num)
theorem First00Slot2Cell11 : (word 1270770109 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1324254512 672177254 1707574471 942470500 2101087299 938742672 1873677090 1872236082) = (word 1419146296 1666390130 1311191933 120151879 1379323741 1095615254 1909109184 758372976) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-2305342806239812004) 1419146296 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (29035952678506217006) 1666390130 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4788663488572404568) 1311191933 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15232624472098803907) 120151879 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1892603180151148092) 1379323741 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21209953303212587715) 1095615254 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6262765660405174624) 1909109184 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13338738322809973443) 758372976 2147483647).mpr (by norm_num)
theorem First00Slot2Cell10 : (word 1493539531 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1419146296 1666390130 1311191933 120151879 1379323741 1095615254 1909109184 758372976) = (word 989649285 1082662612 805861565 1981941572 1087446974 112333356 815387582 1368976042) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (3748930029681056133) 989649285 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (23506308481626521796) 1082662612 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4323302428847476590) 805861565 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13600638048720367300) 1981941572 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4290550623452720543) 1087446974 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19002590958530628240) 112333356 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6033544210460895937) 815387582 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9893053844194232972) 1368976042 2147483647).mpr (by norm_num)
theorem First00Slot2Cell9 : (word 497010728 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 989649285 1082662612 805861565 1981941572 1087446974 112333356 815387582 1368976042) = (word 1154617991 86069037 442931639 68658694 1226452181 1311196103 1523554050 1207327338) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-8619313318482544095) 1154617991 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19409631193709647281) 86069037 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (689348442325285940) 442931639 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10750565838625196204) 68658694 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3490653760525647094) 1226452181 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14236718944047155934) 1311196103 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (426046304523409740) 1523554050 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10326456085977266230) 1207327338 2147483647).mpr (by norm_num)
theorem First00Slot2Cell8 : (word 33990244 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1154617991 86069037 442931639 68658694 1226452181 1311196103 1523554050 1207327338) = (word 1244229031 718879662 925469938 506513208 1741545678 1042184675 473327576 372045887) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-941759259722577979) 1244229031 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17078990320652236096) 718879662 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2406159267366224572) 925469938 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9978770955896969365) 506513208 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2555435404855634658) 1741545678 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13773578404124381366) 1042184675 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3486622658394617388) 473327576 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7661948984721902650) 372045887 2147483647).mpr (by norm_num)
theorem First00Slot2Cell7 : (word 542693320 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1244229031 718879662 925469938 506513208 1741545678 1042184675 473327576 372045887) = (word 346446103 1703633163 1390829202 1486810222 971558078 1991488698 1261979972 694677005) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (873271777267638523) 346446103 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13755740718419080814) 1703633163 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4042496432663606373) 1390829202 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9812320811510804696) 1486810222 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2878782210087965288) 971558078 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10893831977947258826) 1991488698 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3930102691843488285) 1261979972 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7788618941470504633) 694677005 2147483647).mpr (by norm_num)
theorem First00Slot2Cell6 : (word 1005200449 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 346446103 1703633163 1390829202 1486810222 971558078 1991488698 1261979972 694677005) = (word 146295437 238280060 2024966704 987134873 849973691 1011632850 396638257 1646548076) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-5502616997760680815) 146295437 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22878343636303705298) 238280060 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1317519131380804728) 2024966704 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14718302103002064902) 987134873 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2758912110632316511) 849973691 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17409422104995489914) 1011632850 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (937538749474970404) 396638257 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12815741827050045909) 1646548076 2147483647).mpr (by norm_num)
theorem First00Slot2Cell5 : (word 495265836 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 146295437 238280060 2024966704 987134873 849973691 1011632850 396638257 1646548076) = (word 1833408006 1737863756 2118561750 487588538 1526636079 780256728 600182448 302547666) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-6931610059974925496) 1833408006 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18452839982657331684) 1737863756 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-149639954791796395) 2118561750 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9338745473870871465) 487588538 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4100592066477747275) 1526636079 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12416601169703502817) 780256728 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2213817029454196984) 600182448 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10474000993444053502) 302547666 2147483647).mpr (by norm_num)
theorem First00Slot2Cell4 : (word 1632387178 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1833408006 1737863756 2118561750 487588538 1526636079 780256728 600182448 302547666) = (word 1422271979 1983721373 1526451238 1334330164 612003463 754324266 833441132 304710186) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (4592126272788832483) 1422271979 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19625237295340682475) 1983721373 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5951886420372691409) 1526451238 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12284604498756822473) 1334330164 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4202563268009880697) 612003463 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15558382512028851770) 754324266 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6498782369209429287) 833441132 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10008350973122045386) 304710186 2147483647).mpr (by norm_num)
theorem First00Slot2Cell3 : (word 1328526297 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1422271979 1983721373 1526451238 1334330164 612003463 754324266 833441132 304710186) = (word 379589702 120395252 665742644 1154013073 1039263198 373911049 1814004290 471473799) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-824459101730621787) 379589702 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19255539612755050348) 120395252 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1905449072279119240) 665742644 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11875763383584847822) 1154013073 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (299396091577798541) 1039263198 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15303056839995468746) 373911049 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2396878378655853027) 1814004290 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10139970024822623358) 471473799 2147483647).mpr (by norm_num)
theorem First00Slot2Cell2 : (word 1667217854 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 379589702 120395252 665742644 1154013073 1039263198 373911049 1814004290 471473799) = (word 720265867 321030423 1703395879 1943717023 1932390130 786329179 1228574740 970970346) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (604854085751186271) 720265867 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18181433964923694426) 321030423 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3052227620957610100) 1703395879 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8534358451893731591) 1943717023 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3152402839203922838) 1932390130 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11905412727858619072) 786329179 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3250864540660778989) 1228574740 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7435542915448774435) 970970346 2147483647).mpr (by norm_num)
theorem First00Slot2Cell1 : (word 1313740949 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 720265867 321030423 1703395879 1943717023 1932390130 786329179 1228574740 970970346) = (word 1872789181 1132873501 1435972222 1172814838 2126873172 1456602251 1236553968 42122562) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-3219399431069912014) 1872789181 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (24332666949320853441) 1132873501 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3963617223755694275) 1435972222 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12945599226407532579) 1172814838 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1060795080510806866) 2126873172 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15828334117830715519) 1456602251 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4154414026683936216) 1236553968 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12653006030072035675) 42122562 2147483647).mpr (by norm_num)
theorem First00Slot2Cell0 : (word 1069200610 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1872789181 1132873501 1435972222 1172814838 2126873172 1456602251 1236553968 42122562) = (word 1131623944 237060679 1280955410 2111505016 87395810 1504673802 383378480 306918303) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (3641512807605777618) 1131623944 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22369915052387824594) 237060679 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6280864175212567216) 1280955410 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14786934249112962496) 2111505016 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6076328030363362708) 87395810 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16998526022592869713) 1504673802 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5800742248808784768) 383378480 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11768082902647697795) 306918303 2147483647).mpr (by norm_num)
def First00Slot2Tail29 : List WideExact := []
theorem First00Slot2Horner29 : horner PinnedGamma First00Slot2Tail29 = (word 0 0 0 0 0 0 0 0) := by rfl
def First00Slot2Tail28 : List WideExact := (word 1865633615 945347994 1517871896 327029392 0 0 0 0) :: First00Slot2Tail29
theorem First00Slot2Horner28 : horner PinnedGamma First00Slot2Tail28 = (word 1865633615 945347994 1517871896 327029392 0 0 0 0) := by
  rw [First00Slot2Tail28]
  exact horner_step _ _ _ _ _ First00Slot2Horner29 First00Slot2Cell28
def First00Slot2Tail27 : List WideExact := (word 1120806679 1105945918 1377623905 1039550567 0 0 0 0) :: First00Slot2Tail28
theorem First00Slot2Horner27 : horner PinnedGamma First00Slot2Tail27 = (word 2002692414 227267851 1584160579 1481562242 769390838 645162599 361013295 269203581) := by
  rw [First00Slot2Tail27]
  exact horner_step _ _ _ _ _ First00Slot2Horner28 First00Slot2Cell27
def First00Slot2Tail26 : List WideExact := (word 325305344 2024518767 710427312 243100611 0 0 0 0) :: First00Slot2Tail27
theorem First00Slot2Horner26 : horner PinnedGamma First00Slot2Tail26 = (word 1203312762 731955269 1224900088 1722193203 1039515971 192760393 1205884873 1270935356) := by
  rw [First00Slot2Tail26]
  exact horner_step _ _ _ _ _ First00Slot2Horner27 First00Slot2Cell26
def First00Slot2Tail25 : List WideExact := (word 9487069 0 0 0 0 0 0 0) :: First00Slot2Tail26
theorem First00Slot2Horner25 : horner PinnedGamma First00Slot2Tail25 = (word 1297482246 1593705017 1088698440 1716023195 1847680650 618686417 1593889274 1161796612) := by
  rw [First00Slot2Tail25]
  exact horner_step _ _ _ _ _ First00Slot2Horner26 First00Slot2Cell25
def First00Slot2Tail24 : List WideExact := (word 2028822132 0 0 0 0 0 0 0) :: First00Slot2Tail25
theorem First00Slot2Horner24 : horner PinnedGamma First00Slot2Tail24 = (word 295172651 860456672 913367641 510955789 208490017 39709589 1371166275 373212121) := by
  rw [First00Slot2Tail24]
  exact horner_step _ _ _ _ _ First00Slot2Horner25 First00Slot2Cell24
def First00Slot2Tail23 : List WideExact := (word 1082438912 0 0 0 0 0 0 0) :: First00Slot2Tail24
theorem First00Slot2Horner23 : horner PinnedGamma First00Slot2Tail23 = (word 1675250011 1365764895 1476587158 1876110301 84910838 477056526 1389215497 2110427144) := by
  rw [First00Slot2Tail23]
  exact horner_step _ _ _ _ _ First00Slot2Horner24 First00Slot2Cell23
def First00Slot2Tail22 : List WideExact := (word 1874661514 0 0 0 0 0 0 0) :: First00Slot2Tail23
theorem First00Slot2Horner22 : horner PinnedGamma First00Slot2Tail22 = (word 1293227820 269131178 1115882948 313783039 1336831398 193609425 1379721669 1794358811) := by
  rw [First00Slot2Tail22]
  exact horner_step _ _ _ _ _ First00Slot2Horner23 First00Slot2Cell22
def First00Slot2Tail21 : List WideExact := (word 109736769 0 0 0 0 0 0 0) :: First00Slot2Tail22
theorem First00Slot2Horner21 : horner PinnedGamma First00Slot2Tail21 = (word 679916949 1771842432 875589633 1554739699 779765435 1356255549 1240877927 46049779) := by
  rw [First00Slot2Tail21]
  exact horner_step _ _ _ _ _ First00Slot2Horner22 First00Slot2Cell21
def First00Slot2Tail20 : List WideExact := (word 1155834426 0 0 0 0 0 0 0) :: First00Slot2Tail21
theorem First00Slot2Horner20 : horner PinnedGamma First00Slot2Tail20 = (word 725935400 829659638 980821960 770051180 373472060 1235056370 586529842 1281695689) := by
  rw [First00Slot2Tail20]
  exact horner_step _ _ _ _ _ First00Slot2Horner21 First00Slot2Cell20
def First00Slot2Tail19 : List WideExact := (word 1034655373 0 0 0 0 0 0 0) :: First00Slot2Tail20
theorem First00Slot2Horner19 : horner PinnedGamma First00Slot2Tail19 = (word 1489437413 1896216347 12430257 1068001504 1452828942 656730086 829220625 134869435) := by
  rw [First00Slot2Tail19]
  exact horner_step _ _ _ _ _ First00Slot2Horner20 First00Slot2Cell19
def First00Slot2Tail18 : List WideExact := (word 994259979 0 0 0 0 0 0 0) :: First00Slot2Tail19
theorem First00Slot2Horner18 : horner PinnedGamma First00Slot2Tail18 = (word 235953661 1141047259 1341271218 566953474 839484849 563008319 1836241620 2048860760) := by
  rw [First00Slot2Tail18]
  exact horner_step _ _ _ _ _ First00Slot2Horner19 First00Slot2Cell18
def First00Slot2Tail17 : List WideExact := (word 893886765 0 0 0 0 0 0 0) :: First00Slot2Tail18
theorem First00Slot2Horner17 : horner PinnedGamma First00Slot2Tail17 = (word 1830801867 1662981089 219548911 344042312 726034602 2098149985 628205810 1046051008) := by
  rw [First00Slot2Tail17]
  exact horner_step _ _ _ _ _ First00Slot2Horner18 First00Slot2Cell17
def First00Slot2Tail16 : List WideExact := (word 1038196666 0 0 0 0 0 0 0) :: First00Slot2Tail17
theorem First00Slot2Horner16 : horner PinnedGamma First00Slot2Tail16 = (word 1004840782 781486785 1066637256 211347512 1877499845 58501699 11187588 120136614) := by
  rw [First00Slot2Tail16]
  exact horner_step _ _ _ _ _ First00Slot2Horner17 First00Slot2Cell16
def First00Slot2Tail15 : List WideExact := (word 1202554491 0 0 0 0 0 0 0) :: First00Slot2Tail16
theorem First00Slot2Horner15 : horner PinnedGamma First00Slot2Tail15 = (word 749418003 464443794 903248443 930435232 624922767 523581289 2075702813 270439722) := by
  rw [First00Slot2Tail15]
  exact horner_step _ _ _ _ _ First00Slot2Horner16 First00Slot2Cell15
def First00Slot2Tail14 : List WideExact := (word 370902014 0 0 0 0 0 0 0) :: First00Slot2Tail15
theorem First00Slot2Horner14 : horner PinnedGamma First00Slot2Tail14 = (word 1251650081 261715477 334427912 351562538 597630044 1962657194 587299375 1636300159) := by
  rw [First00Slot2Tail14]
  exact horner_step _ _ _ _ _ First00Slot2Horner15 First00Slot2Cell14
def First00Slot2Tail13 : List WideExact := (word 1660004669 0 0 0 0 0 0 0) :: First00Slot2Tail14
theorem First00Slot2Horner13 : horner PinnedGamma First00Slot2Tail13 = (word 672865177 1400006117 462605214 470483721 1817515341 745962649 1243244026 308888320) := by
  rw [First00Slot2Tail13]
  exact horner_step _ _ _ _ _ First00Slot2Horner14 First00Slot2Cell13
def First00Slot2Tail12 : List WideExact := (word 772220308 0 0 0 0 0 0 0) :: First00Slot2Tail13
theorem First00Slot2Horner12 : horner PinnedGamma First00Slot2Tail12 = (word 1324254512 672177254 1707574471 942470500 2101087299 938742672 1873677090 1872236082) := by
  rw [First00Slot2Tail12]
  exact horner_step _ _ _ _ _ First00Slot2Horner13 First00Slot2Cell12
def First00Slot2Tail11 : List WideExact := (word 1270770109 0 0 0 0 0 0 0) :: First00Slot2Tail12
theorem First00Slot2Horner11 : horner PinnedGamma First00Slot2Tail11 = (word 1419146296 1666390130 1311191933 120151879 1379323741 1095615254 1909109184 758372976) := by
  rw [First00Slot2Tail11]
  exact horner_step _ _ _ _ _ First00Slot2Horner12 First00Slot2Cell11
def First00Slot2Tail10 : List WideExact := (word 1493539531 0 0 0 0 0 0 0) :: First00Slot2Tail11
theorem First00Slot2Horner10 : horner PinnedGamma First00Slot2Tail10 = (word 989649285 1082662612 805861565 1981941572 1087446974 112333356 815387582 1368976042) := by
  rw [First00Slot2Tail10]
  exact horner_step _ _ _ _ _ First00Slot2Horner11 First00Slot2Cell10
def First00Slot2Tail9 : List WideExact := (word 497010728 0 0 0 0 0 0 0) :: First00Slot2Tail10
theorem First00Slot2Horner9 : horner PinnedGamma First00Slot2Tail9 = (word 1154617991 86069037 442931639 68658694 1226452181 1311196103 1523554050 1207327338) := by
  rw [First00Slot2Tail9]
  exact horner_step _ _ _ _ _ First00Slot2Horner10 First00Slot2Cell9
def First00Slot2Tail8 : List WideExact := (word 33990244 0 0 0 0 0 0 0) :: First00Slot2Tail9
theorem First00Slot2Horner8 : horner PinnedGamma First00Slot2Tail8 = (word 1244229031 718879662 925469938 506513208 1741545678 1042184675 473327576 372045887) := by
  rw [First00Slot2Tail8]
  exact horner_step _ _ _ _ _ First00Slot2Horner9 First00Slot2Cell8
def First00Slot2Tail7 : List WideExact := (word 542693320 0 0 0 0 0 0 0) :: First00Slot2Tail8
theorem First00Slot2Horner7 : horner PinnedGamma First00Slot2Tail7 = (word 346446103 1703633163 1390829202 1486810222 971558078 1991488698 1261979972 694677005) := by
  rw [First00Slot2Tail7]
  exact horner_step _ _ _ _ _ First00Slot2Horner8 First00Slot2Cell7
def First00Slot2Tail6 : List WideExact := (word 1005200449 0 0 0 0 0 0 0) :: First00Slot2Tail7
theorem First00Slot2Horner6 : horner PinnedGamma First00Slot2Tail6 = (word 146295437 238280060 2024966704 987134873 849973691 1011632850 396638257 1646548076) := by
  rw [First00Slot2Tail6]
  exact horner_step _ _ _ _ _ First00Slot2Horner7 First00Slot2Cell6
def First00Slot2Tail5 : List WideExact := (word 495265836 0 0 0 0 0 0 0) :: First00Slot2Tail6
theorem First00Slot2Horner5 : horner PinnedGamma First00Slot2Tail5 = (word 1833408006 1737863756 2118561750 487588538 1526636079 780256728 600182448 302547666) := by
  rw [First00Slot2Tail5]
  exact horner_step _ _ _ _ _ First00Slot2Horner6 First00Slot2Cell5
def First00Slot2Tail4 : List WideExact := (word 1632387178 0 0 0 0 0 0 0) :: First00Slot2Tail5
theorem First00Slot2Horner4 : horner PinnedGamma First00Slot2Tail4 = (word 1422271979 1983721373 1526451238 1334330164 612003463 754324266 833441132 304710186) := by
  rw [First00Slot2Tail4]
  exact horner_step _ _ _ _ _ First00Slot2Horner5 First00Slot2Cell4
def First00Slot2Tail3 : List WideExact := (word 1328526297 0 0 0 0 0 0 0) :: First00Slot2Tail4
theorem First00Slot2Horner3 : horner PinnedGamma First00Slot2Tail3 = (word 379589702 120395252 665742644 1154013073 1039263198 373911049 1814004290 471473799) := by
  rw [First00Slot2Tail3]
  exact horner_step _ _ _ _ _ First00Slot2Horner4 First00Slot2Cell3
def First00Slot2Tail2 : List WideExact := (word 1667217854 0 0 0 0 0 0 0) :: First00Slot2Tail3
theorem First00Slot2Horner2 : horner PinnedGamma First00Slot2Tail2 = (word 720265867 321030423 1703395879 1943717023 1932390130 786329179 1228574740 970970346) := by
  rw [First00Slot2Tail2]
  exact horner_step _ _ _ _ _ First00Slot2Horner3 First00Slot2Cell2
def First00Slot2Tail1 : List WideExact := (word 1313740949 0 0 0 0 0 0 0) :: First00Slot2Tail2
theorem First00Slot2Horner1 : horner PinnedGamma First00Slot2Tail1 = (word 1872789181 1132873501 1435972222 1172814838 2126873172 1456602251 1236553968 42122562) := by
  rw [First00Slot2Tail1]
  exact horner_step _ _ _ _ _ First00Slot2Horner2 First00Slot2Cell1
def First00Slot2Tail0 : List WideExact := (word 1069200610 0 0 0 0 0 0 0) :: First00Slot2Tail1
theorem First00Slot2Horner0 : horner PinnedGamma First00Slot2Tail0 = (word 1131623944 237060679 1280955410 2111505016 87395810 1504673802 383378480 306918303) := by
  rw [First00Slot2Tail0]
  exact horner_step _ _ _ _ _ First00Slot2Horner1 First00Slot2Cell0
theorem First00Slot2Spine : List.ofFn First00Slot2 = First00Slot2Tail0 := by rfl
attribute [local irreducible] PinnedGamma word
theorem First00Slot2Actual : TwoFoldExtraction.batchedWord
    (LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
      (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2) PinnedGamma
    (AspisR1.childIndex (⟨44215,by omega⟩ : Fin 262144) 2) = (word 1131623944 237060679 1280955410 2111505016 87395810 1504673802 383378480 306918303) := by
  rw [first_batched_horner,First00Word2,First00Slot2Spine,First00Slot2Horner0]
#print axioms First00Slot2Actual
end AspisRefine.PinnedArithmetic
