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
theorem First02Slot2Cell28 : (word 1225882697 1868844736 2117550930 185661937 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 0 0 0 0 0 0 0 0) = (word 1225882697 1868844736 2117550930 185661937 0 0 0 0) := by
  exact horner_zero_cell _ _
theorem First02Slot2Cell27 : (word 447641622 755368262 669256816 183667359 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1225882697 1868844736 2117550930 185661937 0 0 0 0) = (word 1324045629 1124430338 173599635 1706063022 1116818425 1556921845 769708060 18319607) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (4454809663573459370) 1324045629 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11415504610189469716) 1124430338 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3068715240807752465) 173599635 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6259839632128712376) 1706063022 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1434364233004451490) 1116818425 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9386318452538929190) 1556921845 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4105154895998349018) 769708060 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5602172370557711560) 18319607 2147483647).mpr (by norm_num)
theorem First02Slot2Cell26 : (word 1082768905 565297365 545363608 1382360689 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1324045629 1124430338 173599635 1706063022 1116818425 1556921845 769708060 18319607) = (word 2118601302 104411527 923552291 485756154 379967691 461609925 684354048 264992164) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4191995646428760575) 2118601302 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14751135273803584195) 104411527 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (526604094004955871) 923552291 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11768081537026936154) 485756154 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (315167477110043262) 379967691 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12200584125033299589) 461609925 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-388745698925568433) 684354048 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9446069024776329772) 264992164 2147483647).mpr (by norm_num)
theorem First02Slot2Cell25 : (word 935916647 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 2118601302 104411527 923552291 485756154 379967691 461609925 684354048 264992164) = (word 1346217437 611129397 74276855 1178756102 489914096 1838230446 1220153270 1633664153) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (3336979951430597297) 1346217437 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11613292502866964530) 611129397 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4555366131702795581) 74276855 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6494575973076281125) 1178756102 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5150141103583890135) 489914096 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9481113934391528933) 1838230446 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3555273774998508131) 1220153270 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5525441817245588603) 1633664153 2147483647).mpr (by norm_num)
theorem First02Slot2Cell24 : (word 836066133 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1346217437 611129397 74276855 1178756102 489914096 1838230446 1220153270 1633664153) = (word 1264141331 1771516053 657448132 1001989169 1571917028 1186540176 2097640290 1073315475) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-10428264924545643653) 1264141331 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18162366959436156807) 1771516053 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2556599830367070011) 657448132 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12098833423358607972) 1001989169 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3720850596103206732) 1571917028 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15721714902414109117) 1186540176 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1572396172152406179) 2097640290 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10352087537973296392) 1073315475 2147483647).mpr (by norm_num)
theorem First02Slot2Cell23 : (word 1326711194 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1264141331 1771516053 657448132 1001989169 1571917028 1186540176 2097640290 1073315475) = (word 1298317103 489969046 46774091 673428553 619206380 1911554727 1149645677 1313974433) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-2262938031626263683) 1298317103 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (25519158758931418674) 489969046 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2242195967313835158) 46774091 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15400904710024966605) 673428553 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1251492305461572526) 619206380 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20490778328629003773) 1911554727 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3379474387705632595) 1149645677 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11609860631428375336) 1313974433 2147483647).mpr (by norm_num)
theorem First02Slot2Cell22 : (word 1621589424 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1298317103 489969046 46774091 673428553 619206380 1911554727 1149645677 1313974433) = (word 651549354 402927616 782124778 1086879974 1324869791 285720590 2107258011 75357348) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-7218485828112070681) 651549354 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15771395365993295600) 402927616 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1527461083176793487) 782124778 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11048602734094675352) 1086879974 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1776211101377845812) 1324869791 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14054503671378509515) 285720590 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-498504312550307156) 2107258011 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8899292992691279099) 75357348 2147483647).mpr (by norm_num)
theorem First02Slot2Cell21 : (word 463403729 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 651549354 402927616 782124778 1086879974 1324869791 285720590 2107258011 75357348) = (word 804753412 1684728955 1341470640 254352762 1385711029 783333887 1974213396 1335889466) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (4471520611995975527) 804753412 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19937095087154878404) 1684728955 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5124253848348341308) 1341470640 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9596270520732451604) 254352762 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6033725666956939943) 1385711029 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13233951473879996541) 783333887 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4959890175103727464) 1974213396 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7629396945380699654) 1335889466 2147483647).mpr (by norm_num)
theorem First02Slot2Cell20 : (word 1620227203 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 804753412 1684728955 1341470640 254352762 1385711029 783333887 1974213396 1335889466) = (word 627541360 910892290 376652391 1181788562 2054748008 1910717783 1660266224 2023272903) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (185900004169129805) 627541360 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (24924620608088508471) 910892290 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2849580651699225956) 376652391 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13340476999008444227) 1181788562 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1242912276503694118) 2054748008 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19432789094395344866) 1910717783 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5318767557293213980) 1660266224 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10299554608539366676) 2023272903 2147483647).mpr (by norm_num)
theorem First02Slot2Cell19 : (word 1982664551 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 627541360 910892290 376652391 1181788562 2054748008 1910717783 1660266224 2023272903) = (word 1055806367 1671267416 864999041 1528912059 1752474100 1017793518 707579520 925437569) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-10407139230470275171) 1055806367 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (24906104201685565619) 1671267416 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-689773181070477155) 864999041 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15899763815606303442) 1528912059 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3571188212840565894) 1752474100 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19603184192098225048) 1017793518 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1155856812127810357) 707579520 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13190114744307001227) 925437569 2147483647).mpr (by norm_num)
theorem First02Slot2Cell18 : (word 914572372 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1055806367 1671267416 864999041 1528912059 1752474100 1017793518 707579520 925437569) = (word 1519418455 1960502380 1336286747 581994425 474754206 1814597608 1410921022 524759107) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-6108424237740231857) 1519418455 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19728884515503127688) 1960502380 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1296094527914561509) 1336286747 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13470899925173405566) 581994425 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2050939146897655502) 474754206 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15584111430911969879) 1814597608 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1532693622549283017) 1410921022 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11336818942600429242) 524759107 2147483647).mpr (by norm_num)
theorem First02Slot2Cell17 : (word 549168081 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1519418455 1960502380 1336286747 581994425 474754206 1814597608 1410921022 524759107) = (word 146052670 193649430 113923477 261756081 1831409770 325564759 428637242 825464578) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-51543507212250282) 146052670 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21260070083810883806) 193649430 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (758375178513006891) 113923477 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13847761439223173468) 261756081 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1073103163694791970) 1831409770 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18206030123781986675) 325564759 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2677392814479537937) 428637242 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10740994225594448978) 825464578 2147483647).mpr (by norm_num)
theorem First02Slot2Cell16 : (word 1783284887 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 146052670 193649430 113923477 261756081 1831409770 325564759 428637242 825464578) = (word 1326882447 1131919008 2145974921 1645856242 457394566 2063605524 1607762143 2114193203) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-2462300019564326859) 1326882447 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9037006157195242542) 1131919008 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2328131990018759454) 2145974921 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5969026782411442554) 1645856242 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (88041276591683424) 457394566 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6537277075668990297) 2063605524 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2433456656387522816) 1607762143 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4637171246215131607) 2114193203 2147483647).mpr (by norm_num)
theorem First02Slot2Cell15 : (word 2122539353 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1326882447 1131919008 2145974921 1645856242 457394566 2063605524 1607762143 2114193203) = (word 1486292162 209650080 26586843 750732356 653724959 448488235 1725553262 560157329) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-9520797124613613094) 1486292162 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (30552306189607096419) 209650080 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1413865589917364894) 26586843 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16889222160075857948) 750732356 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4228735255540529729) 653724959 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (23375347390530686449) 448488235 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1560643410292428955) 1725553262 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16250570779649380993) 560157329 2147483647).mpr (by norm_num)
theorem First02Slot2Cell14 : (word 2021671652 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1486292162 209650080 26586843 750732356 653724959 448488235 1725553262 560157329) = (word 1528382094 1676943414 621198702 445982072 606661508 679787196 1870529111 130833713) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (748438461707667693) 1528382094 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15299473917304820548) 1676943414 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3108079256454988338) 621198702 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8082323152123775307) 445982072 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4180480605615608215) 606661508 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12039909948538750492) 679787196 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2439408317383637110) 1870529111 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5991833254796055549) 130833713 2147483647).mpr (by norm_num)
theorem First02Slot2Cell13 : (word 611320336 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1528382094 1676943414 621198702 445982072 606661508 679787196 1870529111 130833713) = (word 1943085326 1625616003 476692704 430193003 1107772580 1555127824 850361893 436949074) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (4172896916629023176) 1943085326 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18519325017546765960) 1625616003 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3309355859092397474) 476692704 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10819953507374978210) 430193003 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4643246083456566583) 1107772580 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15541624626337774475) 1555127824 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3784268028299355827) 850361893 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7253489202761313361) 436949074 2147483647).mpr (by norm_num)
theorem First02Slot2Cell12 : (word 1788029120 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1943085326 1625616003 476692704 430193003 1107772580 1555127824 850361893 436949074) = (word 1491799730 1697136554 972620860 938039402 460483619 482601200 2037038518 1116410610) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-592726856837455214) 1491799730 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15470974130332917158) 1697136554 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1981240429835416803) 972620860 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12190134953267247641) 938039402 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1918555471861662736) 460483619 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14658811140413770443) 482601200 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2188514444406712609) 2037038518 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8584777368483434464) 1116410610 2147483647).mpr (by norm_num)
theorem First02Slot2Cell11 : (word 1242655475 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1491799730 1697136554 972620860 938039402 460483619 482601200 2037038518 1116410610) = (word 1089307863 1274631675 21462127 149230544 912670026 1966761489 447930943 303845382) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-1268721257962777762) 1089307863 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (23824743520273717749) 1274631675 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1862117022051621197) 21462127 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12436673758850527749) 149230544 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1033564718217187845) 912670026 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19107812455735179692) 1966761489 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3025028835222274777) 447930943 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9856503186125858090) 303845382 2147483647).mpr (by norm_num)
theorem First02Slot2Cell10 : (word 1524769624 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1089307863 1274631675 21462127 149230544 912670026 1966761489 447930943 303845382) = (word 637460804 159291620 107690328 446889785 1867246866 51917271 111462537 724158884) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-2776305841474783187) 637460804 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9688536446861141952) 159291620 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-717518996964540212) 107690328 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9803807824516923563) 446889785 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-399587174445274647) 1867246866 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10271386125847337807) 51917271 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (90416704544462210) 111462537 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6624705898865126350) 724158884 2147483647).mpr (by norm_num)
theorem First02Slot2Cell9 : (word 555958412 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 637460804 159291620 107690328 446889785 1867246866 51917271 111462537 724158884) = (word 1685451357 1453836219 956452320 1047339987 1499989327 398362578 724229633 993809942) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-2209599871797028577) 1685451357 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7712647462641868728) 1453836219 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3342871413512586802) 956452320 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5487117239379350453) 1047339987 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (726057226048967401) 1499989327 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5723951139152423257) 398362578 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2463905246314218616) 724229633 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4374856813398399974) 993809942 2147483647).mpr (by norm_num)
theorem First02Slot2Cell8 : (word 1758840452 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1685451357 1453836219 956452320 1047339987 1499989327 398362578 724229633 993809942) = (word 1265889904 1998562933 1294039896 1928550391 1329194460 892760852 684494568 1909359395) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-2721698997457729516) 1265889904 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18368773879402965351) 1998562933 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3421405150666485665) 1294039896 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11535310994935383934) 1928550391 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (442820741477398432) 1329194460 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14930214172138464690) 892760852 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3145668116638154223) 684494568 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9479382192912298847) 1909359395 2147483647).mpr (by norm_num)
theorem First02Slot2Cell7 : (word 376883089 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1265889904 1998562933 1294039896 1928550391 1329194460 892760852 684494568 1909359395) = (word 1038289565 1337086995 1391226389 675564819 779456849 1339980832 1250488797 1865429865) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-11839742493572630333) 1038289565 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (24357168378580188384) 1337086995 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-710184905234802457) 1391226389 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15160120726037277211) 675564819 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-6292529368747168367) 779456849 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19398405241378735752) 1339980832 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (337841018347483298) 1250488797 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13906970418980404115) 1865429865 2147483647).mpr (by norm_num)
theorem First02Slot2Cell6 : (word 1843379924 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1038289565 1337086995 1391226389 675564819 779456849 1339980832 1250488797 1865429865) = (word 488580968 888467420 1869086784 1745291664 1562400033 180710912 2044058930 1322350275) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-6632541165684641405) 488580968 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22990333137470933883) 888467420 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-449687516956378859) 1869086784 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13158062076374114833) 1745291664 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3236708166754990338) 1562400033 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18583400164282232321) 180710912 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2133416712033208014) 2044058930 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11560754563114949813) 1322350275 2147483647).mpr (by norm_num)
theorem First02Slot2Cell5 : (word 1749596763 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 488580968 888467420 1869086784 1745291664 1562400033 180710912 2044058930 1322350275) = (word 1029696447 1623808358 1936713164 1667122055 1848020156 332484929 1368147485 1900933494) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-2078521645348113255) 1029696447 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (28915869013580824076) 1623808358 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3902013840491179000) 1936713164 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13399326254809109260) 1667122055 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (911924435715813338) 1848020156 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19204090781720382362) 332484929 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5150155241346971725) 1368147485 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12669691284083334979) 1900933494 2147483647).mpr (by norm_num)
theorem First02Slot2Cell4 : (word 2008873430 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1029696447 1623808358 1936713164 1667122055 1848020156 332484929 1368147485 1900933494) = (word 1175533494 607757413 109498815 697483327 1691098858 1760522188 950174016 426193511) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-6198868715923123142) 1175533494 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (29039917372494093924) 607757413 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2999776892506349405) 109498815 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15288446184071089825) 697483327 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2271217499815667844) 1691098858 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21067791958767814004) 1760522188 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4373836305503389531) 950174016 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14124455827458680553) 426193511 2147483647).mpr (by norm_num)
theorem First02Slot2Cell3 : (word 530259172 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1175533494 607757413 109498815 697483327 1691098858 1760522188 950174016 426193511) = (word 100433592 214556199 787045352 1570348117 109716021 1621628121 1600792195 610554154) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-2010706852894249682) 100433592 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14412956481261381383) 214556199 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1909439749851576636) 787045352 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11356880793858350721) 1570348117 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2028913681172649400) 109716021 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12150992080174716673) 1621628121 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1832465162138661837) 1600792195 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8411050867262764226) 610554154 2147483647).mpr (by norm_num)
theorem First02Slot2Cell2 : (word 664193383 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 100433592 214556199 787045352 1570348117 109716021 1621628121 1600792195 610554154) = (word 1511136568 741661695 1984750122 883740190 1947208050 1092900942 78338687 108063331) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-5253795752061922297) 1511136568 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18472652968583545850) 741661695 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1976440040717789783) 1984750122 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10013282216777361373) 883740190 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1465943144473284481) 1947208050 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12796667797286849836) 1092900942 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-474617725124626660) 78338687 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9627165775110064601) 108063331 2147483647).mpr (by norm_num)
theorem First02Slot2Cell1 : (word 873340037 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1511136568 741661695 1984750122 883740190 1947208050 1092900942 78338687 108063331) = (word 1655208706 1408198057 1786676691 2137896383 935255247 529438079 1198142148 1460971799) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (2907790044065653691) 1655208706 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16255476337521805937) 1408198057 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5972659523871586672) 1786676691 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11038172226683586413) 2137896383 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4066780843008238988) 935255247 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11719113131040524002) 529438079 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5669808823046228120) 1198142148 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9918744373691399724) 1460971799 2147483647).mpr (by norm_num)
theorem First02Slot2Cell0 : (word 977822206 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1655208706 1408198057 1786676691 2137896383 935255247 529438079 1198142148 1460971799) = (word 2127989577 1431615351 1984734250 974646425 1374604519 60061845 774974570 694684013) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-6537400530312261226) 2127989577 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (26586507052109543639) 1431615351 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1978275050136282832) 1984734250 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14285375616719534519) 974646425 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1879168302805739485) 1374604519 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19690502209814858162) 60061845 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2352134750525210682) 774974570 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13714965833371703269) 694684013 2147483647).mpr (by norm_num)
def First02Slot2Tail29 : List WideExact := []
theorem First02Slot2Horner29 : horner PinnedGamma First02Slot2Tail29 = (word 0 0 0 0 0 0 0 0) := by rfl
def First02Slot2Tail28 : List WideExact := (word 1225882697 1868844736 2117550930 185661937 0 0 0 0) :: First02Slot2Tail29
theorem First02Slot2Horner28 : horner PinnedGamma First02Slot2Tail28 = (word 1225882697 1868844736 2117550930 185661937 0 0 0 0) := by
  rw [First02Slot2Tail28]
  exact horner_step _ _ _ _ _ First02Slot2Horner29 First02Slot2Cell28
def First02Slot2Tail27 : List WideExact := (word 447641622 755368262 669256816 183667359 0 0 0 0) :: First02Slot2Tail28
theorem First02Slot2Horner27 : horner PinnedGamma First02Slot2Tail27 = (word 1324045629 1124430338 173599635 1706063022 1116818425 1556921845 769708060 18319607) := by
  rw [First02Slot2Tail27]
  exact horner_step _ _ _ _ _ First02Slot2Horner28 First02Slot2Cell27
def First02Slot2Tail26 : List WideExact := (word 1082768905 565297365 545363608 1382360689 0 0 0 0) :: First02Slot2Tail27
theorem First02Slot2Horner26 : horner PinnedGamma First02Slot2Tail26 = (word 2118601302 104411527 923552291 485756154 379967691 461609925 684354048 264992164) := by
  rw [First02Slot2Tail26]
  exact horner_step _ _ _ _ _ First02Slot2Horner27 First02Slot2Cell26
def First02Slot2Tail25 : List WideExact := (word 935916647 0 0 0 0 0 0 0) :: First02Slot2Tail26
theorem First02Slot2Horner25 : horner PinnedGamma First02Slot2Tail25 = (word 1346217437 611129397 74276855 1178756102 489914096 1838230446 1220153270 1633664153) := by
  rw [First02Slot2Tail25]
  exact horner_step _ _ _ _ _ First02Slot2Horner26 First02Slot2Cell25
def First02Slot2Tail24 : List WideExact := (word 836066133 0 0 0 0 0 0 0) :: First02Slot2Tail25
theorem First02Slot2Horner24 : horner PinnedGamma First02Slot2Tail24 = (word 1264141331 1771516053 657448132 1001989169 1571917028 1186540176 2097640290 1073315475) := by
  rw [First02Slot2Tail24]
  exact horner_step _ _ _ _ _ First02Slot2Horner25 First02Slot2Cell24
def First02Slot2Tail23 : List WideExact := (word 1326711194 0 0 0 0 0 0 0) :: First02Slot2Tail24
theorem First02Slot2Horner23 : horner PinnedGamma First02Slot2Tail23 = (word 1298317103 489969046 46774091 673428553 619206380 1911554727 1149645677 1313974433) := by
  rw [First02Slot2Tail23]
  exact horner_step _ _ _ _ _ First02Slot2Horner24 First02Slot2Cell23
def First02Slot2Tail22 : List WideExact := (word 1621589424 0 0 0 0 0 0 0) :: First02Slot2Tail23
theorem First02Slot2Horner22 : horner PinnedGamma First02Slot2Tail22 = (word 651549354 402927616 782124778 1086879974 1324869791 285720590 2107258011 75357348) := by
  rw [First02Slot2Tail22]
  exact horner_step _ _ _ _ _ First02Slot2Horner23 First02Slot2Cell22
def First02Slot2Tail21 : List WideExact := (word 463403729 0 0 0 0 0 0 0) :: First02Slot2Tail22
theorem First02Slot2Horner21 : horner PinnedGamma First02Slot2Tail21 = (word 804753412 1684728955 1341470640 254352762 1385711029 783333887 1974213396 1335889466) := by
  rw [First02Slot2Tail21]
  exact horner_step _ _ _ _ _ First02Slot2Horner22 First02Slot2Cell21
def First02Slot2Tail20 : List WideExact := (word 1620227203 0 0 0 0 0 0 0) :: First02Slot2Tail21
theorem First02Slot2Horner20 : horner PinnedGamma First02Slot2Tail20 = (word 627541360 910892290 376652391 1181788562 2054748008 1910717783 1660266224 2023272903) := by
  rw [First02Slot2Tail20]
  exact horner_step _ _ _ _ _ First02Slot2Horner21 First02Slot2Cell20
def First02Slot2Tail19 : List WideExact := (word 1982664551 0 0 0 0 0 0 0) :: First02Slot2Tail20
theorem First02Slot2Horner19 : horner PinnedGamma First02Slot2Tail19 = (word 1055806367 1671267416 864999041 1528912059 1752474100 1017793518 707579520 925437569) := by
  rw [First02Slot2Tail19]
  exact horner_step _ _ _ _ _ First02Slot2Horner20 First02Slot2Cell19
def First02Slot2Tail18 : List WideExact := (word 914572372 0 0 0 0 0 0 0) :: First02Slot2Tail19
theorem First02Slot2Horner18 : horner PinnedGamma First02Slot2Tail18 = (word 1519418455 1960502380 1336286747 581994425 474754206 1814597608 1410921022 524759107) := by
  rw [First02Slot2Tail18]
  exact horner_step _ _ _ _ _ First02Slot2Horner19 First02Slot2Cell18
def First02Slot2Tail17 : List WideExact := (word 549168081 0 0 0 0 0 0 0) :: First02Slot2Tail18
theorem First02Slot2Horner17 : horner PinnedGamma First02Slot2Tail17 = (word 146052670 193649430 113923477 261756081 1831409770 325564759 428637242 825464578) := by
  rw [First02Slot2Tail17]
  exact horner_step _ _ _ _ _ First02Slot2Horner18 First02Slot2Cell17
def First02Slot2Tail16 : List WideExact := (word 1783284887 0 0 0 0 0 0 0) :: First02Slot2Tail17
theorem First02Slot2Horner16 : horner PinnedGamma First02Slot2Tail16 = (word 1326882447 1131919008 2145974921 1645856242 457394566 2063605524 1607762143 2114193203) := by
  rw [First02Slot2Tail16]
  exact horner_step _ _ _ _ _ First02Slot2Horner17 First02Slot2Cell16
def First02Slot2Tail15 : List WideExact := (word 2122539353 0 0 0 0 0 0 0) :: First02Slot2Tail16
theorem First02Slot2Horner15 : horner PinnedGamma First02Slot2Tail15 = (word 1486292162 209650080 26586843 750732356 653724959 448488235 1725553262 560157329) := by
  rw [First02Slot2Tail15]
  exact horner_step _ _ _ _ _ First02Slot2Horner16 First02Slot2Cell15
def First02Slot2Tail14 : List WideExact := (word 2021671652 0 0 0 0 0 0 0) :: First02Slot2Tail15
theorem First02Slot2Horner14 : horner PinnedGamma First02Slot2Tail14 = (word 1528382094 1676943414 621198702 445982072 606661508 679787196 1870529111 130833713) := by
  rw [First02Slot2Tail14]
  exact horner_step _ _ _ _ _ First02Slot2Horner15 First02Slot2Cell14
def First02Slot2Tail13 : List WideExact := (word 611320336 0 0 0 0 0 0 0) :: First02Slot2Tail14
theorem First02Slot2Horner13 : horner PinnedGamma First02Slot2Tail13 = (word 1943085326 1625616003 476692704 430193003 1107772580 1555127824 850361893 436949074) := by
  rw [First02Slot2Tail13]
  exact horner_step _ _ _ _ _ First02Slot2Horner14 First02Slot2Cell13
def First02Slot2Tail12 : List WideExact := (word 1788029120 0 0 0 0 0 0 0) :: First02Slot2Tail13
theorem First02Slot2Horner12 : horner PinnedGamma First02Slot2Tail12 = (word 1491799730 1697136554 972620860 938039402 460483619 482601200 2037038518 1116410610) := by
  rw [First02Slot2Tail12]
  exact horner_step _ _ _ _ _ First02Slot2Horner13 First02Slot2Cell12
def First02Slot2Tail11 : List WideExact := (word 1242655475 0 0 0 0 0 0 0) :: First02Slot2Tail12
theorem First02Slot2Horner11 : horner PinnedGamma First02Slot2Tail11 = (word 1089307863 1274631675 21462127 149230544 912670026 1966761489 447930943 303845382) := by
  rw [First02Slot2Tail11]
  exact horner_step _ _ _ _ _ First02Slot2Horner12 First02Slot2Cell11
def First02Slot2Tail10 : List WideExact := (word 1524769624 0 0 0 0 0 0 0) :: First02Slot2Tail11
theorem First02Slot2Horner10 : horner PinnedGamma First02Slot2Tail10 = (word 637460804 159291620 107690328 446889785 1867246866 51917271 111462537 724158884) := by
  rw [First02Slot2Tail10]
  exact horner_step _ _ _ _ _ First02Slot2Horner11 First02Slot2Cell10
def First02Slot2Tail9 : List WideExact := (word 555958412 0 0 0 0 0 0 0) :: First02Slot2Tail10
theorem First02Slot2Horner9 : horner PinnedGamma First02Slot2Tail9 = (word 1685451357 1453836219 956452320 1047339987 1499989327 398362578 724229633 993809942) := by
  rw [First02Slot2Tail9]
  exact horner_step _ _ _ _ _ First02Slot2Horner10 First02Slot2Cell9
def First02Slot2Tail8 : List WideExact := (word 1758840452 0 0 0 0 0 0 0) :: First02Slot2Tail9
theorem First02Slot2Horner8 : horner PinnedGamma First02Slot2Tail8 = (word 1265889904 1998562933 1294039896 1928550391 1329194460 892760852 684494568 1909359395) := by
  rw [First02Slot2Tail8]
  exact horner_step _ _ _ _ _ First02Slot2Horner9 First02Slot2Cell8
def First02Slot2Tail7 : List WideExact := (word 376883089 0 0 0 0 0 0 0) :: First02Slot2Tail8
theorem First02Slot2Horner7 : horner PinnedGamma First02Slot2Tail7 = (word 1038289565 1337086995 1391226389 675564819 779456849 1339980832 1250488797 1865429865) := by
  rw [First02Slot2Tail7]
  exact horner_step _ _ _ _ _ First02Slot2Horner8 First02Slot2Cell7
def First02Slot2Tail6 : List WideExact := (word 1843379924 0 0 0 0 0 0 0) :: First02Slot2Tail7
theorem First02Slot2Horner6 : horner PinnedGamma First02Slot2Tail6 = (word 488580968 888467420 1869086784 1745291664 1562400033 180710912 2044058930 1322350275) := by
  rw [First02Slot2Tail6]
  exact horner_step _ _ _ _ _ First02Slot2Horner7 First02Slot2Cell6
def First02Slot2Tail5 : List WideExact := (word 1749596763 0 0 0 0 0 0 0) :: First02Slot2Tail6
theorem First02Slot2Horner5 : horner PinnedGamma First02Slot2Tail5 = (word 1029696447 1623808358 1936713164 1667122055 1848020156 332484929 1368147485 1900933494) := by
  rw [First02Slot2Tail5]
  exact horner_step _ _ _ _ _ First02Slot2Horner6 First02Slot2Cell5
def First02Slot2Tail4 : List WideExact := (word 2008873430 0 0 0 0 0 0 0) :: First02Slot2Tail5
theorem First02Slot2Horner4 : horner PinnedGamma First02Slot2Tail4 = (word 1175533494 607757413 109498815 697483327 1691098858 1760522188 950174016 426193511) := by
  rw [First02Slot2Tail4]
  exact horner_step _ _ _ _ _ First02Slot2Horner5 First02Slot2Cell4
def First02Slot2Tail3 : List WideExact := (word 530259172 0 0 0 0 0 0 0) :: First02Slot2Tail4
theorem First02Slot2Horner3 : horner PinnedGamma First02Slot2Tail3 = (word 100433592 214556199 787045352 1570348117 109716021 1621628121 1600792195 610554154) := by
  rw [First02Slot2Tail3]
  exact horner_step _ _ _ _ _ First02Slot2Horner4 First02Slot2Cell3
def First02Slot2Tail2 : List WideExact := (word 664193383 0 0 0 0 0 0 0) :: First02Slot2Tail3
theorem First02Slot2Horner2 : horner PinnedGamma First02Slot2Tail2 = (word 1511136568 741661695 1984750122 883740190 1947208050 1092900942 78338687 108063331) := by
  rw [First02Slot2Tail2]
  exact horner_step _ _ _ _ _ First02Slot2Horner3 First02Slot2Cell2
def First02Slot2Tail1 : List WideExact := (word 873340037 0 0 0 0 0 0 0) :: First02Slot2Tail2
theorem First02Slot2Horner1 : horner PinnedGamma First02Slot2Tail1 = (word 1655208706 1408198057 1786676691 2137896383 935255247 529438079 1198142148 1460971799) := by
  rw [First02Slot2Tail1]
  exact horner_step _ _ _ _ _ First02Slot2Horner2 First02Slot2Cell1
def First02Slot2Tail0 : List WideExact := (word 977822206 0 0 0 0 0 0 0) :: First02Slot2Tail1
theorem First02Slot2Horner0 : horner PinnedGamma First02Slot2Tail0 = (word 2127989577 1431615351 1984734250 974646425 1374604519 60061845 774974570 694684013) := by
  rw [First02Slot2Tail0]
  exact horner_step _ _ _ _ _ First02Slot2Horner1 First02Slot2Cell0
theorem First02Slot2Spine : List.ofFn First02Slot2 = First02Slot2Tail0 := by rfl
attribute [local irreducible] PinnedGamma word
theorem First02Slot2Actual : TwoFoldExtraction.batchedWord
    (LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
      (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2) PinnedGamma
    (AspisR1.childIndex (⟨18985,by omega⟩ : Fin 262144) 2) = (word 2127989577 1431615351 1984734250 974646425 1374604519 60061845 774974570 694684013) := by
  rw [first_batched_horner,First02Word2,First02Slot2Spine,First02Slot2Horner0]
#print axioms First02Slot2Actual
end AspisRefine.PinnedArithmetic
