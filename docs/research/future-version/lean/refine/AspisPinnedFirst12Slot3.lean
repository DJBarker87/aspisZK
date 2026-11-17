import AspisPinnedFirst12Inputs
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft OraclePortStoredDecisionDraftC4
open AspisRefine.Pinned AspisRefine.PinnedCertificates
attribute [local irreducible] proofBytes words
theorem First12Slot3Cell28 : (word 654007110 941569692 1466912427 1445557885 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 0 0 0 0 0 0 0 0) = (word 654007110 941569692 1466912427 1445557885 0 0 0 0) := by
  exact horner_zero_cell _ _
theorem First12Slot3Cell27 : (word 1302976455 2002773664 1306479009 1972379587 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 654007110 941569692 1466912427 1445557885 0 0 0 0) = (word 7112045 1141545825 1935284650 1583785476 1134293157 116179182 1289841072 1826911528) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-1446220819808089658) 7112045 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10368509407767161505) 1141545825 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (997083904847209628) 1935284650 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5398466048360988026) 1583785476 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1004198637506710700) 1134293157 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6804902140135146506) 116179182 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (805369165631646646) 1289841072 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6234787719383851100) 1826911528 2147483647).mpr (by norm_num)
theorem First12Slot3Cell26 : (word 2131231418 2108470507 1546185005 721485433 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 7112045 1141545825 1935284650 1583785476 1134293157 116179182 1289841072 1826911528) = (word 354811668 2044290643 487381501 1771401525 446781165 280060160 1142897686 1115839623) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-7096336750261534608) 354811668 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (25317298871080528879) 2044290643 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (749078576149713919) 487381501 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11687406277116390663) 1771401525 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4209402512740519553) 446781165 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17038518899236629416) 280060160 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2953754268137655391) 1142897686 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11962171189129774562) 1115839623 2147483647).mpr (by norm_num)
theorem First12Slot3Cell25 : (word 1928155348 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 354811668 2044290643 487381501 1771401525 446781165 280060160 1142897686 1115839623) = (word 1877794137 1725384477 425178076 67844261 375415613 53381396 495348269 1232596885) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-9126342023656543029) 1877794137 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18765333507226964044) 1725384477 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2320445065438202663) 425178076 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10805750213380128640) 67844261 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-5647546339540558287) 375415613 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14703138930490241831) 53381396 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1329223122797519628) 495348269 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9435820926690288972) 1232596885 2147483647).mpr (by norm_num)
theorem First12Slot3Cell24 : (word 592755826 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1877794137 1725384477 425178076 67844261 375415613 53381396 495348269 1232596885) = (word 705308008 399799770 1369534871 1336747812 403696856 19020808 1068436548 211945381) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-2940099551649542313) 705308008 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11989314494801068498) 399799770 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1208078001562552450) 1369534871 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7752850048613734157) 1336747812 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1152167472765693627) 403696856 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12259255138763341012) 19020808 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1552843465561566837) 1068436548 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5467610538624176642) 211945381 2147483647).mpr (by norm_num)
theorem First12Slot3Cell23 : (word 782954243 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 705308008 399799770 1369534871 1336747812 403696856 19020808 1068436548 211945381) = (word 1486693041 549493014 1174337047 961876559 622979340 1662439704 134312839 2076500107) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1231497839858602284) 1486693041 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15809770469415021598) 549493014 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3067076576494359116) 1174337047 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6949172772445895339) 961876559 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2359914624064795994) 622979340 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10084209122765583245) 1662439704 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2995604495013799601) 134312839 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7097615452503099710) 2076500107 2147483647).mpr (by norm_num)
theorem First12Slot3Cell22 : (word 342892654 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1486693041 549493014 1174337047 961876559 622979340 1662439704 134312839 2076500107) = (word 1134793304 628200322 170740541 1383151453 505760202 2073176293 1094458844 1153396996) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-11452838615428308368) 1134793304 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17048204250548718749) 628200322 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1836765575827141540) 170740541 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11294682791011396363) 1383151453 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-5640699637557567830) 505760202 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14544664689584904688) 2073176293 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-350044033844554688) 1094458844 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11154563807846956964) 1153396996 2147483647).mpr (by norm_num)
theorem First12Slot3Cell21 : (word 985541110 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1134793304 628200322 170740541 1383151453 505760202 2073176293 1094458844 1153396996) = (word 1160261570 789231486 1463692834 940893912 1657613658 523730374 1553491273 626717365) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-9418609832856686784) 1160261570 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17216001332179348348) 789231486 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2638803250857639606) 1463692834 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12114813748910487808) 940893912 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3229116461927797252) 1657613658 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14556841371285514639) 523730374 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1805491237517185352) 1553491273 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10467166841810010401) 626717365 2147483647).mpr (by norm_num)
theorem First12Slot3Cell20 : (word 2022182994 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1160261570 789231486 1463692834 940893912 1657613658 523730374 1553491273 626717365) = (word 118462329 1150513143 1590977689 1449452547 371194690 1422293036 156925599 1013027286) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (2651860393247702404) 118462329 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22245667739749479950) 1150513143 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5524057452607281824) 1590977689 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11739159793021035708) 1449452547 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4434307159501329797) 371194690 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15783296285445154679) 1422293036 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5872159342704085759) 156925599 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9885263101731966207) 1013027286 2147483647).mpr (by norm_num)
theorem First12Slot3Cell19 : (word 191578330 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 118462329 1150513143 1590977689 1449452547 371194690 1422293036 156925599 1013027286) = (word 645382305 968138450 65624285 481173894 194663665 239317680 1018464173 529729057) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-8870230509512652815) 645382305 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16063834048167425765) 968138450 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2856323593142223049) 65624285 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10138578631522726507) 481173894 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-6158807162508588566) 194663665 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11828568387963103775) 239317680 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-775772294592284349) 1018464173 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10553428517476394874) 529729057 2147483647).mpr (by norm_num)
theorem First12Slot3Cell18 : (word 1569555204 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 645382305 968138450 65624285 481173894 194663665 239317680 1018464173 529729057) = (word 1127119033 1198438037 498417522 1081468154 1097283138 104199671 1188749146 388559364) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-1799044616589315118) 1127119033 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10428803234586532864) 1198438037 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (41947200154710511) 498417522 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5889576267081969703) 1081468154 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-269705450836748898) 1097283138 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8867280683775042651) 104199671 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (471682182818258550) 1188749146 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4263695721272807597) 388559364 2147483647).mpr (by norm_num)
theorem First12Slot3Cell17 : (word 1112125314 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1127119033 1198438037 498417522 1081468154 1097283138 104199671 1188749146 388559364) = (word 208169747 1991935245 12113308 1722505235 1205504240 721571751 871085340 1030371054) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-93443028374495500) 208169747 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15939516229456327148) 1991935245 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3167433689509322058) 12113308 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9174875782596783678) 1722505235 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2071926351641222364) 1205504240 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12248848150244688551) 721571751 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2630543704668541436) 871085340 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7109165726612098509) 1030371054 2147483647).mpr (by norm_num)
theorem First12Slot3Cell16 : (word 1194548225 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 208169747 1991935245 12113308 1722505235 1205504240 721571751 871085340 1030371054) = (word 1037653512 29347921 1542881143 449467094 1560099043 1220988512 1170200810 1858169450) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-10440829654022232948) 1037653512 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16865122687698462936) 29347921 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2396401827202861824) 1542881143 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11669296393727966295) 449467094 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-5944928645431788773) 1560099043 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13659242734952123538) 1220988512 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1772081211306459683) 1170200810 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9555319907563522240) 1858169450 2147483647).mpr (by norm_num)
theorem First12Slot3Cell15 : (word 1019032144 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1037653512 29347921 1542881143 449467094 1560099043 1220988512 1170200810 1858169450) = (word 1784565075 360353302 468625012 2139322948 587548211 607466206 373599086 1375240593) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-3550723063019752203) 1784565075 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21893753602246054979) 360353302 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2864434003756031834) 468625012 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11666739753859042886) 2139322948 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (340466606353292557) 587548211 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16130990639599558096) 607466206 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4669841692732912351) 373599086 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10817274561125098946) 1375240593 2147483647).mpr (by norm_num)
theorem First12Slot3Cell14 : (word 1342566738 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1784565075 360353302 468625012 2139322948 587548211 607466206 373599086 1375240593) = (word 689396299 712122708 232368046 1987358487 464378075 1002701892 1594530153 1636034213) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-10711752257085968857) 689396299 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15714160125336506000) 712122708 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-202413985050925933) 232368046 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9740707607535471402) 1987358487 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3514485750970596045) 464378075 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12342923303804880271) 1002701892 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1492560534615629514) 1594530153 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9937685055078950612) 1636034213 2147483647).mpr (by norm_num)
theorem First12Slot3Cell13 : (word 1049063817 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 689396299 712122708 232368046 1987358487 464378075 1002701892 1594530153 1636034213) = (word 1364667678 309143026 1570363352 1316473786 1853910187 2090460517 252092548 565374362) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-11575856902384216532) 1364667678 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21254705117872874123) 309143026 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2576224464880859942) 1570363352 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11777680231413995566) 1316473786 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4824400224633497200) 1853910187 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16106431154807034313) 2090460517 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1798714078928879010) 252092548 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10965755621233036369) 565374362 2147483647).mpr (by norm_num)
theorem First12Slot3Cell12 : (word 1484936961 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1364667678 309143026 1570363352 1316473786 1853910187 2090460517 252092548 565374362) = (word 732544907 1386435013 793230987 876510333 146175886 449637909 1064399226 1177712472) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-3048863007715542771) 732544907 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18035238355952680524) 1386435013 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2865215982333405448) 793230987 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13082115642019313344) 876510333 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1156476064245822937) 146175886 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13347562639896922897) 449637909 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3015798012673583321) 1064399226 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12108914532112102429) 1177712472 2147483647).mpr (by norm_num)
theorem First12Slot3Cell11 : (word 276639279 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 732544907 1386435013 793230987 876510333 146175886 449637909 1064399226 1177712472) = (word 889044651 1042394126 1342753597 1793655342 1292499826 1117442041 1360895886 63912158) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-5312995765093344852) 889044651 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16556223718894510217) 1042394126 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-969977551227918815) 1342753597 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8911596263230689025) 1793655342 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3038799477878951040) 1292499826 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13388731890647574151) 1117442041 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (456938788630749374) 1360895886 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7789517402900487999) 63912158 2147483647).mpr (by norm_num)
theorem First12Slot3Cell10 : (word 971560750 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 889044651 1042394126 1342753597 1793655342 1292499826 1117442041 1360895886 63912158) = (word 355318371 867402355 133675636 26734624 728260639 863457161 713937312 325060072) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-99602273319947810) 355318371 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21539946446320106520) 867402355 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2997138053887674391) 133675636 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12745121877238244985) 26734624 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2451011569818067980) 728260639 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15050895451626161199) 863457161 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3057695759725991280) 713937312 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11204632931561787731) 325060072 2147483647).mpr (by norm_num)
theorem First12Slot3Cell9 : (word 1345743802 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 355318371 867402355 133675636 26734624 728260639 863457161 713937312 325060072) = (word 1238738574 1808123222 320958253 189054363 1625336284 499380914 1426485711 1548121937) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-570796150644447563) 1238738574 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8608111297270740505) 1808123222 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (288846553821285979) 320958253 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6298476795611275021) 189054363 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (293111567170272007) 1625336284 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7640416660242007487) 499380914 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1213629584001930869) 1426485711 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4200649160936853249) 1548121937 2147483647).mpr (by norm_num)
theorem First12Slot3Cell8 : (word 771373610 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1238738574 1808123222 320958253 189054363 1625336284 499380914 1426485711 1548121937) = (word 1779351333 638417078 105577004 121807507 1180827323 1304097513 428976852 1929460510) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-3291794723413665057) 1779351333 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19586095962112517039) 638417078 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2129273413128262757) 105577004 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12085219022549024057) 121807507 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-441621171782031625) 1180827323 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17048738684742426595) 1304097513 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3303417459022854521) 428976852 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8435009860447429007) 1929460510 2147483647).mpr (by norm_num)
theorem First12Slot3Cell7 : (word 826944996 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1779351333 638417078 105577004 121807507 1180827323 1304097513 428976852 1929460510) = (word 170412748 1993944528 1707789778 1091263807 375279314 650050919 1870682898 2086351421) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-8084047935210723242) 170412748 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13427518697479138196) 1993944528 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (47455269285371185) 1707789778 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10097269729040921241) 1091263807 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2603705623180558397) 375279314 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13248759219601335491) 650050919 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (718981338669756323) 1870682898 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7933558309324840893) 2086351421 2147483647).mpr (by norm_num)
theorem First12Slot3Cell6 : (word 1712619850 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 170412748 1993944528 1707789778 1091263807 375279314 650050919 1870682898 2086351421) = (word 1705187093 864260538 1516068974 1587545513 874939156 1887582779 60348626 2139943015) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-7937971491802069729) 1705187093 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (27644624484106285748) 864260538 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1878360750028755268) 1516068974 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13478543982267282681) 1587545513 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-5663336446995009518) 874939156 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20885050031919662468) 1887582779 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1838402242065086111) 60348626 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12333136760253758289) 2139943015 2147483647).mpr (by norm_num)
theorem First12Slot3Cell5 : (word 208799104 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1705187093 864260538 1516068974 1587545513 874939156 1887582779 60348626 2139943015) = (word 405378508 1375817450 1899182576 388756563 614756434 405184902 1671396549 822413830) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-13410555786176671570) 405378508 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20753144277922306398) 1375817450 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1844388196152744825) 1899182576 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13966466112641449587) 388756563 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-6599553725091473761) 614756434 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17141858782425277959) 405184902 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-557078875078277800) 1671396549 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13922296690898447324) 822413830 2147483647).mpr (by norm_num)
theorem First12Slot3Cell4 : (word 163723511 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 405378508 1375817450 1899182576 388756563 614756434 405184902 1671396549 822413830) = (word 39320695 834167599 520853496 1368202006 820004965 462900112 322576953 1098297769) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (2476796579224832443) 39320695 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21896571627398226791) 834167599 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2673114236872948095) 520853496 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10142624579647532146) 1368202006 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1574062225095648739) 820004965 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15772700610908881990) 462900112 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5203737205709429602) 322576953 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8745847949184447721) 1098297769 2147483647).mpr (by norm_num)
theorem First12Slot3Cell3 : (word 1152615796 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 39320695 834167599 520853496 1368202006 820004965 462900112 322576953 1098297769) = (word 1991902563 1993293988 1185745268 1474490242 1355002953 995306412 697266985 1311031995) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-8959491166317377308) 1991902563 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12492171620818159828) 1993293988 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1660291091745596068) 1185745268 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7606029978387797906) 1474490242 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-5236053646053467548) 1355002953 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9064784203777442113) 995306412 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-990070647972801746) 697266985 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7547248780960748843) 1311031995 2147483647).mpr (by norm_num)
theorem First12Slot3Cell2 : (word 436541436 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1991902563 1993293988 1185745268 1474490242 1355002953 995306412 697266985 1311031995) = (word 2121984086 112030864 1453810258 1173118298 299465178 2106959952 1233358765 1411033173) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-6529272182307803838) 2121984086 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22215880263626400193) 112030864 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1607513526959165504) 1453810258 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14761089177256232075) 1173118298 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2112433949770041133) 299465178 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18677282333722121638) 2106959952 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1837288268308469705) 1233358765 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12506467369481854132) 1411033173 2147483647).mpr (by norm_num)
theorem First12Slot3Cell1 : (word 1679569388 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 2121984086 112030864 1453810258 1173118298 299465178 2106959952 1233358765 1411033173) = (word 555702452 741616760 1915475112 152268779 1539389757 1475695625 1778543691 1252613781) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-5090502975547667538) 555702452 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22372438434224435202) 741616760 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (648924054860395182) 1915475112 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13216567462129963966) 152268779 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (360896199059629793) 1539389757 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17880612796801740497) 1475695625 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1707732616244641987) 1778543691 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12448328550990654681) 1252613781 2147483647).mpr (by norm_num)
theorem First12Slot3Cell0 : (word 1759685250 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 555702452 741616760 1915475112 152268779 1539389757 1475695625 1778543691 1252613781) = (word 527554200 1930128821 1365809325 1850552459 1220918104 1126405093 650716606 327007814) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1323362894350829443) 527554200 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (24883574070535454754) 1930128821 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3356292926870172520) 1365809325 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13174204021711623941) 1850552459 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2393936712013433301) 1220918104 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18157105546546484555) 1126405093 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6318354280519207489) 650716606 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11177359343785989135) 327007814 2147483647).mpr (by norm_num)
def First12Slot3Tail29 : List WideExact := []
theorem First12Slot3Horner29 : horner PinnedGamma First12Slot3Tail29 = (word 0 0 0 0 0 0 0 0) := by rfl
def First12Slot3Tail28 : List WideExact := (word 654007110 941569692 1466912427 1445557885 0 0 0 0) :: First12Slot3Tail29
theorem First12Slot3Horner28 : horner PinnedGamma First12Slot3Tail28 = (word 654007110 941569692 1466912427 1445557885 0 0 0 0) := by
  rw [First12Slot3Tail28]
  exact horner_step _ _ _ _ _ First12Slot3Horner29 First12Slot3Cell28
def First12Slot3Tail27 : List WideExact := (word 1302976455 2002773664 1306479009 1972379587 0 0 0 0) :: First12Slot3Tail28
theorem First12Slot3Horner27 : horner PinnedGamma First12Slot3Tail27 = (word 7112045 1141545825 1935284650 1583785476 1134293157 116179182 1289841072 1826911528) := by
  rw [First12Slot3Tail27]
  exact horner_step _ _ _ _ _ First12Slot3Horner28 First12Slot3Cell27
def First12Slot3Tail26 : List WideExact := (word 2131231418 2108470507 1546185005 721485433 0 0 0 0) :: First12Slot3Tail27
theorem First12Slot3Horner26 : horner PinnedGamma First12Slot3Tail26 = (word 354811668 2044290643 487381501 1771401525 446781165 280060160 1142897686 1115839623) := by
  rw [First12Slot3Tail26]
  exact horner_step _ _ _ _ _ First12Slot3Horner27 First12Slot3Cell26
def First12Slot3Tail25 : List WideExact := (word 1928155348 0 0 0 0 0 0 0) :: First12Slot3Tail26
theorem First12Slot3Horner25 : horner PinnedGamma First12Slot3Tail25 = (word 1877794137 1725384477 425178076 67844261 375415613 53381396 495348269 1232596885) := by
  rw [First12Slot3Tail25]
  exact horner_step _ _ _ _ _ First12Slot3Horner26 First12Slot3Cell25
def First12Slot3Tail24 : List WideExact := (word 592755826 0 0 0 0 0 0 0) :: First12Slot3Tail25
theorem First12Slot3Horner24 : horner PinnedGamma First12Slot3Tail24 = (word 705308008 399799770 1369534871 1336747812 403696856 19020808 1068436548 211945381) := by
  rw [First12Slot3Tail24]
  exact horner_step _ _ _ _ _ First12Slot3Horner25 First12Slot3Cell24
def First12Slot3Tail23 : List WideExact := (word 782954243 0 0 0 0 0 0 0) :: First12Slot3Tail24
theorem First12Slot3Horner23 : horner PinnedGamma First12Slot3Tail23 = (word 1486693041 549493014 1174337047 961876559 622979340 1662439704 134312839 2076500107) := by
  rw [First12Slot3Tail23]
  exact horner_step _ _ _ _ _ First12Slot3Horner24 First12Slot3Cell23
def First12Slot3Tail22 : List WideExact := (word 342892654 0 0 0 0 0 0 0) :: First12Slot3Tail23
theorem First12Slot3Horner22 : horner PinnedGamma First12Slot3Tail22 = (word 1134793304 628200322 170740541 1383151453 505760202 2073176293 1094458844 1153396996) := by
  rw [First12Slot3Tail22]
  exact horner_step _ _ _ _ _ First12Slot3Horner23 First12Slot3Cell22
def First12Slot3Tail21 : List WideExact := (word 985541110 0 0 0 0 0 0 0) :: First12Slot3Tail22
theorem First12Slot3Horner21 : horner PinnedGamma First12Slot3Tail21 = (word 1160261570 789231486 1463692834 940893912 1657613658 523730374 1553491273 626717365) := by
  rw [First12Slot3Tail21]
  exact horner_step _ _ _ _ _ First12Slot3Horner22 First12Slot3Cell21
def First12Slot3Tail20 : List WideExact := (word 2022182994 0 0 0 0 0 0 0) :: First12Slot3Tail21
theorem First12Slot3Horner20 : horner PinnedGamma First12Slot3Tail20 = (word 118462329 1150513143 1590977689 1449452547 371194690 1422293036 156925599 1013027286) := by
  rw [First12Slot3Tail20]
  exact horner_step _ _ _ _ _ First12Slot3Horner21 First12Slot3Cell20
def First12Slot3Tail19 : List WideExact := (word 191578330 0 0 0 0 0 0 0) :: First12Slot3Tail20
theorem First12Slot3Horner19 : horner PinnedGamma First12Slot3Tail19 = (word 645382305 968138450 65624285 481173894 194663665 239317680 1018464173 529729057) := by
  rw [First12Slot3Tail19]
  exact horner_step _ _ _ _ _ First12Slot3Horner20 First12Slot3Cell19
def First12Slot3Tail18 : List WideExact := (word 1569555204 0 0 0 0 0 0 0) :: First12Slot3Tail19
theorem First12Slot3Horner18 : horner PinnedGamma First12Slot3Tail18 = (word 1127119033 1198438037 498417522 1081468154 1097283138 104199671 1188749146 388559364) := by
  rw [First12Slot3Tail18]
  exact horner_step _ _ _ _ _ First12Slot3Horner19 First12Slot3Cell18
def First12Slot3Tail17 : List WideExact := (word 1112125314 0 0 0 0 0 0 0) :: First12Slot3Tail18
theorem First12Slot3Horner17 : horner PinnedGamma First12Slot3Tail17 = (word 208169747 1991935245 12113308 1722505235 1205504240 721571751 871085340 1030371054) := by
  rw [First12Slot3Tail17]
  exact horner_step _ _ _ _ _ First12Slot3Horner18 First12Slot3Cell17
def First12Slot3Tail16 : List WideExact := (word 1194548225 0 0 0 0 0 0 0) :: First12Slot3Tail17
theorem First12Slot3Horner16 : horner PinnedGamma First12Slot3Tail16 = (word 1037653512 29347921 1542881143 449467094 1560099043 1220988512 1170200810 1858169450) := by
  rw [First12Slot3Tail16]
  exact horner_step _ _ _ _ _ First12Slot3Horner17 First12Slot3Cell16
def First12Slot3Tail15 : List WideExact := (word 1019032144 0 0 0 0 0 0 0) :: First12Slot3Tail16
theorem First12Slot3Horner15 : horner PinnedGamma First12Slot3Tail15 = (word 1784565075 360353302 468625012 2139322948 587548211 607466206 373599086 1375240593) := by
  rw [First12Slot3Tail15]
  exact horner_step _ _ _ _ _ First12Slot3Horner16 First12Slot3Cell15
def First12Slot3Tail14 : List WideExact := (word 1342566738 0 0 0 0 0 0 0) :: First12Slot3Tail15
theorem First12Slot3Horner14 : horner PinnedGamma First12Slot3Tail14 = (word 689396299 712122708 232368046 1987358487 464378075 1002701892 1594530153 1636034213) := by
  rw [First12Slot3Tail14]
  exact horner_step _ _ _ _ _ First12Slot3Horner15 First12Slot3Cell14
def First12Slot3Tail13 : List WideExact := (word 1049063817 0 0 0 0 0 0 0) :: First12Slot3Tail14
theorem First12Slot3Horner13 : horner PinnedGamma First12Slot3Tail13 = (word 1364667678 309143026 1570363352 1316473786 1853910187 2090460517 252092548 565374362) := by
  rw [First12Slot3Tail13]
  exact horner_step _ _ _ _ _ First12Slot3Horner14 First12Slot3Cell13
def First12Slot3Tail12 : List WideExact := (word 1484936961 0 0 0 0 0 0 0) :: First12Slot3Tail13
theorem First12Slot3Horner12 : horner PinnedGamma First12Slot3Tail12 = (word 732544907 1386435013 793230987 876510333 146175886 449637909 1064399226 1177712472) := by
  rw [First12Slot3Tail12]
  exact horner_step _ _ _ _ _ First12Slot3Horner13 First12Slot3Cell12
def First12Slot3Tail11 : List WideExact := (word 276639279 0 0 0 0 0 0 0) :: First12Slot3Tail12
theorem First12Slot3Horner11 : horner PinnedGamma First12Slot3Tail11 = (word 889044651 1042394126 1342753597 1793655342 1292499826 1117442041 1360895886 63912158) := by
  rw [First12Slot3Tail11]
  exact horner_step _ _ _ _ _ First12Slot3Horner12 First12Slot3Cell11
def First12Slot3Tail10 : List WideExact := (word 971560750 0 0 0 0 0 0 0) :: First12Slot3Tail11
theorem First12Slot3Horner10 : horner PinnedGamma First12Slot3Tail10 = (word 355318371 867402355 133675636 26734624 728260639 863457161 713937312 325060072) := by
  rw [First12Slot3Tail10]
  exact horner_step _ _ _ _ _ First12Slot3Horner11 First12Slot3Cell10
def First12Slot3Tail9 : List WideExact := (word 1345743802 0 0 0 0 0 0 0) :: First12Slot3Tail10
theorem First12Slot3Horner9 : horner PinnedGamma First12Slot3Tail9 = (word 1238738574 1808123222 320958253 189054363 1625336284 499380914 1426485711 1548121937) := by
  rw [First12Slot3Tail9]
  exact horner_step _ _ _ _ _ First12Slot3Horner10 First12Slot3Cell9
def First12Slot3Tail8 : List WideExact := (word 771373610 0 0 0 0 0 0 0) :: First12Slot3Tail9
theorem First12Slot3Horner8 : horner PinnedGamma First12Slot3Tail8 = (word 1779351333 638417078 105577004 121807507 1180827323 1304097513 428976852 1929460510) := by
  rw [First12Slot3Tail8]
  exact horner_step _ _ _ _ _ First12Slot3Horner9 First12Slot3Cell8
def First12Slot3Tail7 : List WideExact := (word 826944996 0 0 0 0 0 0 0) :: First12Slot3Tail8
theorem First12Slot3Horner7 : horner PinnedGamma First12Slot3Tail7 = (word 170412748 1993944528 1707789778 1091263807 375279314 650050919 1870682898 2086351421) := by
  rw [First12Slot3Tail7]
  exact horner_step _ _ _ _ _ First12Slot3Horner8 First12Slot3Cell7
def First12Slot3Tail6 : List WideExact := (word 1712619850 0 0 0 0 0 0 0) :: First12Slot3Tail7
theorem First12Slot3Horner6 : horner PinnedGamma First12Slot3Tail6 = (word 1705187093 864260538 1516068974 1587545513 874939156 1887582779 60348626 2139943015) := by
  rw [First12Slot3Tail6]
  exact horner_step _ _ _ _ _ First12Slot3Horner7 First12Slot3Cell6
def First12Slot3Tail5 : List WideExact := (word 208799104 0 0 0 0 0 0 0) :: First12Slot3Tail6
theorem First12Slot3Horner5 : horner PinnedGamma First12Slot3Tail5 = (word 405378508 1375817450 1899182576 388756563 614756434 405184902 1671396549 822413830) := by
  rw [First12Slot3Tail5]
  exact horner_step _ _ _ _ _ First12Slot3Horner6 First12Slot3Cell5
def First12Slot3Tail4 : List WideExact := (word 163723511 0 0 0 0 0 0 0) :: First12Slot3Tail5
theorem First12Slot3Horner4 : horner PinnedGamma First12Slot3Tail4 = (word 39320695 834167599 520853496 1368202006 820004965 462900112 322576953 1098297769) := by
  rw [First12Slot3Tail4]
  exact horner_step _ _ _ _ _ First12Slot3Horner5 First12Slot3Cell4
def First12Slot3Tail3 : List WideExact := (word 1152615796 0 0 0 0 0 0 0) :: First12Slot3Tail4
theorem First12Slot3Horner3 : horner PinnedGamma First12Slot3Tail3 = (word 1991902563 1993293988 1185745268 1474490242 1355002953 995306412 697266985 1311031995) := by
  rw [First12Slot3Tail3]
  exact horner_step _ _ _ _ _ First12Slot3Horner4 First12Slot3Cell3
def First12Slot3Tail2 : List WideExact := (word 436541436 0 0 0 0 0 0 0) :: First12Slot3Tail3
theorem First12Slot3Horner2 : horner PinnedGamma First12Slot3Tail2 = (word 2121984086 112030864 1453810258 1173118298 299465178 2106959952 1233358765 1411033173) := by
  rw [First12Slot3Tail2]
  exact horner_step _ _ _ _ _ First12Slot3Horner3 First12Slot3Cell2
def First12Slot3Tail1 : List WideExact := (word 1679569388 0 0 0 0 0 0 0) :: First12Slot3Tail2
theorem First12Slot3Horner1 : horner PinnedGamma First12Slot3Tail1 = (word 555702452 741616760 1915475112 152268779 1539389757 1475695625 1778543691 1252613781) := by
  rw [First12Slot3Tail1]
  exact horner_step _ _ _ _ _ First12Slot3Horner2 First12Slot3Cell1
def First12Slot3Tail0 : List WideExact := (word 1759685250 0 0 0 0 0 0 0) :: First12Slot3Tail1
theorem First12Slot3Horner0 : horner PinnedGamma First12Slot3Tail0 = (word 527554200 1930128821 1365809325 1850552459 1220918104 1126405093 650716606 327007814) := by
  rw [First12Slot3Tail0]
  exact horner_step _ _ _ _ _ First12Slot3Horner1 First12Slot3Cell0
theorem First12Slot3Spine : List.ofFn First12Slot3 = First12Slot3Tail0 := by rfl
attribute [local irreducible] PinnedGamma word
theorem First12Slot3Actual : TwoFoldExtraction.batchedWord
    (LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
      (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2) PinnedGamma
    (AspisR1.childIndex (⟨219971,by omega⟩ : Fin 262144) 3) = (word 527554200 1930128821 1365809325 1850552459 1220918104 1126405093 650716606 327007814) := by
  rw [first_batched_horner,First12Word3,First12Slot3Spine,First12Slot3Horner0]
#print axioms First12Slot3Actual
end AspisRefine.PinnedArithmetic
