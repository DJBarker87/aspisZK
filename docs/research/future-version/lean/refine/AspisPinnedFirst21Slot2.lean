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
theorem First21Slot2Cell28 : (word 93916805 1690641487 1830129955 920063455 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 0 0 0 0 0 0 0 0) = (word 93916805 1690641487 1830129955 920063455 0 0 0 0) := by
  exact horner_zero_cell _ _
theorem First21Slot2Cell27 : (word 2138167432 1557144077 1420713557 22998917 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 93916805 1690641487 1830129955 920063455 0 0 0 0) = (word 1482286655 1521381421 726871979 749829824 182941124 1178988347 290644955 2107843350) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-182104101374930002) 1482286655 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10938171153941139135) 1521381421 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (347438614016064643) 726871979 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5701142891782762557) 749829824 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2096794150755494884) 182941124 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7528084866543627424) 1178988347 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1623328890305147342) 290644955 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6019184467494715986) 2107843350 2147483647).mpr (by norm_num)
theorem First21Slot2Cell26 : (word 2112539989 468919701 1939738141 566591058 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1482286655 1521381421 726871979 749829824 182941124 1178988347 290644955 2107843350) = (word 1077002135 652143653 714051653 1731623150 111412504 399883686 1362099170 1219633489) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-12038300225252424666) 1077002135 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16015422827928387511) 652143653 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3208811803125511439) 714051653 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10816116999076271799) 1731623150 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-7203908108360950371) 111412504 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15156205757846416375) 399883686 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1468371199591357558) 1362099170 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9712500052582116002) 1219633489 2147483647).mpr (by norm_num)
theorem First21Slot2Cell25 : (word 924402148 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1077002135 652143653 714051653 1731623150 111412504 399883686 1362099170 1219633489) = (word 1251868784 273517237 366010453 487071082 1710657259 1681641090 493277145 1610859385) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-6773066655772997396) 1251868784 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19125197062161356773) 273517237 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-339316975799116207) 366010453 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9507295033609861244) 487071082 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2108270321164699572) 1710657259 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14188637034669373973) 1681641090 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-93526408436950171) 493277145 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9237984331096125404) 1610859385 2147483647).mpr (by norm_num)
theorem First21Slot2Cell24 : (word 1662021864 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1251868784 273517237 366010453 487071082 1710657259 1681641090 493277145 1610859385) = (word 521729831 1545376079 586243970 705942720 505204210 1979351102 1527130596 1066580439) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-7419250601918863005) 521729831 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15006758882336252393) 1545376079 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (643746139745765402) 586243970 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11128887389109376130) 705942720 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1784029959159735926) 505204210 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12917458820547112837) 1979351102 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1348355913477096646) 1527130596 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9302784243725662175) 1066580439 2147483647).mpr (by norm_num)
theorem First21Slot2Cell23 : (word 1408220671 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 521729831 1545376079 586243970 705942720 505204210 1979351102 1527130596 1066580439) = (word 279596187 205563107 136284075 116232263 283465755 233404858 786779830 450379699) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-6022062617180266317) 279596187 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19715690037066087836) 205563107 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2602164919866948074) 136284075 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12905002545948000610) 116232263 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2987715601749616863) 283465755 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16638521014482480204) 233404858 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-944909197769346) 786779830 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10218414022571199709) 450379699 2147483647).mpr (by norm_num)
theorem First21Slot2Cell22 : (word 594045972 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 279596187 205563107 136284075 116232263 283465755 233404858 786779830 450379699) = (word 1513979732 212939804 1073028933 1983078041 831497258 2008453291 941793005 490259634) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-295666341573929658) 1513979732 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7182056502651887470) 212939804 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (636454670894290680) 1073028933 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3529717590785734580) 1983078041 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (691761039659524650) 831497258 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5556779168160237118) 2008453291 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1161349695426444323) 941793005 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2666738452383691701) 490259634 2147483647).mpr (by norm_num)
theorem First21Slot2Cell21 : (word 79428992 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1513979732 212939804 1073028933 1983078041 831497258 2008453291 941793005 490259634) = (word 1683857971 1258928797 2007936662 1391528971 970922925 1168114323 1734023581 1609375201) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-5007232371861739307) 1683857971 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19508105122667580953) 1258928797 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (789893224515905327) 2007936662 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12840362497027131575) 1391528971 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (572801331349756960) 970922925 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14467632749454904294) 1168114323 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (524205922517410969) 1734023581 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12116562389678146375) 1609375201 2147483647).mpr (by norm_num)
theorem First21Slot2Cell20 : (word 1620297879 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1683857971 1258928797 2007936662 1391528971 970922925 1168114323 1734023581 1609375201) = (word 2137023270 1862309733 1743388152 1594320048 211494201 1254464985 1942843879 460953480) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-3670704496591089731) 2137023270 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (29257546572728711215) 1862309733 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2484437694964629537) 1743388152 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15614966185821495974) 1594320048 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (107847689820755819) 211494201 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22157805639017230379) 1254464985 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4146304051102363333) 1942843879 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14179166935508094237) 460953480 2147483647).mpr (by norm_num)
theorem First21Slot2Cell19 : (word 98907975 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 2137023270 1862309733 1743388152 1594320048 211494201 1254464985 1942843879 460953480) = (word 1401576357 37643251 2035369975 2082829116 1332963657 1364377024 1197101284 1104540292) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (668139937735831598) 1401576357 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (27054277146352955514) 37643251 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2529693943874632061) 2035369975 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15243395895552547742) 2082829116 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2849520892480608506) 1332963657 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21348960276433944887) 1364377024 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3297512614201136227) 1197101284 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12867704417447536774) 1104540292 2147483647).mpr (by norm_num)
theorem First21Slot2Cell18 : (word 566460457 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1401576357 37643251 2035369975 2082829116 1332963657 1364377024 1197101284 1104540292) = (word 1318377904 232514837 1496717054 139184786 1940007628 1939469318 2050073280 413300009) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4051080059530411675) 1318377904 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (25789255254495213319) 232514837 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3298342226088293743) 1496717054 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13914032902558622758) 139184786 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1146105036432120290) 1940007628 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17483231267047088025) 1939469318 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3574052830979192454) 2050073280 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14113793154526604533) 413300009 2147483647).mpr (by norm_num)
theorem First21Slot2Cell17 : (word 1713229657 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1318377904 232514837 1496717054 139184786 1940007628 1939469318 2050073280 413300009) = (word 1936898437 1062837951 1552413358 993311567 259267192 1791049090 1271212061 222054626) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (6546551344449105406) 1936898437 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (23747212469130200802) 1062837951 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6246160949270171161) 1552413358 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13828949693660406360) 993311567 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8057366765586420146) 259267192 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17547368052154675443) 1791049090 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7596065735666818311) 1271212061 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10669001626726725624) 222054626 2147483647).mpr (by norm_num)
theorem First21Slot2Cell16 : (word 1116783459 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1936898437 1062837951 1552413358 993311567 259267192 1791049090 1271212061 222054626) = (word 1866974082 1144505059 650582812 305968294 1164580089 1566623514 1602582203 1776792258) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1412558098539933516) 1866974082 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20234519454305278566) 1144505059 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2155965160084213076) 650582812 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12592656143512797325) 305968294 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3318447364943845473) 1164580089 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16367281315664904144) 1566623514 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2923175570342874456) 1602582203 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10680040263310209711) 1776792258 2147483647).mpr (by norm_num)
theorem First21Slot2Cell15 : (word 573109361 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1866974082 1144505059 650582812 305968294 1164580089 1566623514 1602582203 1776792258) = (word 1170589680 1823748482 194017526 1217155143 647486581 743944838 241419806 646767639) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4421300558179269937) 1170589680 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22446615228450825791) 1823748482 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1315772598034585740) 194017526 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14002971114970757169) 1217155143 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (94792344745169456) 647486581 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19554629161363944262) 743944838 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2870911722593761309) 241419806 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10783478521469577963) 646767639 2147483647).mpr (by norm_num)
theorem First21Slot2Cell14 : (word 1358054119 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1170589680 1823748482 194017526 1217155143 647486581 743944838 241419806 646767639) = (word 1518516735 205358563 1408923203 632314777 152511832 58561319 241546372 467310907) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-7000569292805586082) 1518516735 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11776579380793304262) 205358563 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1168627066331328892) 1408923203 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9491091208781568321) 632314777 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3651160438882815105) 152511832 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11063104866228206751) 58561319 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1307649461531370232) 241546372 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7569916172238265324) 467310907 2147483647).mpr (by norm_num)
theorem First21Slot2Cell13 : (word 1013587864 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1518516735 205358563 1408923203 632314777 152511832 58561319 241546372 467310907) = (word 2141874990 872151552 948199816 103739514 1924515404 1584191046 376311796 883674474) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1318477755067798046) 2141874990 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10712637653270272926) 872151552 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3408738443514599020) 948199816 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5032135367114061712) 103739514 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2296710228117727931) 1924515404 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7883033552674128837) 1584191046 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3047493786135974156) 376311796 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5417097289364734680) 883674474 2147483647).mpr (by norm_num)
theorem First21Slot2Cell12 : (word 1981061042 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 2141874990 872151552 948199816 103739514 1924515404 1584191046 376311796 883674474) = (word 87977545 91794579 2084159891 1216629022 537258030 1552065684 1312848035 899577050) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-159331314298090430) 87977545 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15508407867513687804) 91794579 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4348444116397863886) 2084159891 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12102283895070548722) 1216629022 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2943787634865015210) 537258030 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14018779317956852106) 1552065684 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4423282954356860880) 1312848035 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9194107951679169512) 899577050 2147483647).mpr (by norm_num)
theorem First21Slot2Cell11 : (word 1739165300 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 87977545 91794579 2084159891 1216629022 537258030 1552065684 1312848035 899577050) = (word 1209228470 338667885 1975308227 59835190 132139319 924613179 1108384709 1676958990) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-2550366730612584762) 1209228470 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21824919044019210479) 338667885 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (433507556518039069) 1975308227 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10772926305932330088) 59835190 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-444843656726636771) 132139319 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14240925954319359184) 924613179 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2901246940019294804) 1108384709 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11259121684029079043) 1676958990 2147483647).mpr (by norm_num)
theorem First21Slot2Cell10 : (word 144439701 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1209228470 338667885 1975308227 59835190 132139319 924613179 1108384709 1676958990) = (word 834348776 208765404 542803440 1001121688 533645531 761468621 779937306 2127861655) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-1385086033327241286) 834348776 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19636725856483290519) 208765404 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1563460862557386546) 542803440 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9044225709322850524) 1001121688 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (46158752776638099) 533645531 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15065488674499877512) 761468621 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4149733143237051772) 779937306 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8902500169228781085) 2127861655 2147483647).mpr (by norm_num)
theorem First21Slot2Cell9 : (word 1924619802 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 834348776 208765404 542803440 1001121688 533645531 761468621 779937306 2127861655) = (word 1670479483 1450856498 203286501 1513904631 678284704 1912863602 71407121 165827046) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-10937890947083017671) 1670479483 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16332960465978500651) 1450856498 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1709968329422932437) 203286501 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8770535997131583979) 1513904631 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-5148719053777033464) 678284704 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12876139714693923261) 1912863602 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-504634742595699887) 71407121 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8773323077369994286) 165827046 2147483647).mpr (by norm_num)
theorem First21Slot2Cell8 : (word 1875994374 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1670479483 1450856498 203286501 1513904631 678284704 1912863602 71407121 165827046) = (word 1301867617 1453278107 2026788270 1385247611 22366921 1751529101 254335808 376918971) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-6817496778119436599) 1301867617 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11556144974565206616) 1453278107 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1398266000417383239) 2026788270 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11435177834841989162) 1385247611 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2215620623037351623) 22366921 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11307601990723100248) 1751529101 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2057679217817711630) 254335808 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9279996254675598559) 376918971 2147483647).mpr (by norm_num)
theorem First21Slot2Cell7 : (word 1468439146 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1301867617 1453278107 2026788270 1385247611 22366921 1751529101 254335808 376918971) = (word 1595983760 1535430655 1724584496 371188699 1545116831 1264728906 645953364 252618874) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-3594872588949003593) 1595983760 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17509364184121953298) 1535430655 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-627757284164399606) 1724584496 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11648528983390166287) 371188699 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1988803523272513239) 1545116831 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13929727409961144506) 1264728906 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (754157237694487374) 645953364 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11282168086262319173) 252618874 2147483647).mpr (by norm_num)
theorem First21Slot2Cell6 : (word 1768153676 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1595983760 1535430655 1724584496 371188699 1545116831 1264728906 645953364 252618874) = (word 1388459825 1801872790 25084637 1521338892 1652764416 1920790278 571339085 49238918) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (3512101914978761478) 1388459825 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18129980878845190776) 1801872790 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4712879302632258905) 25084637 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12282778781361595799) 1521338892 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3714209087390229511) 1652764416 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14738238618412479268) 1920790278 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5484278441615674605) 571339085 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9681825105087681086) 49238918 2147483647).mpr (by norm_num)
theorem First21Slot2Cell5 : (word 1185240162 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1388459825 1801872790 25084637 1521338892 1652764416 1920790278 571339085 49238918) = (word 1812351076 1799053538 214315117 1795112895 33901920 979658590 1108816806 1273173106) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-5111504440940710704) 1812351076 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15085304342519470112) 1799053538 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (246862415192137807) 214315117 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13844870148231104421) 1795112895 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-607236834067481922) 33901920 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13609321833783909159) 979658590 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-417244258195741047) 1108816806 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10318206338634600562) 1273173106 2147483647).mpr (by norm_num)
theorem First21Slot2Cell4 : (word 622267602 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1812351076 1799053538 214315117 1795112895 33901920 979658590 1108816806 1273173106) = (word 212373982 1489925941 1955540977 1451841852 13079941 1349738039 736246256 244140068) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-10089178144646857213) 212373982 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19044710780742510615) 1489925941 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2333054132252800847) 1955540977 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12426801726288272529) 1451841852 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4388934007931742726) 13079941 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16919023849953720602) 1349738039 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2249147094070763348) 736246256 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10493828907466892428) 244140068 2147483647).mpr (by norm_num)
theorem First21Slot2Cell3 : (word 2106655796 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 212373982 1489925941 1955540977 1451841852 13079941 1349738039 736246256 244140068) = (word 760365041 313318727 1877547996 10371132 2076677600 879438759 1298582569 36001532) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-2974282818330309408) 760365041 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18268087816290454298) 313318727 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1291870847421356225) 1877547996 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10557913562323600213) 10371132 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2527307804110409729) 2076677600 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13049543746083395033) 879438759 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (823375455243230447) 1298582569 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10406691771131975915) 36001532 2147483647).mpr (by norm_num)
theorem First21Slot2Cell2 : (word 1583347689 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 760365041 313318727 1877547996 10371132 2076677600 879438759 1298582569 36001532) = (word 1358476044 1223856927 2032461774 472788941 2134867965 1257823097 670037633 1824918250) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (8963719915008533376) 1358476044 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18702745763701035711) 1223856927 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7684255491729194109) 2032461774 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10033609903579404723) 472788941 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8011718985330511884) 2134867965 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12488344698997036234) 1257823097 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8612182330274396697) 670037633 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8026722023038042267) 1824918250 2147483647).mpr (by norm_num)
theorem First21Slot2Cell1 : (word 1926640976 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1358476044 1223856927 2032461774 472788941 2134867965 1257823097 670037633 1824918250) = (word 192572228 478846304 2013260412 921490653 1240381691 1873581878 401959919 868352449) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-3633581831345630690) 192572228 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (23876334864181955902) 478846304 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3625120449482056397) 2013260412 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14494089122821579347) 921490653 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-714635633963531359) 1240381691 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18634521750778829208) 1873581878 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5579898859533228808) 401959919 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12756118151846188543) 868352449 2147483647).mpr (by norm_num)
theorem First21Slot2Cell0 : (word 1357848114 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 192572228 478846304 2013260412 921490653 1240381691 1873581878 401959919 868352449) = (word 537914876 1063245095 1621410554 91641561 1170220780 2090299223 1577860724 1154825062) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-3848748147557601770) 537914876 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18188171319798733373) 1063245095 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (477082810417865319) 1621410554 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11273150858102163682) 91641561 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1776262022664732487) 1170220780 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12599834989855521024) 2090299223 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2746196198813817003) 1577860724 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11217382579311013720) 1154825062 2147483647).mpr (by norm_num)
def First21Slot2Tail29 : List WideExact := []
theorem First21Slot2Horner29 : horner PinnedGamma First21Slot2Tail29 = (word 0 0 0 0 0 0 0 0) := by rfl
def First21Slot2Tail28 : List WideExact := (word 93916805 1690641487 1830129955 920063455 0 0 0 0) :: First21Slot2Tail29
theorem First21Slot2Horner28 : horner PinnedGamma First21Slot2Tail28 = (word 93916805 1690641487 1830129955 920063455 0 0 0 0) := by
  rw [First21Slot2Tail28]
  exact horner_step _ _ _ _ _ First21Slot2Horner29 First21Slot2Cell28
def First21Slot2Tail27 : List WideExact := (word 2138167432 1557144077 1420713557 22998917 0 0 0 0) :: First21Slot2Tail28
theorem First21Slot2Horner27 : horner PinnedGamma First21Slot2Tail27 = (word 1482286655 1521381421 726871979 749829824 182941124 1178988347 290644955 2107843350) := by
  rw [First21Slot2Tail27]
  exact horner_step _ _ _ _ _ First21Slot2Horner28 First21Slot2Cell27
def First21Slot2Tail26 : List WideExact := (word 2112539989 468919701 1939738141 566591058 0 0 0 0) :: First21Slot2Tail27
theorem First21Slot2Horner26 : horner PinnedGamma First21Slot2Tail26 = (word 1077002135 652143653 714051653 1731623150 111412504 399883686 1362099170 1219633489) := by
  rw [First21Slot2Tail26]
  exact horner_step _ _ _ _ _ First21Slot2Horner27 First21Slot2Cell26
def First21Slot2Tail25 : List WideExact := (word 924402148 0 0 0 0 0 0 0) :: First21Slot2Tail26
theorem First21Slot2Horner25 : horner PinnedGamma First21Slot2Tail25 = (word 1251868784 273517237 366010453 487071082 1710657259 1681641090 493277145 1610859385) := by
  rw [First21Slot2Tail25]
  exact horner_step _ _ _ _ _ First21Slot2Horner26 First21Slot2Cell25
def First21Slot2Tail24 : List WideExact := (word 1662021864 0 0 0 0 0 0 0) :: First21Slot2Tail25
theorem First21Slot2Horner24 : horner PinnedGamma First21Slot2Tail24 = (word 521729831 1545376079 586243970 705942720 505204210 1979351102 1527130596 1066580439) := by
  rw [First21Slot2Tail24]
  exact horner_step _ _ _ _ _ First21Slot2Horner25 First21Slot2Cell24
def First21Slot2Tail23 : List WideExact := (word 1408220671 0 0 0 0 0 0 0) :: First21Slot2Tail24
theorem First21Slot2Horner23 : horner PinnedGamma First21Slot2Tail23 = (word 279596187 205563107 136284075 116232263 283465755 233404858 786779830 450379699) := by
  rw [First21Slot2Tail23]
  exact horner_step _ _ _ _ _ First21Slot2Horner24 First21Slot2Cell23
def First21Slot2Tail22 : List WideExact := (word 594045972 0 0 0 0 0 0 0) :: First21Slot2Tail23
theorem First21Slot2Horner22 : horner PinnedGamma First21Slot2Tail22 = (word 1513979732 212939804 1073028933 1983078041 831497258 2008453291 941793005 490259634) := by
  rw [First21Slot2Tail22]
  exact horner_step _ _ _ _ _ First21Slot2Horner23 First21Slot2Cell22
def First21Slot2Tail21 : List WideExact := (word 79428992 0 0 0 0 0 0 0) :: First21Slot2Tail22
theorem First21Slot2Horner21 : horner PinnedGamma First21Slot2Tail21 = (word 1683857971 1258928797 2007936662 1391528971 970922925 1168114323 1734023581 1609375201) := by
  rw [First21Slot2Tail21]
  exact horner_step _ _ _ _ _ First21Slot2Horner22 First21Slot2Cell21
def First21Slot2Tail20 : List WideExact := (word 1620297879 0 0 0 0 0 0 0) :: First21Slot2Tail21
theorem First21Slot2Horner20 : horner PinnedGamma First21Slot2Tail20 = (word 2137023270 1862309733 1743388152 1594320048 211494201 1254464985 1942843879 460953480) := by
  rw [First21Slot2Tail20]
  exact horner_step _ _ _ _ _ First21Slot2Horner21 First21Slot2Cell20
def First21Slot2Tail19 : List WideExact := (word 98907975 0 0 0 0 0 0 0) :: First21Slot2Tail20
theorem First21Slot2Horner19 : horner PinnedGamma First21Slot2Tail19 = (word 1401576357 37643251 2035369975 2082829116 1332963657 1364377024 1197101284 1104540292) := by
  rw [First21Slot2Tail19]
  exact horner_step _ _ _ _ _ First21Slot2Horner20 First21Slot2Cell19
def First21Slot2Tail18 : List WideExact := (word 566460457 0 0 0 0 0 0 0) :: First21Slot2Tail19
theorem First21Slot2Horner18 : horner PinnedGamma First21Slot2Tail18 = (word 1318377904 232514837 1496717054 139184786 1940007628 1939469318 2050073280 413300009) := by
  rw [First21Slot2Tail18]
  exact horner_step _ _ _ _ _ First21Slot2Horner19 First21Slot2Cell18
def First21Slot2Tail17 : List WideExact := (word 1713229657 0 0 0 0 0 0 0) :: First21Slot2Tail18
theorem First21Slot2Horner17 : horner PinnedGamma First21Slot2Tail17 = (word 1936898437 1062837951 1552413358 993311567 259267192 1791049090 1271212061 222054626) := by
  rw [First21Slot2Tail17]
  exact horner_step _ _ _ _ _ First21Slot2Horner18 First21Slot2Cell17
def First21Slot2Tail16 : List WideExact := (word 1116783459 0 0 0 0 0 0 0) :: First21Slot2Tail17
theorem First21Slot2Horner16 : horner PinnedGamma First21Slot2Tail16 = (word 1866974082 1144505059 650582812 305968294 1164580089 1566623514 1602582203 1776792258) := by
  rw [First21Slot2Tail16]
  exact horner_step _ _ _ _ _ First21Slot2Horner17 First21Slot2Cell16
def First21Slot2Tail15 : List WideExact := (word 573109361 0 0 0 0 0 0 0) :: First21Slot2Tail16
theorem First21Slot2Horner15 : horner PinnedGamma First21Slot2Tail15 = (word 1170589680 1823748482 194017526 1217155143 647486581 743944838 241419806 646767639) := by
  rw [First21Slot2Tail15]
  exact horner_step _ _ _ _ _ First21Slot2Horner16 First21Slot2Cell15
def First21Slot2Tail14 : List WideExact := (word 1358054119 0 0 0 0 0 0 0) :: First21Slot2Tail15
theorem First21Slot2Horner14 : horner PinnedGamma First21Slot2Tail14 = (word 1518516735 205358563 1408923203 632314777 152511832 58561319 241546372 467310907) := by
  rw [First21Slot2Tail14]
  exact horner_step _ _ _ _ _ First21Slot2Horner15 First21Slot2Cell14
def First21Slot2Tail13 : List WideExact := (word 1013587864 0 0 0 0 0 0 0) :: First21Slot2Tail14
theorem First21Slot2Horner13 : horner PinnedGamma First21Slot2Tail13 = (word 2141874990 872151552 948199816 103739514 1924515404 1584191046 376311796 883674474) := by
  rw [First21Slot2Tail13]
  exact horner_step _ _ _ _ _ First21Slot2Horner14 First21Slot2Cell13
def First21Slot2Tail12 : List WideExact := (word 1981061042 0 0 0 0 0 0 0) :: First21Slot2Tail13
theorem First21Slot2Horner12 : horner PinnedGamma First21Slot2Tail12 = (word 87977545 91794579 2084159891 1216629022 537258030 1552065684 1312848035 899577050) := by
  rw [First21Slot2Tail12]
  exact horner_step _ _ _ _ _ First21Slot2Horner13 First21Slot2Cell12
def First21Slot2Tail11 : List WideExact := (word 1739165300 0 0 0 0 0 0 0) :: First21Slot2Tail12
theorem First21Slot2Horner11 : horner PinnedGamma First21Slot2Tail11 = (word 1209228470 338667885 1975308227 59835190 132139319 924613179 1108384709 1676958990) := by
  rw [First21Slot2Tail11]
  exact horner_step _ _ _ _ _ First21Slot2Horner12 First21Slot2Cell11
def First21Slot2Tail10 : List WideExact := (word 144439701 0 0 0 0 0 0 0) :: First21Slot2Tail11
theorem First21Slot2Horner10 : horner PinnedGamma First21Slot2Tail10 = (word 834348776 208765404 542803440 1001121688 533645531 761468621 779937306 2127861655) := by
  rw [First21Slot2Tail10]
  exact horner_step _ _ _ _ _ First21Slot2Horner11 First21Slot2Cell10
def First21Slot2Tail9 : List WideExact := (word 1924619802 0 0 0 0 0 0 0) :: First21Slot2Tail10
theorem First21Slot2Horner9 : horner PinnedGamma First21Slot2Tail9 = (word 1670479483 1450856498 203286501 1513904631 678284704 1912863602 71407121 165827046) := by
  rw [First21Slot2Tail9]
  exact horner_step _ _ _ _ _ First21Slot2Horner10 First21Slot2Cell9
def First21Slot2Tail8 : List WideExact := (word 1875994374 0 0 0 0 0 0 0) :: First21Slot2Tail9
theorem First21Slot2Horner8 : horner PinnedGamma First21Slot2Tail8 = (word 1301867617 1453278107 2026788270 1385247611 22366921 1751529101 254335808 376918971) := by
  rw [First21Slot2Tail8]
  exact horner_step _ _ _ _ _ First21Slot2Horner9 First21Slot2Cell8
def First21Slot2Tail7 : List WideExact := (word 1468439146 0 0 0 0 0 0 0) :: First21Slot2Tail8
theorem First21Slot2Horner7 : horner PinnedGamma First21Slot2Tail7 = (word 1595983760 1535430655 1724584496 371188699 1545116831 1264728906 645953364 252618874) := by
  rw [First21Slot2Tail7]
  exact horner_step _ _ _ _ _ First21Slot2Horner8 First21Slot2Cell7
def First21Slot2Tail6 : List WideExact := (word 1768153676 0 0 0 0 0 0 0) :: First21Slot2Tail7
theorem First21Slot2Horner6 : horner PinnedGamma First21Slot2Tail6 = (word 1388459825 1801872790 25084637 1521338892 1652764416 1920790278 571339085 49238918) := by
  rw [First21Slot2Tail6]
  exact horner_step _ _ _ _ _ First21Slot2Horner7 First21Slot2Cell6
def First21Slot2Tail5 : List WideExact := (word 1185240162 0 0 0 0 0 0 0) :: First21Slot2Tail6
theorem First21Slot2Horner5 : horner PinnedGamma First21Slot2Tail5 = (word 1812351076 1799053538 214315117 1795112895 33901920 979658590 1108816806 1273173106) := by
  rw [First21Slot2Tail5]
  exact horner_step _ _ _ _ _ First21Slot2Horner6 First21Slot2Cell5
def First21Slot2Tail4 : List WideExact := (word 622267602 0 0 0 0 0 0 0) :: First21Slot2Tail5
theorem First21Slot2Horner4 : horner PinnedGamma First21Slot2Tail4 = (word 212373982 1489925941 1955540977 1451841852 13079941 1349738039 736246256 244140068) := by
  rw [First21Slot2Tail4]
  exact horner_step _ _ _ _ _ First21Slot2Horner5 First21Slot2Cell4
def First21Slot2Tail3 : List WideExact := (word 2106655796 0 0 0 0 0 0 0) :: First21Slot2Tail4
theorem First21Slot2Horner3 : horner PinnedGamma First21Slot2Tail3 = (word 760365041 313318727 1877547996 10371132 2076677600 879438759 1298582569 36001532) := by
  rw [First21Slot2Tail3]
  exact horner_step _ _ _ _ _ First21Slot2Horner4 First21Slot2Cell3
def First21Slot2Tail2 : List WideExact := (word 1583347689 0 0 0 0 0 0 0) :: First21Slot2Tail3
theorem First21Slot2Horner2 : horner PinnedGamma First21Slot2Tail2 = (word 1358476044 1223856927 2032461774 472788941 2134867965 1257823097 670037633 1824918250) := by
  rw [First21Slot2Tail2]
  exact horner_step _ _ _ _ _ First21Slot2Horner3 First21Slot2Cell2
def First21Slot2Tail1 : List WideExact := (word 1926640976 0 0 0 0 0 0 0) :: First21Slot2Tail2
theorem First21Slot2Horner1 : horner PinnedGamma First21Slot2Tail1 = (word 192572228 478846304 2013260412 921490653 1240381691 1873581878 401959919 868352449) := by
  rw [First21Slot2Tail1]
  exact horner_step _ _ _ _ _ First21Slot2Horner2 First21Slot2Cell1
def First21Slot2Tail0 : List WideExact := (word 1357848114 0 0 0 0 0 0 0) :: First21Slot2Tail1
theorem First21Slot2Horner0 : horner PinnedGamma First21Slot2Tail0 = (word 537914876 1063245095 1621410554 91641561 1170220780 2090299223 1577860724 1154825062) := by
  rw [First21Slot2Tail0]
  exact horner_step _ _ _ _ _ First21Slot2Horner1 First21Slot2Cell0
theorem First21Slot2Spine : List.ofFn First21Slot2 = First21Slot2Tail0 := by rfl
attribute [local irreducible] PinnedGamma word
theorem First21Slot2Actual : TwoFoldExtraction.batchedWord
    (LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
      (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2) PinnedGamma
    (AspisR1.childIndex (⟨187875,by omega⟩ : Fin 262144) 2) = (word 537914876 1063245095 1621410554 91641561 1170220780 2090299223 1577860724 1154825062) := by
  rw [first_batched_horner,First21Word2,First21Slot2Spine,First21Slot2Horner0]
#print axioms First21Slot2Actual
end AspisRefine.PinnedArithmetic
