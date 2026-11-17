import AspisPinnedFirst06Inputs
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft OraclePortStoredDecisionDraftC4
open AspisRefine.Pinned AspisRefine.PinnedCertificates
attribute [local irreducible] proofBytes words
theorem First06Slot0Cell28 : (word 276066092 463799986 1273885595 1069291301 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 0 0 0 0 0 0 0 0) = (word 276066092 463799986 1273885595 1069291301 0 0 0 0) := by
  exact horner_zero_cell _ _
theorem First06Slot0Cell27 : (word 2067866848 851539959 1809327409 1535367355 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 276066092 463799986 1273885595 1069291301 0 0 0 0) = (word 1569724999 563016593 499106891 480162014 350560321 2031682697 970805124 1780388608) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-710155493120274535) 1569724999 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7824376234131024410) 563016593 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (870345953357829690) 499106891 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3584134019591430928) 480162014 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-614747376485848264) 350560321 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4540546016152289138) 2031682697 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (935853827937250130) 970805124 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4642958044295094148) 1780388608 2147483647).mpr (by norm_num)
theorem First06Slot0Cell26 : (word 1424880966 380802174 1316807441 209011315 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1569724999 563016593 499106891 480162014 350560321 2031682697 970805124 1780388608) = (word 1465295196 2133241137 742890121 1365928276 870739443 1681415452 77169925 1515480657) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-8499394633720236507) 1465295196 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17159370650006193100) 2133241137 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2038108580378755981) 742890121 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11544592094425065122) 1365928276 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3075828562448252540) 870739443 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15589086946377940258) 1681415452 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-302226551217522710) 77169925 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9826769581880180882) 1515480657 2147483647).mpr (by norm_num)
theorem First06Slot0Cell25 : (word 2140427237 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1465295196 2133241137 742890121 1365928276 870739443 1681415452 77169925 1515480657) = (word 22473367 1317815900 1356746845 1222917697 860263218 225059337 848580044 1437016639) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-12289229554405399312) 22473367 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17380952306855521863) 1317815900 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2925994680836111952) 1356746845 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13825036841246225082) 1222917697 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-7115147963474461196) 860263218 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16176034551094607509) 225059337 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1802123212916971308) 848580044 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11890430579065260803) 1437016639 2147483647).mpr (by norm_num)
theorem First06Slot0Cell24 : (word 1213773082 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 22473367 1317815900 1356746845 1222917697 860263218 225059337 848580044 1437016639) = (word 1377661141 63917200 1500776091 766788272 2085880022 2105403006 972310287 1907992837) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-6903503401469228960) 1377661141 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19105498170835505619) 63917200 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-417573119154516048) 1500776091 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9676719414042364059) 766788272 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4613286512281296864) 2085880022 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13577962442597641390) 2105403006 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1439096206633656911) 972310287 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9465914322233215787) 1907992837 2147483647).mpr (by norm_num)
theorem First06Slot0Cell23 : (word 1653094023 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1377661141 63917200 1500776091 766788272 2085880022 2105403006 972310287 1907992837) = (word 1302605393 1991243505 650105735 523859761 7099328 576256512 281446761 1509379069) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-5982184770397918968) 1302605393 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (23693317508909027697) 1991243505 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2476293108737029274) 650105735 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14797243068826565334) 523859761 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-250953158717377309) 7099328 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18089596917209278689) 576256512 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4059243718066823193) 281446761 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13409985184506552071) 1509379069 2147483647).mpr (by norm_num)
theorem First06Slot0Cell22 : (word 729514705 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1302605393 1991243505 650105735 523859761 7099328 576256512 281446761 1509379069) = (word 1551231252 697379133 242960821 1979985766 551163543 2074162276 1392556985 1656992200) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-8211579580954136235) 1551231252 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13245817800559949570) 697379133 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2297630010376130982) 242960821 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8914485734876312654) 1979985766 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-5686431113523848055) 551163543 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13053894074553054563) 2074162276 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-852436949314983551) 1392556985 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7408122968756572313) 1656992200 2147483647).mpr (by norm_num)
theorem First06Slot0Cell21 : (word 1716960273 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1551231252 697379133 242960821 1979985766 551163543 2074162276 1392556985 1656992200) = (word 1666026525 1198016625 1032111470 954309694 1027279409 1761972673 1480739847 2134219435) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-12603631876773528331) 1666026525 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22227247715994710108) 1198016625 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2860770027933809715) 1032111470 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14563409991616322503) 954309694 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4362823738948664231) 1027279409 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18334853850976000223) 1761972673 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2262813385050518118) 1480739847 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13036359312289608502) 2134219435 2147483647).mpr (by norm_num)
theorem First06Slot0Cell20 : (word 26802298 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1666026525 1198016625 1032111470 954309694 1027279409 1761972673 1480739847 2134219435) = (word 1054986867 1430045361 1907218795 1506254533 59592522 2095650945 479140288 1873385907) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-8705011552618633669) 1054986867 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (25455902911062192389) 1430045361 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-384997142590297307) 1907218795 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15479210503022393057) 1506254533 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2957740930739383628) 59592522 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21203687140204205636) 2095650945 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1591589483770424664) 479140288 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13240512954487150830) 1873385907 2147483647).mpr (by norm_num)
theorem First06Slot0Cell19 : (word 1442578011 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1054986867 1430045361 1907218795 1506254533 59592522 2095650945 479140288 1873385907) = (word 1087390511 901587899 1558786840 136975605 214650538 1007017093 145264310 998260481) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-12309024965256731347) 1087390511 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22508585386468443496) 901587899 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3955324500057163660) 1558786840 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14092089565674718042) 136975605 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-7677420607379429017) 214650538 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18251572024913732709) 1007017093 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1077828995836084676) 145264310 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14074205120860324100) 998260481 2147483647).mpr (by norm_num)
theorem First06Slot0Cell18 : (word 612498432 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1087390511 901587899 1558786840 136975605 214650538 1007017093 145264310 998260481) = (word 1209912054 1722732651 1427851538 2055708949 1393190071 219960985 1264146272 42078058) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-2277679205576233650) 1209912054 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12562324272003031469) 1722732651 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (382167048093946691) 1427851538 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7645253014014711516) 2055708949 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1511304167224976644) 1393190071 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10667583018354776606) 219960985 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2145369517185667829) 1264146272 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7212746322276805191) 42078058 2147483647).mpr (by norm_num)
theorem First06Slot0Cell17 : (word 196570222 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1209912054 1722732651 1427851538 2055708949 1393190071 219960985 1264146272 42078058) = (word 1322074205 1823981963 1555346208 1268979708 824699256 1217218069 1386764948 1571747862) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (485239212855356257) 1322074205 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22371976253876293065) 1823981963 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4338843384350727420) 1555346208 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12726321374263059520) 1268979708 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2462503424924501461) 824699256 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15809521160116231835) 1217218069 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3621356597217136973) 1386764948 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11023219183666743601) 1571747862 2147483647).mpr (by norm_num)
theorem First06Slot0Cell16 : (word 1430608744 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1322074205 1823981963 1555346208 1268979708 824699256 1217218069 1386764948 1571747862) = (word 1516804050 831434837 237660861 1548074051 511602959 1617711603 106990075 1314219106) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-6217106233338901968) 1516804050 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (25788253271436697824) 831434837 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (189020009755531608) 237660861 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14920926527211318530) 1548074051 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2708332362060903186) 511602959 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20538726432672310321) 1617711603 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2158811943319978478) 106990075 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13068265511100205027) 1314219106 2147483647).mpr (by norm_num)
theorem First06Slot0Cell15 : (word 1256739843 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1516804050 831434837 237660861 1548074051 511602959 1617711603 106990075 1314219106) = (word 1762029866 1709913006 848604180 2089975175 511697235 1497134353 1048509151 234076923) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-12069428073045105933) 1762029866 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13298872527532918647) 1709913006 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2784987698889149646) 848604180 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10709318598252573817) 2089975175 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-5459185568711329272) 511697235 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12178182830793769865) 1497134353 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2814700857954754071) 1048509151 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9862688331948957032) 234076923 2147483647).mpr (by norm_num)
theorem First06Slot0Cell14 : (word 1283344919 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1762029866 1709913006 848604180 2089975175 511697235 1497134353 1048509151 234076923) = (word 1970691625 1058058591 1259275463 1764007 927478733 1663255520 422682407 753301641) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4745321217980111058) 1970691625 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20126663200444786244) 1058058591 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (95202351524778166) 1259275463 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13844607006676554035) 1764007 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-517585227772207655) 927478733 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16448226775497676199) 1663255520 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-285569085010430389) 422682407 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11798013465014078221) 753301641 2147483647).mpr (by norm_num)
theorem First06Slot0Cell13 : (word 1330960133 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1970691625 1058058591 1259275463 1764007 927478733 1663255520 422682407 753301641) = (word 599934221 1171532973 2014996023 1721128743 638158071 13885505 517183377 849953115) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (189291954561959166) 599934221 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14817355153624041639) 1171532973 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2507445772753169645) 2014996023 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10927340161453452079) 1721128743 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1899974335423931336) 638158071 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13642367012677945141) 13885505 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3480173367762057494) 517183377 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8607634226377938407) 849953115 2147483647).mpr (by norm_num)
theorem First06Slot0Cell12 : (word 28788884 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 599934221 1171532973 2014996023 1721128743 638158071 13885505 517183377 849953115) = (word 780823696 65317762 199463832 1443723536 645475547 1290010150 1481306996 813923737) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-3836063219109901590) 780823696 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19080004277919356388) 65317762 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1641416739098237936) 199463832 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9304603583658609084) 1443723536 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2222950385680895986) 645475547 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12736060964242511412) 1290010150 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2374084692688638094) 1481306996 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10022744755505699606) 813923737 2147483647).mpr (by norm_num)
theorem First06Slot0Cell11 : (word 2120681201 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 780823696 65317762 199463832 1443723536 645475547 1290010150 1481306996 813923737) = (word 970419798 1462595498 1797983759 1130446989 1807330638 1567854266 1684098470 686091332) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-5409443344407603593) 970419798 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16951764366421387238) 1462595498 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-264128222503908224) 1797983759 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9877259799664204194) 1130446989 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-188332471493600236) 1807330638 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12534757754416054064) 1567854266 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-75564899119777433) 1684098470 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8772202776473807965) 686091332 2147483647).mpr (by norm_num)
theorem First06Slot0Cell10 : (word 534876177 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 970419798 1462595498 1797983759 1130446989 1807330638 1567854266 1684098470 686091332) = (word 506868705 2113641523 167960507 1097619301 1799042901 160268718 330865887 667698234) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (417575599358289482) 506868705 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (26745951661972402565) 2113641523 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3609464327629968989) 167960507 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15866109200931019487) 1097619301 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2436230402291843596) 1799042901 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19768777849261777980) 160268718 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5240744233060721316) 330865887 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13245029792143420256) 667698234 2147483647).mpr (by norm_num)
theorem First06Slot0Cell9 : (word 2025578318 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 506868705 2113641523 167960507 1097619301 1799042901 160268718 330865887 667698234) = (word 28888560 2016248375 930251927 977254837 911484705 1222889027 1144334694 528641593) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-5578671033179724432) 28888560 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13038255097850307160) 2016248375 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (872552879783323686) 930251927 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9939894600344569536) 977254837 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3064222746882817065) 911484705 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11000879660409936569) 1222889027 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (737143197704090044) 1144334694 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7397687803421569662) 528641593 2147483647).mpr (by norm_num)
theorem First06Slot0Cell8 : (word 461088031 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 28888560 2016248375 930251927 977254837 911484705 1222889027 1144334694 528641593) = (word 1614522333 1484136643 935278039 1121185807 1627974475 1514000614 559775353 1379929907) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-3780007688861763123) 1614522333 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18330197182733499983) 1484136643 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1094360622660903880) 935278039 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11812135365089274621) 1121185807 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2657397594333192867) 1627974475 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14374292259267302294) 1514000614 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (999357949067436276) 559775353 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9492155773007576173) 1379929907 2147483647).mpr (by norm_num)
theorem First06Slot0Cell7 : (word 84558139 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1614522333 1484136643 935278039 1121185807 1627974475 1514000614 559775353 1379929907) = (word 1653588486 2114310171 94576186 1475083656 29313542 1841235411 59285109 4068188) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-7256775677431889896) 1653588486 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19917677937732760315) 2114310171 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (910208137114399557) 94576186 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14212777679822791047) 1475083656 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2400978401983511476) 29313542 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16916308110412967069) 1841235411 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1553368318145676786) 59285109 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11926435385094678467) 4068188 2147483647).mpr (by norm_num)
theorem First06Slot0Cell6 : (word 2060912882 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1653588486 2114310171 94576186 1475083656 29313542 1841235411 59285109 4068188) = (word 9958535 1248647198 684813319 404368342 941397820 1560910825 203725130 1371797592) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-7266737729012417674) 9958535 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10384757885475271567) 1248647198 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3115930483279695728) 684813319 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11017974069655683519) 404368342 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3634857081548321343) 941397820 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11343635067469577195) 1560910825 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3407715385448210568) 203725130 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8563646584918874610) 1371797592 2147483647).mpr (by norm_num)
theorem First06Slot0Cell5 : (word 1564399371 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 9958535 1248647198 684813319 404368342 941397820 1560910825 203725130 1371797592) = (word 150598417 1457911253 6395404 2002582269 1690403353 1454916649 1886653903 1696561382) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-9011236584076958993) 150598417 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12715371868584529698) 1457911253 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3063434009256617971) 6395404 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9591109006880410965) 2002582269 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-6209666703419516918) 1690403353 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11018233952734740825) 1454916649 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-561380623910377672) 1886653903 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8303926599408191079) 1696561382 2147483647).mpr (by norm_num)
theorem First06Slot0Cell4 : (word 1412124745 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 150598417 1457911253 6395404 2002582269 1690403353 1454916649 1886653903 1696561382) = (word 1474858278 2117273733 1861535867 231068711 715134576 581574840 1530268973 664650562) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-12617913704074168196) 1474858278 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (25196213626340190952) 2117273733 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2462039509935939516) 1861535867 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15713145649285641909) 231068711 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-5559239367799809038) 715134576 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19275157698817811737) 581574840 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1066399687049787671) 1530268973 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13142677654917704668) 664650562 2147483647).mpr (by norm_num)
theorem First06Slot0Cell3 : (word 1909638544 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1474858278 2117273733 1861535867 231068711 715134576 581574840 1530268973 664650562) = (word 452723644 133134897 1938689653 530746939 127223046 1128089807 881738561 1636754622) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (4045997364793538918) 452723644 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22547492182303828177) 133134897 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3878217834046269776) 1938689653 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12213901444291596523) 530746939 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3029058972364735193) 127223046 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18208000739330861156) 1128089807 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5763934377450081202) 881738561 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9429045233936072543) 1636754622 2147483647).mpr (by norm_num)
theorem First06Slot0Cell2 : (word 1454892163 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 452723644 133134897 1938689653 530746939 127223046 1128089807 881738561 1636754622) = (word 1793870945 574758390 139503630 1504478288 1407919154 945265829 459680167 641174760) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4677592057831713082) 1793870945 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18613835855552240580) 574758390 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-435406069533612267) 139503630 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8634222797591587976) 1504478288 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2567725512894976589) 1407919154 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13275907613672643933) 945265829 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2407274349931623198) 459680167 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9398792988707593228) 641174760 2147483647).mpr (by norm_num)
theorem First06Slot0Cell1 : (word 282013087 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1793870945 574758390 139503630 1504478288 1407919154 945265829 459680167 641174760) = (word 797099909 1796340785 97094121 213600027 82639180 1441069907 257416191 767078441) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-5168496817553856392) 797099909 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13635754227264004028) 1796340785 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2146908005515581183) 97094121 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10312171524127384670) 213600027 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (464966272351023251) 82639180 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11351341737618757883) 1441069907 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (519589378808083564) 257416191 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8646774703479433368) 767078441 2147483647).mpr (by norm_num)
theorem First06Slot0Cell0 : (word 1690425114 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 797099909 1796340785 97094121 213600027 82639180 1441069907 257416191 767078441) = (word 1106373772 74962136 1323614684 479107074 593080302 2105319771 1725335802 1604977981) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-6532665437266424381) 1106373772 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8878745641523121305) 74962136 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3453763161058887563) 1323614684 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8330793813342994005) 479107074 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4593147689157921047) 593080302 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10069767978582188058) 2105319771 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1845357020689033767) 1725335802 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5980149749082128438) 1604977981 2147483647).mpr (by norm_num)
def First06Slot0Tail29 : List WideExact := []
theorem First06Slot0Horner29 : horner PinnedGamma First06Slot0Tail29 = (word 0 0 0 0 0 0 0 0) := by rfl
def First06Slot0Tail28 : List WideExact := (word 276066092 463799986 1273885595 1069291301 0 0 0 0) :: First06Slot0Tail29
theorem First06Slot0Horner28 : horner PinnedGamma First06Slot0Tail28 = (word 276066092 463799986 1273885595 1069291301 0 0 0 0) := by
  rw [First06Slot0Tail28]
  exact horner_step _ _ _ _ _ First06Slot0Horner29 First06Slot0Cell28
def First06Slot0Tail27 : List WideExact := (word 2067866848 851539959 1809327409 1535367355 0 0 0 0) :: First06Slot0Tail28
theorem First06Slot0Horner27 : horner PinnedGamma First06Slot0Tail27 = (word 1569724999 563016593 499106891 480162014 350560321 2031682697 970805124 1780388608) := by
  rw [First06Slot0Tail27]
  exact horner_step _ _ _ _ _ First06Slot0Horner28 First06Slot0Cell27
def First06Slot0Tail26 : List WideExact := (word 1424880966 380802174 1316807441 209011315 0 0 0 0) :: First06Slot0Tail27
theorem First06Slot0Horner26 : horner PinnedGamma First06Slot0Tail26 = (word 1465295196 2133241137 742890121 1365928276 870739443 1681415452 77169925 1515480657) := by
  rw [First06Slot0Tail26]
  exact horner_step _ _ _ _ _ First06Slot0Horner27 First06Slot0Cell26
def First06Slot0Tail25 : List WideExact := (word 2140427237 0 0 0 0 0 0 0) :: First06Slot0Tail26
theorem First06Slot0Horner25 : horner PinnedGamma First06Slot0Tail25 = (word 22473367 1317815900 1356746845 1222917697 860263218 225059337 848580044 1437016639) := by
  rw [First06Slot0Tail25]
  exact horner_step _ _ _ _ _ First06Slot0Horner26 First06Slot0Cell25
def First06Slot0Tail24 : List WideExact := (word 1213773082 0 0 0 0 0 0 0) :: First06Slot0Tail25
theorem First06Slot0Horner24 : horner PinnedGamma First06Slot0Tail24 = (word 1377661141 63917200 1500776091 766788272 2085880022 2105403006 972310287 1907992837) := by
  rw [First06Slot0Tail24]
  exact horner_step _ _ _ _ _ First06Slot0Horner25 First06Slot0Cell24
def First06Slot0Tail23 : List WideExact := (word 1653094023 0 0 0 0 0 0 0) :: First06Slot0Tail24
theorem First06Slot0Horner23 : horner PinnedGamma First06Slot0Tail23 = (word 1302605393 1991243505 650105735 523859761 7099328 576256512 281446761 1509379069) := by
  rw [First06Slot0Tail23]
  exact horner_step _ _ _ _ _ First06Slot0Horner24 First06Slot0Cell23
def First06Slot0Tail22 : List WideExact := (word 729514705 0 0 0 0 0 0 0) :: First06Slot0Tail23
theorem First06Slot0Horner22 : horner PinnedGamma First06Slot0Tail22 = (word 1551231252 697379133 242960821 1979985766 551163543 2074162276 1392556985 1656992200) := by
  rw [First06Slot0Tail22]
  exact horner_step _ _ _ _ _ First06Slot0Horner23 First06Slot0Cell22
def First06Slot0Tail21 : List WideExact := (word 1716960273 0 0 0 0 0 0 0) :: First06Slot0Tail22
theorem First06Slot0Horner21 : horner PinnedGamma First06Slot0Tail21 = (word 1666026525 1198016625 1032111470 954309694 1027279409 1761972673 1480739847 2134219435) := by
  rw [First06Slot0Tail21]
  exact horner_step _ _ _ _ _ First06Slot0Horner22 First06Slot0Cell21
def First06Slot0Tail20 : List WideExact := (word 26802298 0 0 0 0 0 0 0) :: First06Slot0Tail21
theorem First06Slot0Horner20 : horner PinnedGamma First06Slot0Tail20 = (word 1054986867 1430045361 1907218795 1506254533 59592522 2095650945 479140288 1873385907) := by
  rw [First06Slot0Tail20]
  exact horner_step _ _ _ _ _ First06Slot0Horner21 First06Slot0Cell20
def First06Slot0Tail19 : List WideExact := (word 1442578011 0 0 0 0 0 0 0) :: First06Slot0Tail20
theorem First06Slot0Horner19 : horner PinnedGamma First06Slot0Tail19 = (word 1087390511 901587899 1558786840 136975605 214650538 1007017093 145264310 998260481) := by
  rw [First06Slot0Tail19]
  exact horner_step _ _ _ _ _ First06Slot0Horner20 First06Slot0Cell19
def First06Slot0Tail18 : List WideExact := (word 612498432 0 0 0 0 0 0 0) :: First06Slot0Tail19
theorem First06Slot0Horner18 : horner PinnedGamma First06Slot0Tail18 = (word 1209912054 1722732651 1427851538 2055708949 1393190071 219960985 1264146272 42078058) := by
  rw [First06Slot0Tail18]
  exact horner_step _ _ _ _ _ First06Slot0Horner19 First06Slot0Cell18
def First06Slot0Tail17 : List WideExact := (word 196570222 0 0 0 0 0 0 0) :: First06Slot0Tail18
theorem First06Slot0Horner17 : horner PinnedGamma First06Slot0Tail17 = (word 1322074205 1823981963 1555346208 1268979708 824699256 1217218069 1386764948 1571747862) := by
  rw [First06Slot0Tail17]
  exact horner_step _ _ _ _ _ First06Slot0Horner18 First06Slot0Cell17
def First06Slot0Tail16 : List WideExact := (word 1430608744 0 0 0 0 0 0 0) :: First06Slot0Tail17
theorem First06Slot0Horner16 : horner PinnedGamma First06Slot0Tail16 = (word 1516804050 831434837 237660861 1548074051 511602959 1617711603 106990075 1314219106) := by
  rw [First06Slot0Tail16]
  exact horner_step _ _ _ _ _ First06Slot0Horner17 First06Slot0Cell16
def First06Slot0Tail15 : List WideExact := (word 1256739843 0 0 0 0 0 0 0) :: First06Slot0Tail16
theorem First06Slot0Horner15 : horner PinnedGamma First06Slot0Tail15 = (word 1762029866 1709913006 848604180 2089975175 511697235 1497134353 1048509151 234076923) := by
  rw [First06Slot0Tail15]
  exact horner_step _ _ _ _ _ First06Slot0Horner16 First06Slot0Cell15
def First06Slot0Tail14 : List WideExact := (word 1283344919 0 0 0 0 0 0 0) :: First06Slot0Tail15
theorem First06Slot0Horner14 : horner PinnedGamma First06Slot0Tail14 = (word 1970691625 1058058591 1259275463 1764007 927478733 1663255520 422682407 753301641) := by
  rw [First06Slot0Tail14]
  exact horner_step _ _ _ _ _ First06Slot0Horner15 First06Slot0Cell14
def First06Slot0Tail13 : List WideExact := (word 1330960133 0 0 0 0 0 0 0) :: First06Slot0Tail14
theorem First06Slot0Horner13 : horner PinnedGamma First06Slot0Tail13 = (word 599934221 1171532973 2014996023 1721128743 638158071 13885505 517183377 849953115) := by
  rw [First06Slot0Tail13]
  exact horner_step _ _ _ _ _ First06Slot0Horner14 First06Slot0Cell13
def First06Slot0Tail12 : List WideExact := (word 28788884 0 0 0 0 0 0 0) :: First06Slot0Tail13
theorem First06Slot0Horner12 : horner PinnedGamma First06Slot0Tail12 = (word 780823696 65317762 199463832 1443723536 645475547 1290010150 1481306996 813923737) := by
  rw [First06Slot0Tail12]
  exact horner_step _ _ _ _ _ First06Slot0Horner13 First06Slot0Cell12
def First06Slot0Tail11 : List WideExact := (word 2120681201 0 0 0 0 0 0 0) :: First06Slot0Tail12
theorem First06Slot0Horner11 : horner PinnedGamma First06Slot0Tail11 = (word 970419798 1462595498 1797983759 1130446989 1807330638 1567854266 1684098470 686091332) := by
  rw [First06Slot0Tail11]
  exact horner_step _ _ _ _ _ First06Slot0Horner12 First06Slot0Cell11
def First06Slot0Tail10 : List WideExact := (word 534876177 0 0 0 0 0 0 0) :: First06Slot0Tail11
theorem First06Slot0Horner10 : horner PinnedGamma First06Slot0Tail10 = (word 506868705 2113641523 167960507 1097619301 1799042901 160268718 330865887 667698234) := by
  rw [First06Slot0Tail10]
  exact horner_step _ _ _ _ _ First06Slot0Horner11 First06Slot0Cell10
def First06Slot0Tail9 : List WideExact := (word 2025578318 0 0 0 0 0 0 0) :: First06Slot0Tail10
theorem First06Slot0Horner9 : horner PinnedGamma First06Slot0Tail9 = (word 28888560 2016248375 930251927 977254837 911484705 1222889027 1144334694 528641593) := by
  rw [First06Slot0Tail9]
  exact horner_step _ _ _ _ _ First06Slot0Horner10 First06Slot0Cell9
def First06Slot0Tail8 : List WideExact := (word 461088031 0 0 0 0 0 0 0) :: First06Slot0Tail9
theorem First06Slot0Horner8 : horner PinnedGamma First06Slot0Tail8 = (word 1614522333 1484136643 935278039 1121185807 1627974475 1514000614 559775353 1379929907) := by
  rw [First06Slot0Tail8]
  exact horner_step _ _ _ _ _ First06Slot0Horner9 First06Slot0Cell8
def First06Slot0Tail7 : List WideExact := (word 84558139 0 0 0 0 0 0 0) :: First06Slot0Tail8
theorem First06Slot0Horner7 : horner PinnedGamma First06Slot0Tail7 = (word 1653588486 2114310171 94576186 1475083656 29313542 1841235411 59285109 4068188) := by
  rw [First06Slot0Tail7]
  exact horner_step _ _ _ _ _ First06Slot0Horner8 First06Slot0Cell7
def First06Slot0Tail6 : List WideExact := (word 2060912882 0 0 0 0 0 0 0) :: First06Slot0Tail7
theorem First06Slot0Horner6 : horner PinnedGamma First06Slot0Tail6 = (word 9958535 1248647198 684813319 404368342 941397820 1560910825 203725130 1371797592) := by
  rw [First06Slot0Tail6]
  exact horner_step _ _ _ _ _ First06Slot0Horner7 First06Slot0Cell6
def First06Slot0Tail5 : List WideExact := (word 1564399371 0 0 0 0 0 0 0) :: First06Slot0Tail6
theorem First06Slot0Horner5 : horner PinnedGamma First06Slot0Tail5 = (word 150598417 1457911253 6395404 2002582269 1690403353 1454916649 1886653903 1696561382) := by
  rw [First06Slot0Tail5]
  exact horner_step _ _ _ _ _ First06Slot0Horner6 First06Slot0Cell5
def First06Slot0Tail4 : List WideExact := (word 1412124745 0 0 0 0 0 0 0) :: First06Slot0Tail5
theorem First06Slot0Horner4 : horner PinnedGamma First06Slot0Tail4 = (word 1474858278 2117273733 1861535867 231068711 715134576 581574840 1530268973 664650562) := by
  rw [First06Slot0Tail4]
  exact horner_step _ _ _ _ _ First06Slot0Horner5 First06Slot0Cell4
def First06Slot0Tail3 : List WideExact := (word 1909638544 0 0 0 0 0 0 0) :: First06Slot0Tail4
theorem First06Slot0Horner3 : horner PinnedGamma First06Slot0Tail3 = (word 452723644 133134897 1938689653 530746939 127223046 1128089807 881738561 1636754622) := by
  rw [First06Slot0Tail3]
  exact horner_step _ _ _ _ _ First06Slot0Horner4 First06Slot0Cell3
def First06Slot0Tail2 : List WideExact := (word 1454892163 0 0 0 0 0 0 0) :: First06Slot0Tail3
theorem First06Slot0Horner2 : horner PinnedGamma First06Slot0Tail2 = (word 1793870945 574758390 139503630 1504478288 1407919154 945265829 459680167 641174760) := by
  rw [First06Slot0Tail2]
  exact horner_step _ _ _ _ _ First06Slot0Horner3 First06Slot0Cell2
def First06Slot0Tail1 : List WideExact := (word 282013087 0 0 0 0 0 0 0) :: First06Slot0Tail2
theorem First06Slot0Horner1 : horner PinnedGamma First06Slot0Tail1 = (word 797099909 1796340785 97094121 213600027 82639180 1441069907 257416191 767078441) := by
  rw [First06Slot0Tail1]
  exact horner_step _ _ _ _ _ First06Slot0Horner2 First06Slot0Cell1
def First06Slot0Tail0 : List WideExact := (word 1690425114 0 0 0 0 0 0 0) :: First06Slot0Tail1
theorem First06Slot0Horner0 : horner PinnedGamma First06Slot0Tail0 = (word 1106373772 74962136 1323614684 479107074 593080302 2105319771 1725335802 1604977981) := by
  rw [First06Slot0Tail0]
  exact horner_step _ _ _ _ _ First06Slot0Horner1 First06Slot0Cell0
theorem First06Slot0Spine : List.ofFn First06Slot0 = First06Slot0Tail0 := by rfl
attribute [local irreducible] PinnedGamma word
theorem First06Slot0Actual : TwoFoldExtraction.batchedWord
    (LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
      (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2) PinnedGamma
    (AspisR1.childIndex (⟨190760,by omega⟩ : Fin 262144) 0) = (word 1106373772 74962136 1323614684 479107074 593080302 2105319771 1725335802 1604977981) := by
  rw [first_batched_horner,First06Word0,First06Slot0Spine,First06Slot0Horner0]
#print axioms First06Slot0Actual
end AspisRefine.PinnedArithmetic
