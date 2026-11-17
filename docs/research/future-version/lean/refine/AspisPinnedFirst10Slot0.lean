import AspisPinnedFirst10Inputs
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft OraclePortStoredDecisionDraftC4
open AspisRefine.Pinned AspisRefine.PinnedCertificates
attribute [local irreducible] proofBytes words
theorem First10Slot0Cell28 : (word 1840328812 861842088 1641431403 1718220181 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 0 0 0 0 0 0 0 0) = (word 1840328812 861842088 1641431403 1718220181 0 0 0 0) := by
  exact horner_zero_cell _ _
theorem First10Slot0Cell27 : (word 305216091 2123866996 45105193 94653378 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1840328812 861842088 1641431403 1718220181 0 0 0 0) = (word 165236273 340811095 962981539 1090529627 1491141561 2098429972 1195079739 808657628) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-271276308139288852) 165236273 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12527531925983389057) 340811095 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3022158953623860102) 962981539 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6878109768441413777) 1090529627 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1283765921088753438) 1491141561 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9052791799349742520) 2098429972 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1640290030586200588) 1195079739 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7542193393499939070) 808657628 2147483647).mpr (by norm_num)
theorem First10Slot0Cell26 : (word 1202084952 1969926380 569164840 557882691 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 165236273 340811095 962981539 1090529627 1491141561 2098429972 1195079739 808657628) = (word 173401494 1319412542 150457754 429708400 1035392709 1212865610 100423856 1428359086) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4629387960031924932) 173401494 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19318369509381987788) 1319412542 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (24452554625257130) 150457754 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12439040225980457489) 429708400 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-717387196375486853) 1035392709 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13866070018165211609) 1212865610 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1724246433099470514) 100423856 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11008566200372721256) 1428359086 2147483647).mpr (by norm_num)
theorem First10Slot0Cell25 : (word 1375123240 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 173401494 1319412542 150457754 429708400 1035392709 1212865610 100423856 1428359086) = (word 2051943582 853195146 1859438552 247561171 1249845194 636140111 66754865 1267376201) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-10090397080295128577) 2051943582 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10571975084223517409) 853195146 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3080950748044312419) 1859438552 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8754284041488207337) 247561171 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-6578127541375891433) 1249845194 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9947772510618488196) 636140111 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1328032380051073531) 66754865 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7151979816261566664) 1267376201 2147483647).mpr (by norm_num)
theorem First10Slot0Cell24 : (word 1871430449 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 2051943582 853195146 1859438552 247561171 1249845194 636140111 66754865 1267376201) = (word 553807006 1970746494 471068741 74045074 193172973 1453418536 1938247943 759438474) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-515266837012832887) 553807006 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16219549428443799537) 1970746494 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4510909604244225919) 471068741 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9856936797204125434) 74045074 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1294898324692977560) 193172973 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13417017057375667275) 1453418536 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5012372950971073470) 1938247943 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8949601495773175359) 759438474 2147483647).mpr (by norm_num)
theorem First10Slot0Cell23 : (word 1544957901 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 553807006 1970746494 471068741 74045074 193172973 1453418536 1938247943 759438474) = (word 1692891712 907528798 1827652339 189042647 58827218 1271998328 687739440 408397589) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-1249889711265645979) 1692891712 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18741553990489147965) 907528798 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1456989870804153321) 1827652339 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11455204789396336564) 189042647 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-612904189415877620) 58827218 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16438115011199586928) 1271998328 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1381304537337778143) 687739440 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7849809718178965089) 408397589 2147483647).mpr (by norm_num)
theorem First10Slot0Cell22 : (word 1181523163 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1692891712 907528798 1827652339 189042647 58827218 1271998328 687739440 408397589) = (word 1536143475 686644004 1879484375 1922319965 729082000 1859585735 1090442128 2084090871) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (2847303201353916953) 1536143475 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15466410245536212680) 686644004 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2474047151309291082) 1879484375 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9099995660840659630) 1922319965 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2793219411160196109) 729082000 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12833136960199858848) 1859585735 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3813455372139010214) 1090442128 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7959329732289250181) 2084090871 2147483647).mpr (by norm_num)
theorem First10Slot0Cell21 : (word 1512527107 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1536143475 686644004 1879484375 1922319965 729082000 1859585735 1090442128 2084090871) = (word 1182297744 1297725231 1785078362 1381040568 120888853 723654476 1990585039 1377594023) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-10989061666800768691) 1182297744 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (27332813380868531521) 1297725231 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-867951813897400958) 1785078362 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15634521951234362355) 1381040568 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4394405800451457108) 120888853 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20720426165612223398) 723654476 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (879505150844905539) 1990585039 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15598209228973308247) 1377594023 2147483647).mpr (by norm_num)
theorem First10Slot0Cell20 : (word 657527352 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1182297744 1297725231 1785078362 1381040568 120888853 723654476 1990585039 1377594023) = (word 1557713843 1564482685 1585000606 2146842122 460067765 1891067185 126651499 2442275) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-3171754991972941715) 1557713843 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (26984808280987370534) 1564482685 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (915994395852712069) 1585000606 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12961276366958284202) 2146842122 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-570945923375111093) 460067765 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20077520142550173898) 1891067185 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2887576605749089579) 126651499 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12007114043608372970) 2442275 2147483647).mpr (by norm_num)
theorem First10Slot0Cell19 : (word 1930950919 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1557713843 1564482685 1585000606 2146842122 460067765 1891067185 126651499 2442275) = (word 114015031 97614582 692766220 1652889483 1233598204 1905319750 1410774455 773230784) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-5195936393615698826) 114015031 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17396847378294993385) 97614582 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-412812522379281497) 692766220 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13119499796184395885) 1652889483 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1845813428027751922) 1233598204 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13845889554533574882) 1905319750 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-467514685406537222) 1410774455 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12352324039941686836) 773230784 2147483647).mpr (by norm_num)
theorem First10Slot0Cell18 : (word 4101151 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 114015031 97614582 692766220 1652889483 1233598204 1905319750 1410774455 773230784) = (word 87957478 1876549850 421867781 1014619214 1199553447 138299897 1829505236 1032234970) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-6294534887236731862) 87957478 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19742114537250600881) 1876549850 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-644554720017840326) 421867781 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12056583956801695190) 1014619214 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1190239097150970890) 1199553447 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13591100676863407577) 138299897 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (447459798428984371) 1829505236 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11123441950727461070) 1032234970 2147483647).mpr (by norm_num)
theorem First10Slot0Cell17 : (word 1935322921 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 87957478 1876549850 421867781 1014619214 1199553447 138299897 1829505236 1032234970) = (word 90910144 332172229 803246475 813530382 1726204256 972801176 1114340962 1856535027) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-3713964659057853411) 90910144 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20709420921415221899) 332172229 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (549477122597473403) 803246475 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11104773999719437008) 813530382 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1688352522013491014) 1726204256 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15704540631514237846) 972801176 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1982152120537150638) 1114340962 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8468929562147364048) 1856535027 2147483647).mpr (by norm_num)
theorem First10Slot0Cell16 : (word 38690028 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 90910144 332172229 803246475 813530382 1726204256 972801176 1114340962 1856535027) = (word 803471885 1452679796 937492608 613750191 2043776682 1442435715 1792928523 1598927030) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-7691567664268844509) 803471885 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19523155850048160979) 1452679796 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (374795352571243450) 937492608 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10823618841237169586) 613750191 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3098238450779824747) 2043776682 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14038120433892915760) 1442435715 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2180798793116969254) 1792928523 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9898859551431462931) 1598927030 2147483647).mpr (by norm_num)
theorem First10Slot0Cell15 : (word 386450211 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 803471885 1452679796 937492608 613750191 2043776682 1442435715 1792928523 1598927030) = (word 169682047 222890770 1362278251 162229191 932160715 1482452775 139215045 1458305663) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4049123073863981961) 169682047 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (25523137569120861764) 222890770 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1900997893426204773) 1362278251 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15456363564891855417) 162229191 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-390179899926378010) 932160715 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20128848437278694688) 1482452775 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4033992252288467867) 139215045 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12125566234408166911) 1458305663 2147483647).mpr (by norm_num)
theorem First10Slot0Cell14 : (word 1989744962 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 169682047 222890770 1362278251 162229191 932160715 1482452775 139215045 1458305663) = (word 1364084604 1228673967 870204200 549602205 17128436 1923700698 1036008299 1621578690) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-5959602822294549024) 1364084604 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13003153864819678357) 1228673967 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-823372154539561886) 870204200 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8109306806090476661) 549602205 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3599909277198696247) 17128436 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9889835752457098601) 1923700698 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1677114008411545295) 1036008299 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8114167999322173989) 1621578690 2147483647).mpr (by norm_num)
theorem First10Slot0Cell13 : (word 1520702360 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1364084604 1228673967 870204200 549602205 17128436 1923700698 1036008299 1621578690) = (word 1189419403 538195543 1286672125 641364783 775602042 1401493297 548858405 1695422365) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-7892019381688777426) 1189419403 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18633899724362638382) 538195543 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2720518955172920795) 1286672125 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12067196408295054535) 641364783 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3937282532944194896) 775602042 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16723196708168638867) 1401493297 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-321514074189633321) 548858405 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10296754358255304842) 1695422365 2147483647).mpr (by norm_num)
theorem First10Slot0Cell12 : (word 1356583889 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1189419403 538195543 1286672125 641364783 775602042 1401493297 548858405 1695422365) = (word 639750123 1560281325 1057699152 1739938448 1694204935 1470017319 688785841 432974136) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-6873546984584033010) 639750123 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17569280212701200993) 1560281325 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-122707809384851067) 1057699152 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10652640046974880561) 1739938448 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2859062427732516789) 1694204935 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14223183612476973790) 1470017319 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1556936012814833557) 688785841 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10071773724488656776) 432974136 2147483647).mpr (by norm_num)
theorem First10Slot0Cell11 : (word 908276276 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 639750123 1560281325 1057699152 1739938448 1694204935 1470017319 688785841 432974136) = (word 1970500 644792933 1283925487 516473483 1134285457 1045984816 1711143628 1137385458) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-5161575489292123036) 1970500 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19399641789684777864) 644792933 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (759550641364416350) 1283925487 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13673626981294656498) 516473483 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1686256196313848647) 1134285457 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14579397043239755122) 1045984816 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1232846642349478866) 1711143628 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11793480309955455033) 1137385458 2147483647).mpr (by norm_num)
theorem First10Slot0Cell10 : (word 432613668 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1970500 644792933 1283925487 516473483 1134285457 1045984816 1711143628 1137385458) = (word 713220676 1321744782 1816048118 1971430654 1664486178 932216075 1019426899 67170881) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-1399141219428703918) 713220676 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21209979614408360287) 1321744782 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1311313912504336346) 1816048118 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10730782385800665481) 1971430654 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (226848062325797098) 1664486178 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14984459888274014023) 932216075 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3828596516906297300) 1019426899 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9326594128359948891) 67170881 2147483647).mpr (by norm_num)
theorem First10Slot0Cell9 : (word 1124735015 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 713220676 1321744782 1816048118 1971430654 1664486178 932216075 1019426899 67170881) = (word 1187843890 1986457778 1765134530 1193264352 1005468339 93422617 653275693 1198786280) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-284915570611748454) 1187843890 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22498685818653125013) 1986457778 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3655923727033231933) 1765134530 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13341596121467848421) 1193264352 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1696755946083454365) 1005468339 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15188537279191742392) 93422617 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3800985672898089347) 653275693 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12179762154393935002) 1198786280 2147483647).mpr (by norm_num)
theorem First10Slot0Cell8 : (word 1971135626 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1187843890 1986457778 1765134530 1193264352 1005468339 93422617 653275693 1198786280) = (word 1478274190 1898755178 836293194 1814218787 821658164 1464275131 1278673777 1436035196) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-3701539355943653011) 1478274190 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20864842374021322039) 1898755178 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2166544053409585565) 836293194 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11544952915075724573) 1814218787 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2128886658986137477) 821658164 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16105450963187463188) 1464275131 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3165953376610914252) 1278673777 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10475694983365385807) 1436035196 2147483647).mpr (by norm_num)
theorem First10Slot0Cell7 : (word 830007931 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1478274190 1898755178 836293194 1814218787 821658164 1464275131 1278673777 1436035196) = (word 444674085 56993703 1671311460 1793690964 156567041 1864613812 823609814 44526502) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-9636124760652515076) 444674085 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (24163971827768905454) 56993703 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1364385565738484920) 1671311460 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15510075987267933555) 1793690964 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4122682648008953329) 156567041 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19956530862312132997) 1864613812 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-349049165071290734) 823609814 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13311086633315104282) 44526502 2147483647).mpr (by norm_num)
theorem First10Slot0Cell6 : (word 64584726 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 444674085 56993703 1671311460 1793690964 156567041 1864613812 823609814 44526502) = (word 762267135 61910109 418267349 734874614 505041128 957255630 2126947575 2056970184) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-2721202274256382950) 762267135 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17010701450269712042) 61910109 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-383376547692523850) 418267349 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9868708117806835830) 734874614 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-5478180886331991) 505041128 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11021339235065478276) 957255630 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (579517778737818693) 2126947575 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10496477310667254470) 2056970184 2147483647).mpr (by norm_num)
theorem First10Slot0Cell5 : (word 1814291695 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 762267135 61910109 418267349 734874614 505041128 957255630 2126947575 2056970184) = (word 1753566821 1706882630 263308923 418281384 2086141708 742013906 1361759732 930114538) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-6843576076774943035) 1753566821 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21942594970932572805) 1706882630 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-524449281956891093) 263308923 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10471761735051649028) 418281384 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1533670333269581533) 2086141708 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16738583591048671648) 742013906 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1364945830075189236) 1361759732 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9247419780854811985) 930114538 2147483647).mpr (by norm_num)
theorem First10Slot0Cell4 : (word 155835843 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1753566821 1706882630 263308923 418281384 2086141708 742013906 1361759732 930114538) = (word 1849071645 273911394 1995075740 2084906580 14610573 1288632702 141701394 1922083407) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-323729629620546334) 1849071645 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19323657336777389679) 273911394 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4298374734067574404) 1995075740 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13142911650451105100) 2084906580 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2757191115954711328) 14610573 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16826468324761647590) 1288632702 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4224663502787192556) 141701394 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8882432941511618280) 1922083407 2147483647).mpr (by norm_num)
theorem First10Slot0Cell3 : (word 1889451102 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1849071645 273911394 1995075740 2084906580 14610573 1288632702 141701394 1922083407) = (word 450565279 512451080 281591292 1757641039 1295006484 190651437 604633563 499980352) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-11854952210298989291) 450565279 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20757083844399296116) 512451080 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1226094408457213255) 281591292 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11570650990681853378) 1757641039 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-5437001726847061091) 1295006484 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15640449767266387909) 190651437 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-544169656158222158) 604633563 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13323605681748520624) 499980352 2147483647).mpr (by norm_num)
theorem First10Slot0Cell2 : (word 54466046 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 450565279 512451080 281591292 1757641039 1295006484 190651437 604633563 499980352) = (word 1505037924 1631809577 1235175786 1103239672 1740333881 571171574 1980513565 1087929059) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-5297013153941776078) 1505037924 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12931500051831167638) 1631809577 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1302715638656462713) 1235175786 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7825159752669790027) 1103239672 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1136407831973065464) 1740333881 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8644313070696257812) 571171574 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (288339508821980827) 1980513565 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7325736430960115185) 1087929059 2147483647).mpr (by norm_num)
theorem First10Slot0Cell1 : (word 1951622945 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1505037924 1631809577 1235175786 1103239672 1740333881 571171574 1980513565 1087929059) = (word 294396237 1753344620 2115256653 1228629197 817148814 494048284 1038565822 10934487) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (6862814716845546) 294396237 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (26859929695479046888) 1753344620 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4639216020015326341) 2115256653 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14852931052824623256) 1228629197 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2815470558761686129) 817148814 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20548164214155319072) 494048284 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5308786265281138631) 1038565822 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11789675380123380286) 10934487 2147483647).mpr (by norm_num)
theorem First10Slot0Cell0 : (word 1831227153 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 294396237 1753344620 2115256653 1228629197 817148814 494048284 1038565822 10934487) = (word 1801245340 1954923013 2130120564 778788223 881056390 438966961 146585825 785231579) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (2246857818911010828) 1801245340 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20145937086116807660) 1954923013 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2683883559734274995) 2130120564 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10651557740025446100) 778788223 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1125002542502787794) 881056390 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13757426279216428559) 438966961 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4158572687805925689) 146585825 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9696616528655094818) 785231579 2147483647).mpr (by norm_num)
def First10Slot0Tail29 : List WideExact := []
theorem First10Slot0Horner29 : horner PinnedGamma First10Slot0Tail29 = (word 0 0 0 0 0 0 0 0) := by rfl
def First10Slot0Tail28 : List WideExact := (word 1840328812 861842088 1641431403 1718220181 0 0 0 0) :: First10Slot0Tail29
theorem First10Slot0Horner28 : horner PinnedGamma First10Slot0Tail28 = (word 1840328812 861842088 1641431403 1718220181 0 0 0 0) := by
  rw [First10Slot0Tail28]
  exact horner_step _ _ _ _ _ First10Slot0Horner29 First10Slot0Cell28
def First10Slot0Tail27 : List WideExact := (word 305216091 2123866996 45105193 94653378 0 0 0 0) :: First10Slot0Tail28
theorem First10Slot0Horner27 : horner PinnedGamma First10Slot0Tail27 = (word 165236273 340811095 962981539 1090529627 1491141561 2098429972 1195079739 808657628) := by
  rw [First10Slot0Tail27]
  exact horner_step _ _ _ _ _ First10Slot0Horner28 First10Slot0Cell27
def First10Slot0Tail26 : List WideExact := (word 1202084952 1969926380 569164840 557882691 0 0 0 0) :: First10Slot0Tail27
theorem First10Slot0Horner26 : horner PinnedGamma First10Slot0Tail26 = (word 173401494 1319412542 150457754 429708400 1035392709 1212865610 100423856 1428359086) := by
  rw [First10Slot0Tail26]
  exact horner_step _ _ _ _ _ First10Slot0Horner27 First10Slot0Cell26
def First10Slot0Tail25 : List WideExact := (word 1375123240 0 0 0 0 0 0 0) :: First10Slot0Tail26
theorem First10Slot0Horner25 : horner PinnedGamma First10Slot0Tail25 = (word 2051943582 853195146 1859438552 247561171 1249845194 636140111 66754865 1267376201) := by
  rw [First10Slot0Tail25]
  exact horner_step _ _ _ _ _ First10Slot0Horner26 First10Slot0Cell25
def First10Slot0Tail24 : List WideExact := (word 1871430449 0 0 0 0 0 0 0) :: First10Slot0Tail25
theorem First10Slot0Horner24 : horner PinnedGamma First10Slot0Tail24 = (word 553807006 1970746494 471068741 74045074 193172973 1453418536 1938247943 759438474) := by
  rw [First10Slot0Tail24]
  exact horner_step _ _ _ _ _ First10Slot0Horner25 First10Slot0Cell24
def First10Slot0Tail23 : List WideExact := (word 1544957901 0 0 0 0 0 0 0) :: First10Slot0Tail24
theorem First10Slot0Horner23 : horner PinnedGamma First10Slot0Tail23 = (word 1692891712 907528798 1827652339 189042647 58827218 1271998328 687739440 408397589) := by
  rw [First10Slot0Tail23]
  exact horner_step _ _ _ _ _ First10Slot0Horner24 First10Slot0Cell23
def First10Slot0Tail22 : List WideExact := (word 1181523163 0 0 0 0 0 0 0) :: First10Slot0Tail23
theorem First10Slot0Horner22 : horner PinnedGamma First10Slot0Tail22 = (word 1536143475 686644004 1879484375 1922319965 729082000 1859585735 1090442128 2084090871) := by
  rw [First10Slot0Tail22]
  exact horner_step _ _ _ _ _ First10Slot0Horner23 First10Slot0Cell22
def First10Slot0Tail21 : List WideExact := (word 1512527107 0 0 0 0 0 0 0) :: First10Slot0Tail22
theorem First10Slot0Horner21 : horner PinnedGamma First10Slot0Tail21 = (word 1182297744 1297725231 1785078362 1381040568 120888853 723654476 1990585039 1377594023) := by
  rw [First10Slot0Tail21]
  exact horner_step _ _ _ _ _ First10Slot0Horner22 First10Slot0Cell21
def First10Slot0Tail20 : List WideExact := (word 657527352 0 0 0 0 0 0 0) :: First10Slot0Tail21
theorem First10Slot0Horner20 : horner PinnedGamma First10Slot0Tail20 = (word 1557713843 1564482685 1585000606 2146842122 460067765 1891067185 126651499 2442275) := by
  rw [First10Slot0Tail20]
  exact horner_step _ _ _ _ _ First10Slot0Horner21 First10Slot0Cell20
def First10Slot0Tail19 : List WideExact := (word 1930950919 0 0 0 0 0 0 0) :: First10Slot0Tail20
theorem First10Slot0Horner19 : horner PinnedGamma First10Slot0Tail19 = (word 114015031 97614582 692766220 1652889483 1233598204 1905319750 1410774455 773230784) := by
  rw [First10Slot0Tail19]
  exact horner_step _ _ _ _ _ First10Slot0Horner20 First10Slot0Cell19
def First10Slot0Tail18 : List WideExact := (word 4101151 0 0 0 0 0 0 0) :: First10Slot0Tail19
theorem First10Slot0Horner18 : horner PinnedGamma First10Slot0Tail18 = (word 87957478 1876549850 421867781 1014619214 1199553447 138299897 1829505236 1032234970) := by
  rw [First10Slot0Tail18]
  exact horner_step _ _ _ _ _ First10Slot0Horner19 First10Slot0Cell18
def First10Slot0Tail17 : List WideExact := (word 1935322921 0 0 0 0 0 0 0) :: First10Slot0Tail18
theorem First10Slot0Horner17 : horner PinnedGamma First10Slot0Tail17 = (word 90910144 332172229 803246475 813530382 1726204256 972801176 1114340962 1856535027) := by
  rw [First10Slot0Tail17]
  exact horner_step _ _ _ _ _ First10Slot0Horner18 First10Slot0Cell17
def First10Slot0Tail16 : List WideExact := (word 38690028 0 0 0 0 0 0 0) :: First10Slot0Tail17
theorem First10Slot0Horner16 : horner PinnedGamma First10Slot0Tail16 = (word 803471885 1452679796 937492608 613750191 2043776682 1442435715 1792928523 1598927030) := by
  rw [First10Slot0Tail16]
  exact horner_step _ _ _ _ _ First10Slot0Horner17 First10Slot0Cell16
def First10Slot0Tail15 : List WideExact := (word 386450211 0 0 0 0 0 0 0) :: First10Slot0Tail16
theorem First10Slot0Horner15 : horner PinnedGamma First10Slot0Tail15 = (word 169682047 222890770 1362278251 162229191 932160715 1482452775 139215045 1458305663) := by
  rw [First10Slot0Tail15]
  exact horner_step _ _ _ _ _ First10Slot0Horner16 First10Slot0Cell15
def First10Slot0Tail14 : List WideExact := (word 1989744962 0 0 0 0 0 0 0) :: First10Slot0Tail15
theorem First10Slot0Horner14 : horner PinnedGamma First10Slot0Tail14 = (word 1364084604 1228673967 870204200 549602205 17128436 1923700698 1036008299 1621578690) := by
  rw [First10Slot0Tail14]
  exact horner_step _ _ _ _ _ First10Slot0Horner15 First10Slot0Cell14
def First10Slot0Tail13 : List WideExact := (word 1520702360 0 0 0 0 0 0 0) :: First10Slot0Tail14
theorem First10Slot0Horner13 : horner PinnedGamma First10Slot0Tail13 = (word 1189419403 538195543 1286672125 641364783 775602042 1401493297 548858405 1695422365) := by
  rw [First10Slot0Tail13]
  exact horner_step _ _ _ _ _ First10Slot0Horner14 First10Slot0Cell13
def First10Slot0Tail12 : List WideExact := (word 1356583889 0 0 0 0 0 0 0) :: First10Slot0Tail13
theorem First10Slot0Horner12 : horner PinnedGamma First10Slot0Tail12 = (word 639750123 1560281325 1057699152 1739938448 1694204935 1470017319 688785841 432974136) := by
  rw [First10Slot0Tail12]
  exact horner_step _ _ _ _ _ First10Slot0Horner13 First10Slot0Cell12
def First10Slot0Tail11 : List WideExact := (word 908276276 0 0 0 0 0 0 0) :: First10Slot0Tail12
theorem First10Slot0Horner11 : horner PinnedGamma First10Slot0Tail11 = (word 1970500 644792933 1283925487 516473483 1134285457 1045984816 1711143628 1137385458) := by
  rw [First10Slot0Tail11]
  exact horner_step _ _ _ _ _ First10Slot0Horner12 First10Slot0Cell11
def First10Slot0Tail10 : List WideExact := (word 432613668 0 0 0 0 0 0 0) :: First10Slot0Tail11
theorem First10Slot0Horner10 : horner PinnedGamma First10Slot0Tail10 = (word 713220676 1321744782 1816048118 1971430654 1664486178 932216075 1019426899 67170881) := by
  rw [First10Slot0Tail10]
  exact horner_step _ _ _ _ _ First10Slot0Horner11 First10Slot0Cell10
def First10Slot0Tail9 : List WideExact := (word 1124735015 0 0 0 0 0 0 0) :: First10Slot0Tail10
theorem First10Slot0Horner9 : horner PinnedGamma First10Slot0Tail9 = (word 1187843890 1986457778 1765134530 1193264352 1005468339 93422617 653275693 1198786280) := by
  rw [First10Slot0Tail9]
  exact horner_step _ _ _ _ _ First10Slot0Horner10 First10Slot0Cell9
def First10Slot0Tail8 : List WideExact := (word 1971135626 0 0 0 0 0 0 0) :: First10Slot0Tail9
theorem First10Slot0Horner8 : horner PinnedGamma First10Slot0Tail8 = (word 1478274190 1898755178 836293194 1814218787 821658164 1464275131 1278673777 1436035196) := by
  rw [First10Slot0Tail8]
  exact horner_step _ _ _ _ _ First10Slot0Horner9 First10Slot0Cell8
def First10Slot0Tail7 : List WideExact := (word 830007931 0 0 0 0 0 0 0) :: First10Slot0Tail8
theorem First10Slot0Horner7 : horner PinnedGamma First10Slot0Tail7 = (word 444674085 56993703 1671311460 1793690964 156567041 1864613812 823609814 44526502) := by
  rw [First10Slot0Tail7]
  exact horner_step _ _ _ _ _ First10Slot0Horner8 First10Slot0Cell7
def First10Slot0Tail6 : List WideExact := (word 64584726 0 0 0 0 0 0 0) :: First10Slot0Tail7
theorem First10Slot0Horner6 : horner PinnedGamma First10Slot0Tail6 = (word 762267135 61910109 418267349 734874614 505041128 957255630 2126947575 2056970184) := by
  rw [First10Slot0Tail6]
  exact horner_step _ _ _ _ _ First10Slot0Horner7 First10Slot0Cell6
def First10Slot0Tail5 : List WideExact := (word 1814291695 0 0 0 0 0 0 0) :: First10Slot0Tail6
theorem First10Slot0Horner5 : horner PinnedGamma First10Slot0Tail5 = (word 1753566821 1706882630 263308923 418281384 2086141708 742013906 1361759732 930114538) := by
  rw [First10Slot0Tail5]
  exact horner_step _ _ _ _ _ First10Slot0Horner6 First10Slot0Cell5
def First10Slot0Tail4 : List WideExact := (word 155835843 0 0 0 0 0 0 0) :: First10Slot0Tail5
theorem First10Slot0Horner4 : horner PinnedGamma First10Slot0Tail4 = (word 1849071645 273911394 1995075740 2084906580 14610573 1288632702 141701394 1922083407) := by
  rw [First10Slot0Tail4]
  exact horner_step _ _ _ _ _ First10Slot0Horner5 First10Slot0Cell4
def First10Slot0Tail3 : List WideExact := (word 1889451102 0 0 0 0 0 0 0) :: First10Slot0Tail4
theorem First10Slot0Horner3 : horner PinnedGamma First10Slot0Tail3 = (word 450565279 512451080 281591292 1757641039 1295006484 190651437 604633563 499980352) := by
  rw [First10Slot0Tail3]
  exact horner_step _ _ _ _ _ First10Slot0Horner4 First10Slot0Cell3
def First10Slot0Tail2 : List WideExact := (word 54466046 0 0 0 0 0 0 0) :: First10Slot0Tail3
theorem First10Slot0Horner2 : horner PinnedGamma First10Slot0Tail2 = (word 1505037924 1631809577 1235175786 1103239672 1740333881 571171574 1980513565 1087929059) := by
  rw [First10Slot0Tail2]
  exact horner_step _ _ _ _ _ First10Slot0Horner3 First10Slot0Cell2
def First10Slot0Tail1 : List WideExact := (word 1951622945 0 0 0 0 0 0 0) :: First10Slot0Tail2
theorem First10Slot0Horner1 : horner PinnedGamma First10Slot0Tail1 = (word 294396237 1753344620 2115256653 1228629197 817148814 494048284 1038565822 10934487) := by
  rw [First10Slot0Tail1]
  exact horner_step _ _ _ _ _ First10Slot0Horner2 First10Slot0Cell1
def First10Slot0Tail0 : List WideExact := (word 1831227153 0 0 0 0 0 0 0) :: First10Slot0Tail1
theorem First10Slot0Horner0 : horner PinnedGamma First10Slot0Tail0 = (word 1801245340 1954923013 2130120564 778788223 881056390 438966961 146585825 785231579) := by
  rw [First10Slot0Tail0]
  exact horner_step _ _ _ _ _ First10Slot0Horner1 First10Slot0Cell0
theorem First10Slot0Spine : List.ofFn First10Slot0 = First10Slot0Tail0 := by rfl
attribute [local irreducible] PinnedGamma word
theorem First10Slot0Actual : TwoFoldExtraction.batchedWord
    (LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
      (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2) PinnedGamma
    (AspisR1.childIndex (⟨3649,by omega⟩ : Fin 262144) 0) = (word 1801245340 1954923013 2130120564 778788223 881056390 438966961 146585825 785231579) := by
  rw [first_batched_horner,First10Word0,First10Slot0Spine,First10Slot0Horner0]
#print axioms First10Slot0Actual
end AspisRefine.PinnedArithmetic
