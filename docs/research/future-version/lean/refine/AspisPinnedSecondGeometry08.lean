import AspisPinnedSecondGeometry07
import AspisPinnedQueryDecode
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AspisCircleGroupOrder
theorem CirclePower91 : (g^(91:Nat)).val = (924358641,1577205411) := by
  exact circle_power_odd 90 430426420 308360131 924358641 1577205411 CirclePower90 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-391004290988975973) 924358641 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (545785790108283922) 1577205411 2147483647).mpr (by norm_num))
theorem CirclePower182 : (g^(182:Nat)).val = (2049618010,1067206337) := by
  exact circle_power_even 91 924358641 1577205411 2049618010 1067206337 CirclePower91 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1633138011296312040) 2049618010 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2915806900579612902) 1067206337 2147483647).mpr (by norm_num))
theorem CirclePower183 : (g^(183:Nat)).val = (59803849,1583788062) := by
  exact circle_power_odd 182 2049618010 1067206337 59803849 1583788062 CirclePower182 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1353230248797286331) 59803849 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2598939871448144904) 1583788062 2147483647).mpr (by norm_num))
theorem CirclePower366 : (g^(366:Nat)).val = (1117728476,862089260) := by
  exact circle_power_even 183 59803849 1583788062 1117728476 862089260 CirclePower183 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-2504808124978501043) 1117728476 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (189433244215701276) 862089260 2147483647).mpr (by norm_num))
theorem CirclePower732 : (g^(732:Nat)).val = (554792626,1839590779) := by
  exact circle_power_even 366 1117728476 862089260 554792626 1839590779 CirclePower366 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (506119053853934976) 554792626 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1927163429511535520) 1839590779 2147483647).mpr (by norm_num))
theorem CirclePower733 : (g^(733:Nat)).val = (1070803596,1869277408) := by
  exact circle_power_odd 732 554792626 1839590779 1070803596 1869277408 CirclePower732 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-2332622856144194865) 1070803596 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (703483612760398756) 1869277408 2147483647).mpr (by norm_num))
theorem CirclePower1466 : (g^(1466:Nat)).val = (1666903455,28643527) := by
  exact circle_power_even 733 1070803596 1869277408 1666903455 28643527 CirclePower733 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-2347577686852667248) 1666903455 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (4003257940815918336) 28643527 2147483647).mpr (by norm_num))
theorem CirclePower1467 : (g^(1467:Nat)).val = (1090072426,1807529902) := by
  exact circle_power_odd 1466 1666903455 28643527 1090072426 1807529902 CirclePower1466 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-36320327554612811) 1090072426 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2113653288796835519) 1807529902 2147483647).mpr (by norm_num))
theorem CirclePower2934 : (g^(2934:Nat)).val = (1273911504,1100362194) := by
  exact circle_power_even 1467 1090072426 1807529902 1273911504 1100362194 CirclePower1467 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-2078906452698604128) 1273911504 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3940677010681364504) 1100362194 2147483647).mpr (by norm_num))
theorem CirclePower5868 : (g^(5868:Nat)).val = (490039756,1385797935) := by
  exact circle_power_even 2934 1273911504 1100362194 490039756 1385797935 CirclePower2934 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (412053562039048380) 490039756 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2803528115006559552) 1385797935 2147483647).mpr (by norm_num))
theorem CirclePower11736 : (g^(11736:Nat)).val = (1907788179,1570585103) := by
  exact circle_power_even 5868 490039756 1385797935 1907788179 1570585103 CirclePower5868 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1680296954189724689) 1907788179 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1358192163865407720) 1570585103 2147483647).mpr (by norm_num))
theorem CirclePower11737 : (g^(11737:Nat)).val = (214561472,662247598) := by
  exact circle_power_odd 11736 1907788179 1570585103 214561472 662247598 CirclePower11736 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1991520475816096411) 214561472 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2419097969892810523) 662247598 2147483647).mpr (by norm_num))
theorem CirclePower23474 : (g^(23474:Nat)).val = (837638211,1097678762) := by
  exact circle_power_even 11737 214561472 662247598 837638211 1097678762 CirclePower11737 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-392535255789962820) 837638211 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (284185638910688512) 1097678762 2147483647).mpr (by norm_num))
theorem CirclePower23475 : (g^(23475:Nat)).val = (842927660,1715624249) := by
  exact circle_power_odd 23474 837638211 1097678762 842927660 1715624249 CirclePower23474 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1391869646396726704) 842927660 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1062135157139926177) 1715624249 2147483647).mpr (by norm_num))
theorem CirclePower46950 : (g^(46950:Nat)).val = (1134748015,880010296) := by
  exact circle_power_even 23475 842927660 1715624249 1134748015 880010296 CirclePower23475 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-2232839523763738401) 1134748015 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2892294267297654680) 880010296 2147483647).mpr (by norm_num))
theorem CirclePower46951 : (g^(46951:Nat)).val = (1537737927,604109106) := by
  exact circle_power_odd 46950 1134748015 880010296 1537737927 604109106 CirclePower46950 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1115863457420233578) 1537737927 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1438873900905801937) 604109106 2147483647).mpr (by norm_num))
theorem CirclePower93902 : (g^(93902:Nat)).val = (30485521,1544311277) := by
  exact circle_power_even 46951 1537737927 604109106 30485521 1544311277 CirclePower46951 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1999690120182138093) 30485521 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1857922968684526524) 1544311277 2147483647).mpr (by norm_num))
theorem CirclePower187804 : (g^(187804:Nat)).val = (985458501,392389214) := by
  exact circle_power_even 93902 30485521 1544311277 985458501 392389214 CirclePower93902 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-2383967953278729288) 985458501 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (94158267731040634) 392389214 2147483647).mpr (by norm_num))
theorem CirclePower187805 : (g^(187805:Nat)).val = (2066673544,1141070209) := by
  exact circle_power_odd 187804 985458501 392389214 2066673544 1141070209 CirclePower187804 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-497554160598760120) 2066673544 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1249573031128635751) 1141070209 2147483647).mpr (by norm_num))
theorem CirclePower375610 : (g^(375610:Nat)).val = (924253087,670189578) := by
  exact circle_power_even 187805 2066673544 1141070209 924253087 670189578 CirclePower187805 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2969098315602216255) 924253087 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (4716439225573701392) 670189578 2147483647).mpr (by norm_num))
theorem CirclePower751220 : (g^(751220:Nat)).val = (1085661755,139699883) := by
  exact circle_power_even 375610 924253087 670189578 1085661755 139699883 CirclePower375610 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (405089698369211485) 1085661755 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1238849572683454572) 139699883 2147483647).mpr (by norm_num))
theorem CirclePower1502440 : (g^(1502440:Nat)).val = (539114638,1057886079) := by
  exact circle_power_even 751220 1085661755 139699883 539114638 1057886079 CirclePower751220 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1159145388959466336) 539114638 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (303333640302149330) 1057886079 2147483647).mpr (by norm_num))
theorem CirclePower3004880 : (g^(3004880:Nat)).val = (1480068197,138509253) := by
  exact circle_power_even 1502440 539114638 1057886079 1480068197 138509253 CirclePower1502440 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-828478363236123197) 1480068197 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1140643741050648804) 138509253 2147483647).mpr (by norm_num))
theorem CirclePower6009760 : (g^(6009760:Nat)).val = (858624733,1222076038) := by
  exact circle_power_even 3004880 1480068197 138509253 858624733 1222076038 CirclePower3004880 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2171417054604212800) 858624733 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (410006280711053682) 1222076038 2147483647).mpr (by norm_num))
theorem CirclePower12019520 : (g^(12019520:Nat)).val = (819095573,506683306) := by
  exact circle_power_even 6009760 858624733 1222076038 819095573 506683306 CirclePower6009760 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-756233410534456155) 819095573 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2098609423666895708) 506683306 2147483647).mpr (by norm_num))
theorem CirclePower24039040 : (g^(24039040:Nat)).val = (1053324108,2082054994) := by
  exact circle_power_even 12019520 819095573 506683306 1053324108 2082054994 CirclePower12019520 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (414189585129108693) 1053324108 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (830044105715208676) 2082054994 2147483647).mpr (by norm_num))
theorem CirclePower48078080 : (g^(48078080:Nat)).val = (317821012,433203864) := by
  exact circle_power_even 24039040 1053324108 2082054994 317821012 433203864 CirclePower24039040 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-3225461321546344372) 317821012 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (4386157438723990704) 433203864 2147483647).mpr (by norm_num))
theorem CirclePower96156160 : (g^(96156160:Nat)).val = (1151903762,2074838365) := by
  exact circle_power_even 48078080 317821012 433203864 1151903762 2074838365 CirclePower48078080 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-86655392115826352) 1151903762 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (275362580917580736) 2074838365 2147483647).mpr (by norm_num))
theorem CirclePower192312320 : (g^(192312320:Nat)).val = (1972855841,2045048266) := by
  exact circle_power_even 96156160 1151903762 2074838365 1972855841 2045048266 CirclePower96156160 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-2978071963966120581) 1972855841 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (4780028236370858260) 2045048266 2147483647).mpr (by norm_num))
theorem CirclePower384624640 : (g^(384624640:Nat)).val = (943621304,1162876499) := by
  exact circle_power_even 192312320 1972855841 2045048266 943621304 1162876499 CirclePower192312320 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-290062240901789475) 943621304 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (8069170833410043412) 1162876499 2147483647).mpr (by norm_num))
theorem CirclePower219 : (g^(219:Nat)).val = (742915033,302287293) := by
  exact circle_power_odd 218 720704015 1704001039 742915033 302287293 CirclePower218 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-2160693462414876067) 742915033 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (913861215311571423) 302287293 2147483647).mpr (by norm_num))
theorem CirclePower438 : (g^(438:Nat)).val = (585484066,1561821963) := by
  exact circle_power_even 219 742915033 302287293 585484066 1561821963 CirclePower219 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (460545138748123240) 585484066 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (449147548509151338) 1561821963 2147483647).mpr (by norm_num))
theorem CirclePower439 : (g^(439:Nat)).val = (1554663367,1278324319) := by
  exact circle_power_odd 438 585484066 1561821963 1554663367 1278324319 CirclePower438 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1980408713334100417) 1554663367 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (742400720989756244) 1278324319 2147483647).mpr (by norm_num))
theorem CirclePower878 : (g^(878:Nat)).val = (1728269515,1349774790) := by
  exact circle_power_even 439 1554663367 1278324319 1728269515 1349774790 CirclePower439 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (782865120144962928) 1728269515 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3974727979789044146) 1349774790 2147483647).mpr (by norm_num))
theorem CirclePower1756 : (g^(1756:Nat)).val = (560263499,1428906151) := by
  exact circle_power_even 878 1728269515 1349774790 560263499 1428906151 CirclePower878 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1165023532758791125) 560263499 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (4665549243345053700) 1428906151 2147483647).mpr (by norm_num))
theorem CirclePower1757 : (g^(1757:Nat)).val = (262595274,305018593) := by
  exact circle_power_odd 1756 560263499 1428906151 262595274 305018593 CirclePower1756 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1811869892304896275) 262595274 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (710420743585160979) 305018593 2147483647).mpr (by norm_num))
theorem CirclePower3514 : (g^(3514:Nat)).val = (697728065,1477581883) := by
  exact circle_power_even 1757 262595274 305018593 697728065 1477581883 CirclePower1757 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-24080064148564573) 697728065 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (160192882007858964) 1477581883 2147483647).mpr (by norm_num))
theorem CirclePower3515 : (g^(3515:Nat)).val = (2039873013,372275515) := by
  exact circle_power_odd 3514 697728065 1477581883 2039873013 372275515 CirclePower3514 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1873591295699146579) 2039873013 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (884727438614076261) 372275515 2147483647).mpr (by norm_num))
theorem CirclePower7030 : (g^(7030:Nat)).val = (1362944191,1463570184) := by
  exact circle_power_even 3515 2039873013 372275515 1362944191 1463570184 CirclePower3515 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (4022492850097182944) 1362944191 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1518789552898353390) 1463570184 2147483647).mpr (by norm_num))
theorem CirclePower14060 : (g^(14060:Nat)).val = (1623977933,1086799064) := by
  exact circle_power_even 7030 1362944191 1463570184 1623977933 1086799064 CirclePower7030 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-284420815713149375) 1623977933 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3989528960807202288) 1086799064 2147483647).mpr (by norm_num))
theorem CirclePower28120 : (g^(28120:Nat)).val = (1910713745,591136737) := by
  exact circle_power_even 14060 1623977933 1086799064 1910713745 591136737 CirclePower14060 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1456172121359676393) 1910713745 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3529875395082109424) 591136737 2147483647).mpr (by norm_num))
theorem CirclePower28121 : (g^(28121:Nat)).val = (1733358823,1829144004) := by
  exact circle_power_odd 28120 1910713745 591136737 1733358823 1829144004 CirclePower28120 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-749568367704214061) 1733358823 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2422807620210880609) 1829144004 2147483647).mpr (by norm_num))
theorem CirclePower56242 : (g^(56242:Nat)).val = (1612401553,860057690) := by
  exact circle_power_even 28121 1733358823 1829144004 1612401553 860057690 CirclePower28121 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-341234978097206687) 1612401553 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (6341125795741894584) 860057690 2147483647).mpr (by norm_num))
theorem CirclePower56243 : (g^(56243:Nat)).val = (152755582,1218256799) := by
  exact circle_power_odd 56242 1612401553 860057690 152755582 1218256799 CirclePower56242 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1090563316157265764) 152755582 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2044544234347676499) 1218256799 2147483647).mpr (by norm_num))
theorem CirclePower112486 : (g^(112486:Nat)).val = (868298137,1743010328) := by
  exact circle_power_even 56243 152755582 1218256799 868298137 1743010328 CirclePower56243 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1460815360477567677) 868298137 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (372191052713404036) 1743010328 2147483647).mpr (by norm_num))
theorem CirclePower112487 : (g^(112487:Nat)).val = (2056112984,1074501631) := by
  exact circle_power_odd 112486 868298137 1743010328 2056112984 1074501631 CirclePower112486 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-2210157701778511670) 2056112984 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1101012307090894407) 1074501631 2147483647).mpr (by norm_num))
theorem CirclePower224974 : (g^(224974:Nat)).val = (1805069798,1620109334) := by
  exact circle_power_even 112487 2056112984 1074501631 1805069798 1620109334 CirclePower112487 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3073046847951724095) 1805069798 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (4418593509656553808) 1620109334 2147483647).mpr (by norm_num))
theorem CirclePower449948 : (g^(449948:Nat)).val = (402406366,1178804914) := by
  exact circle_power_even 224974 1805069798 1620109334 402406366 1178804914 CirclePower224974 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (633522721537837248) 402406366 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (5848820856522589064) 1178804914 2147483647).mpr (by norm_num))
theorem CirclePower449949 : (g^(449949:Nat)).val = (654352752,1874842486) := by
  exact circle_power_odd 449948 402406366 1178804914 654352752 1874842486 CirclePower449948 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1494738567157685490) 654352752 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (510256032096075046) 1874842486 2147483647).mpr (by norm_num))
theorem CirclePower899898 : (g^(899898:Nat)).val = (593553089,1206743550) := by
  exact circle_power_even 449949 654352752 1874842486 593553089 1206743550 CirclePower449949 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-3086856823260686692) 593553089 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2453616680561242944) 1206743550 2147483647).mpr (by norm_num))
theorem CirclePower1799796 : (g^(1799796:Nat)).val = (1628260891,924650196) := by
  exact circle_power_even 899898 593553089 1206743550 1628260891 924650196 CirclePower899898 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1103924726005160579) 1628260891 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1432532723466651900) 924650196 2147483647).mpr (by norm_num))
theorem CirclePower3599592 : (g^(3599592:Nat)).val = (932153622,2138984152) := by
  exact circle_power_even 1799796 1628260891 924650196 932153622 2138984152 CirclePower1799796 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1796255544197275465) 932153622 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3011143504004569272) 2138984152 2147483647).mpr (by norm_num))
theorem CirclePower7199184 : (g^(7199184:Nat)).val = (2016743758,1847015472) := by
  exact circle_power_even 3599592 932153622 2138984152 2016743758 1847015472 CirclePower3599592 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-3706342827499440220) 2016743758 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3987723649374797088) 1847015472 2147483647).mpr (by norm_num))
theorem CirclePower14398368 : (g^(14398368:Nat)).val = (2025198701,1044606874) := by
  exact circle_power_even 7199184 2016743758 1847015472 2025198701 1044606874 CirclePower7199184 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (655789231624579780) 2025198701 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (7449913848170847552) 1044606874 2147483647).mpr (by norm_num))
theorem CirclePower28796736 : (g^(28796736:Nat)).val = (1558658927,323268106) := by
  exact circle_power_even 14398368 2025198701 1044606874 1558658927 323268106 CirclePower14398368 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3010226257324035525) 1558658927 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (4231072968560941348) 323268106 2147483647).mpr (by norm_num))
theorem CirclePower57593472 : (g^(57593472:Nat)).val = (720354863,1698443735) := by
  exact circle_power_even 28796736 1558658927 323268106 720354863 1698443735 CirclePower28796736 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2324915382359964093) 720354863 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1007729438462564524) 1698443735 2147483647).mpr (by norm_num))
theorem CirclePower115186944 : (g^(115186944:Nat)).val = (1189463281,1701980998) := by
  exact circle_power_even 57593472 720354863 1698443735 1189463281 1701980998 CirclePower57593472 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-2365799992313001456) 1189463281 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2446964408078266610) 1701980998 2147483647).mpr (by norm_num))
theorem CirclePower230373888 : (g^(230373888:Nat)).val = (1138863480,1993719247) := by
  exact circle_power_even 115186944 1189463281 1701980998 1138863480 1993719247 CirclePower115186944 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1481916420705791043) 1138863480 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (4048887804161468876) 1993719247 2147483647).mpr (by norm_num))
theorem CirclePower460747776 : (g^(460747776:Nat)).val = (754347900,1221887053) := by
  exact circle_power_even 230373888 1138863480 1993719247 754347900 1221887053 CirclePower230373888 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-2677906409780536609) 754347900 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (4541148079562799120) 1221887053 2147483647).mpr (by norm_num))
theorem CirclePower921495552 : (g^(921495552:Nat)).val = (1162876499,1203862343) := by
  exact circle_power_even 460747776 754347900 1221887053 1162876499 1203862343 CirclePower460747776 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-923967216054614809) 1162876499 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1843455864935477400) 1203862343 2147483647).mpr (by norm_num))
theorem CirclePower769249280 : (g^(769249280:Nat)).val = (1296707027,390297643) := by
  exact circle_power_even 384624640 943621304 1162876499 1296707027 390297643 CirclePower384624640 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-461860586563836585) 1296707027 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2194630076754669392) 390297643 2147483647).mpr (by norm_num))
theorem SecondGeometry08X0 : AspisV7ExactOneFoldDomains.storedFirstLineX18 ⟨236468,by omega⟩ = (943621304 : ZMod AspisCircleGroupOrder.P) := by
  unfold AspisV7ExactOneFoldDomains.storedFirstLineX18 AspisV7ExactOneFoldDomains.line18X AspisV7ExactOneFoldDomains.line18Point
  change AspisCircleGroupOrder.X (g^(384624640:Int)) = _
  exact circle_nat_coordinate 384624640 _ _ CirclePower384624640
#print axioms SecondGeometry08X0
theorem SecondGeometry08X1 : AspisV7ExactOneFoldDomains.storedFirstLineX18 ⟨236470,by omega⟩ = (1162876499 : ZMod AspisCircleGroupOrder.P) := by
  unfold AspisV7ExactOneFoldDomains.storedFirstLineX18 AspisV7ExactOneFoldDomains.line18X AspisV7ExactOneFoldDomains.line18Point
  change AspisCircleGroupOrder.X (g^(921495552:Int)) = _
  exact circle_nat_coordinate 921495552 _ _ CirclePower921495552
#print axioms SecondGeometry08X1
theorem SecondGeometry08X2 : AspisV5FriReleasedLineGeometry.storedLine17X ⟨118234,by omega⟩ = (1296707027 : ZMod AspisCircleGroupOrder.P) := by
  unfold AspisV5FriReleasedLineGeometry.storedLine17X AspisV5FriReleasedLineGeometry.storedLine17Point AspisV5FriExactLineDomains.line17Point
  change AspisCircleGroupOrder.X (g^(769249280:Int)) = _
  exact circle_nat_coordinate 769249280 _ _ CirclePower769249280
#print axioms SecondGeometry08X2
end AspisRefine.PinnedArithmetic
