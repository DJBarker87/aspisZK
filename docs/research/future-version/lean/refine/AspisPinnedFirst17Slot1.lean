import AspisPinnedFirst17Inputs
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft OraclePortStoredDecisionDraftC4
open AspisRefine.Pinned AspisRefine.PinnedCertificates
attribute [local irreducible] proofBytes words
theorem First17Slot1Cell28 : (word 443087889 1841385803 418486102 1459060308 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 0 0 0 0 0 0 0 0) = (word 443087889 1841385803 418486102 1459060308 0 0 0 0) := by
  exact horner_zero_cell _ _
theorem First17Slot1Cell27 : (word 1032868898 1054354247 1630638564 2062621960 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 443087889 1841385803 418486102 1459060308 0 0 0 0) = (word 269206928 240377561 365260009 725532037 1023834432 294690308 2056782832 1249366001) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-5037916562370047383) 269206928 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7827473953199379114) 240377561 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1630805313164083585) 365260009 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5799421379204308859) 725532037 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3922237708941679082) 1023834432 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6623658257128403412) 294690308 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1924432039017058962) 2056782832 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5188944802404770900) 1249366001 2147483647).mpr (by norm_num)
theorem First17Slot1Cell26 : (word 2130190425 68005543 1390234285 2027187040 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 269206928 240377561 365260009 725532037 1023834432 294690308 2056782832 1249366001) = (word 1625586878 200424640 1651326092 1659394888 648144119 877145960 2092817876 1788596709) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-2168097909985132577) 1625586878 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19322569080038432852) 200424640 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1782796058014889321) 1651326092 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8776027724995292631) 1659394888 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1058472238312914734) 648144119 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13615414893327996923) 877145960 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2883044599028816449) 2092817876 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7265377961345561694) 1788596709 2147483647).mpr (by norm_num)
theorem First17Slot1Cell25 : (word 1827702948 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1625586878 200424640 1651326092 1659394888 648144119 877145960 2092817876 1788596709) = (word 13975309 1967306499 517005125 1932240562 1720282291 769277522 70480561 399069983) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4481419634616588830) 13975309 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (28632354758956259606) 1967306499 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2495717295759539188) 517005125 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13556072076458719034) 1932240562 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (874151703623382020) 1720282291 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20574599832614398778) 769277522 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3509755416261763783) 70480561 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13156081865324608923) 399069983 2147483647).mpr (by norm_num)
theorem First17Slot1Cell24 : (word 1711159581 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 13975309 1967306499 517005125 1932240562 1720282291 769277522 70480561 399069983) = (word 401689116 1710620295 1516103607 856084961 732435659 1856430109 867014255 1966406417) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-8547153992488290135) 401689116 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14055996369359086097) 1710620295 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-973330202524265205) 1516103607 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11131745344248808204) 856084961 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-5171881417202433461) 732435659 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10580123836479345398) 1856430109 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-958260228090597469) 867014255 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9656346779048772248) 1966406417 2147483647).mpr (by norm_num)
theorem First17Slot1Cell23 : (word 1340998309 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 401689116 1710620295 1516103607 856084961 732435659 1856430109 867014255 1966406417) = (word 1195719958 1077355143 175642632 1196526301 1181288069 1058910742 1115078376 403852525) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-10549363365714396858) 1195719958 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22538494684181135234) 1077355143 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3271918172579006331) 175642632 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14007453662793210130) 1196526301 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-7058860011583881705) 1181288069 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18324518176836168111) 1058910742 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (309005140376101333) 1115078376 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12725848115246773771) 403852525 2147483647).mpr (by norm_num)
theorem First17Slot1Cell22 : (word 1461154306 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1195719958 1077355143 175642632 1196526301 1181288069 1058910742 1115078376 403852525) = (word 703380927 1852336086 377684624 1292489077 1260650674 2130250748 1564670834 1236577012) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-2796119592835457623) 703380927 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15744203755558214663) 1852336086 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1428966169193846846) 377684624 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10904245492672265842) 1292489077 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (956241187568189468) 1260650674 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12869179348896712476) 2130250748 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1044601449079940219) 1564670834 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8383992163767210507) 1236577012 2147483647).mpr (by norm_num)
theorem First17Slot1Cell21 : (word 1030230494 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 703380927 1852336086 377684624 1292489077 1260650674 2130250748 1564670834 1236577012) = (word 614830047 1545828361 746320529 632961547 508433154 1984436687 1220734962 1257590221) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-8828121363850124520) 614830047 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22971336373232881298) 1545828361 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2302800804749880107) 746320529 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15926613783421441107) 632961547 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3848529958953580998) 508433154 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19193504028295040346) 1984436687 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-342491106098512988) 1220734962 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12606221047043241802) 1257590221 2147483647).mpr (by norm_num)
theorem First17Slot1Cell20 : (word 711230981 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 614830047 1545828361 746320529 632961547 508433154 1984436687 1220734962 1257590221) = (word 996101692 1955698015 1423989469 1261668769 878835979 174202638 1168369385 370103719) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-7032927233323613605) 996101692 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19089840641823742852) 1955698015 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2788688012353524528) 1423989469 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12736116852476083206) 1261668769 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3903791606242995043) 878835979 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16371577997405917221) 174202638 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-77786282489767082) 1168369385 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10372824335150218264) 370103719 2147483647).mpr (by norm_num)
theorem First17Slot1Cell19 : (word 1386982656 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 996101692 1955698015 1423989469 1261668769 878835979 174202638 1168369385 370103719) = (word 1690752976 916072187 912874059 303710402 1320635405 1706784373 73782297 198401901) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (348991477584960516) 1690752976 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20070528095881820425) 916072187 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2837087872277455236) 912874059 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11091656312247765875) 303710402 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (917084022348383727) 1320635405 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15083737523325964218) 1706784373 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3375551999158589127) 73782297 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9289203262068595998) 198401901 2147483647).mpr (by norm_num)
theorem First17Slot1Cell18 : (word 1587304593 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1690752976 916072187 912874059 303710402 1320635405 1706784373 73782297 198401901) = (word 599434031 910908424 1015451450 1208040017 1275780614 935803154 1808441722 669071184) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (367506453432850647) 599434031 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11366235923454977362) 910908424 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2730961021546654225) 1015451450 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10131005292797762313) 1208040017 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2308984679207045980) 1275780614 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10529809403958553942) 935803154 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2757913941416769854) 1808441722 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7820618174362051000) 669071184 2147483647).mpr (by norm_num)
theorem First17Slot1Cell17 : (word 1220636685 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 599434031 910908424 1015451450 1208040017 1275780614 935803154 1808441722 669071184) = (word 1239401232 151521671 2140450299 897101816 176674398 331647418 738006852 79434186) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-843829484971128843) 1239401232 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22229442284321659276) 151521671 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2407380327782889133) 2140450299 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12118094582040785491) 897101816 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1780816783139823490) 176674398 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15921793519851234308) 331647418 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3385109062261174720) 738006852 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10174175936381465488) 79434186 2147483647).mpr (by norm_num)
theorem First17Slot1Cell16 : (word 723619943 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1239401232 151521671 2140450299 897101816 176674398 331647418 738006852 79434186) = (word 1216258488 1078664835 1261931903 2054006949 407285883 57023631 1714877132 830715435) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (4637325441085502433) 1216258488 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15458556870313867100) 1078664835 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4541359273882108185) 1261931903 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6698465125881492367) 2054006949 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4434081149768476122) 407285883 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9999720225359647596) 57023631 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4763487062861043278) 1714877132 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7296761093131410190) 830715435 2147483647).mpr (by norm_num)
theorem First17Slot1Cell15 : (word 1086288831 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1216258488 1078664835 1261931903 2054006949 407285883 57023631 1714877132 830715435) = (word 1625539019 889076752 2100010879 36745384 986201851 1527773653 1062360537 486610225) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-3003096217589773825) 1625539019 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (23468826780747051217) 889076752 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2111911761455978082) 2100010879 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11191140721016101443) 36745384 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (425768514091416209) 986201851 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16583343534443609000) 1527773653 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2056058811726244008) 1062360537 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10601901060899343231) 486610225 2147483647).mpr (by norm_num)
theorem First17Slot1Cell14 : (word 1012944641 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1625539019 889076752 2100010879 36745384 986201851 1527773653 1062360537 486610225) = (word 245927400 1292295267 998848213 275065219 410835646 1949975718 656726122 1766501240) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (5009554709852030712) 245927400 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19874153331058835983) 1292295267 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4640616133139605314) 998848213 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11693330141472558562) 275065219 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4884309473699282832) 410835646 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15614398361436113786) 1949975718 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6305937021124638666) 656726122 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9724746621939363944) 1766501240 2147483647).mpr (by norm_num)
theorem First17Slot1Cell13 : (word 1827755635 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 245927400 1292295267 998848213 275065219 410835646 1949975718 656726122 1766501240) = (word 1836293723 500006665 788362667 1653592127 170005444 952580495 38187490 1021204646) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-9592768159644625408) 1836293723 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16633590016485931786) 500006665 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4052324567636052705) 788362667 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11077088506090904992) 1653592127 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-6629436789412917493) 170005444 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14443742773203059327) 952580495 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-501800440024517743) 38187490 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9754672005530991521) 1021204646 2147483647).mpr (by norm_num)
theorem First17Slot1Cell12 : (word 2005682699 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1836293723 500006665 788362667 1653592127 170005444 952580495 38187490 1021204646) = (word 1408456878 1880375693 1784811382 1990885543 1055358808 1589100326 2143556355 1474067406) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-8326003791198738084) 1408456878 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12944899085169145671) 1880375693 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-542125486769301509) 1784811382 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8771566373147297373) 1990885543 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2950161051204081910) 1055358808 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10858244537824266083) 1589100326 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1263548793436626718) 2143556355 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8973407851658384897) 1474067406 2147483647).mpr (by norm_num)
theorem First17Slot1Cell11 : (word 2043143849 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1408456878 1880375693 1784811382 1990885543 1055358808 1589100326 2143556355 1474067406) = (word 1519712095 88402105 265967773 312420685 1544670540 1343384349 164580392 1462792045) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-6052555174330567397) 1519712095 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (32861177299891925862) 88402105 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (792908961976705949) 265967773 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18544928851723912247) 312420685 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1436597718562541228) 1544670540 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (24997624484751973643) 1343384349 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2708399669169550811) 164580392 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16321998257757202826) 1462792045 2147483647).mpr (by norm_num)
theorem First17Slot1Cell10 : (word 858624345 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1519712095 88402105 265967773 312420685 1544670540 1343384349 164580392 1462792045) = (word 1475600206 1201053489 1062843035 1877220146 1929218496 1673752638 2055601371 483126411) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-6206539898724811361) 1475600206 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11532700749309795002) 1201053489 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1360756125688197538) 1062843035 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9104491986893720766) 1877220146 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-965399856387908131) 1929218496 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10516374839342668247) 1673752638 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1404771694539209736) 2055601371 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7580853770324719580) 483126411 2147483647).mpr (by norm_num)
theorem First17Slot1Cell9 : (word 246995990 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1475600206 1201053489 1062843035 1877220146 1929218496 1673752638 2055601371 483126411) = (word 209017587 2031528906 1979828396 1542688949 1583791746 974937787 1635242754 81433889) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-1044887041156466328) 209017587 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (27748057090238504436) 2031528906 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3811037553402493887) 1979828396 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17107193572104447197) 1542688949 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3578747970647111135) 1583791746 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20635004897087969143) 974937787 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3846015118160182851) 1635242754 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13989098257806266271) 81433889 2147483647).mpr (by norm_num)
theorem First17Slot1Cell8 : (word 199588233 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 209017587 2031528906 1979828396 1542688949 1583791746 974937787 1635242754 81433889) = (word 131412081 1946547933 38540780 1745396331 1301445318 1995291949 1537343665 497608826) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1621867035750375805) 131412081 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (25731500493851895836) 1946547933 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3142225072640834511) 38540780 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14574022695529609615) 1745396331 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1680044101936942171) 1301445318 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17849272219113556003) 1995291949 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4784772312854701710) 1537343665 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12392779307270859322) 497608826 2147483647).mpr (by norm_num)
theorem First17Slot1Cell7 : (word 313130730 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 131412081 1946547933 38540780 1745396331 1301445318 1995291949 1537343665 497608826) = (word 1261789378 1210924408 1229085899 788871541 1860547530 256239130 61083369 2098175359) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-8058866570939395670) 1261789378 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20418031209137202955) 1210924408 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2712146947283004581) 1229085899 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14888476880314842052) 788871541 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3580139961807789965) 1860547530 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16404058679058894125) 256239130 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1417558110704473576) 61083369 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11588347042252682500) 2098175359 2147483647).mpr (by norm_num)
theorem First17Slot1Cell6 : (word 827068176 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1261789378 1210924408 1229085899 788871541 1860547530 256239130 61083369 2098175359) = (word 947161192 795408964 1776880389 1121088629 1584199100 131335764 464290680 1366522517) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-8355464567909929491) 947161192 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17823476758162542309) 795408964 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2036223560407895537) 1776880389 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10932525023895892295) 1121088629 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4127141576399253367) 1584199100 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14381958046507471111) 131335764 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2764177756881410411) 464290680 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10058991374474283995) 1366522517 2147483647).mpr (by norm_num)
theorem First17Slot1Cell5 : (word 1529072445 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 947161192 795408964 1776880389 1121088629 1584199100 131335764 464290680 1366522517) = (word 960687588 1335508219 2023397021 1345102226 1467623828 566893627 1995826315 947483649) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-3557211868219150185) 960687588 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19313988116624709950) 1335508219 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3600831833919005610) 2023397021 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10124288681346546620) 1345102226 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-896009669462937171) 1467623828 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13525549204971277706) 566893627 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4172543266927292558) 1995826315 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10027799938586748459) 947483649 2147483647).mpr (by norm_num)
theorem First17Slot1Cell4 : (word 688186521 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 960687588 1335508219 2023397021 1345102226 1467623828 566893627 1995826315 947483649) = (word 1681647210 1991374034 1688221002 324947148 36484894 408392642 2137710692 434912226) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1032246496886872314) 1681647210 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (28561285535734550799) 1991374034 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4590646115656119462) 1688221002 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14329652442493615830) 324947148 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2713983714934174591) 36484894 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20102395000348964928) 408392642 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5981586343160260151) 2137710692 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12616692281710034510) 434912226 2147483647).mpr (by norm_num)
theorem First17Slot1Cell3 : (word 1745153805 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1681647210 1991374034 1688221002 324947148 36484894 408392642 2137710692 434912226) = (word 1549244567 376017470 986574854 31196185 987859671 398177060 1438837429 433286544) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (6031584351046507665) 1549244567 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (23447623868880793310) 376017470 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3879953358510700026) 986574854 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11522068818596645632) 31196185 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4766062056088052342) 987859671 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18824941044133294808) 398177060 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5551780779143144524) 1438837429 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8652632654135084658) 433286544 2147483647).mpr (by norm_num)
theorem First17Slot1Cell2 : (word 142074101 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1549244567 376017470 986574854 31196185 987859671 398177060 1438837429 433286544) = (word 1586800955 1445049219 839047329 493519364 327020820 1734316049 1524952295 1566712962) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (5806092838662693857) 1586800955 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15898724021120432378) 1445049219 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5684248412535248127) 839047329 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8065435869052281761) 493519364 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6460354987085945807) 327020820 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12241434505132044393) 1734316049 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5807959120001688782) 1524952295 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5965758535559864562) 1566712962 2147483647).mpr (by norm_num)
theorem First17Slot1Cell1 : (word 393796214 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1586800955 1445049219 839047329 493519364 327020820 1734316049 1524952295 1566712962) = (word 484446076 1712629398 530916733 750140729 1859651722 1127255532 1005496195 1599980576) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-5501805611528700519) 484446076 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21586401927961250356) 1712629398 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1033386479925867380) 530916733 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13358764799663440281) 750140729 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1820456526760958035) 1859651722 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18976672255707918377) 1127255532 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1171131670333309802) 1005496195 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10708299861585213476) 1599980576 2147483647).mpr (by norm_num)
theorem First17Slot1Cell0 : (word 1666457350 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 484446076 1712629398 530916733 750140729 1859651722 1127255532 1005496195 1599980576) = (word 1700071463 947815423 666701632 552488740 1525834888 1298545472 1211331745 1069903605) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-7825203038841835118) 1700071463 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19833507158255794336) 947815423 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-221687356143157708) 666701632 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13213347828345066354) 552488740 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3933621686756150092) 1525834888 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16317425380145230689) 1298545472 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1534817717752294263) 1211331745 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10457036103180859670) 1069903605 2147483647).mpr (by norm_num)
def First17Slot1Tail29 : List WideExact := []
theorem First17Slot1Horner29 : horner PinnedGamma First17Slot1Tail29 = (word 0 0 0 0 0 0 0 0) := by rfl
def First17Slot1Tail28 : List WideExact := (word 443087889 1841385803 418486102 1459060308 0 0 0 0) :: First17Slot1Tail29
theorem First17Slot1Horner28 : horner PinnedGamma First17Slot1Tail28 = (word 443087889 1841385803 418486102 1459060308 0 0 0 0) := by
  rw [First17Slot1Tail28]
  exact horner_step _ _ _ _ _ First17Slot1Horner29 First17Slot1Cell28
def First17Slot1Tail27 : List WideExact := (word 1032868898 1054354247 1630638564 2062621960 0 0 0 0) :: First17Slot1Tail28
theorem First17Slot1Horner27 : horner PinnedGamma First17Slot1Tail27 = (word 269206928 240377561 365260009 725532037 1023834432 294690308 2056782832 1249366001) := by
  rw [First17Slot1Tail27]
  exact horner_step _ _ _ _ _ First17Slot1Horner28 First17Slot1Cell27
def First17Slot1Tail26 : List WideExact := (word 2130190425 68005543 1390234285 2027187040 0 0 0 0) :: First17Slot1Tail27
theorem First17Slot1Horner26 : horner PinnedGamma First17Slot1Tail26 = (word 1625586878 200424640 1651326092 1659394888 648144119 877145960 2092817876 1788596709) := by
  rw [First17Slot1Tail26]
  exact horner_step _ _ _ _ _ First17Slot1Horner27 First17Slot1Cell26
def First17Slot1Tail25 : List WideExact := (word 1827702948 0 0 0 0 0 0 0) :: First17Slot1Tail26
theorem First17Slot1Horner25 : horner PinnedGamma First17Slot1Tail25 = (word 13975309 1967306499 517005125 1932240562 1720282291 769277522 70480561 399069983) := by
  rw [First17Slot1Tail25]
  exact horner_step _ _ _ _ _ First17Slot1Horner26 First17Slot1Cell25
def First17Slot1Tail24 : List WideExact := (word 1711159581 0 0 0 0 0 0 0) :: First17Slot1Tail25
theorem First17Slot1Horner24 : horner PinnedGamma First17Slot1Tail24 = (word 401689116 1710620295 1516103607 856084961 732435659 1856430109 867014255 1966406417) := by
  rw [First17Slot1Tail24]
  exact horner_step _ _ _ _ _ First17Slot1Horner25 First17Slot1Cell24
def First17Slot1Tail23 : List WideExact := (word 1340998309 0 0 0 0 0 0 0) :: First17Slot1Tail24
theorem First17Slot1Horner23 : horner PinnedGamma First17Slot1Tail23 = (word 1195719958 1077355143 175642632 1196526301 1181288069 1058910742 1115078376 403852525) := by
  rw [First17Slot1Tail23]
  exact horner_step _ _ _ _ _ First17Slot1Horner24 First17Slot1Cell23
def First17Slot1Tail22 : List WideExact := (word 1461154306 0 0 0 0 0 0 0) :: First17Slot1Tail23
theorem First17Slot1Horner22 : horner PinnedGamma First17Slot1Tail22 = (word 703380927 1852336086 377684624 1292489077 1260650674 2130250748 1564670834 1236577012) := by
  rw [First17Slot1Tail22]
  exact horner_step _ _ _ _ _ First17Slot1Horner23 First17Slot1Cell22
def First17Slot1Tail21 : List WideExact := (word 1030230494 0 0 0 0 0 0 0) :: First17Slot1Tail22
theorem First17Slot1Horner21 : horner PinnedGamma First17Slot1Tail21 = (word 614830047 1545828361 746320529 632961547 508433154 1984436687 1220734962 1257590221) := by
  rw [First17Slot1Tail21]
  exact horner_step _ _ _ _ _ First17Slot1Horner22 First17Slot1Cell21
def First17Slot1Tail20 : List WideExact := (word 711230981 0 0 0 0 0 0 0) :: First17Slot1Tail21
theorem First17Slot1Horner20 : horner PinnedGamma First17Slot1Tail20 = (word 996101692 1955698015 1423989469 1261668769 878835979 174202638 1168369385 370103719) := by
  rw [First17Slot1Tail20]
  exact horner_step _ _ _ _ _ First17Slot1Horner21 First17Slot1Cell20
def First17Slot1Tail19 : List WideExact := (word 1386982656 0 0 0 0 0 0 0) :: First17Slot1Tail20
theorem First17Slot1Horner19 : horner PinnedGamma First17Slot1Tail19 = (word 1690752976 916072187 912874059 303710402 1320635405 1706784373 73782297 198401901) := by
  rw [First17Slot1Tail19]
  exact horner_step _ _ _ _ _ First17Slot1Horner20 First17Slot1Cell19
def First17Slot1Tail18 : List WideExact := (word 1587304593 0 0 0 0 0 0 0) :: First17Slot1Tail19
theorem First17Slot1Horner18 : horner PinnedGamma First17Slot1Tail18 = (word 599434031 910908424 1015451450 1208040017 1275780614 935803154 1808441722 669071184) := by
  rw [First17Slot1Tail18]
  exact horner_step _ _ _ _ _ First17Slot1Horner19 First17Slot1Cell18
def First17Slot1Tail17 : List WideExact := (word 1220636685 0 0 0 0 0 0 0) :: First17Slot1Tail18
theorem First17Slot1Horner17 : horner PinnedGamma First17Slot1Tail17 = (word 1239401232 151521671 2140450299 897101816 176674398 331647418 738006852 79434186) := by
  rw [First17Slot1Tail17]
  exact horner_step _ _ _ _ _ First17Slot1Horner18 First17Slot1Cell17
def First17Slot1Tail16 : List WideExact := (word 723619943 0 0 0 0 0 0 0) :: First17Slot1Tail17
theorem First17Slot1Horner16 : horner PinnedGamma First17Slot1Tail16 = (word 1216258488 1078664835 1261931903 2054006949 407285883 57023631 1714877132 830715435) := by
  rw [First17Slot1Tail16]
  exact horner_step _ _ _ _ _ First17Slot1Horner17 First17Slot1Cell16
def First17Slot1Tail15 : List WideExact := (word 1086288831 0 0 0 0 0 0 0) :: First17Slot1Tail16
theorem First17Slot1Horner15 : horner PinnedGamma First17Slot1Tail15 = (word 1625539019 889076752 2100010879 36745384 986201851 1527773653 1062360537 486610225) := by
  rw [First17Slot1Tail15]
  exact horner_step _ _ _ _ _ First17Slot1Horner16 First17Slot1Cell15
def First17Slot1Tail14 : List WideExact := (word 1012944641 0 0 0 0 0 0 0) :: First17Slot1Tail15
theorem First17Slot1Horner14 : horner PinnedGamma First17Slot1Tail14 = (word 245927400 1292295267 998848213 275065219 410835646 1949975718 656726122 1766501240) := by
  rw [First17Slot1Tail14]
  exact horner_step _ _ _ _ _ First17Slot1Horner15 First17Slot1Cell14
def First17Slot1Tail13 : List WideExact := (word 1827755635 0 0 0 0 0 0 0) :: First17Slot1Tail14
theorem First17Slot1Horner13 : horner PinnedGamma First17Slot1Tail13 = (word 1836293723 500006665 788362667 1653592127 170005444 952580495 38187490 1021204646) := by
  rw [First17Slot1Tail13]
  exact horner_step _ _ _ _ _ First17Slot1Horner14 First17Slot1Cell13
def First17Slot1Tail12 : List WideExact := (word 2005682699 0 0 0 0 0 0 0) :: First17Slot1Tail13
theorem First17Slot1Horner12 : horner PinnedGamma First17Slot1Tail12 = (word 1408456878 1880375693 1784811382 1990885543 1055358808 1589100326 2143556355 1474067406) := by
  rw [First17Slot1Tail12]
  exact horner_step _ _ _ _ _ First17Slot1Horner13 First17Slot1Cell12
def First17Slot1Tail11 : List WideExact := (word 2043143849 0 0 0 0 0 0 0) :: First17Slot1Tail12
theorem First17Slot1Horner11 : horner PinnedGamma First17Slot1Tail11 = (word 1519712095 88402105 265967773 312420685 1544670540 1343384349 164580392 1462792045) := by
  rw [First17Slot1Tail11]
  exact horner_step _ _ _ _ _ First17Slot1Horner12 First17Slot1Cell11
def First17Slot1Tail10 : List WideExact := (word 858624345 0 0 0 0 0 0 0) :: First17Slot1Tail11
theorem First17Slot1Horner10 : horner PinnedGamma First17Slot1Tail10 = (word 1475600206 1201053489 1062843035 1877220146 1929218496 1673752638 2055601371 483126411) := by
  rw [First17Slot1Tail10]
  exact horner_step _ _ _ _ _ First17Slot1Horner11 First17Slot1Cell10
def First17Slot1Tail9 : List WideExact := (word 246995990 0 0 0 0 0 0 0) :: First17Slot1Tail10
theorem First17Slot1Horner9 : horner PinnedGamma First17Slot1Tail9 = (word 209017587 2031528906 1979828396 1542688949 1583791746 974937787 1635242754 81433889) := by
  rw [First17Slot1Tail9]
  exact horner_step _ _ _ _ _ First17Slot1Horner10 First17Slot1Cell9
def First17Slot1Tail8 : List WideExact := (word 199588233 0 0 0 0 0 0 0) :: First17Slot1Tail9
theorem First17Slot1Horner8 : horner PinnedGamma First17Slot1Tail8 = (word 131412081 1946547933 38540780 1745396331 1301445318 1995291949 1537343665 497608826) := by
  rw [First17Slot1Tail8]
  exact horner_step _ _ _ _ _ First17Slot1Horner9 First17Slot1Cell8
def First17Slot1Tail7 : List WideExact := (word 313130730 0 0 0 0 0 0 0) :: First17Slot1Tail8
theorem First17Slot1Horner7 : horner PinnedGamma First17Slot1Tail7 = (word 1261789378 1210924408 1229085899 788871541 1860547530 256239130 61083369 2098175359) := by
  rw [First17Slot1Tail7]
  exact horner_step _ _ _ _ _ First17Slot1Horner8 First17Slot1Cell7
def First17Slot1Tail6 : List WideExact := (word 827068176 0 0 0 0 0 0 0) :: First17Slot1Tail7
theorem First17Slot1Horner6 : horner PinnedGamma First17Slot1Tail6 = (word 947161192 795408964 1776880389 1121088629 1584199100 131335764 464290680 1366522517) := by
  rw [First17Slot1Tail6]
  exact horner_step _ _ _ _ _ First17Slot1Horner7 First17Slot1Cell6
def First17Slot1Tail5 : List WideExact := (word 1529072445 0 0 0 0 0 0 0) :: First17Slot1Tail6
theorem First17Slot1Horner5 : horner PinnedGamma First17Slot1Tail5 = (word 960687588 1335508219 2023397021 1345102226 1467623828 566893627 1995826315 947483649) := by
  rw [First17Slot1Tail5]
  exact horner_step _ _ _ _ _ First17Slot1Horner6 First17Slot1Cell5
def First17Slot1Tail4 : List WideExact := (word 688186521 0 0 0 0 0 0 0) :: First17Slot1Tail5
theorem First17Slot1Horner4 : horner PinnedGamma First17Slot1Tail4 = (word 1681647210 1991374034 1688221002 324947148 36484894 408392642 2137710692 434912226) := by
  rw [First17Slot1Tail4]
  exact horner_step _ _ _ _ _ First17Slot1Horner5 First17Slot1Cell4
def First17Slot1Tail3 : List WideExact := (word 1745153805 0 0 0 0 0 0 0) :: First17Slot1Tail4
theorem First17Slot1Horner3 : horner PinnedGamma First17Slot1Tail3 = (word 1549244567 376017470 986574854 31196185 987859671 398177060 1438837429 433286544) := by
  rw [First17Slot1Tail3]
  exact horner_step _ _ _ _ _ First17Slot1Horner4 First17Slot1Cell3
def First17Slot1Tail2 : List WideExact := (word 142074101 0 0 0 0 0 0 0) :: First17Slot1Tail3
theorem First17Slot1Horner2 : horner PinnedGamma First17Slot1Tail2 = (word 1586800955 1445049219 839047329 493519364 327020820 1734316049 1524952295 1566712962) := by
  rw [First17Slot1Tail2]
  exact horner_step _ _ _ _ _ First17Slot1Horner3 First17Slot1Cell2
def First17Slot1Tail1 : List WideExact := (word 393796214 0 0 0 0 0 0 0) :: First17Slot1Tail2
theorem First17Slot1Horner1 : horner PinnedGamma First17Slot1Tail1 = (word 484446076 1712629398 530916733 750140729 1859651722 1127255532 1005496195 1599980576) := by
  rw [First17Slot1Tail1]
  exact horner_step _ _ _ _ _ First17Slot1Horner2 First17Slot1Cell1
def First17Slot1Tail0 : List WideExact := (word 1666457350 0 0 0 0 0 0 0) :: First17Slot1Tail1
theorem First17Slot1Horner0 : horner PinnedGamma First17Slot1Tail0 = (word 1700071463 947815423 666701632 552488740 1525834888 1298545472 1211331745 1069903605) := by
  rw [First17Slot1Tail0]
  exact horner_step _ _ _ _ _ First17Slot1Horner1 First17Slot1Cell0
theorem First17Slot1Spine : List.ofFn First17Slot1 = First17Slot1Tail0 := by rfl
attribute [local irreducible] PinnedGamma word
theorem First17Slot1Actual : TwoFoldExtraction.batchedWord
    (LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
      (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2) PinnedGamma
    (AspisR1.childIndex (⟨58591,by omega⟩ : Fin 262144) 1) = (word 1700071463 947815423 666701632 552488740 1525834888 1298545472 1211331745 1069903605) := by
  rw [first_batched_horner,First17Word1,First17Slot1Spine,First17Slot1Horner0]
#print axioms First17Slot1Actual
end AspisRefine.PinnedArithmetic
