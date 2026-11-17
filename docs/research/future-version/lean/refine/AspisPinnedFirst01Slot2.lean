import AspisPinnedFirst01Inputs
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft OraclePortStoredDecisionDraftC4
open AspisRefine.Pinned AspisRefine.PinnedCertificates
attribute [local irreducible] proofBytes words
theorem First01Slot2Cell28 : (word 1681937766 429834551 1343361997 798061941 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 0 0 0 0 0 0 0 0) = (word 1681937766 429834551 1343361997 798061941 0 0 0 0) := by
  exact horner_zero_cell _ _
theorem First01Slot2Cell27 : (word 1202723823 47598070 2058938651 2060128003 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1681937766 429834551 1343361997 798061941 0 0 0 0) = (word 572911396 2140286681 1866421480 1380881172 2095848744 1472248099 1991374202 78034602) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (2365912494301191522) 572911396 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8584147514701129082) 2140286681 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3535691746293627670) 1866421480 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4497804970597793663) 1380881172 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2833070653111398313) 2095848744 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6503752864630622103) 1472248099 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2543859302164512861) 1991374202 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4803786148785799823) 78034602 2147483647).mpr (by norm_num)
theorem First01Slot2Cell26 : (word 1827937363 14599828 1106479874 1802530252 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 572911396 2140286681 1866421480 1380881172 2095848744 1472248099 1991374202 78034602) = (word 674058109 1718182370 1991066790 915563513 972073807 1949859248 648402046 605647365) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (2952070816583226868) 674058109 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (28589109899107469798) 1718182370 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4261153050697659495) 1991066790 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17159932288776649974) 915563513 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3540346729736764959) 972073807 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20644973293813965316) 1949859248 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5901855122875916431) 648402046 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13711986231934708826) 605647365 2147483647).mpr (by norm_num)
theorem First01Slot2Cell25 : (word 1988531071 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 674058109 1718182370 1991066790 915563513 972073807 1949859248 648402046 605647365) = (word 85447089 1171579736 366750224 2057528126 1690736261 883443485 515013351 1720623020) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-2691406998040515967) 85447089 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20469293402540855176) 1171579736 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (117420272278689749) 366750224 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13592333796104997911) 2057528126 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1678005823431145130) 1690736261 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15957365120284254474) 883443485 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2559883366248049199) 515013351 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12021611973715422943) 1720623020 2147483647).mpr (by norm_num)
theorem First01Slot2Cell24 : (word 179745962 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 85447089 1171579736 366750224 2057528126 1690736261 883443485 515013351 1720623020) = (word 1477092298 2144280664 1796194607 1714411342 361384082 570281784 745665465 133938651) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-14475267302430369372) 1477092298 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18515794567834664503) 2144280664 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2389829994413783904) 1796194607 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12185049038457658423) 1714411342 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-7808931155007761510) 361384082 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13742228204717959097) 570281784 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1724911361909969097) 745665465 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11497339148639812548) 133938651 2147483647).mpr (by norm_num)
theorem First01Slot2Cell23 : (word 1043561125 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1477092298 2144280664 1796194607 1714411342 361384082 570281784 745665465 133938651) = (word 1435711541 88909719 1953166934 1245725415 1289556090 1482111611 1477355248 631951895) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-859110452273377019) 1435711541 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19876455698613006663) 88909719 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1858110079343545291) 1953166934 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11861757074424031352) 1245725415 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10035402825384496) 1289556090 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15364073744937446178) 1482111611 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2107135651975695748) 1477355248 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10639966769908371270) 631951895 2147483647).mpr (by norm_num)
theorem First01Slot2Cell22 : (word 875405918 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1435711541 88909719 1953166934 1245725415 1289556090 1482111611 1477355248 631951895) = (word 676765581 1416613072 280109710 2031758758 1897183898 152977957 1778176212 1843658243) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1579216643119226166) 676765581 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (23920793611325691569) 1416613072 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4694499198658524737) 280109710 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12955471301933532320) 2031758758 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4559161166626681024) 1897183898 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16640282318212296940) 152977957 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5327874114287566405) 1778176212 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12063518736377678145) 1843658243 2147483647).mpr (by norm_num)
theorem First01Slot2Cell21 : (word 735305331 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 676765581 1416613072 280109710 2031758758 1897183898 152977957 1778176212 1843658243) = (word 616386406 1004259781 1149107815 947684975 1424398402 282090073 989484918 547662232) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-10012162382012219216) 616386406 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (25443314780257003974) 1004259781 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (897309881086130493) 1149107815 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14026830308707002042) 947684975 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3549796265272448498) 1424398402 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18838500708883415338) 282090073 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1104511285863797027) 989484918 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12000422137217190113) 547662232 2147483647).mpr (by norm_num)
theorem First01Slot2Cell20 : (word 1109767735 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 616386406 1004259781 1149107815 947684975 1424398402 282090073 989484918 547662232) = (word 160625798 1226509288 1128455226 1098487968 1441370740 21391056 463662686 56090697) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (82795989505058687) 160625798 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17259187213725410621) 1226509288 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3453220646864699510) 1128455226 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9474748409869989289) 1098487968 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1479799841928705593) 1441370740 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12192542687393295578) 21391056 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3849536333039686801) 463662686 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8117468491143564060) 56090697 2147483647).mpr (by norm_num)
theorem First01Slot2Cell19 : (word 1946619697 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 160625798 1226509288 1128455226 1098487968 1441370740 21391056 463662686 56090697) = (word 678732111 818765231 1534157640 2039570460 2085819236 814907115 1061410989 1423539892) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (339350136138852098) 678732111 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13256811123805130423) 818765231 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3056863806054010985) 1534157640 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7750776237243550787) 2039570460 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (639313707080645257) 2085819236 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8724085592288011178) 814907115 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3100653522584363206) 1061410989 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6808737781311766739) 1423539892 2147483647).mpr (by norm_num)
theorem First01Slot2Cell18 : (word 2136518758 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 678732111 818765231 1534157640 2039570460 2085819236 814907115 1061410989 1423539892) = (word 2146967624 1883955449 976297177 770484808 1070518506 400848570 1033827937 1849788393) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-7093262614891279917) 2146967624 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (25188908361333664655) 1883955449 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2487311257097974791) 976297177 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14193563034826921347) 770484808 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1905560387505183982) 1070518506 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17267189885872223048) 400848570 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3009185345705699871) 1033827937 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13599017626147664625) 1849788393 2147483647).mpr (by norm_num)
theorem First01Slot2Cell17 : (word 2033519414 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 2146967624 1883955449 976297177 770484808 1070518506 400848570 1033827937 1849788393) = (word 1714602793 669640749 1797329772 975158257 2032404206 664134856 1073902358 905208283) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-5524572141002345126) 1714602793 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21849818067117644960) 669640749 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2082571005616948437) 1797329772 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13002029884510224729) 975158257 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1641018505351386571) 2032404206 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19017857482605978503) 664134856 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2747695296514287221) 1073902358 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10525042720376059051) 905208283 2147483647).mpr (by norm_num)
theorem First01Slot2Cell16 : (word 1650939370 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1714602793 669640749 1797329772 975158257 2032404206 664134856 1073902358 905208283) = (word 1054991498 2062648974 1499039526 1589078511 1209395176 1736500632 1073552037 1747380003) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1682674876532245701) 1054991498 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22775239830089348768) 2062648974 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6584019214902444534) 1499039526 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12755067985818891371) 1589078511 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4335540421011704274) 1209395176 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16494101209568985667) 1736500632 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6546088481402935567) 1073552037 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11183849027902693442) 1747380003 2147483647).mpr (by norm_num)
theorem First01Slot2Cell15 : (word 776922159 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1054991498 2062648974 1499039526 1589078511 1209395176 1736500632 1073552037 1747380003) = (word 2141185010 387969659 913787133 1615878041 1406555028 2115823083 30819520 230763548) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-10196088062725884902) 2141185010 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (26429680303907653132) 387969659 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1444412500231687162) 913787133 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16793452838485470931) 1615878041 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-5471972391972829342) 1406555028 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21220371348699813704) 2115823083 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (814166945312883636) 30819520 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14867258669730034206) 230763548 2147483647).mpr (by norm_num)
theorem First01Slot2Cell14 : (word 2032561972 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 2141185010 387969659 913787133 1615878041 1406555028 2115823083 30819520 230763548) = (word 378471069 1848448416 2095989810 1286712501 1712017122 1426546631 858455949 98712126) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-3960674387660813476) 378471069 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14545001371846353471) 1848448416 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2267930749816251954) 2095989810 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12425248569312868663) 1286712501 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1470095531102283441) 1712017122 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12044139373231119840) 1426546631 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (959380859797516271) 858455949 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11086183121403390108) 98712126 2147483647).mpr (by norm_num)
theorem First01Slot2Cell13 : (word 194087961 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 378471069 1848448416 2095989810 1286712501 1712017122 1426546631 858455949 98712126) = (word 382901894 1548713512 850893883 258962951 185039128 1624168668 1949842847 371810236) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (506136643720596821) 382901894 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22114187330158116280) 1548713512 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2712647798384039585) 850893883 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14050835423537808709) 258962951 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (739532847827699374) 185039128 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15750945580523824574) 1624168668 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4338316010006161093) 1949842847 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12206198422438354467) 371810236 2147483647).mpr (by norm_num)
theorem First01Slot2Cell12 : (word 382117453 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 382901894 1548713512 850893883 258962951 185039128 1624168668 1949842847 371810236) = (word 1211782309 490658527 1733733837 1843246277 1930209331 255712952 1705633857 727712229) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (881050062686656491) 1211782309 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19000871745778190974) 490658527 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-624782295602166226) 1733733837 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11153224631292086104) 1843246277 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (990867882429390342) 1930209331 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15464770639193313481) 255712952 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2116314529887196813) 1705633857 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8183279300703571854) 727712229 2147483647).mpr (by norm_num)
theorem First01Slot2Cell11 : (word 1579399839 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1211782309 490658527 1733733837 1843246277 1930209331 255712952 1705633857 727712229) = (word 735555481 2036303358 1205068506 419844101 213164308 1430463429 579329037 1125642948) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1066930691154554874) 735555481 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (26165719222053824505) 2036303358 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6445325759235954583) 1205068506 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13001314866389740041) 419844101 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4423195849172971186) 213164308 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17234455123655719043) 1430463429 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6005219832928810190) 579329037 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12041306863474659627) 1125642948 2147483647).mpr (by norm_num)
theorem First01Slot2Cell10 : (word 161902148 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 735555481 2036303358 1205068506 419844101 213164308 1430463429 579329037 1125642948) = (word 1597882682 726291081 2127794840 1188398849 51605403 1676680278 422571804 606675169) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-5804554090430490722) 1597882682 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16264107926168199820) 726291081 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2395935723882301365) 2127794840 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10974155819821397465) 1188398849 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4602470822449121980) 51605403 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14543629582743201850) 1676680278 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (311638152203312285) 422571804 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9153043026058991769) 606675169 2147483647).mpr (by norm_num)
theorem First01Slot2Cell9 : (word 1314130422 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1597882682 726291081 2127794840 1188398849 51605403 1676680278 422571804 606675169) = (word 1638811307 276028687 1803076620 925096568 1601694871 1075293947 2118805556 390519875) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-2249097812713466941) 1638811307 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18069233061776473491) 276028687 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (802359575187794044) 1803076620 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10940514564809871974) 925096568 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-118216510001912020) 1601694871 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13915682714248990610) 1075293947 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1963489837961640191) 2118805556 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11004332504044298249) 390519875 2147483647).mpr (by norm_num)
theorem First01Slot2Cell8 : (word 1625460005 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1638811307 276028687 1803076620 925096568 1601694871 1075293947 2118805556 390519875) = (word 440833671 2134963220 1669845557 1215702348 1004954484 777965089 201353778 435627504) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (6312247019353366549) 440833671 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (25876402054053367532) 2134963220 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7241497049718973390) 1669845557 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13331532332368128318) 1215702348 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8190336625882074090) 1004954484 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18130637994932363193) 777965089 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7561583690608812437) 201353778 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11235709603467272504) 435627504 2147483647).mpr (by norm_num)
theorem First01Slot2Cell7 : (word 1492743612 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 440833671 2134963220 1669845557 1215702348 1004954484 777965089 201353778 435627504) = (word 1507916593 264778207 134857548 574598867 1707905214 1861881853 1828294556 364396859) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-3483349859123090514) 1507916593 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16567089667543134542) 264778207 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (374154772429093819) 134857548 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10949119995289371025) 574598867 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3037017521303068816) 1707905214 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12684294376854829803) 1861881853 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1727929850318283142) 1828294556 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9824618220874114249) 364396859 2147483647).mpr (by norm_num)
theorem First01Slot2Cell6 : (word 1002274460 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1507916593 264778207 134857548 574598867 1707905214 1861881853 1828294556 364396859) = (word 1006533578 454078649 307211092 2130899772 2078844178 1131323207 1034748603 1317776031) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1630488582172781142) 1006533578 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18535212282931844601) 454078649 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3773017251407906029) 307211092 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12554310731023987978) 2130899772 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5699654259595160158) 2078844178 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14936347576798903628) 1131323207 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3674640143650594623) 1034748603 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8948301751181518989) 1317776031 2147483647).mpr (by norm_num)
theorem First01Slot2Cell5 : (word 515550987 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1006533578 454078649 307211092 2130899772 2078844178 1131323207 1034748603 1317776031) = (word 853324619 1906474976 1041599106 1123167515 247054838 940376084 780082340 338760667) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-9590924631815990892) 853324619 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20830883620266060618) 1906474976 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1222179246444212073) 1041599106 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13454709973485401658) 1123167515 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2031379406506978412) 247054838 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15210088545451692589) 940376084 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (508631378017980814) 780082340 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12096527495557420163) 338760667 2147483647).mpr (by norm_num)
theorem First01Slot2Cell4 : (word 1047301055 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 853324619 1906474976 1041599106 1123167515 247054838 940376084 780082340 338760667) = (word 1579805548 1918104133 1708441202 1243114690 1019578386 1424520492 1072696887 637269644) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-2943131421874970548) 1579805548 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15882760072690804221) 1918104133 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-593320077503461022) 1708441202 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10280477984389413948) 1243114690 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1800240696368758061) 1019578386 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13091654277448509634) 1424520492 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (480153470966193188) 1072696887 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8610722752178755865) 637269644 2147483647).mpr (by norm_num)
theorem First01Slot2Cell3 : (word 2082442151 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1579805548 1918104133 1708441202 1243114690 1019578386 1424520492 1072696887 637269644) = (word 561200092 1634007130 1824189208 1885594972 257849368 141225566 148082509 1146151414) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-1597008623353550432) 561200092 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (23139370713078946356) 1634007130 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2042563290810917405) 1824189208 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14678716582205151086) 1885594972 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (457978446638241319) 257849368 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18511339926686004014) 141225566 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3157875860555268242) 148082509 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12396236823163064967) 1146151414 2147483647).mpr (by norm_num)
theorem First01Slot2Cell2 : (word 2094754142 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 561200092 1634007130 1824189208 1885594972 257849368 141225566 148082509 1146151414) = (word 266406422 238309771 1231652381 535954261 527945571 1906938442 2025151021 823133466) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-8369568644183726395) 266406422 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17765247693419881529) 238309771 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1084084404160010199) 1231652381 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9455738203311895483) 535954261 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-6020110144127417356) 527945571 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12749049815687372739) 1906938442 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-14603780127646131) 2025151021 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10336125774958783958) 823133466 2147483647).mpr (by norm_num)
theorem First01Slot2Cell1 : (word 1296897183 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 266406422 238309771 1231652381 535954261 527945571 1906938442 2025151021 823133466) = (word 435139756 1604134933 996539306 191255629 1139960780 1699715670 1124527949 1016787988) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-470910598909937136) 435139756 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21446866989603094598) 1604134933 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (271002771424044159) 996539306 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11301417738770640174) 191255629 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1573903985935591712) 1139960780 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15511856390703758316) 1699715670 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2990196105683685445) 1124527949 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9800566973763271833) 1016787988 2147483647).mpr (by norm_num)
theorem First01Slot2Cell0 : (word 1380495763 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 435139756 1604134933 996539306 191255629 1139960780 1699715670 1124527949 1016787988) = (word 856995704 128340458 1248417011 1055493769 981103753 656960858 1906677287 1185086691) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-3104284619160290227) 856995704 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18471963949989568310) 128340458 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-377004771755680605) 1248417011 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12273654438559743785) 1055493769 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1665413461071106566) 981103753 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15418351728297669357) 656960858 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2336472719627645705) 1906677287 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9514153291770027228) 1185086691 2147483647).mpr (by norm_num)
def First01Slot2Tail29 : List WideExact := []
theorem First01Slot2Horner29 : horner PinnedGamma First01Slot2Tail29 = (word 0 0 0 0 0 0 0 0) := by rfl
def First01Slot2Tail28 : List WideExact := (word 1681937766 429834551 1343361997 798061941 0 0 0 0) :: First01Slot2Tail29
theorem First01Slot2Horner28 : horner PinnedGamma First01Slot2Tail28 = (word 1681937766 429834551 1343361997 798061941 0 0 0 0) := by
  rw [First01Slot2Tail28]
  exact horner_step _ _ _ _ _ First01Slot2Horner29 First01Slot2Cell28
def First01Slot2Tail27 : List WideExact := (word 1202723823 47598070 2058938651 2060128003 0 0 0 0) :: First01Slot2Tail28
theorem First01Slot2Horner27 : horner PinnedGamma First01Slot2Tail27 = (word 572911396 2140286681 1866421480 1380881172 2095848744 1472248099 1991374202 78034602) := by
  rw [First01Slot2Tail27]
  exact horner_step _ _ _ _ _ First01Slot2Horner28 First01Slot2Cell27
def First01Slot2Tail26 : List WideExact := (word 1827937363 14599828 1106479874 1802530252 0 0 0 0) :: First01Slot2Tail27
theorem First01Slot2Horner26 : horner PinnedGamma First01Slot2Tail26 = (word 674058109 1718182370 1991066790 915563513 972073807 1949859248 648402046 605647365) := by
  rw [First01Slot2Tail26]
  exact horner_step _ _ _ _ _ First01Slot2Horner27 First01Slot2Cell26
def First01Slot2Tail25 : List WideExact := (word 1988531071 0 0 0 0 0 0 0) :: First01Slot2Tail26
theorem First01Slot2Horner25 : horner PinnedGamma First01Slot2Tail25 = (word 85447089 1171579736 366750224 2057528126 1690736261 883443485 515013351 1720623020) := by
  rw [First01Slot2Tail25]
  exact horner_step _ _ _ _ _ First01Slot2Horner26 First01Slot2Cell25
def First01Slot2Tail24 : List WideExact := (word 179745962 0 0 0 0 0 0 0) :: First01Slot2Tail25
theorem First01Slot2Horner24 : horner PinnedGamma First01Slot2Tail24 = (word 1477092298 2144280664 1796194607 1714411342 361384082 570281784 745665465 133938651) := by
  rw [First01Slot2Tail24]
  exact horner_step _ _ _ _ _ First01Slot2Horner25 First01Slot2Cell24
def First01Slot2Tail23 : List WideExact := (word 1043561125 0 0 0 0 0 0 0) :: First01Slot2Tail24
theorem First01Slot2Horner23 : horner PinnedGamma First01Slot2Tail23 = (word 1435711541 88909719 1953166934 1245725415 1289556090 1482111611 1477355248 631951895) := by
  rw [First01Slot2Tail23]
  exact horner_step _ _ _ _ _ First01Slot2Horner24 First01Slot2Cell23
def First01Slot2Tail22 : List WideExact := (word 875405918 0 0 0 0 0 0 0) :: First01Slot2Tail23
theorem First01Slot2Horner22 : horner PinnedGamma First01Slot2Tail22 = (word 676765581 1416613072 280109710 2031758758 1897183898 152977957 1778176212 1843658243) := by
  rw [First01Slot2Tail22]
  exact horner_step _ _ _ _ _ First01Slot2Horner23 First01Slot2Cell22
def First01Slot2Tail21 : List WideExact := (word 735305331 0 0 0 0 0 0 0) :: First01Slot2Tail22
theorem First01Slot2Horner21 : horner PinnedGamma First01Slot2Tail21 = (word 616386406 1004259781 1149107815 947684975 1424398402 282090073 989484918 547662232) := by
  rw [First01Slot2Tail21]
  exact horner_step _ _ _ _ _ First01Slot2Horner22 First01Slot2Cell21
def First01Slot2Tail20 : List WideExact := (word 1109767735 0 0 0 0 0 0 0) :: First01Slot2Tail21
theorem First01Slot2Horner20 : horner PinnedGamma First01Slot2Tail20 = (word 160625798 1226509288 1128455226 1098487968 1441370740 21391056 463662686 56090697) := by
  rw [First01Slot2Tail20]
  exact horner_step _ _ _ _ _ First01Slot2Horner21 First01Slot2Cell20
def First01Slot2Tail19 : List WideExact := (word 1946619697 0 0 0 0 0 0 0) :: First01Slot2Tail20
theorem First01Slot2Horner19 : horner PinnedGamma First01Slot2Tail19 = (word 678732111 818765231 1534157640 2039570460 2085819236 814907115 1061410989 1423539892) := by
  rw [First01Slot2Tail19]
  exact horner_step _ _ _ _ _ First01Slot2Horner20 First01Slot2Cell19
def First01Slot2Tail18 : List WideExact := (word 2136518758 0 0 0 0 0 0 0) :: First01Slot2Tail19
theorem First01Slot2Horner18 : horner PinnedGamma First01Slot2Tail18 = (word 2146967624 1883955449 976297177 770484808 1070518506 400848570 1033827937 1849788393) := by
  rw [First01Slot2Tail18]
  exact horner_step _ _ _ _ _ First01Slot2Horner19 First01Slot2Cell18
def First01Slot2Tail17 : List WideExact := (word 2033519414 0 0 0 0 0 0 0) :: First01Slot2Tail18
theorem First01Slot2Horner17 : horner PinnedGamma First01Slot2Tail17 = (word 1714602793 669640749 1797329772 975158257 2032404206 664134856 1073902358 905208283) := by
  rw [First01Slot2Tail17]
  exact horner_step _ _ _ _ _ First01Slot2Horner18 First01Slot2Cell17
def First01Slot2Tail16 : List WideExact := (word 1650939370 0 0 0 0 0 0 0) :: First01Slot2Tail17
theorem First01Slot2Horner16 : horner PinnedGamma First01Slot2Tail16 = (word 1054991498 2062648974 1499039526 1589078511 1209395176 1736500632 1073552037 1747380003) := by
  rw [First01Slot2Tail16]
  exact horner_step _ _ _ _ _ First01Slot2Horner17 First01Slot2Cell16
def First01Slot2Tail15 : List WideExact := (word 776922159 0 0 0 0 0 0 0) :: First01Slot2Tail16
theorem First01Slot2Horner15 : horner PinnedGamma First01Slot2Tail15 = (word 2141185010 387969659 913787133 1615878041 1406555028 2115823083 30819520 230763548) := by
  rw [First01Slot2Tail15]
  exact horner_step _ _ _ _ _ First01Slot2Horner16 First01Slot2Cell15
def First01Slot2Tail14 : List WideExact := (word 2032561972 0 0 0 0 0 0 0) :: First01Slot2Tail15
theorem First01Slot2Horner14 : horner PinnedGamma First01Slot2Tail14 = (word 378471069 1848448416 2095989810 1286712501 1712017122 1426546631 858455949 98712126) := by
  rw [First01Slot2Tail14]
  exact horner_step _ _ _ _ _ First01Slot2Horner15 First01Slot2Cell14
def First01Slot2Tail13 : List WideExact := (word 194087961 0 0 0 0 0 0 0) :: First01Slot2Tail14
theorem First01Slot2Horner13 : horner PinnedGamma First01Slot2Tail13 = (word 382901894 1548713512 850893883 258962951 185039128 1624168668 1949842847 371810236) := by
  rw [First01Slot2Tail13]
  exact horner_step _ _ _ _ _ First01Slot2Horner14 First01Slot2Cell13
def First01Slot2Tail12 : List WideExact := (word 382117453 0 0 0 0 0 0 0) :: First01Slot2Tail13
theorem First01Slot2Horner12 : horner PinnedGamma First01Slot2Tail12 = (word 1211782309 490658527 1733733837 1843246277 1930209331 255712952 1705633857 727712229) := by
  rw [First01Slot2Tail12]
  exact horner_step _ _ _ _ _ First01Slot2Horner13 First01Slot2Cell12
def First01Slot2Tail11 : List WideExact := (word 1579399839 0 0 0 0 0 0 0) :: First01Slot2Tail12
theorem First01Slot2Horner11 : horner PinnedGamma First01Slot2Tail11 = (word 735555481 2036303358 1205068506 419844101 213164308 1430463429 579329037 1125642948) := by
  rw [First01Slot2Tail11]
  exact horner_step _ _ _ _ _ First01Slot2Horner12 First01Slot2Cell11
def First01Slot2Tail10 : List WideExact := (word 161902148 0 0 0 0 0 0 0) :: First01Slot2Tail11
theorem First01Slot2Horner10 : horner PinnedGamma First01Slot2Tail10 = (word 1597882682 726291081 2127794840 1188398849 51605403 1676680278 422571804 606675169) := by
  rw [First01Slot2Tail10]
  exact horner_step _ _ _ _ _ First01Slot2Horner11 First01Slot2Cell10
def First01Slot2Tail9 : List WideExact := (word 1314130422 0 0 0 0 0 0 0) :: First01Slot2Tail10
theorem First01Slot2Horner9 : horner PinnedGamma First01Slot2Tail9 = (word 1638811307 276028687 1803076620 925096568 1601694871 1075293947 2118805556 390519875) := by
  rw [First01Slot2Tail9]
  exact horner_step _ _ _ _ _ First01Slot2Horner10 First01Slot2Cell9
def First01Slot2Tail8 : List WideExact := (word 1625460005 0 0 0 0 0 0 0) :: First01Slot2Tail9
theorem First01Slot2Horner8 : horner PinnedGamma First01Slot2Tail8 = (word 440833671 2134963220 1669845557 1215702348 1004954484 777965089 201353778 435627504) := by
  rw [First01Slot2Tail8]
  exact horner_step _ _ _ _ _ First01Slot2Horner9 First01Slot2Cell8
def First01Slot2Tail7 : List WideExact := (word 1492743612 0 0 0 0 0 0 0) :: First01Slot2Tail8
theorem First01Slot2Horner7 : horner PinnedGamma First01Slot2Tail7 = (word 1507916593 264778207 134857548 574598867 1707905214 1861881853 1828294556 364396859) := by
  rw [First01Slot2Tail7]
  exact horner_step _ _ _ _ _ First01Slot2Horner8 First01Slot2Cell7
def First01Slot2Tail6 : List WideExact := (word 1002274460 0 0 0 0 0 0 0) :: First01Slot2Tail7
theorem First01Slot2Horner6 : horner PinnedGamma First01Slot2Tail6 = (word 1006533578 454078649 307211092 2130899772 2078844178 1131323207 1034748603 1317776031) := by
  rw [First01Slot2Tail6]
  exact horner_step _ _ _ _ _ First01Slot2Horner7 First01Slot2Cell6
def First01Slot2Tail5 : List WideExact := (word 515550987 0 0 0 0 0 0 0) :: First01Slot2Tail6
theorem First01Slot2Horner5 : horner PinnedGamma First01Slot2Tail5 = (word 853324619 1906474976 1041599106 1123167515 247054838 940376084 780082340 338760667) := by
  rw [First01Slot2Tail5]
  exact horner_step _ _ _ _ _ First01Slot2Horner6 First01Slot2Cell5
def First01Slot2Tail4 : List WideExact := (word 1047301055 0 0 0 0 0 0 0) :: First01Slot2Tail5
theorem First01Slot2Horner4 : horner PinnedGamma First01Slot2Tail4 = (word 1579805548 1918104133 1708441202 1243114690 1019578386 1424520492 1072696887 637269644) := by
  rw [First01Slot2Tail4]
  exact horner_step _ _ _ _ _ First01Slot2Horner5 First01Slot2Cell4
def First01Slot2Tail3 : List WideExact := (word 2082442151 0 0 0 0 0 0 0) :: First01Slot2Tail4
theorem First01Slot2Horner3 : horner PinnedGamma First01Slot2Tail3 = (word 561200092 1634007130 1824189208 1885594972 257849368 141225566 148082509 1146151414) := by
  rw [First01Slot2Tail3]
  exact horner_step _ _ _ _ _ First01Slot2Horner4 First01Slot2Cell3
def First01Slot2Tail2 : List WideExact := (word 2094754142 0 0 0 0 0 0 0) :: First01Slot2Tail3
theorem First01Slot2Horner2 : horner PinnedGamma First01Slot2Tail2 = (word 266406422 238309771 1231652381 535954261 527945571 1906938442 2025151021 823133466) := by
  rw [First01Slot2Tail2]
  exact horner_step _ _ _ _ _ First01Slot2Horner3 First01Slot2Cell2
def First01Slot2Tail1 : List WideExact := (word 1296897183 0 0 0 0 0 0 0) :: First01Slot2Tail2
theorem First01Slot2Horner1 : horner PinnedGamma First01Slot2Tail1 = (word 435139756 1604134933 996539306 191255629 1139960780 1699715670 1124527949 1016787988) := by
  rw [First01Slot2Tail1]
  exact horner_step _ _ _ _ _ First01Slot2Horner2 First01Slot2Cell1
def First01Slot2Tail0 : List WideExact := (word 1380495763 0 0 0 0 0 0 0) :: First01Slot2Tail1
theorem First01Slot2Horner0 : horner PinnedGamma First01Slot2Tail0 = (word 856995704 128340458 1248417011 1055493769 981103753 656960858 1906677287 1185086691) := by
  rw [First01Slot2Tail0]
  exact horner_step _ _ _ _ _ First01Slot2Horner1 First01Slot2Cell0
theorem First01Slot2Spine : List.ofFn First01Slot2 = First01Slot2Tail0 := by rfl
attribute [local irreducible] PinnedGamma word
theorem First01Slot2Actual : TwoFoldExtraction.batchedWord
    (LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
      (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2) PinnedGamma
    (AspisR1.childIndex (⟨143612,by omega⟩ : Fin 262144) 2) = (word 856995704 128340458 1248417011 1055493769 981103753 656960858 1906677287 1185086691) := by
  rw [first_batched_horner,First01Word2,First01Slot2Spine,First01Slot2Horner0]
#print axioms First01Slot2Actual
end AspisRefine.PinnedArithmetic
