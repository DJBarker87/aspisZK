import AspisPinnedFirst15Inputs
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft OraclePortStoredDecisionDraftC4
open AspisRefine.Pinned AspisRefine.PinnedCertificates
attribute [local irreducible] proofBytes words
theorem First15Slot1Cell28 : (word 1817204240 1666064398 2019784259 1934060097 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 0 0 0 0 0 0 0 0) = (word 1817204240 1666064398 2019784259 1934060097 0 0 0 0) := by
  exact horner_zero_cell _ _
theorem First15Slot1Cell27 : (word 1002025398 1567173376 1581755733 440585814 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1817204240 1666064398 2019784259 1934060097 0 0 0 0) = (word 493955226 875234183 2013614992 526190227 2064509627 1941332482 1785559057 907932623) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-847116767784056569) 493955226 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15441103499564638175) 875234183 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2586799717324751434) 2013614992 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8798915035488647515) 526190227 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11770529584924740) 2064509627 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11500811985839207134) 1941332482 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1699999242023485302) 1785559057 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9152142884967289056) 907932623 2147483647).mpr (by norm_num)
theorem First15Slot1Cell26 : (word 407917043 565740084 1630365603 619216904 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 493955226 875234183 2013614992 526190227 2064509627 1941332482 1785559057 907932623) = (word 1772958174 1316232816 1421830385 544147825 2098116878 764086358 1217328289 421752094) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1630231844826755947) 1772958174 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (26728260484732577746) 1316232816 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3866766939622498522) 1421830385 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15374776997917142269) 544147825 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3085101990362857786) 2098116878 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19175803410294161693) 764086358 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6572260906282269614) 1217328289 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12940008956356141551) 421752094 2147483647).mpr (by norm_num)
theorem First15Slot1Cell25 : (word 180079908 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1772958174 1316232816 1421830385 544147825 2098116878 764086358 1217328289 421752094) = (word 1217049598 1670045741 735290439 1505415690 185623675 1184281834 2051844654 1869227021) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (4581189924348453904) 1217049598 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21118934867993678188) 1670045741 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6852914865021829312) 735290439 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13003530417763986942) 1505415690 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5790360722103429038) 185623675 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16410384342177278381) 1184281834 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6830028218284270905) 2051844654 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9892267842057361834) 1869227021 2147483647).mpr (by norm_num)
theorem First15Slot1Cell24 : (word 1157155246 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1217049598 1670045741 735290439 1505415690 185623675 1184281834 2051844654 1869227021) = (word 831484372 694022879 650108120 449230513 1097392735 1437545546 5411379 548086309) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-9431157399746258634) 831484372 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (26320227516607200230) 694022879 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2250420678661107657) 650108120 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14515812826404202743) 449230513 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4210307687184536718) 1097392735 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21375597511193162472) 1437545546 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-253252853859480971) 5411379 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12458011979252212315) 548086309 2147483647).mpr (by norm_num)
theorem First15Slot1Cell23 : (word 1350024231 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 831484372 694022879 650108120 449230513 1097392735 1437545546 5411379 548086309) = (word 2081833909 476547026 209563734 1348122980 1204812860 1339489515 1145101312 628854283) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-3523178947839789853) 2081833909 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9652997353757137898) 476547026 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (359635601206694653) 209563734 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8298788473851365655) 1348122980 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1060329077522689128) 1204812860 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8478874423108105775) 1339489515 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (949535416361812260) 1145101312 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6938564817077016105) 628854283 2147483647).mpr (by norm_num)
theorem First15Slot1Cell22 : (word 1321040944 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 2081833909 476547026 209563734 1348122980 1204812860 1339489515 1145101312 628854283) = (word 1822725405 1966367680 1394915800 372900243 124773546 1530706903 1093135681 1237066456) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-3022390348643568349) 1822725405 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17200260239569268896) 1966367680 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2621263541442938685) 1394915800 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11855425780658742194) 372900243 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2579689354131020048) 124773546 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14272939618932712936) 1530706903 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1426046816215056693) 1093135681 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9526130817438640083) 1237066456 2147483647).mpr (by norm_num)
theorem First15Slot1Cell21 : (word 434273455 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1822725405 1966367680 1394915800 372900243 124773546 1530706903 1093135681 1237066456) = (word 2133298877 87585450 1205017577 757170529 576935405 456158058 1128536699 1107689395) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-3154716787422581977) 2133298877 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20545270389340210564) 87585450 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-246809839078159259) 1205017577 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12969362698061521933) 757170529 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1374966182254407976) 576935405 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18466429060325346462) 456158058 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1977398729923221285) 1128536699 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10470532924123407169) 1107689395 2147483647).mpr (by norm_num)
theorem First15Slot1Cell20 : (word 885650325 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 2133298877 87585450 1205017577 757170529 576935405 456158058 1128536699 1107689395) = (word 1519681637 1386045129 66629594 353457592 1370413815 972383923 333796564 1138949962) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (75462647742221988) 1519681637 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17973513323680882814) 1386045129 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4236948275256581077) 66629594 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8969629552776857754) 353457592 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3454315816521987865) 1370413815 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13898541173258212242) 972383923 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3944881437150757707) 333796564 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8232048532331611708) 1138949962 2147483647).mpr (by norm_num)
theorem First15Slot1Cell19 : (word 1368470493 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1519681637 1386045129 66629594 353457592 1370413815 972383923 333796564 1138949962) = (word 1050205222 1151245584 911268024 1487059937 942217586 1629769814 1629573278 546873950) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-5401682860266086390) 1050205222 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12124543187924061561) 1151245584 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (785569544268876299) 911268024 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10034132301465644939) 1487059937 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1657553146975962865) 942217586 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12051070909480979979) 1629769814 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (912666487734169075) 1629573278 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7232339362281407923) 546873950 2147483647).mpr (by norm_num)
theorem First15Slot1Cell18 : (word 2082292092 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1050205222 1151245584 911268024 1487059937 942217586 1629769814 1629573278 546873950) = (word 1231204670 1646645308 111573363 525874676 1423347191 1775133135 936058993 1991896540) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-2933135867246813105) 1231204670 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22169565874040705744) 1646645308 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (795354355138241614) 111573363 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13706873670291883003) 525874676 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (712979686217254777) 1423347191 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16992793502098739835) 1775133135 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1634102277389164983) 936058993 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11473037654317668335) 1991896540 2147483647).mpr (by norm_num)
theorem First15Slot1Cell17 : (word 1256589991 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1231204670 1646645308 111573363 525874676 1423347191 1775133135 936058993 1991896540) = (word 934779852 1575869321 748120265 884313535 329584568 1765457599 310820465 1478905859) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-10652334485294481572) 934779852 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18978613882021130746) 1575869321 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1938451000404414818) 748120265 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14047587861953212485) 884313535 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-5039997098153974518) 329584568 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17643353654105156965) 1765457599 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-139564098619283441) 310820465 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10776709784842874650) 1478905859 2147483647).mpr (by norm_num)
theorem First15Slot1Cell16 : (word 704998022 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 934779852 1575869321 748120265 884313535 329584568 1765457599 310820465 1478905859) = (word 131101277 361134794 127120786 1159231107 1175735676 576380810 1309167198 1502301743) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-10762744503802898284) 131101277 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15351211107044921457) 361134794 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3810543542009905178) 127120786 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11437676988037521731) 1159231107 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-6682176596628208150) 1175735676 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14102206907035986585) 576380810 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1786409924287429864) 1309167198 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10058682879994237083) 1502301743 2147483647).mpr (by norm_num)
theorem First15Slot1Cell15 : (word 1423072500 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 131101277 361134794 127120786 1159231107 1175735676 576380810 1309167198 1502301743) = (word 593660923 2477281 710266179 1504583136 1172119813 849356153 1356929977 1312544986) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-8042356180458476375) 593660923 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16880513288505297425) 2477281 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-551863033397836218) 710266179 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9092898907721903900) 1504583136 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3039231659083289803) 1172119813 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12223399934432094850) 849356153 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (304528345883561444) 1356929977 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8116878935124472851) 1312544986 2147483647).mpr (by norm_num)
theorem First15Slot1Cell14 : (word 602055596 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 593660923 2477281 710266179 1504583136 1172119813 849356153 1356929977 1312544986) = (word 1920917693 37573732 528556019 1521403704 683466890 323495808 2040223553 1757362734) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-6259386395635581370) 1920917693 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19656240942155519587) 37573732 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (967779693780837105) 528556019 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10345446378671044064) 1521403704 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-973969642382599936) 683466890 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13600907000061355463) 323495808 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1434283185747535191) 2040223553 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9904309128499093714) 1757362734 2147483647).mpr (by norm_num)
theorem First15Slot1Cell13 : (word 1330173830 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1920917693 37573732 528556019 1521403704 683466890 323495808 2040223553 1757362734) = (word 1892749425 456965551 1558774021 330010231 439370329 414157485 994918477 1142485016) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-5144780238988972752) 1892749425 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (23588726212575675044) 456965551 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2630329996373615265) 1558774021 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11206548338803490247) 330010231 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1332267710082837888) 439370329 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17739599330031967093) 414157485 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2230345176392774159) 994918477 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10171431912905150776) 1142485016 2147483647).mpr (by norm_num)
theorem First15Slot1Cell12 : (word 1607900421 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1892749425 456965551 1558774021 330010231 439370329 414157485 994918477 1142485016) = (word 839697763 981530933 1921089441 1232446573 1401891497 435546776 890630296 155978055) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1154048721223467774) 839697763 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17623566631623589949) 981530933 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3952346351740543871) 1921089441 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8585756058501786913) 1232446573 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2848499877892021137) 1401891497 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13868764995548244484) 435546776 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4592800315834376572) 890630296 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7808570245128441533) 155978055 2147483647).mpr (by norm_num)
theorem First15Slot1Cell11 : (word 645681041 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 839697763 981530933 1921089441 1232446573 1401891497 435546776 890630296 155978055) = (word 863748432 1475311111 539652884 1113447976 485225147 2008429149 1064395874 1122767174) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (2751196390433444923) 863748432 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19382243956044092836) 1475311111 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4915567983800827136) 539652884 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10420301383250291802) 1113447976 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3249874262193353698) 485225147 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12964829853107718716) 2008429149 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5183962459770134425) 1064395874 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9594839754178601325) 1122767174 2147483647).mpr (by norm_num)
theorem First15Slot1Cell10 : (word 1690408105 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 863748432 1475311111 539652884 1113447976 485225147 2008429149 1064395874 1122767174) = (word 250066320 1059953789 1274660013 2104766607 50730102 636224763 128014593 514290829) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-8545844452817005037) 250066320 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18462149143200540369) 1059953789 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3037361125562284958) 1274660013 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12955802783287323795) 2104766607 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4231373336724649030) 50730102 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15916040370663309360) 636224763 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1197713488070337242) 128014593 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10793585938737031704) 514290829 2147483647).mpr (by norm_num)
theorem First15Slot1Cell9 : (word 1324363710 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 250066320 1059953789 1274660013 2104766607 50730102 636224763 128014593 514290829) = (word 866459905 428714447 1240352043 1345768008 203960333 596671860 562421920 510804337) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-8167089961060545764) 866459905 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13772153472949198993) 428714447 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2203644249401451850) 1240352043 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8081173725286406375) 1345768008 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-5243332968227778774) 203960333 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9353062047374834865) 596671860 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1728719606513587386) 562421920 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9100822124953142893) 510804337 2147483647).mpr (by norm_num)
theorem First15Slot1Cell8 : (word 1392789651 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 866459905 428714447 1240352043 1345768008 203960333 596671860 562421920 510804337) = (word 98916779 1491544789 965587535 1042511946 1885129998 1102608659 828009540 1207440145) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-2882385735969280312) 98916779 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13962143355864361986) 1491544789 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (808931477753029766) 965587535 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7394383865984792163) 1042511946 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-505596042509203737) 1885129998 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9772504608885352125) 1102608659 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1010397486307548658) 828009540 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7751244516695485292) 1207440145 2147483647).mpr (by norm_num)
theorem First15Slot1Cell7 : (word 190470914 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 98916779 1491544789 965587535 1042511946 1885129998 1102608659 828009540 1207440145) = (word 1365872323 1067203533 1172509163 1045372450 393377296 1226049591 996534456 1672600898) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-6508207692064151655) 1365872323 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19497662547303137848) 1067203533 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (249168308928552808) 1172509163 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12578790185940906001) 1045372450 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3419333765710067212) 393377296 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14711001045388236080) 1226049591 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1943929847112889581) 996534456 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10687592340422259721) 1672600898 2147483647).mpr (by norm_num)
theorem First15Slot1Cell6 : (word 966548156 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1365872323 1067203533 1172509163 1045372450 393377296 1226049591 996534456 1672600898) = (word 1058213169 1772441458 1518406207 994388143 430558295 231806301 1947206548 1613582968) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-7600048110764252114) 1058213169 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20467683307950025825) 1772441458 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-841529102356941115) 1518406207 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11892616422770018668) 994388143 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3336241318358468621) 430558295 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16732479417663990424) 231806301 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (754689950231666319) 1947206548 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10903941119398652188) 1613582968 2147483647).mpr (by norm_num)
theorem First15Slot1Cell5 : (word 192497396 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1058213169 1772441458 1518406207 994388143 430558295 231806301 1947206548 1613582968) = (word 1278582852 1228959887 1388463618 1695497382 1777786008 1666079079 542683984 1657067025) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-3256363283848398188) 1278582852 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (26077823632550288303) 1228959887 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1215971475010504392) 1388463618 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12505766650147269535) 1695497382 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1275289475595086172) 1777786008 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20025742872781972302) 1666079079 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3334222783487778662) 542683984 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10854398733982872008) 1657067025 2147483647).mpr (by norm_num)
theorem First15Slot1Cell4 : (word 1591567788 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1278582852 1228959887 1388463618 1695497382 1777786008 1666079079 542683984 1657067025) = (word 1903761841 302947905 1912717085 674114860 491578515 587740194 1531592965 300078586) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-9993656210616071052) 1903761841 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (23220243532849667405) 302947905 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (325637281760670810) 1912717085 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15467808568763009351) 674114860 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4095389279424323000) 491578515 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18124029865437772248) 587740194 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1300900742540741723) 1531592965 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14227594645797188113) 300078586 2147483647).mpr (by norm_num)
theorem First15Slot1Cell3 : (word 1249971833 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1903761841 302947905 1912717085 674114860 491578515 587740194 1531592965 300078586) = (word 650842980 1924790857 2137645390 916815770 1399908469 1047328937 2039857174 2057884510) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (6434423875411623562) 650842980 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20357602918400033352) 1924790857 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6057436713260233756) 2137645390 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9584118952966110407) 916815770 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7021153897143114730) 1399908469 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14647538952070754946) 1047328937 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6250910320296352883) 2039857174 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8588265327396751293) 2057884510 2147483647).mpr (by norm_num)
theorem First15Slot1Cell2 : (word 1202190601 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 650842980 1924790857 2137645390 916815770 1399908469 1047328937 2039857174 2057884510) = (word 491770625 459586392 278983679 1622658165 1242715474 234460743 1414119193 812906939) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4628731096005546029) 491770625 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (31914901597718820735) 459586392 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1414383146666764298) 278983679 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16592706277624088461) 1622658165 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2278265597428080050) 1242715474 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (23965977692573602506) 234460743 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4949366557633044934) 1414119193 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14505644060055121122) 812906939 2147483647).mpr (by norm_num)
theorem First15Slot1Cell1 : (word 1996240775 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 491770625 459586392 278983679 1622658165 1242715474 234460743 1414119193 812906939) = (word 408608985 665503500 913518110 1336648105 791143568 48937536 1367389079 461626540) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4419325397972020500) 408608985 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17504779780259567130) 665503500 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1662963197009403311) 913518110 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9232523756648962758) 1336648105 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-31371445346579228) 791143568 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12022032543831100527) 48937536 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1271245502892471678) 1367389079 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8176549155407264869) 461626540 2147483647).mpr (by norm_num)
theorem First15Slot1Cell0 : (word 230241558 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 408608985 665503500 913518110 1336648105 791143568 48937536 1367389079 461626540) = (word 2100480012 249606432 276004070 637907325 1190695202 152459824 1005421698 321405324) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-674192488043825909) 2100480012 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17183006780854375899) 249606432 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2350321865806279252) 276004070 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8127932303363883712) 637907325 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1227603444540763002) 1190695202 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11423241062937221051) 152459824 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2531002028821162659) 1005421698 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7451074403445059624) 321405324 2147483647).mpr (by norm_num)
def First15Slot1Tail29 : List WideExact := []
theorem First15Slot1Horner29 : horner PinnedGamma First15Slot1Tail29 = (word 0 0 0 0 0 0 0 0) := by rfl
def First15Slot1Tail28 : List WideExact := (word 1817204240 1666064398 2019784259 1934060097 0 0 0 0) :: First15Slot1Tail29
theorem First15Slot1Horner28 : horner PinnedGamma First15Slot1Tail28 = (word 1817204240 1666064398 2019784259 1934060097 0 0 0 0) := by
  rw [First15Slot1Tail28]
  exact horner_step _ _ _ _ _ First15Slot1Horner29 First15Slot1Cell28
def First15Slot1Tail27 : List WideExact := (word 1002025398 1567173376 1581755733 440585814 0 0 0 0) :: First15Slot1Tail28
theorem First15Slot1Horner27 : horner PinnedGamma First15Slot1Tail27 = (word 493955226 875234183 2013614992 526190227 2064509627 1941332482 1785559057 907932623) := by
  rw [First15Slot1Tail27]
  exact horner_step _ _ _ _ _ First15Slot1Horner28 First15Slot1Cell27
def First15Slot1Tail26 : List WideExact := (word 407917043 565740084 1630365603 619216904 0 0 0 0) :: First15Slot1Tail27
theorem First15Slot1Horner26 : horner PinnedGamma First15Slot1Tail26 = (word 1772958174 1316232816 1421830385 544147825 2098116878 764086358 1217328289 421752094) := by
  rw [First15Slot1Tail26]
  exact horner_step _ _ _ _ _ First15Slot1Horner27 First15Slot1Cell26
def First15Slot1Tail25 : List WideExact := (word 180079908 0 0 0 0 0 0 0) :: First15Slot1Tail26
theorem First15Slot1Horner25 : horner PinnedGamma First15Slot1Tail25 = (word 1217049598 1670045741 735290439 1505415690 185623675 1184281834 2051844654 1869227021) := by
  rw [First15Slot1Tail25]
  exact horner_step _ _ _ _ _ First15Slot1Horner26 First15Slot1Cell25
def First15Slot1Tail24 : List WideExact := (word 1157155246 0 0 0 0 0 0 0) :: First15Slot1Tail25
theorem First15Slot1Horner24 : horner PinnedGamma First15Slot1Tail24 = (word 831484372 694022879 650108120 449230513 1097392735 1437545546 5411379 548086309) := by
  rw [First15Slot1Tail24]
  exact horner_step _ _ _ _ _ First15Slot1Horner25 First15Slot1Cell24
def First15Slot1Tail23 : List WideExact := (word 1350024231 0 0 0 0 0 0 0) :: First15Slot1Tail24
theorem First15Slot1Horner23 : horner PinnedGamma First15Slot1Tail23 = (word 2081833909 476547026 209563734 1348122980 1204812860 1339489515 1145101312 628854283) := by
  rw [First15Slot1Tail23]
  exact horner_step _ _ _ _ _ First15Slot1Horner24 First15Slot1Cell23
def First15Slot1Tail22 : List WideExact := (word 1321040944 0 0 0 0 0 0 0) :: First15Slot1Tail23
theorem First15Slot1Horner22 : horner PinnedGamma First15Slot1Tail22 = (word 1822725405 1966367680 1394915800 372900243 124773546 1530706903 1093135681 1237066456) := by
  rw [First15Slot1Tail22]
  exact horner_step _ _ _ _ _ First15Slot1Horner23 First15Slot1Cell22
def First15Slot1Tail21 : List WideExact := (word 434273455 0 0 0 0 0 0 0) :: First15Slot1Tail22
theorem First15Slot1Horner21 : horner PinnedGamma First15Slot1Tail21 = (word 2133298877 87585450 1205017577 757170529 576935405 456158058 1128536699 1107689395) := by
  rw [First15Slot1Tail21]
  exact horner_step _ _ _ _ _ First15Slot1Horner22 First15Slot1Cell21
def First15Slot1Tail20 : List WideExact := (word 885650325 0 0 0 0 0 0 0) :: First15Slot1Tail21
theorem First15Slot1Horner20 : horner PinnedGamma First15Slot1Tail20 = (word 1519681637 1386045129 66629594 353457592 1370413815 972383923 333796564 1138949962) := by
  rw [First15Slot1Tail20]
  exact horner_step _ _ _ _ _ First15Slot1Horner21 First15Slot1Cell20
def First15Slot1Tail19 : List WideExact := (word 1368470493 0 0 0 0 0 0 0) :: First15Slot1Tail20
theorem First15Slot1Horner19 : horner PinnedGamma First15Slot1Tail19 = (word 1050205222 1151245584 911268024 1487059937 942217586 1629769814 1629573278 546873950) := by
  rw [First15Slot1Tail19]
  exact horner_step _ _ _ _ _ First15Slot1Horner20 First15Slot1Cell19
def First15Slot1Tail18 : List WideExact := (word 2082292092 0 0 0 0 0 0 0) :: First15Slot1Tail19
theorem First15Slot1Horner18 : horner PinnedGamma First15Slot1Tail18 = (word 1231204670 1646645308 111573363 525874676 1423347191 1775133135 936058993 1991896540) := by
  rw [First15Slot1Tail18]
  exact horner_step _ _ _ _ _ First15Slot1Horner19 First15Slot1Cell18
def First15Slot1Tail17 : List WideExact := (word 1256589991 0 0 0 0 0 0 0) :: First15Slot1Tail18
theorem First15Slot1Horner17 : horner PinnedGamma First15Slot1Tail17 = (word 934779852 1575869321 748120265 884313535 329584568 1765457599 310820465 1478905859) := by
  rw [First15Slot1Tail17]
  exact horner_step _ _ _ _ _ First15Slot1Horner18 First15Slot1Cell17
def First15Slot1Tail16 : List WideExact := (word 704998022 0 0 0 0 0 0 0) :: First15Slot1Tail17
theorem First15Slot1Horner16 : horner PinnedGamma First15Slot1Tail16 = (word 131101277 361134794 127120786 1159231107 1175735676 576380810 1309167198 1502301743) := by
  rw [First15Slot1Tail16]
  exact horner_step _ _ _ _ _ First15Slot1Horner17 First15Slot1Cell16
def First15Slot1Tail15 : List WideExact := (word 1423072500 0 0 0 0 0 0 0) :: First15Slot1Tail16
theorem First15Slot1Horner15 : horner PinnedGamma First15Slot1Tail15 = (word 593660923 2477281 710266179 1504583136 1172119813 849356153 1356929977 1312544986) := by
  rw [First15Slot1Tail15]
  exact horner_step _ _ _ _ _ First15Slot1Horner16 First15Slot1Cell15
def First15Slot1Tail14 : List WideExact := (word 602055596 0 0 0 0 0 0 0) :: First15Slot1Tail15
theorem First15Slot1Horner14 : horner PinnedGamma First15Slot1Tail14 = (word 1920917693 37573732 528556019 1521403704 683466890 323495808 2040223553 1757362734) := by
  rw [First15Slot1Tail14]
  exact horner_step _ _ _ _ _ First15Slot1Horner15 First15Slot1Cell14
def First15Slot1Tail13 : List WideExact := (word 1330173830 0 0 0 0 0 0 0) :: First15Slot1Tail14
theorem First15Slot1Horner13 : horner PinnedGamma First15Slot1Tail13 = (word 1892749425 456965551 1558774021 330010231 439370329 414157485 994918477 1142485016) := by
  rw [First15Slot1Tail13]
  exact horner_step _ _ _ _ _ First15Slot1Horner14 First15Slot1Cell13
def First15Slot1Tail12 : List WideExact := (word 1607900421 0 0 0 0 0 0 0) :: First15Slot1Tail13
theorem First15Slot1Horner12 : horner PinnedGamma First15Slot1Tail12 = (word 839697763 981530933 1921089441 1232446573 1401891497 435546776 890630296 155978055) := by
  rw [First15Slot1Tail12]
  exact horner_step _ _ _ _ _ First15Slot1Horner13 First15Slot1Cell12
def First15Slot1Tail11 : List WideExact := (word 645681041 0 0 0 0 0 0 0) :: First15Slot1Tail12
theorem First15Slot1Horner11 : horner PinnedGamma First15Slot1Tail11 = (word 863748432 1475311111 539652884 1113447976 485225147 2008429149 1064395874 1122767174) := by
  rw [First15Slot1Tail11]
  exact horner_step _ _ _ _ _ First15Slot1Horner12 First15Slot1Cell11
def First15Slot1Tail10 : List WideExact := (word 1690408105 0 0 0 0 0 0 0) :: First15Slot1Tail11
theorem First15Slot1Horner10 : horner PinnedGamma First15Slot1Tail10 = (word 250066320 1059953789 1274660013 2104766607 50730102 636224763 128014593 514290829) := by
  rw [First15Slot1Tail10]
  exact horner_step _ _ _ _ _ First15Slot1Horner11 First15Slot1Cell10
def First15Slot1Tail9 : List WideExact := (word 1324363710 0 0 0 0 0 0 0) :: First15Slot1Tail10
theorem First15Slot1Horner9 : horner PinnedGamma First15Slot1Tail9 = (word 866459905 428714447 1240352043 1345768008 203960333 596671860 562421920 510804337) := by
  rw [First15Slot1Tail9]
  exact horner_step _ _ _ _ _ First15Slot1Horner10 First15Slot1Cell9
def First15Slot1Tail8 : List WideExact := (word 1392789651 0 0 0 0 0 0 0) :: First15Slot1Tail9
theorem First15Slot1Horner8 : horner PinnedGamma First15Slot1Tail8 = (word 98916779 1491544789 965587535 1042511946 1885129998 1102608659 828009540 1207440145) := by
  rw [First15Slot1Tail8]
  exact horner_step _ _ _ _ _ First15Slot1Horner9 First15Slot1Cell8
def First15Slot1Tail7 : List WideExact := (word 190470914 0 0 0 0 0 0 0) :: First15Slot1Tail8
theorem First15Slot1Horner7 : horner PinnedGamma First15Slot1Tail7 = (word 1365872323 1067203533 1172509163 1045372450 393377296 1226049591 996534456 1672600898) := by
  rw [First15Slot1Tail7]
  exact horner_step _ _ _ _ _ First15Slot1Horner8 First15Slot1Cell7
def First15Slot1Tail6 : List WideExact := (word 966548156 0 0 0 0 0 0 0) :: First15Slot1Tail7
theorem First15Slot1Horner6 : horner PinnedGamma First15Slot1Tail6 = (word 1058213169 1772441458 1518406207 994388143 430558295 231806301 1947206548 1613582968) := by
  rw [First15Slot1Tail6]
  exact horner_step _ _ _ _ _ First15Slot1Horner7 First15Slot1Cell6
def First15Slot1Tail5 : List WideExact := (word 192497396 0 0 0 0 0 0 0) :: First15Slot1Tail6
theorem First15Slot1Horner5 : horner PinnedGamma First15Slot1Tail5 = (word 1278582852 1228959887 1388463618 1695497382 1777786008 1666079079 542683984 1657067025) := by
  rw [First15Slot1Tail5]
  exact horner_step _ _ _ _ _ First15Slot1Horner6 First15Slot1Cell5
def First15Slot1Tail4 : List WideExact := (word 1591567788 0 0 0 0 0 0 0) :: First15Slot1Tail5
theorem First15Slot1Horner4 : horner PinnedGamma First15Slot1Tail4 = (word 1903761841 302947905 1912717085 674114860 491578515 587740194 1531592965 300078586) := by
  rw [First15Slot1Tail4]
  exact horner_step _ _ _ _ _ First15Slot1Horner5 First15Slot1Cell4
def First15Slot1Tail3 : List WideExact := (word 1249971833 0 0 0 0 0 0 0) :: First15Slot1Tail4
theorem First15Slot1Horner3 : horner PinnedGamma First15Slot1Tail3 = (word 650842980 1924790857 2137645390 916815770 1399908469 1047328937 2039857174 2057884510) := by
  rw [First15Slot1Tail3]
  exact horner_step _ _ _ _ _ First15Slot1Horner4 First15Slot1Cell3
def First15Slot1Tail2 : List WideExact := (word 1202190601 0 0 0 0 0 0 0) :: First15Slot1Tail3
theorem First15Slot1Horner2 : horner PinnedGamma First15Slot1Tail2 = (word 491770625 459586392 278983679 1622658165 1242715474 234460743 1414119193 812906939) := by
  rw [First15Slot1Tail2]
  exact horner_step _ _ _ _ _ First15Slot1Horner3 First15Slot1Cell2
def First15Slot1Tail1 : List WideExact := (word 1996240775 0 0 0 0 0 0 0) :: First15Slot1Tail2
theorem First15Slot1Horner1 : horner PinnedGamma First15Slot1Tail1 = (word 408608985 665503500 913518110 1336648105 791143568 48937536 1367389079 461626540) := by
  rw [First15Slot1Tail1]
  exact horner_step _ _ _ _ _ First15Slot1Horner2 First15Slot1Cell1
def First15Slot1Tail0 : List WideExact := (word 230241558 0 0 0 0 0 0 0) :: First15Slot1Tail1
theorem First15Slot1Horner0 : horner PinnedGamma First15Slot1Tail0 = (word 2100480012 249606432 276004070 637907325 1190695202 152459824 1005421698 321405324) := by
  rw [First15Slot1Tail0]
  exact horner_step _ _ _ _ _ First15Slot1Horner1 First15Slot1Cell0
theorem First15Slot1Spine : List.ofFn First15Slot1 = First15Slot1Tail0 := by rfl
attribute [local irreducible] PinnedGamma word
theorem First15Slot1Actual : TwoFoldExtraction.batchedWord
    (LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
      (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2) PinnedGamma
    (AspisR1.childIndex (⟨175893,by omega⟩ : Fin 262144) 1) = (word 2100480012 249606432 276004070 637907325 1190695202 152459824 1005421698 321405324) := by
  rw [first_batched_horner,First15Word1,First15Slot1Spine,First15Slot1Horner0]
#print axioms First15Slot1Actual
end AspisRefine.PinnedArithmetic
