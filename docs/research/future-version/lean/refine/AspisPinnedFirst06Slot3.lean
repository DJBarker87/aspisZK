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
theorem First06Slot3Cell28 : (word 6486385 852091410 1672208841 1126595713 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 0 0 0 0 0 0 0 0) = (word 6486385 852091410 1672208841 1126595713 0 0 0 0) := by
  exact horner_zero_cell _ _
theorem First06Slot3Cell27 : (word 1464153472 383626146 2130021383 82582235 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 6486385 852091410 1672208841 1126595713 0 0 0 0) = (word 1349917413 1434636043 735569724 343891480 427693799 780941179 1485249781 1117825169) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-672314239467180192) 1349917413 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9645799917243418419) 1434636043 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (574596081982449421) 735569724 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4395874548734282974) 343891480 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1464175223637955041) 427693799 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5623691628489571327) 780941179 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1291174694567855071) 1485249781 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5544185852864682303) 1117825169 2147483647).mpr (by norm_num)
theorem First06Slot3Cell26 : (word 1432831947 970633057 670654912 883385373 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1349917413 1434636043 735569724 343891480 427693799 780941179 1485249781 1117825169) = (word 669097602 1320459693 965137950 1453630215 971747550 675723863 1997311141 295095602) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-1668824573800131398) 669097602 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18511099416139225082) 1320459693 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (959421982068554675) 965137950 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10513856128567423522) 1453630215 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (270014982608723578) 971747550 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15835351588949576086) 675723863 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2390894029109737918) 1997311141 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8000178657627348220) 295095602 2147483647).mpr (by norm_num)
theorem First06Slot3Cell25 : (word 1368234179 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 669097602 1320459693 965137950 1453630215 971747550 675723863 1997311141 295095602) = (word 1557402220 1875922531 695586084 54952639 400284649 420439963 322476825 821116308) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (460555967332589568) 1557402220 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22529602373956786787) 1875922531 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2450533580727760518) 695586084 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12071984022783649720) 54952639 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2379902106695738162) 400284649 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16185748330642456292) 420439963 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3086362733286698493) 322476825 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9871074814523279637) 821116308 2147483647).mpr (by norm_num)
theorem First06Slot3Cell24 : (word 525877881 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1557402220 1875922531 695586084 54952639 400284649 420439963 322476825 821116308) = (word 884778367 894223334 648970580 15544144 471108287 89099054 116307571 1364237186) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-1712639317361971643) 884778367 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11301692460614117648) 894223334 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (904644978202025395) 648970580 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8014843266974895189) 15544144 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1012898148110983745) 471108287 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11451595988124766058) 89099054 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1645496199882654284) 116307571 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5736458819317833139) 1364237186 2147483647).mpr (by norm_num)
theorem First06Slot3Cell23 : (word 2147413781 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 884778367 894223334 648970580 15544144 471108287 89099054 116307571 1364237186) = (word 866118380 661033567 682641900 162062499 518091867 1603607669 2038580015 530073326) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4492080440520339034) 866118380 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9206945615124842970) 661033567 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (235733732347432131) 682641900 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5339861933324689500) 162062499 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2831217384994998584) 518091867 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8447031276008986642) 1603607669 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1229756937694892121) 2038580015 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4657346808397420143) 530073326 2147483647).mpr (by norm_num)
theorem First06Slot3Cell22 : (word 828612031 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 866118380 661033567 682641900 162062499 518091867 1603607669 2038580015 530073326) = (word 481809349 1389630481 1625676854 405555802 200779213 992579027 844052613 2069865987) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (2026114352859015995) 481809349 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18760394105524549112) 1389630481 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1375714247500550803) 1625676854 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10642913469432977285) 405555802 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3493614594293761503) 200779213 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14966302838937064330) 992579027 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3227032638640211544) 844052613 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7856673807720685467) 2069865987 2147483647).mpr (by norm_num)
theorem First06Slot3Cell21 : (word 520042732 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 481809349 1389630481 1625676854 405555802 200779213 992579027 844052613 2069865987) = (word 135449411 1639151303 1659494749 1797835522 1942308340 126415726 1598756760 225316438) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-8063010120287785667) 135449411 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19881394006313249213) 1639151303 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2242966274434196159) 1659494749 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10492623863604459361) 1797835522 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-5953493033172114764) 1942308340 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16030055626354495000) 126415726 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1236527137150274006) 1598756760 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9995733677687838896) 225316438 2147483647).mpr (by norm_num)
theorem First06Slot3Cell20 : (word 1676957678 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 135449411 1639151303 1659494749 1797835522 1942308340 126415726 1598756760 225316438) = (word 1223764855 1031155182 2053400634 230531262 934720315 2049959332 309140451 773511410) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1124776683400406681) 1223764855 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (24523447132970851184) 1031155182 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4505705355301712366) 2053400634 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12846496707741861721) 230531262 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2040392040072927163) 934720315 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16015025667258076069) 2049959332 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5042068862166306317) 309140451 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11199773228056685597) 773511410 2147483647).mpr (by norm_num)
theorem First06Slot3Cell19 : (word 1520892985 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1223764855 1031155182 2053400634 230531262 934720315 2049959332 309140451 773511410) = (word 2057559445 1847707808 280073217 1216595671 16025906 2015585798 352408595 1269930720) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-750092639005206490) 2057559445 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17299998781700695590) 1847707808 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1471500638957989871) 280073217 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11838229037399939496) 1216595671 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (179228190625696516) 16025906 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14143157044359084344) 2015585798 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3702037949790078021) 352408595 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10530736110058355065) 1269930720 2147483647).mpr (by norm_num)
theorem First06Slot3Cell18 : (word 2119019832 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 2057559445 1847707808 280073217 1216595671 16025906 2015585798 352408595 1269930720) = (word 2031671175 1245657172 1723377885 984653704 119146820 530772641 1837284232 1003187361) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-11243397558096495473) 2031671175 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15280157133965044840) 1245657172 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3799870503738385139) 1723377885 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12846375996292702646) 984653704 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-5644823598967886955) 119146820 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15709576714300141834) 530772641 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3072331824596715886) 1837284232 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10584649315962255277) 1003187361 2147483647).mpr (by norm_num)
theorem First06Slot3Cell17 : (word 209374642 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 2031671175 1245657172 1723377885 984653704 119146820 530772641 1837284232 1003187361) = (word 702476531 307263903 1176043526 989371478 46436277 1787989234 163086971 1844147306) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1134138736622462619) 702476531 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (24549294670624014011) 307263903 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3364888206355204104) 1176043526 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12024640081692747632) 989371478 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2934495386734278577) 46436277 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19109489124888639157) 1787989234 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4306720066288708688) 163086971 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10476000066037808972) 1844147306 2147483647).mpr (by norm_num)
theorem First06Slot3Cell16 : (word 1507211762 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 702476531 307263903 1176043526 989371478 46436277 1787989234 163086971 1844147306) = (word 314439305 1189045656 424107547 404189757 1179864378 1171236348 1266368107 1564079035) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-11932449320387797653) 314439305 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14855895031189465585) 1189045656 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3892381957361735771) 424107547 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9390372872594445691) 404189757 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-6944226765425278941) 1179864378 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12083254692389254587) 1171236348 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1674046572680048794) 1266368107 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10066266488774644646) 1564079035 2147483647).mpr (by norm_num)
theorem First06Slot3Cell15 : (word 1909381850 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 314439305 1189045656 424107547 404189757 1179864378 1171236348 1266368107 1564079035) = (word 1780218262 1264072946 2070364380 2091379648 1362653600 1872607829 1605694598 1769873041) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-6574242616226560192) 1780218262 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17968447654448773389) 1264072946 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1012524583141397414) 2070364380 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11048581185100777381) 2091379648 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3243906598711473828) 1362653600 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14751248106510077524) 1872607829 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1203613475638395998) 1605694598 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8747627932479028236) 1769873041 2147483647).mpr (by norm_num)
theorem First06Slot3Cell14 : (word 1935025884 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1780218262 1264072946 2070364380 2091379648 1362653600 1872607829 1605694598 1769873041) = (word 1769576805 1964605246 1601932189 543402197 1896102772 1576557282 287989929 221254327) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-7729919146405266836) 1769576805 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (32314908595704447720) 1964605246 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1435150577576587244) 1601932189 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18740195857042149154) 543402197 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1705344149045547419) 1896102772 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (24372404788180025553) 1576557282 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2933979984458101288) 287989929 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17383078520727920402) 221254327 2147483647).mpr (by norm_num)
theorem First06Slot3Cell13 : (word 592903509 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1769576805 1964605246 1601932189 543402197 1896102772 1576557282 287989929 221254327) = (word 1159794147 1479981132 384996115 1126918873 2109928809 1104539595 160993889 497031950) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1595045253790536569) 1159794147 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17811399212032138715) 1479981132 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4210463110648393546) 384996115 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13848909036021940237) 1126918873 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2474331431129958082) 2109928809 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15279869978753101364) 1104539595 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4720721833590117218) 160993889 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10716423533420828210) 497031950 2147483647).mpr (by norm_num)
theorem First06Slot3Cell12 : (word 419177404 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1159794147 1479981132 384996115 1126918873 2109928809 1104539595 160993889 497031950) = (word 2091038454 304388162 660962709 4042182 303001319 1901697988 1391999077 983401878) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4495770136176028363) 2091038454 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13695213080827805894) 304388162 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2067505764599265921) 660962709 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11695469977659268558) 4042182 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-757248490063265310) 303001319 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11683075749770976453) 1901697988 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1457831318246241453) 1391999077 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9078350976802616666) 983401878 2147483647).mpr (by norm_num)
theorem First06Slot3Cell11 : (word 1772912881 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 2091038454 304388162 660962709 4042182 303001319 1901697988 1391999077 983401878) = (word 538862856 2084847083 870412298 1494579644 1552936213 620414822 1186241332 125602561) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-168704100713817087) 538862856 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16629231294134776421) 2084847083 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1516835602031946791) 870412298 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10619021355591977576) 1494579644 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3142433487443171294) 1552936213 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15009315370498731462) 620414822 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2577026550632135479) 1186241332 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8153300215788461133) 125602561 2147483647).mpr (by norm_num)
theorem First06Slot3Cell10 : (word 631189841 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 538862856 2084847083 870412298 1494579644 1552936213 620414822 1186241332 125602561) = (word 1425611373 501858194 797182978 1326115845 1030492516 158019591 1231797896 63443519) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-1247932149192183351) 1425611373 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19510200587061129069) 501858194 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2107167176355461438) 797182978 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12480596240912020403) 1326115845 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (276685597303511353) 1030492516 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14646221463521560159) 158019591 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2417507361537282626) 1231797896 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9816447068918646026) 63443519 2147483647).mpr (by norm_num)
theorem First06Slot3Cell9 : (word 1548819859 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1425611373 501858194 797182978 1326115845 1030492516 158019591 1231797896 63443519) = (word 223453640 1899466740 1944319043 574756832 1375239113 2028611014 1533170667 658129899) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (2411035323705733651) 223453640 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16190563980448018336) 1899466740 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4848905424173164717) 1944319043 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8647673120250703385) 574756832 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4764092420981625383) 1375239113 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11418242246869166109) 2028611014 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3573167876073681258) 1533170667 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7317514971923886520) 658129899 2147483647).mpr (by norm_num)
theorem First06Slot3Cell8 : (word 1620905389 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 223453640 1899466740 1944319043 574756832 1375239113 2028611014 1533170667 658129899) = (word 1040391014 440937473 609120555 1289959737 1099871269 761700505 240574118 306045749) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-143918438811585148) 1040391014 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (24809751836189542474) 440937473 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (953262586296081056) 609120555 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15253985952666821223) 1289959737 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (24890006583499133) 1099871269 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18851952873345348114) 761700505 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4351331101374991739) 240574118 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12509395707142686966) 306045749 2147483647).mpr (by norm_num)
theorem First06Slot3Cell7 : (word 1940135028 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1040391014 440937473 609120555 1289959737 1099871269 761700505 240574118 306045749) = (word 1380544641 1840296344 1074680885 1806817707 689525406 1113518753 1092019932 1728204765) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-3075080516074785950) 1380544641 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11252116038485121471) 1840296344 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1846826757002089960) 1074680885 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7958246678699383625) 1806817707 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (329291468775985389) 689525406 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8379930318584935980) 1113518753 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (974594188237209180) 1092019932 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7268980079487687199) 1728204765 2147483647).mpr (by norm_num)
theorem First06Slot3Cell6 : (word 1657569411 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1380544641 1840296344 1074680885 1806817707 689525406 1113518753 1092019932 1728204765) = (word 1190649515 65627342 1647923302 961827487 288125546 1861202291 739576323 322377345) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-10677307297491668093) 1190649515 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (24015093228981970093) 65627342 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1524446373900376012) 1647923302 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14584999067781409755) 961827487 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-5314649094026736434) 288125546 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19511742352830000346) 1861202291 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-298897433358707385) 739576323 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13128554148550351261) 322377345 2147483647).mpr (by norm_num)
theorem First06Slot3Cell5 : (word 1437401096 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1190649515 65627342 1647923302 961827487 288125546 1861202291 739576323 322377345) = (word 1962197176 958768847 671206473 821986074 1725954333 1679142523 346013321 1927595409) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-380938035517752583) 1962197176 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16096418790344079253) 958768847 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1251001221100660306) 671206473 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9737098964112261954) 821986074 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1866385293533413899) 1725954333 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11798456588453059318) 1679142523 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2234737256543353637) 346013321 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9523209591829187642) 1927595409 2147483647).mpr (by norm_num)
theorem First06Slot3Cell4 : (word 767899371 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1962197176 958768847 671206473 821986074 1725954333 1679142523 346013321 1927595409) = (word 1009143430 881750259 1877324139 1434227481 341327958 1627416917 1517524416 1798366851) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-9457812754721662025) 1009143430 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18479484466392059522) 881750259 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (686144954356619013) 1877324139 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13724944318740495055) 1434227481 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3058253408634244382) 341327958 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16515536149978707986) 1627416917 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1213584319432658108) 1517524416 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11607108206417375148) 1798366851 2147483647).mpr (by norm_num)
theorem First06Slot3Cell3 : (word 941230283 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1009143430 881750259 1877324139 1434227481 341327958 1627416917 1517524416 1798366851) = (word 1088517393 1115041201 2011650518 1785500021 1388936262 806475944 1670053943 2073646719) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-7648613487770591242) 1088517393 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (26602738727481924050) 1115041201 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1028995149264925411) 2011650518 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14123873905846806650) 1785500021 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3320249715350485164) 1388936262 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19952152943109162460) 806475944 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1575450269180805343) 1670053943 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13736536195588251829) 2073646719 2147483647).mpr (by norm_num)
theorem First06Slot3Cell2 : (word 860074606 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1088517393 1115041201 2011650518 1785500021 1388936262 806475944 1670053943 2073646719) = (word 642536540 1554284620 1706848247 1005573451 1352783115 1615779318 301549495 1014655676) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-7277266945927779372) 642536540 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (30657285555373171381) 1554284620 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1905509834222533061) 1706848247 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15658290037870886304) 1005573451 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2399991062841078948) 1352783115 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22074299535174107392) 1615779318 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3697777292791447040) 301549495 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14994635095372669024) 1014655676 2147483647).mpr (by norm_num)
theorem First06Slot3Cell1 : (word 729120529 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 642536540 1554284620 1706848247 1005573451 1352783115 1615779318 301549495 1014655676) = (word 820188328 1380886891 451451990 1885324359 1849321589 1939817716 1680807894 458790216) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-5644688807160774198) 820188328 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18972169474527545899) 1380886891 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (29430054800293729) 451451990 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12931641856872344771) 1885324359 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3346793063738585707) 1849321589 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14830148274970737249) 1939817716 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1986600809572037124) 1680807894 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11695815817470464060) 458790216 2147483647).mpr (by norm_num)
theorem First06Slot3Cell0 : (word 1082537594 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 820188328 1380886891 451451990 1885324359 1849321589 1939817716 1680807894 458790216) = (word 1690726344 16529943 147419663 2073819090 2083839777 1059560326 1257606048 2092266418) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4920331229148512728) 1690726344 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (23471826681385377294) 16529943 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (802386477207266703) 147419663 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16074087583607862483) 2073819090 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (182076078131979437) 2083839777 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17933703213524253542) 1059560326 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1149216754586607239) 1257606048 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12895655429929455388) 2092266418 2147483647).mpr (by norm_num)
def First06Slot3Tail29 : List WideExact := []
theorem First06Slot3Horner29 : horner PinnedGamma First06Slot3Tail29 = (word 0 0 0 0 0 0 0 0) := by rfl
def First06Slot3Tail28 : List WideExact := (word 6486385 852091410 1672208841 1126595713 0 0 0 0) :: First06Slot3Tail29
theorem First06Slot3Horner28 : horner PinnedGamma First06Slot3Tail28 = (word 6486385 852091410 1672208841 1126595713 0 0 0 0) := by
  rw [First06Slot3Tail28]
  exact horner_step _ _ _ _ _ First06Slot3Horner29 First06Slot3Cell28
def First06Slot3Tail27 : List WideExact := (word 1464153472 383626146 2130021383 82582235 0 0 0 0) :: First06Slot3Tail28
theorem First06Slot3Horner27 : horner PinnedGamma First06Slot3Tail27 = (word 1349917413 1434636043 735569724 343891480 427693799 780941179 1485249781 1117825169) := by
  rw [First06Slot3Tail27]
  exact horner_step _ _ _ _ _ First06Slot3Horner28 First06Slot3Cell27
def First06Slot3Tail26 : List WideExact := (word 1432831947 970633057 670654912 883385373 0 0 0 0) :: First06Slot3Tail27
theorem First06Slot3Horner26 : horner PinnedGamma First06Slot3Tail26 = (word 669097602 1320459693 965137950 1453630215 971747550 675723863 1997311141 295095602) := by
  rw [First06Slot3Tail26]
  exact horner_step _ _ _ _ _ First06Slot3Horner27 First06Slot3Cell26
def First06Slot3Tail25 : List WideExact := (word 1368234179 0 0 0 0 0 0 0) :: First06Slot3Tail26
theorem First06Slot3Horner25 : horner PinnedGamma First06Slot3Tail25 = (word 1557402220 1875922531 695586084 54952639 400284649 420439963 322476825 821116308) := by
  rw [First06Slot3Tail25]
  exact horner_step _ _ _ _ _ First06Slot3Horner26 First06Slot3Cell25
def First06Slot3Tail24 : List WideExact := (word 525877881 0 0 0 0 0 0 0) :: First06Slot3Tail25
theorem First06Slot3Horner24 : horner PinnedGamma First06Slot3Tail24 = (word 884778367 894223334 648970580 15544144 471108287 89099054 116307571 1364237186) := by
  rw [First06Slot3Tail24]
  exact horner_step _ _ _ _ _ First06Slot3Horner25 First06Slot3Cell24
def First06Slot3Tail23 : List WideExact := (word 2147413781 0 0 0 0 0 0 0) :: First06Slot3Tail24
theorem First06Slot3Horner23 : horner PinnedGamma First06Slot3Tail23 = (word 866118380 661033567 682641900 162062499 518091867 1603607669 2038580015 530073326) := by
  rw [First06Slot3Tail23]
  exact horner_step _ _ _ _ _ First06Slot3Horner24 First06Slot3Cell23
def First06Slot3Tail22 : List WideExact := (word 828612031 0 0 0 0 0 0 0) :: First06Slot3Tail23
theorem First06Slot3Horner22 : horner PinnedGamma First06Slot3Tail22 = (word 481809349 1389630481 1625676854 405555802 200779213 992579027 844052613 2069865987) := by
  rw [First06Slot3Tail22]
  exact horner_step _ _ _ _ _ First06Slot3Horner23 First06Slot3Cell22
def First06Slot3Tail21 : List WideExact := (word 520042732 0 0 0 0 0 0 0) :: First06Slot3Tail22
theorem First06Slot3Horner21 : horner PinnedGamma First06Slot3Tail21 = (word 135449411 1639151303 1659494749 1797835522 1942308340 126415726 1598756760 225316438) := by
  rw [First06Slot3Tail21]
  exact horner_step _ _ _ _ _ First06Slot3Horner22 First06Slot3Cell21
def First06Slot3Tail20 : List WideExact := (word 1676957678 0 0 0 0 0 0 0) :: First06Slot3Tail21
theorem First06Slot3Horner20 : horner PinnedGamma First06Slot3Tail20 = (word 1223764855 1031155182 2053400634 230531262 934720315 2049959332 309140451 773511410) := by
  rw [First06Slot3Tail20]
  exact horner_step _ _ _ _ _ First06Slot3Horner21 First06Slot3Cell20
def First06Slot3Tail19 : List WideExact := (word 1520892985 0 0 0 0 0 0 0) :: First06Slot3Tail20
theorem First06Slot3Horner19 : horner PinnedGamma First06Slot3Tail19 = (word 2057559445 1847707808 280073217 1216595671 16025906 2015585798 352408595 1269930720) := by
  rw [First06Slot3Tail19]
  exact horner_step _ _ _ _ _ First06Slot3Horner20 First06Slot3Cell19
def First06Slot3Tail18 : List WideExact := (word 2119019832 0 0 0 0 0 0 0) :: First06Slot3Tail19
theorem First06Slot3Horner18 : horner PinnedGamma First06Slot3Tail18 = (word 2031671175 1245657172 1723377885 984653704 119146820 530772641 1837284232 1003187361) := by
  rw [First06Slot3Tail18]
  exact horner_step _ _ _ _ _ First06Slot3Horner19 First06Slot3Cell18
def First06Slot3Tail17 : List WideExact := (word 209374642 0 0 0 0 0 0 0) :: First06Slot3Tail18
theorem First06Slot3Horner17 : horner PinnedGamma First06Slot3Tail17 = (word 702476531 307263903 1176043526 989371478 46436277 1787989234 163086971 1844147306) := by
  rw [First06Slot3Tail17]
  exact horner_step _ _ _ _ _ First06Slot3Horner18 First06Slot3Cell17
def First06Slot3Tail16 : List WideExact := (word 1507211762 0 0 0 0 0 0 0) :: First06Slot3Tail17
theorem First06Slot3Horner16 : horner PinnedGamma First06Slot3Tail16 = (word 314439305 1189045656 424107547 404189757 1179864378 1171236348 1266368107 1564079035) := by
  rw [First06Slot3Tail16]
  exact horner_step _ _ _ _ _ First06Slot3Horner17 First06Slot3Cell16
def First06Slot3Tail15 : List WideExact := (word 1909381850 0 0 0 0 0 0 0) :: First06Slot3Tail16
theorem First06Slot3Horner15 : horner PinnedGamma First06Slot3Tail15 = (word 1780218262 1264072946 2070364380 2091379648 1362653600 1872607829 1605694598 1769873041) := by
  rw [First06Slot3Tail15]
  exact horner_step _ _ _ _ _ First06Slot3Horner16 First06Slot3Cell15
def First06Slot3Tail14 : List WideExact := (word 1935025884 0 0 0 0 0 0 0) :: First06Slot3Tail15
theorem First06Slot3Horner14 : horner PinnedGamma First06Slot3Tail14 = (word 1769576805 1964605246 1601932189 543402197 1896102772 1576557282 287989929 221254327) := by
  rw [First06Slot3Tail14]
  exact horner_step _ _ _ _ _ First06Slot3Horner15 First06Slot3Cell14
def First06Slot3Tail13 : List WideExact := (word 592903509 0 0 0 0 0 0 0) :: First06Slot3Tail14
theorem First06Slot3Horner13 : horner PinnedGamma First06Slot3Tail13 = (word 1159794147 1479981132 384996115 1126918873 2109928809 1104539595 160993889 497031950) := by
  rw [First06Slot3Tail13]
  exact horner_step _ _ _ _ _ First06Slot3Horner14 First06Slot3Cell13
def First06Slot3Tail12 : List WideExact := (word 419177404 0 0 0 0 0 0 0) :: First06Slot3Tail13
theorem First06Slot3Horner12 : horner PinnedGamma First06Slot3Tail12 = (word 2091038454 304388162 660962709 4042182 303001319 1901697988 1391999077 983401878) := by
  rw [First06Slot3Tail12]
  exact horner_step _ _ _ _ _ First06Slot3Horner13 First06Slot3Cell12
def First06Slot3Tail11 : List WideExact := (word 1772912881 0 0 0 0 0 0 0) :: First06Slot3Tail12
theorem First06Slot3Horner11 : horner PinnedGamma First06Slot3Tail11 = (word 538862856 2084847083 870412298 1494579644 1552936213 620414822 1186241332 125602561) := by
  rw [First06Slot3Tail11]
  exact horner_step _ _ _ _ _ First06Slot3Horner12 First06Slot3Cell11
def First06Slot3Tail10 : List WideExact := (word 631189841 0 0 0 0 0 0 0) :: First06Slot3Tail11
theorem First06Slot3Horner10 : horner PinnedGamma First06Slot3Tail10 = (word 1425611373 501858194 797182978 1326115845 1030492516 158019591 1231797896 63443519) := by
  rw [First06Slot3Tail10]
  exact horner_step _ _ _ _ _ First06Slot3Horner11 First06Slot3Cell10
def First06Slot3Tail9 : List WideExact := (word 1548819859 0 0 0 0 0 0 0) :: First06Slot3Tail10
theorem First06Slot3Horner9 : horner PinnedGamma First06Slot3Tail9 = (word 223453640 1899466740 1944319043 574756832 1375239113 2028611014 1533170667 658129899) := by
  rw [First06Slot3Tail9]
  exact horner_step _ _ _ _ _ First06Slot3Horner10 First06Slot3Cell9
def First06Slot3Tail8 : List WideExact := (word 1620905389 0 0 0 0 0 0 0) :: First06Slot3Tail9
theorem First06Slot3Horner8 : horner PinnedGamma First06Slot3Tail8 = (word 1040391014 440937473 609120555 1289959737 1099871269 761700505 240574118 306045749) := by
  rw [First06Slot3Tail8]
  exact horner_step _ _ _ _ _ First06Slot3Horner9 First06Slot3Cell8
def First06Slot3Tail7 : List WideExact := (word 1940135028 0 0 0 0 0 0 0) :: First06Slot3Tail8
theorem First06Slot3Horner7 : horner PinnedGamma First06Slot3Tail7 = (word 1380544641 1840296344 1074680885 1806817707 689525406 1113518753 1092019932 1728204765) := by
  rw [First06Slot3Tail7]
  exact horner_step _ _ _ _ _ First06Slot3Horner8 First06Slot3Cell7
def First06Slot3Tail6 : List WideExact := (word 1657569411 0 0 0 0 0 0 0) :: First06Slot3Tail7
theorem First06Slot3Horner6 : horner PinnedGamma First06Slot3Tail6 = (word 1190649515 65627342 1647923302 961827487 288125546 1861202291 739576323 322377345) := by
  rw [First06Slot3Tail6]
  exact horner_step _ _ _ _ _ First06Slot3Horner7 First06Slot3Cell6
def First06Slot3Tail5 : List WideExact := (word 1437401096 0 0 0 0 0 0 0) :: First06Slot3Tail6
theorem First06Slot3Horner5 : horner PinnedGamma First06Slot3Tail5 = (word 1962197176 958768847 671206473 821986074 1725954333 1679142523 346013321 1927595409) := by
  rw [First06Slot3Tail5]
  exact horner_step _ _ _ _ _ First06Slot3Horner6 First06Slot3Cell5
def First06Slot3Tail4 : List WideExact := (word 767899371 0 0 0 0 0 0 0) :: First06Slot3Tail5
theorem First06Slot3Horner4 : horner PinnedGamma First06Slot3Tail4 = (word 1009143430 881750259 1877324139 1434227481 341327958 1627416917 1517524416 1798366851) := by
  rw [First06Slot3Tail4]
  exact horner_step _ _ _ _ _ First06Slot3Horner5 First06Slot3Cell4
def First06Slot3Tail3 : List WideExact := (word 941230283 0 0 0 0 0 0 0) :: First06Slot3Tail4
theorem First06Slot3Horner3 : horner PinnedGamma First06Slot3Tail3 = (word 1088517393 1115041201 2011650518 1785500021 1388936262 806475944 1670053943 2073646719) := by
  rw [First06Slot3Tail3]
  exact horner_step _ _ _ _ _ First06Slot3Horner4 First06Slot3Cell3
def First06Slot3Tail2 : List WideExact := (word 860074606 0 0 0 0 0 0 0) :: First06Slot3Tail3
theorem First06Slot3Horner2 : horner PinnedGamma First06Slot3Tail2 = (word 642536540 1554284620 1706848247 1005573451 1352783115 1615779318 301549495 1014655676) := by
  rw [First06Slot3Tail2]
  exact horner_step _ _ _ _ _ First06Slot3Horner3 First06Slot3Cell2
def First06Slot3Tail1 : List WideExact := (word 729120529 0 0 0 0 0 0 0) :: First06Slot3Tail2
theorem First06Slot3Horner1 : horner PinnedGamma First06Slot3Tail1 = (word 820188328 1380886891 451451990 1885324359 1849321589 1939817716 1680807894 458790216) := by
  rw [First06Slot3Tail1]
  exact horner_step _ _ _ _ _ First06Slot3Horner2 First06Slot3Cell1
def First06Slot3Tail0 : List WideExact := (word 1082537594 0 0 0 0 0 0 0) :: First06Slot3Tail1
theorem First06Slot3Horner0 : horner PinnedGamma First06Slot3Tail0 = (word 1690726344 16529943 147419663 2073819090 2083839777 1059560326 1257606048 2092266418) := by
  rw [First06Slot3Tail0]
  exact horner_step _ _ _ _ _ First06Slot3Horner1 First06Slot3Cell0
theorem First06Slot3Spine : List.ofFn First06Slot3 = First06Slot3Tail0 := by rfl
attribute [local irreducible] PinnedGamma word
theorem First06Slot3Actual : TwoFoldExtraction.batchedWord
    (LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
      (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2) PinnedGamma
    (AspisR1.childIndex (⟨190760,by omega⟩ : Fin 262144) 3) = (word 1690726344 16529943 147419663 2073819090 2083839777 1059560326 1257606048 2092266418) := by
  rw [first_batched_horner,First06Word3,First06Slot3Spine,First06Slot3Horner0]
#print axioms First06Slot3Actual
end AspisRefine.PinnedArithmetic
