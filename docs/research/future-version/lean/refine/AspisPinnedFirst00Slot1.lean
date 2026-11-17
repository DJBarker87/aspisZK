import AspisPinnedFirst00Inputs
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft OraclePortStoredDecisionDraftC4
open AspisRefine.Pinned AspisRefine.PinnedCertificates
attribute [local irreducible] proofBytes words
theorem First00Slot1Cell28 : (word 516960859 1400415265 1780496250 1586822822 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 0 0 0 0 0 0 0 0) = (word 516960859 1400415265 1780496250 1586822822 0 0 0 0) := by
  exact horner_zero_cell _ _
theorem First00Slot1Cell27 : (word 1248104187 290495046 100936191 370867146 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 516960859 1400415265 1780496250 1586822822 0 0 0 0) = (word 63182937 1187541108 195713082 1359021163 1361067712 727505366 249962616 1987490336) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-1777477886063028790) 63182937 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12306102858615902655) 1187541108 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (665025284230417992) 195713082 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6490185384958196217) 1359021163 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1914634587954967864) 1361067712 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8186090341764902462) 727505366 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (921007022929214068) 249962616 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7287160976950185350) 1987490336 2147483647).mpr (by norm_num)
theorem First00Slot1Cell26 : (word 926961603 1830739901 636834609 117369970 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 63182937 1187541108 195713082 1359021163 1361067712 727505366 249962616 1987490336) = (word 2075435395 30831990 1751004832 2060659491 1355170154 606980223 1565795155 1087651973) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-14634540249760052437) 2075435395 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14884889636973507821) 30831990 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3213009866330471032) 1751004832 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10082236833380208939) 2060659491 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-8786590766691074836) 1355170154 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11969115437770742358) 606980223 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2002617424412043468) 1565795155 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9384239219747928272) 1087651973 2147483647).mpr (by norm_num)
theorem First00Slot1Cell25 : (word 981259814 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 2075435395 30831990 1751004832 2060659491 1355170154 606980223 1565795155 1087651973) = (word 917516799 1703112934 687845175 1041923912 1959289428 1503274757 1801234065 791596672) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-1428451978709175037) 917516799 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (26454567793855589987) 1703112934 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5663257663825236360) 687845175 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13309999144298693598) 1041923912 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3899077910393242861) 1959289428 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18245427226439882808) 1503274757 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4773248647433334235) 1801234065 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12994857881651169716) 791596672 2147483647).mpr (by norm_num)
theorem First00Slot1Cell24 : (word 2053012260 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 917516799 1703112934 687845175 1041923912 1959289428 1503274757 1801234065 791596672) = (word 393158872 1584055289 1928634435 258856693 742950640 1446239582 883129660 1795561214) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-2170920671097359733) 393158872 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (24030770189688496031) 1584055289 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2203945544526112428) 1928634435 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15538793335356658310) 258856693 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1151687328781126628) 742950640 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18975747461521674700) 1446239582 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3335420098303223659) 883129660 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11762554046425865681) 1795561214 2147483647).mpr (by norm_num)
theorem First00Slot1Cell23 : (word 843670006 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 393158872 1584055289 1928634435 258856693 742950640 1446239582 883129660 1795561214) = (word 1134325085 570545926 223857416 931411799 1086011022 957647367 691525824 1907993437) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-5801638997807362757) 1134325085 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21625502870977078896) 570545926 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1130799817384354837) 223857416 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12350526727283831318) 931411799 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4490282019382848007) 1086011022 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17215180740191539883) 957647367 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2698357117040123327) 691525824 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11163672781397098717) 1907993437 2147483647).mpr (by norm_num)
theorem First00Slot1Cell22 : (word 642759746 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1134325085 570545926 223857416 931411799 1086011022 957647367 691525824 1907993437) = (word 486724147 213094595 481965870 2060649775 1550339524 1190593602 1215006443 2075470201) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-10196658678702641076) 486724147 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15903555085000114834) 213094595 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-833693448814070085) 481965870 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10165177135773194159) 2060649775 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4159205470082876301) 1550339524 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13413793452230461465) 1190593602 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-200266474651483772) 1215006443 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8978830415972187158) 2075470201 2147483647).mpr (by norm_num)
theorem First00Slot1Cell21 : (word 855249868 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 486724147 213094595 481965870 2060649775 1550339524 1190593602 1215006443 2075470201) = (word 352618076 1799726916 1025760750 944055385 1491912510 118406656 773570696 308504326) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-13535830357173706148) 352618076 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22545251033529188997) 1799726916 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1338194132123234591) 1025760750 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12994435538342256586) 944055385 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-5411210763729781174) 1491912510 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16164705148820888220) 118406656 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-617291751195025488) 773570696 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12630901940357657146) 308504326 2147483647).mpr (by norm_num)
theorem First00Slot1Cell20 : (word 1853472516 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 352618076 1799726916 1025760750 944055385 1491912510 118406656 773570696 308504326) = (word 1684871266 2116523397 501087396 1733801187 981513882 44400998 581943109 1353250313) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-220594412650200247) 1684871266 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15916187380284147026) 2116523397 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2692442450817124442) 501087396 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9603050544697306547) 1733801187 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (131292866929218117) 981513882 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11724261898692828475) 44400998 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3218712786365934289) 581943109 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7657312076735478913) 1353250313 2147483647).mpr (by norm_num)
theorem First00Slot1Cell19 : (word 1487008320 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1684871266 2116523397 501087396 1733801187 981513882 44400998 581943109 1353250313) = (word 378968154 1417948842 223393879 51998446 2086945974 318375871 910037983 301103510) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-8915540136250617499) 378968154 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18302777194486898913) 1417948842 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (355513072568411604) 223393879 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11775168894053241722) 51998446 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4167579027976965425) 2086945974 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15661550537982608707) 318375871 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-190011710113566423) 910037983 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9980250601989113725) 301103510 2147483647).mpr (by norm_num)
theorem First00Slot1Cell18 : (word 997771140 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 378968154 1417948842 223393879 51998446 2086945974 318375871 910037983 301103510) = (word 1046117460 1902267699 321750638 1842510312 1483133242 1770517557 834580585 1611156814) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1998054894004958118) 1046117460 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12378675692643976519) 1902267699 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3800049659606764637) 321750638 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8633100338292104158) 1842510312 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2424229438722777489) 1483133242 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10015084130390147147) 1770517557 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4144874669846271310) 834580585 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5288078486920117906) 1611156814 2147483647).mpr (by norm_num)
theorem First00Slot1Cell17 : (word 637499917 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1046117460 1902267699 321750638 1842510312 1483133242 1770517557 834580585 1611156814) = (word 8429327 1632642950 1339880517 879900448 772678812 520525958 214652720 829562906) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-13416149418833340237) 8429327 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21617827570063786043) 1632642950 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2667687749994675194) 1339880517 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15830546620263393935) 879900448 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-6587420236169571271) 772678812 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18344480230797556059) 520525958 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1724329591941140366) 214652720 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13341105960109202872) 829562906 2147483647).mpr (by norm_num)
theorem First00Slot1Cell16 : (word 929455875 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 8429327 1632642950 1339880517 879900448 772678812 520525958 214652720 829562906) = (word 599640945 1502112964 1942848579 1965387130 108738944 535492681 1255570518 1701304702) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-5083625936149602008) 599640945 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13993378462570872221) 1502112964 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-747129412334767936) 1942848579 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8512698592549343472) 1965387130 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4359385936375937452) 108738944 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10525136717513056286) 535492681 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1020126146001767856) 1255570518 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7980881602909849196) 1701304702 2147483647).mpr (by norm_num)
theorem First00Slot1Cell15 : (word 1225512326 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 599640945 1502112964 1942848579 1965387130 108738944 535492681 1255570518 1701304702) = (word 1989164596 321132355 423434121 649983566 100181234 1024603081 732511903 1583936945) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-9050746072275244694) 1989164596 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (25507895252131223570) 321132355 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1512433484747533307) 423434121 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12430221477230144805) 649983566 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-5594749556706133220) 100181234 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18382619981106500817) 1024603081 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (640048256803761568) 732511903 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12834298570336094357) 1583936945 2147483647).mpr (by norm_num)
theorem First00Slot1Cell14 : (word 1541186249 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1989164596 321132355 423434121 649983566 100181234 1024603081 732511903 1583936945) = (word 377118919 751938763 601118898 511695987 1650700285 292403022 2053090743 196631265) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-6679473321389661190) 377118919 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14167547479458263563) 751938763 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-241984280718491766) 601118898 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8658199479434848086) 511695987 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1555659941332561679) 1650700285 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12898573914240439814) 292403022 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (42070989109247753) 2053090743 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7712827149931342852) 196631265 2147483647).mpr (by norm_num)
theorem First00Slot1Cell13 : (word 1592420952 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 377118919 751938763 601118898 511695987 1650700285 292403022 2053090743 196631265) = (word 123563162 1899352898 945651568 186422884 1762069792 1234141846 1466134892 1600713590) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (4912274879489088677) 123563162 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18761325647933118130) 1899352898 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5004326751807446554) 945651568 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9524094989005738629) 186422884 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5577773324529211021) 1762069792 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13032860521510172516) 1234141846 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5477792760576172655) 1466134892 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6728811998528003516) 1600713590 2147483647).mpr (by norm_num)
theorem First00Slot1Cell12 : (word 651230387 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 123563162 1899352898 945651568 186422884 1762069792 1234141846 1466134892 1600713590) = (word 43568542 2006537261 789987845 956927927 951620156 1674343432 1356694842 2142963491) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4655327202532989831) 43568542 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22218094037693122186) 2006537261 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (170617591576523374) 789987845 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13586430761890753054) 956927927 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2765227765447216578) 951620156 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17906615933452569442) 1674343432 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3294931787841118008) 1356694842 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10405158405490470464) 2142963491 2147483647).mpr (by norm_num)
theorem First00Slot1Cell11 : (word 281252566 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 43568542 2006537261 789987845 956927927 951620156 1674343432 1356694842 2142963491) = (word 1079130815 385812712 1324071639 1144729554 1784443383 1913690960 1911907019 663179641) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-12516564044825902048) 1079130815 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (23514817908503229513) 385812712 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4278921696444986350) 1324071639 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14627191634807143737) 1144729554 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-8147454327452100848) 1784443383 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19341852683890358841) 1913690960 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-681240076442803385) 1911907019 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12420645847661367880) 663179641 2147483647).mpr (by norm_num)
theorem First00Slot1Cell10 : (word 306869981 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1079130815 385812712 1324071639 1144729554 1784443383 1913690960 1911907019 663179641) = (word 653762508 1204546003 1543984152 1834067617 1857525504 2122713388 2126468056 946499787) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (431540316294437001) 653762508 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (25174462309027846560) 1204546003 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3785585430753517647) 1543984152 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14834145628842800361) 1834067617 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4126720022358620930) 1857525504 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18165916636439211851) 2122713388 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4792274730100730596) 2126468056 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12507390458420532755) 946499787 2147483647).mpr (by norm_num)
theorem First00Slot1Cell9 : (word 1505883638 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 653762508 1204546003 1543984152 1834067617 1857525504 2122713388 2126468056 946499787) = (word 1779446090 1743360050 717635605 850274296 1590540983 1517736483 83823833 496878345) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-3916110082642684918) 1779446090 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (30493063557623533742) 1743360050 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1630085623757392795) 717635605 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18108218353776821927) 850274296 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (521659346071002597) 1590540983 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22001874345558415828) 1517736483 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3469899221445897966) 83823833 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15655444421813937027) 496878345 2147483647).mpr (by norm_num)
theorem First00Slot1Cell8 : (word 64159246 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1779446090 1743360050 717635605 850274296 1590540983 1517736483 83823833 496878345) = (word 1195050887 1848167861 759369370 1863510559 480749963 1354198648 1942210142 983620550) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-3514048636386027324) 1195050887 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14260846780204147845) 1848167861 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1752916270306285179) 759369370 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12507617471981351544) 1863510559 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-364848949929438741) 480749963 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13309744128780403437) 1354198648 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1569801165543156399) 1942210142 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9638337645194795449) 983620550 2147483647).mpr (by norm_num)
theorem First00Slot1Cell7 : (word 1270976281 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1195050887 1848167861 759369370 1863510559 480749963 1354198648 1942210142 983620550) = (word 1637763608 1299845940 1910088494 1609523636 1456489159 989325525 447973526 1606677758) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-6477264483958520432) 1637763608 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (25315234451356550136) 1299845940 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1049624957463843876) 1910088494 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15038091242188263699) 1609523636 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2020468378042069670) 1456489159 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20120379149976339545) 989325525 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (79005344000518836) 447973526 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12580566391701481479) 1606677758 2147483647).mpr (by norm_num)
theorem First00Slot1Cell6 : (word 1536589745 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1637763608 1299845940 1910088494 1609523636 1456489159 989325525 447973526 1606677758) = (word 1601688619 475905289 2016287317 2043367511 1977916318 1413093361 897473951 204376050) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-7226723683953489413) 1601688619 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (23405883467704626946) 475905289 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2028084604067623406) 2016287317 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14147318659388838298) 2043367511 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2714163474480896455) 1977916318 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17935433523056553063) 1413093361 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2738724584981958303) 897473951 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13524582106823170149) 204376050 2147483647).mpr (by norm_num)
theorem First00Slot1Cell5 : (word 590570171 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1601688619 475905289 2016287317 2043367511 1977916318 1413093361 897473951 204376050) = (word 141236330 252360447 698606528 77270965 284487836 934602283 765214872 1367635581) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (406433483169412663) 141236330 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (23673003666931705896) 252360447 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5645552397753373634) 698606528 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14452224643391149110) 77270965 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4178669737560618146) 284487836 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16075562117755119874) 934602283 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4917642803269225585) 765214872 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13581634716205655257) 1367635581 2147483647).mpr (by norm_num)
theorem First00Slot1Cell4 : (word 1173008406 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 141236330 252360447 698606528 77270965 284487836 934602283 765214872 1367635581) = (word 1878628758 1100333138 66118681 484947335 484806213 1462495051 2129880794 1561380090) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-5002002370665711897) 1878628758 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11913707254910141711) 1100333138 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1433140814682785778) 66118681 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6240174300665780888) 484947335 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2865028301722038683) 484806213 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9379909358366991247) 1462495051 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (796183799092882678) 2129880794 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5835534409940913592) 1561380090 2147483647).mpr (by norm_num)
theorem First00Slot1Cell3 : (word 390655451 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1878628758 1100333138 66118681 484947335 484806213 1462495051 2129880794 1561380090) = (word 147998874 132965710 2105740000 1070933618 1360321670 458928391 4021942 1924100277) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4434737486787707622) 147998874 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21757890948852205621) 132965710 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (67353367825119185) 2105740000 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13054834671387211905) 1070933618 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (449709119576308839) 1360321670 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19300352734903496679) 458928391 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1315776465462638403) 4021942 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9574971315734785367) 1924100277 2147483647).mpr (by norm_num)
theorem First00Slot1Cell2 : (word 399406180 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 147998874 132965710 2105740000 1070933618 1360321670 458928391 4021942 1924100277) = (word 282874284 364536415 716436723 230806878 614736913 749413682 950322698 1150763830) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-7953006533043170230) 282874284 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17735953441768135420) 364536415 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1047992385039861224) 716436723 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8655965866380328748) 230806878 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4699302034202775379) 614736913 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11390150711355851197) 749413682 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2858368745914423188) 950322698 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10301763880860832734) 1150763830 2147483647).mpr (by norm_num)
theorem First00Slot1Cell1 : (word 759442301 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 282874284 364536415 716436723 230806878 614736913 749413682 950322698 1150763830) = (word 466135244 1468563478 1887461432 2023256683 1247928731 896341079 286734099 1234407476) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-3165398389929792786) 466135244 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13373372879649437829) 1468563478 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (96269301485688674) 1887461432 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6999397912737397704) 2023256683 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1177003173986107927) 1247928731 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10171611414374608628) 896341079 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1798848584958451855) 286734099 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6181295116620321250) 1234407476 2147483647).mpr (by norm_num)
theorem First00Slot1Cell0 : (word 1071530157 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 466135244 1468563478 1887461432 2023256683 1247928731 896341079 286734099 1234407476) = (word 1537828247 1441035563 708302782 719211884 5508883 1646955762 662090514 909625237) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-9021849893549801739) 1537828247 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21319628254790247237) 1441035563 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-272027669174634703) 708302782 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12750381484141536410) 719211884 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-5376260127411359928) 5508883 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15087010236804556079) 1646955762 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (954800962029383229) 662090514 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12937163777234940864) 909625237 2147483647).mpr (by norm_num)
def First00Slot1Tail29 : List WideExact := []
theorem First00Slot1Horner29 : horner PinnedGamma First00Slot1Tail29 = (word 0 0 0 0 0 0 0 0) := by rfl
def First00Slot1Tail28 : List WideExact := (word 516960859 1400415265 1780496250 1586822822 0 0 0 0) :: First00Slot1Tail29
theorem First00Slot1Horner28 : horner PinnedGamma First00Slot1Tail28 = (word 516960859 1400415265 1780496250 1586822822 0 0 0 0) := by
  rw [First00Slot1Tail28]
  exact horner_step _ _ _ _ _ First00Slot1Horner29 First00Slot1Cell28
def First00Slot1Tail27 : List WideExact := (word 1248104187 290495046 100936191 370867146 0 0 0 0) :: First00Slot1Tail28
theorem First00Slot1Horner27 : horner PinnedGamma First00Slot1Tail27 = (word 63182937 1187541108 195713082 1359021163 1361067712 727505366 249962616 1987490336) := by
  rw [First00Slot1Tail27]
  exact horner_step _ _ _ _ _ First00Slot1Horner28 First00Slot1Cell27
def First00Slot1Tail26 : List WideExact := (word 926961603 1830739901 636834609 117369970 0 0 0 0) :: First00Slot1Tail27
theorem First00Slot1Horner26 : horner PinnedGamma First00Slot1Tail26 = (word 2075435395 30831990 1751004832 2060659491 1355170154 606980223 1565795155 1087651973) := by
  rw [First00Slot1Tail26]
  exact horner_step _ _ _ _ _ First00Slot1Horner27 First00Slot1Cell26
def First00Slot1Tail25 : List WideExact := (word 981259814 0 0 0 0 0 0 0) :: First00Slot1Tail26
theorem First00Slot1Horner25 : horner PinnedGamma First00Slot1Tail25 = (word 917516799 1703112934 687845175 1041923912 1959289428 1503274757 1801234065 791596672) := by
  rw [First00Slot1Tail25]
  exact horner_step _ _ _ _ _ First00Slot1Horner26 First00Slot1Cell25
def First00Slot1Tail24 : List WideExact := (word 2053012260 0 0 0 0 0 0 0) :: First00Slot1Tail25
theorem First00Slot1Horner24 : horner PinnedGamma First00Slot1Tail24 = (word 393158872 1584055289 1928634435 258856693 742950640 1446239582 883129660 1795561214) := by
  rw [First00Slot1Tail24]
  exact horner_step _ _ _ _ _ First00Slot1Horner25 First00Slot1Cell24
def First00Slot1Tail23 : List WideExact := (word 843670006 0 0 0 0 0 0 0) :: First00Slot1Tail24
theorem First00Slot1Horner23 : horner PinnedGamma First00Slot1Tail23 = (word 1134325085 570545926 223857416 931411799 1086011022 957647367 691525824 1907993437) := by
  rw [First00Slot1Tail23]
  exact horner_step _ _ _ _ _ First00Slot1Horner24 First00Slot1Cell23
def First00Slot1Tail22 : List WideExact := (word 642759746 0 0 0 0 0 0 0) :: First00Slot1Tail23
theorem First00Slot1Horner22 : horner PinnedGamma First00Slot1Tail22 = (word 486724147 213094595 481965870 2060649775 1550339524 1190593602 1215006443 2075470201) := by
  rw [First00Slot1Tail22]
  exact horner_step _ _ _ _ _ First00Slot1Horner23 First00Slot1Cell22
def First00Slot1Tail21 : List WideExact := (word 855249868 0 0 0 0 0 0 0) :: First00Slot1Tail22
theorem First00Slot1Horner21 : horner PinnedGamma First00Slot1Tail21 = (word 352618076 1799726916 1025760750 944055385 1491912510 118406656 773570696 308504326) := by
  rw [First00Slot1Tail21]
  exact horner_step _ _ _ _ _ First00Slot1Horner22 First00Slot1Cell21
def First00Slot1Tail20 : List WideExact := (word 1853472516 0 0 0 0 0 0 0) :: First00Slot1Tail21
theorem First00Slot1Horner20 : horner PinnedGamma First00Slot1Tail20 = (word 1684871266 2116523397 501087396 1733801187 981513882 44400998 581943109 1353250313) := by
  rw [First00Slot1Tail20]
  exact horner_step _ _ _ _ _ First00Slot1Horner21 First00Slot1Cell20
def First00Slot1Tail19 : List WideExact := (word 1487008320 0 0 0 0 0 0 0) :: First00Slot1Tail20
theorem First00Slot1Horner19 : horner PinnedGamma First00Slot1Tail19 = (word 378968154 1417948842 223393879 51998446 2086945974 318375871 910037983 301103510) := by
  rw [First00Slot1Tail19]
  exact horner_step _ _ _ _ _ First00Slot1Horner20 First00Slot1Cell19
def First00Slot1Tail18 : List WideExact := (word 997771140 0 0 0 0 0 0 0) :: First00Slot1Tail19
theorem First00Slot1Horner18 : horner PinnedGamma First00Slot1Tail18 = (word 1046117460 1902267699 321750638 1842510312 1483133242 1770517557 834580585 1611156814) := by
  rw [First00Slot1Tail18]
  exact horner_step _ _ _ _ _ First00Slot1Horner19 First00Slot1Cell18
def First00Slot1Tail17 : List WideExact := (word 637499917 0 0 0 0 0 0 0) :: First00Slot1Tail18
theorem First00Slot1Horner17 : horner PinnedGamma First00Slot1Tail17 = (word 8429327 1632642950 1339880517 879900448 772678812 520525958 214652720 829562906) := by
  rw [First00Slot1Tail17]
  exact horner_step _ _ _ _ _ First00Slot1Horner18 First00Slot1Cell17
def First00Slot1Tail16 : List WideExact := (word 929455875 0 0 0 0 0 0 0) :: First00Slot1Tail17
theorem First00Slot1Horner16 : horner PinnedGamma First00Slot1Tail16 = (word 599640945 1502112964 1942848579 1965387130 108738944 535492681 1255570518 1701304702) := by
  rw [First00Slot1Tail16]
  exact horner_step _ _ _ _ _ First00Slot1Horner17 First00Slot1Cell16
def First00Slot1Tail15 : List WideExact := (word 1225512326 0 0 0 0 0 0 0) :: First00Slot1Tail16
theorem First00Slot1Horner15 : horner PinnedGamma First00Slot1Tail15 = (word 1989164596 321132355 423434121 649983566 100181234 1024603081 732511903 1583936945) := by
  rw [First00Slot1Tail15]
  exact horner_step _ _ _ _ _ First00Slot1Horner16 First00Slot1Cell15
def First00Slot1Tail14 : List WideExact := (word 1541186249 0 0 0 0 0 0 0) :: First00Slot1Tail15
theorem First00Slot1Horner14 : horner PinnedGamma First00Slot1Tail14 = (word 377118919 751938763 601118898 511695987 1650700285 292403022 2053090743 196631265) := by
  rw [First00Slot1Tail14]
  exact horner_step _ _ _ _ _ First00Slot1Horner15 First00Slot1Cell14
def First00Slot1Tail13 : List WideExact := (word 1592420952 0 0 0 0 0 0 0) :: First00Slot1Tail14
theorem First00Slot1Horner13 : horner PinnedGamma First00Slot1Tail13 = (word 123563162 1899352898 945651568 186422884 1762069792 1234141846 1466134892 1600713590) := by
  rw [First00Slot1Tail13]
  exact horner_step _ _ _ _ _ First00Slot1Horner14 First00Slot1Cell13
def First00Slot1Tail12 : List WideExact := (word 651230387 0 0 0 0 0 0 0) :: First00Slot1Tail13
theorem First00Slot1Horner12 : horner PinnedGamma First00Slot1Tail12 = (word 43568542 2006537261 789987845 956927927 951620156 1674343432 1356694842 2142963491) := by
  rw [First00Slot1Tail12]
  exact horner_step _ _ _ _ _ First00Slot1Horner13 First00Slot1Cell12
def First00Slot1Tail11 : List WideExact := (word 281252566 0 0 0 0 0 0 0) :: First00Slot1Tail12
theorem First00Slot1Horner11 : horner PinnedGamma First00Slot1Tail11 = (word 1079130815 385812712 1324071639 1144729554 1784443383 1913690960 1911907019 663179641) := by
  rw [First00Slot1Tail11]
  exact horner_step _ _ _ _ _ First00Slot1Horner12 First00Slot1Cell11
def First00Slot1Tail10 : List WideExact := (word 306869981 0 0 0 0 0 0 0) :: First00Slot1Tail11
theorem First00Slot1Horner10 : horner PinnedGamma First00Slot1Tail10 = (word 653762508 1204546003 1543984152 1834067617 1857525504 2122713388 2126468056 946499787) := by
  rw [First00Slot1Tail10]
  exact horner_step _ _ _ _ _ First00Slot1Horner11 First00Slot1Cell10
def First00Slot1Tail9 : List WideExact := (word 1505883638 0 0 0 0 0 0 0) :: First00Slot1Tail10
theorem First00Slot1Horner9 : horner PinnedGamma First00Slot1Tail9 = (word 1779446090 1743360050 717635605 850274296 1590540983 1517736483 83823833 496878345) := by
  rw [First00Slot1Tail9]
  exact horner_step _ _ _ _ _ First00Slot1Horner10 First00Slot1Cell9
def First00Slot1Tail8 : List WideExact := (word 64159246 0 0 0 0 0 0 0) :: First00Slot1Tail9
theorem First00Slot1Horner8 : horner PinnedGamma First00Slot1Tail8 = (word 1195050887 1848167861 759369370 1863510559 480749963 1354198648 1942210142 983620550) := by
  rw [First00Slot1Tail8]
  exact horner_step _ _ _ _ _ First00Slot1Horner9 First00Slot1Cell8
def First00Slot1Tail7 : List WideExact := (word 1270976281 0 0 0 0 0 0 0) :: First00Slot1Tail8
theorem First00Slot1Horner7 : horner PinnedGamma First00Slot1Tail7 = (word 1637763608 1299845940 1910088494 1609523636 1456489159 989325525 447973526 1606677758) := by
  rw [First00Slot1Tail7]
  exact horner_step _ _ _ _ _ First00Slot1Horner8 First00Slot1Cell7
def First00Slot1Tail6 : List WideExact := (word 1536589745 0 0 0 0 0 0 0) :: First00Slot1Tail7
theorem First00Slot1Horner6 : horner PinnedGamma First00Slot1Tail6 = (word 1601688619 475905289 2016287317 2043367511 1977916318 1413093361 897473951 204376050) := by
  rw [First00Slot1Tail6]
  exact horner_step _ _ _ _ _ First00Slot1Horner7 First00Slot1Cell6
def First00Slot1Tail5 : List WideExact := (word 590570171 0 0 0 0 0 0 0) :: First00Slot1Tail6
theorem First00Slot1Horner5 : horner PinnedGamma First00Slot1Tail5 = (word 141236330 252360447 698606528 77270965 284487836 934602283 765214872 1367635581) := by
  rw [First00Slot1Tail5]
  exact horner_step _ _ _ _ _ First00Slot1Horner6 First00Slot1Cell5
def First00Slot1Tail4 : List WideExact := (word 1173008406 0 0 0 0 0 0 0) :: First00Slot1Tail5
theorem First00Slot1Horner4 : horner PinnedGamma First00Slot1Tail4 = (word 1878628758 1100333138 66118681 484947335 484806213 1462495051 2129880794 1561380090) := by
  rw [First00Slot1Tail4]
  exact horner_step _ _ _ _ _ First00Slot1Horner5 First00Slot1Cell4
def First00Slot1Tail3 : List WideExact := (word 390655451 0 0 0 0 0 0 0) :: First00Slot1Tail4
theorem First00Slot1Horner3 : horner PinnedGamma First00Slot1Tail3 = (word 147998874 132965710 2105740000 1070933618 1360321670 458928391 4021942 1924100277) := by
  rw [First00Slot1Tail3]
  exact horner_step _ _ _ _ _ First00Slot1Horner4 First00Slot1Cell3
def First00Slot1Tail2 : List WideExact := (word 399406180 0 0 0 0 0 0 0) :: First00Slot1Tail3
theorem First00Slot1Horner2 : horner PinnedGamma First00Slot1Tail2 = (word 282874284 364536415 716436723 230806878 614736913 749413682 950322698 1150763830) := by
  rw [First00Slot1Tail2]
  exact horner_step _ _ _ _ _ First00Slot1Horner3 First00Slot1Cell2
def First00Slot1Tail1 : List WideExact := (word 759442301 0 0 0 0 0 0 0) :: First00Slot1Tail2
theorem First00Slot1Horner1 : horner PinnedGamma First00Slot1Tail1 = (word 466135244 1468563478 1887461432 2023256683 1247928731 896341079 286734099 1234407476) := by
  rw [First00Slot1Tail1]
  exact horner_step _ _ _ _ _ First00Slot1Horner2 First00Slot1Cell1
def First00Slot1Tail0 : List WideExact := (word 1071530157 0 0 0 0 0 0 0) :: First00Slot1Tail1
theorem First00Slot1Horner0 : horner PinnedGamma First00Slot1Tail0 = (word 1537828247 1441035563 708302782 719211884 5508883 1646955762 662090514 909625237) := by
  rw [First00Slot1Tail0]
  exact horner_step _ _ _ _ _ First00Slot1Horner1 First00Slot1Cell0
theorem First00Slot1Spine : List.ofFn First00Slot1 = First00Slot1Tail0 := by rfl
attribute [local irreducible] PinnedGamma word
theorem First00Slot1Actual : TwoFoldExtraction.batchedWord
    (LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
      (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2) PinnedGamma
    (AspisR1.childIndex (⟨44215,by omega⟩ : Fin 262144) 1) = (word 1537828247 1441035563 708302782 719211884 5508883 1646955762 662090514 909625237) := by
  rw [first_batched_horner,First00Word1,First00Slot1Spine,First00Slot1Horner0]
#print axioms First00Slot1Actual
end AspisRefine.PinnedArithmetic
