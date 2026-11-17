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
theorem First10Slot3Cell28 : (word 285196313 465443023 53574334 1144357293 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 0 0 0 0 0 0 0 0) = (word 285196313 465443023 53574334 1144357293 0 0 0 0) := by
  exact horner_zero_cell _ _
theorem First10Slot3Cell27 : (word 519271888 1508770890 1924734966 1481795814 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 285196313 465443023 53574334 1144357293 0 0 0 0) = (word 254169598 1066100103 188045274 1310631380 1682771490 1282968393 393496663 1823854839) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-3846510907967837036) 254169598 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3781295155233402293) 1066100103 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-866476724009695275) 188045274 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2650696791163162740) 1310631380 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1954391139221252375) 1682771490 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2643149958074324357) 1282968393 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1677041387675033381) 393496663 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2898080632863569665) 1823854839 2147483647).mpr (by norm_num)
theorem First10Slot3Cell26 : (word 2052811767 997060896 295915448 722437407 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 254169598 1066100103 188045274 1310631380 1682771490 1282968393 393496663 1823854839) = (word 1495510941 1136624678 272285782 236103233 1019419136 2039300796 310384466 853032166) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-13487184974490900946) 1495510941 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16152899379964560212) 1136624678 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2553073855877386591) 272285782 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11693619774700551113) 236103233 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-7260133401892129860) 1019419136 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13110879468646751207) 2039300796 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1389693069173820342) 310384466 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10372373342592440241) 853032166 2147483647).mpr (by norm_num)
theorem First10Slot3Cell25 : (word 1914315167 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1495510941 1136624678 272285782 236103233 1019419136 2039300796 310384466 853032166) = (word 1958624938 1414258586 1610894643 961132295 473057236 330640584 1547383939 193584549) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-5003809512434404569) 1958624938 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11853004504625526272) 1414258586 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-582783891468633363) 1610894643 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10929975879042568375) 961132295 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1384044349500915242) 473057236 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12133706111130665454) 330640584 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (275031464181562674) 1547383939 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8133328843425126056) 193584549 2147483647).mpr (by norm_num)
theorem First10Slot3Cell24 : (word 1351535876 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1958624938 1414258586 1610894643 961132295 473057236 330640584 1547383939 193584549) = (word 1342561800 345088987 278775225 1358201458 2001180219 998917183 875231259 1670186384) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (4837937277545890147) 1342561800 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21093763366881161163) 345088987 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5021523856020321033) 278775225 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10956005792865413119) 1358201458 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5228147239539137997) 2001180219 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16240751411112233347) 998917183 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5041612432263096451) 875231259 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8970244041506790067) 1670186384 2147483647).mpr (by norm_num)
theorem First10Slot3Cell23 : (word 2095330510 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1342561800 345088987 278775225 1358201458 2001180219 998917183 875231259 1670186384) = (word 1015652749 129668583 1667916597 1444952660 887110977 151954529 754418115 1423393845) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-8511267424861564207) 1015652749 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18851829050953713819) 129668583 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1808414163550655746) 1667916597 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12194404402519983598) 1444952660 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1533353561303326941) 887110977 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14714782226145596268) 151954529 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1421120494832572068) 754418115 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10601580902089130209) 1423393845 2147483647).mpr (by norm_num)
theorem First10Slot3Cell22 : (word 683191679 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1015652749 129668583 1667916597 1444952660 887110977 151954529 754418115 1423393845) = (word 1603279271 662749516 1863566394 1626541526 430671558 134865424 801412455 1518396057) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4566776859545501600) 1603279271 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19369795617447613518) 662749516 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2631850694273357748) 1863566394 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8934378852650088799) 1626541526 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-846754972687395559) 430671558 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12987323067399235331) 134865424 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2983767527163929571) 801412455 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9790936611767195813) 1518396057 2147483647).mpr (by norm_num)
theorem First10Slot3Cell21 : (word 747012535 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1603279271 662749516 1863566394 1626541526 430671558 134865424 801412455 1518396057) = (word 1160540685 223567526 1515840037 1095844455 1922634148 266795493 758646127 1356195755) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-5184828778218201430) 1160540685 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21441273066052515360) 223567526 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2206187600792648263) 1515840037 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10189747931880275682) 1095844455 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1406443109295689022) 1922634148 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15471817237424839238) 266795493 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2541149704850247948) 758646127 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10849207758901061046) 1356195755 2147483647).mpr (by norm_num)
theorem First10Slot3Cell20 : (word 268611475 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1160540685 223567526 1515840037 1095844455 1922634148 266795493 758646127 1356195755) = (word 1139693166 2113123719 650101558 1105565168 1837425038 795827687 1121155030 1851657631) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-2379325615318206844) 1139693166 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19927377208684522888) 2113123719 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4931017485926450855) 650101558 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10397980872007187688) 1105565168 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1294488622964604024) 1837425038 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13708719890170449325) 795827687 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4936984258973275592) 1121155030 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10016979602617344477) 1851657631 2147483647).mpr (by norm_num)
theorem First10Slot3Cell19 : (word 1271948297 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1139693166 2113123719 650101558 1105565168 1837425038 795827687 1121155030 1851657631) = (word 296439564 1030863204 2115216080 1099552091 2041062578 1506504592 1835755111 1392810378) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-8703612156396031657) 296439564 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (23069767887700961803) 1030863204 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (524133290706694634) 2115216080 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14791017018240882207) 1099552091 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4019570608928397044) 2041062578 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19234034356417816286) 1506504592 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1732813876679083091) 1835755111 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11842619481993099823) 1392810378 2147483647).mpr (by norm_num)
theorem First10Slot3Cell18 : (word 50714784 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 296439564 1030863204 2115216080 1099552091 2041062578 1506504592 1835755111 1392810378) = (word 67162481 270907010 1856946247 889738920 1693062278 1134787578 690718542 1781053490) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-2217715542682328444) 67162481 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (29495757970649759561) 270907010 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2938654445893737211) 1856946247 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15972819797741314224) 889738920 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (383428321339615353) 1693062278 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20632328827680979060) 1134787578 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5683186941284978298) 690718542 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14277184562992986305) 1781053490 2147483647).mpr (by norm_num)
theorem First10Slot3Cell17 : (word 109286690 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 67162481 270907010 1856946247 889738920 1693062278 1134787578 690718542 1781053490) = (word 2122439981 599506514 1906730746 957451639 809407993 1023532725 1619617551 1551647900) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-6426252194850332203) 2122439981 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20979114117927414791) 599506514 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1156323175908129632) 1906730746 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11224765733118725000) 957451639 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3036252191242029942) 809407993 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14219576380669408240) 1023532725 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3509552508523546684) 1619617551 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11410955875180121288) 1551647900 2147483647).mpr (by norm_num)
theorem First10Slot3Cell16 : (word 318407085 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 2122439981 599506514 1906730746 957451639 809407993 1023532725 1619617551 1551647900) = (word 515718053 408408811 1676196744 256500486 1740789659 732773486 1718285266 1622155567) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-1152368137820615404) 515718053 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (26197569398650627523) 408408811 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3912136386652886246) 1676196744 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13454321769852382792) 256500486 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2472274259538593517) 1740789659 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20014770894712323134) 732773486 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4992341483137416080) 1718285266 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12284524009210074669) 1622155567 2147483647).mpr (by norm_num)
theorem First10Slot3Cell15 : (word 1128399723 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 515718053 408408811 1676196744 256500486 1740789659 732773486 1718285266 1622155567) = (word 765477025 1140348792 896523689 193702807 1625793347 1768938385 1273016742 2010145181) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-21421795005925722) 765477025 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (24010657271871331405) 1140348792 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4083344618414535953) 896523689 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11596140591363138233) 193702807 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1912580482031284130) 1625793347 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16938702583060177676) 1768938385 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6394391076444426249) 1273016742 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10180742792980847193) 2010145181 2147483647).mpr (by norm_num)
theorem First10Slot3Cell14 : (word 485355333 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 765477025 1140348792 896523689 193702807 1625793347 1768938385 1273016742 2010145181) = (word 651955195 836266975 378617670 674092536 131495374 101703518 470392391 871318056) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-6875832306604194280) 651955195 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21927304753351331036) 836266975 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-134443696525637905) 378617670 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13878570148420954604) 674092536 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2850548083984117103) 131495374 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18200363201976501132) 101703518 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2663190298277872472) 470392391 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11230282863334870175) 871318056 2147483647).mpr (by norm_num)
theorem First10Slot3Cell13 : (word 1447450749 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 651955195 836266975 378617670 674092536 131495374 101703518 470392391 871318056) = (word 38375902 818898337 2126631272 1383634381 1795552667 860452296 665831442 1497067071) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4602549686651803909) 38375902 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9585379323905519156) 818898337 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-586095203362388384) 2126631272 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5285092064936574806) 1383634381 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2498979273862134162) 1795552667 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7976492568548807249) 860452296 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-151886039455695061) 665831442 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4771941312771964816) 1497067071 2147483647).mpr (by norm_num)
theorem First10Slot3Cell12 : (word 2132183634 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 38375902 818898337 2126631272 1383634381 1795552667 860452296 665831442 1497067071) = (word 1651789678 1569424558 1621952557 1003431191 125199166 731431144 1917598378 1236356116) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-6054606955236761259) 1651789678 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22854989312739577161) 1569424558 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1633133902536698602) 1621952557 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12280910903862494792) 1003431191 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3180595638119309054) 125199166 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15188054312905024266) 731431144 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3652153484635938349) 1917598378 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12461715755723881257) 1236356116 2147483647).mpr (by norm_num)
theorem First10Slot3Cell11 : (word 1575795822 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1651789678 1569424558 1621952557 1003431191 125199166 731431144 1917598378 1236356116) = (word 990672534 1872621242 660715691 720351160 1416999594 1484563890 631744137 1102353614) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-1296740203053294777) 990672534 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (25583210228192266853) 1872621242 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1690003217770448569) 660715691 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12934814034798857739) 720351160 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (735037160764142044) 1416999594 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20146533508427213494) 1484563890 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3383408025325737776) 631744137 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11147324202335212594) 1102353614 2147483647).mpr (by norm_num)
theorem First10Slot3Cell10 : (word 513482592 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 990672534 1872621242 660715691 720351160 1416999594 1484563890 631744137 1102353614) = (word 573290588 1004968114 534626484 793353783 1288782942 163624294 579207661 211578814) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-6259378258020186345) 573290588 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17311413008629079004) 1004968114 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-363697954475345042) 534626484 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12937647796310383093) 793353783 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3043148104350555513) 1288782942 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15257145389611494296) 163624294 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1003960856945913796) 579207661 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10116438955320856697) 211578814 2147483647).mpr (by norm_num)
theorem First10Slot3Cell9 : (word 152093719 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 573290588 1004968114 534626484 793353783 1288782942 163624294 579207661 211578814) = (word 1845854477 1052515096 285681091 369890900 134783779 1861494836 1106619459 677197400) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-144189433262503909) 1845854477 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11411622584601519751) 1052515096 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2706056985822590151) 285681091 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7232052043824841802) 369890900 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1129963864636244695) 134783779 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8470523894814045950) 1861494836 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2406559590711429598) 1106619459 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5688549094121382865) 677197400 2147483647).mpr (by norm_num)
theorem First10Slot3Cell8 : (word 384105779 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1845854477 1052515096 285681091 369890900 134783779 1861494836 1106619459 677197400) = (word 195252186 845838771 861381050 741080998 2094076613 1929955837 817303703 85965707) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-2552269591116363982) 195252186 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14448287711781795697) 845838771 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-472370406327318914) 861381050 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10684929217102807710) 741080998 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (684858040638168385) 2094076613 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14004017962421862835) 1929955837 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (350379814151878508) 817303703 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7866114038622298484) 85965707 2147483647).mpr (by norm_num)
theorem First10Slot3Cell7 : (word 1104075311 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 195252186 845838771 861381050 741080998 2094076613 1929955837 817303703 85965707) = (word 77510785 2044108754 1068392268 153761184 299031558 2139698767 1731270883 993664902) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-388989557037946781) 77510785 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15887319504869420539) 2044108754 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2068234328898711288) 1068392268 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11973261468030669281) 153761184 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1612936611355312491) 299031558 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11694784979756172377) 2139698767 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3097134680172569017) 1731270883 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9467829711375771033) 993664902 2147483647).mpr (by norm_num)
theorem First10Slot3Cell6 : (word 967771522 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 77510785 2044108754 1068392268 153761184 299031558 2139698767 1731270883 993664902) = (word 276799258 1372269619 242341530 30766998 1576281349 1316248984 758017900 1314407188) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-3583406122809868065) 276799258 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21084288234118597454) 1372269619 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2993457124806778523) 242341530 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13234691551826760674) 30766998 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2975169150587503057) 1576281349 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17776005829507563351) 1316248984 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1159950704135929186) 758017900 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10152175457279195006) 1314407188 2147483647).mpr (by norm_num)
theorem First10Slot3Cell5 : (word 1280104918 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 276799258 1372269619 242341530 30766998 1576281349 1316248984 758017900 1314407188) = (word 1151199326 1978203393 27411610 2134581919 1957751357 146661088 828295080 2093476688) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-5755086403489087089) 1151199326 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14206181555455131464) 1978203393 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-692032706219379517) 27411610 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10476788182089274350) 2134581919 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3095532655830368424) 1957751357 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12581837941078657273) 146661088 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1333366957958538058) 828295080 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7633780104143218225) 2093476688 2147483647).mpr (by norm_num)
theorem First10Slot3Cell4 : (word 1864438978 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1151199326 1978203393 27411610 2134581919 1957751357 146661088 828295080 2093476688) = (word 256358711 1216884719 1216268125 1779101479 1671729368 958788362 1212134627 1972887143) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-14426201981684019772) 256358711 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21809190554691735910) 1216884719 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-508740597039916769) 1216268125 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14090518530557724479) 1779101479 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-6901066630006073363) 1671729368 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17762866796200800396) 958788362 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-902050027968845739) 1212134627 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12015105008322963892) 1972887143 2147483647).mpr (by norm_num)
theorem First10Slot3Cell3 : (word 1755392830 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 256358711 1216884719 1216268125 1779101479 1671729368 958788362 1212134627 1972887143) = (word 1340290276 669133926 1369143490 804015706 1031669616 1285004893 1586658122 961031445) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-10978759377986782240) 1340290276 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (25302118423768846100) 669133926 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-601751446533231548) 1369143490 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14277609688616126876) 804015706 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-5532577337951036673) 1031669616 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18307869189466120779) 1285004893 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1201897496598969467) 1586658122 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13415623363618697301) 961031445 2147483647).mpr (by norm_num)
theorem First10Slot3Cell2 : (word 1458091381 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1340290276 669133926 1369143490 804015706 1031669616 1285004893 1586658122 961031445) = (word 1069489478 1187207769 190985368 1206343648 1143507372 327625095 1767071380 583761813) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-264436159502480423) 1069489478 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22351509018244174918) 1187207769 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2932997826272690336) 190985368 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12412356060963422136) 1206343648 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2519321328532303583) 1143507372 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16945416712863530003) 327625095 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4114263423114659074) 1767071380 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10617308618361076660) 583761813 2147483647).mpr (by norm_num)
theorem First10Slot3Cell1 : (word 1443443981 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1069489478 1187207769 190985368 1206343648 1143507372 327625095 1767071380 583761813) = (word 1752024521 1929736186 663934172 1173018649 1030488552 699798867 618407782 326316190) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-1182061893335067687) 1752024521 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18891418852236580161) 1929736186 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2563400347610302154) 663934172 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10683203014344711939) 1173018649 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2020382509100454792) 1030488552 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14575802260495189876) 699798867 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2271348475005321367) 618407782 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8026324715589908737) 326316190 2147483647).mpr (by norm_num)
theorem First10Slot3Cell0 : (word 110250917 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1752024521 1929736186 663934172 1173018649 1030488552 699798867 618407782 326316190) = (word 386564157 40072620 161077580 572301020 1701747314 1575461207 85940429 552111150) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-1949981295733247090) 386564157 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15662827558182346829) 40072620 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2132937636613352022) 161077580 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11337011402279898942) 572301020 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (492362721434806240) 1701747314 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13726450057105593889) 1575461207 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1566026540270489374) 85940429 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8710623193135831267) 552111150 2147483647).mpr (by norm_num)
def First10Slot3Tail29 : List WideExact := []
theorem First10Slot3Horner29 : horner PinnedGamma First10Slot3Tail29 = (word 0 0 0 0 0 0 0 0) := by rfl
def First10Slot3Tail28 : List WideExact := (word 285196313 465443023 53574334 1144357293 0 0 0 0) :: First10Slot3Tail29
theorem First10Slot3Horner28 : horner PinnedGamma First10Slot3Tail28 = (word 285196313 465443023 53574334 1144357293 0 0 0 0) := by
  rw [First10Slot3Tail28]
  exact horner_step _ _ _ _ _ First10Slot3Horner29 First10Slot3Cell28
def First10Slot3Tail27 : List WideExact := (word 519271888 1508770890 1924734966 1481795814 0 0 0 0) :: First10Slot3Tail28
theorem First10Slot3Horner27 : horner PinnedGamma First10Slot3Tail27 = (word 254169598 1066100103 188045274 1310631380 1682771490 1282968393 393496663 1823854839) := by
  rw [First10Slot3Tail27]
  exact horner_step _ _ _ _ _ First10Slot3Horner28 First10Slot3Cell27
def First10Slot3Tail26 : List WideExact := (word 2052811767 997060896 295915448 722437407 0 0 0 0) :: First10Slot3Tail27
theorem First10Slot3Horner26 : horner PinnedGamma First10Slot3Tail26 = (word 1495510941 1136624678 272285782 236103233 1019419136 2039300796 310384466 853032166) := by
  rw [First10Slot3Tail26]
  exact horner_step _ _ _ _ _ First10Slot3Horner27 First10Slot3Cell26
def First10Slot3Tail25 : List WideExact := (word 1914315167 0 0 0 0 0 0 0) :: First10Slot3Tail26
theorem First10Slot3Horner25 : horner PinnedGamma First10Slot3Tail25 = (word 1958624938 1414258586 1610894643 961132295 473057236 330640584 1547383939 193584549) := by
  rw [First10Slot3Tail25]
  exact horner_step _ _ _ _ _ First10Slot3Horner26 First10Slot3Cell25
def First10Slot3Tail24 : List WideExact := (word 1351535876 0 0 0 0 0 0 0) :: First10Slot3Tail25
theorem First10Slot3Horner24 : horner PinnedGamma First10Slot3Tail24 = (word 1342561800 345088987 278775225 1358201458 2001180219 998917183 875231259 1670186384) := by
  rw [First10Slot3Tail24]
  exact horner_step _ _ _ _ _ First10Slot3Horner25 First10Slot3Cell24
def First10Slot3Tail23 : List WideExact := (word 2095330510 0 0 0 0 0 0 0) :: First10Slot3Tail24
theorem First10Slot3Horner23 : horner PinnedGamma First10Slot3Tail23 = (word 1015652749 129668583 1667916597 1444952660 887110977 151954529 754418115 1423393845) := by
  rw [First10Slot3Tail23]
  exact horner_step _ _ _ _ _ First10Slot3Horner24 First10Slot3Cell23
def First10Slot3Tail22 : List WideExact := (word 683191679 0 0 0 0 0 0 0) :: First10Slot3Tail23
theorem First10Slot3Horner22 : horner PinnedGamma First10Slot3Tail22 = (word 1603279271 662749516 1863566394 1626541526 430671558 134865424 801412455 1518396057) := by
  rw [First10Slot3Tail22]
  exact horner_step _ _ _ _ _ First10Slot3Horner23 First10Slot3Cell22
def First10Slot3Tail21 : List WideExact := (word 747012535 0 0 0 0 0 0 0) :: First10Slot3Tail22
theorem First10Slot3Horner21 : horner PinnedGamma First10Slot3Tail21 = (word 1160540685 223567526 1515840037 1095844455 1922634148 266795493 758646127 1356195755) := by
  rw [First10Slot3Tail21]
  exact horner_step _ _ _ _ _ First10Slot3Horner22 First10Slot3Cell21
def First10Slot3Tail20 : List WideExact := (word 268611475 0 0 0 0 0 0 0) :: First10Slot3Tail21
theorem First10Slot3Horner20 : horner PinnedGamma First10Slot3Tail20 = (word 1139693166 2113123719 650101558 1105565168 1837425038 795827687 1121155030 1851657631) := by
  rw [First10Slot3Tail20]
  exact horner_step _ _ _ _ _ First10Slot3Horner21 First10Slot3Cell20
def First10Slot3Tail19 : List WideExact := (word 1271948297 0 0 0 0 0 0 0) :: First10Slot3Tail20
theorem First10Slot3Horner19 : horner PinnedGamma First10Slot3Tail19 = (word 296439564 1030863204 2115216080 1099552091 2041062578 1506504592 1835755111 1392810378) := by
  rw [First10Slot3Tail19]
  exact horner_step _ _ _ _ _ First10Slot3Horner20 First10Slot3Cell19
def First10Slot3Tail18 : List WideExact := (word 50714784 0 0 0 0 0 0 0) :: First10Slot3Tail19
theorem First10Slot3Horner18 : horner PinnedGamma First10Slot3Tail18 = (word 67162481 270907010 1856946247 889738920 1693062278 1134787578 690718542 1781053490) := by
  rw [First10Slot3Tail18]
  exact horner_step _ _ _ _ _ First10Slot3Horner19 First10Slot3Cell18
def First10Slot3Tail17 : List WideExact := (word 109286690 0 0 0 0 0 0 0) :: First10Slot3Tail18
theorem First10Slot3Horner17 : horner PinnedGamma First10Slot3Tail17 = (word 2122439981 599506514 1906730746 957451639 809407993 1023532725 1619617551 1551647900) := by
  rw [First10Slot3Tail17]
  exact horner_step _ _ _ _ _ First10Slot3Horner18 First10Slot3Cell17
def First10Slot3Tail16 : List WideExact := (word 318407085 0 0 0 0 0 0 0) :: First10Slot3Tail17
theorem First10Slot3Horner16 : horner PinnedGamma First10Slot3Tail16 = (word 515718053 408408811 1676196744 256500486 1740789659 732773486 1718285266 1622155567) := by
  rw [First10Slot3Tail16]
  exact horner_step _ _ _ _ _ First10Slot3Horner17 First10Slot3Cell16
def First10Slot3Tail15 : List WideExact := (word 1128399723 0 0 0 0 0 0 0) :: First10Slot3Tail16
theorem First10Slot3Horner15 : horner PinnedGamma First10Slot3Tail15 = (word 765477025 1140348792 896523689 193702807 1625793347 1768938385 1273016742 2010145181) := by
  rw [First10Slot3Tail15]
  exact horner_step _ _ _ _ _ First10Slot3Horner16 First10Slot3Cell15
def First10Slot3Tail14 : List WideExact := (word 485355333 0 0 0 0 0 0 0) :: First10Slot3Tail15
theorem First10Slot3Horner14 : horner PinnedGamma First10Slot3Tail14 = (word 651955195 836266975 378617670 674092536 131495374 101703518 470392391 871318056) := by
  rw [First10Slot3Tail14]
  exact horner_step _ _ _ _ _ First10Slot3Horner15 First10Slot3Cell14
def First10Slot3Tail13 : List WideExact := (word 1447450749 0 0 0 0 0 0 0) :: First10Slot3Tail14
theorem First10Slot3Horner13 : horner PinnedGamma First10Slot3Tail13 = (word 38375902 818898337 2126631272 1383634381 1795552667 860452296 665831442 1497067071) := by
  rw [First10Slot3Tail13]
  exact horner_step _ _ _ _ _ First10Slot3Horner14 First10Slot3Cell13
def First10Slot3Tail12 : List WideExact := (word 2132183634 0 0 0 0 0 0 0) :: First10Slot3Tail13
theorem First10Slot3Horner12 : horner PinnedGamma First10Slot3Tail12 = (word 1651789678 1569424558 1621952557 1003431191 125199166 731431144 1917598378 1236356116) := by
  rw [First10Slot3Tail12]
  exact horner_step _ _ _ _ _ First10Slot3Horner13 First10Slot3Cell12
def First10Slot3Tail11 : List WideExact := (word 1575795822 0 0 0 0 0 0 0) :: First10Slot3Tail12
theorem First10Slot3Horner11 : horner PinnedGamma First10Slot3Tail11 = (word 990672534 1872621242 660715691 720351160 1416999594 1484563890 631744137 1102353614) := by
  rw [First10Slot3Tail11]
  exact horner_step _ _ _ _ _ First10Slot3Horner12 First10Slot3Cell11
def First10Slot3Tail10 : List WideExact := (word 513482592 0 0 0 0 0 0 0) :: First10Slot3Tail11
theorem First10Slot3Horner10 : horner PinnedGamma First10Slot3Tail10 = (word 573290588 1004968114 534626484 793353783 1288782942 163624294 579207661 211578814) := by
  rw [First10Slot3Tail10]
  exact horner_step _ _ _ _ _ First10Slot3Horner11 First10Slot3Cell10
def First10Slot3Tail9 : List WideExact := (word 152093719 0 0 0 0 0 0 0) :: First10Slot3Tail10
theorem First10Slot3Horner9 : horner PinnedGamma First10Slot3Tail9 = (word 1845854477 1052515096 285681091 369890900 134783779 1861494836 1106619459 677197400) := by
  rw [First10Slot3Tail9]
  exact horner_step _ _ _ _ _ First10Slot3Horner10 First10Slot3Cell9
def First10Slot3Tail8 : List WideExact := (word 384105779 0 0 0 0 0 0 0) :: First10Slot3Tail9
theorem First10Slot3Horner8 : horner PinnedGamma First10Slot3Tail8 = (word 195252186 845838771 861381050 741080998 2094076613 1929955837 817303703 85965707) := by
  rw [First10Slot3Tail8]
  exact horner_step _ _ _ _ _ First10Slot3Horner9 First10Slot3Cell8
def First10Slot3Tail7 : List WideExact := (word 1104075311 0 0 0 0 0 0 0) :: First10Slot3Tail8
theorem First10Slot3Horner7 : horner PinnedGamma First10Slot3Tail7 = (word 77510785 2044108754 1068392268 153761184 299031558 2139698767 1731270883 993664902) := by
  rw [First10Slot3Tail7]
  exact horner_step _ _ _ _ _ First10Slot3Horner8 First10Slot3Cell7
def First10Slot3Tail6 : List WideExact := (word 967771522 0 0 0 0 0 0 0) :: First10Slot3Tail7
theorem First10Slot3Horner6 : horner PinnedGamma First10Slot3Tail6 = (word 276799258 1372269619 242341530 30766998 1576281349 1316248984 758017900 1314407188) := by
  rw [First10Slot3Tail6]
  exact horner_step _ _ _ _ _ First10Slot3Horner7 First10Slot3Cell6
def First10Slot3Tail5 : List WideExact := (word 1280104918 0 0 0 0 0 0 0) :: First10Slot3Tail6
theorem First10Slot3Horner5 : horner PinnedGamma First10Slot3Tail5 = (word 1151199326 1978203393 27411610 2134581919 1957751357 146661088 828295080 2093476688) := by
  rw [First10Slot3Tail5]
  exact horner_step _ _ _ _ _ First10Slot3Horner6 First10Slot3Cell5
def First10Slot3Tail4 : List WideExact := (word 1864438978 0 0 0 0 0 0 0) :: First10Slot3Tail5
theorem First10Slot3Horner4 : horner PinnedGamma First10Slot3Tail4 = (word 256358711 1216884719 1216268125 1779101479 1671729368 958788362 1212134627 1972887143) := by
  rw [First10Slot3Tail4]
  exact horner_step _ _ _ _ _ First10Slot3Horner5 First10Slot3Cell4
def First10Slot3Tail3 : List WideExact := (word 1755392830 0 0 0 0 0 0 0) :: First10Slot3Tail4
theorem First10Slot3Horner3 : horner PinnedGamma First10Slot3Tail3 = (word 1340290276 669133926 1369143490 804015706 1031669616 1285004893 1586658122 961031445) := by
  rw [First10Slot3Tail3]
  exact horner_step _ _ _ _ _ First10Slot3Horner4 First10Slot3Cell3
def First10Slot3Tail2 : List WideExact := (word 1458091381 0 0 0 0 0 0 0) :: First10Slot3Tail3
theorem First10Slot3Horner2 : horner PinnedGamma First10Slot3Tail2 = (word 1069489478 1187207769 190985368 1206343648 1143507372 327625095 1767071380 583761813) := by
  rw [First10Slot3Tail2]
  exact horner_step _ _ _ _ _ First10Slot3Horner3 First10Slot3Cell2
def First10Slot3Tail1 : List WideExact := (word 1443443981 0 0 0 0 0 0 0) :: First10Slot3Tail2
theorem First10Slot3Horner1 : horner PinnedGamma First10Slot3Tail1 = (word 1752024521 1929736186 663934172 1173018649 1030488552 699798867 618407782 326316190) := by
  rw [First10Slot3Tail1]
  exact horner_step _ _ _ _ _ First10Slot3Horner2 First10Slot3Cell1
def First10Slot3Tail0 : List WideExact := (word 110250917 0 0 0 0 0 0 0) :: First10Slot3Tail1
theorem First10Slot3Horner0 : horner PinnedGamma First10Slot3Tail0 = (word 386564157 40072620 161077580 572301020 1701747314 1575461207 85940429 552111150) := by
  rw [First10Slot3Tail0]
  exact horner_step _ _ _ _ _ First10Slot3Horner1 First10Slot3Cell0
theorem First10Slot3Spine : List.ofFn First10Slot3 = First10Slot3Tail0 := by rfl
attribute [local irreducible] PinnedGamma word
theorem First10Slot3Actual : TwoFoldExtraction.batchedWord
    (LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
      (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2) PinnedGamma
    (AspisR1.childIndex (⟨3649,by omega⟩ : Fin 262144) 3) = (word 386564157 40072620 161077580 572301020 1701747314 1575461207 85940429 552111150) := by
  rw [first_batched_horner,First10Word3,First10Slot3Spine,First10Slot3Horner0]
#print axioms First10Slot3Actual
end AspisRefine.PinnedArithmetic
