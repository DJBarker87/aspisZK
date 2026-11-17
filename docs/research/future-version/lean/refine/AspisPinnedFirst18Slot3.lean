import AspisPinnedFirst18Inputs
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft OraclePortStoredDecisionDraftC4
open AspisRefine.Pinned AspisRefine.PinnedCertificates
attribute [local irreducible] proofBytes words
theorem First18Slot3Cell28 : (word 1444561054 145229240 1422002428 357055701 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 0 0 0 0 0 0 0 0) = (word 1444561054 145229240 1422002428 357055701 0 0 0 0) := by
  exact horner_zero_cell _ _
theorem First18Slot3Cell27 : (word 1625066454 1568521110 826501777 1067782761 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1444561054 145229240 1422002428 357055701 0 0 0 0) = (word 833019850 481716230 111336435 309255699 376240033 500834552 137960338 85364047) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (3997472745229328185) 833019850 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7216290368666178638) 481716230 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3893886618084254067) 111336435 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3272554356504393824) 309255699 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3589472144142908373) 376240033 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5232500228193450623) 500834552 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3347970125135108451) 137960338 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3707560027627634919) 85364047 2147483647).mpr (by norm_num)
theorem First18Slot3Cell26 : (word 1343364578 1435982024 1453104460 1095340024 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 833019850 481716230 111336435 309255699 376240033 500834552 137960338 85364047) = (word 183138348 228993366 466104469 1759132430 307931740 660534911 235720803 1473544011) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-599572557123899315) 183138348 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4548851888390709235) 228993366 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (804094676213088483) 466104469 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3998958860673739587) 1759132430 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (684126936634336950) 307931740 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4476850627608905380) 660534911 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (413960553033069191) 235720803 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2936292265038242503) 1473544011 2147483647).mpr (by norm_num)
theorem First18Slot3Cell25 : (word 1022625497 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 183138348 228993366 466104469 1759132430 307931740 660534911 235720803 1473544011) = (word 372607881 1558853767 470781335 345776324 1276778469 1286692385 266605917 1829916408) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-12726739708878358472) 372607881 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12383074368022327158) 1558853767 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3341125278099591918) 470781335 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7081787469796802661) 345776324 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-7073715841649353200) 1276778469 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8774233950859603851) 1286692385 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2797184214732683824) 266605917 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8185962539673029593) 1829916408 2147483647).mpr (by norm_num)
theorem First18Slot3Cell24 : (word 2037137830 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 372607881 1558853767 470781335 345776324 1276778469 1286692385 266605917 1829916408) = (word 1816909905 641447173 471372285 2020025077 220924808 657194621 543921543 1942784808) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-10502725309532589472) 1816909905 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14333397207613885279) 641447173 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2565938367203071823) 471372285 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10693052257812639284) 2020025077 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-6811625374225887766) 220924808 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13022805710440195299) 657194621 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-289674395017422801) 543921543 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8783446858224789092) 1942784808 2147483647).mpr (by norm_num)
theorem First18Slot3Cell23 : (word 466663410 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1816909905 641447173 471372285 2020025077 220924808 657194621 543921543 1942784808) = (word 2092553152 1622140736 1284964221 972390522 90793148 1940469928 397757064 102243588) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-13442088918965969646) 2092553152 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17631776247498316052) 1622140736 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1882882150377083348) 1284964221 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10450119786253315920) 972390522 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-5803238393131572766) 90793148 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14540687483165961266) 1940469928 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2302590126215254637) 397757064 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10594271907963160747) 102243588 2147483647).mpr (by norm_num)
theorem First18Slot3Cell22 : (word 1071279654 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 2092553152 1622140736 1284964221 972390522 90793148 1940469928 397757064 102243588) = (word 698324080 1636453950 1976804414 172487280 1539700468 394024516 2104338276 2068865271) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-1425997679997753572) 698324080 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15219627531068791047) 1636453950 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (282903628559777163) 1976804414 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11890746141932723506) 172487280 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (516353349867605423) 1539700468 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14049253318783034199) 394024516 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (752802990867917499) 2104338276 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9873908031748704993) 2068865271 2147483647).mpr (by norm_num)
theorem First18Slot3Cell21 : (word 1722349680 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 698324080 1636453950 1976804414 172487280 1539700468 394024516 2104338276 2068865271) = (word 1662343560 1118437243 769875507 1230122046 697239737 857564563 517667925 1633888813) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-801346515639254437) 1662343560 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (29167703741754310509) 1118437243 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3526001916729728531) 769875507 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13991960002105397569) 1230122046 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (189511030203513387) 697239737 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21901376929171947776) 857564563 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6851324717588112708) 517667925 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11666481071768458425) 1633888813 2147483647).mpr (by norm_num)
theorem First18Slot3Cell20 : (word 2041409985 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1662343560 1118437243 769875507 1230122046 697239737 857564563 517667925 1633888813) = (word 1171222296 499859247 944395825 208167728 680213869 1857326174 755165668 565960290) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-8935437434736244451) 1171222296 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17383238658862082112) 499859247 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-340021199533091545) 944395825 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11055208133068613819) 208167728 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3779262390563994708) 680213869 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14830078393622888680) 1857326174 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (41148428836571478) 755165668 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10033983312424083726) 565960290 2147483647).mpr (by norm_num)
theorem First18Slot3Cell19 : (word 1381023048 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1171222296 499859247 944395825 208167728 680213869 1857326174 755165668 565960290) = (word 640404379 1069715201 289047830 775977127 1741077143 714674489 400654438 722816281) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-649705057747191239) 640404379 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13792308092948598969) 1069715201 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (926096499082147166) 289047830 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9661421131392348668) 775977127 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1404913228429408337) 1741077143 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11710670037274574978) 714674489 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2217438668083537653) 400654438 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7890662646382511450) 722816281 2147483647).mpr (by norm_num)
theorem First18Slot3Cell18 : (word 836453266 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 640404379 1069715201 289047830 775977127 1741077143 714674489 400654438 722816281) = (word 1833710075 483735417 2095789674 805245037 1938859515 1809932448 1609960721 906726116) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4166721303934236701) 1833710075 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12336192733053930394) 483735417 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1485518731121522582) 2095789674 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9225393111829623835) 805245037 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1096733352716572587) 1938859515 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10030082272184326976) 1809932448 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1502548686125780206) 1609960721 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7216995785256973319) 906726116 2147483647).mpr (by norm_num)
theorem First18Slot3Cell17 : (word 177611655 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1833710075 483735417 2095789674 805245037 1938859515 1809932448 1609960721 906726116) = (word 1762325230 1866106794 92377760 118995073 1298733053 800126963 48370184 61075818) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (2691918425266304983) 1762325230 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (27034517133238123379) 1866106794 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6067146560672360273) 92377760 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15659731024281248690) 118995073 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5598311007262258070) 1298733053 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19978655706657854696) 800126963 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7132881126278293207) 48370184 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13475020387425331739) 61075818 2147483647).mpr (by norm_num)
theorem First18Slot3Cell16 : (word 1880926914 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1762325230 1866106794 92377760 118995073 1298733053 800126963 48370184 61075818) = (word 1323247680 1778139439 620184770 800775048 1009557 139589888 401342230 1972715855) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (451998302747198497) 1323247680 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8026218833213033004) 1778139439 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2573695023393018056) 620184770 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8721220535556168649) 800775048 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1609942524932133680) 1009557 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9379467821521361002) 139589888 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1863662965844205542) 401342230 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5169701459865391394) 1972715855 2147483647).mpr (by norm_num)
theorem First18Slot3Cell15 : (word 833705350 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1323247680 1778139439 620184770 800775048 1009557 139589888 401342230 1972715855) = (word 220146196 568768982 1655941387 429345340 1738328217 1854452056 1368411715 1653135293) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-10415895351063442084) 220146196 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14866063185249107563) 568768982 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2314159577141165876) 1655941387 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8699935381650311157) 429345340 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-6749663417156237609) 1738328217 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13783763026521172595) 1854452056 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1078181635050094788) 1368411715 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7804190997040904962) 1653135293 2147483647).mpr (by norm_num)
theorem First18Slot3Cell14 : (word 1918658507 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 220146196 568768982 1655941387 429345340 1738328217 1854452056 1368411715 1653135293) = (word 1383046006 1166760233 2095721842 210826496 125227429 250514217 895485195 1638301047) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4095896855620176782) 1383046006 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (23716265967160468648) 1166760233 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1116338834476244208) 2095721842 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13566616122807310853) 210826496 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1148104723894331399) 125227429 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17355641741402131130) 250514217 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4256272555859337821) 895485195 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12066862911524062640) 1638301047 2147483647).mpr (by norm_num)
theorem First18Slot3Cell13 : (word 1028595311 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1383046006 1166760233 2095721842 210826496 125227429 250514217 895485195 1638301047) = (word 920520945 781717104 2011476555 863919304 604934976 1955432394 316046819 1122816371) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-1342881266543638595) 920520945 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19813139907785472737) 781717104 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2014149462418345412) 2011476555 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9093830569239170901) 863919304 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-814474831555083177) 604934976 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15616614910310141629) 1955432394 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4258569761486768285) 316046819 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8735205419686392665) 1122816371 2147483647).mpr (by norm_num)
theorem First18Slot3Cell12 : (word 1689050832 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 920520945 781717104 2011476555 863919304 604934976 1955432394 316046819 1122816371) = (word 1645479071 623595978 973585718 566614945 986297366 1746814863 449643061 378991385) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-5217599139815798227) 1645479071 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18337514657238184173) 623595978 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-491315403869733190) 973585718 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11647093062202575042) 566614945 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2698033850353949933) 986297366 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14166949384782613693) 1746814863 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1773704321868895447) 449643061 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11477164100514532149) 378991385 2147483647).mpr (by norm_num)
theorem First18Slot3Cell11 : (word 1060922305 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1645479071 623595978 973585718 566614945 986297366 1746814863 449643061 378991385) = (word 1074124154 2006448355 1327219470 651321123 1826279412 29819008 1627228882 274925245) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-594042654845386042) 1074124154 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13652951583609449119) 2006448355 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2119352690588310264) 1327219470 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10381481920049283462) 651321123 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2071912202492247453) 1826279412 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11722844875151322594) 29819008 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2350129072518127345) 1627228882 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8552766347187058528) 274925245 2147483647).mpr (by norm_num)
theorem First18Slot3Cell10 : (word 2007365624 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1074124154 2006448355 1327219470 651321123 1826279412 29819008 1627228882 274925245) = (word 1074135979 1261824336 738289748 2032640790 1216673640 2045357217 480615018 1629926618) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (5150936124089067888) 1074135979 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21958720947031363732) 1261824336 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6095857623109712871) 738289748 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12154601195289968717) 2032640790 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4744334559805862173) 1216673640 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16514782826018182568) 2045357217 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6564835175529686218) 480615018 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8850645570448987735) 1629926618 2147483647).mpr (by norm_num)
theorem First18Slot3Cell9 : (word 1729042163 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1074135979 1261824336 738289748 2032640790 1216673640 2045357217 480615018 1629926618) = (word 328424154 43763877 27269030 1623667396 246202928 1663496039 232785631 2126588649) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-14214708304472641883) 328424154 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20711615327291500497) 43763877 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2987976851981405726) 27269030 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15015541663181527957) 1623667396 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-6926633940372589585) 246202928 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16915004512499571052) 1663496039 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2051260960449028909) 232785631 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13854704655150715378) 2126588649 2147483647).mpr (by norm_num)
theorem First18Slot3Cell8 : (word 282080473 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 328424154 43763877 27269030 1623667396 246202928 1663496039 232785631 2126588649) = (word 836736933 1051982105 1046506395 106863185 211914746 1706644870 987091972 186225838) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-18018396000263340274) 836736933 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12966390634675976684) 1051982105 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-6183406301217805785) 1046506395 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8961729967362780790) 106863185 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-9927168694815140186) 211914746 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10635835197129829887) 1706644870 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4878369979210351790) 987091972 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9641560970106907503) 186225838 2147483647).mpr (by norm_num)
theorem First18Slot3Cell7 : (word 473397980 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 836736933 1051982105 1046506395 106863185 211914746 1706644870 987091972 186225838) = (word 232474177 1118374055 1874036978 258949022 1718722612 943034029 2126066498 909893791) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1331859477529614330) 232474177 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13700552733158064230) 1118374055 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (230261552216763808) 1874036978 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9163964723812981986) 258949022 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1473953826930724304) 1718722612 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11680064006076610050) 943034029 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2108079845349418076) 2126066498 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7094698928025698930) 909893791 2147483647).mpr (by norm_num)
theorem First18Slot3Cell6 : (word 2031879273 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 232474177 1118374055 1874036978 258949022 1718722612 943034029 2126066498 909893791) = (word 1413697618 1304533295 1914819814 998429121 1370172021 1513758117 1113865292 2113432010) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (3790307203849621422) 1413697618 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (25915891829359910027) 1304533295 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4442307856184989179) 1914819814 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13016924929893335355) 998429121 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3643240295229580023) 1370172021 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18277501245485525131) 1513758117 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7216273533026535220) 1113865292 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10576464629828558002) 2113432010 2147483647).mpr (by norm_num)
theorem First18Slot3Cell5 : (word 2091789540 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1413697618 1304533295 1914819814 998429121 1370172021 1513758117 1113865292 2113432010) = (word 1984506270 2125509982 1014022019 1563418855 1891578973 582609630 1767310455 125349867) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-7282317927055285051) 1984506270 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (26909800302711083967) 2125509982 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1038818846298570506) 1014022019 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15649120442169831586) 1563418855 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2930155195791624801) 1891578973 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21143513749254059875) 582609630 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3400099890715941579) 1767310455 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14234822253092024593) 125349867 2147483647).mpr (by norm_num)
theorem First18Slot3Cell4 : (word 867161462 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1984506270 2125509982 1014022019 1563418855 1891578973 582609630 1767310455 125349867) = (word 2071743380 1319198035 85524819 962401135 450306233 788490779 1112731988 999170771) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (2696392069951604474) 2071743380 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (24987024121046622516) 1319198035 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5920769441016277106) 85524819 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15485066812790476538) 962401135 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5085716332141277338) 450306233 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19541726405347449045) 788490779 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5035104908510125786) 1112731988 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11608679981111673073) 999170771 2147483647).mpr (by norm_num)
theorem First18Slot3Cell3 : (word 511155426 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 2071743380 1319198035 85524819 962401135 450306233 788490779 1112731988 999170771) = (word 652887539 823574566 1271847956 2079882206 595527688 673764599 1203173167 222596456) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4576938869077614270) 652887539 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15998342277895008527) 823574566 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (670931238997957444) 1271847956 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10603204595803762447) 2079882206 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-181398958826327343) 595527688 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14747169295131206726) 673764599 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (290009462195507980) 1203173167 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8043834992201149129) 222596456 2147483647).mpr (by norm_num)
theorem First18Slot3Cell2 : (word 1111908831 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 652887539 823574566 1271847956 2079882206 595527688 673764599 1203173167 222596456) = (word 2031879242 608202038 1528812429 331944471 758471557 1838153425 832334193 1509758270) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-2599661095920355256) 2031879242 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19468205348301996534) 608202038 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1311151738547046511) 1528812429 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10411055745961431552) 331944471 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (264595579778976503) 758471557 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13024474229105461811) 1838153425 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1300014765250658396) 832334193 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10133989904526786812) 1509758270 2147483647).mpr (by norm_num)
theorem First18Slot3Cell1 : (word 1031811167 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 2031879242 608202038 1528812429 331944471 758471557 1838153425 832334193 1509758270) = (word 606374096 1382880139 667378966 1801007170 1053803732 1680415680 1404636393 207931643) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-3173906176685605243) 606374096 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19904603307086601480) 1382880139 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1668046275523327638) 667378966 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12460905813503713438) 1801007170 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (423996477225506747) 1053803732 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16895562284350761722) 1680415680 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3244130783739125092) 1404636393 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10933281675960853877) 207931643 2147483647).mpr (by norm_num)
theorem First18Slot3Cell0 : (word 418397301 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 606374096 1382880139 667378966 1801007170 1053803732 1680415680 1404636393 207931643) = (word 169369307 449647109 529195870 1792349877 598157668 2010172441 1249283996 1943887820) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4199306195960972203) 169369307 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20214904211277187443) 449647109 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-275285661891761902) 529195870 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13473858701435310207) 1792349877 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-563451832374216114) 598157668 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15278547146912051386) 2010172441 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (332775252599377140) 1249283996 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11228949090231575650) 1943887820 2147483647).mpr (by norm_num)
def First18Slot3Tail29 : List WideExact := []
theorem First18Slot3Horner29 : horner PinnedGamma First18Slot3Tail29 = (word 0 0 0 0 0 0 0 0) := by rfl
def First18Slot3Tail28 : List WideExact := (word 1444561054 145229240 1422002428 357055701 0 0 0 0) :: First18Slot3Tail29
theorem First18Slot3Horner28 : horner PinnedGamma First18Slot3Tail28 = (word 1444561054 145229240 1422002428 357055701 0 0 0 0) := by
  rw [First18Slot3Tail28]
  exact horner_step _ _ _ _ _ First18Slot3Horner29 First18Slot3Cell28
def First18Slot3Tail27 : List WideExact := (word 1625066454 1568521110 826501777 1067782761 0 0 0 0) :: First18Slot3Tail28
theorem First18Slot3Horner27 : horner PinnedGamma First18Slot3Tail27 = (word 833019850 481716230 111336435 309255699 376240033 500834552 137960338 85364047) := by
  rw [First18Slot3Tail27]
  exact horner_step _ _ _ _ _ First18Slot3Horner28 First18Slot3Cell27
def First18Slot3Tail26 : List WideExact := (word 1343364578 1435982024 1453104460 1095340024 0 0 0 0) :: First18Slot3Tail27
theorem First18Slot3Horner26 : horner PinnedGamma First18Slot3Tail26 = (word 183138348 228993366 466104469 1759132430 307931740 660534911 235720803 1473544011) := by
  rw [First18Slot3Tail26]
  exact horner_step _ _ _ _ _ First18Slot3Horner27 First18Slot3Cell26
def First18Slot3Tail25 : List WideExact := (word 1022625497 0 0 0 0 0 0 0) :: First18Slot3Tail26
theorem First18Slot3Horner25 : horner PinnedGamma First18Slot3Tail25 = (word 372607881 1558853767 470781335 345776324 1276778469 1286692385 266605917 1829916408) := by
  rw [First18Slot3Tail25]
  exact horner_step _ _ _ _ _ First18Slot3Horner26 First18Slot3Cell25
def First18Slot3Tail24 : List WideExact := (word 2037137830 0 0 0 0 0 0 0) :: First18Slot3Tail25
theorem First18Slot3Horner24 : horner PinnedGamma First18Slot3Tail24 = (word 1816909905 641447173 471372285 2020025077 220924808 657194621 543921543 1942784808) := by
  rw [First18Slot3Tail24]
  exact horner_step _ _ _ _ _ First18Slot3Horner25 First18Slot3Cell24
def First18Slot3Tail23 : List WideExact := (word 466663410 0 0 0 0 0 0 0) :: First18Slot3Tail24
theorem First18Slot3Horner23 : horner PinnedGamma First18Slot3Tail23 = (word 2092553152 1622140736 1284964221 972390522 90793148 1940469928 397757064 102243588) := by
  rw [First18Slot3Tail23]
  exact horner_step _ _ _ _ _ First18Slot3Horner24 First18Slot3Cell23
def First18Slot3Tail22 : List WideExact := (word 1071279654 0 0 0 0 0 0 0) :: First18Slot3Tail23
theorem First18Slot3Horner22 : horner PinnedGamma First18Slot3Tail22 = (word 698324080 1636453950 1976804414 172487280 1539700468 394024516 2104338276 2068865271) := by
  rw [First18Slot3Tail22]
  exact horner_step _ _ _ _ _ First18Slot3Horner23 First18Slot3Cell22
def First18Slot3Tail21 : List WideExact := (word 1722349680 0 0 0 0 0 0 0) :: First18Slot3Tail22
theorem First18Slot3Horner21 : horner PinnedGamma First18Slot3Tail21 = (word 1662343560 1118437243 769875507 1230122046 697239737 857564563 517667925 1633888813) := by
  rw [First18Slot3Tail21]
  exact horner_step _ _ _ _ _ First18Slot3Horner22 First18Slot3Cell21
def First18Slot3Tail20 : List WideExact := (word 2041409985 0 0 0 0 0 0 0) :: First18Slot3Tail21
theorem First18Slot3Horner20 : horner PinnedGamma First18Slot3Tail20 = (word 1171222296 499859247 944395825 208167728 680213869 1857326174 755165668 565960290) := by
  rw [First18Slot3Tail20]
  exact horner_step _ _ _ _ _ First18Slot3Horner21 First18Slot3Cell20
def First18Slot3Tail19 : List WideExact := (word 1381023048 0 0 0 0 0 0 0) :: First18Slot3Tail20
theorem First18Slot3Horner19 : horner PinnedGamma First18Slot3Tail19 = (word 640404379 1069715201 289047830 775977127 1741077143 714674489 400654438 722816281) := by
  rw [First18Slot3Tail19]
  exact horner_step _ _ _ _ _ First18Slot3Horner20 First18Slot3Cell19
def First18Slot3Tail18 : List WideExact := (word 836453266 0 0 0 0 0 0 0) :: First18Slot3Tail19
theorem First18Slot3Horner18 : horner PinnedGamma First18Slot3Tail18 = (word 1833710075 483735417 2095789674 805245037 1938859515 1809932448 1609960721 906726116) := by
  rw [First18Slot3Tail18]
  exact horner_step _ _ _ _ _ First18Slot3Horner19 First18Slot3Cell18
def First18Slot3Tail17 : List WideExact := (word 177611655 0 0 0 0 0 0 0) :: First18Slot3Tail18
theorem First18Slot3Horner17 : horner PinnedGamma First18Slot3Tail17 = (word 1762325230 1866106794 92377760 118995073 1298733053 800126963 48370184 61075818) := by
  rw [First18Slot3Tail17]
  exact horner_step _ _ _ _ _ First18Slot3Horner18 First18Slot3Cell17
def First18Slot3Tail16 : List WideExact := (word 1880926914 0 0 0 0 0 0 0) :: First18Slot3Tail17
theorem First18Slot3Horner16 : horner PinnedGamma First18Slot3Tail16 = (word 1323247680 1778139439 620184770 800775048 1009557 139589888 401342230 1972715855) := by
  rw [First18Slot3Tail16]
  exact horner_step _ _ _ _ _ First18Slot3Horner17 First18Slot3Cell16
def First18Slot3Tail15 : List WideExact := (word 833705350 0 0 0 0 0 0 0) :: First18Slot3Tail16
theorem First18Slot3Horner15 : horner PinnedGamma First18Slot3Tail15 = (word 220146196 568768982 1655941387 429345340 1738328217 1854452056 1368411715 1653135293) := by
  rw [First18Slot3Tail15]
  exact horner_step _ _ _ _ _ First18Slot3Horner16 First18Slot3Cell15
def First18Slot3Tail14 : List WideExact := (word 1918658507 0 0 0 0 0 0 0) :: First18Slot3Tail15
theorem First18Slot3Horner14 : horner PinnedGamma First18Slot3Tail14 = (word 1383046006 1166760233 2095721842 210826496 125227429 250514217 895485195 1638301047) := by
  rw [First18Slot3Tail14]
  exact horner_step _ _ _ _ _ First18Slot3Horner15 First18Slot3Cell14
def First18Slot3Tail13 : List WideExact := (word 1028595311 0 0 0 0 0 0 0) :: First18Slot3Tail14
theorem First18Slot3Horner13 : horner PinnedGamma First18Slot3Tail13 = (word 920520945 781717104 2011476555 863919304 604934976 1955432394 316046819 1122816371) := by
  rw [First18Slot3Tail13]
  exact horner_step _ _ _ _ _ First18Slot3Horner14 First18Slot3Cell13
def First18Slot3Tail12 : List WideExact := (word 1689050832 0 0 0 0 0 0 0) :: First18Slot3Tail13
theorem First18Slot3Horner12 : horner PinnedGamma First18Slot3Tail12 = (word 1645479071 623595978 973585718 566614945 986297366 1746814863 449643061 378991385) := by
  rw [First18Slot3Tail12]
  exact horner_step _ _ _ _ _ First18Slot3Horner13 First18Slot3Cell12
def First18Slot3Tail11 : List WideExact := (word 1060922305 0 0 0 0 0 0 0) :: First18Slot3Tail12
theorem First18Slot3Horner11 : horner PinnedGamma First18Slot3Tail11 = (word 1074124154 2006448355 1327219470 651321123 1826279412 29819008 1627228882 274925245) := by
  rw [First18Slot3Tail11]
  exact horner_step _ _ _ _ _ First18Slot3Horner12 First18Slot3Cell11
def First18Slot3Tail10 : List WideExact := (word 2007365624 0 0 0 0 0 0 0) :: First18Slot3Tail11
theorem First18Slot3Horner10 : horner PinnedGamma First18Slot3Tail10 = (word 1074135979 1261824336 738289748 2032640790 1216673640 2045357217 480615018 1629926618) := by
  rw [First18Slot3Tail10]
  exact horner_step _ _ _ _ _ First18Slot3Horner11 First18Slot3Cell10
def First18Slot3Tail9 : List WideExact := (word 1729042163 0 0 0 0 0 0 0) :: First18Slot3Tail10
theorem First18Slot3Horner9 : horner PinnedGamma First18Slot3Tail9 = (word 328424154 43763877 27269030 1623667396 246202928 1663496039 232785631 2126588649) := by
  rw [First18Slot3Tail9]
  exact horner_step _ _ _ _ _ First18Slot3Horner10 First18Slot3Cell9
def First18Slot3Tail8 : List WideExact := (word 282080473 0 0 0 0 0 0 0) :: First18Slot3Tail9
theorem First18Slot3Horner8 : horner PinnedGamma First18Slot3Tail8 = (word 836736933 1051982105 1046506395 106863185 211914746 1706644870 987091972 186225838) := by
  rw [First18Slot3Tail8]
  exact horner_step _ _ _ _ _ First18Slot3Horner9 First18Slot3Cell8
def First18Slot3Tail7 : List WideExact := (word 473397980 0 0 0 0 0 0 0) :: First18Slot3Tail8
theorem First18Slot3Horner7 : horner PinnedGamma First18Slot3Tail7 = (word 232474177 1118374055 1874036978 258949022 1718722612 943034029 2126066498 909893791) := by
  rw [First18Slot3Tail7]
  exact horner_step _ _ _ _ _ First18Slot3Horner8 First18Slot3Cell7
def First18Slot3Tail6 : List WideExact := (word 2031879273 0 0 0 0 0 0 0) :: First18Slot3Tail7
theorem First18Slot3Horner6 : horner PinnedGamma First18Slot3Tail6 = (word 1413697618 1304533295 1914819814 998429121 1370172021 1513758117 1113865292 2113432010) := by
  rw [First18Slot3Tail6]
  exact horner_step _ _ _ _ _ First18Slot3Horner7 First18Slot3Cell6
def First18Slot3Tail5 : List WideExact := (word 2091789540 0 0 0 0 0 0 0) :: First18Slot3Tail6
theorem First18Slot3Horner5 : horner PinnedGamma First18Slot3Tail5 = (word 1984506270 2125509982 1014022019 1563418855 1891578973 582609630 1767310455 125349867) := by
  rw [First18Slot3Tail5]
  exact horner_step _ _ _ _ _ First18Slot3Horner6 First18Slot3Cell5
def First18Slot3Tail4 : List WideExact := (word 867161462 0 0 0 0 0 0 0) :: First18Slot3Tail5
theorem First18Slot3Horner4 : horner PinnedGamma First18Slot3Tail4 = (word 2071743380 1319198035 85524819 962401135 450306233 788490779 1112731988 999170771) := by
  rw [First18Slot3Tail4]
  exact horner_step _ _ _ _ _ First18Slot3Horner5 First18Slot3Cell4
def First18Slot3Tail3 : List WideExact := (word 511155426 0 0 0 0 0 0 0) :: First18Slot3Tail4
theorem First18Slot3Horner3 : horner PinnedGamma First18Slot3Tail3 = (word 652887539 823574566 1271847956 2079882206 595527688 673764599 1203173167 222596456) := by
  rw [First18Slot3Tail3]
  exact horner_step _ _ _ _ _ First18Slot3Horner4 First18Slot3Cell3
def First18Slot3Tail2 : List WideExact := (word 1111908831 0 0 0 0 0 0 0) :: First18Slot3Tail3
theorem First18Slot3Horner2 : horner PinnedGamma First18Slot3Tail2 = (word 2031879242 608202038 1528812429 331944471 758471557 1838153425 832334193 1509758270) := by
  rw [First18Slot3Tail2]
  exact horner_step _ _ _ _ _ First18Slot3Horner3 First18Slot3Cell2
def First18Slot3Tail1 : List WideExact := (word 1031811167 0 0 0 0 0 0 0) :: First18Slot3Tail2
theorem First18Slot3Horner1 : horner PinnedGamma First18Slot3Tail1 = (word 606374096 1382880139 667378966 1801007170 1053803732 1680415680 1404636393 207931643) := by
  rw [First18Slot3Tail1]
  exact horner_step _ _ _ _ _ First18Slot3Horner2 First18Slot3Cell1
def First18Slot3Tail0 : List WideExact := (word 418397301 0 0 0 0 0 0 0) :: First18Slot3Tail1
theorem First18Slot3Horner0 : horner PinnedGamma First18Slot3Tail0 = (word 169369307 449647109 529195870 1792349877 598157668 2010172441 1249283996 1943887820) := by
  rw [First18Slot3Tail0]
  exact horner_step _ _ _ _ _ First18Slot3Horner1 First18Slot3Cell0
theorem First18Slot3Spine : List.ofFn First18Slot3 = First18Slot3Tail0 := by rfl
attribute [local irreducible] PinnedGamma word
theorem First18Slot3Actual : TwoFoldExtraction.batchedWord
    (LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
      (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2) PinnedGamma
    (AspisR1.childIndex (⟨121402,by omega⟩ : Fin 262144) 3) = (word 169369307 449647109 529195870 1792349877 598157668 2010172441 1249283996 1943887820) := by
  rw [first_batched_horner,First18Word3,First18Slot3Spine,First18Slot3Horner0]
#print axioms First18Slot3Actual
end AspisRefine.PinnedArithmetic
