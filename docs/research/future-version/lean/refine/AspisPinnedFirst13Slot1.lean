import AspisPinnedFirst13Inputs
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft OraclePortStoredDecisionDraftC4
open AspisRefine.Pinned AspisRefine.PinnedCertificates
attribute [local irreducible] proofBytes words
theorem First13Slot1Cell28 : (word 117549073 396073755 255456552 50951543 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 0 0 0 0 0 0 0 0) = (word 117549073 396073755 255456552 50951543 0 0 0 0) := by
  exact horner_zero_cell _ _
theorem First13Slot1Cell27 : (word 601018303 842989318 1676370039 384343995 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 117549073 396073755 255456552 50951543 0 0 0 0) = (word 426835288 669693892 570946995 2085894610 927861222 1727663760 489774080 950125701) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (249958341646806469) 426835288 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1654346964092837931) 669693892 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (140050601183860516) 570946995 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1046687635474944027) 2085894610 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-201964339934456603) 927861222 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1463645027113253829) 1727663760 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (351664064879829707) 489774080 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (845352145408175597) 950125701 2147483647).mpr (by norm_num)
theorem First13Slot1Cell26 : (word 1302712426 1364074865 1468374842 990074385 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 426835288 669693892 570946995 2085894610 927861222 1727663760 489774080 950125701) = (word 618020973 1373136948 310812089 505399800 1657853350 1050651909 1041195252 2026135420) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-11416184295611228493) 618020973 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16411992472610287563) 1373136948 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2763443372533608464) 310812089 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11608985052144794922) 505399800 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-5333300164224862684) 1657853350 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12208284641203230877) 1050651909 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2270379537314126521) 1041195252 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11262542623680442826) 2026135420 2147483647).mpr (by norm_num)
theorem First13Slot1Cell25 : (word 1746123903 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 618020973 1373136948 310812089 505399800 1657853350 1050651909 1041195252 2026135420) = (word 674583602 444452244 2000972290 1793735 454521107 529817235 235385977 1506969588) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-9213158765016333729) 674583602 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18997358481812845514) 444452244 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-739683532421714299) 2000972290 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12268549555344512289) 1793735 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4559226007543697184) 454521107 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16076336643834847375) 529817235 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1138322646332567460) 235385977 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9733425447058432563) 1506969588 2147483647).mpr (by norm_num)
theorem First13Slot1Cell24 : (word 1191732144 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 674583602 444452244 2000972290 1793735 454521107 529817235 235385977 1506969588) = (word 1189028885 433561006 756902558 1587602733 390241817 707135147 1423251015 1901797199) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-2320936292968668516) 1189028885 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14456481068004942795) 433561006 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1347332114910546887) 756902558 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6768720879707897246) 1587602733 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1786051276109953422) 390241817 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10733976094298900963) 707135147 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3683990257773363977) 1423251015 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7322453992282125590) 1901797199 2147483647).mpr (by norm_num)
theorem First13Slot1Cell23 : (word 358211703 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1189028885 433561006 756902558 1587602733 390241817 707135147 1423251015 1901797199) = (word 586125455 1841137993 1181699726 1243278676 1921179885 2072627514 587224429 446670118) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-9421262276382578479) 586125455 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21541428786535889554) 1841137993 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-731927672711547075) 1181699726 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10943206201803851059) 1243278676 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3358362470753666386) 1921179885 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16329675093645752130) 2072627514 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (74408880879149174) 587224429 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10653851563613452810) 446670118 2147483647).mpr (by norm_num)
theorem First13Slot1Cell22 : (word 1295208832 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 586125455 1841137993 1181699726 1243278676 1921179885 2072627514 587224429 446670118) = (word 694394560 2106556634 1525301331 1106579413 742152017 283417482 1003758764 627170584) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4544085182440584819) 694394560 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19485346222820805257) 2106556634 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (412986567409520163) 1525301331 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14943264331690854489) 1106579413 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1790647176377948273) 742152017 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15479572689949008085) 283417482 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1765909064158583500) 1003758764 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12277025931622635778) 627170584 2147483647).mpr (by norm_num)
theorem First13Slot1Cell21 : (word 2024959598 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 694394560 2106556634 1525301331 1106579413 742152017 283417482 1003758764 627170584) = (word 23883043 820278233 1304730970 260523334 499031106 1137788547 1622795673 1183986494) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-1483593250066793078) 23883043 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19693212841743729242) 820278233 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1441315309192705044) 1304730970 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10938051232898465274) 260523334 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1144760621183230029) 499031106 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15001786548900277180) 1137788547 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2764745584928436909) 1622795673 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9371607087524932928) 1183986494 2147483647).mpr (by norm_num)
theorem First13Slot1Cell20 : (word 1227628307 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 23883043 820278233 1304730970 260523334 499031106 1137788547 1622795673 1183986494) = (word 834243602 1710039107 200494244 26075499 1357657240 633904944 1808889016 1624610406) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-1840147864055147126) 834243602 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19655705118740771051) 1710039107 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-175350820637688339) 200494244 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9802812435360953719) 26075499 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-890481297193732956) 1357657240 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14538803357016929774) 633904944 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2919929283944520779) 1808889016 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8531092766750181133) 1624610406 2147483647).mpr (by norm_num)
theorem First13Slot1Cell19 : (word 1362380724 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 834243602 1710039107 200494244 26075499 1357657240 633904944 1808889016 1624610406) = (word 591396290 169889890 299650248 1042792399 642884775 692464457 1354848009 779228411) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-3400603011563472229) 591396290 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20170706508608623351) 169889890 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1032197940899616682) 299650248 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11785509215635417964) 1042792399 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-819410449017608300) 642884775 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17317951630017738948) 692464457 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2960169197140185762) 1354848009 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8069246759458218656) 779228411 2147483647).mpr (by norm_num)
theorem First13Slot1Cell18 : (word 569670579 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 591396290 169889890 299650248 1042792399 642884775 692464457 1354848009 779228411) = (word 1551211194 1026988525 380225545 1132205571 610299258 1997141370 1021110751 677663248) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-3303414706116114668) 1551211194 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14982099466685800894) 1026988525 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (668338574656860992) 380225545 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7937444699720984117) 1132205571 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (346278279092893941) 610299258 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10863572913311949173) 1997141370 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (966676334355432413) 1021110751 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6958885409052849981) 677663248 2147483647).mpr (by norm_num)
theorem First13Slot1Cell17 : (word 1688833792 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1551211194 1026988525 380225545 1132205571 610299258 1997141370 1021110751 677663248) = (word 2012147241 1641583015 1229524661 549895497 1820613165 1674340044 334814312 1756355949) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-5316914904446148086) 2012147241 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16763311140293973071) 1641583015 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-780385353395468442) 1229524661 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12389213939008279655) 549895497 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-691007558010125925) 1820613165 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14717115840165118214) 1674340044 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-311707663344095912) 334814312 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10009103092066347253) 1756355949 2147483647).mpr (by norm_num)
theorem First13Slot1Cell16 : (word 216005189 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 2012147241 1641583015 1229524661 549895497 1820613165 1674340044 334814312 1756355949) = (word 1118954460 460127692 151969043 862824166 1893039550 800008556 1424194174 162619762) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-6750479858845946061) 1118954460 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20414337328207652480) 460127692 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1618848693817983092) 151969043 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14940459726394051830) 862824166 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2311006102395146916) 1893039550 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18259837534645204588) 800008556 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2802857039290170173) 1424194174 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12274224145751066055) 162619762 2147483647).mpr (by norm_num)
theorem First13Slot1Cell15 : (word 1435662574 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1118954460 460127692 151969043 862824166 1893039550 800008556 1424194174 162619762) = (word 834239770 211946803 943620872 2008131208 534356416 1542612909 1045695042 525411141) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1903077932673748610) 834239770 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15839149909384240983) 211946803 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4689971247232205575) 943620872 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10180944613491978280) 2008131208 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5055805827802593413) 534356416 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11862790458884240775) 1542612909 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3776604335815894781) 1045695042 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7335401726011767105) 525411141 2147483647).mpr (by norm_num)
theorem First13Slot1Cell14 : (word 910344905 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 834239770 211946803 943620872 2008131208 534356416 1542612909 1045695042 525411141) = (word 1251243294 1724095931 258707409 1449416910 1594517253 842631251 1489344957 965483474) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-5796644871998007111) 1251243294 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18204440085338606107) 1724095931 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-358767106811969182) 258707409 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10927595447595244665) 1449416910 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-877205503658995062) 1594517253 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12763809877750789478) 842631251 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-224645973605757341) 1489344957 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10761543593389374989) 965483474 2147483647).mpr (by norm_num)
theorem First13Slot1Cell13 : (word 54345270 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1251243294 1724095931 258707409 1449416910 1594517253 842631251 1489344957 965483474) = (word 240072527 1330481993 1203557476 1017168517 408993970 1587240170 952507166 7400480) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-5138142813217887579) 240072527 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21388888463471040973) 1330481993 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1473286195224543338) 1203557476 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13815819553464743204) 1017168517 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-572690000122612291) 408993970 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17355343463702739724) 1587240170 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1479375767106650694) 952507166 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10649738193539824433) 7400480 2147483647).mpr (by norm_num)
theorem First13Slot1Cell12 : (word 1709584312 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 240072527 1330481993 1203557476 1017168517 408993970 1587240170 952507166 7400480) = (word 193543440 495359283 2049282948 178583468 1661585137 1374399073 510713154 374659483) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-1285254170668596024) 193543440 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15838946375462558097) 495359283 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-720404270299194559) 2049282948 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10293564473791793910) 178583468 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-597203234790233779) 1661585137 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11957565053861367359) 1374399073 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (986407231057560821) 510713154 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8848115436173079905) 374659483 2147483647).mpr (by norm_num)
theorem First13Slot1Cell11 : (word 601325324 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 193543440 495359283 2049282948 178583468 1661585137 1374399073 510713154 374659483) = (word 891999216 398657777 2139624568 304039574 1938870468 1748938966 2134930529 1017169506) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (2868323331139840561) 891999216 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16070083873550776486) 398657777 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3709188872405824823) 2139624568 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9618087077734950938) 304039574 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2427973065815951229) 1938870468 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10824272504182250456) 1748938966 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5693523213166414332) 2134930529 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8740726954371984555) 1017169506 2147483647).mpr (by norm_num)
theorem First13Slot1Cell10 : (word 1078473526 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 891999216 398657777 2139624568 304039574 1938870468 1748938966 2134930529 1017169506) = (word 357262590 1452395829 642059344 1174029143 422850067 2033700555 1987350206 818563459) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (4167198036757425131) 357262590 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (28007549377803727270) 1452395829 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5537284138447685411) 642059344 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14848200721821299598) 1174029143 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5574098830493602653) 422850067 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19896956590916857236) 2033700555 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8041239379873897860) 1987350206 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12533059867196099177) 818563459 2147483647).mpr (by norm_num)
theorem First13Slot1Cell9 : (word 551661074 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 357262590 1452395829 642059344 1174029143 422850067 2033700555 1987350206 818563459) = (word 523502940 649564217 1319463001 1834304922 1086201899 1108700949 718972440 252678556) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-5380818210326247252) 523502940 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22417315943944483852) 649564217 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2495741489621321811) 1319463001 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13779946295225277773) 1834304922 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2098734308985501788) 1086201899 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17768527198171984993) 1108700949 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-31046533290442903) 718972440 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11189652684715871728) 252678556 2147483647).mpr (by norm_num)
theorem First13Slot1Cell8 : (word 1205492122 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 523502940 649564217 1319463001 1834304922 1086201899 1108700949 718972440 252678556) = (word 707795693 86322290 1875123971 482131551 39230868 1507055026 442037055 770411861) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-3263839106638605394) 707795693 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17513553036357395722) 86322290 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1323494220765864205) 1875123971 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10606854098782683943) 482131551 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-226034097747873995) 39230868 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11710113642233886991) 1507055026 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1477184401268337785) 442037055 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10306579595379009089) 770411861 2147483647).mpr (by norm_num)
theorem First13Slot1Cell7 : (word 616995589 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 707795693 86322290 1875123971 482131551 39230868 1507055026 442037055 770411861) = (word 656307258 854625194 556431378 309995108 2044227125 1579938328 456104419 1773766138) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-1611203243204493861) 656307258 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14198425315844991605) 854625194 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (176881884893128140) 556431378 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7715393728010320627) 309995108 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-440521760223099232) 2044227125 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10298802651664649522) 1579938328 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2206444707212549720) 456104419 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8247188069339478596) 1773766138 2147483647).mpr (by norm_num)
theorem First13Slot1Cell6 : (word 1079973924 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 656307258 854625194 556431378 309995108 2044227125 1579938328 456104419 1773766138) = (word 1650365922 2047168475 210190937 185877666 1608995749 869015265 1978857199 602657889) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-8110370478310671398) 1650365922 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16202157942010678844) 2047168475 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (90581579847672682) 210190937 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11872615053478609830) 185877666 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3534909311446393285) 1608995749 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13713771708084250995) 869015265 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1766800401843689402) 1978857199 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9724244494001695406) 602657889 2147483647).mpr (by norm_num)
theorem First13Slot1Cell5 : (word 972301364 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1650365922 2047168475 210190937 185877666 1608995749 869015265 1978857199 602657889) = (word 1414249795 1269347380 702787677 477852712 1090562107 1843665750 1136801617 307686933) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (2492512529500954466) 1414249795 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20680143564828275246) 1269347380 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3926079077876447263) 702787677 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13431622195762563507) 477852712 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4167256895722521624) 1090562107 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18171803002653224504) 1843665750 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4485025776206754036) 1136801617 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8375248863558186276) 307686933 2147483647).mpr (by norm_num)
theorem First13Slot1Cell4 : (word 35816978 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1414249795 1269347380 702787677 477852712 1090562107 1843665750 1136801617 307686933) = (word 793655594 20617365 947199845 1227566457 721656438 791667383 852068806 1827382648) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (260171351184480316) 793655594 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16837530748346220174) 20617365 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1725822596748831329) 947199845 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12284160096236664939) 1227566457 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2395328832820724914) 721656438 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14591385099861875667) 791667383 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2566698972874541962) 852068806 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9061664795633689913) 1827382648 2147483647).mpr (by norm_num)
theorem First13Slot1Cell3 : (word 1152710710 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 793655594 20617365 947199845 1227566457 721656438 791667383 852068806 1827382648) = (word 746516701 7609617 916398277 427578185 892371738 1010636206 1690576470 1913715901) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-8783130318593403430) 746516701 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17922973817236208025) 7609617 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-339221757971304050) 916398277 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9254269821541992585) 427578185 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3453078874415948547) 892371738 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13057888232011674968) 1010636206 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (664546686782292725) 1690576470 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9580891964646401990) 1913715901 2147483647).mpr (by norm_num)
theorem First13Slot1Cell2 : (word 546563623 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 746516701 7609617 916398277 427578185 892371738 1010636206 1690576470 1913715901) = (word 1307600487 443281976 512412029 1179853987 872243222 2121808410 204978953 2062801907) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4637889221738457662) 1307600487 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20919675047482275575) 443281976 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (954871568994534457) 512412029 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10228768119999651791) 1179853987 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-523026614234008587) 872243222 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15659389140445008686) 2121808410 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2985170892098425040) 204978953 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9216604733830328729) 2062801907 2147483647).mpr (by norm_num)
theorem First13Slot1Cell1 : (word 1635880475 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1307600487 443281976 512412029 1179853987 872243222 2121808410 204978953 2062801907) = (word 2139192392 1404794325 1805814657 1374588232 1697694584 819389618 984482142 1213552058) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-14178093719365425527) 2139192392 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16170040122256681519) 1404794325 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3247058273185937382) 1805814657 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12121578814605987291) 1374588232 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-6702261898987490598) 1697694584 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14249181888523034066) 819389618 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2031671407710968286) 984482142 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11433123983457786456) 1213552058 2147483647).mpr (by norm_num)
theorem First13Slot1Cell0 : (word 905177606 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 2139192392 1404794325 1805814657 1374588232 1697694584 819389618 984482142 1213552058) = (word 769712434 19847638 868406952 1550210349 300374517 1406177396 1834642299 1188391375) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-2139994936961501872) 769712434 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (25061617460294539576) 19847638 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4755435044162859187) 868406952 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14869341725892103713) 1550210349 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1539479162957115820) 300374517 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19427751631978370582) 1406177396 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4840203878307902442) 1834642299 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13042228135042928390) 1188391375 2147483647).mpr (by norm_num)
def First13Slot1Tail29 : List WideExact := []
theorem First13Slot1Horner29 : horner PinnedGamma First13Slot1Tail29 = (word 0 0 0 0 0 0 0 0) := by rfl
def First13Slot1Tail28 : List WideExact := (word 117549073 396073755 255456552 50951543 0 0 0 0) :: First13Slot1Tail29
theorem First13Slot1Horner28 : horner PinnedGamma First13Slot1Tail28 = (word 117549073 396073755 255456552 50951543 0 0 0 0) := by
  rw [First13Slot1Tail28]
  exact horner_step _ _ _ _ _ First13Slot1Horner29 First13Slot1Cell28
def First13Slot1Tail27 : List WideExact := (word 601018303 842989318 1676370039 384343995 0 0 0 0) :: First13Slot1Tail28
theorem First13Slot1Horner27 : horner PinnedGamma First13Slot1Tail27 = (word 426835288 669693892 570946995 2085894610 927861222 1727663760 489774080 950125701) := by
  rw [First13Slot1Tail27]
  exact horner_step _ _ _ _ _ First13Slot1Horner28 First13Slot1Cell27
def First13Slot1Tail26 : List WideExact := (word 1302712426 1364074865 1468374842 990074385 0 0 0 0) :: First13Slot1Tail27
theorem First13Slot1Horner26 : horner PinnedGamma First13Slot1Tail26 = (word 618020973 1373136948 310812089 505399800 1657853350 1050651909 1041195252 2026135420) := by
  rw [First13Slot1Tail26]
  exact horner_step _ _ _ _ _ First13Slot1Horner27 First13Slot1Cell26
def First13Slot1Tail25 : List WideExact := (word 1746123903 0 0 0 0 0 0 0) :: First13Slot1Tail26
theorem First13Slot1Horner25 : horner PinnedGamma First13Slot1Tail25 = (word 674583602 444452244 2000972290 1793735 454521107 529817235 235385977 1506969588) := by
  rw [First13Slot1Tail25]
  exact horner_step _ _ _ _ _ First13Slot1Horner26 First13Slot1Cell25
def First13Slot1Tail24 : List WideExact := (word 1191732144 0 0 0 0 0 0 0) :: First13Slot1Tail25
theorem First13Slot1Horner24 : horner PinnedGamma First13Slot1Tail24 = (word 1189028885 433561006 756902558 1587602733 390241817 707135147 1423251015 1901797199) := by
  rw [First13Slot1Tail24]
  exact horner_step _ _ _ _ _ First13Slot1Horner25 First13Slot1Cell24
def First13Slot1Tail23 : List WideExact := (word 358211703 0 0 0 0 0 0 0) :: First13Slot1Tail24
theorem First13Slot1Horner23 : horner PinnedGamma First13Slot1Tail23 = (word 586125455 1841137993 1181699726 1243278676 1921179885 2072627514 587224429 446670118) := by
  rw [First13Slot1Tail23]
  exact horner_step _ _ _ _ _ First13Slot1Horner24 First13Slot1Cell23
def First13Slot1Tail22 : List WideExact := (word 1295208832 0 0 0 0 0 0 0) :: First13Slot1Tail23
theorem First13Slot1Horner22 : horner PinnedGamma First13Slot1Tail22 = (word 694394560 2106556634 1525301331 1106579413 742152017 283417482 1003758764 627170584) := by
  rw [First13Slot1Tail22]
  exact horner_step _ _ _ _ _ First13Slot1Horner23 First13Slot1Cell22
def First13Slot1Tail21 : List WideExact := (word 2024959598 0 0 0 0 0 0 0) :: First13Slot1Tail22
theorem First13Slot1Horner21 : horner PinnedGamma First13Slot1Tail21 = (word 23883043 820278233 1304730970 260523334 499031106 1137788547 1622795673 1183986494) := by
  rw [First13Slot1Tail21]
  exact horner_step _ _ _ _ _ First13Slot1Horner22 First13Slot1Cell21
def First13Slot1Tail20 : List WideExact := (word 1227628307 0 0 0 0 0 0 0) :: First13Slot1Tail21
theorem First13Slot1Horner20 : horner PinnedGamma First13Slot1Tail20 = (word 834243602 1710039107 200494244 26075499 1357657240 633904944 1808889016 1624610406) := by
  rw [First13Slot1Tail20]
  exact horner_step _ _ _ _ _ First13Slot1Horner21 First13Slot1Cell20
def First13Slot1Tail19 : List WideExact := (word 1362380724 0 0 0 0 0 0 0) :: First13Slot1Tail20
theorem First13Slot1Horner19 : horner PinnedGamma First13Slot1Tail19 = (word 591396290 169889890 299650248 1042792399 642884775 692464457 1354848009 779228411) := by
  rw [First13Slot1Tail19]
  exact horner_step _ _ _ _ _ First13Slot1Horner20 First13Slot1Cell19
def First13Slot1Tail18 : List WideExact := (word 569670579 0 0 0 0 0 0 0) :: First13Slot1Tail19
theorem First13Slot1Horner18 : horner PinnedGamma First13Slot1Tail18 = (word 1551211194 1026988525 380225545 1132205571 610299258 1997141370 1021110751 677663248) := by
  rw [First13Slot1Tail18]
  exact horner_step _ _ _ _ _ First13Slot1Horner19 First13Slot1Cell18
def First13Slot1Tail17 : List WideExact := (word 1688833792 0 0 0 0 0 0 0) :: First13Slot1Tail18
theorem First13Slot1Horner17 : horner PinnedGamma First13Slot1Tail17 = (word 2012147241 1641583015 1229524661 549895497 1820613165 1674340044 334814312 1756355949) := by
  rw [First13Slot1Tail17]
  exact horner_step _ _ _ _ _ First13Slot1Horner18 First13Slot1Cell17
def First13Slot1Tail16 : List WideExact := (word 216005189 0 0 0 0 0 0 0) :: First13Slot1Tail17
theorem First13Slot1Horner16 : horner PinnedGamma First13Slot1Tail16 = (word 1118954460 460127692 151969043 862824166 1893039550 800008556 1424194174 162619762) := by
  rw [First13Slot1Tail16]
  exact horner_step _ _ _ _ _ First13Slot1Horner17 First13Slot1Cell16
def First13Slot1Tail15 : List WideExact := (word 1435662574 0 0 0 0 0 0 0) :: First13Slot1Tail16
theorem First13Slot1Horner15 : horner PinnedGamma First13Slot1Tail15 = (word 834239770 211946803 943620872 2008131208 534356416 1542612909 1045695042 525411141) := by
  rw [First13Slot1Tail15]
  exact horner_step _ _ _ _ _ First13Slot1Horner16 First13Slot1Cell15
def First13Slot1Tail14 : List WideExact := (word 910344905 0 0 0 0 0 0 0) :: First13Slot1Tail15
theorem First13Slot1Horner14 : horner PinnedGamma First13Slot1Tail14 = (word 1251243294 1724095931 258707409 1449416910 1594517253 842631251 1489344957 965483474) := by
  rw [First13Slot1Tail14]
  exact horner_step _ _ _ _ _ First13Slot1Horner15 First13Slot1Cell14
def First13Slot1Tail13 : List WideExact := (word 54345270 0 0 0 0 0 0 0) :: First13Slot1Tail14
theorem First13Slot1Horner13 : horner PinnedGamma First13Slot1Tail13 = (word 240072527 1330481993 1203557476 1017168517 408993970 1587240170 952507166 7400480) := by
  rw [First13Slot1Tail13]
  exact horner_step _ _ _ _ _ First13Slot1Horner14 First13Slot1Cell13
def First13Slot1Tail12 : List WideExact := (word 1709584312 0 0 0 0 0 0 0) :: First13Slot1Tail13
theorem First13Slot1Horner12 : horner PinnedGamma First13Slot1Tail12 = (word 193543440 495359283 2049282948 178583468 1661585137 1374399073 510713154 374659483) := by
  rw [First13Slot1Tail12]
  exact horner_step _ _ _ _ _ First13Slot1Horner13 First13Slot1Cell12
def First13Slot1Tail11 : List WideExact := (word 601325324 0 0 0 0 0 0 0) :: First13Slot1Tail12
theorem First13Slot1Horner11 : horner PinnedGamma First13Slot1Tail11 = (word 891999216 398657777 2139624568 304039574 1938870468 1748938966 2134930529 1017169506) := by
  rw [First13Slot1Tail11]
  exact horner_step _ _ _ _ _ First13Slot1Horner12 First13Slot1Cell11
def First13Slot1Tail10 : List WideExact := (word 1078473526 0 0 0 0 0 0 0) :: First13Slot1Tail11
theorem First13Slot1Horner10 : horner PinnedGamma First13Slot1Tail10 = (word 357262590 1452395829 642059344 1174029143 422850067 2033700555 1987350206 818563459) := by
  rw [First13Slot1Tail10]
  exact horner_step _ _ _ _ _ First13Slot1Horner11 First13Slot1Cell10
def First13Slot1Tail9 : List WideExact := (word 551661074 0 0 0 0 0 0 0) :: First13Slot1Tail10
theorem First13Slot1Horner9 : horner PinnedGamma First13Slot1Tail9 = (word 523502940 649564217 1319463001 1834304922 1086201899 1108700949 718972440 252678556) := by
  rw [First13Slot1Tail9]
  exact horner_step _ _ _ _ _ First13Slot1Horner10 First13Slot1Cell9
def First13Slot1Tail8 : List WideExact := (word 1205492122 0 0 0 0 0 0 0) :: First13Slot1Tail9
theorem First13Slot1Horner8 : horner PinnedGamma First13Slot1Tail8 = (word 707795693 86322290 1875123971 482131551 39230868 1507055026 442037055 770411861) := by
  rw [First13Slot1Tail8]
  exact horner_step _ _ _ _ _ First13Slot1Horner9 First13Slot1Cell8
def First13Slot1Tail7 : List WideExact := (word 616995589 0 0 0 0 0 0 0) :: First13Slot1Tail8
theorem First13Slot1Horner7 : horner PinnedGamma First13Slot1Tail7 = (word 656307258 854625194 556431378 309995108 2044227125 1579938328 456104419 1773766138) := by
  rw [First13Slot1Tail7]
  exact horner_step _ _ _ _ _ First13Slot1Horner8 First13Slot1Cell7
def First13Slot1Tail6 : List WideExact := (word 1079973924 0 0 0 0 0 0 0) :: First13Slot1Tail7
theorem First13Slot1Horner6 : horner PinnedGamma First13Slot1Tail6 = (word 1650365922 2047168475 210190937 185877666 1608995749 869015265 1978857199 602657889) := by
  rw [First13Slot1Tail6]
  exact horner_step _ _ _ _ _ First13Slot1Horner7 First13Slot1Cell6
def First13Slot1Tail5 : List WideExact := (word 972301364 0 0 0 0 0 0 0) :: First13Slot1Tail6
theorem First13Slot1Horner5 : horner PinnedGamma First13Slot1Tail5 = (word 1414249795 1269347380 702787677 477852712 1090562107 1843665750 1136801617 307686933) := by
  rw [First13Slot1Tail5]
  exact horner_step _ _ _ _ _ First13Slot1Horner6 First13Slot1Cell5
def First13Slot1Tail4 : List WideExact := (word 35816978 0 0 0 0 0 0 0) :: First13Slot1Tail5
theorem First13Slot1Horner4 : horner PinnedGamma First13Slot1Tail4 = (word 793655594 20617365 947199845 1227566457 721656438 791667383 852068806 1827382648) := by
  rw [First13Slot1Tail4]
  exact horner_step _ _ _ _ _ First13Slot1Horner5 First13Slot1Cell4
def First13Slot1Tail3 : List WideExact := (word 1152710710 0 0 0 0 0 0 0) :: First13Slot1Tail4
theorem First13Slot1Horner3 : horner PinnedGamma First13Slot1Tail3 = (word 746516701 7609617 916398277 427578185 892371738 1010636206 1690576470 1913715901) := by
  rw [First13Slot1Tail3]
  exact horner_step _ _ _ _ _ First13Slot1Horner4 First13Slot1Cell3
def First13Slot1Tail2 : List WideExact := (word 546563623 0 0 0 0 0 0 0) :: First13Slot1Tail3
theorem First13Slot1Horner2 : horner PinnedGamma First13Slot1Tail2 = (word 1307600487 443281976 512412029 1179853987 872243222 2121808410 204978953 2062801907) := by
  rw [First13Slot1Tail2]
  exact horner_step _ _ _ _ _ First13Slot1Horner3 First13Slot1Cell2
def First13Slot1Tail1 : List WideExact := (word 1635880475 0 0 0 0 0 0 0) :: First13Slot1Tail2
theorem First13Slot1Horner1 : horner PinnedGamma First13Slot1Tail1 = (word 2139192392 1404794325 1805814657 1374588232 1697694584 819389618 984482142 1213552058) := by
  rw [First13Slot1Tail1]
  exact horner_step _ _ _ _ _ First13Slot1Horner2 First13Slot1Cell1
def First13Slot1Tail0 : List WideExact := (word 905177606 0 0 0 0 0 0 0) :: First13Slot1Tail1
theorem First13Slot1Horner0 : horner PinnedGamma First13Slot1Tail0 = (word 769712434 19847638 868406952 1550210349 300374517 1406177396 1834642299 1188391375) := by
  rw [First13Slot1Tail0]
  exact horner_step _ _ _ _ _ First13Slot1Horner1 First13Slot1Cell0
theorem First13Slot1Spine : List.ofFn First13Slot1 = First13Slot1Tail0 := by rfl
attribute [local irreducible] PinnedGamma word
theorem First13Slot1Actual : TwoFoldExtraction.batchedWord
    (LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
      (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2) PinnedGamma
    (AspisR1.childIndex (⟨216710,by omega⟩ : Fin 262144) 1) = (word 769712434 19847638 868406952 1550210349 300374517 1406177396 1834642299 1188391375) := by
  rw [first_batched_horner,First13Word1,First13Slot1Spine,First13Slot1Horner0]
#print axioms First13Slot1Actual
end AspisRefine.PinnedArithmetic
