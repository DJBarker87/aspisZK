import AspisPinnedFirst02Inputs
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft OraclePortStoredDecisionDraftC4
open AspisRefine.Pinned AspisRefine.PinnedCertificates
attribute [local irreducible] proofBytes words
theorem First02Slot1Cell28 : (word 539234995 1357377259 466702223 1626401030 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 0 0 0 0 0 0 0 0) = (word 539234995 1357377259 466702223 1626401030 0 0 0 0) := by
  exact horner_zero_cell _ _
theorem First02Slot1Cell27 : (word 9258295 849147140 964411910 1279309279 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 539234995 1357377259 466702223 1626401030 0 0 0 0) = (word 1063664838 1380979285 1045333739 2090393632 825154089 771209487 1093191781 835362184) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4955445379132765334) 1063664838 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7804517397103223778) 1380979285 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1108085057394839066) 1045333739 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5366166550491953160) 2090393632 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3194199426632056557) 825154089 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6029225786158841661) 771209487 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1798431263081404465) 1093191781 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5296947123307514583) 835362184 2147483647).mpr (by norm_num)
theorem First02Slot1Cell26 : (word 1155504834 1134425916 7484216 114522176 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1063664838 1380979285 1045333739 2090393632 825154089 771209487 1093191781 835362184) = (word 1289848662 67628936 966102577 1410534025 1666770290 1507770384 1612890514 1290881708) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-6458001167298305271) 1289848662 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21291337653891097071) 67628936 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (361410458542773350) 966102577 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12518267384099727054) 1410534025 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2160251051942451399) 1666770290 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15849579049047603126) 1507770384 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (477519786824287780) 1612890514 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11515974583388692205) 1290881708 2147483647).mpr (by norm_num)
theorem First02Slot1Cell25 : (word 351214530 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1289848662 67628936 966102577 1410534025 1666770290 1507770384 1612890514 1290881708) = (word 1744703680 225755717 1041702784 1504024377 1038425406 1315731719 1385343956 405109897) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4234348985008722767) 1744703680 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (23749596890253343019) 225755717 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2764840157379674253) 1041702784 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13695421701473813571) 1504024377 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1562117113815603908) 1038425406 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17313686582089176214) 1315731719 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3166589012549743608) 1385343956 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12193393291017205590) 405109897 2147483647).mpr (by norm_num)
theorem First02Slot1Cell24 : (word 1771179484 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1744703680 225755717 1041702784 1504024377 1038425406 1315731719 1385343956 405109897) = (word 36723791 13472551 44293807 613121433 1687109052 136936131 1804439705 1561960638) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-206670050874304783) 36723791 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20196606580721716679) 13472551 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3617014104767557722) 44293807 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11923796325870064236) 613121433 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4001233565474931783) 1687109052 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14875724088827386435) 136936131 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3028321244689730648) 1804439705 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10515356586237331080) 1561960638 2147483647).mpr (by norm_num)
theorem First02Slot1Cell23 : (word 1113011970 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 36723791 13472551 44293807 613121433 1687109052 136936131 1804439705 1561960638) = (word 849424141 807261639 637453877 749056332 1952065232 712994623 103866911 252343771) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-3993566943239393534) 849424141 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17842459014670289378) 807261639 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2102890099587995494) 637453877 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8376333762000601840) 749056332 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (165893487344969810) 1952065232 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12366771551796739284) 712994623 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2947476590430375279) 103866911 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6825993680975092653) 252343771 2147483647).mpr (by norm_num)
theorem First02Slot1Cell22 : (word 1178906650 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 849424141 807261639 637453877 749056332 1952065232 712994623 103866911 252343771) = (word 1592119548 414859451 977474464 1728334639 791344543 1594947801 1842054103 1967766931) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-839984030748884214) 1592119548 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10910407719742022833) 414859451 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3475235577468422895) 977474464 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8614125131870847192) 1728334639 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1359149030259662832) 791344543 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8396167664112147669) 1594947801 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2871347461511273788) 1842054103 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6892985117958480559) 1967766931 2147483647).mpr (by norm_num)
theorem First02Slot1Cell21 : (word 1305015177 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1592119548 414859451 977474464 1728334639 791344543 1594947801 1842054103 1967766931) = (word 1323107011 257959595 37749794 1457916423 306206629 53727224 2041940398 966765133) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-9134860836288325162) 1323107011 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (26844236141189423503) 257959595 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-117365805246450870) 37749794 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14860510785564557918) 1457916423 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1955778217465283712) 306206629 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20601448982418667150) 53727224 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (978447174281805988) 2041940398 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13727580579935508142) 966765133 2147483647).mpr (by norm_num)
theorem First02Slot1Cell20 : (word 710051921 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1323107011 257959595 37749794 1457916423 306206629 53727224 2041940398 966765133) = (word 1457391263 555116480 543373890 536691128 1876185942 1696276881 962811484 1326711651) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-2949961858808888323) 1457391263 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18640674824832446913) 555116480 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1764271158593278903) 543373890 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8574591423469264582) 536691128 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1825983410374831837) 1876185942 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13832380726838699927) 1696276881 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1096489757958229788) 962811484 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7289449178097343634) 1326711651 2147483647).mpr (by norm_num)
theorem First02Slot1Cell19 : (word 960375450 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1457391263 555116480 543373890 536691128 1876185942 1696276881 962811484 1326711651) = (word 630248866 1717161298 1861271203 2027965159 125514890 608096210 781642625 929492427) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4324418341518725945) 630248866 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18295620110679513650) 1717161298 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2180522126424617983) 1861271203 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12766437758969924580) 2027965159 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (608392330752840022) 125514890 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15272903938590264674) 608096210 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2808612752235595435) 781642625 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10165539831745113229) 929492427 2147483647).mpr (by norm_num)
theorem First02Slot1Cell18 : (word 1997674440 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 630248866 1717161298 1861271203 2027965159 125514890 608096210 781642625 929492427) = (word 1996853514 684912730 1634065860 906131845 942232659 323422027 437494 976000390) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-6917507360755455581) 1996853514 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21386482488719365967) 684912730 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1123858757985018639) 1634065860 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11448982677437058903) 906131845 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4536743547636493115) 942232659 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15446863153233295075) 323422027 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (270067378090916675) 437494 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11667268035820365975) 976000390 2147483647).mpr (by norm_num)
theorem First02Slot1Cell17 : (word 1154164775 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1996853514 684912730 1634065860 906131845 942232659 323422027 437494 976000390) = (word 1308035318 1980118297 1721868607 995722376 1546174816 924778344 1137424650 1641963763) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-1725849807406370950) 1308035318 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14815749160934701660) 1980118297 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3962956563582492992) 1721868607 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8723125474005089209) 995722376 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (839269849545663082) 1546174816 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11668426802912679600) 924778344 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3498247967292468494) 1137424650 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8546976749821654222) 1641963763 2147483647).mpr (by norm_num)
theorem First02Slot1Cell16 : (word 1040836578 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1308035318 1980118297 1721868607 995722376 1546174816 924778344 1137424650 1641963763) = (word 1123689202 1625442010 1889130387 338803693 1390595922 1304982167 408228223 634386921) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4819293522136054067) 1123689202 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (25693246607117567875) 1625442010 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2056917483889266808) 1889130387 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15120070252320730200) 338803693 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1952136762720414871) 1390595922 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20349791836856285916) 1304982167 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3891461501605810754) 408228223 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12938062509603390283) 634386921 2147483647).mpr (by norm_num)
theorem First02Slot1Cell15 : (word 1482159232 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1123689202 1625442010 1889130387 338803693 1390595922 1304982167 408228223 634386921) = (word 915112466 1965676607 1946372705 1084621956 696040877 314665702 1615130630 1152689798) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (484314750803132076) 915112466 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17871500549583614492) 1965676607 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2868621737931866582) 1946372705 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11934917965908235058) 1084621956 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (690579451071815929) 696040877 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14423525073022098334) 314665702 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4540068204919246865) 1615130630 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9973241016500912842) 1152689798 2147483647).mpr (by norm_num)
theorem First02Slot1Cell14 : (word 906603204 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 915112466 1965676607 1946372705 1084621956 696040877 314665702 1615130630 1152689798) = (word 384374821 865424549 1532161461 646528317 1392329434 1330545296 100958852 591824782) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-1247409332454655871) 384374821 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (25548343607530450515) 865424549 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2149761430749443186) 1532161461 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12760681848579499050) 646528317 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-477052549359539101) 1392329434 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19088710641745989674) 1330545296 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4175966856476916493) 100958852 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11240333260469512308) 591824782 2147483647).mpr (by norm_num)
theorem First02Slot1Cell13 : (word 1273218344 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 384374821 865424549 1532161461 646528317 1392329434 1330545296 100958852 591824782) = (word 1410192669 98452718 595050607 2137314826 538368866 2129587580 952971087 539506208) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-2395964414981427456) 1410192669 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14008789072253539850) 98452718 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1315726893541159720) 595050607 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9642499059486999148) 2137314826 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1101005330451138454) 538368866 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10311314742345244986) 2129587580 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2721915004319224002) 952971087 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8879625326451404222) 539506208 2147483647).mpr (by norm_num)
theorem First02Slot1Cell12 : (word 527284227 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1410192669 98452718 595050607 2137314826 538368866 2129587580 952971087 539506208) = (word 1971256412 549905331 1134725210 161403601 24047186 1240583061 1974331008 51870765) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-7438054927207658633) 1971256412 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17795660492431760850) 549905331 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-927476520042060207) 1134725210 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12219289519047281831) 161403601 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-849320943321761762) 24047186 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13517908375077078907) 1240583061 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1338784590393341571) 1974331008 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11565038089493082734) 51870765 2147483647).mpr (by norm_num)
theorem First02Slot1Cell11 : (word 231770150 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1971256412 549905331 1134725210 161403601 24047186 1240583061 1974331008 51870765) = (word 1133015442 2003123038 271705338 2046240274 25579587 1458752454 2072376988 1999117135) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (7122608965755028309) 1133015442 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18402282490533324417) 2003123038 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4183410999188322482) 271705338 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9754514151475587120) 2046240274 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7525796654992347107) 25579587 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14919685504912330221) 1458752454 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4855781224557285380) 2072376988 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7214887867941076666) 1999117135 2147483647).mpr (by norm_num)
theorem First02Slot1Cell10 : (word 2131521870 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1133015442 2003123038 271705338 2046240274 25579587 1458752454 2072376988 1999117135) = (word 992966811 169006231 1216783957 1042652319 1568636607 1483191722 1464853230 1698150491) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-14034244266424351174) 992966811 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (26832903906402473138) 169006231 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4744996716775087850) 1216783957 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15811894264663070846) 1042652319 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-7111745418808820656) 1568636607 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22337794159325749958) 1483191722 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2855309388903607179) 1464853230 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13549806865698950461) 1698150491 2147483647).mpr (by norm_num)
theorem First02Slot1Cell9 : (word 1812041338 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 992966811 169006231 1216783957 1042652319 1568636607 1483191722 1464853230 1698150491) = (word 1355376976 606893902 2095280884 622447524 455638863 485974818 153871315 1940271557) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-5403920632410369104) 1355376976 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (23717303289248932844) 606893902 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1870804248312583642) 2095280884 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13264129850957003772) 622447524 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-227863710449037060) 455638863 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17427576342811050604) 485974818 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3299164313697774309) 153871315 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12076208311833694927) 1940271557 2147483647).mpr (by norm_num)
theorem First02Slot1Cell8 : (word 579202706 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1355376976 606893902 2095280884 622447524 455638863 485974818 153871315 1940271557) = (word 144434912 151360047 1307598562 288843085 1738029625 1877023829 399041390 2023740443) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-5823477170172972507) 144434912 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17697622441151456891) 151360047 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1193885922027719947) 1307598562 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8812277692115215757) 288843085 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3217020599144380260) 1738029625 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13593375001223257917) 1877023829 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2890191876031305480) 399041390 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9625013302626746085) 2023740443 2147483647).mpr (by norm_num)
theorem First02Slot1Cell7 : (word 880385004 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 144434912 151360047 1307598562 288843085 1738029625 1877023829 399041390 2023740443) = (word 1438938387 1631594815 1851733485 737951817 1714033010 206763245 2044307716 796843826) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-8594429344996160258) 1438938387 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17485726870370294104) 1631594815 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-607182565337890667) 1851733485 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11158557345330884277) 737951817 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4373112392544229746) 1714033010 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13218491970456906775) 206763245 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2215501587937989403) 2044307716 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10612341770219005430) 796843826 2147483647).mpr (by norm_num)
theorem First02Slot1Cell6 : (word 463084398 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1438938387 1631594815 1851733485 737951817 1714033010 206763245 2044307716 796843826) = (word 764133345 1288154792 986110789 1601265073 826174001 1874570657 892680792 1373149679) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (4876049186794329619) 764133345 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (27255533117362501813) 1288154792 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6750576392488427607) 986110789 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13838938257038363555) 1601265073 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5336182289479143206) 826174001 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20087731867509310005) 1874570657 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7722478060248610964) 892680792 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11003996982181920773) 1373149679 2147483647).mpr (by norm_num)
theorem First02Slot1Cell5 : (word 1525661515 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 764133345 1288154792 986110789 1601265073 826174001 1874570657 892680792 1373149679) = (word 1992631242 1449178927 1112473479 1707253778 1703119044 1753670621 1611219525 457295938) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-10325420548982855074) 1992631242 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20989077502301329818) 1449178927 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2506177001927314191) 1112473479 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13845759670229571056) 1707253778 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-5176565376566084009) 1703119044 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16703339526384944704) 1753670621 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-802973651164808490) 1611219525 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12599038623976798847) 457295938 2147483647).mpr (by norm_num)
theorem First02Slot1Cell4 : (word 12727828 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1992631242 1449178927 1112473479 1707253778 1703119044 1753670621 1611219525 457295938) = (word 864618638 627458033 1085477509 1530992602 1834518773 1646580372 1469444064 504594859) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-1191016003382299124) 864618638 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (25653387071953303724) 627458033 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3651546448158869049) 1085477509 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16854207274635542375) 1530992602 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3236118866279433992) 1834518773 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20174015767352955304) 1646580372 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3443432603573739637) 1469444064 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13639371110272332323) 504594859 2147483647).mpr (by norm_num)
theorem First02Slot1Cell3 : (word 486711438 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 864618638 627458033 1085477509 1530992602 1834518773 1646580372 1469444064 504594859) = (word 1747049596 2138025372 1892852578 1248462205 9834192 435492653 1863223865 1158415132) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-1793426878205727494) 1747049596 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22531869146287513184) 2138025372 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2882651003731061697) 1892852578 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14011504708209101539) 1248462205 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2240141776761971880) 9834192 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16092500123938783222) 435492653 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3285999184089062535) 1863223865 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12015483127839121053) 1158415132 2147483647).mpr (by norm_num)
theorem First02Slot1Cell2 : (word 396948999 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1747049596 2138025372 1892852578 1248462205 9834192 435492653 1863223865 1158415132) = (word 24759050 788121885 1677575498 752079820 1321918645 1315391198 721069509 1571416940) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-1230971737065889898) 24759050 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (27003079285828050434) 788121885 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1787975296823947564) 1677575498 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13571252626441783057) 752079820 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (153547066357308473) 1321918645 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21269587519855248521) 1315391198 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3442926273426042716) 721069509 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11785589744653321358) 1571416940 2147483647).mpr (by norm_num)
theorem First02Slot1Cell1 : (word 1967385233 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 24759050 788121885 1677575498 752079820 1321918645 1315391198 721069509 1571416940) = (word 1390498721 1575524855 1826696828 902243004 1470272494 929167296 380692015 203218521) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-6384921510563746763) 1390498721 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19911157068740121147) 1575524855 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-185260710865565246) 1826696828 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11318707765978784061) 902243004 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3756134581453749008) 1470272494 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14321892476579663126) 929167296 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2541061303307965081) 380692015 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10901175146166049859) 203218521 2147483647).mpr (by norm_num)
theorem First02Slot1Cell0 : (word 1382799589 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1390498721 1575524855 1826696828 902243004 1470272494 929167296 380692015 203218521) = (word 1188403971 164734500 592289337 304717693 3389287 1003835986 1973586571 53993408) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1647776149983032232) 1188403971 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17661089889596214979) 164734500 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4206866253988104469) 592289337 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11694750948895320941) 304717693 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2195691725710844779) 3389287 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13638728452667888583) 1003835986 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4556635403811664647) 1973586571 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9951848511307758785) 53993408 2147483647).mpr (by norm_num)
def First02Slot1Tail29 : List WideExact := []
theorem First02Slot1Horner29 : horner PinnedGamma First02Slot1Tail29 = (word 0 0 0 0 0 0 0 0) := by rfl
def First02Slot1Tail28 : List WideExact := (word 539234995 1357377259 466702223 1626401030 0 0 0 0) :: First02Slot1Tail29
theorem First02Slot1Horner28 : horner PinnedGamma First02Slot1Tail28 = (word 539234995 1357377259 466702223 1626401030 0 0 0 0) := by
  rw [First02Slot1Tail28]
  exact horner_step _ _ _ _ _ First02Slot1Horner29 First02Slot1Cell28
def First02Slot1Tail27 : List WideExact := (word 9258295 849147140 964411910 1279309279 0 0 0 0) :: First02Slot1Tail28
theorem First02Slot1Horner27 : horner PinnedGamma First02Slot1Tail27 = (word 1063664838 1380979285 1045333739 2090393632 825154089 771209487 1093191781 835362184) := by
  rw [First02Slot1Tail27]
  exact horner_step _ _ _ _ _ First02Slot1Horner28 First02Slot1Cell27
def First02Slot1Tail26 : List WideExact := (word 1155504834 1134425916 7484216 114522176 0 0 0 0) :: First02Slot1Tail27
theorem First02Slot1Horner26 : horner PinnedGamma First02Slot1Tail26 = (word 1289848662 67628936 966102577 1410534025 1666770290 1507770384 1612890514 1290881708) := by
  rw [First02Slot1Tail26]
  exact horner_step _ _ _ _ _ First02Slot1Horner27 First02Slot1Cell26
def First02Slot1Tail25 : List WideExact := (word 351214530 0 0 0 0 0 0 0) :: First02Slot1Tail26
theorem First02Slot1Horner25 : horner PinnedGamma First02Slot1Tail25 = (word 1744703680 225755717 1041702784 1504024377 1038425406 1315731719 1385343956 405109897) := by
  rw [First02Slot1Tail25]
  exact horner_step _ _ _ _ _ First02Slot1Horner26 First02Slot1Cell25
def First02Slot1Tail24 : List WideExact := (word 1771179484 0 0 0 0 0 0 0) :: First02Slot1Tail25
theorem First02Slot1Horner24 : horner PinnedGamma First02Slot1Tail24 = (word 36723791 13472551 44293807 613121433 1687109052 136936131 1804439705 1561960638) := by
  rw [First02Slot1Tail24]
  exact horner_step _ _ _ _ _ First02Slot1Horner25 First02Slot1Cell24
def First02Slot1Tail23 : List WideExact := (word 1113011970 0 0 0 0 0 0 0) :: First02Slot1Tail24
theorem First02Slot1Horner23 : horner PinnedGamma First02Slot1Tail23 = (word 849424141 807261639 637453877 749056332 1952065232 712994623 103866911 252343771) := by
  rw [First02Slot1Tail23]
  exact horner_step _ _ _ _ _ First02Slot1Horner24 First02Slot1Cell23
def First02Slot1Tail22 : List WideExact := (word 1178906650 0 0 0 0 0 0 0) :: First02Slot1Tail23
theorem First02Slot1Horner22 : horner PinnedGamma First02Slot1Tail22 = (word 1592119548 414859451 977474464 1728334639 791344543 1594947801 1842054103 1967766931) := by
  rw [First02Slot1Tail22]
  exact horner_step _ _ _ _ _ First02Slot1Horner23 First02Slot1Cell22
def First02Slot1Tail21 : List WideExact := (word 1305015177 0 0 0 0 0 0 0) :: First02Slot1Tail22
theorem First02Slot1Horner21 : horner PinnedGamma First02Slot1Tail21 = (word 1323107011 257959595 37749794 1457916423 306206629 53727224 2041940398 966765133) := by
  rw [First02Slot1Tail21]
  exact horner_step _ _ _ _ _ First02Slot1Horner22 First02Slot1Cell21
def First02Slot1Tail20 : List WideExact := (word 710051921 0 0 0 0 0 0 0) :: First02Slot1Tail21
theorem First02Slot1Horner20 : horner PinnedGamma First02Slot1Tail20 = (word 1457391263 555116480 543373890 536691128 1876185942 1696276881 962811484 1326711651) := by
  rw [First02Slot1Tail20]
  exact horner_step _ _ _ _ _ First02Slot1Horner21 First02Slot1Cell20
def First02Slot1Tail19 : List WideExact := (word 960375450 0 0 0 0 0 0 0) :: First02Slot1Tail20
theorem First02Slot1Horner19 : horner PinnedGamma First02Slot1Tail19 = (word 630248866 1717161298 1861271203 2027965159 125514890 608096210 781642625 929492427) := by
  rw [First02Slot1Tail19]
  exact horner_step _ _ _ _ _ First02Slot1Horner20 First02Slot1Cell19
def First02Slot1Tail18 : List WideExact := (word 1997674440 0 0 0 0 0 0 0) :: First02Slot1Tail19
theorem First02Slot1Horner18 : horner PinnedGamma First02Slot1Tail18 = (word 1996853514 684912730 1634065860 906131845 942232659 323422027 437494 976000390) := by
  rw [First02Slot1Tail18]
  exact horner_step _ _ _ _ _ First02Slot1Horner19 First02Slot1Cell18
def First02Slot1Tail17 : List WideExact := (word 1154164775 0 0 0 0 0 0 0) :: First02Slot1Tail18
theorem First02Slot1Horner17 : horner PinnedGamma First02Slot1Tail17 = (word 1308035318 1980118297 1721868607 995722376 1546174816 924778344 1137424650 1641963763) := by
  rw [First02Slot1Tail17]
  exact horner_step _ _ _ _ _ First02Slot1Horner18 First02Slot1Cell17
def First02Slot1Tail16 : List WideExact := (word 1040836578 0 0 0 0 0 0 0) :: First02Slot1Tail17
theorem First02Slot1Horner16 : horner PinnedGamma First02Slot1Tail16 = (word 1123689202 1625442010 1889130387 338803693 1390595922 1304982167 408228223 634386921) := by
  rw [First02Slot1Tail16]
  exact horner_step _ _ _ _ _ First02Slot1Horner17 First02Slot1Cell16
def First02Slot1Tail15 : List WideExact := (word 1482159232 0 0 0 0 0 0 0) :: First02Slot1Tail16
theorem First02Slot1Horner15 : horner PinnedGamma First02Slot1Tail15 = (word 915112466 1965676607 1946372705 1084621956 696040877 314665702 1615130630 1152689798) := by
  rw [First02Slot1Tail15]
  exact horner_step _ _ _ _ _ First02Slot1Horner16 First02Slot1Cell15
def First02Slot1Tail14 : List WideExact := (word 906603204 0 0 0 0 0 0 0) :: First02Slot1Tail15
theorem First02Slot1Horner14 : horner PinnedGamma First02Slot1Tail14 = (word 384374821 865424549 1532161461 646528317 1392329434 1330545296 100958852 591824782) := by
  rw [First02Slot1Tail14]
  exact horner_step _ _ _ _ _ First02Slot1Horner15 First02Slot1Cell14
def First02Slot1Tail13 : List WideExact := (word 1273218344 0 0 0 0 0 0 0) :: First02Slot1Tail14
theorem First02Slot1Horner13 : horner PinnedGamma First02Slot1Tail13 = (word 1410192669 98452718 595050607 2137314826 538368866 2129587580 952971087 539506208) := by
  rw [First02Slot1Tail13]
  exact horner_step _ _ _ _ _ First02Slot1Horner14 First02Slot1Cell13
def First02Slot1Tail12 : List WideExact := (word 527284227 0 0 0 0 0 0 0) :: First02Slot1Tail13
theorem First02Slot1Horner12 : horner PinnedGamma First02Slot1Tail12 = (word 1971256412 549905331 1134725210 161403601 24047186 1240583061 1974331008 51870765) := by
  rw [First02Slot1Tail12]
  exact horner_step _ _ _ _ _ First02Slot1Horner13 First02Slot1Cell12
def First02Slot1Tail11 : List WideExact := (word 231770150 0 0 0 0 0 0 0) :: First02Slot1Tail12
theorem First02Slot1Horner11 : horner PinnedGamma First02Slot1Tail11 = (word 1133015442 2003123038 271705338 2046240274 25579587 1458752454 2072376988 1999117135) := by
  rw [First02Slot1Tail11]
  exact horner_step _ _ _ _ _ First02Slot1Horner12 First02Slot1Cell11
def First02Slot1Tail10 : List WideExact := (word 2131521870 0 0 0 0 0 0 0) :: First02Slot1Tail11
theorem First02Slot1Horner10 : horner PinnedGamma First02Slot1Tail10 = (word 992966811 169006231 1216783957 1042652319 1568636607 1483191722 1464853230 1698150491) := by
  rw [First02Slot1Tail10]
  exact horner_step _ _ _ _ _ First02Slot1Horner11 First02Slot1Cell10
def First02Slot1Tail9 : List WideExact := (word 1812041338 0 0 0 0 0 0 0) :: First02Slot1Tail10
theorem First02Slot1Horner9 : horner PinnedGamma First02Slot1Tail9 = (word 1355376976 606893902 2095280884 622447524 455638863 485974818 153871315 1940271557) := by
  rw [First02Slot1Tail9]
  exact horner_step _ _ _ _ _ First02Slot1Horner10 First02Slot1Cell9
def First02Slot1Tail8 : List WideExact := (word 579202706 0 0 0 0 0 0 0) :: First02Slot1Tail9
theorem First02Slot1Horner8 : horner PinnedGamma First02Slot1Tail8 = (word 144434912 151360047 1307598562 288843085 1738029625 1877023829 399041390 2023740443) := by
  rw [First02Slot1Tail8]
  exact horner_step _ _ _ _ _ First02Slot1Horner9 First02Slot1Cell8
def First02Slot1Tail7 : List WideExact := (word 880385004 0 0 0 0 0 0 0) :: First02Slot1Tail8
theorem First02Slot1Horner7 : horner PinnedGamma First02Slot1Tail7 = (word 1438938387 1631594815 1851733485 737951817 1714033010 206763245 2044307716 796843826) := by
  rw [First02Slot1Tail7]
  exact horner_step _ _ _ _ _ First02Slot1Horner8 First02Slot1Cell7
def First02Slot1Tail6 : List WideExact := (word 463084398 0 0 0 0 0 0 0) :: First02Slot1Tail7
theorem First02Slot1Horner6 : horner PinnedGamma First02Slot1Tail6 = (word 764133345 1288154792 986110789 1601265073 826174001 1874570657 892680792 1373149679) := by
  rw [First02Slot1Tail6]
  exact horner_step _ _ _ _ _ First02Slot1Horner7 First02Slot1Cell6
def First02Slot1Tail5 : List WideExact := (word 1525661515 0 0 0 0 0 0 0) :: First02Slot1Tail6
theorem First02Slot1Horner5 : horner PinnedGamma First02Slot1Tail5 = (word 1992631242 1449178927 1112473479 1707253778 1703119044 1753670621 1611219525 457295938) := by
  rw [First02Slot1Tail5]
  exact horner_step _ _ _ _ _ First02Slot1Horner6 First02Slot1Cell5
def First02Slot1Tail4 : List WideExact := (word 12727828 0 0 0 0 0 0 0) :: First02Slot1Tail5
theorem First02Slot1Horner4 : horner PinnedGamma First02Slot1Tail4 = (word 864618638 627458033 1085477509 1530992602 1834518773 1646580372 1469444064 504594859) := by
  rw [First02Slot1Tail4]
  exact horner_step _ _ _ _ _ First02Slot1Horner5 First02Slot1Cell4
def First02Slot1Tail3 : List WideExact := (word 486711438 0 0 0 0 0 0 0) :: First02Slot1Tail4
theorem First02Slot1Horner3 : horner PinnedGamma First02Slot1Tail3 = (word 1747049596 2138025372 1892852578 1248462205 9834192 435492653 1863223865 1158415132) := by
  rw [First02Slot1Tail3]
  exact horner_step _ _ _ _ _ First02Slot1Horner4 First02Slot1Cell3
def First02Slot1Tail2 : List WideExact := (word 396948999 0 0 0 0 0 0 0) :: First02Slot1Tail3
theorem First02Slot1Horner2 : horner PinnedGamma First02Slot1Tail2 = (word 24759050 788121885 1677575498 752079820 1321918645 1315391198 721069509 1571416940) := by
  rw [First02Slot1Tail2]
  exact horner_step _ _ _ _ _ First02Slot1Horner3 First02Slot1Cell2
def First02Slot1Tail1 : List WideExact := (word 1967385233 0 0 0 0 0 0 0) :: First02Slot1Tail2
theorem First02Slot1Horner1 : horner PinnedGamma First02Slot1Tail1 = (word 1390498721 1575524855 1826696828 902243004 1470272494 929167296 380692015 203218521) := by
  rw [First02Slot1Tail1]
  exact horner_step _ _ _ _ _ First02Slot1Horner2 First02Slot1Cell1
def First02Slot1Tail0 : List WideExact := (word 1382799589 0 0 0 0 0 0 0) :: First02Slot1Tail1
theorem First02Slot1Horner0 : horner PinnedGamma First02Slot1Tail0 = (word 1188403971 164734500 592289337 304717693 3389287 1003835986 1973586571 53993408) := by
  rw [First02Slot1Tail0]
  exact horner_step _ _ _ _ _ First02Slot1Horner1 First02Slot1Cell0
theorem First02Slot1Spine : List.ofFn First02Slot1 = First02Slot1Tail0 := by rfl
attribute [local irreducible] PinnedGamma word
theorem First02Slot1Actual : TwoFoldExtraction.batchedWord
    (LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
      (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2) PinnedGamma
    (AspisR1.childIndex (⟨18985,by omega⟩ : Fin 262144) 1) = (word 1188403971 164734500 592289337 304717693 3389287 1003835986 1973586571 53993408) := by
  rw [first_batched_horner,First02Word1,First02Slot1Spine,First02Slot1Horner0]
#print axioms First02Slot1Actual
end AspisRefine.PinnedArithmetic
