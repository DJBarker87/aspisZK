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
theorem First15Slot2Cell28 : (word 1148675720 1184772436 1459622531 434267733 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 0 0 0 0 0 0 0 0) = (word 1148675720 1184772436 1459622531 434267733 0 0 0 0) := by
  exact horner_zero_cell _ _
theorem First15Slot2Cell27 : (word 1918116353 497053928 578343887 1635378753 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1148675720 1184772436 1459622531 434267733 0 0 0 0) = (word 1596258543 1014154455 1627408253 918179692 199822725 1194088554 1835579980 1718899828) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (2517130474758319942) 1596258543 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8711349513369479265) 1014154455 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2444627621525727168) 1627408253 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4845872957194129372) 918179692 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1272923661410788062) 199822725 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7041349449481489504) 1194088554 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2620197747897080412) 1835579980 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4550713902083969046) 1718899828 2147483647).mpr (by norm_num)
theorem First15Slot2Cell26 : (word 822821442 1013150553 1924271565 589490443 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1596258543 1014154455 1627408253 918179692 199822725 1194088554 1835579980 1718899828) = (word 827501432 429517427 2024949495 1805589595 1385779235 2051912039 2004814909 1366619955) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-3970814218729881482) 827501432 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (25976431907197174796) 429517427 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (747940082789373922) 2024949495 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13279247046093333167) 1805589595 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-529142492528305990) 1385779235 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20404898168508263383) 2051912039 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2909072659088201702) 2004814909 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11973411108051534659) 1366619955 2147483647).mpr (by norm_num)
theorem First15Slot2Cell25 : (word 2022120198 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 827501432 429517427 2024949495 1805589595 1385779235 2051912039 2004814909 1366619955) = (word 1258644594 1164002583 1472137795 1781492810 1529836522 72994928 1488825089 667799903) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4616232712495844649) 1258644594 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (30768532938838618544) 1164002583 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1646951570233409231) 1472137795 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16714729605730279486) 1781492810 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (284411299071956679) 1529836522 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21509245667120868985) 72994928 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3738562004902319701) 1488825089 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15788387352089891857) 667799903 2147483647).mpr (by norm_num)
theorem First15Slot2Cell24 : (word 1818386168 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1258644594 1164002583 1472137795 1781492810 1529836522 72994928 1488825089 667799903) = (word 538034582 1070331533 1639973062 2142217212 942900717 954432876 382430807 2072389335) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-198947123652764596) 538034582 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (23972039129211887968) 1070331533 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4941607145391506877) 1639973062 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12424724491816708553) 2142217212 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2603572637278930659) 942900717 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16709028119572296785) 954432876 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4558560402266712389) 382430807 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11085169652829604019) 2072389335 2147483647).mpr (by norm_num)
theorem First15Slot2Cell23 : (word 1590352276 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 538034582 1070331533 1639973062 2142217212 942900717 954432876 382430807 2072389335) = (word 964511914 384288313 1174952284 1390658338 684811804 1384853023 1022926155 26336985) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-14071424505531808577) 964511914 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22438846666263637476) 384288313 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2220755605324577721) 1174952284 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12760999803604920244) 1390658338 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-8201831659625583873) 684811804 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16231994370470177882) 1384853023 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-647105498345204905) 1022926155 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13592762139751971978) 26336985 2147483647).mpr (by norm_num)
theorem First15Slot2Cell22 : (word 1597719220 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 964511914 384288313 1174952284 1390658338 684811804 1384853023 1022926155 26336985) = (word 633945149 1491379186 1734726366 2045073017 991138578 1993263058 1551539094 938565716) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-144430133031503585) 633945149 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16596227429119384090) 1491379186 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1893154164680828801) 1734726366 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10044699465607640212) 2045073017 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2381892423047919102) 991138578 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11725253892057716539) 1993263058 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2018658672958450906) 1551539094 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9210978684180721587) 938565716 2147483647).mpr (by norm_num)
theorem First15Slot2Cell21 : (word 1336184584 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 633945149 1491379186 1734726366 2045073017 991138578 1993263058 1551539094 938565716) = (word 621627037 741675892 272979436 1469319789 1275732028 1848763419 514121257 688360185) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-6553713393126853162) 621627037 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (27495607458392246482) 741675892 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-724465941041055285) 272979436 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16452589128487099681) 1469319789 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2536476844971990850) 1275732028 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20148369965939367072) 1848763419 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1298135613662105404) 514121257 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15077673101502856028) 688360185 2147483647).mpr (by norm_num)
theorem First15Slot2Cell20 : (word 751435539 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 621627037 741675892 272979436 1469319789 1275732028 1848763419 514121257 688360185) = (word 600091421 183630147 946050152 1030165667 1094311726 271670294 2011668294 1483990225) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-8206901104096692924) 600091421 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14337849507691982061) 183630147 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1415951961702758906) 946050152 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11363482847391296958) 1030165667 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2999820461598252847) 1094311726 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11481675452448450072) 271670294 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1091005809746268343) 2011668294 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9849622570244119994) 1483990225 2147483647).mpr (by norm_num)
theorem First15Slot2Cell19 : (word 40160120 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 600091421 183630147 946050152 1030165667 1094311726 271670294 2011668294 1483990225) = (word 931027447 1572655914 404676209 1833948288 442418987 625373907 253077477 846227568) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-2563204254988565671) 931027447 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22717084902991739502) 1572655914 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2669934204317587562) 404676209 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10131268869124052423) 1833948288 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1112291008684456348) 442418987 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15698233755163412981) 625373907 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3738406272447458943) 253077477 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9215713277792146338) 846227568 2147483647).mpr (by norm_num)
theorem First15Slot2Cell18 : (word 827388231 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 931027447 1572655914 404676209 1833948288 442418987 625373907 253077477 846227568) = (word 1509791000 2014246425 1527140267 1803014848 46631600 2057504964 1156782399 67668372) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-9771380581119857961) 1509791000 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13526110193571736314) 2014246425 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2119856852469756717) 1527140267 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9551065315054414885) 1803014848 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-5389241129145440461) 46631600 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11314016256247209236) 2057504964 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2283262566474799190) 1156782399 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8775499253447843179) 67668372 2147483647).mpr (by norm_num)
theorem First15Slot2Cell17 : (word 128013949 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1509791000 2014246425 1527140267 1803014848 46631600 2057504964 1156782399 67668372) = (word 1204865230 737024169 919351273 642340017 1617126878 408189083 2043054540 707411401) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-3003660507993402510) 1204865230 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21948772092856676553) 737024169 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-859452909859440730) 919351273 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14731204244537988162) 642340017 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-646289707368214528) 1617126878 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17851848536477889861) 408189083 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (249795817405653467) 2043054540 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12734317032992373256) 707411401 2147483647).mpr (by norm_num)
theorem First15Slot2Cell16 : (word 16438867 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1204865230 737024169 919351273 642340017 1617126878 408189083 2043054540 707411401) = (word 202860632 2092447781 1811944551 1286344205 1809506071 1915131796 2120269346 1784211716) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (3479188142752680442) 202860632 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22171742819461661410) 2092447781 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5609766443610294959) 1811944551 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11394516211139683788) 1286344205 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5466006537441152798) 1809506071 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16249901792603674726) 1915131796 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5924343994005962543) 2120269346 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8711342455360788837) 1784211716 2147483647).mpr (by norm_num)
theorem First15Slot2Cell15 : (word 1006063346 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 202860632 2092447781 1811944551 1286344205 1809506071 1915131796 2120269346 1784211716) = (word 1887638154 1177441489 1048994144 565347286 1070824953 1361889792 1932243779 2058522722) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-6825883169326636108) 1887638154 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (32772861479799825673) 1177441489 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-227343501269548852) 1048994144 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18961833327828833773) 565347286 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3430761201975655360) 1070824953 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (24634717329876097075) 1361889792 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3527288116715245454) 1932243779 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16163925474610706231) 2058522722 2147483647).mpr (by norm_num)
theorem First15Slot2Cell14 : (word 463578501 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1887638154 1177441489 1048994144 565347286 1070824953 1361889792 1932243779 2058522722) = (word 1991417887 866308098 1341761991 74125748 1952205451 2082163593 2063272330 71028357) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4757869052955635323) 1991417887 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (26565088975214510243) 866308098 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1647965184531901074) 1341761991 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15032953570711011953) 74125748 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-85167462173544126) 1952205451 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22012682974915577458) 2082163593 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3529947109623152935) 2063272330 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12221219986496475355) 71028357 2147483647).mpr (by norm_num)
theorem First15Slot2Cell13 : (word 1413297493 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1991417887 866308098 1341761991 74125748 1952205451 2082163593 2063272330 71028357) = (word 1888528823 7980869 490339228 526252313 2026351324 801771274 1939012266 895997632) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (8373704976868174103) 1888528823 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (23872788507068951020) 7980869 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6986708657967623831) 490339228 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15247331625930533485) 526252313 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9509907723883623802) 2026351324 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19021817266495023867) 801771274 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7787981361262496535) 1939012266 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10843675327317599290) 895997632 2147483647).mpr (by norm_num)
theorem First15Slot2Cell12 : (word 186989120 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1888528823 7980869 490339228 526252313 2026351324 801771274 1939012266 895997632) = (word 35116328 451485357 71263571 472197635 2035764060 854070297 1576453805 1667316430) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (2969379081020055570) 35116328 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20996181164607031195) 451485357 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6715932201832666063) 71263571 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11760984522319353800) 472197635 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7088167014041835179) 2035764060 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15985532982500264187) 854070297 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6059598395507916135) 1576453805 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8769727454659514749) 1667316430 2147483647).mpr (by norm_num)
theorem First15Slot2Cell11 : (word 140744022 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 35116328 451485357 71263571 472197635 2035764060 854070297 1576453805 1667316430) = (word 426481810 1246880656 551291032 1776593631 664901581 883957346 1901857444 127269420) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-5761011401790190779) 426481810 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18588583269601775502) 1246880656 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1051892417041130351) 551291032 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10670315306305160292) 1776593631 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1302686768133718725) 664901581 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13912804441725579909) 883957346 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2535293146573419334) 1901857444 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8342655668696111080) 127269420 2147483647).mpr (by norm_num)
theorem First15Slot2Cell10 : (word 261837598 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 426481810 1246880656 551291032 1776593631 664901581 883957346 1901857444 127269420) = (word 1262368631 1352283450 229300595 187056767 1520483971 846624753 435395108 1129974424) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-1934792327705805258) 1262368631 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20338954268621225707) 1352283450 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (494156315484203097) 229300595 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11443135901233439626) 187056767 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (805420823581418130) 1520483971 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14603672138056540943) 846624753 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (908804969492785032) 435395108 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9471690590756643269) 1129974424 2147483647).mpr (by norm_num)
theorem First15Slot2Cell9 : (word 390721362 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1262368631 1352283450 229300595 187056767 1520483971 846624753 435395108 1129974424) = (word 585238494 470849148 2128102744 847639335 1755139666 704081262 106549019 1125625531) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4105068557210858476) 585238494 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12647423797084241051) 470849148 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1383322746057075694) 2128102744 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9786566619313747499) 847639335 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1109656767754017734) 1755139666 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11963753645795170384) 704081262 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1842057912113509192) 106549019 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7010206390308645782) 1125625531 2147483647).mpr (by norm_num)
theorem First15Slot2Cell8 : (word 441550430 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 585238494 470849148 2128102744 847639335 1755139666 704081262 106549019 1125625531) = (word 427696630 839822812 860590314 1695260218 1653368337 1982298029 1702544548 1652239911) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-2423987312325715661) 427696630 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17521581993135725022) 839822812 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3512159099792927930) 860590314 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9799115876791793223) 1695260218 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-597512212598097292) 1653368337 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11719902375683329392) 1982298029 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4670793469551626448) 1702544548 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10070394661101943032) 1652239911 2147483647).mpr (by norm_num)
theorem First15Slot2Cell7 : (word 390193478 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 427696630 839822812 860590314 1695260218 1653368337 1982298029 1702544548 1652239911) = (word 1767902337 362171058 1647546979 894092331 1708510671 2125266652 113826553 729535066) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-9753922099304868491) 1767902337 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (26222750596428099893) 362171058 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1011536298704963533) 1647546979 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15940108437776333777) 894092331 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3448167127527554744) 1708510671 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19476961076587060489) 2125266652 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (886305314850162431) 113826553 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14130345404743134664) 729535066 2147483647).mpr (by norm_num)
theorem First15Slot2Cell6 : (word 437799700 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1767902337 362171058 1647546979 894092331 1708510671 2125266652 113826553 729535066) = (word 1768563195 54155395 190120803 1806302140 317180408 310238450 1870195605 1659315846) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-2294071254785295030) 1768563195 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17223037849376476455) 54155395 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3187480103787207386) 190120803 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12805074872208225337) 1806302140 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1540441358054345590) 317180408 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13616720646570327646) 310238450 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3501539472045571171) 1870195605 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11616079250494189939) 1659315846 2147483647).mpr (by norm_num)
theorem First15Slot2Cell5 : (word 1058024705 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1768563195 54155395 190120803 1806302140 317180408 310238450 1870195605 1659315846) = (word 1173435553 63693046 1394737560 1376741088 829161468 1056637599 776159568 2060894394) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-7431413227089259891) 1173435553 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21242343819503202977) 63693046 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (910998708749400217) 1394737560 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10222243197293559504) 1376741088 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-369772989997161181) 829161468 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16117268281821425252) 1056637599 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (234029178033561784) 776159568 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9533039874450288181) 2060894394 2147483647).mpr (by norm_num)
theorem First15Slot2Cell4 : (word 1392018166 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1173435553 63693046 1394737560 1376741088 829161468 1056637599 776159568 2060894394) = (word 1876053166 582551218 1993789692 1391214621 2072032004 56823729 1513402730 524361045) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-9477615965431607372) 1876053166 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20856999839735685371) 582551218 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (83587882375504772) 1993789692 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11085460558873186513) 1391214621 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3601046977620234927) 2072032004 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15367385511188183110) 56823729 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1236084877840205855) 1513402730 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11577653740347912154) 524361045 2147483647).mpr (by norm_num)
theorem First15Slot2Cell3 : (word 234045498 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1876053166 582551218 1993789692 1391214621 2072032004 56823729 1513402730 524361045) = (word 1619942503 26419848 1895801323 1835709403 1470721704 1097132536 1850499983 637341024) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (5119213378089789827) 1619942503 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (25215250239998787972) 26419848 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8936729686087850320) 1895801323 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12652197493535108781) 1835709403 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7258845335100865512) 1470721704 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17126189537690387626) 1097132536 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8010929073988784245) 1850499983 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11244130937168376407) 637341024 2147483647).mpr (by norm_num)
theorem First15Slot2Cell2 : (word 1681343253 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1619942503 26419848 1895801323 1835709403 1470721704 1097132536 1850499983 637341024) = (word 568284255 882703005 1628367425 1936494272 979131387 1615024434 116382585 122979217) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1437215682717240390) 568284255 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (27039329789136534586) 882703005 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5808108076013310773) 1628367425 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13894743257050806270) 1936494272 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5458979461164169775) 979131387 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18232538332497532712) 1615024434 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5612092667068123744) 116382585 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13083010250740867723) 122979217 2147483647).mpr (by norm_num)
theorem First15Slot2Cell1 : (word 1888521527 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 568284255 882703005 1628367425 1936494272 979131387 1615024434 116382585 122979217) = (word 1351896713 2001419822 510722026 190802655 1492912757 1611243390 858700237 993986715) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4819698410622135583) 1351896713 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16078671752452204705) 2001419822 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (115951805924973775) 510722026 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11193315778507186194) 190802655 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1911419499860885945) 1492912757 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11076631038344654080) 1611243390 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (519505749953702489) 858700237 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11224250637727690656) 993986715 2147483647).mpr (by norm_num)
theorem First15Slot2Cell0 : (word 45929613 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1351896713 2001419822 510722026 190802655 1492912757 1611243390 858700237 993986715) = (word 1878378248 1667955675 2054633104 1925503903 1712376015 1838052140 857326234 588406191) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-3383142273861782788) 1878378248 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17176827559139756167) 1667955675 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (722750402434941758) 2054633104 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13257367918029412314) 1925503903 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-882495090771146232) 1712376015 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16075570828852241963) 1838052140 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2143974371815319536) 857326234 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9375927403120321813) 588406191 2147483647).mpr (by norm_num)
def First15Slot2Tail29 : List WideExact := []
theorem First15Slot2Horner29 : horner PinnedGamma First15Slot2Tail29 = (word 0 0 0 0 0 0 0 0) := by rfl
def First15Slot2Tail28 : List WideExact := (word 1148675720 1184772436 1459622531 434267733 0 0 0 0) :: First15Slot2Tail29
theorem First15Slot2Horner28 : horner PinnedGamma First15Slot2Tail28 = (word 1148675720 1184772436 1459622531 434267733 0 0 0 0) := by
  rw [First15Slot2Tail28]
  exact horner_step _ _ _ _ _ First15Slot2Horner29 First15Slot2Cell28
def First15Slot2Tail27 : List WideExact := (word 1918116353 497053928 578343887 1635378753 0 0 0 0) :: First15Slot2Tail28
theorem First15Slot2Horner27 : horner PinnedGamma First15Slot2Tail27 = (word 1596258543 1014154455 1627408253 918179692 199822725 1194088554 1835579980 1718899828) := by
  rw [First15Slot2Tail27]
  exact horner_step _ _ _ _ _ First15Slot2Horner28 First15Slot2Cell27
def First15Slot2Tail26 : List WideExact := (word 822821442 1013150553 1924271565 589490443 0 0 0 0) :: First15Slot2Tail27
theorem First15Slot2Horner26 : horner PinnedGamma First15Slot2Tail26 = (word 827501432 429517427 2024949495 1805589595 1385779235 2051912039 2004814909 1366619955) := by
  rw [First15Slot2Tail26]
  exact horner_step _ _ _ _ _ First15Slot2Horner27 First15Slot2Cell26
def First15Slot2Tail25 : List WideExact := (word 2022120198 0 0 0 0 0 0 0) :: First15Slot2Tail26
theorem First15Slot2Horner25 : horner PinnedGamma First15Slot2Tail25 = (word 1258644594 1164002583 1472137795 1781492810 1529836522 72994928 1488825089 667799903) := by
  rw [First15Slot2Tail25]
  exact horner_step _ _ _ _ _ First15Slot2Horner26 First15Slot2Cell25
def First15Slot2Tail24 : List WideExact := (word 1818386168 0 0 0 0 0 0 0) :: First15Slot2Tail25
theorem First15Slot2Horner24 : horner PinnedGamma First15Slot2Tail24 = (word 538034582 1070331533 1639973062 2142217212 942900717 954432876 382430807 2072389335) := by
  rw [First15Slot2Tail24]
  exact horner_step _ _ _ _ _ First15Slot2Horner25 First15Slot2Cell24
def First15Slot2Tail23 : List WideExact := (word 1590352276 0 0 0 0 0 0 0) :: First15Slot2Tail24
theorem First15Slot2Horner23 : horner PinnedGamma First15Slot2Tail23 = (word 964511914 384288313 1174952284 1390658338 684811804 1384853023 1022926155 26336985) := by
  rw [First15Slot2Tail23]
  exact horner_step _ _ _ _ _ First15Slot2Horner24 First15Slot2Cell23
def First15Slot2Tail22 : List WideExact := (word 1597719220 0 0 0 0 0 0 0) :: First15Slot2Tail23
theorem First15Slot2Horner22 : horner PinnedGamma First15Slot2Tail22 = (word 633945149 1491379186 1734726366 2045073017 991138578 1993263058 1551539094 938565716) := by
  rw [First15Slot2Tail22]
  exact horner_step _ _ _ _ _ First15Slot2Horner23 First15Slot2Cell22
def First15Slot2Tail21 : List WideExact := (word 1336184584 0 0 0 0 0 0 0) :: First15Slot2Tail22
theorem First15Slot2Horner21 : horner PinnedGamma First15Slot2Tail21 = (word 621627037 741675892 272979436 1469319789 1275732028 1848763419 514121257 688360185) := by
  rw [First15Slot2Tail21]
  exact horner_step _ _ _ _ _ First15Slot2Horner22 First15Slot2Cell21
def First15Slot2Tail20 : List WideExact := (word 751435539 0 0 0 0 0 0 0) :: First15Slot2Tail21
theorem First15Slot2Horner20 : horner PinnedGamma First15Slot2Tail20 = (word 600091421 183630147 946050152 1030165667 1094311726 271670294 2011668294 1483990225) := by
  rw [First15Slot2Tail20]
  exact horner_step _ _ _ _ _ First15Slot2Horner21 First15Slot2Cell20
def First15Slot2Tail19 : List WideExact := (word 40160120 0 0 0 0 0 0 0) :: First15Slot2Tail20
theorem First15Slot2Horner19 : horner PinnedGamma First15Slot2Tail19 = (word 931027447 1572655914 404676209 1833948288 442418987 625373907 253077477 846227568) := by
  rw [First15Slot2Tail19]
  exact horner_step _ _ _ _ _ First15Slot2Horner20 First15Slot2Cell19
def First15Slot2Tail18 : List WideExact := (word 827388231 0 0 0 0 0 0 0) :: First15Slot2Tail19
theorem First15Slot2Horner18 : horner PinnedGamma First15Slot2Tail18 = (word 1509791000 2014246425 1527140267 1803014848 46631600 2057504964 1156782399 67668372) := by
  rw [First15Slot2Tail18]
  exact horner_step _ _ _ _ _ First15Slot2Horner19 First15Slot2Cell18
def First15Slot2Tail17 : List WideExact := (word 128013949 0 0 0 0 0 0 0) :: First15Slot2Tail18
theorem First15Slot2Horner17 : horner PinnedGamma First15Slot2Tail17 = (word 1204865230 737024169 919351273 642340017 1617126878 408189083 2043054540 707411401) := by
  rw [First15Slot2Tail17]
  exact horner_step _ _ _ _ _ First15Slot2Horner18 First15Slot2Cell17
def First15Slot2Tail16 : List WideExact := (word 16438867 0 0 0 0 0 0 0) :: First15Slot2Tail17
theorem First15Slot2Horner16 : horner PinnedGamma First15Slot2Tail16 = (word 202860632 2092447781 1811944551 1286344205 1809506071 1915131796 2120269346 1784211716) := by
  rw [First15Slot2Tail16]
  exact horner_step _ _ _ _ _ First15Slot2Horner17 First15Slot2Cell16
def First15Slot2Tail15 : List WideExact := (word 1006063346 0 0 0 0 0 0 0) :: First15Slot2Tail16
theorem First15Slot2Horner15 : horner PinnedGamma First15Slot2Tail15 = (word 1887638154 1177441489 1048994144 565347286 1070824953 1361889792 1932243779 2058522722) := by
  rw [First15Slot2Tail15]
  exact horner_step _ _ _ _ _ First15Slot2Horner16 First15Slot2Cell15
def First15Slot2Tail14 : List WideExact := (word 463578501 0 0 0 0 0 0 0) :: First15Slot2Tail15
theorem First15Slot2Horner14 : horner PinnedGamma First15Slot2Tail14 = (word 1991417887 866308098 1341761991 74125748 1952205451 2082163593 2063272330 71028357) := by
  rw [First15Slot2Tail14]
  exact horner_step _ _ _ _ _ First15Slot2Horner15 First15Slot2Cell14
def First15Slot2Tail13 : List WideExact := (word 1413297493 0 0 0 0 0 0 0) :: First15Slot2Tail14
theorem First15Slot2Horner13 : horner PinnedGamma First15Slot2Tail13 = (word 1888528823 7980869 490339228 526252313 2026351324 801771274 1939012266 895997632) := by
  rw [First15Slot2Tail13]
  exact horner_step _ _ _ _ _ First15Slot2Horner14 First15Slot2Cell13
def First15Slot2Tail12 : List WideExact := (word 186989120 0 0 0 0 0 0 0) :: First15Slot2Tail13
theorem First15Slot2Horner12 : horner PinnedGamma First15Slot2Tail12 = (word 35116328 451485357 71263571 472197635 2035764060 854070297 1576453805 1667316430) := by
  rw [First15Slot2Tail12]
  exact horner_step _ _ _ _ _ First15Slot2Horner13 First15Slot2Cell12
def First15Slot2Tail11 : List WideExact := (word 140744022 0 0 0 0 0 0 0) :: First15Slot2Tail12
theorem First15Slot2Horner11 : horner PinnedGamma First15Slot2Tail11 = (word 426481810 1246880656 551291032 1776593631 664901581 883957346 1901857444 127269420) := by
  rw [First15Slot2Tail11]
  exact horner_step _ _ _ _ _ First15Slot2Horner12 First15Slot2Cell11
def First15Slot2Tail10 : List WideExact := (word 261837598 0 0 0 0 0 0 0) :: First15Slot2Tail11
theorem First15Slot2Horner10 : horner PinnedGamma First15Slot2Tail10 = (word 1262368631 1352283450 229300595 187056767 1520483971 846624753 435395108 1129974424) := by
  rw [First15Slot2Tail10]
  exact horner_step _ _ _ _ _ First15Slot2Horner11 First15Slot2Cell10
def First15Slot2Tail9 : List WideExact := (word 390721362 0 0 0 0 0 0 0) :: First15Slot2Tail10
theorem First15Slot2Horner9 : horner PinnedGamma First15Slot2Tail9 = (word 585238494 470849148 2128102744 847639335 1755139666 704081262 106549019 1125625531) := by
  rw [First15Slot2Tail9]
  exact horner_step _ _ _ _ _ First15Slot2Horner10 First15Slot2Cell9
def First15Slot2Tail8 : List WideExact := (word 441550430 0 0 0 0 0 0 0) :: First15Slot2Tail9
theorem First15Slot2Horner8 : horner PinnedGamma First15Slot2Tail8 = (word 427696630 839822812 860590314 1695260218 1653368337 1982298029 1702544548 1652239911) := by
  rw [First15Slot2Tail8]
  exact horner_step _ _ _ _ _ First15Slot2Horner9 First15Slot2Cell8
def First15Slot2Tail7 : List WideExact := (word 390193478 0 0 0 0 0 0 0) :: First15Slot2Tail8
theorem First15Slot2Horner7 : horner PinnedGamma First15Slot2Tail7 = (word 1767902337 362171058 1647546979 894092331 1708510671 2125266652 113826553 729535066) := by
  rw [First15Slot2Tail7]
  exact horner_step _ _ _ _ _ First15Slot2Horner8 First15Slot2Cell7
def First15Slot2Tail6 : List WideExact := (word 437799700 0 0 0 0 0 0 0) :: First15Slot2Tail7
theorem First15Slot2Horner6 : horner PinnedGamma First15Slot2Tail6 = (word 1768563195 54155395 190120803 1806302140 317180408 310238450 1870195605 1659315846) := by
  rw [First15Slot2Tail6]
  exact horner_step _ _ _ _ _ First15Slot2Horner7 First15Slot2Cell6
def First15Slot2Tail5 : List WideExact := (word 1058024705 0 0 0 0 0 0 0) :: First15Slot2Tail6
theorem First15Slot2Horner5 : horner PinnedGamma First15Slot2Tail5 = (word 1173435553 63693046 1394737560 1376741088 829161468 1056637599 776159568 2060894394) := by
  rw [First15Slot2Tail5]
  exact horner_step _ _ _ _ _ First15Slot2Horner6 First15Slot2Cell5
def First15Slot2Tail4 : List WideExact := (word 1392018166 0 0 0 0 0 0 0) :: First15Slot2Tail5
theorem First15Slot2Horner4 : horner PinnedGamma First15Slot2Tail4 = (word 1876053166 582551218 1993789692 1391214621 2072032004 56823729 1513402730 524361045) := by
  rw [First15Slot2Tail4]
  exact horner_step _ _ _ _ _ First15Slot2Horner5 First15Slot2Cell4
def First15Slot2Tail3 : List WideExact := (word 234045498 0 0 0 0 0 0 0) :: First15Slot2Tail4
theorem First15Slot2Horner3 : horner PinnedGamma First15Slot2Tail3 = (word 1619942503 26419848 1895801323 1835709403 1470721704 1097132536 1850499983 637341024) := by
  rw [First15Slot2Tail3]
  exact horner_step _ _ _ _ _ First15Slot2Horner4 First15Slot2Cell3
def First15Slot2Tail2 : List WideExact := (word 1681343253 0 0 0 0 0 0 0) :: First15Slot2Tail3
theorem First15Slot2Horner2 : horner PinnedGamma First15Slot2Tail2 = (word 568284255 882703005 1628367425 1936494272 979131387 1615024434 116382585 122979217) := by
  rw [First15Slot2Tail2]
  exact horner_step _ _ _ _ _ First15Slot2Horner3 First15Slot2Cell2
def First15Slot2Tail1 : List WideExact := (word 1888521527 0 0 0 0 0 0 0) :: First15Slot2Tail2
theorem First15Slot2Horner1 : horner PinnedGamma First15Slot2Tail1 = (word 1351896713 2001419822 510722026 190802655 1492912757 1611243390 858700237 993986715) := by
  rw [First15Slot2Tail1]
  exact horner_step _ _ _ _ _ First15Slot2Horner2 First15Slot2Cell1
def First15Slot2Tail0 : List WideExact := (word 45929613 0 0 0 0 0 0 0) :: First15Slot2Tail1
theorem First15Slot2Horner0 : horner PinnedGamma First15Slot2Tail0 = (word 1878378248 1667955675 2054633104 1925503903 1712376015 1838052140 857326234 588406191) := by
  rw [First15Slot2Tail0]
  exact horner_step _ _ _ _ _ First15Slot2Horner1 First15Slot2Cell0
theorem First15Slot2Spine : List.ofFn First15Slot2 = First15Slot2Tail0 := by rfl
attribute [local irreducible] PinnedGamma word
theorem First15Slot2Actual : TwoFoldExtraction.batchedWord
    (LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
      (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2) PinnedGamma
    (AspisR1.childIndex (⟨175893,by omega⟩ : Fin 262144) 2) = (word 1878378248 1667955675 2054633104 1925503903 1712376015 1838052140 857326234 588406191) := by
  rw [first_batched_horner,First15Word2,First15Slot2Spine,First15Slot2Horner0]
#print axioms First15Slot2Actual
end AspisRefine.PinnedArithmetic
