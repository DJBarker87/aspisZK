import AspisPinnedFirst12Inputs
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft OraclePortStoredDecisionDraftC4
open AspisRefine.Pinned AspisRefine.PinnedCertificates
attribute [local irreducible] proofBytes words
theorem First12Slot2Cell28 : (word 1252463905 1542442534 2037722374 820799119 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 0 0 0 0 0 0 0 0) = (word 1252463905 1542442534 2037722374 820799119 0 0 0 0) := by
  exact horner_zero_cell _ _
theorem First12Slot2Cell27 : (word 696654614 1368528179 1446252041 1292641298 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1252463905 1542442534 2037722374 820799119 0 0 0 0) = (word 1663919865 2000492282 1750873413 1245822587 794882744 2034467296 1322385101 1503862350) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (2381001108485529392) 1663919865 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12213418371462432863) 2000492282 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2754675327713611786) 1750873413 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6557736669099735287) 1245822587 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (881274689059233126) 794882744 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9270330428143032590) 2034467296 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3116929232686473614) 1322385101 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6553194256113065828) 1503862350 2147483647).mpr (by norm_num)
theorem First12Slot2Cell26 : (word 1584820452 274950923 1363230640 599207491 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1663919865 2000492282 1750873413 1245822587 794882744 2034467296 1322385101 1503862350) = (word 1307213389 2054604039 1554049670 1714481104 1725309402 443292232 1758278837 1079910707) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-6529491282289143357) 1307213389 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (27220842201291361661) 2054604039 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-412282840381498203) 1554049670 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17113866785367495031) 1714481104 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2707677313910352333) 1725309402 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22449125706320672892) 443292232 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1939864150229754976) 1758278837 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14772628038442568531) 1079910707 2147483647).mpr (by norm_num)
theorem First12Slot2Cell25 : (word 115653151 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1307213389 2054604039 1554049670 1714481104 1725309402 443292232 1758278837 1079910707) = (word 972401310 199276636 816218206 1781230539 1337732974 162051047 798343703 299600348) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-2323798933983903678) 972401310 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (28502610259162267213) 199276636 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3801262640469436391) 816218206 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15827535808289440733) 1781230539 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (666358909224446883) 1337732974 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21265211065140922955) 162051047 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4465860521553422623) 798343703 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13334675339125651637) 299600348 2147483647).mpr (by norm_num)
theorem First12Slot2Cell24 : (word 260462056 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 972401310 199276636 816218206 1781230539 1337732974 162051047 798343703 299600348) = (word 372615675 1147357330 1536433020 960119894 1443964331 366103431 44066945 175220872) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-1506026995618504415) 372615675 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15389940582415281592) 1147357330 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3817751263296969316) 1536433020 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8401700442492934209) 960119894 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2160512414550444155) 1443964331 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9907253640720483873) 366103431 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2405753733525438452) 44066945 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8096256264125434924) 175220872 2147483647).mpr (by norm_num)
theorem First12Slot2Cell23 : (word 229474607 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 372615675 1147357330 1536433020 960119894 1443964331 366103431 44066945 175220872) = (word 1538347555 1041877409 160878281 1317542289 852187911 1944205133 36641613 1068652794) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-96219656827895635) 1538347555 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12902205082203724619) 1041877409 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3008283219164900220) 160878281 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8120506410818891379) 1317542289 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (137170362038006680) 852187911 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8723913595009570025) 1944205133 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3350797748964049331) 36641613 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7571118379282354398) 1068652794 2147483647).mpr (by norm_num)
theorem First12Slot2Cell22 : (word 150105802 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1538347555 1041877409 160878281 1317542289 852187911 1944205133 36641613 1068652794) = (word 1005820173 902022342 924589149 824130713 1325259282 1154858711 1583753125 623680992) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-10700204313781657773) 1005820173 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12694635302076741035) 902022342 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2331666541020210919) 924589149 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11527457824375027957) 824130713 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4569883839164001189) 1325259282 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12203621279636245770) 1154858711 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2317501014523445904) 1583753125 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9880601953727068061) 623680992 2147483647).mpr (by norm_num)
theorem First12Slot2Cell21 : (word 1171235902 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1005820173 902022342 924589149 824130713 1325259282 1154858711 1583753125 623680992) = (word 1296047995 966617594 1884583524 1903448704 151497992 1281913559 1663890525 2073771736) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (197903983157833276) 1296047995 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20367902472351171377) 966617594 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2892730044273811736) 1884583524 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11980224384858043721) 1903448704 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2668233397015985345) 151497992 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15460156842470894939) 1281913559 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3708348273816210982) 1663890525 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9570646142085478124) 2073771736 2147483647).mpr (by norm_num)
theorem First12Slot2Cell20 : (word 1033222491 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1296047995 966617594 1884583524 1903448704 151497992 1281913559 1663890525 2073771736) = (word 1155612855 795343151 1148912300 802693341 723406095 1535960536 1995010792 1004731136) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-9615249711359216112) 1155612855 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (28899170955154883436) 795343151 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1180508835912153155) 1148912300 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14692237737311698968) 802693341 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4196669738323448103) 723406095 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21578584715794830563) 1535960536 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (999572971597794884) 1995010792 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14667220001850268986) 1004731136 2147483647).mpr (by norm_num)
theorem First12Slot2Cell19 : (word 1466199081 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1155612855 795343151 1148912300 802693341 723406095 1535960536 1995010792 1004731136) = (word 1102814277 979012877 317908588 810749321 1715607759 542657936 1729182223 1719019941) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-1054266303939960958) 1102814277 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (23573739384286809828) 979012877 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1529641095858627962) 317908588 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13003458575151393835) 810749321 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1896634385249972982) 1715607759 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18156417434220180129) 542657936 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3264898922320148868) 1729182223 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10820996595158244223) 1719019941 2147483647).mpr (by norm_num)
theorem First12Slot2Cell18 : (word 1203018214 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1102814277 979012877 317908588 810749321 1715607759 542657936 1729182223 1719019941) = (word 1513460391 966520395 1857568158 2066112223 1722332763 1793658567 612790119 1872356522) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-5024286858227923145) 1513460391 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21974546528972399358) 966520395 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2270284907051017582) 1857568158 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12353812724143308909) 2066112223 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-232714365787291821) 1722332763 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17351407957460378510) 1793658567 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2981154232650436465) 612790119 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9687341562903212290) 1872356522 2147483647).mpr (by norm_num)
theorem First12Slot2Cell17 : (word 132593185 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1513460391 966520395 1857568158 2066112223 1722332763 1793658567 612790119 1872356522) = (word 841529330 285812263 2021638231 887719168 1847480090 583772780 1288503839 152698341) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-10818085240427522464) 841529330 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (26510462531162143668) 285812263 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (687141981766111324) 2021638231 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16673941904615672153) 887719168 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4101640278694807728) 1847480090 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19973446516704266967) 583772780 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1678556447659926971) 1288503839 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16149577112257058878) 152698341 2147483647).mpr (by norm_num)
theorem First12Slot2Cell16 : (word 541605503 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 841529330 285812263 2021638231 887719168 1847480090 583772780 1288503839 152698341) = (word 607433269 1594992771 1314784599 1016605826 19910541 1970589355 1711814624 2048341706) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (6020361759479264245) 607433269 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20881385410913009076) 1594992771 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7078842624293196189) 1314784599 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10536191817780037435) 1016605826 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6444204640590560151) 19910541 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13316229957359979897) 1970589355 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7390430211821014433) 1711814624 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9524947765213815739) 2048341706 2147483647).mpr (by norm_num)
theorem First12Slot2Cell15 : (word 933870357 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 607433269 1594992771 1314784599 1016605826 19910541 1970589355 1711814624 2048341706) = (word 1215346892 121730252 2043847907 856608724 609212333 690326710 1203653560 589611642) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-10383101775834965782) 1215346892 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (25766539477309140608) 121730252 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4163589639059097004) 2043847907 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14637966543523532233) 856608724 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-6289628335406164230) 609212333 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20910759015602039712) 690326710 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-327799388802419882) 1203653560 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13124074884477000018) 589611642 2147483647).mpr (by norm_num)
theorem First12Slot2Cell14 : (word 485298558 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1215346892 121730252 2043847907 856608724 609212333 690326710 1203653560 589611642) = (word 776516177 112666818 1151011546 863922242 941885581 1989460824 1737570713 862933587) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (2938159814904893631) 776516177 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19737635990553154054) 112666818 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4395814226725758810) 1151011546 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9174230810794627999) 863922242 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4022094255236404664) 941885581 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13391103901024337725) 1989460824 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5211135382777618830) 1737570713 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9118499944399403915) 862933587 2147483647).mpr (by norm_num)
theorem First12Slot2Cell13 : (word 1327060345 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 776516177 112666818 1151011546 863922242 941885581 1989460824 1737570713 862933587) = (word 1038235440 1919757408 1270300741 229846956 744738822 1999346972 1004033859 613820993) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-1638610837874852111) 1038235440 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21580672598564488597) 1919757408 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1193421288133589912) 1270300741 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12331333329494199041) 229846956 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1881681670393407745) 744738822 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15816806529235579296) 1999346972 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2914327647208393767) 1004033859 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10806538997554550354) 613820993 2147483647).mpr (by norm_num)
theorem First12Slot2Cell12 : (word 297157597 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1038235440 1919757408 1270300741 229846956 744738822 1999346972 1004033859 613820993) = (word 656124573 2118194292 2091826177 607963454 1607989762 1856905636 107832776 214794004) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-1138976423215065943) 656124573 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18478002811286255905) 2118194292 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-73450076143836949) 2091826177 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13024392112395577854) 607963454 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-399151095937753696) 1607989762 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16195319501337360146) 1856905636 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2393744281333191244) 107832776 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9992754473613833362) 214794004 2147483647).mpr (by norm_num)
theorem First12Slot2Cell11 : (word 1815295054 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 656124573 2118194292 2091826177 607963454 1607989762 1856905636 107832776 214794004) = (word 145308744 1870852394 722521883 1820970 1476768404 1433795141 770767764 166670724) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-312513186797074827) 145308744 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17783750832914287317) 1870852394 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1665990238227610756) 722521883 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13418241660621255106) 1820970 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-700837776417262830) 1476768404 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14221809880036667594) 1433795141 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3769761806249047756) 770767764 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11256659066384011762) 166670724 2147483647).mpr (by norm_num)
theorem First12Slot2Cell10 : (word 489003210 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 145308744 1870852394 722521883 1820970 1476768404 1433795141 770767764 166670724) = (word 589783651 811774040 1584972284 1957163466 884531010 902217586 557003891 1725194909) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (546123895388696783) 589783651 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13485687001727704724) 811774040 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (823008441984413274) 1584972284 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10493222685283785961) 1957163466 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (160397321858002491) 884531010 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11558449260474599094) 902217586 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2775157868778522033) 557003891 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7155924297502325796) 1725194909 2147483647).mpr (by norm_num)
theorem First12Slot2Cell9 : (word 1459234441 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 589783651 811774040 1584972284 1957163466 884531010 902217586 557003891 1725194909) = (word 1163983746 35876285 1019340730 809090760 551168259 1995808897 1009329526 256864331) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-11001597952648279650) 1163983746 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21370445187568715872) 35876285 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1112035675712035625) 1019340730 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11817192770370243160) 809090760 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-5865012784854231776) 551168259 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15167422057940687998) 1995808897 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (174529037837863678) 1009329526 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12493354867538841642) 256864331 2147483647).mpr (by norm_num)
theorem First12Slot2Cell8 : (word 1189304664 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1163983746 35876285 1019340730 809090760 551168259 1995808897 1009329526 256864331) = (word 218907315 72035819 309421094 457303199 895756337 1160552911 1231356782 1613741596) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-279830884355369955) 218907315 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15285353276565501508) 72035819 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1206015076171522945) 309421094 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9973295168900652642) 457303199 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2585178284449029193) 895756337 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11708106908613576550) 1160552911 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1915643207781813436) 1231356782 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8797793549748775133) 1613741596 2147483647).mpr (by norm_num)
theorem First12Slot2Cell7 : (word 672428368 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 218907315 72035819 309421094 457303199 895756337 1160552911 1231356782 1613741596) = (word 1674782686 1249007228 2132914151 649195472 1765472211 931628656 812463456 158985620) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-6817689437094428488) 1674782686 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15542127768565244097) 1249007228 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1034923151049670105) 2132914151 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8632354168135835404) 649195472 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2537744304363095596) 1765472211 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11916166477852053984) 931628656 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (771839996167517338) 812463456 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7579951253490705040) 158985620 2147483647).mpr (by norm_num)
theorem First12Slot2Cell6 : (word 1594241963 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1674782686 1249007228 2132914151 649195472 1765472211 931628656 812463456 158985620) = (word 782334158 2144496264 1347206665 1549226781 868724423 2078917147 1472116155 1920912695) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (5542448830316544284) 782334158 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20521439013747085928) 2144496264 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6721597065253415986) 1347206665 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12457848835920690197) 1549226781 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5590916400296875286) 868724423 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15306004879333789033) 2078917147 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7050290160768869026) 1472116155 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10383887268359755853) 1920912695 2147483647).mpr (by norm_num)
theorem First12Slot2Cell5 : (word 685319327 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 782334158 2144496264 1347206665 1549226781 868724423 2078917147 1472116155 1920912695) = (word 1269646689 2093396799 1023506630 1678185806 919658956 803935129 741627132 248616282) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-11652095576277359674) 1269646689 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (27979729846636823327) 2093396799 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3254781123379063513) 1023506630 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17489138126715308125) 1678185806 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-6670434843497255910) 919658956 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22647566172907794610) 803935129 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-140891590974673588) 741627132 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15317967611252760722) 248616282 2147483647).mpr (by norm_num)
theorem First12Slot2Cell4 : (word 1740613636 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1269646689 2093396799 1023506630 1678185806 919658956 803935129 741627132 248616282) = (word 681061974 1941848368 1227425508 1675519858 191270818 1167901774 1938145777 1997262860) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-3224781771457846730) 681061974 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18280687123803285762) 1941848368 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1116843698423422986) 1227425508 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12334463535315993848) 1675519858 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-894272835357720462) 191270818 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14698502145043701925) 1167901774 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1048904113328806010) 1938145777 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10277577900820085439) 1997262860 2147483647).mpr (by norm_num)
theorem First12Slot2Cell3 : (word 1327704829 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 681061974 1941848368 1227425508 1675519858 191270818 1167901774 1938145777 1997262860) = (word 110967977 685504278 1267392476 294008386 826158591 609819943 1904652407 607745614) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-10748778240845552028) 110967977 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (28073969070553590479) 685504278 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3130558595839634233) 1267392476 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15048693569501450267) 294008386 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-6204382928144500530) 826158591 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21962273103374829333) 609819943 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-266592711137758775) 1904652407 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13589272661943115602) 607745614 2147483647).mpr (by norm_num)
theorem First12Slot2Cell2 : (word 1900905646 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 110967977 685504278 1267392476 294008386 826158591 609819943 1904652407 607745614) = (word 1338651404 1968486977 1163062389 1163116582 2092502251 171818228 1274893016 571674017) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (3078873775925984326) 1338651404 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19488058548215987775) 1968486977 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2729637643486736002) 1163062389 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8981064081520554943) 1163116582 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2976083262882886912) 2092502251 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13536714981374269397) 171818228 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4818569122465928363) 1274893016 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7361376895830676238) 571674017 2147483647).mpr (by norm_num)
theorem First12Slot2Cell1 : (word 969591230 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1338651404 1968486977 1163062389 1163116582 2092502251 171818228 1274893016 571674017) = (word 1515193370 259259588 1769489148 2017526345 1030392362 78021635 1022747017 947479554) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (994334902020659060) 1515193370 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22284987208804573480) 259259588 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5381914668377273659) 1769489148 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13331641545598304147) 2017526345 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2728327139311000578) 1030392362 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17004561682869900924) 78021635 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5205289414032102207) 1022747017 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10318518094952392941) 947479554 2147483647).mpr (by norm_num)
theorem First12Slot2Cell0 : (word 1203785530 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1515193370 259259588 1769489148 2017526345 1030392362 78021635 1022747017 947479554) = (word 269075899 975440882 1504006898 1475948167 398547699 657431101 270868447 386321542) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-2325040012731470623) 269075899 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22022544770619176026) 975440882 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4437839288049636430) 1504006898 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10510264726330622555) 1475948167 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1689961745304089713) 398547699 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14602023849678994323) 657431101 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3687133217049966494) 270868447 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11025600353151300174) 386321542 2147483647).mpr (by norm_num)
def First12Slot2Tail29 : List WideExact := []
theorem First12Slot2Horner29 : horner PinnedGamma First12Slot2Tail29 = (word 0 0 0 0 0 0 0 0) := by rfl
def First12Slot2Tail28 : List WideExact := (word 1252463905 1542442534 2037722374 820799119 0 0 0 0) :: First12Slot2Tail29
theorem First12Slot2Horner28 : horner PinnedGamma First12Slot2Tail28 = (word 1252463905 1542442534 2037722374 820799119 0 0 0 0) := by
  rw [First12Slot2Tail28]
  exact horner_step _ _ _ _ _ First12Slot2Horner29 First12Slot2Cell28
def First12Slot2Tail27 : List WideExact := (word 696654614 1368528179 1446252041 1292641298 0 0 0 0) :: First12Slot2Tail28
theorem First12Slot2Horner27 : horner PinnedGamma First12Slot2Tail27 = (word 1663919865 2000492282 1750873413 1245822587 794882744 2034467296 1322385101 1503862350) := by
  rw [First12Slot2Tail27]
  exact horner_step _ _ _ _ _ First12Slot2Horner28 First12Slot2Cell27
def First12Slot2Tail26 : List WideExact := (word 1584820452 274950923 1363230640 599207491 0 0 0 0) :: First12Slot2Tail27
theorem First12Slot2Horner26 : horner PinnedGamma First12Slot2Tail26 = (word 1307213389 2054604039 1554049670 1714481104 1725309402 443292232 1758278837 1079910707) := by
  rw [First12Slot2Tail26]
  exact horner_step _ _ _ _ _ First12Slot2Horner27 First12Slot2Cell26
def First12Slot2Tail25 : List WideExact := (word 115653151 0 0 0 0 0 0 0) :: First12Slot2Tail26
theorem First12Slot2Horner25 : horner PinnedGamma First12Slot2Tail25 = (word 972401310 199276636 816218206 1781230539 1337732974 162051047 798343703 299600348) := by
  rw [First12Slot2Tail25]
  exact horner_step _ _ _ _ _ First12Slot2Horner26 First12Slot2Cell25
def First12Slot2Tail24 : List WideExact := (word 260462056 0 0 0 0 0 0 0) :: First12Slot2Tail25
theorem First12Slot2Horner24 : horner PinnedGamma First12Slot2Tail24 = (word 372615675 1147357330 1536433020 960119894 1443964331 366103431 44066945 175220872) := by
  rw [First12Slot2Tail24]
  exact horner_step _ _ _ _ _ First12Slot2Horner25 First12Slot2Cell24
def First12Slot2Tail23 : List WideExact := (word 229474607 0 0 0 0 0 0 0) :: First12Slot2Tail24
theorem First12Slot2Horner23 : horner PinnedGamma First12Slot2Tail23 = (word 1538347555 1041877409 160878281 1317542289 852187911 1944205133 36641613 1068652794) := by
  rw [First12Slot2Tail23]
  exact horner_step _ _ _ _ _ First12Slot2Horner24 First12Slot2Cell23
def First12Slot2Tail22 : List WideExact := (word 150105802 0 0 0 0 0 0 0) :: First12Slot2Tail23
theorem First12Slot2Horner22 : horner PinnedGamma First12Slot2Tail22 = (word 1005820173 902022342 924589149 824130713 1325259282 1154858711 1583753125 623680992) := by
  rw [First12Slot2Tail22]
  exact horner_step _ _ _ _ _ First12Slot2Horner23 First12Slot2Cell22
def First12Slot2Tail21 : List WideExact := (word 1171235902 0 0 0 0 0 0 0) :: First12Slot2Tail22
theorem First12Slot2Horner21 : horner PinnedGamma First12Slot2Tail21 = (word 1296047995 966617594 1884583524 1903448704 151497992 1281913559 1663890525 2073771736) := by
  rw [First12Slot2Tail21]
  exact horner_step _ _ _ _ _ First12Slot2Horner22 First12Slot2Cell21
def First12Slot2Tail20 : List WideExact := (word 1033222491 0 0 0 0 0 0 0) :: First12Slot2Tail21
theorem First12Slot2Horner20 : horner PinnedGamma First12Slot2Tail20 = (word 1155612855 795343151 1148912300 802693341 723406095 1535960536 1995010792 1004731136) := by
  rw [First12Slot2Tail20]
  exact horner_step _ _ _ _ _ First12Slot2Horner21 First12Slot2Cell20
def First12Slot2Tail19 : List WideExact := (word 1466199081 0 0 0 0 0 0 0) :: First12Slot2Tail20
theorem First12Slot2Horner19 : horner PinnedGamma First12Slot2Tail19 = (word 1102814277 979012877 317908588 810749321 1715607759 542657936 1729182223 1719019941) := by
  rw [First12Slot2Tail19]
  exact horner_step _ _ _ _ _ First12Slot2Horner20 First12Slot2Cell19
def First12Slot2Tail18 : List WideExact := (word 1203018214 0 0 0 0 0 0 0) :: First12Slot2Tail19
theorem First12Slot2Horner18 : horner PinnedGamma First12Slot2Tail18 = (word 1513460391 966520395 1857568158 2066112223 1722332763 1793658567 612790119 1872356522) := by
  rw [First12Slot2Tail18]
  exact horner_step _ _ _ _ _ First12Slot2Horner19 First12Slot2Cell18
def First12Slot2Tail17 : List WideExact := (word 132593185 0 0 0 0 0 0 0) :: First12Slot2Tail18
theorem First12Slot2Horner17 : horner PinnedGamma First12Slot2Tail17 = (word 841529330 285812263 2021638231 887719168 1847480090 583772780 1288503839 152698341) := by
  rw [First12Slot2Tail17]
  exact horner_step _ _ _ _ _ First12Slot2Horner18 First12Slot2Cell17
def First12Slot2Tail16 : List WideExact := (word 541605503 0 0 0 0 0 0 0) :: First12Slot2Tail17
theorem First12Slot2Horner16 : horner PinnedGamma First12Slot2Tail16 = (word 607433269 1594992771 1314784599 1016605826 19910541 1970589355 1711814624 2048341706) := by
  rw [First12Slot2Tail16]
  exact horner_step _ _ _ _ _ First12Slot2Horner17 First12Slot2Cell16
def First12Slot2Tail15 : List WideExact := (word 933870357 0 0 0 0 0 0 0) :: First12Slot2Tail16
theorem First12Slot2Horner15 : horner PinnedGamma First12Slot2Tail15 = (word 1215346892 121730252 2043847907 856608724 609212333 690326710 1203653560 589611642) := by
  rw [First12Slot2Tail15]
  exact horner_step _ _ _ _ _ First12Slot2Horner16 First12Slot2Cell15
def First12Slot2Tail14 : List WideExact := (word 485298558 0 0 0 0 0 0 0) :: First12Slot2Tail15
theorem First12Slot2Horner14 : horner PinnedGamma First12Slot2Tail14 = (word 776516177 112666818 1151011546 863922242 941885581 1989460824 1737570713 862933587) := by
  rw [First12Slot2Tail14]
  exact horner_step _ _ _ _ _ First12Slot2Horner15 First12Slot2Cell14
def First12Slot2Tail13 : List WideExact := (word 1327060345 0 0 0 0 0 0 0) :: First12Slot2Tail14
theorem First12Slot2Horner13 : horner PinnedGamma First12Slot2Tail13 = (word 1038235440 1919757408 1270300741 229846956 744738822 1999346972 1004033859 613820993) := by
  rw [First12Slot2Tail13]
  exact horner_step _ _ _ _ _ First12Slot2Horner14 First12Slot2Cell13
def First12Slot2Tail12 : List WideExact := (word 297157597 0 0 0 0 0 0 0) :: First12Slot2Tail13
theorem First12Slot2Horner12 : horner PinnedGamma First12Slot2Tail12 = (word 656124573 2118194292 2091826177 607963454 1607989762 1856905636 107832776 214794004) := by
  rw [First12Slot2Tail12]
  exact horner_step _ _ _ _ _ First12Slot2Horner13 First12Slot2Cell12
def First12Slot2Tail11 : List WideExact := (word 1815295054 0 0 0 0 0 0 0) :: First12Slot2Tail12
theorem First12Slot2Horner11 : horner PinnedGamma First12Slot2Tail11 = (word 145308744 1870852394 722521883 1820970 1476768404 1433795141 770767764 166670724) := by
  rw [First12Slot2Tail11]
  exact horner_step _ _ _ _ _ First12Slot2Horner12 First12Slot2Cell11
def First12Slot2Tail10 : List WideExact := (word 489003210 0 0 0 0 0 0 0) :: First12Slot2Tail11
theorem First12Slot2Horner10 : horner PinnedGamma First12Slot2Tail10 = (word 589783651 811774040 1584972284 1957163466 884531010 902217586 557003891 1725194909) := by
  rw [First12Slot2Tail10]
  exact horner_step _ _ _ _ _ First12Slot2Horner11 First12Slot2Cell10
def First12Slot2Tail9 : List WideExact := (word 1459234441 0 0 0 0 0 0 0) :: First12Slot2Tail10
theorem First12Slot2Horner9 : horner PinnedGamma First12Slot2Tail9 = (word 1163983746 35876285 1019340730 809090760 551168259 1995808897 1009329526 256864331) := by
  rw [First12Slot2Tail9]
  exact horner_step _ _ _ _ _ First12Slot2Horner10 First12Slot2Cell9
def First12Slot2Tail8 : List WideExact := (word 1189304664 0 0 0 0 0 0 0) :: First12Slot2Tail9
theorem First12Slot2Horner8 : horner PinnedGamma First12Slot2Tail8 = (word 218907315 72035819 309421094 457303199 895756337 1160552911 1231356782 1613741596) := by
  rw [First12Slot2Tail8]
  exact horner_step _ _ _ _ _ First12Slot2Horner9 First12Slot2Cell8
def First12Slot2Tail7 : List WideExact := (word 672428368 0 0 0 0 0 0 0) :: First12Slot2Tail8
theorem First12Slot2Horner7 : horner PinnedGamma First12Slot2Tail7 = (word 1674782686 1249007228 2132914151 649195472 1765472211 931628656 812463456 158985620) := by
  rw [First12Slot2Tail7]
  exact horner_step _ _ _ _ _ First12Slot2Horner8 First12Slot2Cell7
def First12Slot2Tail6 : List WideExact := (word 1594241963 0 0 0 0 0 0 0) :: First12Slot2Tail7
theorem First12Slot2Horner6 : horner PinnedGamma First12Slot2Tail6 = (word 782334158 2144496264 1347206665 1549226781 868724423 2078917147 1472116155 1920912695) := by
  rw [First12Slot2Tail6]
  exact horner_step _ _ _ _ _ First12Slot2Horner7 First12Slot2Cell6
def First12Slot2Tail5 : List WideExact := (word 685319327 0 0 0 0 0 0 0) :: First12Slot2Tail6
theorem First12Slot2Horner5 : horner PinnedGamma First12Slot2Tail5 = (word 1269646689 2093396799 1023506630 1678185806 919658956 803935129 741627132 248616282) := by
  rw [First12Slot2Tail5]
  exact horner_step _ _ _ _ _ First12Slot2Horner6 First12Slot2Cell5
def First12Slot2Tail4 : List WideExact := (word 1740613636 0 0 0 0 0 0 0) :: First12Slot2Tail5
theorem First12Slot2Horner4 : horner PinnedGamma First12Slot2Tail4 = (word 681061974 1941848368 1227425508 1675519858 191270818 1167901774 1938145777 1997262860) := by
  rw [First12Slot2Tail4]
  exact horner_step _ _ _ _ _ First12Slot2Horner5 First12Slot2Cell4
def First12Slot2Tail3 : List WideExact := (word 1327704829 0 0 0 0 0 0 0) :: First12Slot2Tail4
theorem First12Slot2Horner3 : horner PinnedGamma First12Slot2Tail3 = (word 110967977 685504278 1267392476 294008386 826158591 609819943 1904652407 607745614) := by
  rw [First12Slot2Tail3]
  exact horner_step _ _ _ _ _ First12Slot2Horner4 First12Slot2Cell3
def First12Slot2Tail2 : List WideExact := (word 1900905646 0 0 0 0 0 0 0) :: First12Slot2Tail3
theorem First12Slot2Horner2 : horner PinnedGamma First12Slot2Tail2 = (word 1338651404 1968486977 1163062389 1163116582 2092502251 171818228 1274893016 571674017) := by
  rw [First12Slot2Tail2]
  exact horner_step _ _ _ _ _ First12Slot2Horner3 First12Slot2Cell2
def First12Slot2Tail1 : List WideExact := (word 969591230 0 0 0 0 0 0 0) :: First12Slot2Tail2
theorem First12Slot2Horner1 : horner PinnedGamma First12Slot2Tail1 = (word 1515193370 259259588 1769489148 2017526345 1030392362 78021635 1022747017 947479554) := by
  rw [First12Slot2Tail1]
  exact horner_step _ _ _ _ _ First12Slot2Horner2 First12Slot2Cell1
def First12Slot2Tail0 : List WideExact := (word 1203785530 0 0 0 0 0 0 0) :: First12Slot2Tail1
theorem First12Slot2Horner0 : horner PinnedGamma First12Slot2Tail0 = (word 269075899 975440882 1504006898 1475948167 398547699 657431101 270868447 386321542) := by
  rw [First12Slot2Tail0]
  exact horner_step _ _ _ _ _ First12Slot2Horner1 First12Slot2Cell0
theorem First12Slot2Spine : List.ofFn First12Slot2 = First12Slot2Tail0 := by rfl
attribute [local irreducible] PinnedGamma word
theorem First12Slot2Actual : TwoFoldExtraction.batchedWord
    (LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
      (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2) PinnedGamma
    (AspisR1.childIndex (⟨219971,by omega⟩ : Fin 262144) 2) = (word 269075899 975440882 1504006898 1475948167 398547699 657431101 270868447 386321542) := by
  rw [first_batched_horner,First12Word2,First12Slot2Spine,First12Slot2Horner0]
#print axioms First12Slot2Actual
end AspisRefine.PinnedArithmetic
