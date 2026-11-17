import AspisPinnedFirst19Inputs
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft OraclePortStoredDecisionDraftC4
open AspisRefine.Pinned AspisRefine.PinnedCertificates
attribute [local irreducible] proofBytes words
theorem First19Slot1Cell28 : (word 1016589382 688146061 445895054 134761874 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 0 0 0 0 0 0 0 0) = (word 1016589382 688146061 445895054 134761874 0 0 0 0) := by
  exact horner_zero_cell _ _
theorem First19Slot1Cell27 : (word 1629536940 1391964467 1891464043 1294415956 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1016589382 688146061 445895054 134761874 0 0 0 0) = (word 294281064 1895326555 1290829671 258784727 766888167 1689601826 894641156 1898919282) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1401093588014006532) 294281064 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3688601964344986488) 1895326555 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1538571175649364669) 1290829671 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2626338926780447529) 258784727 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1241123382683177631) 766888167 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3860596145630615463) 1689601826 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1136539191887760197) 894641156 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1932658071424391397) 1898919282 2147483647).mpr (by norm_num)
theorem First19Slot1Cell26 : (word 1375278277 2047814886 1772846432 2020446149 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 294281064 1895326555 1290829671 258784727 766888167 1689601826 894641156 1898919282) = (word 279986207 2070086853 2023630998 949863026 78269952 1632586721 570428357 236864210) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-8592456953292303289) 279986207 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20366192692072055823) 2070086853 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2945996602702907086) 2023630998 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12882180819305651208) 949863026 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-6330231249485083246) 78269952 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17299617826476531291) 1632586721 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (922536282861930508) 570428357 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10924817199543927831) 236864210 2147483647).mpr (by norm_num)
theorem First19Slot1Cell25 : (word 1052837203 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 279986207 2070086853 2023630998 949863026 78269952 1632586721 570428357 236864210) = (word 446116396 24810893 1078377611 2051015000 1886186667 870865576 676534121 516878243) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-2256831929016192118) 446116396 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17692347641367291047) 24810893 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1649202581516515695) 1078377611 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11339752011651496087) 2051015000 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2926166264250067430) 1886186667 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13802786258168948916) 870865576 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1159946293123034469) 676534121 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10309046401000849783) 516878243 2147483647).mpr (by norm_num)
theorem First19Slot1Cell24 : (word 39789278 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 446116396 24810893 1078377611 2051015000 1886186667 870865576 676534121 516878243) = (word 224394885 1257806477 403581347 604916740 1280624662 2135322780 24021584 916889573) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4433211901443580929) 224394885 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17777248116526655639) 1257806477 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2785357567692308924) 403581347 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10562418281382399252) 604916740 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (285976305447783480) 1280624662 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10970845339435001135) 2135322780 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2113242342395153634) 24021584 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10552778300617433083) 916889573 2147483647).mpr (by norm_num)
theorem First19Slot1Cell23 : (word 1616822775 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 224394885 1257806477 403581347 604916740 1280624662 2135322780 24021584 916889573) = (word 1878561079 1299274080 1175442194 60433299 1238601458 1122007456 103207273 303598062) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-8782066885706848299) 1878561079 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11461106822892833153) 1299274080 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2921234444211424877) 1175442194 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10791460964559762028) 60433299 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-5268551660081324392) 1238601458 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10501017861108679015) 1122007456 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1124329807906363029) 103207273 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8848579120771078724) 303598062 2147483647).mpr (by norm_num)
theorem First19Slot1Cell22 : (word 525666059 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1878561079 1299274080 1175442194 60433299 1238601458 1122007456 103207273 303598062) = (word 1179891014 222685116 1017231215 497298904 2096977013 233482958 580382317 1757484798) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (2164415199526821110) 1179891014 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12086120194835012393) 222685116 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3862915581915827436) 1017231215 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9647918314434566312) 497298904 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2852214112615866678) 2096977013 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11263531252491908813) 233482958 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3990391531467341443) 580382317 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7232856892018560242) 1757484798 2147483647).mpr (by norm_num)
theorem First19Slot1Cell21 : (word 27031745 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1179891014 222685116 1017231215 497298904 2096977013 233482958 580382317 1757484798) = (word 329545414 1672809767 43093141 1614096986 1825988582 214752006 222856714 1623709774) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-3753557290832947273) 329545414 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17146126931063635441) 1672809767 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4363399652183489241) 43093141 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9477548666784260544) 1614096986 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (264522527747789882) 1825988582 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12753873931997225338) 214752006 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4588645327299165391) 222856714 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8525912314638211109) 1623709774 2147483647).mpr (by norm_num)
theorem First19Slot1Cell20 : (word 1762215597 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 329545414 1672809767 43093141 1614096986 1825988582 214752006 222856714 1623709774) = (word 431974243 296201428 2078939255 1237231286 953659240 2039613615 1518537905 544260512) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-12810267448921172955) 431974243 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15034642379990375844) 296201428 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1330227664671871361) 2078939255 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10604991902650836687) 1237231286 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-7288317870694314908) 953659240 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12124650545814910416) 2039613615 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1231643127006992770) 1518537905 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9201613342245608564) 544260512 2147483647).mpr (by norm_num)
theorem First19Slot1Cell19 : (word 457129400 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 431974243 296201428 2078939255 1237231286 953659240 2039613615 1518537905 544260512) = (word 2100093748 1326140668 1227903233 1091227060 1238811089 1104252994 1236889311 449756274) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-349427711474681725) 2100093748 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (23766640942926473455) 1326140668 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1666422810658974610) 1227903233 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13072046003366417544) 1091227060 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1777554896128604236) 1238811089 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16112645327250150690) 1104252994 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3844384853403725711) 1236889311 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12463218624122994131) 449756274 2147483647).mpr (by norm_num)
theorem First19Slot1Cell18 : (word 1975814673 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 2100093748 1326140668 1227903233 1091227060 1238811089 1104252994 1236889311 449756274) = (word 1350809769 1846813842 1611660291 1987952117 499860981 1447469285 632189444 1627380962) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1150490953364340175) 1350809769 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21149829718967423081) 1846813842 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4324186310300060399) 1611660291 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13324622557545536182) 1987952117 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3826925671030150326) 499860981 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17043579610974434860) 1447469285 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4096472827781923161) 632189444 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10694061428705197173) 1627380962 2147483647).mpr (by norm_num)
theorem First19Slot1Cell17 : (word 1986046164 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1350809769 1846813842 1611660291 1987952117 499860981 1447469285 632189444 1627380962) = (word 1047043855 576126523 1995909043 720465330 904986402 473400590 302537108 959579179) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-11464508099635914286) 1047043855 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (23683200325485837255) 576126523 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2203065497508061056) 1995909043 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14816571903609887333) 720465330 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-6425859953884693938) 904986402 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19003481189647624736) 473400590 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-670094917097117406) 302537108 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14169207636996373916) 959579179 2147483647).mpr (by norm_num)
theorem First19Slot1Cell16 : (word 466899367 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1047043855 576126523 1995909043 720465330 904986402 473400590 302537108 959579179) = (word 1102364965 633838322 1716845359 538408443 132093577 1899293966 325110862 1953050463) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-874850545666559739) 1102364965 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16276018725080500567) 633838322 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3185923276306621057) 1716845359 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8456924259659114076) 538408443 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (321899202440354636) 132093577 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11549801600375760467) 1899293966 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4118204807931703653) 325110862 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8672339655669350766) 1953050463 2147483647).mpr (by norm_num)
theorem First19Slot1Cell15 : (word 1623375323 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1102364965 633838322 1716845359 538408443 132093577 1899293966 325110862 1953050463) = (word 1703010264 355286502 1332392183 147168371 1430379771 1952539213 1931102655 1890264260) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-9064102052898655887) 1703010264 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17825085682535523305) 355286502 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2412532491914001406) 1332392183 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10868985633256821439) 147168371 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-5323184073365955479) 1430379771 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14849961944805674719) 1952539213 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (452373417208576844) 1931102655 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10954694103943437380) 1890264260 2147483647).mpr (by norm_num)
theorem First19Slot1Cell14 : (word 1163600936 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1703010264 355286502 1332392183 147168371 1430379771 1952539213 1931102655 1890264260) = (word 1014000927 1598780116 2039739853 1686346145 562609184 968869861 1864134920 243427569) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-1919502261567402138) 1014000927 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (26014144317515486708) 1598780116 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2935867839083928912) 2039739853 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14781788776937860216) 1686346145 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2357852968836345487) 562609184 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20801589535054207216) 968869861 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5191817146149264552) 1864134920 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12185944217692410247) 243427569 2147483647).mpr (by norm_num)
theorem First19Slot1Cell13 : (word 546927776 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1014000927 1598780116 2039739853 1686346145 562609184 968869861 1864134920 243427569) = (word 1867121711 2050490664 392751410 1737983879 1206688467 1641269328 516169947 1198998039) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1470859760557813214) 1867121711 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (26295534101723021119) 2050490664 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2700016427963261932) 392751410 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13781069555777872903) 1737983879 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2406131232248431516) 1206688467 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18752414780245924998) 1641269328 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3974517804730907413) 516169947 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12304722681624850921) 1198998039 2147483647).mpr (by norm_num)
theorem First19Slot1Cell12 : (word 441597653 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1867121711 2050490664 392751410 1737983879 1206688467 1641269328 516169947 1198998039) = (word 1492531842 1669910156 567835196 62800588 192078602 790995280 510156550 233857504) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-10624970264559145256) 1492531842 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19251802290531632683) 1669910156 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1283389574668123578) 567835196 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15107913237597394098) 62800588 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4488614269444134698) 192078602 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17444458440062094399) 790995280 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1303746654547473312) 510156550 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12408332261899493623) 233857504 2147483647).mpr (by norm_num)
theorem First19Slot1Cell11 : (word 414730673 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1492531842 1669910156 567835196 62800588 192078602 790995280 510156550 233857504) = (word 734921322 620698502 699436859 1455484490 978305099 1141290939 920540235 296121621) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (743454671060562495) 734921322 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10050791954746699636) 620698502 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (946002884773727746) 699436859 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7666321908903211000) 1455484490 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (907804661415504188) 978305099 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10321832250824044604) 1141290939 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1500500565857706410) 920540235 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5140846025366736034) 296121621 2147483647).mpr (by norm_num)
theorem First19Slot1Cell10 : (word 1701462475 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 734921322 620698502 699436859 1455484490 978305099 1141290939 920540235 296121621) = (word 1210069495 1422256763 672452279 61343705 1571650662 1541827304 806186711 1304785592) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-2975530100005102671) 1210069495 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15618836174519625977) 1422256763 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1026190643532744911) 672452279 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9967988513074656860) 61343705 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (393061653685771627) 1571650662 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11340380158698990479) 1541827304 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (999077618946051901) 806186711 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8824700789392289149) 1304785592 2147483647).mpr (by norm_num)
theorem First19Slot1Cell9 : (word 1018750352 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1210069495 1422256763 672452279 61343705 1571650662 1541827304 806186711 1304785592) = (word 868353528 1349386980 1987718097 257832491 959518213 995751453 944225736 93784001) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-3797704623454005647) 868353528 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17085453381624303673) 1349386980 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1063519184852707761) 1987718097 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12347142797041237055) 257832491 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-928291580455616878) 959518213 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15325010533728335445) 995751453 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2687825990631921353) 944225736 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9218240017036181206) 93784001 2147483647).mpr (by norm_num)
theorem First19Slot1Cell8 : (word 182413963 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 868353528 1349386980 1987718097 257832491 959518213 995751453 944225736 93784001) = (word 2019224282 1639238631 1124858790 238546620 633622506 1326710581 1869979946 899499571) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (5108104348946376491) 2019224282 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17803701106087158844) 1639238631 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3930316209562937372) 1124858790 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10243314292814827154) 238546620 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3642149926851135434) 633622506 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13319945782030243575) 1326710581 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5586758452050743997) 1869979946 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8457044128262413450) 899499571 2147483647).mpr (by norm_num)
theorem First19Slot1Cell7 : (word 231191067 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 2019224282 1639238631 1124858790 238546620 633622506 1326710581 1869979946 899499571) = (word 1600228462 2079697581 1415843762 1274036963 1259380105 150954219 1614989698 1197604850) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1790113419512383255) 1600228462 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22791433493187316389) 2079697581 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2813921581553283624) 1415843762 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13496864143471494661) 1274036963 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3371107007695123868) 1259380105 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19575897115108852604) 150954219 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4308229010010077847) 1614989698 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9954538377453158429) 1197604850 2147483647).mpr (by norm_num)
theorem First19Slot1Cell6 : (word 419226041 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1600228462 2079697581 1415843762 1274036963 1259380105 150954219 1614989698 1197604850) = (word 97182752 1130668560 932700161 240084900 1098965187 1848836672 1272765173 258940362) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-1706997968803211432) 97182752 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (25770106953314402961) 1130668560 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3610349445992074398) 932700161 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13968084168406348426) 240084900 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (667146883012789159) 1098965187 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20080860566205753767) 1848836672 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4276525968432713609) 1272765173 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11500884309258562327) 258940362 2147483647).mpr (by norm_num)
theorem First19Slot1Cell5 : (word 886382500 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 97182752 1130668560 932700161 240084900 1098965187 1848836672 1272765173 258940362) = (word 1474270746 2109419117 1607902379 1231191026 157261604 363265487 1893474206 1792398216) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (525554013706996972) 1474270746 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16347361197768585631) 2109419117 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (440718368150595233) 1607902379 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10918774497235692756) 1231191026 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1029798071947130716) 157261604 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12757231915817330720) 363265487 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2748053720944477957) 1893474206 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8303984989584389843) 1792398216 2147483647).mpr (by norm_num)
theorem First19Slot1Cell4 : (word 2009527368 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1474270746 2109419117 1607902379 1231191026 157261604 363265487 1893474206 1792398216) = (word 122534395 1569224524 1870842726 1799103161 130308570 43696985 105033962 866290481) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-5132027806405952977) 122534395 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (27634590309488583765) 1569224524 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (399181932986789810) 1870842726 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13778586306681332794) 1799103161 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2481573952780697964) 130308570 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21934741116913651115) 43696985 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2504293544022285694) 105033962 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12079854768057090909) 866290481 2147483647).mpr (by norm_num)
theorem First19Slot1Cell3 : (word 654954050 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 122534395 1569224524 1870842726 1799103161 130308570 43696985 105033962 866290481) = (word 1261463588 996191400 2090429499 1585176972 267425238 195730009 856884769 89627127) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-7141722020937898796) 1261463588 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16016049060273704222) 996191400 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1301705620084582153) 2090429499 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8117313358453991055) 1585176972 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-5854058694392927085) 267425238 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10864787732272227477) 195730009 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-14424812156255050) 856884769 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9286642903106849004) 89627127 2147483647).mpr (by norm_num)
theorem First19Slot1Cell2 : (word 924336311 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1261463588 996191400 2090429499 1585176972 267425238 195730009 856884769 89627127) = (word 1491467340 343669063 1668697377 1115632098 1453355669 1871822156 1534213378 1835095745) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (2001065486134775650) 1491467340 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18750236708691740512) 343669063 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3647377167223496886) 1668697377 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9078516073330144599) 1115632098 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2476282621230147260) 1453355669 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12706018495383997513) 1871822156 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3651419300395833342) 1534213378 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9232538121665525181) 1835095745 2147483647).mpr (by norm_num)
theorem First19Slot1Cell1 : (word 1295622726 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1491467340 343669063 1668697377 1115632098 1453355669 1871822156 1534213378 1835095745) = (word 2000354512 767110166 80883307 1613000927 1337794503 1337290764 1556784210 1616017996) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-5331544849404009368) 2000354512 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (27037378269699181438) 767110166 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2094259527610372743) 80883307 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15363352974394474649) 1613000927 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (55483559220274118) 1337794503 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20376846404956666968) 1337290764 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3831348367413429821) 1556784210 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14063823506923651163) 1616017996 2147483647).mpr (by norm_num)
theorem First19Slot1Cell0 : (word 23263407 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 2000354512 767110166 80883307 1613000927 1337794503 1337290764 1556784210 1616017996) = (word 528685714 1755394733 1465270086 443996450 14802987 1629457016 1501635692 1345344009) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-8528070868558499553) 528685714 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22562846951847659300) 1755394733 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (898532637116058094) 1465270086 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14385170156222550282) 443996450 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-865735320486196341) 14802987 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18673395258994529882) 1629457016 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (499426926673559587) 1501635692 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11879158508177445524) 1345344009 2147483647).mpr (by norm_num)
def First19Slot1Tail29 : List WideExact := []
theorem First19Slot1Horner29 : horner PinnedGamma First19Slot1Tail29 = (word 0 0 0 0 0 0 0 0) := by rfl
def First19Slot1Tail28 : List WideExact := (word 1016589382 688146061 445895054 134761874 0 0 0 0) :: First19Slot1Tail29
theorem First19Slot1Horner28 : horner PinnedGamma First19Slot1Tail28 = (word 1016589382 688146061 445895054 134761874 0 0 0 0) := by
  rw [First19Slot1Tail28]
  exact horner_step _ _ _ _ _ First19Slot1Horner29 First19Slot1Cell28
def First19Slot1Tail27 : List WideExact := (word 1629536940 1391964467 1891464043 1294415956 0 0 0 0) :: First19Slot1Tail28
theorem First19Slot1Horner27 : horner PinnedGamma First19Slot1Tail27 = (word 294281064 1895326555 1290829671 258784727 766888167 1689601826 894641156 1898919282) := by
  rw [First19Slot1Tail27]
  exact horner_step _ _ _ _ _ First19Slot1Horner28 First19Slot1Cell27
def First19Slot1Tail26 : List WideExact := (word 1375278277 2047814886 1772846432 2020446149 0 0 0 0) :: First19Slot1Tail27
theorem First19Slot1Horner26 : horner PinnedGamma First19Slot1Tail26 = (word 279986207 2070086853 2023630998 949863026 78269952 1632586721 570428357 236864210) := by
  rw [First19Slot1Tail26]
  exact horner_step _ _ _ _ _ First19Slot1Horner27 First19Slot1Cell26
def First19Slot1Tail25 : List WideExact := (word 1052837203 0 0 0 0 0 0 0) :: First19Slot1Tail26
theorem First19Slot1Horner25 : horner PinnedGamma First19Slot1Tail25 = (word 446116396 24810893 1078377611 2051015000 1886186667 870865576 676534121 516878243) := by
  rw [First19Slot1Tail25]
  exact horner_step _ _ _ _ _ First19Slot1Horner26 First19Slot1Cell25
def First19Slot1Tail24 : List WideExact := (word 39789278 0 0 0 0 0 0 0) :: First19Slot1Tail25
theorem First19Slot1Horner24 : horner PinnedGamma First19Slot1Tail24 = (word 224394885 1257806477 403581347 604916740 1280624662 2135322780 24021584 916889573) := by
  rw [First19Slot1Tail24]
  exact horner_step _ _ _ _ _ First19Slot1Horner25 First19Slot1Cell24
def First19Slot1Tail23 : List WideExact := (word 1616822775 0 0 0 0 0 0 0) :: First19Slot1Tail24
theorem First19Slot1Horner23 : horner PinnedGamma First19Slot1Tail23 = (word 1878561079 1299274080 1175442194 60433299 1238601458 1122007456 103207273 303598062) := by
  rw [First19Slot1Tail23]
  exact horner_step _ _ _ _ _ First19Slot1Horner24 First19Slot1Cell23
def First19Slot1Tail22 : List WideExact := (word 525666059 0 0 0 0 0 0 0) :: First19Slot1Tail23
theorem First19Slot1Horner22 : horner PinnedGamma First19Slot1Tail22 = (word 1179891014 222685116 1017231215 497298904 2096977013 233482958 580382317 1757484798) := by
  rw [First19Slot1Tail22]
  exact horner_step _ _ _ _ _ First19Slot1Horner23 First19Slot1Cell22
def First19Slot1Tail21 : List WideExact := (word 27031745 0 0 0 0 0 0 0) :: First19Slot1Tail22
theorem First19Slot1Horner21 : horner PinnedGamma First19Slot1Tail21 = (word 329545414 1672809767 43093141 1614096986 1825988582 214752006 222856714 1623709774) := by
  rw [First19Slot1Tail21]
  exact horner_step _ _ _ _ _ First19Slot1Horner22 First19Slot1Cell21
def First19Slot1Tail20 : List WideExact := (word 1762215597 0 0 0 0 0 0 0) :: First19Slot1Tail21
theorem First19Slot1Horner20 : horner PinnedGamma First19Slot1Tail20 = (word 431974243 296201428 2078939255 1237231286 953659240 2039613615 1518537905 544260512) := by
  rw [First19Slot1Tail20]
  exact horner_step _ _ _ _ _ First19Slot1Horner21 First19Slot1Cell20
def First19Slot1Tail19 : List WideExact := (word 457129400 0 0 0 0 0 0 0) :: First19Slot1Tail20
theorem First19Slot1Horner19 : horner PinnedGamma First19Slot1Tail19 = (word 2100093748 1326140668 1227903233 1091227060 1238811089 1104252994 1236889311 449756274) := by
  rw [First19Slot1Tail19]
  exact horner_step _ _ _ _ _ First19Slot1Horner20 First19Slot1Cell19
def First19Slot1Tail18 : List WideExact := (word 1975814673 0 0 0 0 0 0 0) :: First19Slot1Tail19
theorem First19Slot1Horner18 : horner PinnedGamma First19Slot1Tail18 = (word 1350809769 1846813842 1611660291 1987952117 499860981 1447469285 632189444 1627380962) := by
  rw [First19Slot1Tail18]
  exact horner_step _ _ _ _ _ First19Slot1Horner19 First19Slot1Cell18
def First19Slot1Tail17 : List WideExact := (word 1986046164 0 0 0 0 0 0 0) :: First19Slot1Tail18
theorem First19Slot1Horner17 : horner PinnedGamma First19Slot1Tail17 = (word 1047043855 576126523 1995909043 720465330 904986402 473400590 302537108 959579179) := by
  rw [First19Slot1Tail17]
  exact horner_step _ _ _ _ _ First19Slot1Horner18 First19Slot1Cell17
def First19Slot1Tail16 : List WideExact := (word 466899367 0 0 0 0 0 0 0) :: First19Slot1Tail17
theorem First19Slot1Horner16 : horner PinnedGamma First19Slot1Tail16 = (word 1102364965 633838322 1716845359 538408443 132093577 1899293966 325110862 1953050463) := by
  rw [First19Slot1Tail16]
  exact horner_step _ _ _ _ _ First19Slot1Horner17 First19Slot1Cell16
def First19Slot1Tail15 : List WideExact := (word 1623375323 0 0 0 0 0 0 0) :: First19Slot1Tail16
theorem First19Slot1Horner15 : horner PinnedGamma First19Slot1Tail15 = (word 1703010264 355286502 1332392183 147168371 1430379771 1952539213 1931102655 1890264260) := by
  rw [First19Slot1Tail15]
  exact horner_step _ _ _ _ _ First19Slot1Horner16 First19Slot1Cell15
def First19Slot1Tail14 : List WideExact := (word 1163600936 0 0 0 0 0 0 0) :: First19Slot1Tail15
theorem First19Slot1Horner14 : horner PinnedGamma First19Slot1Tail14 = (word 1014000927 1598780116 2039739853 1686346145 562609184 968869861 1864134920 243427569) := by
  rw [First19Slot1Tail14]
  exact horner_step _ _ _ _ _ First19Slot1Horner15 First19Slot1Cell14
def First19Slot1Tail13 : List WideExact := (word 546927776 0 0 0 0 0 0 0) :: First19Slot1Tail14
theorem First19Slot1Horner13 : horner PinnedGamma First19Slot1Tail13 = (word 1867121711 2050490664 392751410 1737983879 1206688467 1641269328 516169947 1198998039) := by
  rw [First19Slot1Tail13]
  exact horner_step _ _ _ _ _ First19Slot1Horner14 First19Slot1Cell13
def First19Slot1Tail12 : List WideExact := (word 441597653 0 0 0 0 0 0 0) :: First19Slot1Tail13
theorem First19Slot1Horner12 : horner PinnedGamma First19Slot1Tail12 = (word 1492531842 1669910156 567835196 62800588 192078602 790995280 510156550 233857504) := by
  rw [First19Slot1Tail12]
  exact horner_step _ _ _ _ _ First19Slot1Horner13 First19Slot1Cell12
def First19Slot1Tail11 : List WideExact := (word 414730673 0 0 0 0 0 0 0) :: First19Slot1Tail12
theorem First19Slot1Horner11 : horner PinnedGamma First19Slot1Tail11 = (word 734921322 620698502 699436859 1455484490 978305099 1141290939 920540235 296121621) := by
  rw [First19Slot1Tail11]
  exact horner_step _ _ _ _ _ First19Slot1Horner12 First19Slot1Cell11
def First19Slot1Tail10 : List WideExact := (word 1701462475 0 0 0 0 0 0 0) :: First19Slot1Tail11
theorem First19Slot1Horner10 : horner PinnedGamma First19Slot1Tail10 = (word 1210069495 1422256763 672452279 61343705 1571650662 1541827304 806186711 1304785592) := by
  rw [First19Slot1Tail10]
  exact horner_step _ _ _ _ _ First19Slot1Horner11 First19Slot1Cell10
def First19Slot1Tail9 : List WideExact := (word 1018750352 0 0 0 0 0 0 0) :: First19Slot1Tail10
theorem First19Slot1Horner9 : horner PinnedGamma First19Slot1Tail9 = (word 868353528 1349386980 1987718097 257832491 959518213 995751453 944225736 93784001) := by
  rw [First19Slot1Tail9]
  exact horner_step _ _ _ _ _ First19Slot1Horner10 First19Slot1Cell9
def First19Slot1Tail8 : List WideExact := (word 182413963 0 0 0 0 0 0 0) :: First19Slot1Tail9
theorem First19Slot1Horner8 : horner PinnedGamma First19Slot1Tail8 = (word 2019224282 1639238631 1124858790 238546620 633622506 1326710581 1869979946 899499571) := by
  rw [First19Slot1Tail8]
  exact horner_step _ _ _ _ _ First19Slot1Horner9 First19Slot1Cell8
def First19Slot1Tail7 : List WideExact := (word 231191067 0 0 0 0 0 0 0) :: First19Slot1Tail8
theorem First19Slot1Horner7 : horner PinnedGamma First19Slot1Tail7 = (word 1600228462 2079697581 1415843762 1274036963 1259380105 150954219 1614989698 1197604850) := by
  rw [First19Slot1Tail7]
  exact horner_step _ _ _ _ _ First19Slot1Horner8 First19Slot1Cell7
def First19Slot1Tail6 : List WideExact := (word 419226041 0 0 0 0 0 0 0) :: First19Slot1Tail7
theorem First19Slot1Horner6 : horner PinnedGamma First19Slot1Tail6 = (word 97182752 1130668560 932700161 240084900 1098965187 1848836672 1272765173 258940362) := by
  rw [First19Slot1Tail6]
  exact horner_step _ _ _ _ _ First19Slot1Horner7 First19Slot1Cell6
def First19Slot1Tail5 : List WideExact := (word 886382500 0 0 0 0 0 0 0) :: First19Slot1Tail6
theorem First19Slot1Horner5 : horner PinnedGamma First19Slot1Tail5 = (word 1474270746 2109419117 1607902379 1231191026 157261604 363265487 1893474206 1792398216) := by
  rw [First19Slot1Tail5]
  exact horner_step _ _ _ _ _ First19Slot1Horner6 First19Slot1Cell5
def First19Slot1Tail4 : List WideExact := (word 2009527368 0 0 0 0 0 0 0) :: First19Slot1Tail5
theorem First19Slot1Horner4 : horner PinnedGamma First19Slot1Tail4 = (word 122534395 1569224524 1870842726 1799103161 130308570 43696985 105033962 866290481) := by
  rw [First19Slot1Tail4]
  exact horner_step _ _ _ _ _ First19Slot1Horner5 First19Slot1Cell4
def First19Slot1Tail3 : List WideExact := (word 654954050 0 0 0 0 0 0 0) :: First19Slot1Tail4
theorem First19Slot1Horner3 : horner PinnedGamma First19Slot1Tail3 = (word 1261463588 996191400 2090429499 1585176972 267425238 195730009 856884769 89627127) := by
  rw [First19Slot1Tail3]
  exact horner_step _ _ _ _ _ First19Slot1Horner4 First19Slot1Cell3
def First19Slot1Tail2 : List WideExact := (word 924336311 0 0 0 0 0 0 0) :: First19Slot1Tail3
theorem First19Slot1Horner2 : horner PinnedGamma First19Slot1Tail2 = (word 1491467340 343669063 1668697377 1115632098 1453355669 1871822156 1534213378 1835095745) := by
  rw [First19Slot1Tail2]
  exact horner_step _ _ _ _ _ First19Slot1Horner3 First19Slot1Cell2
def First19Slot1Tail1 : List WideExact := (word 1295622726 0 0 0 0 0 0 0) :: First19Slot1Tail2
theorem First19Slot1Horner1 : horner PinnedGamma First19Slot1Tail1 = (word 2000354512 767110166 80883307 1613000927 1337794503 1337290764 1556784210 1616017996) := by
  rw [First19Slot1Tail1]
  exact horner_step _ _ _ _ _ First19Slot1Horner2 First19Slot1Cell1
def First19Slot1Tail0 : List WideExact := (word 23263407 0 0 0 0 0 0 0) :: First19Slot1Tail1
theorem First19Slot1Horner0 : horner PinnedGamma First19Slot1Tail0 = (word 528685714 1755394733 1465270086 443996450 14802987 1629457016 1501635692 1345344009) := by
  rw [First19Slot1Tail0]
  exact horner_step _ _ _ _ _ First19Slot1Horner1 First19Slot1Cell0
theorem First19Slot1Spine : List.ofFn First19Slot1 = First19Slot1Tail0 := by rfl
attribute [local irreducible] PinnedGamma word
theorem First19Slot1Actual : TwoFoldExtraction.batchedWord
    (LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
      (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2) PinnedGamma
    (AspisR1.childIndex (⟨165038,by omega⟩ : Fin 262144) 1) = (word 528685714 1755394733 1465270086 443996450 14802987 1629457016 1501635692 1345344009) := by
  rw [first_batched_horner,First19Word1,First19Slot1Spine,First19Slot1Horner0]
#print axioms First19Slot1Actual
end AspisRefine.PinnedArithmetic
