import AspisPinnedFirst14Inputs
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft OraclePortStoredDecisionDraftC4
open AspisRefine.Pinned AspisRefine.PinnedCertificates
attribute [local irreducible] proofBytes words
theorem First14Slot0Cell28 : (word 253152731 330726297 1439188493 1063255676 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 0 0 0 0 0 0 0 0) = (word 253152731 330726297 1439188493 1063255676 0 0 0 0) := by
  exact horner_zero_cell _ _
theorem First14Slot0Cell27 : (word 1821568540 156604305 455237382 1309963418 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 253152731 330726297 1439188493 1063255676 0 0 0 0) = (word 588990784 1614603145 1247567187 322600087 294469713 635458616 1002386005 868842952) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-215468623683762075) 588990784 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8179680838405112515) 1614603145 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1187890937899246668) 1247567187 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3478631931722945015) 322600087 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-277169615170262807) 294469713 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4495569636944339631) 635458616 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1327353441280313469) 1002386005 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4780971326260553113) 868842952 2147483647).mpr (by norm_num)
theorem First14Slot0Cell26 : (word 63446053 1143056492 80253280 1191020285 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 588990784 1614603145 1247567187 322600087 294469713 635458616 1002386005 868842952) = (word 1552036035 789340408 175942035 798834915 1141329226 860261415 2085208211 2107118138) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-1425627772938362220) 1552036035 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16337355979942820748) 789340408 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (144893681071497601) 175942035 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8978631804670459077) 798834915 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1356873200319826108) 1141329226 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13252187653831661370) 860261415 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2298019074464110651) 2085208211 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7425144495823470353) 2107118138 2147483647).mpr (by norm_num)
theorem First14Slot0Cell25 : (word 724955851 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1552036035 789340408 175942035 798834915 1141329226 860261415 2085208211 2107118138) = (word 228448301 1396730634 840394788 1939710097 653767105 1893468594 1827254823 985799486) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-6736448366943195039) 228448301 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (23788658259606099385) 1396730634 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1048117224830670340) 840394788 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13042908868782993289) 1939710097 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-709187915214305521) 653767105 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19517928085018169681) 1893468594 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2048942408167265696) 1827254823 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10343292134209919090) 985799486 2147483647).mpr (by norm_num)
theorem First14Slot0Cell24 : (word 659652163 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 228448301 1396730634 840394788 1939710097 653767105 1893468594 1827254823 985799486) = (word 28818944 621500384 1242440567 1137760777 67741930 1562599467 522587554 1337409448) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-8505463853439864159) 28818944 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (24560969500144904344) 621500384 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2782240641709038153) 1242440567 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14779757091502972029) 1137760777 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3843815822619730645) 67741930 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18396100488115992653) 1562599467 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-746227511425478254) 522587554 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13044639864554226166) 1337409448 2147483647).mpr (by norm_num)
theorem First14Slot0Cell23 : (word 1974515023 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 28818944 621500384 1242440567 1137760777 67741930 1562599467 522587554 1337409448) = (word 1138745138 1802047213 3715886 30081226 1378638844 1306371130 1297595453 107024482) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-9567876226418231123) 1138745138 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15671494696569431072) 1802047213 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3734456671806710708) 3715886 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9197789549529450254) 30081226 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-6160077730761779172) 1378638844 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11688981887550647815) 1306371130 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1230412249731016938) 1297595453 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9658810572292691531) 107024482 2147483647).mpr (by norm_num)
theorem First14Slot0Cell22 : (word 1389819571 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1138745138 1802047213 3715886 30081226 1378638844 1306371130 1297595453 107024482) = (word 1146809867 1747235562 1754618988 239317691 2017018598 2075542996 1693305615 646487057) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1934065076187992618) 1146809867 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14102411428106930676) 1747235562 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2125049799774959963) 1754618988 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11094486167349142002) 239317691 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2958943555870569453) 2017018598 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13248401931287574296) 2075542996 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2748755694493808020) 1693305615 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6561026141001201417) 646487057 2147483647).mpr (by norm_num)
theorem First14Slot0Cell21 : (word 1432244077 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1146809867 1747235562 1754618988 239317691 2017018598 2075542996 1693305615 646487057) = (word 115534324 1351365139 1301507576 299979480 1122658871 1219792367 26706546 1053866842) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (3015515596150301449) 115534324 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (25834110358581792016) 1351365139 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4055817269341658453) 1301507576 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16568664262717858331) 299979480 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3776408573431081737) 1122658871 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20475823848819987279) 1219792367 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6469710121336665161) 26706546 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12615187315051753291) 1053866842 2147483647).mpr (by norm_num)
theorem First14Slot0Cell20 : (word 1998309579 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 115534324 1351365139 1301507576 299979480 1122658871 1219792367 26706546 1053866842) = (word 1581404208 1245311674 1968795885 1994147010 1669291736 1310743709 1632961633 66039426) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-5198530140077025425) 1581404208 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13067217246953785603) 1245311674 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-798916448607660676) 1968795885 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9214889768353565161) 1994147010 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4133090709459255538) 1669291736 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10612638310307268602) 1310743709 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1534027506468853914) 1632961633 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8189732945815150862) 66039426 2147483647).mpr (by norm_num)
theorem First14Slot0Cell19 : (word 1336766301 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1581404208 1245311674 1968795885 1994147010 1669291736 1310743709 1632961633 66039426) = (word 671739134 1113286912 641137297 916874078 1012928474 678681098 1505823802 1339096657) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (2214148985400423283) 671739134 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (27282069044332635771) 1113286912 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5382067157915211631) 641137297 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15955310380046948056) 916874078 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4850228429934632379) 1012928474 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19310140714330688687) 678681098 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5257979072550591490) 1505823802 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13950429961993927176) 1339096657 2147483647).mpr (by norm_num)
theorem First14Slot0Cell18 : (word 756601024 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 671739134 1113286912 641137297 916874078 1012928474 678681098 1505823802 1339096657) = (word 131618286 1007217745 1596251981 1240234250 410771956 1775768835 888651017 1563304272) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4873200624002760133) 131618286 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20032748496355569424) 1007217745 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (537422866035654862) 1596251981 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11038486804222922369) 1240234250 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1471258406406730392) 410771956 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15499706667039460049) 1775768835 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1844029528369340125) 888651017 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9177554706010189452) 1563304272 2147483647).mpr (by norm_num)
theorem First14Slot0Cell17 : (word 1211933374 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 131618286 1007217745 1596251981 1240234250 410771956 1775768835 888651017 1563304272) = (word 1874834772 167127174 473278785 1947593564 1649875168 2087211356 284009497 190263083) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-9514712396815020450) 1874834772 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21003368165023957088) 167127174 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3145463634234997177) 473278785 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12167440652037983677) 1947593564 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-5987041267811117694) 1649875168 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15713655120162198834) 2087211356 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-84187294323190811) 284009497 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12038478194931967715) 190263083 2147483647).mpr (by norm_num)
theorem First14Slot0Cell16 : (word 188177897 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1874834772 167127174 473278785 1947593564 1649875168 2087211356 284009497 190263083) = (word 1036775249 1500419443 670805085 1087080957 1735154857 1640145201 481046440 1847597754) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-5186194494189596633) 1036775249 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14843105948191684865) 1500419443 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2004882384093585549) 670805085 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12592794042808818446) 1087080957 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1382450130716554886) 1735154857 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11743847921811821122) 1640145201 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (253326418545750422) 481046440 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11134467493363774550) 1847597754 2147483647).mpr (by norm_num)
theorem First14Slot0Cell15 : (word 1185113185 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1036775249 1500419443 670805085 1087080957 1735154857 1640145201 481046440 1847597754) = (word 722604602 2104505665 1949530055 146744264 845288157 1243939448 243555587 378161043) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-11292007030723929249) 722604602 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19529342836986339728) 2104505665 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1207777702720225632) 1949530055 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14207429273834834040) 146744264 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-5590407459990909235) 845288157 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16682167690757870643) 1243939448 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (185040316689126051) 243555587 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12078722171808631789) 378161043 2147483647).mpr (by norm_num)
theorem First14Slot0Cell14 : (word 1147832507 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 722604602 2104505665 1949530055 146744264 845288157 1243939448 243555587 378161043) = (word 592605575 1025955318 219702127 745305949 1366871100 2086572462 1943956088 1319722990) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (782615955071672166) 592605575 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15490222272550416327) 1025955318 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1250588169349524686) 219702127 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10637012158940967668) 745305949 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-706959586684826564) 1366871100 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12954365161079063735) 2086572462 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3608915522780104544) 1943956088 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8749374068162123061) 1319722990 2147483647).mpr (by norm_num)
theorem First14Slot0Cell13 : (word 408572206 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 592605575 1025955318 219702127 745305949 1366871100 2086572462 1943956088 1319722990) = (word 1074861727 867206554 592245705 659644157 646000112 1115120562 1162176268 624484850) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-6036069142533377936) 1074861727 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22193681055907639019) 867206554 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-944138429589785194) 592245705 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14357703355261763767) 659644157 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1259775472892875731) 646000112 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18058376083228518641) 1115120562 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1145368815983071567) 1162176268 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11050411466766351507) 624484850 2147483647).mpr (by norm_num)
theorem First14Slot0Cell12 : (word 1335353011 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1074861727 867206554 592245705 659644157 646000112 1115120562 1162176268 624484850) = (word 942475533 1907255653 359529881 554272674 399635676 1779112730 40584702 30467322) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-1589420626944553899) 942475533 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15511553076026028725) 1907255653 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (962019392998764164) 359529881 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9645215197368166243) 554272674 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (892064262834320747) 399635676 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12690027868199258335) 1779112730 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1689163909674109629) 40584702 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7673818367015461549) 30467322 2147483647).mpr (by norm_num)
theorem First14Slot0Cell11 : (word 1381919621 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 942475533 1907255653 359529881 554272674 399635676 1779112730 40584702 30467322) = (word 1718595330 910553049 1203165441 993898971 1103347955 2052344753 188388650 217951206) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-3960311098659609872) 1718595330 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8739562661646408696) 910553049 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2141774176121712246) 1203165441 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9430931443342304637) 993898971 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2570388631292512605) 1103347955 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9541112353517641067) 2052344753 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1238522849898344165) 188388650 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6874627251320553925) 217951206 2147483647).mpr (by norm_num)
theorem First14Slot0Cell10 : (word 988058474 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1718595330 910553049 1203165441 993898971 1103347955 2052344753 188388650 217951206) = (word 1782574877 209332629 2009408937 1487901882 1292948086 925844543 1011907584 957049620) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-1888702562854766319) 1782574877 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14658974696790024686) 209332629 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1689156028230465727) 2009408937 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11926314609950721234) 1487901882 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1148450259726276508) 1292948086 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12467421868571551736) 925844543 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1768457951162062266) 1011907584 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10190586457533641290) 957049620 2147483647).mpr (by norm_num)
theorem First14Slot0Cell9 : (word 1350639333 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1782574877 209332629 2009408937 1487901882 1292948086 925844543 1011907584 957049620) = (word 589856724 1047752634 1609490796 381431323 603636348 39386875 1331011463 248259825) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-703755114511271187) 589856724 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (23015396921785529495) 1047752634 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4897070228602821265) 1609490796 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12286827890702877788) 381431323 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2998201574158975383) 603636348 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16154834169291472588) 39386875 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4855980961269927325) 1331011463 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12032211629402104698) 248259825 2147483647).mpr (by norm_num)
theorem First14Slot0Cell8 : (word 1936895081 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 589856724 1047752634 1609490796 381431323 603636348 39386875 1331011463 248259825) = (word 793274633 2123532574 1275012345 805336970 666482514 1316088248 1759462247 2054304008) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (5043224775788209307) 793274633 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16974035913542910373) 2123532574 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4022086067214385417) 1275012345 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7611393094788727846) 805336970 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3667362746404407640) 666482514 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11854506263464023151) 1316088248 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5242719283789398164) 1759462247 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6426702446890957153) 2054304008 2147483647).mpr (by norm_num)
theorem First14Slot0Cell7 : (word 1433358045 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 793274633 2123532574 1275012345 805336970 666482514 1316088248 1759462247 2054304008) = (word 1012140633 572590793 812096979 123322032 1996313822 74033520 1172160526 1543385946) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-8130547341942911535) 1012140633 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (26673444741981065580) 572590793 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1830022109314501465) 812096979 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15099294962728226083) 123322032 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4881401074059459148) 1996313822 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21836351862291631301) 74033520 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1536904953706406459) 1172160526 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12665349439011257068) 1543385946 2147483647).mpr (by norm_num)
theorem First14Slot0Cell6 : (word 1677187402 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1012140633 572590793 812096979 123322032 1996313822 74033520 1172160526 1543385946) = (word 716432538 1443534810 483067188 1130574231 431572496 1904601622 344888712 73853598) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-706209000998449333) 716432538 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18080143800289161690) 1443534810 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4796301011187351676) 483067188 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9470367889007062719) 1130574231 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1917805226945835693) 431572496 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13735203052603534661) 1904601622 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5453490060683982053) 344888712 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7478329567713046623) 73853598 2147483647).mpr (by norm_num)
theorem First14Slot0Cell5 : (word 1379108539 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 716432538 1443534810 483067188 1130574231 431572496 1904601622 344888712 73853598) = (word 1468135172 1597291000 1514902949 1742119340 576822899 1053346226 655168077 747573023) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-5203933211193630108) 1468135172 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11559231542217634374) 1597291000 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2306702131080351646) 1514902949 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10213653428427178575) 1742119340 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2619677959952823065) 576822899 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10380218693260731873) 1053346226 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1519893486223191949) 655168077 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8364507475065809063) 747573023 2147483647).mpr (by norm_num)
theorem First14Slot0Cell4 : (word 1234368218 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1468135172 1597291000 1514902949 1742119340 576822899 1053346226 655168077 747573023) = (word 382728543 1066146259 175337515 1651890861 1236693635 1099334285 1063233311 1011325049) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-5136380991721428999) 382728543 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20133694740517984364) 1066146259 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (526097392342747798) 175337515 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12552277587517279935) 1651890861 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1943228251234768355) 1236693635 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15788347299803926042) 1099334285 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (986950658789405269) 1063233311 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11613160978483716020) 1011325049 2147483647).mpr (by norm_num)
theorem First14Slot0Cell3 : (word 1965082146 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 382728543 1066146259 175337515 1651890861 1236693635 1099334285 1063233311 1011325049) = (word 1138721521 535164403 1732271618 2081821430 1907013280 728745863 915092083 1262715759) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-8771756982813681676) 1138721521 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17512776328478339934) 535164403 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1278448767682721082) 1732271618 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11470626668074655384) 2081821430 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3623101688527034826) 1907013280 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13398388258783527232) 728745863 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-794907913736201338) 915092083 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9854212683174321914) 1262715759 2147483647).mpr (by norm_num)
theorem First14Slot0Cell2 : (word 231448878 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1138721521 535164403 1732271618 2081821430 1907013280 728745863 915092083 1262715759) = (word 1156439898 727436105 1239441581 651669828 622160904 1215054826 956432193 1672468427) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-5472136356894360216) 1156439898 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (24435231818015639428) 727436105 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3620473053577961102) 1239441581 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13520405185005055870) 651669828 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-350381273001293861) 622160904 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16609027002609829832) 1215054826 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3534710723314081255) 956432193 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13342274726779504496) 1672468427 2147483647).mpr (by norm_num)
theorem First14Slot0Cell1 : (word 1539537703 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1156439898 727436105 1239441581 651669828 622160904 1215054826 956432193 1672468427) = (word 311793638 1192350574 2056469728 1731835803 271707467 1329894475 1418339728 887363046) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-5926209321639487523) 311793638 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19273398873814472472) 1192350574 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1938417433016043) 2056469728 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10926609273994837277) 1731835803 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2294412450631469765) 271707467 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15462426118553431813) 1329894475 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1836173292836444621) 1418339728 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10015065603165569967) 887363046 2147483647).mpr (by norm_num)
theorem First14Slot0Cell0 : (word 766769640 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 311793638 1192350574 2056469728 1731835803 271707467 1329894475 1418339728 887363046) = (word 461007646 1957470566 1999040853 1273329060 89834561 1820537761 798973150 781932681) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4613057151915251405) 461007646 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (24517210682472488690) 1957470566 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-756902799334633598) 1999040853 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12760016902369842713) 1273329060 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2455825772070013616) 89834561 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17123699666416566112) 1820537761 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1632104546229719038) 798973150 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12643767337119119800) 781932681 2147483647).mpr (by norm_num)
def First14Slot0Tail29 : List WideExact := []
theorem First14Slot0Horner29 : horner PinnedGamma First14Slot0Tail29 = (word 0 0 0 0 0 0 0 0) := by rfl
def First14Slot0Tail28 : List WideExact := (word 253152731 330726297 1439188493 1063255676 0 0 0 0) :: First14Slot0Tail29
theorem First14Slot0Horner28 : horner PinnedGamma First14Slot0Tail28 = (word 253152731 330726297 1439188493 1063255676 0 0 0 0) := by
  rw [First14Slot0Tail28]
  exact horner_step _ _ _ _ _ First14Slot0Horner29 First14Slot0Cell28
def First14Slot0Tail27 : List WideExact := (word 1821568540 156604305 455237382 1309963418 0 0 0 0) :: First14Slot0Tail28
theorem First14Slot0Horner27 : horner PinnedGamma First14Slot0Tail27 = (word 588990784 1614603145 1247567187 322600087 294469713 635458616 1002386005 868842952) := by
  rw [First14Slot0Tail27]
  exact horner_step _ _ _ _ _ First14Slot0Horner28 First14Slot0Cell27
def First14Slot0Tail26 : List WideExact := (word 63446053 1143056492 80253280 1191020285 0 0 0 0) :: First14Slot0Tail27
theorem First14Slot0Horner26 : horner PinnedGamma First14Slot0Tail26 = (word 1552036035 789340408 175942035 798834915 1141329226 860261415 2085208211 2107118138) := by
  rw [First14Slot0Tail26]
  exact horner_step _ _ _ _ _ First14Slot0Horner27 First14Slot0Cell26
def First14Slot0Tail25 : List WideExact := (word 724955851 0 0 0 0 0 0 0) :: First14Slot0Tail26
theorem First14Slot0Horner25 : horner PinnedGamma First14Slot0Tail25 = (word 228448301 1396730634 840394788 1939710097 653767105 1893468594 1827254823 985799486) := by
  rw [First14Slot0Tail25]
  exact horner_step _ _ _ _ _ First14Slot0Horner26 First14Slot0Cell25
def First14Slot0Tail24 : List WideExact := (word 659652163 0 0 0 0 0 0 0) :: First14Slot0Tail25
theorem First14Slot0Horner24 : horner PinnedGamma First14Slot0Tail24 = (word 28818944 621500384 1242440567 1137760777 67741930 1562599467 522587554 1337409448) := by
  rw [First14Slot0Tail24]
  exact horner_step _ _ _ _ _ First14Slot0Horner25 First14Slot0Cell24
def First14Slot0Tail23 : List WideExact := (word 1974515023 0 0 0 0 0 0 0) :: First14Slot0Tail24
theorem First14Slot0Horner23 : horner PinnedGamma First14Slot0Tail23 = (word 1138745138 1802047213 3715886 30081226 1378638844 1306371130 1297595453 107024482) := by
  rw [First14Slot0Tail23]
  exact horner_step _ _ _ _ _ First14Slot0Horner24 First14Slot0Cell23
def First14Slot0Tail22 : List WideExact := (word 1389819571 0 0 0 0 0 0 0) :: First14Slot0Tail23
theorem First14Slot0Horner22 : horner PinnedGamma First14Slot0Tail22 = (word 1146809867 1747235562 1754618988 239317691 2017018598 2075542996 1693305615 646487057) := by
  rw [First14Slot0Tail22]
  exact horner_step _ _ _ _ _ First14Slot0Horner23 First14Slot0Cell22
def First14Slot0Tail21 : List WideExact := (word 1432244077 0 0 0 0 0 0 0) :: First14Slot0Tail22
theorem First14Slot0Horner21 : horner PinnedGamma First14Slot0Tail21 = (word 115534324 1351365139 1301507576 299979480 1122658871 1219792367 26706546 1053866842) := by
  rw [First14Slot0Tail21]
  exact horner_step _ _ _ _ _ First14Slot0Horner22 First14Slot0Cell21
def First14Slot0Tail20 : List WideExact := (word 1998309579 0 0 0 0 0 0 0) :: First14Slot0Tail21
theorem First14Slot0Horner20 : horner PinnedGamma First14Slot0Tail20 = (word 1581404208 1245311674 1968795885 1994147010 1669291736 1310743709 1632961633 66039426) := by
  rw [First14Slot0Tail20]
  exact horner_step _ _ _ _ _ First14Slot0Horner21 First14Slot0Cell20
def First14Slot0Tail19 : List WideExact := (word 1336766301 0 0 0 0 0 0 0) :: First14Slot0Tail20
theorem First14Slot0Horner19 : horner PinnedGamma First14Slot0Tail19 = (word 671739134 1113286912 641137297 916874078 1012928474 678681098 1505823802 1339096657) := by
  rw [First14Slot0Tail19]
  exact horner_step _ _ _ _ _ First14Slot0Horner20 First14Slot0Cell19
def First14Slot0Tail18 : List WideExact := (word 756601024 0 0 0 0 0 0 0) :: First14Slot0Tail19
theorem First14Slot0Horner18 : horner PinnedGamma First14Slot0Tail18 = (word 131618286 1007217745 1596251981 1240234250 410771956 1775768835 888651017 1563304272) := by
  rw [First14Slot0Tail18]
  exact horner_step _ _ _ _ _ First14Slot0Horner19 First14Slot0Cell18
def First14Slot0Tail17 : List WideExact := (word 1211933374 0 0 0 0 0 0 0) :: First14Slot0Tail18
theorem First14Slot0Horner17 : horner PinnedGamma First14Slot0Tail17 = (word 1874834772 167127174 473278785 1947593564 1649875168 2087211356 284009497 190263083) := by
  rw [First14Slot0Tail17]
  exact horner_step _ _ _ _ _ First14Slot0Horner18 First14Slot0Cell17
def First14Slot0Tail16 : List WideExact := (word 188177897 0 0 0 0 0 0 0) :: First14Slot0Tail17
theorem First14Slot0Horner16 : horner PinnedGamma First14Slot0Tail16 = (word 1036775249 1500419443 670805085 1087080957 1735154857 1640145201 481046440 1847597754) := by
  rw [First14Slot0Tail16]
  exact horner_step _ _ _ _ _ First14Slot0Horner17 First14Slot0Cell16
def First14Slot0Tail15 : List WideExact := (word 1185113185 0 0 0 0 0 0 0) :: First14Slot0Tail16
theorem First14Slot0Horner15 : horner PinnedGamma First14Slot0Tail15 = (word 722604602 2104505665 1949530055 146744264 845288157 1243939448 243555587 378161043) := by
  rw [First14Slot0Tail15]
  exact horner_step _ _ _ _ _ First14Slot0Horner16 First14Slot0Cell15
def First14Slot0Tail14 : List WideExact := (word 1147832507 0 0 0 0 0 0 0) :: First14Slot0Tail15
theorem First14Slot0Horner14 : horner PinnedGamma First14Slot0Tail14 = (word 592605575 1025955318 219702127 745305949 1366871100 2086572462 1943956088 1319722990) := by
  rw [First14Slot0Tail14]
  exact horner_step _ _ _ _ _ First14Slot0Horner15 First14Slot0Cell14
def First14Slot0Tail13 : List WideExact := (word 408572206 0 0 0 0 0 0 0) :: First14Slot0Tail14
theorem First14Slot0Horner13 : horner PinnedGamma First14Slot0Tail13 = (word 1074861727 867206554 592245705 659644157 646000112 1115120562 1162176268 624484850) := by
  rw [First14Slot0Tail13]
  exact horner_step _ _ _ _ _ First14Slot0Horner14 First14Slot0Cell13
def First14Slot0Tail12 : List WideExact := (word 1335353011 0 0 0 0 0 0 0) :: First14Slot0Tail13
theorem First14Slot0Horner12 : horner PinnedGamma First14Slot0Tail12 = (word 942475533 1907255653 359529881 554272674 399635676 1779112730 40584702 30467322) := by
  rw [First14Slot0Tail12]
  exact horner_step _ _ _ _ _ First14Slot0Horner13 First14Slot0Cell12
def First14Slot0Tail11 : List WideExact := (word 1381919621 0 0 0 0 0 0 0) :: First14Slot0Tail12
theorem First14Slot0Horner11 : horner PinnedGamma First14Slot0Tail11 = (word 1718595330 910553049 1203165441 993898971 1103347955 2052344753 188388650 217951206) := by
  rw [First14Slot0Tail11]
  exact horner_step _ _ _ _ _ First14Slot0Horner12 First14Slot0Cell11
def First14Slot0Tail10 : List WideExact := (word 988058474 0 0 0 0 0 0 0) :: First14Slot0Tail11
theorem First14Slot0Horner10 : horner PinnedGamma First14Slot0Tail10 = (word 1782574877 209332629 2009408937 1487901882 1292948086 925844543 1011907584 957049620) := by
  rw [First14Slot0Tail10]
  exact horner_step _ _ _ _ _ First14Slot0Horner11 First14Slot0Cell10
def First14Slot0Tail9 : List WideExact := (word 1350639333 0 0 0 0 0 0 0) :: First14Slot0Tail10
theorem First14Slot0Horner9 : horner PinnedGamma First14Slot0Tail9 = (word 589856724 1047752634 1609490796 381431323 603636348 39386875 1331011463 248259825) := by
  rw [First14Slot0Tail9]
  exact horner_step _ _ _ _ _ First14Slot0Horner10 First14Slot0Cell9
def First14Slot0Tail8 : List WideExact := (word 1936895081 0 0 0 0 0 0 0) :: First14Slot0Tail9
theorem First14Slot0Horner8 : horner PinnedGamma First14Slot0Tail8 = (word 793274633 2123532574 1275012345 805336970 666482514 1316088248 1759462247 2054304008) := by
  rw [First14Slot0Tail8]
  exact horner_step _ _ _ _ _ First14Slot0Horner9 First14Slot0Cell8
def First14Slot0Tail7 : List WideExact := (word 1433358045 0 0 0 0 0 0 0) :: First14Slot0Tail8
theorem First14Slot0Horner7 : horner PinnedGamma First14Slot0Tail7 = (word 1012140633 572590793 812096979 123322032 1996313822 74033520 1172160526 1543385946) := by
  rw [First14Slot0Tail7]
  exact horner_step _ _ _ _ _ First14Slot0Horner8 First14Slot0Cell7
def First14Slot0Tail6 : List WideExact := (word 1677187402 0 0 0 0 0 0 0) :: First14Slot0Tail7
theorem First14Slot0Horner6 : horner PinnedGamma First14Slot0Tail6 = (word 716432538 1443534810 483067188 1130574231 431572496 1904601622 344888712 73853598) := by
  rw [First14Slot0Tail6]
  exact horner_step _ _ _ _ _ First14Slot0Horner7 First14Slot0Cell6
def First14Slot0Tail5 : List WideExact := (word 1379108539 0 0 0 0 0 0 0) :: First14Slot0Tail6
theorem First14Slot0Horner5 : horner PinnedGamma First14Slot0Tail5 = (word 1468135172 1597291000 1514902949 1742119340 576822899 1053346226 655168077 747573023) := by
  rw [First14Slot0Tail5]
  exact horner_step _ _ _ _ _ First14Slot0Horner6 First14Slot0Cell5
def First14Slot0Tail4 : List WideExact := (word 1234368218 0 0 0 0 0 0 0) :: First14Slot0Tail5
theorem First14Slot0Horner4 : horner PinnedGamma First14Slot0Tail4 = (word 382728543 1066146259 175337515 1651890861 1236693635 1099334285 1063233311 1011325049) := by
  rw [First14Slot0Tail4]
  exact horner_step _ _ _ _ _ First14Slot0Horner5 First14Slot0Cell4
def First14Slot0Tail3 : List WideExact := (word 1965082146 0 0 0 0 0 0 0) :: First14Slot0Tail4
theorem First14Slot0Horner3 : horner PinnedGamma First14Slot0Tail3 = (word 1138721521 535164403 1732271618 2081821430 1907013280 728745863 915092083 1262715759) := by
  rw [First14Slot0Tail3]
  exact horner_step _ _ _ _ _ First14Slot0Horner4 First14Slot0Cell3
def First14Slot0Tail2 : List WideExact := (word 231448878 0 0 0 0 0 0 0) :: First14Slot0Tail3
theorem First14Slot0Horner2 : horner PinnedGamma First14Slot0Tail2 = (word 1156439898 727436105 1239441581 651669828 622160904 1215054826 956432193 1672468427) := by
  rw [First14Slot0Tail2]
  exact horner_step _ _ _ _ _ First14Slot0Horner3 First14Slot0Cell2
def First14Slot0Tail1 : List WideExact := (word 1539537703 0 0 0 0 0 0 0) :: First14Slot0Tail2
theorem First14Slot0Horner1 : horner PinnedGamma First14Slot0Tail1 = (word 311793638 1192350574 2056469728 1731835803 271707467 1329894475 1418339728 887363046) := by
  rw [First14Slot0Tail1]
  exact horner_step _ _ _ _ _ First14Slot0Horner2 First14Slot0Cell1
def First14Slot0Tail0 : List WideExact := (word 766769640 0 0 0 0 0 0 0) :: First14Slot0Tail1
theorem First14Slot0Horner0 : horner PinnedGamma First14Slot0Tail0 = (word 461007646 1957470566 1999040853 1273329060 89834561 1820537761 798973150 781932681) := by
  rw [First14Slot0Tail0]
  exact horner_step _ _ _ _ _ First14Slot0Horner1 First14Slot0Cell0
theorem First14Slot0Spine : List.ofFn First14Slot0 = First14Slot0Tail0 := by rfl
attribute [local irreducible] PinnedGamma word
theorem First14Slot0Actual : TwoFoldExtraction.batchedWord
    (LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
      (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2) PinnedGamma
    (AspisR1.childIndex (⟨214913,by omega⟩ : Fin 262144) 0) = (word 461007646 1957470566 1999040853 1273329060 89834561 1820537761 798973150 781932681) := by
  rw [first_batched_horner,First14Word0,First14Slot0Spine,First14Slot0Horner0]
#print axioms First14Slot0Actual
end AspisRefine.PinnedArithmetic
