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
theorem First12Slot0Cell28 : (word 292616747 1340653895 1611931756 1610335832 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 0 0 0 0 0 0 0 0) = (word 292616747 1340653895 1611931756 1610335832 0 0 0 0) := by
  exact horner_zero_cell _ _
theorem First12Slot0Cell27 : (word 1255480136 1062937626 1158335193 1251203366 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 292616747 1340653895 1611931756 1610335832 0 0 0 0) = (word 1676637346 1195717932 163155504 336345916 676504678 1272834770 2060355853 548386323) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-2516419340865654591) 1676637346 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11502068548642412635) 1195717932 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (98678016204105708) 163155504 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6074925794657782165) 336345916 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2490027285387716186) 676504678 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7462286635560808064) 1272834770 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (401776589490601394) 2060355853 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6927634677136615424) 548386323 2147483647).mpr (by norm_num)
theorem First12Slot0Cell26 : (word 1367833576 174108200 1329805809 823514204 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1676637346 1195717932 163155504 336345916 676504678 1272834770 2060355853 548386323) = (word 9225355 289410717 1055168612 994778912 2147245021 1870392002 1801221707 1833633827) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1513549607593466328) 9225355 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18889785328505458496) 289410717 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2181980445255971093) 1055168612 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11677842917479354008) 994778912 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4002561657869202079) 2147245021 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16453671750556552239) 1870392002 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2817715786110952227) 1801221707 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7805431080980716469) 1833633827 2147483647).mpr (by norm_num)
theorem First12Slot0Cell25 : (word 1483991631 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 9225355 289410717 1055168612 994778912 2147245021 1870392002 1801221707 1833633827) = (word 1724643208 1410752937 166506716 1325913170 1323001416 1560579985 143253245 1742056958) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-6975915089410206933) 1724643208 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (25783733016507576448) 1410752937 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (666448103786498770) 166506716 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14740177262974898704) 1325913170 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1724801161061803694) 1323001416 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18346042502568482469) 1560579985 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3213004733591329132) 143253245 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13010363622918552683) 1742056958 2147483647).mpr (by norm_num)
theorem First12Slot0Cell24 : (word 1076726607 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1724643208 1410752937 166506716 1325913170 1323001416 1560579985 143253245 1742056958) = (word 337788703 1391133052 500845506 1436673370 1200852439 1364330248 1494881888 990679852) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-12884885513541853863) 337788703 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16045502342200613565) 1391133052 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1789697400436761506) 500845506 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13121631532117596321) 1436673370 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-5874014410735030319) 1200852439 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15105516082360672597) 1364330248 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1657695105829783498) 1494881888 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11082858044515688914) 990679852 2147483647).mpr (by norm_num)
theorem First12Slot0Cell23 : (word 215523933 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 337788703 1391133052 500845506 1436673370 1200852439 1364330248 1494881888 990679852) = (word 1860235581 1360959703 635900119 459563562 1480778415 1788443590 341124727 181511062) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-6862173856281944377) 1860235581 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20931290935622947945) 1360959703 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1031528691717864294) 635900119 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13115442972896104029) 459563562 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2726472005134081440) 1480778415 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16091012284196583149) 1788443590 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (342158374396622850) 341124727 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10882121664058327957) 181511062 2147483647).mpr (by norm_num)
theorem First12Slot0Cell22 : (word 826806051 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1860235581 1360959703 635900119 459563562 1480778415 1788443590 341124727 181511062) = (word 1848183639 2055696761 1382199450 2122057355 699833014 1721376183 379500734 1414986574) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-181207109974583000) 1848183639 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13218140285351422042) 2055696761 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2584577131248233008) 1382199450 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11829141374990085049) 2122057355 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2270263014444984920) 699833014 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12549215574406370190) 1721376183 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2442175430176146819) 379500734 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8595822214333464007) 1414986574 2147483647).mpr (by norm_num)
theorem First12Slot0Cell21 : (word 1946024194 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1848183639 2055696761 1382199450 2122057355 699833014 1721376183 379500734 1414986574) = (word 27108006 34604043 532437682 41857916 303222 188057212 1879240911 478881852) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-11752982164527671123) 27108006 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22677802935161751754) 34604043 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1936782695736670746) 532437682 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15848297435783611999) 41857916 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-6003357203818017893) 303222 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19140501984754537518) 188057212 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1169445950767736165) 1879240911 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14584126540397720726) 478881852 2147483647).mpr (by norm_num)
theorem First12Slot0Cell20 : (word 81614637 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 27108006 34604043 532437682 41857916 303222 188057212 1879240911 478881852) = (word 869184258 883899420 17031089 1414215618 1154100585 603870734 867399229 601477848) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (3112572522636937874) 869184258 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13139871624154764506) 883899420 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1537639089163356795) 17031089 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4532545945312529078) 1414215618 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3096378812596294953) 1154100585 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8932597752312916324) 603870734 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3043892381389114944) 867399229 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3538444700952537453) 601477848 2147483647).mpr (by norm_num)
theorem First12Slot0Cell19 : (word 1182686194 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 869184258 883899420 17031089 1414215618 1154100585 603870734 867399229 601477848) = (word 1582343912 1179714530 1831474168 919768267 1994982125 684693758 1674229515 1487579900) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-5147069175546722508) 1582343912 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13878635374447386929) 1179714530 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (745685065852758717) 1831474168 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9273569839537840004) 919768267 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-844662334208429372) 1994982125 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10881244776121480202) 684693758 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (87590585415522483) 1674229515 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7583615619982808711) 1487579900 2147483647).mpr (by norm_num)
theorem First12Slot0Cell18 : (word 858273036 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1582343912 1179714530 1831474168 919768267 1994982125 684693758 1674229515 1487579900) = (word 277891587 124033549 1440106902 771849201 1980860619 921498438 953037996 1965494930) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-223267002553028013) 277891587 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (27896536978870225118) 124033549 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5543714862778536702) 1440106902 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14975217655367870899) 771849201 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2725365418862355962) 1980860619 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20788633132656808928) 921498438 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6625089665159142597) 953037996 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12756330725907096613) 1965494930 2147483647).mpr (by norm_num)
theorem First12Slot0Cell17 : (word 1028805112 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 277891587 124033549 1440106902 771849201 1980860619 921498438 953037996 1965494930) = (word 1554873648 1595264382 1887205914 1417516588 1003938169 1219308564 2036142345 2097424292) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-6235136521033429899) 1554873648 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21311886937174293752) 1595264382 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2048484425127239332) 1887205914 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11281715290500246937) 1417516588 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2042044799531058348) 1003938169 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14746487452438959015) 1219308564 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3929820182553953220) 2036142345 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10899785088338003471) 2097424292 2147483647).mpr (by norm_num)
theorem First12Slot0Cell16 : (word 1287986030 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1554873648 1595264382 1887205914 1417516588 1003938169 1219308564 2036142345 2097424292) = (word 1955765365 1797106306 1463104754 2019121444 325392781 634862269 979505263 2110863534) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-6319928417785714870) 1955765365 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (32161610518345526720) 1797106306 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1273466415543529224) 1463104754 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17123468968889403526) 2019121444 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1821382890463507013) 325392781 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (24776617656211391935) 634862269 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3618049373209249526) 979505263 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15279511360727794538) 2110863534 2147483647).mpr (by norm_num)
theorem First12Slot0Cell15 : (word 579357422 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1955765365 1797106306 1463104754 2019121444 325392781 634862269 979505263 2110863534) = (word 487179507 2005421277 2125376143 1481920350 1478602840 1745005657 431090253 781983635) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-11514077756549876124) 487179507 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (25610747512062279297) 2005421277 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-925131685952217268) 2125376143 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14320357702782159985) 1481920350 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-5706608843173816994) 1478602840 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20710277923422030911) 1745005657 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-38116004647092503) 431090253 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13711819364041738608) 781983635 2147483647).mpr (by norm_num)
theorem First12Slot0Cell14 : (word 451374462 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 487179507 2005421277 2125376143 1481920350 1478602840 1745005657 431090253 781983635) = (word 1537003230 589810764 254938067 1051050574 1533585546 1249586716 884906864 1124754705) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-5459626504060810846) 1537003230 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22454796890803855021) 589810764 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (98366828735568795) 254938067 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14984460468213433212) 1051050574 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3547357389460199924) 1533585546 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16862028100558865321) 1249586716 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2251707072292799522) 884906864 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13701684205790827181) 1124754705 2147483647).mpr (by norm_num)
theorem First12Slot0Cell13 : (word 261660772 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1537003230 589810764 254938067 1051050574 1533585546 1249586716 884906864 1124754705) = (word 1820837776 108298980 1090957527 1520851624 267436959 1819028377 553334189 841228737) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-5481070526004125497) 1820837776 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16702784668652279438) 108298980 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1684487245392097380) 1090957527 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11577369328610194053) 1520851624 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13047597658017326) 267436959 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13858235949034994495) 1819028377 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1369407587320658889) 553334189 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9439761000445417604) 841228737 2147483647).mpr (by norm_num)
theorem First12Slot0Cell12 : (word 547311475 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1820837776 108298980 1090957527 1520851624 267436959 1819028377 553334189 841228737) = (word 175283304 10580200 720695730 1615588859 1357798883 1361746342 490567975 107254999) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-5910879780344827879) 175283304 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16366730911902651083) 10580200 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-15505636517011895) 720695730 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10778478723094166372) 1615588859 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-615070174483008507) 1357798883 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13031450954174075505) 1361746342 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-36505147039229023) 490567975 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10583976014518479005) 107254999 2147483647).mpr (by norm_num)
theorem First12Slot0Cell11 : (word 59224464 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 175283304 10580200 720695730 1615588859 1357798883 1361746342 490567975 107254999) = (word 1579088395 912118023 1026431753 1330794084 878923821 1834115152 1232627680 1071630207) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-3820956304362667756) 1579088395 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12886800443139659665) 912118023 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (865299386642057375) 1026431753 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8847386426560600122) 1330794084 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-69593136597185189) 878923821 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8105826835894829872) 1834115152 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (647949979217588667) 1232627680 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8566253120812540886) 1071630207 2147483647).mpr (by norm_num)
theorem First12Slot0Cell10 : (word 1528450810 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1579088395 912118023 1026431753 1330794084 878923821 1834115152 1232627680 1071630207) = (word 957693866 241571848 967914469 422648544 731628432 2047023405 1642861193 889457771) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-5301708556616325285) 957693866 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21706581923194441090) 241571848 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (468510548966784044) 967914469 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13883890012771459597) 422648544 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-479805177379095527) 731628432 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17451068797563030513) 2047023405 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1318535408062255258) 1642861193 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12057158006972664258) 889457771 2147483647).mpr (by norm_num)
theorem First12Slot0Cell9 : (word 1426278197 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 957693866 241571848 967914469 422648544 731628432 2047023405 1642861193 889457771) = (word 305500360 97099965 171527372 194761453 2091271738 228981444 1345552292 922399645) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-1086467381789892240) 305500360 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19528309096480810344) 97099965 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (838991736153827256) 171527372 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11603592226475300765) 194761453 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1930886043273167098) 2091271738 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15252391395605821549) 228981444 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2750803699908074716) 1345552292 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9649595284839609353) 922399645 2147483647).mpr (by norm_num)
theorem First12Slot0Cell8 : (word 952283932 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 305500360 97099965 171527372 194761453 2091271738 228981444 1345552292 922399645) = (word 1961950789 1339688120 57248235 717839324 1612104904 475754415 893611029 2111161266) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (457206204632946952) 1961950789 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14395401636795943340) 1339688120 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4266908770941752339) 57248235 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7714639321707941037) 717839324 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3008415900745773091) 1612104904 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10112467614076635198) 475754415 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4513843009346511738) 893611029 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5591512152157695575) 2111161266 2147483647).mpr (by norm_num)
theorem First12Slot0Cell7 : (word 1873320770 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1961950789 1339688120 57248235 717839324 1612104904 475754415 893611029 2111161266) = (word 1143569607 653642884 1420959772 838874592 1767393236 793645550 816777437 1259580050) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-8587097537620444105) 1143569607 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18526208715275709225) 653642884 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1477271074687253422) 1420959772 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12112383742212869168) 838874592 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2568137668334452982) 1767393236 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16761764942630261018) 793645550 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1457200709098078263) 816777437 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9360402108488483409) 1259580050 2147483647).mpr (by norm_num)
theorem First12Slot0Cell6 : (word 829568726 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1143569607 653642884 1420959772 838874592 1767393236 793645550 816777437 1259580050) = (word 1903332550 1562167785 981613179 1429473304 1779380450 1919911532 23362533 1321909945) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-2474974987163513330) 1903332550 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19904384742822748407) 1562167785 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3675992562226346742) 981613179 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11486262820126144955) 1429473304 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (717495868305249153) 1779380450 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14716836985364159458) 1919911532 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4364710916416035068) 23362533 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10287254944641935099) 1321909945 2147483647).mpr (by norm_num)
theorem First12Slot0Cell5 : (word 1637671951 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1903332550 1562167785 981613179 1429473304 1779380450 1919911532 23362533 1321909945) = (word 1565740031 2075715810 350845103 316943183 695710531 1802186259 515138521 557278719) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-9455583354754350609) 1565740031 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18899877801205511020) 2075715810 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (341283075104211555) 350845103 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15204884137537108011) 316943183 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3594293772139449971) 695710531 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16607869758619331317) 1802186259 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (529416601389410473) 515138521 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13080879165713295717) 557278719 2147483647).mpr (by norm_num)
theorem First12Slot0Cell4 : (word 420326776 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1565740031 2075715810 350845103 316943183 695710531 1802186259 515138521 557278719) = (word 711190056 859555425 1498242558 1243275956 72274683 901375778 1105142339 1566330845) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-3698851289152761482) 711190056 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13214096797933762641) 859555425 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-890669785987812122) 1498242558 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11757176098281431029) 1243275956 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1491540887279969267) 72274683 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13782841033529027925) 901375778 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (160939632566441671) 1105142339 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8222066620745843661) 1566330845 2147483647).mpr (by norm_num)
theorem First12Slot0Cell3 : (word 1211432201 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 711190056 859555425 1498242558 1243275956 72274683 901375778 1105142339 1566330845) = (word 1642864585 516073912 132082054 991431479 1053443272 53212203 442961158 1296993472) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-7211051371878827564) 1642864585 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20655728255556575970) 516073912 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1313918441000313537) 132082054 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10410348868018770158) 991431479 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3887344361675980035) 1053443272 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15417477727619395466) 53212203 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (740304071740284867) 442961158 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10492024060183591976) 1296993472 2147483647).mpr (by norm_num)
theorem First12Slot0Cell2 : (word 903185462 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1642864585 516073912 132082054 991431479 1053443272 53212203 442961158 1296993472) = (word 1594642702 5558398 2001865426 1837982076 1536528869 1102804555 1759567523 1953978037) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-5901951229116009521) 1594642702 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12284661431514499971) 5558398 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1961688217176467646) 2001865426 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7616541069389765116) 1837982076 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-960275535597093652) 1536528869 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10421703221909704335) 1102804555 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (868297396952973024) 1759567523 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6577514723613821215) 1953978037 2147483647).mpr (by norm_num)
theorem First12Slot0Cell1 : (word 370423863 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1594642702 5558398 2001865426 1837982076 1536528869 1102804555 1759567523 1953978037) = (word 1558521463 244593749 274298378 5777453 1451210634 1845102598 535495160 1946446191) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-5318364166451206519) 1558521463 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (30348751729480915584) 244593749 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3816378616257476038) 274298378 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15228304157940943940) 5777453 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (849278407440939806) 1451210634 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21189944200243080204) 1845102598 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4663095074517530992) 535495160 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15036729871036974368) 1946446191 2147483647).mpr (by norm_num)
theorem First12Slot0Cell0 : (word 1386061579 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1558521463 244593749 274298378 5777453 1451210634 1845102598 535495160 1946446191) = (word 2131634788 1490779237 1567029635 1161040601 83748141 746822377 750649888 274143816) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-7676020074609929836) 2131634788 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14586016964821621270) 1490779237 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (167972687069410554) 1567029635 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10956274526624354195) 1161040601 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1980135909219918998) 83748141 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13643937111719647711) 746822377 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1343664693871555145) 750649888 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8820891721455035828) 274143816 2147483647).mpr (by norm_num)
def First12Slot0Tail29 : List WideExact := []
theorem First12Slot0Horner29 : horner PinnedGamma First12Slot0Tail29 = (word 0 0 0 0 0 0 0 0) := by rfl
def First12Slot0Tail28 : List WideExact := (word 292616747 1340653895 1611931756 1610335832 0 0 0 0) :: First12Slot0Tail29
theorem First12Slot0Horner28 : horner PinnedGamma First12Slot0Tail28 = (word 292616747 1340653895 1611931756 1610335832 0 0 0 0) := by
  rw [First12Slot0Tail28]
  exact horner_step _ _ _ _ _ First12Slot0Horner29 First12Slot0Cell28
def First12Slot0Tail27 : List WideExact := (word 1255480136 1062937626 1158335193 1251203366 0 0 0 0) :: First12Slot0Tail28
theorem First12Slot0Horner27 : horner PinnedGamma First12Slot0Tail27 = (word 1676637346 1195717932 163155504 336345916 676504678 1272834770 2060355853 548386323) := by
  rw [First12Slot0Tail27]
  exact horner_step _ _ _ _ _ First12Slot0Horner28 First12Slot0Cell27
def First12Slot0Tail26 : List WideExact := (word 1367833576 174108200 1329805809 823514204 0 0 0 0) :: First12Slot0Tail27
theorem First12Slot0Horner26 : horner PinnedGamma First12Slot0Tail26 = (word 9225355 289410717 1055168612 994778912 2147245021 1870392002 1801221707 1833633827) := by
  rw [First12Slot0Tail26]
  exact horner_step _ _ _ _ _ First12Slot0Horner27 First12Slot0Cell26
def First12Slot0Tail25 : List WideExact := (word 1483991631 0 0 0 0 0 0 0) :: First12Slot0Tail26
theorem First12Slot0Horner25 : horner PinnedGamma First12Slot0Tail25 = (word 1724643208 1410752937 166506716 1325913170 1323001416 1560579985 143253245 1742056958) := by
  rw [First12Slot0Tail25]
  exact horner_step _ _ _ _ _ First12Slot0Horner26 First12Slot0Cell25
def First12Slot0Tail24 : List WideExact := (word 1076726607 0 0 0 0 0 0 0) :: First12Slot0Tail25
theorem First12Slot0Horner24 : horner PinnedGamma First12Slot0Tail24 = (word 337788703 1391133052 500845506 1436673370 1200852439 1364330248 1494881888 990679852) := by
  rw [First12Slot0Tail24]
  exact horner_step _ _ _ _ _ First12Slot0Horner25 First12Slot0Cell24
def First12Slot0Tail23 : List WideExact := (word 215523933 0 0 0 0 0 0 0) :: First12Slot0Tail24
theorem First12Slot0Horner23 : horner PinnedGamma First12Slot0Tail23 = (word 1860235581 1360959703 635900119 459563562 1480778415 1788443590 341124727 181511062) := by
  rw [First12Slot0Tail23]
  exact horner_step _ _ _ _ _ First12Slot0Horner24 First12Slot0Cell23
def First12Slot0Tail22 : List WideExact := (word 826806051 0 0 0 0 0 0 0) :: First12Slot0Tail23
theorem First12Slot0Horner22 : horner PinnedGamma First12Slot0Tail22 = (word 1848183639 2055696761 1382199450 2122057355 699833014 1721376183 379500734 1414986574) := by
  rw [First12Slot0Tail22]
  exact horner_step _ _ _ _ _ First12Slot0Horner23 First12Slot0Cell22
def First12Slot0Tail21 : List WideExact := (word 1946024194 0 0 0 0 0 0 0) :: First12Slot0Tail22
theorem First12Slot0Horner21 : horner PinnedGamma First12Slot0Tail21 = (word 27108006 34604043 532437682 41857916 303222 188057212 1879240911 478881852) := by
  rw [First12Slot0Tail21]
  exact horner_step _ _ _ _ _ First12Slot0Horner22 First12Slot0Cell21
def First12Slot0Tail20 : List WideExact := (word 81614637 0 0 0 0 0 0 0) :: First12Slot0Tail21
theorem First12Slot0Horner20 : horner PinnedGamma First12Slot0Tail20 = (word 869184258 883899420 17031089 1414215618 1154100585 603870734 867399229 601477848) := by
  rw [First12Slot0Tail20]
  exact horner_step _ _ _ _ _ First12Slot0Horner21 First12Slot0Cell20
def First12Slot0Tail19 : List WideExact := (word 1182686194 0 0 0 0 0 0 0) :: First12Slot0Tail20
theorem First12Slot0Horner19 : horner PinnedGamma First12Slot0Tail19 = (word 1582343912 1179714530 1831474168 919768267 1994982125 684693758 1674229515 1487579900) := by
  rw [First12Slot0Tail19]
  exact horner_step _ _ _ _ _ First12Slot0Horner20 First12Slot0Cell19
def First12Slot0Tail18 : List WideExact := (word 858273036 0 0 0 0 0 0 0) :: First12Slot0Tail19
theorem First12Slot0Horner18 : horner PinnedGamma First12Slot0Tail18 = (word 277891587 124033549 1440106902 771849201 1980860619 921498438 953037996 1965494930) := by
  rw [First12Slot0Tail18]
  exact horner_step _ _ _ _ _ First12Slot0Horner19 First12Slot0Cell18
def First12Slot0Tail17 : List WideExact := (word 1028805112 0 0 0 0 0 0 0) :: First12Slot0Tail18
theorem First12Slot0Horner17 : horner PinnedGamma First12Slot0Tail17 = (word 1554873648 1595264382 1887205914 1417516588 1003938169 1219308564 2036142345 2097424292) := by
  rw [First12Slot0Tail17]
  exact horner_step _ _ _ _ _ First12Slot0Horner18 First12Slot0Cell17
def First12Slot0Tail16 : List WideExact := (word 1287986030 0 0 0 0 0 0 0) :: First12Slot0Tail17
theorem First12Slot0Horner16 : horner PinnedGamma First12Slot0Tail16 = (word 1955765365 1797106306 1463104754 2019121444 325392781 634862269 979505263 2110863534) := by
  rw [First12Slot0Tail16]
  exact horner_step _ _ _ _ _ First12Slot0Horner17 First12Slot0Cell16
def First12Slot0Tail15 : List WideExact := (word 579357422 0 0 0 0 0 0 0) :: First12Slot0Tail16
theorem First12Slot0Horner15 : horner PinnedGamma First12Slot0Tail15 = (word 487179507 2005421277 2125376143 1481920350 1478602840 1745005657 431090253 781983635) := by
  rw [First12Slot0Tail15]
  exact horner_step _ _ _ _ _ First12Slot0Horner16 First12Slot0Cell15
def First12Slot0Tail14 : List WideExact := (word 451374462 0 0 0 0 0 0 0) :: First12Slot0Tail15
theorem First12Slot0Horner14 : horner PinnedGamma First12Slot0Tail14 = (word 1537003230 589810764 254938067 1051050574 1533585546 1249586716 884906864 1124754705) := by
  rw [First12Slot0Tail14]
  exact horner_step _ _ _ _ _ First12Slot0Horner15 First12Slot0Cell14
def First12Slot0Tail13 : List WideExact := (word 261660772 0 0 0 0 0 0 0) :: First12Slot0Tail14
theorem First12Slot0Horner13 : horner PinnedGamma First12Slot0Tail13 = (word 1820837776 108298980 1090957527 1520851624 267436959 1819028377 553334189 841228737) := by
  rw [First12Slot0Tail13]
  exact horner_step _ _ _ _ _ First12Slot0Horner14 First12Slot0Cell13
def First12Slot0Tail12 : List WideExact := (word 547311475 0 0 0 0 0 0 0) :: First12Slot0Tail13
theorem First12Slot0Horner12 : horner PinnedGamma First12Slot0Tail12 = (word 175283304 10580200 720695730 1615588859 1357798883 1361746342 490567975 107254999) := by
  rw [First12Slot0Tail12]
  exact horner_step _ _ _ _ _ First12Slot0Horner13 First12Slot0Cell12
def First12Slot0Tail11 : List WideExact := (word 59224464 0 0 0 0 0 0 0) :: First12Slot0Tail12
theorem First12Slot0Horner11 : horner PinnedGamma First12Slot0Tail11 = (word 1579088395 912118023 1026431753 1330794084 878923821 1834115152 1232627680 1071630207) := by
  rw [First12Slot0Tail11]
  exact horner_step _ _ _ _ _ First12Slot0Horner12 First12Slot0Cell11
def First12Slot0Tail10 : List WideExact := (word 1528450810 0 0 0 0 0 0 0) :: First12Slot0Tail11
theorem First12Slot0Horner10 : horner PinnedGamma First12Slot0Tail10 = (word 957693866 241571848 967914469 422648544 731628432 2047023405 1642861193 889457771) := by
  rw [First12Slot0Tail10]
  exact horner_step _ _ _ _ _ First12Slot0Horner11 First12Slot0Cell10
def First12Slot0Tail9 : List WideExact := (word 1426278197 0 0 0 0 0 0 0) :: First12Slot0Tail10
theorem First12Slot0Horner9 : horner PinnedGamma First12Slot0Tail9 = (word 305500360 97099965 171527372 194761453 2091271738 228981444 1345552292 922399645) := by
  rw [First12Slot0Tail9]
  exact horner_step _ _ _ _ _ First12Slot0Horner10 First12Slot0Cell9
def First12Slot0Tail8 : List WideExact := (word 952283932 0 0 0 0 0 0 0) :: First12Slot0Tail9
theorem First12Slot0Horner8 : horner PinnedGamma First12Slot0Tail8 = (word 1961950789 1339688120 57248235 717839324 1612104904 475754415 893611029 2111161266) := by
  rw [First12Slot0Tail8]
  exact horner_step _ _ _ _ _ First12Slot0Horner9 First12Slot0Cell8
def First12Slot0Tail7 : List WideExact := (word 1873320770 0 0 0 0 0 0 0) :: First12Slot0Tail8
theorem First12Slot0Horner7 : horner PinnedGamma First12Slot0Tail7 = (word 1143569607 653642884 1420959772 838874592 1767393236 793645550 816777437 1259580050) := by
  rw [First12Slot0Tail7]
  exact horner_step _ _ _ _ _ First12Slot0Horner8 First12Slot0Cell7
def First12Slot0Tail6 : List WideExact := (word 829568726 0 0 0 0 0 0 0) :: First12Slot0Tail7
theorem First12Slot0Horner6 : horner PinnedGamma First12Slot0Tail6 = (word 1903332550 1562167785 981613179 1429473304 1779380450 1919911532 23362533 1321909945) := by
  rw [First12Slot0Tail6]
  exact horner_step _ _ _ _ _ First12Slot0Horner7 First12Slot0Cell6
def First12Slot0Tail5 : List WideExact := (word 1637671951 0 0 0 0 0 0 0) :: First12Slot0Tail6
theorem First12Slot0Horner5 : horner PinnedGamma First12Slot0Tail5 = (word 1565740031 2075715810 350845103 316943183 695710531 1802186259 515138521 557278719) := by
  rw [First12Slot0Tail5]
  exact horner_step _ _ _ _ _ First12Slot0Horner6 First12Slot0Cell5
def First12Slot0Tail4 : List WideExact := (word 420326776 0 0 0 0 0 0 0) :: First12Slot0Tail5
theorem First12Slot0Horner4 : horner PinnedGamma First12Slot0Tail4 = (word 711190056 859555425 1498242558 1243275956 72274683 901375778 1105142339 1566330845) := by
  rw [First12Slot0Tail4]
  exact horner_step _ _ _ _ _ First12Slot0Horner5 First12Slot0Cell4
def First12Slot0Tail3 : List WideExact := (word 1211432201 0 0 0 0 0 0 0) :: First12Slot0Tail4
theorem First12Slot0Horner3 : horner PinnedGamma First12Slot0Tail3 = (word 1642864585 516073912 132082054 991431479 1053443272 53212203 442961158 1296993472) := by
  rw [First12Slot0Tail3]
  exact horner_step _ _ _ _ _ First12Slot0Horner4 First12Slot0Cell3
def First12Slot0Tail2 : List WideExact := (word 903185462 0 0 0 0 0 0 0) :: First12Slot0Tail3
theorem First12Slot0Horner2 : horner PinnedGamma First12Slot0Tail2 = (word 1594642702 5558398 2001865426 1837982076 1536528869 1102804555 1759567523 1953978037) := by
  rw [First12Slot0Tail2]
  exact horner_step _ _ _ _ _ First12Slot0Horner3 First12Slot0Cell2
def First12Slot0Tail1 : List WideExact := (word 370423863 0 0 0 0 0 0 0) :: First12Slot0Tail2
theorem First12Slot0Horner1 : horner PinnedGamma First12Slot0Tail1 = (word 1558521463 244593749 274298378 5777453 1451210634 1845102598 535495160 1946446191) := by
  rw [First12Slot0Tail1]
  exact horner_step _ _ _ _ _ First12Slot0Horner2 First12Slot0Cell1
def First12Slot0Tail0 : List WideExact := (word 1386061579 0 0 0 0 0 0 0) :: First12Slot0Tail1
theorem First12Slot0Horner0 : horner PinnedGamma First12Slot0Tail0 = (word 2131634788 1490779237 1567029635 1161040601 83748141 746822377 750649888 274143816) := by
  rw [First12Slot0Tail0]
  exact horner_step _ _ _ _ _ First12Slot0Horner1 First12Slot0Cell0
theorem First12Slot0Spine : List.ofFn First12Slot0 = First12Slot0Tail0 := by rfl
attribute [local irreducible] PinnedGamma word
theorem First12Slot0Actual : TwoFoldExtraction.batchedWord
    (LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
      (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2) PinnedGamma
    (AspisR1.childIndex (⟨219971,by omega⟩ : Fin 262144) 0) = (word 2131634788 1490779237 1567029635 1161040601 83748141 746822377 750649888 274143816) := by
  rw [first_batched_horner,First12Word0,First12Slot0Spine,First12Slot0Horner0]
#print axioms First12Slot0Actual
end AspisRefine.PinnedArithmetic
