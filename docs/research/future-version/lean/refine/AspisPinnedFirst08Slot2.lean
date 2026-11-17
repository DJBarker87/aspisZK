import AspisPinnedFirst08Inputs
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft OraclePortStoredDecisionDraftC4
open AspisRefine.Pinned AspisRefine.PinnedCertificates
attribute [local irreducible] proofBytes words
theorem First08Slot2Cell28 : (word 1550474244 1819467714 1527154337 1356394705 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 0 0 0 0 0 0 0 0) = (word 1550474244 1819467714 1527154337 1356394705 0 0 0 0) := by
  exact horner_zero_cell _ _
theorem First08Slot2Cell27 : (word 474729380 1505645621 1104110258 234898526 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1550474244 1819467714 1527154337 1356394705 0 0 0 0) = (word 740256821 1728199879 985261476 1012846710 1288727607 722572523 992651010 1681824968) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-510182748749005511) 740256821 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12349199540237100458) 1728199879 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1824894304562396733) 985261476 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7585623400753903583) 1012846710 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-329851208410322926) 1288727607 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10011581508352017468) 722572523 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1327466480514789260) 992651010 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7191161199128893122) 1681824968 2147483647).mpr (by norm_num)
theorem First08Slot2Cell26 : (word 1900489862 518135752 1260823315 114644023 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 740256821 1728199879 985261476 1012846710 1288727607 722572523 992651010 1681824968) = (word 563965272 366068667 643311072 1341607337 838403724 288674465 1149301334 1787929496) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-7693595634247944631) 563965272 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21072535641375401133) 366068667 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-99911865011924864) 643311072 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12567074782474460618) 1341607337 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4158150120021265009) 838403724 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16854911259334900131) 288674465 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1581671183040544567) 1149301334 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10747963646362567579) 1787929496 2147483647).mpr (by norm_num)
theorem First08Slot2Cell25 : (word 404591443 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 563965272 366068667 643311072 1341607337 838403724 288674465 1149301334 1787929496) = (word 279188725 388092539 2135301818 279635009 23075436 1558485171 1607200496 909860176) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-8614047006555729615) 279188725 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18537963757025995476) 388092539 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-160297709956687215) 2135301818 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9103473901953798575) 279635009 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3522783778547761974) 23075436 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13369733017364262401) 1558485171 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (635685135695945322) 1607200496 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8972071922992215437) 909860176 2147483647).mpr (by norm_num)
theorem First08Slot2Cell24 : (word 760826532 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 279188725 388092539 2135301818 279635009 23075436 1558485171 1607200496 909860176) = (word 1083864650 1972788209 698675927 1474475704 903949772 1006135300 726951292 478980315) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (993108402811568289) 1083864650 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21074574663672561646) 1972788209 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (568436828263020102) 698675927 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9884475430961498789) 1474475704 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1010134344474803745) 903949772 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14895209656229794682) 1006135300 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4023104701911958697) 726951292 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9528442144739885454) 478980315 2147483647).mpr (by norm_num)
theorem First08Slot2Cell23 : (word 1383048235 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1083864650 1972788209 698675927 1474475704 903949772 1006135300 726951292 478980315) = (word 1319339898 2054608240 1015829540 1669302239 329373953 347181115 765361141 106439763) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-5014311380269901120) 1319339898 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17034242846605656625) 2054608240 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-89747055739009770) 1015829540 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12005419672087815346) 1669302239 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2111672243732992399) 329373953 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14185548427864518130) 347181115 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (190811441141559288) 765361141 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9804177831313884347) 106439763 2147483647).mpr (by norm_num)
theorem First08Slot2Cell22 : (word 1440460536 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1319339898 2054608240 1015829540 1669302239 329373953 347181115 765361141 106439763) = (word 357416556 1056713430 1785411285 358630555 728986878 2087334124 1385477137 1590035889) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-2166161379219915003) 357416556 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16559127247796075988) 1056713430 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (989304359570753712) 1785411285 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10335014245548528435) 358630555 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-599196381867605795) 728986878 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13282899724932580113) 2087334124 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (705038931602905529) 1385477137 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8777140935351381845) 1590035889 2147483647).mpr (by norm_num)
theorem First08Slot2Cell21 : (word 1975848335 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 357416556 1056713430 1785411285 358630555 728986878 2087334124 1385477137 1590035889) = (word 14991524 618346826 421211043 1330710362 1142842433 83444567 90357060 1238914897) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4804315247861205204) 14991524 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (23306465218487964673) 618346826 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1177124713797311227) 421211043 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13372269231830816591) 1330710362 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2717083982208929989) 1142842433 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18074517232860141569) 83444567 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2722406132966678875) 90357060 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11929464405571167735) 1238914897 2147483647).mpr (by norm_num)
theorem First08Slot2Cell20 : (word 940612423 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 14991524 618346826 421211043 1330710362 1142842433 83444567 90357060 1238914897) = (word 1959436825 105047425 1110722829 817521767 2044976246 1260487537 1794381212 151559823) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-9285028817988961500) 1959436825 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11038547031414099306) 105047425 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-818666418480528744) 1110722829 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6581607521365869071) 817521767 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-5253760614400650405) 2044976246 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7664622422362232952) 1260487537 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-621928227497630088) 1794381212 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6813784665110463603) 151559823 2147483647).mpr (by norm_num)
theorem First08Slot2Cell19 : (word 1146996030 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1959436825 105047425 1110722829 817521767 2044976246 1260487537 1794381212 151559823) = (word 885259818 954219765 206822359 254327879 1511610699 323184485 1250958702 244461568) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (6194367416166145400) 885259818 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21886645225809921330) 954219765 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7741160039862737856) 206822359 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12901299515479522600) 254327879 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9104360599183620565) 1511610699 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15988560504414918975) 323184485 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6936108942515509442) 1250958702 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10054276598775038310) 244461568 2147483647).mpr (by norm_num)
theorem First08Slot2Cell18 : (word 963544420 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 885259818 954219765 206822359 254327879 1511610699 323184485 1250958702 244461568) = (word 1069610125 2067548926 528661989 342141371 1390222701 244011533 1103208645 1032099132) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (2924533417277449537) 1069610125 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13279358767044544026) 2067548926 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4107246244181770367) 528661989 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8211587773350138516) 342141371 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4042953769370399580) 1390222701 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10592262632210482318) 244011533 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3945749845947278236) 1103208645 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5263131327727651102) 1032099132 2147483647).mpr (by norm_num)
theorem First08Slot2Cell17 : (word 276462556 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1069610125 2067548926 528661989 342141371 1390222701 244011533 1103208645 1032099132) = (word 11033613 1805268362 1747667380 2144205007 1621702152 2054681456 1998054433 758672305) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-1761440415962356351) 11033613 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17257708751270105134) 1805268362 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2201973003305964581) 1747667380 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10806692625770073454) 2144205007 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-314261157552444480) 1621702152 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14913798436788046363) 2054681456 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3094336230074437457) 1998054433 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7562175627853557338) 758672305 2147483647).mpr (by norm_num)
theorem First08Slot2Cell16 : (word 2015320825 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 11033613 1805268362 1747667380 2144205007 1621702152 2054681456 1998054433 758672305) = (word 177830682 2100650899 657654213 2079665264 918784159 1356260449 1046666914 1322636695) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-5395612725879792261) 177830682 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (30616319676833028732) 2100650899 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-158339839855946685) 657654213 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18202736205596652583) 2079665264 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1953387249362325675) 918784159 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21690108456993908459) 1356260449 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2322782177658045047) 1046666914 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16061619221935237737) 1322636695 2147483647).mpr (by norm_num)
theorem First08Slot2Cell15 : (word 177778493 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 177830682 2100650899 657654213 2079665264 918784159 1356260449 1046666914 1322636695) = (word 794084544 1424564213 1717140006 1600309943 657253981 15927498 774985648 617508850) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-12677536775737698862) 794084544 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21896244716553040595) 1424564213 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3837932125946929146) 1717140006 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14303340557150417356) 1600309943 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-7646118120793975242) 657253981 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17179690451689405923) 15927498 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2135599817467383519) 774985648 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12693920256309769600) 617508850 2147483647).mpr (by norm_num)
theorem First08Slot2Cell14 : (word 1255906778 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 794084544 1424564213 1717140006 1600309943 657253981 15927498 774985648 617508850) = (word 1427636529 395445668 86937210 852960264 540176338 2012278756 11131075 680148504) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-2198425533239475726) 1427636529 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19053674908966552798) 395445668 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2096655150851353849) 86937210 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9693802766799505283) 852960264 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-883189360521519127) 540176338 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13312727244069687832) 2012278756 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2565090953458599807) 11131075 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9503734420016866786) 680148504 2147483647).mpr (by norm_num)
theorem First08Slot2Cell13 : (word 1374582163 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1427636529 395445668 86937210 852960264 540176338 2012278756 11131075 680148504) = (word 817369860 747914631 118176955 1832399380 598938097 708552262 1025486760 1017684487) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-7344503037390362567) 817369860 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8792094451553840865) 747914631 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1763552670032983974) 118176955 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8879419218706309275) 1832399380 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2307916050814874423) 598938097 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8933870578860076634) 708552262 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1809255882105079568) 1025486760 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7558650544443437255) 1017684487 2147483647).mpr (by norm_num)
theorem First08Slot2Cell12 : (word 881185017 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 817369860 747914631 118176955 1832399380 598938097 708552262 1025486760 1017684487) = (word 1001965481 375947122 217153631 2016133736 1053807916 1662333006 691187143 1065475863) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-8794807357305281265) 1001965481 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16060954510375292254) 375947122 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1255205866491591029) 217153631 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9694756220637175697) 2016133736 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3244518872377882976) 1053807916 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12309893298724152020) 1662333006 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1479259019661970877) 691187143 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8851280076140297835) 1065475863 2147483647).mpr (by norm_num)
theorem First08Slot2Cell11 : (word 1374438426 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1001965481 375947122 217153631 2016133736 1053807916 1662333006 691187143 1065475863) = (word 1430904964 1376892647 461600744 1668191901 2011417378 133174626 533971031 1525467753) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-10815602948458194001) 1430904964 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16582397256361095679) 1376892647 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1605298902468014694) 461600744 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11760229747437936976) 1668191901 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3632932046072359927) 2011417378 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12844924358772877331) 133174626 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1888960429644734631) 533971031 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10952250649440444039) 1525467753 2147483647).mpr (by norm_num)
theorem First08Slot2Cell10 : (word 182499269 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1430904964 1376892647 461600744 1668191901 2011417378 133174626 533971031 1525467753) = (word 797096470 555854462 163288914 271803146 1972284862 999885883 1613494053 311061890) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-8613307898001099292) 797096470 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18730030214930549757) 555854462 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2259966783303815088) 163288914 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12090501987089462280) 271803146 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2831085102843117683) 1972284862 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14866689179310808611) 999885883 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1372587891402941521) 1613494053 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10412580519459461087) 311061890 2147483647).mpr (by norm_num)
theorem First08Slot2Cell9 : (word 369884598 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 797096470 555854462 163288914 271803146 1972284862 999885883 1613494053 311061890) = (word 1401664714 372672756 799161594 203380464 1699316593 915587179 343912431 218913603) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (2919295241138003374) 1401664714 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16022919504082032678) 372672756 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4397746270166474524) 799161594 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10229388046012459640) 203380464 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5093314770483500504) 1699316593 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12329684045559174088) 915587179 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4525088944716971799) 343912431 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6834219956353912211) 218913603 2147483647).mpr (by norm_num)
theorem First08Slot2Cell8 : (word 1495969200 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1401664714 372672756 799161594 203380464 1699316593 915587179 343912431 218913603) = (word 740307039 1478811913 1318680327 423717381 1733462933 568449266 1117417382 475756231) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (2767213650494223376) 740307039 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11002632048124000748) 1478811913 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4932826853236776768) 1318680327 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8169856509698578328) 423717381 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4383725524315688270) 1733462933 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8895148854404318062) 568449266 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4414271754148849178) 1117417382 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6219209594631967340) 475756231 2147483647).mpr (by norm_num)
theorem First08Slot2Cell7 : (word 1937792680 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 740307039 1478811913 1318680327 423717381 1733462933 568449266 1117417382 475756231) = (word 505681613 1221292408 455545492 1537485446 384347920 599031091 394957436 409544327) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (2606084816899063330) 505681613 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18641894439443812610) 1221292408 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4340590949608280482) 455545492 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10993280596566095258) 1537485446 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2752584315077551452) 384347920 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14040315706797591474) 599031091 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5375188924313997001) 394957436 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8472887783231170925) 409544327 2147483647).mpr (by norm_num)
theorem First08Slot2Cell6 : (word 1278712938 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 505681613 1221292408 455545492 1537485446 384347920 599031091 394957436 409544327) = (word 354621165 1202661595 1779450785 1641552902 752329518 1515599535 1116090343 1561084960) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-6306403964662527765) 354621165 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11653464586689728576) 1202661595 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1393550167378098017) 1779450785 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7865959595301477086) 1641552902 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3385831972485895254) 752329518 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9085806785006644330) 1515599535 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1368942243124798633) 1116090343 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7221175351729109677) 1561084960 2147483647).mpr (by norm_num)
theorem First08Slot2Cell5 : (word 634041339 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 354621165 1202661595 1779450785 1641552902 752329518 1515599535 1116090343 1561084960) = (word 1618031722 628155081 1200345681 1959640791 283106158 1273646167 176422594 486007235) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-8973651736136591912) 1618031722 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (24514268179722700982) 628155081 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1710316918708872532) 1200345681 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13771821688256663837) 1959640791 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-5063263986151554311) 283106158 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17884002049780666907) 1273646167 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (853955423685854948) 176422594 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13467988452648161656) 486007235 2147483647).mpr (by norm_num)
theorem First08Slot2Cell4 : (word 902730131 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1618031722 628155081 1200345681 1959640791 283106158 1273646167 176422594 486007235) = (word 1059784286 612055058 1760240540 2027973812 1369160869 335876732 691377607 2120831805) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-6114961947220479652) 1059784286 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14951419821252607446) 612055058 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (32907407659192675) 1760240540 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10078258581236750114) 2027973812 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1617426169064309322) 1369160869 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11515488252549569374) 335876732 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-570863180598882341) 691377607 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10248148130062654049) 2120831805 2147483647).mpr (by norm_num)
theorem First08Slot2Cell3 : (word 282886009 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1059784286 612055058 1760240540 2027973812 1369160869 335876732 691377607 2120831805) = (word 1483890860 1183515876 1143789705 1188706388 1081763093 1278619027 590692405 1127374796) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-10302250210257779546) 1483890860 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (24191336147857259715) 1183515876 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1389977998758278473) 1143789705 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12381678567706139189) 1188706388 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4426030373820744848) 1081763093 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16884700775518906821) 1278619027 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2014583901234316656) 590692405 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13153833792124404609) 1127374796 2147483647).mpr (by norm_num)
theorem First08Slot2Cell2 : (word 821986960 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1483890860 1183515876 1143789705 1188706388 1081763093 1278619027 590692405 1127374796) = (word 1306957589 60550723 37499354 531039297 1179819733 546374129 2067709662 653595260) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-5703387312932284371) 1306957589 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18662259564725967322) 60550723 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (891484461214847248) 37499354 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12333228980182591339) 531039297 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1702770936071747296) 1179819733 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15219910733679626645) 546374129 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1494450624534939909) 2067709662 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10904404936251710834) 653595260 2147483647).mpr (by norm_num)
theorem First08Slot2Cell1 : (word 717881164 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1306957589 60550723 37499354 531039297 1179819733 546374129 2067709662 653595260) = (word 829413548 20345522 608977926 1277426952 27671724 564576207 1876088165 294126647) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (2174127043646045854) 829413548 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17421217473615446195) 20345522 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4273151762005865023) 608977926 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9054060102370657700) 1277426952 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5543236814326410148) 27671724 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13244634180455364242) 564576207 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3906407632774505294) 1876088165 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6432892974765150222) 294126647 2147483647).mpr (by norm_num)
theorem First08Slot2Cell0 : (word 349487116 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 829413548 20345522 608977926 1277426952 27671724 564576207 1876088165 294126647) = (word 162050150 9946752 123211817 1697728632 1070038225 1182793670 1988826525 368276219) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (491266474590472163) 162050150 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16937722821952013351) 9946752 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1677603096899353063) 123211817 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7637494271204237137) 1697728632 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3172465476680401851) 1070038225 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11624432675789172712) 1182793670 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1720705135669722421) 1988826525 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6926311891454462730) 368276219 2147483647).mpr (by norm_num)
def First08Slot2Tail29 : List WideExact := []
theorem First08Slot2Horner29 : horner PinnedGamma First08Slot2Tail29 = (word 0 0 0 0 0 0 0 0) := by rfl
def First08Slot2Tail28 : List WideExact := (word 1550474244 1819467714 1527154337 1356394705 0 0 0 0) :: First08Slot2Tail29
theorem First08Slot2Horner28 : horner PinnedGamma First08Slot2Tail28 = (word 1550474244 1819467714 1527154337 1356394705 0 0 0 0) := by
  rw [First08Slot2Tail28]
  exact horner_step _ _ _ _ _ First08Slot2Horner29 First08Slot2Cell28
def First08Slot2Tail27 : List WideExact := (word 474729380 1505645621 1104110258 234898526 0 0 0 0) :: First08Slot2Tail28
theorem First08Slot2Horner27 : horner PinnedGamma First08Slot2Tail27 = (word 740256821 1728199879 985261476 1012846710 1288727607 722572523 992651010 1681824968) := by
  rw [First08Slot2Tail27]
  exact horner_step _ _ _ _ _ First08Slot2Horner28 First08Slot2Cell27
def First08Slot2Tail26 : List WideExact := (word 1900489862 518135752 1260823315 114644023 0 0 0 0) :: First08Slot2Tail27
theorem First08Slot2Horner26 : horner PinnedGamma First08Slot2Tail26 = (word 563965272 366068667 643311072 1341607337 838403724 288674465 1149301334 1787929496) := by
  rw [First08Slot2Tail26]
  exact horner_step _ _ _ _ _ First08Slot2Horner27 First08Slot2Cell26
def First08Slot2Tail25 : List WideExact := (word 404591443 0 0 0 0 0 0 0) :: First08Slot2Tail26
theorem First08Slot2Horner25 : horner PinnedGamma First08Slot2Tail25 = (word 279188725 388092539 2135301818 279635009 23075436 1558485171 1607200496 909860176) := by
  rw [First08Slot2Tail25]
  exact horner_step _ _ _ _ _ First08Slot2Horner26 First08Slot2Cell25
def First08Slot2Tail24 : List WideExact := (word 760826532 0 0 0 0 0 0 0) :: First08Slot2Tail25
theorem First08Slot2Horner24 : horner PinnedGamma First08Slot2Tail24 = (word 1083864650 1972788209 698675927 1474475704 903949772 1006135300 726951292 478980315) := by
  rw [First08Slot2Tail24]
  exact horner_step _ _ _ _ _ First08Slot2Horner25 First08Slot2Cell24
def First08Slot2Tail23 : List WideExact := (word 1383048235 0 0 0 0 0 0 0) :: First08Slot2Tail24
theorem First08Slot2Horner23 : horner PinnedGamma First08Slot2Tail23 = (word 1319339898 2054608240 1015829540 1669302239 329373953 347181115 765361141 106439763) := by
  rw [First08Slot2Tail23]
  exact horner_step _ _ _ _ _ First08Slot2Horner24 First08Slot2Cell23
def First08Slot2Tail22 : List WideExact := (word 1440460536 0 0 0 0 0 0 0) :: First08Slot2Tail23
theorem First08Slot2Horner22 : horner PinnedGamma First08Slot2Tail22 = (word 357416556 1056713430 1785411285 358630555 728986878 2087334124 1385477137 1590035889) := by
  rw [First08Slot2Tail22]
  exact horner_step _ _ _ _ _ First08Slot2Horner23 First08Slot2Cell22
def First08Slot2Tail21 : List WideExact := (word 1975848335 0 0 0 0 0 0 0) :: First08Slot2Tail22
theorem First08Slot2Horner21 : horner PinnedGamma First08Slot2Tail21 = (word 14991524 618346826 421211043 1330710362 1142842433 83444567 90357060 1238914897) := by
  rw [First08Slot2Tail21]
  exact horner_step _ _ _ _ _ First08Slot2Horner22 First08Slot2Cell21
def First08Slot2Tail20 : List WideExact := (word 940612423 0 0 0 0 0 0 0) :: First08Slot2Tail21
theorem First08Slot2Horner20 : horner PinnedGamma First08Slot2Tail20 = (word 1959436825 105047425 1110722829 817521767 2044976246 1260487537 1794381212 151559823) := by
  rw [First08Slot2Tail20]
  exact horner_step _ _ _ _ _ First08Slot2Horner21 First08Slot2Cell20
def First08Slot2Tail19 : List WideExact := (word 1146996030 0 0 0 0 0 0 0) :: First08Slot2Tail20
theorem First08Slot2Horner19 : horner PinnedGamma First08Slot2Tail19 = (word 885259818 954219765 206822359 254327879 1511610699 323184485 1250958702 244461568) := by
  rw [First08Slot2Tail19]
  exact horner_step _ _ _ _ _ First08Slot2Horner20 First08Slot2Cell19
def First08Slot2Tail18 : List WideExact := (word 963544420 0 0 0 0 0 0 0) :: First08Slot2Tail19
theorem First08Slot2Horner18 : horner PinnedGamma First08Slot2Tail18 = (word 1069610125 2067548926 528661989 342141371 1390222701 244011533 1103208645 1032099132) := by
  rw [First08Slot2Tail18]
  exact horner_step _ _ _ _ _ First08Slot2Horner19 First08Slot2Cell18
def First08Slot2Tail17 : List WideExact := (word 276462556 0 0 0 0 0 0 0) :: First08Slot2Tail18
theorem First08Slot2Horner17 : horner PinnedGamma First08Slot2Tail17 = (word 11033613 1805268362 1747667380 2144205007 1621702152 2054681456 1998054433 758672305) := by
  rw [First08Slot2Tail17]
  exact horner_step _ _ _ _ _ First08Slot2Horner18 First08Slot2Cell17
def First08Slot2Tail16 : List WideExact := (word 2015320825 0 0 0 0 0 0 0) :: First08Slot2Tail17
theorem First08Slot2Horner16 : horner PinnedGamma First08Slot2Tail16 = (word 177830682 2100650899 657654213 2079665264 918784159 1356260449 1046666914 1322636695) := by
  rw [First08Slot2Tail16]
  exact horner_step _ _ _ _ _ First08Slot2Horner17 First08Slot2Cell16
def First08Slot2Tail15 : List WideExact := (word 177778493 0 0 0 0 0 0 0) :: First08Slot2Tail16
theorem First08Slot2Horner15 : horner PinnedGamma First08Slot2Tail15 = (word 794084544 1424564213 1717140006 1600309943 657253981 15927498 774985648 617508850) := by
  rw [First08Slot2Tail15]
  exact horner_step _ _ _ _ _ First08Slot2Horner16 First08Slot2Cell15
def First08Slot2Tail14 : List WideExact := (word 1255906778 0 0 0 0 0 0 0) :: First08Slot2Tail15
theorem First08Slot2Horner14 : horner PinnedGamma First08Slot2Tail14 = (word 1427636529 395445668 86937210 852960264 540176338 2012278756 11131075 680148504) := by
  rw [First08Slot2Tail14]
  exact horner_step _ _ _ _ _ First08Slot2Horner15 First08Slot2Cell14
def First08Slot2Tail13 : List WideExact := (word 1374582163 0 0 0 0 0 0 0) :: First08Slot2Tail14
theorem First08Slot2Horner13 : horner PinnedGamma First08Slot2Tail13 = (word 817369860 747914631 118176955 1832399380 598938097 708552262 1025486760 1017684487) := by
  rw [First08Slot2Tail13]
  exact horner_step _ _ _ _ _ First08Slot2Horner14 First08Slot2Cell13
def First08Slot2Tail12 : List WideExact := (word 881185017 0 0 0 0 0 0 0) :: First08Slot2Tail13
theorem First08Slot2Horner12 : horner PinnedGamma First08Slot2Tail12 = (word 1001965481 375947122 217153631 2016133736 1053807916 1662333006 691187143 1065475863) := by
  rw [First08Slot2Tail12]
  exact horner_step _ _ _ _ _ First08Slot2Horner13 First08Slot2Cell12
def First08Slot2Tail11 : List WideExact := (word 1374438426 0 0 0 0 0 0 0) :: First08Slot2Tail12
theorem First08Slot2Horner11 : horner PinnedGamma First08Slot2Tail11 = (word 1430904964 1376892647 461600744 1668191901 2011417378 133174626 533971031 1525467753) := by
  rw [First08Slot2Tail11]
  exact horner_step _ _ _ _ _ First08Slot2Horner12 First08Slot2Cell11
def First08Slot2Tail10 : List WideExact := (word 182499269 0 0 0 0 0 0 0) :: First08Slot2Tail11
theorem First08Slot2Horner10 : horner PinnedGamma First08Slot2Tail10 = (word 797096470 555854462 163288914 271803146 1972284862 999885883 1613494053 311061890) := by
  rw [First08Slot2Tail10]
  exact horner_step _ _ _ _ _ First08Slot2Horner11 First08Slot2Cell10
def First08Slot2Tail9 : List WideExact := (word 369884598 0 0 0 0 0 0 0) :: First08Slot2Tail10
theorem First08Slot2Horner9 : horner PinnedGamma First08Slot2Tail9 = (word 1401664714 372672756 799161594 203380464 1699316593 915587179 343912431 218913603) := by
  rw [First08Slot2Tail9]
  exact horner_step _ _ _ _ _ First08Slot2Horner10 First08Slot2Cell9
def First08Slot2Tail8 : List WideExact := (word 1495969200 0 0 0 0 0 0 0) :: First08Slot2Tail9
theorem First08Slot2Horner8 : horner PinnedGamma First08Slot2Tail8 = (word 740307039 1478811913 1318680327 423717381 1733462933 568449266 1117417382 475756231) := by
  rw [First08Slot2Tail8]
  exact horner_step _ _ _ _ _ First08Slot2Horner9 First08Slot2Cell8
def First08Slot2Tail7 : List WideExact := (word 1937792680 0 0 0 0 0 0 0) :: First08Slot2Tail8
theorem First08Slot2Horner7 : horner PinnedGamma First08Slot2Tail7 = (word 505681613 1221292408 455545492 1537485446 384347920 599031091 394957436 409544327) := by
  rw [First08Slot2Tail7]
  exact horner_step _ _ _ _ _ First08Slot2Horner8 First08Slot2Cell7
def First08Slot2Tail6 : List WideExact := (word 1278712938 0 0 0 0 0 0 0) :: First08Slot2Tail7
theorem First08Slot2Horner6 : horner PinnedGamma First08Slot2Tail6 = (word 354621165 1202661595 1779450785 1641552902 752329518 1515599535 1116090343 1561084960) := by
  rw [First08Slot2Tail6]
  exact horner_step _ _ _ _ _ First08Slot2Horner7 First08Slot2Cell6
def First08Slot2Tail5 : List WideExact := (word 634041339 0 0 0 0 0 0 0) :: First08Slot2Tail6
theorem First08Slot2Horner5 : horner PinnedGamma First08Slot2Tail5 = (word 1618031722 628155081 1200345681 1959640791 283106158 1273646167 176422594 486007235) := by
  rw [First08Slot2Tail5]
  exact horner_step _ _ _ _ _ First08Slot2Horner6 First08Slot2Cell5
def First08Slot2Tail4 : List WideExact := (word 902730131 0 0 0 0 0 0 0) :: First08Slot2Tail5
theorem First08Slot2Horner4 : horner PinnedGamma First08Slot2Tail4 = (word 1059784286 612055058 1760240540 2027973812 1369160869 335876732 691377607 2120831805) := by
  rw [First08Slot2Tail4]
  exact horner_step _ _ _ _ _ First08Slot2Horner5 First08Slot2Cell4
def First08Slot2Tail3 : List WideExact := (word 282886009 0 0 0 0 0 0 0) :: First08Slot2Tail4
theorem First08Slot2Horner3 : horner PinnedGamma First08Slot2Tail3 = (word 1483890860 1183515876 1143789705 1188706388 1081763093 1278619027 590692405 1127374796) := by
  rw [First08Slot2Tail3]
  exact horner_step _ _ _ _ _ First08Slot2Horner4 First08Slot2Cell3
def First08Slot2Tail2 : List WideExact := (word 821986960 0 0 0 0 0 0 0) :: First08Slot2Tail3
theorem First08Slot2Horner2 : horner PinnedGamma First08Slot2Tail2 = (word 1306957589 60550723 37499354 531039297 1179819733 546374129 2067709662 653595260) := by
  rw [First08Slot2Tail2]
  exact horner_step _ _ _ _ _ First08Slot2Horner3 First08Slot2Cell2
def First08Slot2Tail1 : List WideExact := (word 717881164 0 0 0 0 0 0 0) :: First08Slot2Tail2
theorem First08Slot2Horner1 : horner PinnedGamma First08Slot2Tail1 = (word 829413548 20345522 608977926 1277426952 27671724 564576207 1876088165 294126647) := by
  rw [First08Slot2Tail1]
  exact horner_step _ _ _ _ _ First08Slot2Horner2 First08Slot2Cell1
def First08Slot2Tail0 : List WideExact := (word 349487116 0 0 0 0 0 0 0) :: First08Slot2Tail1
theorem First08Slot2Horner0 : horner PinnedGamma First08Slot2Tail0 = (word 162050150 9946752 123211817 1697728632 1070038225 1182793670 1988826525 368276219) := by
  rw [First08Slot2Tail0]
  exact horner_step _ _ _ _ _ First08Slot2Horner1 First08Slot2Cell0
theorem First08Slot2Spine : List.ofFn First08Slot2 = First08Slot2Tail0 := by rfl
attribute [local irreducible] PinnedGamma word
theorem First08Slot2Actual : TwoFoldExtraction.batchedWord
    (LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
      (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2) PinnedGamma
    (AspisR1.childIndex (⟨236470,by omega⟩ : Fin 262144) 2) = (word 162050150 9946752 123211817 1697728632 1070038225 1182793670 1988826525 368276219) := by
  rw [first_batched_horner,First08Word2,First08Slot2Spine,First08Slot2Horner0]
#print axioms First08Slot2Actual
end AspisRefine.PinnedArithmetic
