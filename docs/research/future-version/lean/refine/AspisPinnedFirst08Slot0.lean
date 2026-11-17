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
theorem First08Slot0Cell28 : (word 863284573 291736793 1666736321 1152038034 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 0 0 0 0 0 0 0 0) = (word 863284573 291736793 1666736321 1152038034 0 0 0 0) := by
  exact horner_zero_cell _ _
theorem First08Slot0Cell27 : (word 1833096448 52724632 1867705354 479711935 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 863284573 291736793 1666736321 1152038034 0 0 0 0) = (word 1795316588 1589455210 82237321 2146761115 913939855 1880948812 1022901957 764571591) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (891476210193009061) 1795316588 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9648852393603756326) 1589455210 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2462103829014940354) 82237321 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4290204213924937114) 2146761115 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1119598447182635993) 913939855 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5828604418254587551) 1880948812 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2118607792631357861) 1022901957 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5564375136550857821) 764571591 2147483647).mpr (by norm_num)
theorem First08Slot0Cell26 : (word 894294545 1680666715 264666759 1947349780 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1795316588 1589455210 82237321 2146761115 913939855 1880948812 1022901957 764571591) = (word 686710610 2103716896 1849922740 1577066080 1616766714 152202084 651448473 1415180007) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-9633703524138093579) 686710610 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19725299628852608283) 2103716896 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1513262530120387273) 1849922740 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15006518505933399096) 1577066080 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2802374619080296264) 1616766714 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17102442192278012481) 152202084 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2048768987794132562) 651448473 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12353372064142979587) 1415180007 2147483647).mpr (by norm_num)
theorem First08Slot0Cell25 : (word 1962660720 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 686710610 2103716896 1849922740 1577066080 1616766714 152202084 651448473 1415180007) = (word 725924531 204052685 20337754 458264771 559303063 1912992487 824670785 1720519746) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-6226200528874599554) 725924531 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (23395291064473488958) 204052685 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1831716629363241782) 20337754 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13172488599644694418) 458264771 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3840215786984789653) 559303063 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17202063906736041709) 1912992487 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3082314542430703811) 824670785 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12206967338896806915) 1720519746 2147483647).mpr (by norm_num)
theorem First08Slot0Cell24 : (word 880649847 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 725924531 204052685 20337754 458264771 559303063 1912992487 824670785 1720519746) = (word 1773633119 831839054 402511176 1577325108 650325746 754915394 1351606175 400143218) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-10070593381517796088) 1773633119 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13539932838102948080) 831839054 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3173325413559457130) 402511176 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9527056293036442561) 1577325108 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4441591171754846662) 650325746 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12100406570847078635) 754915394 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1404033860848049577) 1351606175 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8180361649636293704) 400143218 2147483647).mpr (by norm_num)
theorem First08Slot0Cell23 : (word 1358652453 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1773633119 831839054 402511176 1577325108 650325746 754915394 1351606175 400143218) = (word 863096573 590024867 39589719 302697567 1997411285 1410846884 791724523 605800590) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-1991080754268517943) 863096573 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17629074415685530897) 590024867 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2218198352947501066) 39589719 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10681001559268374453) 302697567 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2232213011426787333) 1997411285 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13957815718820942270) 1410846884 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1185302794447006898) 791724523 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8814055012175456225) 605800590 2147483647).mpr (by norm_num)
theorem First08Slot0Cell22 : (word 995851605 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 863096573 590024867 39589719 302697567 1997411285 1410846884 791724523 605800590) = (word 1487647229 1499999617 1622997468 1138049332 358122577 330385723 298201443 323144725) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-1674848028388215601) 1487647229 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12726837842163699282) 1499999617 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2376223865715614676) 1622997468 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10121049988037009028) 1138049332 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1715406192370242209) 358122577 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10769741201407323161) 330385723 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2533465428080252574) 298201443 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7157412205914903326) 323144725 2147483647).mpr (by norm_num)
theorem First08Slot0Cell21 : (word 487007170 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1487647229 1499999617 1622997468 1138049332 358122577 330385723 298201443 323144725) = (word 402689188 263224171 1672074570 32883966 2101720999 1563202167 1463813848 119220240) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-429385594571094915) 402689188 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14950367871744326315) 263224171 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2326529837895178283) 1672074570 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8834231784402241275) 32883966 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (289079186063077294) 2101720999 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11756769292184171442) 1563202167 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2382454205242649572) 1463813848 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8202895255392883842) 119220240 2147483647).mpr (by norm_num)
theorem First08Slot0Cell20 : (word 366924235 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 402689188 263224171 1672074570 32883966 2101720999 1563202167 1463813848 119220240) = (word 1714278370 1082541163 2069551919 609531615 1430977830 860595369 1515275655 1078999942) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (6847558161316903973) 1714278370 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19464845717984786509) 1082541163 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5855983941589243506) 2069551919 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11273805362243535455) 609531615 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6661945980430255104) 1430977830 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13250950686071454148) 860595369 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7490257097056832316) 1515275655 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8955569625878172996) 1078999942 2147483647).mpr (by norm_num)
theorem First08Slot0Cell19 : (word 424727571 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1714278370 1082541163 2069551919 609531615 1430977830 860595369 1515275655 1078999942) = (word 410751743 167190927 2130602956 1819868368 1956459625 25483953 1262423189 227498480) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (2533287801230424916) 410751743 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (25365029336810373620) 167190927 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5519437790620447985) 2130602956 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13520632346993434070) 1819868368 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4004422310524621481) 1956459625 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19110897728517161527) 25483953 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6783180737181492914) 1262423189 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11552455710250514280) 227498480 2147483647).mpr (by norm_num)
theorem First08Slot0Cell18 : (word 1689359138 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 410751743 167190927 2130602956 1819868368 1956459625 25483953 1262423189 227498480) = (word 211174185 627825297 698246162 1202041273 1350400880 1820875140 234302347 1348683828) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (3121168089416533882) 211174185 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22599453072930968802) 627825297 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6776822288794135586) 698246162 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10388019857253883820) 1202041273 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4644597886000275737) 1350400880 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12929673030915424070) 1820875140 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6486557259603994782) 234302347 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10590222669879392609) 1348683828 2147483647).mpr (by norm_num)
theorem First08Slot0Cell17 : (word 742912649 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 211174185 627825297 698246162 1202041273 1350400880 1820875140 234302347 1348683828) = (word 196413495 2072327672 2045872378 2056152711 101455800 767894986 905168703 1546362834) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-10747332812466983750) 196413495 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14993865597205046098) 2072327672 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2331438752013523106) 2045872378 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11068040962467642699) 2056152711 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-5622058472736081789) 101455800 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11649341441275042084) 767894986 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-856539964270584738) 905168703 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10391531203814447787) 1546362834 2147483647).mpr (by norm_num)
theorem First08Slot0Cell16 : (word 129016005 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 196413495 2072327672 2045872378 2056152711 101455800 767894986 905168703 1546362834) = (word 302986551 301508256 1183639566 1141455643 1094626012 1756854107 1036713585 636856983) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-10643793632077027058) 302986551 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (24538876843047088551) 301508256 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3109143831013444674) 1183639566 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12947578308650542938) 1141455643 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-7856625314375444208) 1094626012 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17915598299284732897) 1756854107 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-417048036244566937) 1036713585 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13275487194048210956) 636856983 2147483647).mpr (by norm_num)
theorem First08Slot0Cell15 : (word 2008134935 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 302986551 301508256 1183639566 1141455643 1094626012 1756854107 1036713585 636856983) = (word 646826504 854648311 972541347 2110410039 321066842 1215569326 2147241270 1879250092) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-3417174131347143278) 646826504 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18020590706619639401) 854648311 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (387653232701561988) 972541347 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11009382423081774910) 2110410039 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-267187301551074759) 321066842 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12643896038395204802) 1215569326 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1806120582775507715) 2147241270 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10194865646040003606) 1879250092 2147483647).mpr (by norm_num)
theorem First08Slot0Cell14 : (word 1511929151 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 646826504 854648311 972541347 2110410039 321066842 1215569326 2147241270 1879250092) = (word 1545118723 1760794717 1303155356 451012817 1118353526 465557262 2142915983 1689576707) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-10778381056672160524) 1545118723 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (27729297229025842820) 1760794717 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2323534889801332747) 1303155356 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14138568417849202348) 451012817 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4503047916278723351) 1118353526 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20326786689815106929) 465557262 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-443455972258005177) 2142915983 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13486749440075089583) 1689576707 2147483647).mpr (by norm_num)
theorem First08Slot0Cell13 : (word 894099824 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1545118723 1760794717 1303155356 451012817 1118353526 465557262 2142915983 1689576707) = (word 1401269065 1082411129 1036671262 908513320 447773942 1040543130 588122765 210725603) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-781236074575515794) 1401269065 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (27011346945691950741) 1082411129 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3313515692242921263) 1036671262 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13944435787096236854) 908513320 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1358979531179318168) 447773942 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21633271724252580238) 1040543130 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5221143037675280048) 588122765 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10900161591874231410) 210725603 2147483647).mpr (by norm_num)
theorem First08Slot0Cell12 : (word 106969295 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1401269065 1082411129 1036671262 908513320 447773942 1040543130 588122765 210725603) = (word 1870665072 964958858 238003955 334269181 1815356711 1960347798 108853430 269154651) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-531861998761987896) 1870665072 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13800985887430292337) 964958858 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1505693723946978821) 238003955 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9204952610387225529) 334269181 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1135055872166401677) 1815356711 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11374594706100137303) 1960347798 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1658902214433948457) 108853430 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7813647334669790117) 269154651 2147483647).mpr (by norm_num)
theorem First08Slot0Cell11 : (word 1062896350 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1870665072 964958858 238003955 334269181 1815356711 1960347798 108853430 269154651) = (word 2039986908 959519567 1411493400 484784858 1782302685 1370829960 1570867886 1996298894) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-1319102825393519379) 2039986908 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10745262967952206803) 959519567 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2561341910120284237) 1411493400 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11258545568808989633) 484784858 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2172933720148551796) 1782302685 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10904837569024470154) 1370829960 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2003406284191595489) 1570867886 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7942639023293022805) 1996298894 2147483647).mpr (by norm_num)
theorem First08Slot0Cell10 : (word 453980343 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 2039986908 959519567 1411493400 484784858 1782302685 1370829960 1570867886 1996298894) = (word 599394213 777423203 2099513016 217520043 902303281 467111483 104423563 399743141) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-3114816652316892638) 599394213 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (26604239324292320242) 777423203 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3847755589695837203) 2099513016 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15490865120971710502) 217520043 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1400885478129281626) 902303281 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21536980850460203587) 467111483 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5320994949398359836) 104423563 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12799395908279233307) 399743141 2147483647).mpr (by norm_num)
theorem First08Slot0Cell9 : (word 315573845 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 599394213 777423203 2099513016 217520043 902303281 467111483 104423563 399743141) = (word 1060837991 866937304 532116801 152899903 621822010 398576526 1816009256 603131828) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (2721797096837452371) 1060837991 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12881827903907661153) 866937304 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3560514456895388463) 532116801 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6866134099460505618) 152899903 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1489241987402599637) 621822010 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8902261369465433203) 398576526 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4906172157858522877) 1816009256 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6792024190144664491) 603131828 2147483647).mpr (by norm_num)
theorem First08Slot0Cell8 : (word 57423413 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1060837991 866937304 532116801 152899903 621822010 398576526 1816009256 603131828) = (word 254192074 722102846 1140413667 338223723 227118605 460485015 1224321263 1942748333) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (2921614387037820973) 254192074 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16654597096879973015) 722102846 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3055584807349786752) 1140413667 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8418704756406379435) 338223723 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3832784845812529927) 227118605 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13263006562228837679) 460485015 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3883022696995561419) 1224321263 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5869651233914067783) 1942748333 2147483647).mpr (by norm_num)
theorem First08Slot0Cell7 : (word 290740876 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 254192074 722102846 1140413667 338223723 227118605 460485015 1224321263 1942748333) = (word 654285108 1104840819 982745146 720660326 323560087 1855140968 1670482910 315393540) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-6201012646005935743) 654285108 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18070610974012546703) 1104840819 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1142963851196842147) 982745146 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8122421259113013553) 720660326 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3925283414831533176) 323560087 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13751877341802544444) 1855140968 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1644990870617403112) 1670482910 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7812883534912333222) 315393540 2147483647).mpr (by norm_num)
theorem First08Slot0Cell6 : (word 288126175 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 654285108 1104840819 982745146 720660326 323560087 1855140968 1670482910 315393540) = (word 1981077593 897863066 1486676089 1933782090 28814310 1137002785 1835101473 737436121) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-306136069062782306) 1981077593 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19041955979538141552) 897863066 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-255386819763142043) 1486676089 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11601220633173920482) 1933782090 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1147412877831753736) 28814310 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14996027266193693293) 1137002785 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1743089192939817052) 1835101473 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9320892362378933607) 737436121 2147483647).mpr (by norm_num)
theorem First08Slot0Cell5 : (word 128890643 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1981077593 897863066 1486676089 1933782090 28814310 1137002785 1835101473 737436121) = (word 1932845945 1083905441 2103592610 1187742404 1276651931 1611621995 2020488054 576089071) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-2199437029744258015) 1932845945 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (25229496224516193106) 1083905441 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1757678338112567389) 2103592610 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13345681575956757859) 1187742404 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1856449100997807197) 1276651931 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19014188980188968482) 1611621995 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1983500910824821843) 2020488054 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12318132159451812878) 576089071 2147483647).mpr (by norm_num)
theorem First08Slot0Cell4 : (word 957984210 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1932845945 1083905441 2103592610 1187742404 1276651931 1611621995 2020488054 576089071) = (word 537582712 1221897119 1047255948 967983122 1216015824 755859906 1652004726 1400162113) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (3412241568752823606) 537582712 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (28883021195656197658) 1221897119 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5269836368689195784) 1047255948 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16165362073508016574) 967983122 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5622104707228989676) 1216015824 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21561263335256327221) 755859906 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6300541557503659297) 1652004726 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13720127102716832110) 1400162113 2147483647).mpr (by norm_num)
theorem First08Slot0Cell3 : (word 1255561643 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 537582712 1221897119 1047255948 967983122 1216015824 755859906 1652004726 1400162113) = (word 1224780697 1434879911 674197236 502000547 1152428237 1675959464 1970290778 687293629) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4233267512764016550) 1224780697 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22916769767134402116) 1434879911 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1079375891403506085) 674197236 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12288766518800874380) 502000547 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1240260197564465930) 1152428237 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17159602461818670489) 1675959464 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2861921962639299233) 1970290778 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10456939710847270452) 687293629 2147483647).mpr (by norm_num)
theorem First08Slot0Cell2 : (word 1718335123 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1224780697 1434879911 674197236 502000547 1152428237 1675959464 1970290778 687293629) = (word 247965164 737058292 396963301 1786309414 145639459 593479396 1800267237 387205043) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (195053644244956521) 247965164 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22066747261658133119) 737058292 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1815239086500684091) 396963301 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13887486029189113142) 1786309414 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2565824624201236565) 145639459 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18222182398678491695) 593479396 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3337466393437914596) 1800267237 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10123987223076734518) 387205043 2147483647).mpr (by norm_num)
theorem First08Slot0Cell1 : (word 1396577103 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 247965164 737058292 396963301 1786309414 145639459 593479396 1800267237 387205043) = (word 1995800822 1391456339 858899365 2131714401 1279558727 1483332113 301425234 1091299619) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-3795295942391057390) 1995800822 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17963412389539493766) 1391456339 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-692373944834367356) 858899365 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9016154933796257559) 2131714401 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-546283408604653565) 1279558727 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12453515392096292230) 1483332113 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-273231587568726097) 301425234 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8119051965015692196) 1091299619 2147483647).mpr (by norm_num)
theorem First08Slot0Cell0 : (word 519464551 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1995800822 1391456339 858899365 2131714401 1279558727 1483332113 301425234 1091299619) = (word 1381888369 623157880 1722929024 1430147927 57934256 2115044535 2050618721 1115961874) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-9800481117115872063) 1381888369 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19574960756876389443) 623157880 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (189970386571230562) 1722929024 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14419826523181894575) 1430147927 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3266119279655047667) 57934256 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16297686115005431388) 2115044535 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-511972754515313050) 2050618721 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12993692358848445785) 1115961874 2147483647).mpr (by norm_num)
def First08Slot0Tail29 : List WideExact := []
theorem First08Slot0Horner29 : horner PinnedGamma First08Slot0Tail29 = (word 0 0 0 0 0 0 0 0) := by rfl
def First08Slot0Tail28 : List WideExact := (word 863284573 291736793 1666736321 1152038034 0 0 0 0) :: First08Slot0Tail29
theorem First08Slot0Horner28 : horner PinnedGamma First08Slot0Tail28 = (word 863284573 291736793 1666736321 1152038034 0 0 0 0) := by
  rw [First08Slot0Tail28]
  exact horner_step _ _ _ _ _ First08Slot0Horner29 First08Slot0Cell28
def First08Slot0Tail27 : List WideExact := (word 1833096448 52724632 1867705354 479711935 0 0 0 0) :: First08Slot0Tail28
theorem First08Slot0Horner27 : horner PinnedGamma First08Slot0Tail27 = (word 1795316588 1589455210 82237321 2146761115 913939855 1880948812 1022901957 764571591) := by
  rw [First08Slot0Tail27]
  exact horner_step _ _ _ _ _ First08Slot0Horner28 First08Slot0Cell27
def First08Slot0Tail26 : List WideExact := (word 894294545 1680666715 264666759 1947349780 0 0 0 0) :: First08Slot0Tail27
theorem First08Slot0Horner26 : horner PinnedGamma First08Slot0Tail26 = (word 686710610 2103716896 1849922740 1577066080 1616766714 152202084 651448473 1415180007) := by
  rw [First08Slot0Tail26]
  exact horner_step _ _ _ _ _ First08Slot0Horner27 First08Slot0Cell26
def First08Slot0Tail25 : List WideExact := (word 1962660720 0 0 0 0 0 0 0) :: First08Slot0Tail26
theorem First08Slot0Horner25 : horner PinnedGamma First08Slot0Tail25 = (word 725924531 204052685 20337754 458264771 559303063 1912992487 824670785 1720519746) := by
  rw [First08Slot0Tail25]
  exact horner_step _ _ _ _ _ First08Slot0Horner26 First08Slot0Cell25
def First08Slot0Tail24 : List WideExact := (word 880649847 0 0 0 0 0 0 0) :: First08Slot0Tail25
theorem First08Slot0Horner24 : horner PinnedGamma First08Slot0Tail24 = (word 1773633119 831839054 402511176 1577325108 650325746 754915394 1351606175 400143218) := by
  rw [First08Slot0Tail24]
  exact horner_step _ _ _ _ _ First08Slot0Horner25 First08Slot0Cell24
def First08Slot0Tail23 : List WideExact := (word 1358652453 0 0 0 0 0 0 0) :: First08Slot0Tail24
theorem First08Slot0Horner23 : horner PinnedGamma First08Slot0Tail23 = (word 863096573 590024867 39589719 302697567 1997411285 1410846884 791724523 605800590) := by
  rw [First08Slot0Tail23]
  exact horner_step _ _ _ _ _ First08Slot0Horner24 First08Slot0Cell23
def First08Slot0Tail22 : List WideExact := (word 995851605 0 0 0 0 0 0 0) :: First08Slot0Tail23
theorem First08Slot0Horner22 : horner PinnedGamma First08Slot0Tail22 = (word 1487647229 1499999617 1622997468 1138049332 358122577 330385723 298201443 323144725) := by
  rw [First08Slot0Tail22]
  exact horner_step _ _ _ _ _ First08Slot0Horner23 First08Slot0Cell22
def First08Slot0Tail21 : List WideExact := (word 487007170 0 0 0 0 0 0 0) :: First08Slot0Tail22
theorem First08Slot0Horner21 : horner PinnedGamma First08Slot0Tail21 = (word 402689188 263224171 1672074570 32883966 2101720999 1563202167 1463813848 119220240) := by
  rw [First08Slot0Tail21]
  exact horner_step _ _ _ _ _ First08Slot0Horner22 First08Slot0Cell21
def First08Slot0Tail20 : List WideExact := (word 366924235 0 0 0 0 0 0 0) :: First08Slot0Tail21
theorem First08Slot0Horner20 : horner PinnedGamma First08Slot0Tail20 = (word 1714278370 1082541163 2069551919 609531615 1430977830 860595369 1515275655 1078999942) := by
  rw [First08Slot0Tail20]
  exact horner_step _ _ _ _ _ First08Slot0Horner21 First08Slot0Cell20
def First08Slot0Tail19 : List WideExact := (word 424727571 0 0 0 0 0 0 0) :: First08Slot0Tail20
theorem First08Slot0Horner19 : horner PinnedGamma First08Slot0Tail19 = (word 410751743 167190927 2130602956 1819868368 1956459625 25483953 1262423189 227498480) := by
  rw [First08Slot0Tail19]
  exact horner_step _ _ _ _ _ First08Slot0Horner20 First08Slot0Cell19
def First08Slot0Tail18 : List WideExact := (word 1689359138 0 0 0 0 0 0 0) :: First08Slot0Tail19
theorem First08Slot0Horner18 : horner PinnedGamma First08Slot0Tail18 = (word 211174185 627825297 698246162 1202041273 1350400880 1820875140 234302347 1348683828) := by
  rw [First08Slot0Tail18]
  exact horner_step _ _ _ _ _ First08Slot0Horner19 First08Slot0Cell18
def First08Slot0Tail17 : List WideExact := (word 742912649 0 0 0 0 0 0 0) :: First08Slot0Tail18
theorem First08Slot0Horner17 : horner PinnedGamma First08Slot0Tail17 = (word 196413495 2072327672 2045872378 2056152711 101455800 767894986 905168703 1546362834) := by
  rw [First08Slot0Tail17]
  exact horner_step _ _ _ _ _ First08Slot0Horner18 First08Slot0Cell17
def First08Slot0Tail16 : List WideExact := (word 129016005 0 0 0 0 0 0 0) :: First08Slot0Tail17
theorem First08Slot0Horner16 : horner PinnedGamma First08Slot0Tail16 = (word 302986551 301508256 1183639566 1141455643 1094626012 1756854107 1036713585 636856983) := by
  rw [First08Slot0Tail16]
  exact horner_step _ _ _ _ _ First08Slot0Horner17 First08Slot0Cell16
def First08Slot0Tail15 : List WideExact := (word 2008134935 0 0 0 0 0 0 0) :: First08Slot0Tail16
theorem First08Slot0Horner15 : horner PinnedGamma First08Slot0Tail15 = (word 646826504 854648311 972541347 2110410039 321066842 1215569326 2147241270 1879250092) := by
  rw [First08Slot0Tail15]
  exact horner_step _ _ _ _ _ First08Slot0Horner16 First08Slot0Cell15
def First08Slot0Tail14 : List WideExact := (word 1511929151 0 0 0 0 0 0 0) :: First08Slot0Tail15
theorem First08Slot0Horner14 : horner PinnedGamma First08Slot0Tail14 = (word 1545118723 1760794717 1303155356 451012817 1118353526 465557262 2142915983 1689576707) := by
  rw [First08Slot0Tail14]
  exact horner_step _ _ _ _ _ First08Slot0Horner15 First08Slot0Cell14
def First08Slot0Tail13 : List WideExact := (word 894099824 0 0 0 0 0 0 0) :: First08Slot0Tail14
theorem First08Slot0Horner13 : horner PinnedGamma First08Slot0Tail13 = (word 1401269065 1082411129 1036671262 908513320 447773942 1040543130 588122765 210725603) := by
  rw [First08Slot0Tail13]
  exact horner_step _ _ _ _ _ First08Slot0Horner14 First08Slot0Cell13
def First08Slot0Tail12 : List WideExact := (word 106969295 0 0 0 0 0 0 0) :: First08Slot0Tail13
theorem First08Slot0Horner12 : horner PinnedGamma First08Slot0Tail12 = (word 1870665072 964958858 238003955 334269181 1815356711 1960347798 108853430 269154651) := by
  rw [First08Slot0Tail12]
  exact horner_step _ _ _ _ _ First08Slot0Horner13 First08Slot0Cell12
def First08Slot0Tail11 : List WideExact := (word 1062896350 0 0 0 0 0 0 0) :: First08Slot0Tail12
theorem First08Slot0Horner11 : horner PinnedGamma First08Slot0Tail11 = (word 2039986908 959519567 1411493400 484784858 1782302685 1370829960 1570867886 1996298894) := by
  rw [First08Slot0Tail11]
  exact horner_step _ _ _ _ _ First08Slot0Horner12 First08Slot0Cell11
def First08Slot0Tail10 : List WideExact := (word 453980343 0 0 0 0 0 0 0) :: First08Slot0Tail11
theorem First08Slot0Horner10 : horner PinnedGamma First08Slot0Tail10 = (word 599394213 777423203 2099513016 217520043 902303281 467111483 104423563 399743141) := by
  rw [First08Slot0Tail10]
  exact horner_step _ _ _ _ _ First08Slot0Horner11 First08Slot0Cell10
def First08Slot0Tail9 : List WideExact := (word 315573845 0 0 0 0 0 0 0) :: First08Slot0Tail10
theorem First08Slot0Horner9 : horner PinnedGamma First08Slot0Tail9 = (word 1060837991 866937304 532116801 152899903 621822010 398576526 1816009256 603131828) := by
  rw [First08Slot0Tail9]
  exact horner_step _ _ _ _ _ First08Slot0Horner10 First08Slot0Cell9
def First08Slot0Tail8 : List WideExact := (word 57423413 0 0 0 0 0 0 0) :: First08Slot0Tail9
theorem First08Slot0Horner8 : horner PinnedGamma First08Slot0Tail8 = (word 254192074 722102846 1140413667 338223723 227118605 460485015 1224321263 1942748333) := by
  rw [First08Slot0Tail8]
  exact horner_step _ _ _ _ _ First08Slot0Horner9 First08Slot0Cell8
def First08Slot0Tail7 : List WideExact := (word 290740876 0 0 0 0 0 0 0) :: First08Slot0Tail8
theorem First08Slot0Horner7 : horner PinnedGamma First08Slot0Tail7 = (word 654285108 1104840819 982745146 720660326 323560087 1855140968 1670482910 315393540) := by
  rw [First08Slot0Tail7]
  exact horner_step _ _ _ _ _ First08Slot0Horner8 First08Slot0Cell7
def First08Slot0Tail6 : List WideExact := (word 288126175 0 0 0 0 0 0 0) :: First08Slot0Tail7
theorem First08Slot0Horner6 : horner PinnedGamma First08Slot0Tail6 = (word 1981077593 897863066 1486676089 1933782090 28814310 1137002785 1835101473 737436121) := by
  rw [First08Slot0Tail6]
  exact horner_step _ _ _ _ _ First08Slot0Horner7 First08Slot0Cell6
def First08Slot0Tail5 : List WideExact := (word 128890643 0 0 0 0 0 0 0) :: First08Slot0Tail6
theorem First08Slot0Horner5 : horner PinnedGamma First08Slot0Tail5 = (word 1932845945 1083905441 2103592610 1187742404 1276651931 1611621995 2020488054 576089071) := by
  rw [First08Slot0Tail5]
  exact horner_step _ _ _ _ _ First08Slot0Horner6 First08Slot0Cell5
def First08Slot0Tail4 : List WideExact := (word 957984210 0 0 0 0 0 0 0) :: First08Slot0Tail5
theorem First08Slot0Horner4 : horner PinnedGamma First08Slot0Tail4 = (word 537582712 1221897119 1047255948 967983122 1216015824 755859906 1652004726 1400162113) := by
  rw [First08Slot0Tail4]
  exact horner_step _ _ _ _ _ First08Slot0Horner5 First08Slot0Cell4
def First08Slot0Tail3 : List WideExact := (word 1255561643 0 0 0 0 0 0 0) :: First08Slot0Tail4
theorem First08Slot0Horner3 : horner PinnedGamma First08Slot0Tail3 = (word 1224780697 1434879911 674197236 502000547 1152428237 1675959464 1970290778 687293629) := by
  rw [First08Slot0Tail3]
  exact horner_step _ _ _ _ _ First08Slot0Horner4 First08Slot0Cell3
def First08Slot0Tail2 : List WideExact := (word 1718335123 0 0 0 0 0 0 0) :: First08Slot0Tail3
theorem First08Slot0Horner2 : horner PinnedGamma First08Slot0Tail2 = (word 247965164 737058292 396963301 1786309414 145639459 593479396 1800267237 387205043) := by
  rw [First08Slot0Tail2]
  exact horner_step _ _ _ _ _ First08Slot0Horner3 First08Slot0Cell2
def First08Slot0Tail1 : List WideExact := (word 1396577103 0 0 0 0 0 0 0) :: First08Slot0Tail2
theorem First08Slot0Horner1 : horner PinnedGamma First08Slot0Tail1 = (word 1995800822 1391456339 858899365 2131714401 1279558727 1483332113 301425234 1091299619) := by
  rw [First08Slot0Tail1]
  exact horner_step _ _ _ _ _ First08Slot0Horner2 First08Slot0Cell1
def First08Slot0Tail0 : List WideExact := (word 519464551 0 0 0 0 0 0 0) :: First08Slot0Tail1
theorem First08Slot0Horner0 : horner PinnedGamma First08Slot0Tail0 = (word 1381888369 623157880 1722929024 1430147927 57934256 2115044535 2050618721 1115961874) := by
  rw [First08Slot0Tail0]
  exact horner_step _ _ _ _ _ First08Slot0Horner1 First08Slot0Cell0
theorem First08Slot0Spine : List.ofFn First08Slot0 = First08Slot0Tail0 := by rfl
attribute [local irreducible] PinnedGamma word
theorem First08Slot0Actual : TwoFoldExtraction.batchedWord
    (LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
      (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2) PinnedGamma
    (AspisR1.childIndex (⟨236470,by omega⟩ : Fin 262144) 0) = (word 1381888369 623157880 1722929024 1430147927 57934256 2115044535 2050618721 1115961874) := by
  rw [first_batched_horner,First08Word0,First08Slot0Spine,First08Slot0Horner0]
#print axioms First08Slot0Actual
end AspisRefine.PinnedArithmetic
