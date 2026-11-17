import AspisPinnedFirst06Inputs
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft OraclePortStoredDecisionDraftC4
open AspisRefine.Pinned AspisRefine.PinnedCertificates
attribute [local irreducible] proofBytes words
theorem First06Slot2Cell28 : (word 398998710 387277005 1791103089 1411607353 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 0 0 0 0 0 0 0 0) = (word 398998710 387277005 1791103089 1411607353 0 0 0 0) := by
  exact horner_zero_cell _ _
theorem First06Slot2Cell27 : (word 1606926843 1657025782 2112900239 1556604818 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 398998710 387277005 1791103089 1411607353 0 0 0 0) = (word 410748499 1020878889 1843774050 1336118269 958961357 943509670 2011149095 2030132430) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-437647939110620342) 410748499 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10427373328127651472) 1020878889 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1562331446373825034) 1843774050 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4488116220122468388) 1336118269 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-279064781709150545) 958961357 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5765267711453568965) 943509670 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1586330486829491407) 2011149095 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6151219082806317689) 2030132430 2147483647).mpr (by norm_num)
theorem First06Slot2Cell26 : (word 249794280 796374542 1290820251 832074749 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 410748499 1020878889 1843774050 1336118269 958961357 943509670 2011149095 2030132430) = (word 442765935 1298592194 1709017768 2085743037 1132616035 1875250405 239382052 215711442) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-6538724558745075424) 442765935 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (29389956176853778145) 1298592194 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (354636756844655144) 1709017768 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14242207863631310987) 2085743037 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2832841204140153466) 1132616035 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20995265854813353668) 1875250405 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3280384850610627803) 239382052 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13502106504330297895) 215711442 2147483647).mpr (by norm_num)
theorem First06Slot2Cell25 : (word 497679290 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 442765935 1298592194 1709017768 2085743037 1132616035 1875250405 239382052 215711442) = (word 895814306 591668327 1884407832 601267726 1334711178 1295557845 905703262 1102491790) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-6113465245771771100) 895814306 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18563053899599164940) 591668327 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-604967347876506293) 1884407832 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13103430778445177935) 601267726 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3021605347221839961) 1334711178 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13152965871744267079) 1295557845 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (277147666940079795) 905703262 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12704049136146251209) 1102491790 2147483647).mpr (by norm_num)
theorem First06Slot2Cell24 : (word 615790418 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 895814306 591668327 1884407832 601267726 1334711178 1295557845 905703262 1102491790) = (word 1702604566 2016860033 563268922 2011783833 743212227 199326673 296760040 705158403) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-1061728010149578985) 1702604566 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20512750417190255576) 2016860033 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2846657840742929607) 563268922 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11568253793595555718) 2011783833 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (888499833313384699) 743212227 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14977512153025338344) 199326673 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4622181449911869395) 296760040 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10653521137005628146) 705158403 2147483647).mpr (by norm_num)
theorem First06Slot2Cell23 : (word 2129897722 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1702604566 2016860033 563268922 2011783833 743212227 199326673 296760040 705158403) = (word 877095405 771634531 1482807713 503973682 592171926 1193896507 1966060614 116923749) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-7488888816868840618) 877095405 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15700826702226989050) 771634531 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (361614631067217011) 1482807713 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10890882938099050119) 503973682 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3256493512238130488) 592171926 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13354500812412287681) 1193896507 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-808037494559004693) 1966060614 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9478399113908455894) 116923749 2147483647).mpr (by norm_num)
theorem First06Slot2Cell22 : (word 762900116 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 877095405 771634531 1482807713 503973682 592171926 1193896507 1966060614 116923749) = (word 189935429 261161171 878290845 833644694 1055865960 736739307 293688899 858189842) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (5349482803972526779) 189935429 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20788245680849396274) 261161171 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3496279641504552958) 878290845 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10733730424443677357) 833644694 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5309492888350033178) 1055865960 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15129835019775364692) 736739307 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5042591336332235277) 293688899 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8654658137513518239) 858189842 2147483647).mpr (by norm_num)
theorem First06Slot2Cell21 : (word 260537976 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 189935429 261161171 878290845 833644694 1055865960 736739307 293688899 858189842) = (word 593170443 10123409 1083800734 210452616 620733812 1828056684 1158900688 72059018) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4600452747772608807) 593170443 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11706764244852467826) 10123409 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (481896306428176472) 1083800734 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7012155492796130301) 210452616 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1945133617453947163) 620733812 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8080611248261938223) 1828056684 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1247839333238504778) 1158900688 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6966338080792951138) 72059018 2147483647).mpr (by norm_num)
theorem First06Slot2Cell20 : (word 700535541 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 593170443 10123409 1083800734 210452616 620733812 1828056684 1158900688 72059018) = (word 586495894 518248233 217796575 815623318 441375257 1612597541 162373009 86156127) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (2861152434112922016) 586495894 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13814536485173831595) 518248233 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1753786801653147715) 217796575 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8459833292824162679) 815623318 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3731762016213997192) 441375257 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10174110867012641096) 1612597541 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3209140761989434502) 162373009 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7056842183529513526) 86156127 2147483647).mpr (by norm_num)
theorem First06Slot2Cell19 : (word 1439027477 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 586495894 518248233 217796575 815623318 441375257 1612597541 162373009 86156127) = (word 1471196224 914798282 1126319058 308837923 1552163547 2113549046 1817282040 1216453918) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4165244967271496521) 1471196224 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7312883599425768706) 914798282 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1499199759951415219) 1126319058 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7046044466323871209) 308837923 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1406718822944114306) 1552163547 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6530861195593098150) 2113549046 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1230280833949552186) 1817282040 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5960779173467241206) 1216453918 2147483647).mpr (by norm_num)
theorem First06Slot2Cell18 : (word 816649860 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1471196224 914798282 1126319058 308837923 1552163547 2113549046 1817282040 1216453918) = (word 1677668940 1840821557 2098080131 1175092327 558527213 1813152367 716611830 1949206866) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-713022890487216286) 1677668940 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (24317592538244829707) 1840821557 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2603715282887878401) 2098080131 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15187245564564774308) 1175092327 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2634305496557589796) 558527213 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19752265789023336513) 1813152367 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4569846356878813916) 716611830 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11846846207108161945) 1949206866 2147483647).mpr (by norm_num)
theorem First06Slot2Cell17 : (word 617844194 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1677668940 1840821557 2098080131 1175092327 558527213 1813152367 716611830 1949206866) = (word 370977105 814018936 178994081 800271462 1354369766 984702848 1069595156 75456247) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-9025705933533075257) 370977105 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (25438010772484063592) 814018936 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1181468884478848253) 178994081 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15704425461793719522) 800271462 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-5077756323569226790) 1354369766 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21082952818877660086) 984702848 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1439217951873857504) 1069595156 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14574985073623687052) 75456247 2147483647).mpr (by norm_num)
theorem First06Slot2Cell16 : (word 140339990 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 370977105 814018936 178994081 800271462 1354369766 984702848 1069595156 75456247) = (word 662521748 864325551 2043542312 1449049682 20150667 1210068858 1850706435 768625502) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-449028152636485368) 662521748 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12884216631569986086) 864325551 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1622519483996653929) 2043542312 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8886246000117295873) 1449049682 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1660001126824572181) 20150667 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9758910277298091286) 1210068858 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1756710127677562088) 1850706435 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6556697902865196891) 768625502 2147483647).mpr (by norm_num)
theorem First06Slot2Cell15 : (word 352384471 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 662521748 864325551 2043542312 1449049682 20150667 1210068858 1850706435 768625502) = (word 839617204 2126056927 1744767421 2128637385 2137970224 575789821 350304228 1215015975) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-1243637485279371747) 839617204 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (25053970848659399261) 2126056927 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (644899393309819028) 1744767421 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12087997215560043247) 2128637385 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (413359525802130840) 2137970224 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17528052393312357736) 575789821 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2847077622043345885) 350304228 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11743248616682872665) 1215015975 2147483647).mpr (by norm_num)
theorem First06Slot2Cell14 : (word 464405267 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 839617204 2126056927 1744767421 2128637385 2137970224 575789821 350304228 1215015975) = (word 1469924607 173686064 1596588659 95700024 139577737 1803989284 1315060474 1401485357) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-8089395771635146190) 1469924607 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (23710886057922675374) 173686064 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1872770247617883447) 1596588659 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15008489258784819528) 95700024 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4230111417262765726) 139577737 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17387540905282291832) 1803989284 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2331356869675512201) 1315060474 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13894421335832210173) 1401485357 2147483647).mpr (by norm_num)
theorem First06Slot2Cell13 : (word 1151269383 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1469924607 173686064 1596588659 95700024 139577737 1803989284 1315060474 1401485357) = (word 1751587062 1534584562 2082303195 1191279770 645589896 598866959 993169032 108620270) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-1381483156145758160) 1751587062 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19674483563830725071) 1534584562 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (889126717341289672) 2082303195 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10609242741257422968) 1191279770 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1095762795771793054) 645589896 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15838399538182710046) 598866959 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3313089519774704589) 993169032 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9627773991871575821) 108620270 2147483647).mpr (by norm_num)
theorem First06Slot2Cell12 : (word 629560428 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1751587062 1534584562 2082303195 1191279770 645589896 598866959 993169032 108620270) = (word 1329491478 1134588739 362542071 689063185 2144815366 477649825 1440801654 1098363413) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (3534540421791482499) 1329491478 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20732161650905421028) 1134588739 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4539311288695534804) 362542071 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11516061807130163881) 689063185 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3708159106757638887) 2144815366 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15562318366093307754) 477649825 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4788689692297474983) 1440801654 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10176305135224140510) 1098363413 2147483647).mpr (by norm_num)
theorem First06Slot2Cell11 : (word 1145142386 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1329491478 1134588739 362542071 689063185 2144815366 477649825 1440801654 1098363413) = (word 737109001 1286980754 1472927751 779219101 681307612 656247102 133504262 345360369) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-1300634095817526355) 737109001 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19818073590908445362) 1286980754 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4368485036623340553) 1472927751 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12124925216302901790) 779219101 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2351131897043231194) 681307612 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15784416435771704062) 656247102 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4255976741372466285) 133504262 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8903685604189227563) 345360369 2147483647).mpr (by norm_num)
theorem First06Slot2Cell10 : (word 1403893473 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 737109001 1286980754 1472927751 779219101 681307612 656247102 133504262 345360369) = (word 1103097302 1759124618 1555345601 1312558793 884158973 28409226 1289918770 322209090) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-1132426056478864170) 1103097302 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12703549174692575026) 1759124618 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1342694468006987199) 1555345601 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8100689257773216476) 1312558793 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-783568070534576126) 884158973 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9750820819034815945) 28409226 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2167992157920958063) 1289918770 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7458253080500531694) 322209090 2147483647).mpr (by norm_num)
theorem First06Slot2Cell9 : (word 1119794229 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1103097302 1759124618 1555345601 1312558793 884158973 28409226 1289918770 322209090) = (word 137330072 644536505 723372337 1265467910 727381715 1819689294 32277471 1502413229) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1599596713361386527) 137330072 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20834877876310516384) 644536505 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3769260929263309696) 723372337 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10909510291471517286) 1265467910 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2079103185676799017) 727381715 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15224687288339683442) 1819689294 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4083124251368369183) 32277471 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9307103785110867586) 1502413229 2147483647).mpr (by norm_num)
theorem First06Slot2Cell8 : (word 1872973501 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 137330072 644536505 723372337 1265467910 727381715 1819689294 32277471 1502413229) = (word 743457265 416644152 265379584 1489075473 2124724558 309218357 1684973210 1041057420) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-12959866783719381426) 743457265 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13518911770954815219) 416644152 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4217917014999336612) 265379584 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9988418720437207360) 1489075473 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-7748237192296447318) 2124724558 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10800013342055044703) 309218357 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2397156935998146132) 1684973210 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10007427523677927915) 1041057420 2147483647).mpr (by norm_num)
theorem First06Slot2Cell7 : (word 2075683816 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 743457265 416644152 265379584 1489075473 2124724558 309218357 1684973210 1041057420) = (word 1660472396 234069048 2044425377 2085987963 1582417392 1062115389 2038473642 459100542) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-3326134930520774529) 1660472396 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20792876905400718705) 234069048 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3803903183295027468) 2044425377 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11397764435574237630) 2085987963 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1759894989539178394) 1582417392 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14509236592139846813) 1062115389 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3211243375841731070) 2038473642 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9439679988390189981) 459100542 2147483647).mpr (by norm_num)
theorem First06Slot2Cell6 : (word 949599329 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1660472396 234069048 2044425377 2085987963 1582417392 1062115389 2038473642 459100542) = (word 382095107 1491900234 169300800 693605640 730723342 1198599000 270686673 413647952) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (2367840354604796543) 382095107 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (29134547702719655352) 1491900234 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6439598034914065064) 169300800 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14974708624355877046) 693605640 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6207052232547250640) 730723342 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19494433741346759405) 1198599000 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6090266502938257300) 270686673 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13957798673246037099) 413647952 2147483647).mpr (by norm_num)
theorem First06Slot2Cell5 : (word 1473507621 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 382095107 1491900234 169300800 693605640 730723342 1198599000 270686673 413647952) = (word 1887079959 385172118 918682087 1237557232 1116737344 507908640 1431172046 2130007875) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-5426049463018523501) 1887079959 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9471002338682846639) 385172118 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1871751858965081420) 918682087 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8356149144931638575) 1237557232 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3318720683643699965) 1116737344 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8832515419309819434) 507908640 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1006181157605520212) 1431172046 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6385122823496290433) 2130007875 2147483647).mpr (by norm_num)
theorem First06Slot2Cell4 : (word 2044906536 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1887079959 385172118 918682087 1237557232 1116737344 507908640 1431172046 2130007875) = (word 1482093203 2101335357 1160216838 1467283938 1852169887 157824528 1224062843 116761510) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-6919602149963485806) 1482093203 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (23411281470124502094) 2101335357 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2417013901935875673) 1160216838 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12125682733257511289) 1467283938 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-714944359895803177) 1852169887 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18146024585793958812) 157824528 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2672262944993715584) 1224062843 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11126843948308408423) 116761510 2147483647).mpr (by norm_num)
theorem First06Slot2Cell3 : (word 1977881264 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1482093203 2101335357 1160216838 1467283938 1852169887 157824528 1224062843 116761510) = (word 504134440 694768042 1221182423 631681745 204098404 406322108 1809890389 543879104) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (2020159090817917741) 504134440 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21477090441613371831) 694768042 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5450507702843315221) 1221182423 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13151909897536586257) 631681745 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3452912028917948671) 204098404 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16325161916724591407) 406322108 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4709014768007851102) 1809890389 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10184685532835767470) 543879104 2147483647).mpr (by norm_num)
theorem First06Slot2Cell2 : (word 1051046463 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 504134440 694768042 1221182423 631681745 204098404 406322108 1809890389 543879104) = (word 1685590695 1900930911 1801087659 61455361 1265894913 1731706835 1190424532 1175903857) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (2126877976156942887) 1685590695 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18604579779305564642) 1900930911 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2062705600769950474) 1801087659 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8175295874960769902) 61455361 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2482691081612521788) 1265894913 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13139972969050841145) 1731706835 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3569812488367072445) 1190424532 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7093761001923979864) 1175903857 2147483647).mpr (by norm_num)
theorem First06Slot2Cell1 : (word 1244525096 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1685590695 1900930911 1801087659 61455361 1265894913 1731706835 1190424532 1175903857) = (word 1135403454 331679731 174253176 478893249 1014251042 1346604334 859627886 715148972) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (141556266957738085) 1135403454 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (23420921838126325577) 331679731 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2640562035160027675) 174253176 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14944885492238092389) 478893249 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1210626327709366700) 1014251042 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19916602144294671593) 1346604334 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5099847290343934271) 859627886 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11727424414778651116) 715148972 2147483647).mpr (by norm_num)
theorem First06Slot2Cell0 : (word 1525095911 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1135403454 331679731 174253176 478893249 1014251042 1346604334 859627886 715148972) = (word 653354561 1454963164 800927505 390598566 1296808443 1733885484 1105065835 1028394592) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-2650800957188441828) 653354561 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12447523453131292823) 1454963164 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1068411802101328210) 800927505 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8860812368827397078) 390598566 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1003928662588678754) 1296808443 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10623698390530855774) 1733885484 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1296291153433543564) 1105065835 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6868502029621815798) 1028394592 2147483647).mpr (by norm_num)
def First06Slot2Tail29 : List WideExact := []
theorem First06Slot2Horner29 : horner PinnedGamma First06Slot2Tail29 = (word 0 0 0 0 0 0 0 0) := by rfl
def First06Slot2Tail28 : List WideExact := (word 398998710 387277005 1791103089 1411607353 0 0 0 0) :: First06Slot2Tail29
theorem First06Slot2Horner28 : horner PinnedGamma First06Slot2Tail28 = (word 398998710 387277005 1791103089 1411607353 0 0 0 0) := by
  rw [First06Slot2Tail28]
  exact horner_step _ _ _ _ _ First06Slot2Horner29 First06Slot2Cell28
def First06Slot2Tail27 : List WideExact := (word 1606926843 1657025782 2112900239 1556604818 0 0 0 0) :: First06Slot2Tail28
theorem First06Slot2Horner27 : horner PinnedGamma First06Slot2Tail27 = (word 410748499 1020878889 1843774050 1336118269 958961357 943509670 2011149095 2030132430) := by
  rw [First06Slot2Tail27]
  exact horner_step _ _ _ _ _ First06Slot2Horner28 First06Slot2Cell27
def First06Slot2Tail26 : List WideExact := (word 249794280 796374542 1290820251 832074749 0 0 0 0) :: First06Slot2Tail27
theorem First06Slot2Horner26 : horner PinnedGamma First06Slot2Tail26 = (word 442765935 1298592194 1709017768 2085743037 1132616035 1875250405 239382052 215711442) := by
  rw [First06Slot2Tail26]
  exact horner_step _ _ _ _ _ First06Slot2Horner27 First06Slot2Cell26
def First06Slot2Tail25 : List WideExact := (word 497679290 0 0 0 0 0 0 0) :: First06Slot2Tail26
theorem First06Slot2Horner25 : horner PinnedGamma First06Slot2Tail25 = (word 895814306 591668327 1884407832 601267726 1334711178 1295557845 905703262 1102491790) := by
  rw [First06Slot2Tail25]
  exact horner_step _ _ _ _ _ First06Slot2Horner26 First06Slot2Cell25
def First06Slot2Tail24 : List WideExact := (word 615790418 0 0 0 0 0 0 0) :: First06Slot2Tail25
theorem First06Slot2Horner24 : horner PinnedGamma First06Slot2Tail24 = (word 1702604566 2016860033 563268922 2011783833 743212227 199326673 296760040 705158403) := by
  rw [First06Slot2Tail24]
  exact horner_step _ _ _ _ _ First06Slot2Horner25 First06Slot2Cell24
def First06Slot2Tail23 : List WideExact := (word 2129897722 0 0 0 0 0 0 0) :: First06Slot2Tail24
theorem First06Slot2Horner23 : horner PinnedGamma First06Slot2Tail23 = (word 877095405 771634531 1482807713 503973682 592171926 1193896507 1966060614 116923749) := by
  rw [First06Slot2Tail23]
  exact horner_step _ _ _ _ _ First06Slot2Horner24 First06Slot2Cell23
def First06Slot2Tail22 : List WideExact := (word 762900116 0 0 0 0 0 0 0) :: First06Slot2Tail23
theorem First06Slot2Horner22 : horner PinnedGamma First06Slot2Tail22 = (word 189935429 261161171 878290845 833644694 1055865960 736739307 293688899 858189842) := by
  rw [First06Slot2Tail22]
  exact horner_step _ _ _ _ _ First06Slot2Horner23 First06Slot2Cell22
def First06Slot2Tail21 : List WideExact := (word 260537976 0 0 0 0 0 0 0) :: First06Slot2Tail22
theorem First06Slot2Horner21 : horner PinnedGamma First06Slot2Tail21 = (word 593170443 10123409 1083800734 210452616 620733812 1828056684 1158900688 72059018) := by
  rw [First06Slot2Tail21]
  exact horner_step _ _ _ _ _ First06Slot2Horner22 First06Slot2Cell21
def First06Slot2Tail20 : List WideExact := (word 700535541 0 0 0 0 0 0 0) :: First06Slot2Tail21
theorem First06Slot2Horner20 : horner PinnedGamma First06Slot2Tail20 = (word 586495894 518248233 217796575 815623318 441375257 1612597541 162373009 86156127) := by
  rw [First06Slot2Tail20]
  exact horner_step _ _ _ _ _ First06Slot2Horner21 First06Slot2Cell20
def First06Slot2Tail19 : List WideExact := (word 1439027477 0 0 0 0 0 0 0) :: First06Slot2Tail20
theorem First06Slot2Horner19 : horner PinnedGamma First06Slot2Tail19 = (word 1471196224 914798282 1126319058 308837923 1552163547 2113549046 1817282040 1216453918) := by
  rw [First06Slot2Tail19]
  exact horner_step _ _ _ _ _ First06Slot2Horner20 First06Slot2Cell19
def First06Slot2Tail18 : List WideExact := (word 816649860 0 0 0 0 0 0 0) :: First06Slot2Tail19
theorem First06Slot2Horner18 : horner PinnedGamma First06Slot2Tail18 = (word 1677668940 1840821557 2098080131 1175092327 558527213 1813152367 716611830 1949206866) := by
  rw [First06Slot2Tail18]
  exact horner_step _ _ _ _ _ First06Slot2Horner19 First06Slot2Cell18
def First06Slot2Tail17 : List WideExact := (word 617844194 0 0 0 0 0 0 0) :: First06Slot2Tail18
theorem First06Slot2Horner17 : horner PinnedGamma First06Slot2Tail17 = (word 370977105 814018936 178994081 800271462 1354369766 984702848 1069595156 75456247) := by
  rw [First06Slot2Tail17]
  exact horner_step _ _ _ _ _ First06Slot2Horner18 First06Slot2Cell17
def First06Slot2Tail16 : List WideExact := (word 140339990 0 0 0 0 0 0 0) :: First06Slot2Tail17
theorem First06Slot2Horner16 : horner PinnedGamma First06Slot2Tail16 = (word 662521748 864325551 2043542312 1449049682 20150667 1210068858 1850706435 768625502) := by
  rw [First06Slot2Tail16]
  exact horner_step _ _ _ _ _ First06Slot2Horner17 First06Slot2Cell16
def First06Slot2Tail15 : List WideExact := (word 352384471 0 0 0 0 0 0 0) :: First06Slot2Tail16
theorem First06Slot2Horner15 : horner PinnedGamma First06Slot2Tail15 = (word 839617204 2126056927 1744767421 2128637385 2137970224 575789821 350304228 1215015975) := by
  rw [First06Slot2Tail15]
  exact horner_step _ _ _ _ _ First06Slot2Horner16 First06Slot2Cell15
def First06Slot2Tail14 : List WideExact := (word 464405267 0 0 0 0 0 0 0) :: First06Slot2Tail15
theorem First06Slot2Horner14 : horner PinnedGamma First06Slot2Tail14 = (word 1469924607 173686064 1596588659 95700024 139577737 1803989284 1315060474 1401485357) := by
  rw [First06Slot2Tail14]
  exact horner_step _ _ _ _ _ First06Slot2Horner15 First06Slot2Cell14
def First06Slot2Tail13 : List WideExact := (word 1151269383 0 0 0 0 0 0 0) :: First06Slot2Tail14
theorem First06Slot2Horner13 : horner PinnedGamma First06Slot2Tail13 = (word 1751587062 1534584562 2082303195 1191279770 645589896 598866959 993169032 108620270) := by
  rw [First06Slot2Tail13]
  exact horner_step _ _ _ _ _ First06Slot2Horner14 First06Slot2Cell13
def First06Slot2Tail12 : List WideExact := (word 629560428 0 0 0 0 0 0 0) :: First06Slot2Tail13
theorem First06Slot2Horner12 : horner PinnedGamma First06Slot2Tail12 = (word 1329491478 1134588739 362542071 689063185 2144815366 477649825 1440801654 1098363413) := by
  rw [First06Slot2Tail12]
  exact horner_step _ _ _ _ _ First06Slot2Horner13 First06Slot2Cell12
def First06Slot2Tail11 : List WideExact := (word 1145142386 0 0 0 0 0 0 0) :: First06Slot2Tail12
theorem First06Slot2Horner11 : horner PinnedGamma First06Slot2Tail11 = (word 737109001 1286980754 1472927751 779219101 681307612 656247102 133504262 345360369) := by
  rw [First06Slot2Tail11]
  exact horner_step _ _ _ _ _ First06Slot2Horner12 First06Slot2Cell11
def First06Slot2Tail10 : List WideExact := (word 1403893473 0 0 0 0 0 0 0) :: First06Slot2Tail11
theorem First06Slot2Horner10 : horner PinnedGamma First06Slot2Tail10 = (word 1103097302 1759124618 1555345601 1312558793 884158973 28409226 1289918770 322209090) := by
  rw [First06Slot2Tail10]
  exact horner_step _ _ _ _ _ First06Slot2Horner11 First06Slot2Cell10
def First06Slot2Tail9 : List WideExact := (word 1119794229 0 0 0 0 0 0 0) :: First06Slot2Tail10
theorem First06Slot2Horner9 : horner PinnedGamma First06Slot2Tail9 = (word 137330072 644536505 723372337 1265467910 727381715 1819689294 32277471 1502413229) := by
  rw [First06Slot2Tail9]
  exact horner_step _ _ _ _ _ First06Slot2Horner10 First06Slot2Cell9
def First06Slot2Tail8 : List WideExact := (word 1872973501 0 0 0 0 0 0 0) :: First06Slot2Tail9
theorem First06Slot2Horner8 : horner PinnedGamma First06Slot2Tail8 = (word 743457265 416644152 265379584 1489075473 2124724558 309218357 1684973210 1041057420) := by
  rw [First06Slot2Tail8]
  exact horner_step _ _ _ _ _ First06Slot2Horner9 First06Slot2Cell8
def First06Slot2Tail7 : List WideExact := (word 2075683816 0 0 0 0 0 0 0) :: First06Slot2Tail8
theorem First06Slot2Horner7 : horner PinnedGamma First06Slot2Tail7 = (word 1660472396 234069048 2044425377 2085987963 1582417392 1062115389 2038473642 459100542) := by
  rw [First06Slot2Tail7]
  exact horner_step _ _ _ _ _ First06Slot2Horner8 First06Slot2Cell7
def First06Slot2Tail6 : List WideExact := (word 949599329 0 0 0 0 0 0 0) :: First06Slot2Tail7
theorem First06Slot2Horner6 : horner PinnedGamma First06Slot2Tail6 = (word 382095107 1491900234 169300800 693605640 730723342 1198599000 270686673 413647952) := by
  rw [First06Slot2Tail6]
  exact horner_step _ _ _ _ _ First06Slot2Horner7 First06Slot2Cell6
def First06Slot2Tail5 : List WideExact := (word 1473507621 0 0 0 0 0 0 0) :: First06Slot2Tail6
theorem First06Slot2Horner5 : horner PinnedGamma First06Slot2Tail5 = (word 1887079959 385172118 918682087 1237557232 1116737344 507908640 1431172046 2130007875) := by
  rw [First06Slot2Tail5]
  exact horner_step _ _ _ _ _ First06Slot2Horner6 First06Slot2Cell5
def First06Slot2Tail4 : List WideExact := (word 2044906536 0 0 0 0 0 0 0) :: First06Slot2Tail5
theorem First06Slot2Horner4 : horner PinnedGamma First06Slot2Tail4 = (word 1482093203 2101335357 1160216838 1467283938 1852169887 157824528 1224062843 116761510) := by
  rw [First06Slot2Tail4]
  exact horner_step _ _ _ _ _ First06Slot2Horner5 First06Slot2Cell4
def First06Slot2Tail3 : List WideExact := (word 1977881264 0 0 0 0 0 0 0) :: First06Slot2Tail4
theorem First06Slot2Horner3 : horner PinnedGamma First06Slot2Tail3 = (word 504134440 694768042 1221182423 631681745 204098404 406322108 1809890389 543879104) := by
  rw [First06Slot2Tail3]
  exact horner_step _ _ _ _ _ First06Slot2Horner4 First06Slot2Cell3
def First06Slot2Tail2 : List WideExact := (word 1051046463 0 0 0 0 0 0 0) :: First06Slot2Tail3
theorem First06Slot2Horner2 : horner PinnedGamma First06Slot2Tail2 = (word 1685590695 1900930911 1801087659 61455361 1265894913 1731706835 1190424532 1175903857) := by
  rw [First06Slot2Tail2]
  exact horner_step _ _ _ _ _ First06Slot2Horner3 First06Slot2Cell2
def First06Slot2Tail1 : List WideExact := (word 1244525096 0 0 0 0 0 0 0) :: First06Slot2Tail2
theorem First06Slot2Horner1 : horner PinnedGamma First06Slot2Tail1 = (word 1135403454 331679731 174253176 478893249 1014251042 1346604334 859627886 715148972) := by
  rw [First06Slot2Tail1]
  exact horner_step _ _ _ _ _ First06Slot2Horner2 First06Slot2Cell1
def First06Slot2Tail0 : List WideExact := (word 1525095911 0 0 0 0 0 0 0) :: First06Slot2Tail1
theorem First06Slot2Horner0 : horner PinnedGamma First06Slot2Tail0 = (word 653354561 1454963164 800927505 390598566 1296808443 1733885484 1105065835 1028394592) := by
  rw [First06Slot2Tail0]
  exact horner_step _ _ _ _ _ First06Slot2Horner1 First06Slot2Cell0
theorem First06Slot2Spine : List.ofFn First06Slot2 = First06Slot2Tail0 := by rfl
attribute [local irreducible] PinnedGamma word
theorem First06Slot2Actual : TwoFoldExtraction.batchedWord
    (LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
      (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2) PinnedGamma
    (AspisR1.childIndex (⟨190760,by omega⟩ : Fin 262144) 2) = (word 653354561 1454963164 800927505 390598566 1296808443 1733885484 1105065835 1028394592) := by
  rw [first_batched_horner,First06Word2,First06Slot2Spine,First06Slot2Horner0]
#print axioms First06Slot2Actual
end AspisRefine.PinnedArithmetic
