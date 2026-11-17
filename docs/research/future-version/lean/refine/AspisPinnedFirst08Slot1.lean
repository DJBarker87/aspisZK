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
theorem First08Slot1Cell28 : (word 1923167887 119551639 792472640 1674301555 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 0 0 0 0 0 0 0 0) = (word 1923167887 119551639 792472640 1674301555 0 0 0 0) := by
  exact horner_zero_cell _ _
theorem First08Slot1Cell27 : (word 1821211050 1869805116 959205297 343897367 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1923167887 119551639 792472640 1674301555 0 0 0 0) = (word 2025594891 492361096 2092478514 1681372626 738670988 431005093 591058700 1442536426) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-1375658959030270690) 2025594891 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8525996516340661301) 492361096 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2701063465379854944) 2092478514 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4946696574302114091) 1681372626 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1825437312735819371) 738670988 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6230894214171816727) 431005093 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (363290786259108085) 591058700 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5622536890686952675) 1442536426 2147483647).mpr (by norm_num)
theorem First08Slot1Cell26 : (word 1343050889 897593945 1344964697 345775777 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 2025594891 492361096 2092478514 1681372626 738670988 431005093 591058700 1442536426) = (word 678730739 881502737 1053074446 1023977502 581315737 902977497 1415942461 153810577) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4417401078408011339) 678730739 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22013442478551318386) 881502737 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3404011787015270063) 1053074446 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11236362254400716860) 1023977502 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-196491068037246011) 581315737 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15975214982902816016) 902977497 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3319228289033504807) 1415942461 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11866062206813701412) 153810577 2147483647).mpr (by norm_num)
theorem First08Slot1Cell25 : (word 1677246154 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 678730739 881502737 1053074446 1023977502 581315737 902977497 1415942461 153810577) = (word 515059524 113371102 228658669 1413692613 972742580 1459824379 683394879 1602305986) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (1037207816452530493) 515059524 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17447568657130289497) 113371102 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1845816839694040231) 228658669 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9608374594424774961) 1413692613 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2254124172599516088) 972742580 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12638825329385203104) 1459824379 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2612162144258179068) 683394879 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8132550096396484942) 1602305986 2147483647).mpr (by norm_num)
theorem First08Slot1Cell24 : (word 945715193 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 515059524 113371102 228658669 1413692613 972742580 1459824379 683394879 1602305986) = (word 2065807436 1723251780 262478711 158818243 188664493 718965080 225324011 157898634) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-11693955411207764662) 2065807436 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15402136784720099495) 1723251780 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2364389562487858425) 262478711 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10050658982097397137) 158818243 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-5044594837160801476) 188664493 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11850558236588458362) 718965080 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1582600726404974113) 225324011 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9652798369751242133) 157898634 2147483647).mpr (by norm_num)
theorem First08Slot1Cell23 : (word 1273532538 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 2065807436 1723251780 262478711 158818243 188664493 718965080 225324011 157898634) = (word 1968964957 2042470980 889993557 2079165352 774374175 1060537378 80833370 1096232831) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (217632351307540077) 1968964957 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8041336250768851157) 2042470980 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1274465939759077707) 889993557 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7453439229227281581) 2079165352 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1181131704729833745) 774374175 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9654876451924377131) 1060537378 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (851435089537506290) 80833370 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4687607739767831216) 1096232831 2147483647).mpr (by norm_num)
theorem First08Slot1Cell22 : (word 797621439 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1968964957 2042470980 889993557 2079165352 774374175 1060537378 80833370 1096232831) = (word 1766031135 921253179 1911355593 249524038 899372961 239890968 1382366562 557159370) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-10547547085752478844) 1766031135 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18055160696572187451) 921253179 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-967652334823240158) 1911355593 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13407065511724876074) 249524038 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-5093541567927737914) 899372961 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15816928856734591000) 239890968 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1430212633514507517) 1382366562 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12060502721010502945) 557159370 2147483647).mpr (by norm_num)
theorem First08Slot1Cell21 : (word 263468915 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1766031135 921253179 1911355593 249524038 899372961 239890968 1382366562 557159370) = (word 55866101 945655188 1088557359 1513456134 1087315712 1147468806 171988603 416432356) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (6453252350008579407) 55866101 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20279207553713380841) 945655188 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6438048368683973483) 1088557359 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9824019658201212508) 1513456134 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6083130125685612994) 1087315712 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15229475671541615909) 1147468806 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7091013527521961986) 171988603 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8134495627347963785) 416432356 2147483647).mpr (by norm_num)
theorem First08Slot1Cell20 : (word 677769254 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 55866101 945655188 1088557359 1513456134 1087315712 1147468806 171988603 416432356) = (word 1033223822 662504743 588471262 1089264070 912086027 821765647 2005076107 2036064463) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-5896199707977530534) 1033223822 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13589842894068080876) 662504743 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-635428554301613651) 588471262 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9377923865480704417) 1089264070 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3250308417564956514) 912086027 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9432042830382003223) 821765647 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (99550742515265229) 2005076107 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9115186251603678618) 2036064463 2147483647).mpr (by norm_num)
theorem First08Slot1Cell19 : (word 1327813916 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1033223822 662504743 588471262 1089264070 912086027 821765647 2005076107 2036064463) = (word 171490629 1208761000 163792388 83325699 1472853605 560543291 587842135 2106204294) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-7380083985913781288) 171490629 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (24277506446069214123) 1208761000 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (258710318645315248) 163792388 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12477342492706380089) 83325699 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1858643401333773555) 1472853605 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18718923762372919871) 560543291 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1729179190639145911) 587842135 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10816460949021691051) 2106204294 2147483647).mpr (by norm_num)
theorem First08Slot1Cell18 : (word 1549270986 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 171490629 1208761000 163792388 83325699 1472853605 560543291 587842135 2106204294) = (word 516441717 245281263 1757793484 607550373 291537305 1523994797 604393940 520233808) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-9526177276493834755) 516441717 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13940428002127118107) 245281263 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1365653800774444392) 1757793484 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8929592222251084290) 607550373 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-5862996746793411953) 291537305 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12157899746842983900) 1523994797 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (692649419057446880) 604393940 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7066040075467024201) 520233808 2147483647).mpr (by norm_num)
theorem First08Slot1Cell17 : (word 2066177436 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 516441717 245281263 1757793484 607550373 291537305 1523994797 604393940 520233808) = (word 1855890502 1431690599 2066271088 1122420223 261652293 1325375288 581849226 437795239) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-791215613164613352) 1855890502 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14776470325125495411) 1431690599 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (511110595487539887) 2066271088 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8314156871625941694) 1122420223 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (181477673549104462) 261652293 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10472516125489097562) 1325375288 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2396257473329357206) 581849226 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8403287995026458068) 437795239 2147483647).mpr (by norm_num)
theorem First08Slot1Cell16 : (word 2020069673 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1855890502 1431690599 2066271088 1122420223 261652293 1325375288 581849226 437795239) = (word 371237913 1769390746 1584664163 1315698048 1953104704 2059813341 1749808649 597601962) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-352205423171389944) 371237913 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19278206091697249789) 1769390746 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1967931035472957616) 1584664163 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11885677935640126278) 1315698048 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (909805079914706292) 1953104704 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15445044758159203610) 2059813341 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2841534940232655895) 1749808649 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10923959610900170721) 597601962 2147483647).mpr (by norm_num)
theorem First08Slot1Cell15 : (word 1874789139 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 371237913 1769390746 1584664163 1315698048 1953104704 2059813341 1749808649 597601962) = (word 1990601098 814413741 723337667 1112559276 1256217126 704576447 1143537244 825735601) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-1851513609079098066) 1990601098 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (27203907629342233585) 814413741 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1634827561860930496) 723337667 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17148244834710631172) 1112559276 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (452437787356010140) 1256217126 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20125295205763524866) 704576447 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3894823624213699445) 1143537244 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14120282824750470361) 825735601 2147483647).mpr (by norm_num)
theorem First08Slot1Cell14 : (word 1447139815 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1990601098 814413741 723337667 1112559276 1256217126 704576447 1143537244 825735601) = (word 2064001379 1888993046 751910911 1763629432 1156628243 400894354 1766014261 864292103) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-1340530522425969611) 2064001379 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18746665124957040092) 1888993046 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3848351285279527369) 751910911 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11417027333500698041) 1763629432 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2699122216536527965) 1156628243 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15050799924648528891) 400894354 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3121093964130846812) 1766014261 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9327067071628132570) 864292103 2147483647).mpr (by norm_num)
theorem First08Slot1Cell13 : (word 1515124934 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 2064001379 1888993046 751910911 1763629432 1156628243 400894354 1766014261 864292103) = (word 1403132584 1256514298 11381971 1177559467 476883182 1223693039 2028638619 1404984584) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-2575396326634330806) 1403132584 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (24780891982514229000) 1256514298 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3303131016499004545) 11381971 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14446720989649043779) 1177559467 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1601991666920968976) 476883182 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19817179516093500255) 1223693039 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2674318555799905406) 2028638619 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11523451266863157575) 1404984584 2147483647).mpr (by norm_num)
theorem First08Slot1Cell12 : (word 2075585101 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1403132584 1256514298 11381971 1177559467 476883182 1223693039 2028638619 1404984584) = (word 399035762 469925061 1480262786 1777757279 1287576951 1075780213 327965079 342638787) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-6823427437365548120) 399035762 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21839225507192337657) 469925061 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1016390503120181231) 1480262786 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12961184892375771747) 1777757279 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1457208289758481432) 1287576951 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18431560873627286662) 1075780213 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-95217702298130027) 327965079 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10107522446583266439) 342638787 2147483647).mpr (by norm_num)
theorem First08Slot1Cell11 : (word 1640973986 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 399035762 469925061 1480262786 1777757279 1287576951 1075780213 327965079 342638787) = (word 888213775 83227579 927072758 549827400 1569293053 2104889744 1418125087 1569708783) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-3905974076684194171) 888213775 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16084135445000702919) 83227579 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1476468374870888866) 927072758 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9958298549804317628) 549827400 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-876693131265914238) 1569293053 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10337544017390691976) 2104889744 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1627912059621989462) 1418125087 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10172665949777737564) 1569708783 2147483647).mpr (by norm_num)
theorem First08Slot1Cell10 : (word 471641967 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 888213775 83227579 927072758 549827400 1569293053 2104889744 1418125087 1569708783) = (word 1955630518 471782076 686008812 827007525 267695783 1174873813 784037245 454343907) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4919957641890958199) 1955630518 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21399930690381228942) 471782076 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (994092080920540918) 686008812 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13167592569226511048) 827007525 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4097804940581066) 267695783 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16511058343326975655) 1174873813 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2915190447935703284) 784037245 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11306492068945414045) 454343907 2147483647).mpr (by norm_num)
theorem First08Slot1Cell9 : (word 2001017979 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1955630518 471782076 686008812 827007525 267695783 1174873813 784037245 454343907) = (word 1108057544 317032071 1316883665 1638025077 965454920 1759305462 651552510 819933852) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-951890022553406554) 1108057544 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13498724037298967176) 317032071 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1779971536864057204) 1316883665 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8856543894139092981) 1638025077 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2257638012036985001) 965454920 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11619834130045926349) 1759305462 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1390629186174772029) 651552510 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7463609014735540453) 819933852 2147483647).mpr (by norm_num)
theorem First08Slot1Cell8 : (word 1936581749 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1108057544 317032071 1316883665 1638025077 965454920 1759305462 651552510 819933852) = (word 701034619 1036879298 1069597782 421195100 2140509464 337449343 640703763 1795734107) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-5784075788201278194) 701034619 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18635567110621747876) 1036879298 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (494602234861348893) 1069597782 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11930917946239789064) 421195100 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1043019084934369853) 2140509464 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13641395023248171133) 337449343 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (982233023341473181) 640703763 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11602838323877223011) 1795734107 2147483647).mpr (by norm_num)
theorem First08Slot1Cell7 : (word 123635791 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 701034619 1036879298 1069597782 421195100 2140509464 337449343 640703763 1795734107) = (word 2133792224 1129074160 2036892407 994942367 1166606354 2047025607 2144750815 344327651) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4896863383529626499) 2133792224 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18446232971583156125) 1129074160 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2897624668611257958) 2036892407 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10733172828328547833) 994942367 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1829526693072563778) 1166606354 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14165009790737755919) 2047025607 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4125043664698743336) 2144750815 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9145629933722036721) 344327651 2147483647).mpr (by norm_num)
theorem First08Slot1Cell6 : (word 408754040 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 2133792224 1129074160 2036892407 994942367 1166606354 2047025607 2144750815 344327651) = (word 1366870527 1194718809 1871302929 1262279570 2004290233 739198954 542643390 1576280424) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (4854072181203568674) 1366870527 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (28745017651590353872) 1194718809 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5230271626869637222) 1871302929 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16788760955730364744) 1262279570 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6782223314551599713) 2004290233 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22053159962974496668) 739198954 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6383590482805125451) 542643390 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13744326011631751686) 1576280424 2147483647).mpr (by norm_num)
theorem First08Slot1Cell5 : (word 1191419183 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1366870527 1194718809 1871302929 1262279570 2004290233 739198954 542643390 1576280424) = (word 2077909551 2109602335 1777761424 388238191 864847140 1344593432 1507754448 735444016) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-5039202368542469657) 2077909551 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (23125132772420880035) 2109602335 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3583163158564607167) 1777761424 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13680128067000918894) 388238191 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1277172291385466878) 864847140 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17264296463986764225) 1344593432 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4334172255183592552) 1507754448 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12682998255530794175) 735444016 2147483647).mpr (by norm_num)
theorem First08Slot1Cell4 : (word 612579337 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 2077909551 2109602335 1777761424 388238191 864847140 1344593432 1507754448 735444016) = (word 1947760515 1407975914 785438516 1401664735 389724041 1994194339 864906799 1075196585) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (2625812021881795397) 1947760515 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (24215095211367426125) 1407975914 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3601499249123698235) 785438516 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14730071155615744388) 1401664735 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3188956569861083475) 389724041 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20427520585821764131) 1994194339 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5247483619247116565) 864906799 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11353016246216567399) 1075196585 2147483647).mpr (by norm_num)
theorem First08Slot1Cell3 : (word 972556119 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1947760515 1407975914 785438516 1401664735 389724041 1994194339 864906799 1075196585) = (word 682339041 1437371886 1550505896 2112502554 740814355 479360856 1082736652 2077054746) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-7742169886716127265) 682339041 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19511788804624938198) 1437371886 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1403863743437085457) 1550505896 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13893271451392055691) 2112502554 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2552610943833910698) 740814355 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17255813166128990728) 479360856 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-699613629528125996) 1082736652 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11859389287703465894) 2077054746 2147483647).mpr (by norm_num)
theorem First08Slot1Cell2 : (word 1581872574 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 682339041 1437371886 1550505896 2112502554 740814355 479360856 1082736652 2077054746) = (word 938140579 1027333874 1975675618 769980595 697871250 1408544284 1822079261 10306294) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-11970690813049191580) 938140579 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (25512443326849027803) 1027333874 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1390374141947175240) 1975675618 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13234803844485875901) 769980595 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-6750986156454096932) 697871250 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18642727987556131183) 1408544284 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (222013374566840612) 1822079261 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13369706479360657545) 10306294 2147483647).mpr (by norm_num)
theorem First08Slot1Cell1 : (word 397779183 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 938140579 1027333874 1975675618 769980595 697871250 1408544284 1822079261 10306294) = (word 1855160950 1154445346 1770658706 1410843804 1498774647 235487842 868683612 1476234773) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (5400332602763630254) 1855160950 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22906181418343807703) 1154445346 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3725366873519540404) 1770658706 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12261932523981995846) 1410843804 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5090440376306350940) 1498774647 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16458091089878547731) 235487842 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5437257008981804665) 868683612 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10360907309549019512) 1476234773 2147483647).mpr (by norm_num)
theorem First08Slot1Cell0 : (word 96829227 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1855160950 1154445346 1770658706 1410843804 1498774647 235487842 868683612 1476234773) = (word 397305574 1295339888 572863309 2035046941 447675271 745108408 428592177 1022928081) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-3427007311039905565) 397305574 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (23589437092778232144) 1295339888 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4396375752319111780) 572863309 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12788376958720899054) 2035046941 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (295180129615583744) 447675271 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17693176514940755740) 745108408 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4438482677369830203) 428592177 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11875066415488645333) 1022928081 2147483647).mpr (by norm_num)
def First08Slot1Tail29 : List WideExact := []
theorem First08Slot1Horner29 : horner PinnedGamma First08Slot1Tail29 = (word 0 0 0 0 0 0 0 0) := by rfl
def First08Slot1Tail28 : List WideExact := (word 1923167887 119551639 792472640 1674301555 0 0 0 0) :: First08Slot1Tail29
theorem First08Slot1Horner28 : horner PinnedGamma First08Slot1Tail28 = (word 1923167887 119551639 792472640 1674301555 0 0 0 0) := by
  rw [First08Slot1Tail28]
  exact horner_step _ _ _ _ _ First08Slot1Horner29 First08Slot1Cell28
def First08Slot1Tail27 : List WideExact := (word 1821211050 1869805116 959205297 343897367 0 0 0 0) :: First08Slot1Tail28
theorem First08Slot1Horner27 : horner PinnedGamma First08Slot1Tail27 = (word 2025594891 492361096 2092478514 1681372626 738670988 431005093 591058700 1442536426) := by
  rw [First08Slot1Tail27]
  exact horner_step _ _ _ _ _ First08Slot1Horner28 First08Slot1Cell27
def First08Slot1Tail26 : List WideExact := (word 1343050889 897593945 1344964697 345775777 0 0 0 0) :: First08Slot1Tail27
theorem First08Slot1Horner26 : horner PinnedGamma First08Slot1Tail26 = (word 678730739 881502737 1053074446 1023977502 581315737 902977497 1415942461 153810577) := by
  rw [First08Slot1Tail26]
  exact horner_step _ _ _ _ _ First08Slot1Horner27 First08Slot1Cell26
def First08Slot1Tail25 : List WideExact := (word 1677246154 0 0 0 0 0 0 0) :: First08Slot1Tail26
theorem First08Slot1Horner25 : horner PinnedGamma First08Slot1Tail25 = (word 515059524 113371102 228658669 1413692613 972742580 1459824379 683394879 1602305986) := by
  rw [First08Slot1Tail25]
  exact horner_step _ _ _ _ _ First08Slot1Horner26 First08Slot1Cell25
def First08Slot1Tail24 : List WideExact := (word 945715193 0 0 0 0 0 0 0) :: First08Slot1Tail25
theorem First08Slot1Horner24 : horner PinnedGamma First08Slot1Tail24 = (word 2065807436 1723251780 262478711 158818243 188664493 718965080 225324011 157898634) := by
  rw [First08Slot1Tail24]
  exact horner_step _ _ _ _ _ First08Slot1Horner25 First08Slot1Cell24
def First08Slot1Tail23 : List WideExact := (word 1273532538 0 0 0 0 0 0 0) :: First08Slot1Tail24
theorem First08Slot1Horner23 : horner PinnedGamma First08Slot1Tail23 = (word 1968964957 2042470980 889993557 2079165352 774374175 1060537378 80833370 1096232831) := by
  rw [First08Slot1Tail23]
  exact horner_step _ _ _ _ _ First08Slot1Horner24 First08Slot1Cell23
def First08Slot1Tail22 : List WideExact := (word 797621439 0 0 0 0 0 0 0) :: First08Slot1Tail23
theorem First08Slot1Horner22 : horner PinnedGamma First08Slot1Tail22 = (word 1766031135 921253179 1911355593 249524038 899372961 239890968 1382366562 557159370) := by
  rw [First08Slot1Tail22]
  exact horner_step _ _ _ _ _ First08Slot1Horner23 First08Slot1Cell22
def First08Slot1Tail21 : List WideExact := (word 263468915 0 0 0 0 0 0 0) :: First08Slot1Tail22
theorem First08Slot1Horner21 : horner PinnedGamma First08Slot1Tail21 = (word 55866101 945655188 1088557359 1513456134 1087315712 1147468806 171988603 416432356) := by
  rw [First08Slot1Tail21]
  exact horner_step _ _ _ _ _ First08Slot1Horner22 First08Slot1Cell21
def First08Slot1Tail20 : List WideExact := (word 677769254 0 0 0 0 0 0 0) :: First08Slot1Tail21
theorem First08Slot1Horner20 : horner PinnedGamma First08Slot1Tail20 = (word 1033223822 662504743 588471262 1089264070 912086027 821765647 2005076107 2036064463) := by
  rw [First08Slot1Tail20]
  exact horner_step _ _ _ _ _ First08Slot1Horner21 First08Slot1Cell20
def First08Slot1Tail19 : List WideExact := (word 1327813916 0 0 0 0 0 0 0) :: First08Slot1Tail20
theorem First08Slot1Horner19 : horner PinnedGamma First08Slot1Tail19 = (word 171490629 1208761000 163792388 83325699 1472853605 560543291 587842135 2106204294) := by
  rw [First08Slot1Tail19]
  exact horner_step _ _ _ _ _ First08Slot1Horner20 First08Slot1Cell19
def First08Slot1Tail18 : List WideExact := (word 1549270986 0 0 0 0 0 0 0) :: First08Slot1Tail19
theorem First08Slot1Horner18 : horner PinnedGamma First08Slot1Tail18 = (word 516441717 245281263 1757793484 607550373 291537305 1523994797 604393940 520233808) := by
  rw [First08Slot1Tail18]
  exact horner_step _ _ _ _ _ First08Slot1Horner19 First08Slot1Cell18
def First08Slot1Tail17 : List WideExact := (word 2066177436 0 0 0 0 0 0 0) :: First08Slot1Tail18
theorem First08Slot1Horner17 : horner PinnedGamma First08Slot1Tail17 = (word 1855890502 1431690599 2066271088 1122420223 261652293 1325375288 581849226 437795239) := by
  rw [First08Slot1Tail17]
  exact horner_step _ _ _ _ _ First08Slot1Horner18 First08Slot1Cell17
def First08Slot1Tail16 : List WideExact := (word 2020069673 0 0 0 0 0 0 0) :: First08Slot1Tail17
theorem First08Slot1Horner16 : horner PinnedGamma First08Slot1Tail16 = (word 371237913 1769390746 1584664163 1315698048 1953104704 2059813341 1749808649 597601962) := by
  rw [First08Slot1Tail16]
  exact horner_step _ _ _ _ _ First08Slot1Horner17 First08Slot1Cell16
def First08Slot1Tail15 : List WideExact := (word 1874789139 0 0 0 0 0 0 0) :: First08Slot1Tail16
theorem First08Slot1Horner15 : horner PinnedGamma First08Slot1Tail15 = (word 1990601098 814413741 723337667 1112559276 1256217126 704576447 1143537244 825735601) := by
  rw [First08Slot1Tail15]
  exact horner_step _ _ _ _ _ First08Slot1Horner16 First08Slot1Cell15
def First08Slot1Tail14 : List WideExact := (word 1447139815 0 0 0 0 0 0 0) :: First08Slot1Tail15
theorem First08Slot1Horner14 : horner PinnedGamma First08Slot1Tail14 = (word 2064001379 1888993046 751910911 1763629432 1156628243 400894354 1766014261 864292103) := by
  rw [First08Slot1Tail14]
  exact horner_step _ _ _ _ _ First08Slot1Horner15 First08Slot1Cell14
def First08Slot1Tail13 : List WideExact := (word 1515124934 0 0 0 0 0 0 0) :: First08Slot1Tail14
theorem First08Slot1Horner13 : horner PinnedGamma First08Slot1Tail13 = (word 1403132584 1256514298 11381971 1177559467 476883182 1223693039 2028638619 1404984584) := by
  rw [First08Slot1Tail13]
  exact horner_step _ _ _ _ _ First08Slot1Horner14 First08Slot1Cell13
def First08Slot1Tail12 : List WideExact := (word 2075585101 0 0 0 0 0 0 0) :: First08Slot1Tail13
theorem First08Slot1Horner12 : horner PinnedGamma First08Slot1Tail12 = (word 399035762 469925061 1480262786 1777757279 1287576951 1075780213 327965079 342638787) := by
  rw [First08Slot1Tail12]
  exact horner_step _ _ _ _ _ First08Slot1Horner13 First08Slot1Cell12
def First08Slot1Tail11 : List WideExact := (word 1640973986 0 0 0 0 0 0 0) :: First08Slot1Tail12
theorem First08Slot1Horner11 : horner PinnedGamma First08Slot1Tail11 = (word 888213775 83227579 927072758 549827400 1569293053 2104889744 1418125087 1569708783) := by
  rw [First08Slot1Tail11]
  exact horner_step _ _ _ _ _ First08Slot1Horner12 First08Slot1Cell11
def First08Slot1Tail10 : List WideExact := (word 471641967 0 0 0 0 0 0 0) :: First08Slot1Tail11
theorem First08Slot1Horner10 : horner PinnedGamma First08Slot1Tail10 = (word 1955630518 471782076 686008812 827007525 267695783 1174873813 784037245 454343907) := by
  rw [First08Slot1Tail10]
  exact horner_step _ _ _ _ _ First08Slot1Horner11 First08Slot1Cell10
def First08Slot1Tail9 : List WideExact := (word 2001017979 0 0 0 0 0 0 0) :: First08Slot1Tail10
theorem First08Slot1Horner9 : horner PinnedGamma First08Slot1Tail9 = (word 1108057544 317032071 1316883665 1638025077 965454920 1759305462 651552510 819933852) := by
  rw [First08Slot1Tail9]
  exact horner_step _ _ _ _ _ First08Slot1Horner10 First08Slot1Cell9
def First08Slot1Tail8 : List WideExact := (word 1936581749 0 0 0 0 0 0 0) :: First08Slot1Tail9
theorem First08Slot1Horner8 : horner PinnedGamma First08Slot1Tail8 = (word 701034619 1036879298 1069597782 421195100 2140509464 337449343 640703763 1795734107) := by
  rw [First08Slot1Tail8]
  exact horner_step _ _ _ _ _ First08Slot1Horner9 First08Slot1Cell8
def First08Slot1Tail7 : List WideExact := (word 123635791 0 0 0 0 0 0 0) :: First08Slot1Tail8
theorem First08Slot1Horner7 : horner PinnedGamma First08Slot1Tail7 = (word 2133792224 1129074160 2036892407 994942367 1166606354 2047025607 2144750815 344327651) := by
  rw [First08Slot1Tail7]
  exact horner_step _ _ _ _ _ First08Slot1Horner8 First08Slot1Cell7
def First08Slot1Tail6 : List WideExact := (word 408754040 0 0 0 0 0 0 0) :: First08Slot1Tail7
theorem First08Slot1Horner6 : horner PinnedGamma First08Slot1Tail6 = (word 1366870527 1194718809 1871302929 1262279570 2004290233 739198954 542643390 1576280424) := by
  rw [First08Slot1Tail6]
  exact horner_step _ _ _ _ _ First08Slot1Horner7 First08Slot1Cell6
def First08Slot1Tail5 : List WideExact := (word 1191419183 0 0 0 0 0 0 0) :: First08Slot1Tail6
theorem First08Slot1Horner5 : horner PinnedGamma First08Slot1Tail5 = (word 2077909551 2109602335 1777761424 388238191 864847140 1344593432 1507754448 735444016) := by
  rw [First08Slot1Tail5]
  exact horner_step _ _ _ _ _ First08Slot1Horner6 First08Slot1Cell5
def First08Slot1Tail4 : List WideExact := (word 612579337 0 0 0 0 0 0 0) :: First08Slot1Tail5
theorem First08Slot1Horner4 : horner PinnedGamma First08Slot1Tail4 = (word 1947760515 1407975914 785438516 1401664735 389724041 1994194339 864906799 1075196585) := by
  rw [First08Slot1Tail4]
  exact horner_step _ _ _ _ _ First08Slot1Horner5 First08Slot1Cell4
def First08Slot1Tail3 : List WideExact := (word 972556119 0 0 0 0 0 0 0) :: First08Slot1Tail4
theorem First08Slot1Horner3 : horner PinnedGamma First08Slot1Tail3 = (word 682339041 1437371886 1550505896 2112502554 740814355 479360856 1082736652 2077054746) := by
  rw [First08Slot1Tail3]
  exact horner_step _ _ _ _ _ First08Slot1Horner4 First08Slot1Cell3
def First08Slot1Tail2 : List WideExact := (word 1581872574 0 0 0 0 0 0 0) :: First08Slot1Tail3
theorem First08Slot1Horner2 : horner PinnedGamma First08Slot1Tail2 = (word 938140579 1027333874 1975675618 769980595 697871250 1408544284 1822079261 10306294) := by
  rw [First08Slot1Tail2]
  exact horner_step _ _ _ _ _ First08Slot1Horner3 First08Slot1Cell2
def First08Slot1Tail1 : List WideExact := (word 397779183 0 0 0 0 0 0 0) :: First08Slot1Tail2
theorem First08Slot1Horner1 : horner PinnedGamma First08Slot1Tail1 = (word 1855160950 1154445346 1770658706 1410843804 1498774647 235487842 868683612 1476234773) := by
  rw [First08Slot1Tail1]
  exact horner_step _ _ _ _ _ First08Slot1Horner2 First08Slot1Cell1
def First08Slot1Tail0 : List WideExact := (word 96829227 0 0 0 0 0 0 0) :: First08Slot1Tail1
theorem First08Slot1Horner0 : horner PinnedGamma First08Slot1Tail0 = (word 397305574 1295339888 572863309 2035046941 447675271 745108408 428592177 1022928081) := by
  rw [First08Slot1Tail0]
  exact horner_step _ _ _ _ _ First08Slot1Horner1 First08Slot1Cell0
theorem First08Slot1Spine : List.ofFn First08Slot1 = First08Slot1Tail0 := by rfl
attribute [local irreducible] PinnedGamma word
theorem First08Slot1Actual : TwoFoldExtraction.batchedWord
    (LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
      (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2) PinnedGamma
    (AspisR1.childIndex (⟨236470,by omega⟩ : Fin 262144) 1) = (word 397305574 1295339888 572863309 2035046941 447675271 745108408 428592177 1022928081) := by
  rw [first_batched_horner,First08Word1,First08Slot1Spine,First08Slot1Horner0]
#print axioms First08Slot1Actual
end AspisRefine.PinnedArithmetic
