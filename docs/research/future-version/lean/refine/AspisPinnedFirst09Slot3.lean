import AspisPinnedFirst09Inputs
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft OraclePortStoredDecisionDraftC4
open AspisRefine.Pinned AspisRefine.PinnedCertificates
attribute [local irreducible] proofBytes words
theorem First09Slot3Cell28 : (word 1131366063 1978664099 245877548 1280097250 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 0 0 0 0 0 0 0 0) = (word 1131366063 1978664099 245877548 1280097250 0 0 0 0) := by
  exact horner_zero_cell _ _
theorem First09Slot3Cell27 : (word 1753629552 283566130 489839188 332637150 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1131366063 1978664099 245877548 1280097250 0 0 0 0) = (word 1158216131 1748008526 943281359 1509694645 1182910742 415924470 596786119 2095899322) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-3992934859036394505) 1158216131 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7586443310745489999) 1748008526 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-712307517174147933) 943281359 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6257842437780895647) 1509694645 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2607912845632594196) 1182910742 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7516546833429707242) 415924470 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1558057463996946996) 596786119 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4963058787346561890) 2095899322 2147483647).mpr (by norm_num)
theorem First09Slot3Cell26 : (word 991082425 1370429656 1710592964 82421833 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1158216131 1748008526 943281359 1509694645 1182910742 415924470 596786119 2095899322) = (word 1949592521 660366838 922565488 2125082547 1424333288 1188698921 752572149 1087274303) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-11708230566201759966) 1949592521 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21011124442658464058) 660366838 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-731480206098123217) 922565488 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12610624744449265385) 2125082547 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-6440243667836450585) 1424333288 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17074076313749520194) 1188698921 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (220879076929955394) 752572149 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11536249931926634715) 1087274303 2147483647).mpr (by norm_num)
theorem First09Slot3Cell25 : (word 1534043770 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1949592521 660366838 922565488 2125082547 1424333288 1188698921 752572149 1087274303) = (word 762035369 836118857 1466516338 936300882 1723692818 1195089770 529084793 285386880) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-7269101104880824691) 762035369 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20991270333747443447) 836118857 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2094805067151755066) 1466516338 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13578122952946250634) 936300882 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-610488000212681145) 1723692818 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16095905803981772110) 1195089770 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1057729464402547401) 529084793 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12555586858450802954) 285386880 2147483647).mpr (by norm_num)
theorem First09Slot3Cell24 : (word 2090517029 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 762035369 836118857 1466516338 936300882 1723692818 1195089770 529084793 285386880) = (word 713988254 1037887648 1210593984 1357908762 2122029712 955729711 1109226056 899991423) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (218703912180161669) 713988254 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16589841679883107940) 1037887648 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3445506851327075916) 1210593984 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10911496271555801856) 1357908762 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1829342184566249604) 2122029712 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11883033197499727797) 955729711 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3946080704463821643) 1109226056 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9544960838481723614) 899991423 2147483647).mpr (by norm_num)
theorem First09Slot3Cell23 : (word 1572664035 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 713988254 1037887648 1210593984 1357908762 2122029712 955729711 1109226056 899991423) = (word 1148594975 847278036 80129378 1993869474 1263673712 2021367251 2029715967 84526633) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-2999622577368349489) 1148594975 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21906214043734731928) 847278036 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3240425245694628402) 80129378 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13259546327656778332) 1993869474 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (467229197309985915) 1263673712 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15707281886848264833) 2021367251 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3783006054271099410) 2029715967 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11454487400904703730) 84526633 2147483647).mpr (by norm_num)
theorem First09Slot3Cell22 : (word 896311998 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1148594975 847278036 80129378 1993869474 1263673712 2021367251 2029715967 84526633) = (word 1786658535 2118634573 317338979 1389061326 1824138286 1195302013 1685276527 494555187) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-3166789122641386812) 1786658535 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21966713985101523025) 2118634573 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (857579862974315700) 317338979 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14774454651834635351) 1389061326 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2379556756241932200) 1824138286 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16789866626273750783) 1195302013 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (467522204695352704) 1685276527 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11678237779092271467) 494555187 2147483647).mpr (by norm_num)
theorem First09Slot3Cell21 : (word 1680433833 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1786658535 2118634573 317338979 1389061326 1824138286 1195302013 1685276527 494555187) = (word 1546407891 776800415 715431275 768500364 225898693 1685187875 1350502621 698928249) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-1800039495951557479) 1546407891 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (23002388966672120529) 776800415 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3010433432818168551) 715431275 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15843894465821195876) 768500364 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2177628233808606742) 225898693 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19283732449652556835) 1685187875 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2636692541387322642) 1350502621 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11452715171312065773) 698928249 2147483647).mpr (by norm_num)
theorem First09Slot3Cell20 : (word 177611462 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1546407891 776800415 715431275 768500364 225898693 1685187875 1350502621 698928249) = (word 116231738 1956606231 785141894 1321058132 1473723590 1529119550 1539684303 2057230196) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-2207521678279118651) 116231738 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17529953110994297376) 1956606231 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (212703673290389196) 785141894 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11079609217768252303) 1321058132 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1064211036997783597) 1473723590 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14807190497552570527) 1529119550 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1143594515979304321) 1539684303 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9051154130426824191) 2057230196 2147483647).mpr (by norm_num)
theorem First09Slot3Cell19 : (word 585594327 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 116231738 1956606231 785141894 1321058132 1473723590 1529119550 1539684303 2057230196) = (word 106710124 629967310 845588265 1661066893 558956115 1226892987 1030735000 287055643) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-11974542491157757354) 106710124 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (25786450684199356732) 629967310 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2811866424556770715) 845588265 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15839392655942367012) 1661066893 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-6943338551777402475) 558956115 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20392386251498473526) 1226892987 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (131500457780143784) 1030735000 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13433408916998455967) 287055643 2147483647).mpr (by norm_num)
theorem First09Slot3Cell18 : (word 1291775558 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 106710124 629967310 845588265 1661066893 558956115 1226892987 1030735000 287055643) = (word 449580693 227229898 33828915 635635109 1970441882 1458186318 226936556 453499584) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-4455025333582501258) 449580693 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16034292353992802532) 227229898 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-854197739087879978) 33828915 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9510585509134090080) 635635109 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1457637130822504166) 1970441882 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10944038008334587681) 1458186318 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-91040926162638489) 226936556 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9037380222398326754) 453499584 2147483647).mpr (by norm_num)
theorem First09Slot3Cell17 : (word 1256887205 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 449580693 227229898 33828915 635635109 1970441882 1458186318 226936556 453499584) = (word 705239624 223761685 1717436376 738120951 1936981298 891309719 616091210 719925249) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-3853828378587024571) 705239624 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9334923865395934587) 223761685 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1284152504878730252) 1717436376 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8582962310631733111) 738120951 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1441880860640265) 1936981298 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7431637108619172207) 891309719 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1126597467605031279) 616091210 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6737124193880181371) 719925249 2147483647).mpr (by norm_num)
theorem First09Slot3Cell16 : (word 832425191 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 705239624 223761685 1717436376 738120951 1936981298 891309719 616091210 719925249) = (word 1232060911 1045973506 1070205890 699806731 908749803 1925914774 614572065 1603374480) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (632272012859093464) 1232060911 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17690604845592279869) 1045973506 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4718929095823460796) 1070205890 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10088359932814694456) 699806731 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2500202043017620197) 908749803 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11841446028742006715) 1925914774 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (5378281855036072556) 614572065 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9429000229087902222) 1603374480 2147483647).mpr (by norm_num)
theorem First09Slot3Cell15 : (word 1268842697 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1232060911 1045973506 1070205890 699806731 908749803 1925914774 614572065 1603374480) = (word 716008959 1541136592 1356845995 579721187 366453092 361292230 2122100898 1572460781) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-8043724797434165203) 716008959 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18548419196778802900) 1541136592 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1194642269546199731) 1356845995 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12716083584589144725) 579721187 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3669961327285877207) 366453092 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15885474286452853853) 361292230 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (733484290274293884) 2122100898 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11154872622856910290) 1572460781 2147483647).mpr (by norm_num)
theorem First09Slot3Cell14 : (word 1767854099 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 716008959 1541136592 1356845995 579721187 366453092 361292230 2122100898 1572460781) = (word 131489514 1169830455 1975384300 638918077 1465061672 893845004 1952006073 837876433) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-2094258792958592648) 131489514 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (24749273251400386664) 1169830455 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (909512332818743201) 1975384300 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11511416973897733180) 638918077 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-746092717229449240) 1465061672 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18967816157468331375) 893845004 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3557735764799915025) 1952006073 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9676280726154043060) 837876433 2147483647).mpr (by norm_num)
theorem First09Slot3Cell13 : (word 631669738 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 131489514 1169830455 1975384300 638918077 1465061672 893845004 1952006073 837876433) = (word 1136119608 1640611340 1117026960 685844618 832953328 1604415823 2021911329 2049105593) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (2283234342242645029) 1136119608 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (25604158449900405023) 1640611340 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3541647812914024120) 1117026960 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12767620911595635042) 685844618 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2368132384914359353) 832953328 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17715093592167424453) 1604415823 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (6184594949369739891) 2021911329 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10944259270608108307) 2049105593 2147483647).mpr (by norm_num)
theorem First09Slot3Cell12 : (word 1607549840 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1136119608 1640611340 1117026960 685844618 832953328 1604415823 2021911329 2049105593) = (word 2078026459 1496298894 562886474 70871284 251686311 1532080054 708480466 2100094465) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-6810344411258252497) 2078026459 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (27377166681531039089) 1496298894 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-777125078748969581) 562886474 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15593591409828579175) 70871284 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2768458986006543561) 251686311 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (22441686111091681910) 1532080054 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2244069866500881027) 708480466 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12818642751493174954) 2100094465 2147483647).mpr (by norm_num)
theorem First09Slot3Cell11 : (word 2050715220 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 2078026459 1496298894 562886474 70871284 251686311 1532080054 708480466 2100094465) = (word 306599151 1198555632 993853291 1826696725 1521837058 1427172902 1888893549 637895147) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-8633116330601197551) 306599151 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16927331349488768402) 1198555632 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1827421158543877339) 993853291 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11745402090273444898) 1826696725 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4194358188274869987) 1521837058 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17057722259648448025) 1427172902 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (75395595082039972) 1888893549 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9304755644022341118) 637895147 2147483647).mpr (by norm_num)
theorem First09Slot3Cell10 : (word 1827557573 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 306599151 1198555632 993853291 1826696725 1521837058 1427172902 1888893549 637895147) = (word 1776672563 205784512 1062142825 137369782 1315493743 591428430 1217953686 2030215038) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-3878850687319227519) 1776672563 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (24999027582857330549) 205784512 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (973074167069730768) 1062142825 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14649356877672359877) 137369782 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-83167665908627318) 1315493743 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17739907494112582538) 591428430 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (2124522607035341690) 1217953686 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12543572067147787984) 2030215038 2147483647).mpr (by norm_num)
theorem First09Slot3Cell9 : (word 636523224 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1776672563 205784512 1062142825 137369782 1315493743 591428430 1217953686 2030215038) = (word 372726760 1350802402 1733981971 890544135 1744735645 1842183246 1124172097 1066160382) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-2725184381489842836) 372726760 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (20015653876181489040) 1350802402 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3767489430211319737) 1733981971 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10366639499015436447) 890544135 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1322844009831804513) 1744735645 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16038883941933014108) 1842183246 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (4723940755773842195) 1124172097 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8912001086792973682) 1066160382 2147483647).mpr (by norm_num)
theorem First09Slot3Cell8 : (word 1360404359 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 372726760 1350802402 1733981971 890544135 1744735645 1842183246 1124172097 1066160382) = (word 50828642 281665898 265400424 867327290 1725727814 829861815 204502498 1749748246) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-3529908600979777606) 50828642 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (23533835396511689775) 281665898 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1106809363224942055) 265400424 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14685705680532678195) 867327290 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1252538185634785801) 1725727814 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17543335968110135673) 829861815 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (3644328806279934566) 204502498 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12739224843769440020) 1749748246 2147483647).mpr (by norm_num)
theorem First09Slot3Cell7 : (word 436894225 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 50828642 281665898 265400424 867327290 1725727814 829861815 204502498 1749748246) = (word 184465410 1591874205 687977000 1982900325 1751950772 1458313984 1195310948 1944901034) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-10688541751822950348) 184465410 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12560583315469484711) 1591874205 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-957285869841834237) 687977000 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8430462583205699145) 1982900325 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-5393319987012272738) 1751950772 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9444007645679478057) 1458313984 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-47663716177433808) 1195310948 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (7951132544403809233) 1944901034 2147483647).mpr (by norm_num)
theorem First09Slot3Cell6 : (word 586193309 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 184465410 1591874205 687977000 1982900325 1751950772 1458313984 1195310948 1944901034) = (word 107246601 1038054193 686367398 1628952691 93680334 721300351 2029933540 1826038438) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-13988590848033988974) 107246601 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (24886682906557214381) 1038054193 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2553403152753219602) 686367398 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (15748103843335820908) 1628952691 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-7392499462980742912) 93680334 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18942970170931955064) 721300351 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-744566856518939874) 2029933540 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14089989248900119936) 1826038438 2147483647).mpr (by norm_num)
theorem First09Slot3Cell5 : (word 1216239352 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 107246601 1038054193 686367398 1628952691 93680334 721300351 2029933540 1826038438) = (word 1814013984 1260354667 1662187966 996240794 445007047 2094737477 372201802 306868403) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-10135450123510981501) 1814013984 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (23775670780883840816) 1260354667 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3084379976830627778) 1662187966 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11422211379732003873) 996240794 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-5381788757049070207) 445007047 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17496654908306879074) 2094737477 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-793371265175611593) 372201802 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10751635090298600036) 306868403 2147483647).mpr (by norm_num)
theorem First09Slot3Cell4 : (word 1489653207 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 1814013984 1260354667 1662187966 996240794 445007047 2094737477 372201802 306868403) = (word 113103120 1940555701 977556367 1782483619 1247495994 2115095985 611520575 2116414464) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-1706843341374772476) 113103120 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16966203434908936046) 1940555701 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (783095134220196303) 977556367 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12434035649837885322) 1782483619 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (439106425762561355) 1247495994 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14425403755793949980) 2115095985 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1677236081694971286) 611520575 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10958926899664523287) 2116414464 2147483647).mpr (by norm_num)
theorem First09Slot3Cell3 : (word 1425224195 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 113103120 1940555701 977556367 1782483619 1247495994 2115095985 611520575 2116414464) = (word 995775270 1276334540 1552133142 331500236 621068703 955375398 32205189 1423530168) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-16957557875410664128) 995775270 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (23094652136026403396) 1276334540 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-5345568938121873063) 1552133142 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16006784780796116706) 331500236 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-10700140452297714757) 621068703 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (18672154547495910367) 955375398 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-2428440661229140646) 32205189 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14705184996297193734) 1423530168 2147483647).mpr (by norm_num)
theorem First09Slot3Cell2 : (word 1040976462 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 995775270 1276334540 1552133142 331500236 621068703 955375398 32205189 1423530168) = (word 306635527 1939944097 678912057 1200210846 938644394 1279533518 1067377954 1846737205) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-5407363532929072128) 306635527 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (14544869847154404990) 1939944097 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-181021946513875654) 678912057 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (9212714772499627280) 1200210846 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3744024812178278111) 938644394 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12370605527932711277) 1279533518 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (1784635246178094216) 1067377954 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (8610655146308048572) 1846737205 2147483647).mpr (by norm_num)
theorem First09Slot3Cell1 : (word 1496427774 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 306635527 1939944097 678912057 1200210846 938644394 1279533518 1067377954 1846737205) = (word 17075113 1591474687 793687997 885450322 253604764 1879288382 1320810167 1439513680) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-11774320824774680452) 17075113 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (21170790110442059547) 1591474687 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-3368810231079399973) 793687997 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (13397985942911351770) 885450322 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-7349742513653234850) 253604764 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (17419964878327865013) 1879288382 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-872193687269980725) 1320810167 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (11498920464561241556) 1439513680 2147483647).mpr (by norm_num)
theorem First09Slot3Cell0 : (word 415327855 0 0 0 0 0 0 0) + (word 1381464199 858939652 1639812975 913586602 2050049177 1560322727 730557783 450446329) * (word 17075113 1591474687 793687997 885450322 253604764 1879288382 1320810167 1439513680) = (word 521607469 931084332 1629619909 1457584593 516127034 768981241 1399234069 1607648236) := by
  ext <;> norm_num [word,wideU,qm31R]
  · exact (ZMod.intCast_eq_intCast_iff' (-9433718566362959029) 521607469 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (19858577771392371103) 931084332 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-4516033957686779727) 1629619909 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (12388315847222407822) 1457584593 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-6220156191546779793) 516127034 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (16278181503241177420) 768981241 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (-1171720134282432360) 1399234069 2147483647).mpr (by norm_num)
  · exact (ZMod.intCast_eq_intCast_iff' (10660485990016054493) 1607648236 2147483647).mpr (by norm_num)
def First09Slot3Tail29 : List WideExact := []
theorem First09Slot3Horner29 : horner PinnedGamma First09Slot3Tail29 = (word 0 0 0 0 0 0 0 0) := by rfl
def First09Slot3Tail28 : List WideExact := (word 1131366063 1978664099 245877548 1280097250 0 0 0 0) :: First09Slot3Tail29
theorem First09Slot3Horner28 : horner PinnedGamma First09Slot3Tail28 = (word 1131366063 1978664099 245877548 1280097250 0 0 0 0) := by
  rw [First09Slot3Tail28]
  exact horner_step _ _ _ _ _ First09Slot3Horner29 First09Slot3Cell28
def First09Slot3Tail27 : List WideExact := (word 1753629552 283566130 489839188 332637150 0 0 0 0) :: First09Slot3Tail28
theorem First09Slot3Horner27 : horner PinnedGamma First09Slot3Tail27 = (word 1158216131 1748008526 943281359 1509694645 1182910742 415924470 596786119 2095899322) := by
  rw [First09Slot3Tail27]
  exact horner_step _ _ _ _ _ First09Slot3Horner28 First09Slot3Cell27
def First09Slot3Tail26 : List WideExact := (word 991082425 1370429656 1710592964 82421833 0 0 0 0) :: First09Slot3Tail27
theorem First09Slot3Horner26 : horner PinnedGamma First09Slot3Tail26 = (word 1949592521 660366838 922565488 2125082547 1424333288 1188698921 752572149 1087274303) := by
  rw [First09Slot3Tail26]
  exact horner_step _ _ _ _ _ First09Slot3Horner27 First09Slot3Cell26
def First09Slot3Tail25 : List WideExact := (word 1534043770 0 0 0 0 0 0 0) :: First09Slot3Tail26
theorem First09Slot3Horner25 : horner PinnedGamma First09Slot3Tail25 = (word 762035369 836118857 1466516338 936300882 1723692818 1195089770 529084793 285386880) := by
  rw [First09Slot3Tail25]
  exact horner_step _ _ _ _ _ First09Slot3Horner26 First09Slot3Cell25
def First09Slot3Tail24 : List WideExact := (word 2090517029 0 0 0 0 0 0 0) :: First09Slot3Tail25
theorem First09Slot3Horner24 : horner PinnedGamma First09Slot3Tail24 = (word 713988254 1037887648 1210593984 1357908762 2122029712 955729711 1109226056 899991423) := by
  rw [First09Slot3Tail24]
  exact horner_step _ _ _ _ _ First09Slot3Horner25 First09Slot3Cell24
def First09Slot3Tail23 : List WideExact := (word 1572664035 0 0 0 0 0 0 0) :: First09Slot3Tail24
theorem First09Slot3Horner23 : horner PinnedGamma First09Slot3Tail23 = (word 1148594975 847278036 80129378 1993869474 1263673712 2021367251 2029715967 84526633) := by
  rw [First09Slot3Tail23]
  exact horner_step _ _ _ _ _ First09Slot3Horner24 First09Slot3Cell23
def First09Slot3Tail22 : List WideExact := (word 896311998 0 0 0 0 0 0 0) :: First09Slot3Tail23
theorem First09Slot3Horner22 : horner PinnedGamma First09Slot3Tail22 = (word 1786658535 2118634573 317338979 1389061326 1824138286 1195302013 1685276527 494555187) := by
  rw [First09Slot3Tail22]
  exact horner_step _ _ _ _ _ First09Slot3Horner23 First09Slot3Cell22
def First09Slot3Tail21 : List WideExact := (word 1680433833 0 0 0 0 0 0 0) :: First09Slot3Tail22
theorem First09Slot3Horner21 : horner PinnedGamma First09Slot3Tail21 = (word 1546407891 776800415 715431275 768500364 225898693 1685187875 1350502621 698928249) := by
  rw [First09Slot3Tail21]
  exact horner_step _ _ _ _ _ First09Slot3Horner22 First09Slot3Cell21
def First09Slot3Tail20 : List WideExact := (word 177611462 0 0 0 0 0 0 0) :: First09Slot3Tail21
theorem First09Slot3Horner20 : horner PinnedGamma First09Slot3Tail20 = (word 116231738 1956606231 785141894 1321058132 1473723590 1529119550 1539684303 2057230196) := by
  rw [First09Slot3Tail20]
  exact horner_step _ _ _ _ _ First09Slot3Horner21 First09Slot3Cell20
def First09Slot3Tail19 : List WideExact := (word 585594327 0 0 0 0 0 0 0) :: First09Slot3Tail20
theorem First09Slot3Horner19 : horner PinnedGamma First09Slot3Tail19 = (word 106710124 629967310 845588265 1661066893 558956115 1226892987 1030735000 287055643) := by
  rw [First09Slot3Tail19]
  exact horner_step _ _ _ _ _ First09Slot3Horner20 First09Slot3Cell19
def First09Slot3Tail18 : List WideExact := (word 1291775558 0 0 0 0 0 0 0) :: First09Slot3Tail19
theorem First09Slot3Horner18 : horner PinnedGamma First09Slot3Tail18 = (word 449580693 227229898 33828915 635635109 1970441882 1458186318 226936556 453499584) := by
  rw [First09Slot3Tail18]
  exact horner_step _ _ _ _ _ First09Slot3Horner19 First09Slot3Cell18
def First09Slot3Tail17 : List WideExact := (word 1256887205 0 0 0 0 0 0 0) :: First09Slot3Tail18
theorem First09Slot3Horner17 : horner PinnedGamma First09Slot3Tail17 = (word 705239624 223761685 1717436376 738120951 1936981298 891309719 616091210 719925249) := by
  rw [First09Slot3Tail17]
  exact horner_step _ _ _ _ _ First09Slot3Horner18 First09Slot3Cell17
def First09Slot3Tail16 : List WideExact := (word 832425191 0 0 0 0 0 0 0) :: First09Slot3Tail17
theorem First09Slot3Horner16 : horner PinnedGamma First09Slot3Tail16 = (word 1232060911 1045973506 1070205890 699806731 908749803 1925914774 614572065 1603374480) := by
  rw [First09Slot3Tail16]
  exact horner_step _ _ _ _ _ First09Slot3Horner17 First09Slot3Cell16
def First09Slot3Tail15 : List WideExact := (word 1268842697 0 0 0 0 0 0 0) :: First09Slot3Tail16
theorem First09Slot3Horner15 : horner PinnedGamma First09Slot3Tail15 = (word 716008959 1541136592 1356845995 579721187 366453092 361292230 2122100898 1572460781) := by
  rw [First09Slot3Tail15]
  exact horner_step _ _ _ _ _ First09Slot3Horner16 First09Slot3Cell15
def First09Slot3Tail14 : List WideExact := (word 1767854099 0 0 0 0 0 0 0) :: First09Slot3Tail15
theorem First09Slot3Horner14 : horner PinnedGamma First09Slot3Tail14 = (word 131489514 1169830455 1975384300 638918077 1465061672 893845004 1952006073 837876433) := by
  rw [First09Slot3Tail14]
  exact horner_step _ _ _ _ _ First09Slot3Horner15 First09Slot3Cell14
def First09Slot3Tail13 : List WideExact := (word 631669738 0 0 0 0 0 0 0) :: First09Slot3Tail14
theorem First09Slot3Horner13 : horner PinnedGamma First09Slot3Tail13 = (word 1136119608 1640611340 1117026960 685844618 832953328 1604415823 2021911329 2049105593) := by
  rw [First09Slot3Tail13]
  exact horner_step _ _ _ _ _ First09Slot3Horner14 First09Slot3Cell13
def First09Slot3Tail12 : List WideExact := (word 1607549840 0 0 0 0 0 0 0) :: First09Slot3Tail13
theorem First09Slot3Horner12 : horner PinnedGamma First09Slot3Tail12 = (word 2078026459 1496298894 562886474 70871284 251686311 1532080054 708480466 2100094465) := by
  rw [First09Slot3Tail12]
  exact horner_step _ _ _ _ _ First09Slot3Horner13 First09Slot3Cell12
def First09Slot3Tail11 : List WideExact := (word 2050715220 0 0 0 0 0 0 0) :: First09Slot3Tail12
theorem First09Slot3Horner11 : horner PinnedGamma First09Slot3Tail11 = (word 306599151 1198555632 993853291 1826696725 1521837058 1427172902 1888893549 637895147) := by
  rw [First09Slot3Tail11]
  exact horner_step _ _ _ _ _ First09Slot3Horner12 First09Slot3Cell11
def First09Slot3Tail10 : List WideExact := (word 1827557573 0 0 0 0 0 0 0) :: First09Slot3Tail11
theorem First09Slot3Horner10 : horner PinnedGamma First09Slot3Tail10 = (word 1776672563 205784512 1062142825 137369782 1315493743 591428430 1217953686 2030215038) := by
  rw [First09Slot3Tail10]
  exact horner_step _ _ _ _ _ First09Slot3Horner11 First09Slot3Cell10
def First09Slot3Tail9 : List WideExact := (word 636523224 0 0 0 0 0 0 0) :: First09Slot3Tail10
theorem First09Slot3Horner9 : horner PinnedGamma First09Slot3Tail9 = (word 372726760 1350802402 1733981971 890544135 1744735645 1842183246 1124172097 1066160382) := by
  rw [First09Slot3Tail9]
  exact horner_step _ _ _ _ _ First09Slot3Horner10 First09Slot3Cell9
def First09Slot3Tail8 : List WideExact := (word 1360404359 0 0 0 0 0 0 0) :: First09Slot3Tail9
theorem First09Slot3Horner8 : horner PinnedGamma First09Slot3Tail8 = (word 50828642 281665898 265400424 867327290 1725727814 829861815 204502498 1749748246) := by
  rw [First09Slot3Tail8]
  exact horner_step _ _ _ _ _ First09Slot3Horner9 First09Slot3Cell8
def First09Slot3Tail7 : List WideExact := (word 436894225 0 0 0 0 0 0 0) :: First09Slot3Tail8
theorem First09Slot3Horner7 : horner PinnedGamma First09Slot3Tail7 = (word 184465410 1591874205 687977000 1982900325 1751950772 1458313984 1195310948 1944901034) := by
  rw [First09Slot3Tail7]
  exact horner_step _ _ _ _ _ First09Slot3Horner8 First09Slot3Cell7
def First09Slot3Tail6 : List WideExact := (word 586193309 0 0 0 0 0 0 0) :: First09Slot3Tail7
theorem First09Slot3Horner6 : horner PinnedGamma First09Slot3Tail6 = (word 107246601 1038054193 686367398 1628952691 93680334 721300351 2029933540 1826038438) := by
  rw [First09Slot3Tail6]
  exact horner_step _ _ _ _ _ First09Slot3Horner7 First09Slot3Cell6
def First09Slot3Tail5 : List WideExact := (word 1216239352 0 0 0 0 0 0 0) :: First09Slot3Tail6
theorem First09Slot3Horner5 : horner PinnedGamma First09Slot3Tail5 = (word 1814013984 1260354667 1662187966 996240794 445007047 2094737477 372201802 306868403) := by
  rw [First09Slot3Tail5]
  exact horner_step _ _ _ _ _ First09Slot3Horner6 First09Slot3Cell5
def First09Slot3Tail4 : List WideExact := (word 1489653207 0 0 0 0 0 0 0) :: First09Slot3Tail5
theorem First09Slot3Horner4 : horner PinnedGamma First09Slot3Tail4 = (word 113103120 1940555701 977556367 1782483619 1247495994 2115095985 611520575 2116414464) := by
  rw [First09Slot3Tail4]
  exact horner_step _ _ _ _ _ First09Slot3Horner5 First09Slot3Cell4
def First09Slot3Tail3 : List WideExact := (word 1425224195 0 0 0 0 0 0 0) :: First09Slot3Tail4
theorem First09Slot3Horner3 : horner PinnedGamma First09Slot3Tail3 = (word 995775270 1276334540 1552133142 331500236 621068703 955375398 32205189 1423530168) := by
  rw [First09Slot3Tail3]
  exact horner_step _ _ _ _ _ First09Slot3Horner4 First09Slot3Cell3
def First09Slot3Tail2 : List WideExact := (word 1040976462 0 0 0 0 0 0 0) :: First09Slot3Tail3
theorem First09Slot3Horner2 : horner PinnedGamma First09Slot3Tail2 = (word 306635527 1939944097 678912057 1200210846 938644394 1279533518 1067377954 1846737205) := by
  rw [First09Slot3Tail2]
  exact horner_step _ _ _ _ _ First09Slot3Horner3 First09Slot3Cell2
def First09Slot3Tail1 : List WideExact := (word 1496427774 0 0 0 0 0 0 0) :: First09Slot3Tail2
theorem First09Slot3Horner1 : horner PinnedGamma First09Slot3Tail1 = (word 17075113 1591474687 793687997 885450322 253604764 1879288382 1320810167 1439513680) := by
  rw [First09Slot3Tail1]
  exact horner_step _ _ _ _ _ First09Slot3Horner2 First09Slot3Cell1
def First09Slot3Tail0 : List WideExact := (word 415327855 0 0 0 0 0 0 0) :: First09Slot3Tail1
theorem First09Slot3Horner0 : horner PinnedGamma First09Slot3Tail0 = (word 521607469 931084332 1629619909 1457584593 516127034 768981241 1399234069 1607648236) := by
  rw [First09Slot3Tail0]
  exact horner_step _ _ _ _ _ First09Slot3Horner1 First09Slot3Cell0
theorem First09Slot3Spine : List.ofFn First09Slot3 = First09Slot3Tail0 := by rfl
attribute [local irreducible] PinnedGamma word
theorem First09Slot3Actual : TwoFoldExtraction.batchedWord
    (LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK
      (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2) PinnedGamma
    (AspisR1.childIndex (⟨252643,by omega⟩ : Fin 262144) 3) = (word 521607469 931084332 1629619909 1457584593 516127034 768981241 1399234069 1607648236) := by
  rw [first_batched_horner,First09Word3,First09Slot3Spine,First09Slot3Horner0]
#print axioms First09Slot3Actual
end AspisRefine.PinnedArithmetic
