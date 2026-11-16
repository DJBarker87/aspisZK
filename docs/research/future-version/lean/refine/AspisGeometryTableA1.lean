import AspisGeometryTableA0

namespace AspisRefine
open AspisCircleGroupOrder AspisV8R15.ExactTowerBase

open Aeneas Aeneas.Std AspisX1 AspisV5FriBitReverse

def geometryABlock1 : List (U32 × U32) := [
  (400584953#u32,469433912#u32),
  (469433912#u32,1746898694#u32),
  (932754395#u32,1184859162#u32),
  (1184859162#u32,1214729252#u32),
  (1636215277#u32,965201017#u32),
  (965201017#u32,511268370#u32),
  (993237774#u32,289789953#u32),
  (289789953#u32,1154245873#u32),
  (1844375598#u32,1823771499#u32),
  (1823771499#u32,303108049#u32),
  (1036868259#u32,1302232773#u32),
  (1302232773#u32,1110615388#u32),
  (1489475671#u32,1590331411#u32),
  (1590331411#u32,658007976#u32),
  (271955858#u32,2011039234#u32),
  (2011039234#u32,1875527789#u32),
  (494932510#u32,292984488#u32),
  (292984488#u32,1652551137#u32),
  (1415786230#u32,1111815158#u32),
  (1111815158#u32,731697417#u32),
  (1150508049#u32,626837953#u32),
  (626837953#u32,996975598#u32),
  (317286896#u32,920117449#u32),
  (920117449#u32,1830196751#u32),
  (1935941148#u32,1205027416#u32),
  (1205027416#u32,211542499#u32),
  (809155383#u32,303944815#u32),
  (303944815#u32,1338328264#u32),
  (541880188#u32,1280134915#u32),
  (1280134915#u32,1605603459#u32),
  (1598024857#u32,1875094528#u32),
  (1875094528#u32,549458790#u32),
  (405858396#u32,413054922#u32),
  (413054922#u32,1741625251#u32),
  (1343434959#u32,1740046445#u32),
  (1740046445#u32,804048688#u32),
  (1697594322#u32,1318496168#u32),
  (1318496168#u32,449889325#u32),
  (1908257733#u32,904587623#u32),
  (904587623#u32,239225914#u32),
  (1569205000#u32,1460088186#u32),
  (1460088186#u32,578278647#u32),
  (742503567#u32,20511103#u32),
  (20511103#u32,1404980080#u32),
  (924436841#u32,179213100#u32),
  (179213100#u32,1223046806#u32),
  (776651208#u32,1692488596#u32),
  (1692488596#u32,1370832439#u32),
  (685109443#u32,308131929#u32),
  (308131929#u32,1462374204#u32),
  (1418607411#u32,1674242439#u32),
  (1674242439#u32,728876236#u32),
  (1831338762#u32,818744620#u32),
  (818744620#u32,316144885#u32),
  (136027637#u32,84984741#u32),
  (84984741#u32,2011456010#u32),
  (832857621#u32,1800803482#u32),
  (1800803482#u32,1314626026#u32),
  (1029184762#u32,1463990705#u32),
  (1463990705#u32,1118298885#u32),
  (1026246497#u32,462715637#u32),
  (462715637#u32,1121237150#u32),
  (1630230719#u32,432660073#u32),
  (432660073#u32,517252928#u32)]

theorem geometry_A_64 : circleCM (g ^ (8389632 : Int)) = (⟨400584953,469433912⟩ : CM31Exact) := by
  change circleCM (g ^ ((1024 : Int) + 8388608)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_0 geometry_power_23
  decide

theorem geometry_A_65 : circleCM (g ^ (545260544 : Int)) = (⟨469433912,1746898694⟩ : CM31Exact) := by
  change circleCM (g ^ ((8389632 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_64 geometry_power_29
  decide

theorem geometry_A_66 : circleCM (g ^ (276825088 : Int)) = (⟨932754395,1184859162⟩ : CM31Exact) := by
  change circleCM (g ^ ((8389632 : Int) + 268435456)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_64 geometry_power_28
  decide

theorem geometry_A_67 : circleCM (g ^ (813696000 : Int)) = (⟨1184859162,1214729252⟩ : CM31Exact) := by
  change circleCM (g ^ ((276825088 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_66 geometry_power_29
  decide

theorem geometry_A_68 : circleCM (g ^ (142607360 : Int)) = (⟨1636215277,965201017⟩ : CM31Exact) := by
  change circleCM (g ^ ((8389632 : Int) + 134217728)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_64 geometry_power_27
  decide

theorem geometry_A_69 : circleCM (g ^ (679478272 : Int)) = (⟨965201017,511268370⟩ : CM31Exact) := by
  change circleCM (g ^ ((142607360 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_68 geometry_power_29
  decide

theorem geometry_A_70 : circleCM (g ^ (411042816 : Int)) = (⟨993237774,289789953⟩ : CM31Exact) := by
  change circleCM (g ^ ((142607360 : Int) + 268435456)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_68 geometry_power_28
  decide

theorem geometry_A_71 : circleCM (g ^ (947913728 : Int)) = (⟨289789953,1154245873⟩ : CM31Exact) := by
  change circleCM (g ^ ((411042816 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_70 geometry_power_29
  decide

theorem geometry_A_72 : circleCM (g ^ (75498496 : Int)) = (⟨1844375598,1823771499⟩ : CM31Exact) := by
  change circleCM (g ^ ((8389632 : Int) + 67108864)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_64 geometry_power_26
  decide

theorem geometry_A_73 : circleCM (g ^ (612369408 : Int)) = (⟨1823771499,303108049⟩ : CM31Exact) := by
  change circleCM (g ^ ((75498496 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_72 geometry_power_29
  decide

theorem geometry_A_74 : circleCM (g ^ (343933952 : Int)) = (⟨1036868259,1302232773⟩ : CM31Exact) := by
  change circleCM (g ^ ((75498496 : Int) + 268435456)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_72 geometry_power_28
  decide

theorem geometry_A_75 : circleCM (g ^ (880804864 : Int)) = (⟨1302232773,1110615388⟩ : CM31Exact) := by
  change circleCM (g ^ ((343933952 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_74 geometry_power_29
  decide

theorem geometry_A_76 : circleCM (g ^ (209716224 : Int)) = (⟨1489475671,1590331411⟩ : CM31Exact) := by
  change circleCM (g ^ ((75498496 : Int) + 134217728)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_72 geometry_power_27
  decide

theorem geometry_A_77 : circleCM (g ^ (746587136 : Int)) = (⟨1590331411,658007976⟩ : CM31Exact) := by
  change circleCM (g ^ ((209716224 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_76 geometry_power_29
  decide

theorem geometry_A_78 : circleCM (g ^ (478151680 : Int)) = (⟨271955858,2011039234⟩ : CM31Exact) := by
  change circleCM (g ^ ((209716224 : Int) + 268435456)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_76 geometry_power_28
  decide

theorem geometry_A_79 : circleCM (g ^ (1015022592 : Int)) = (⟨2011039234,1875527789⟩ : CM31Exact) := by
  change circleCM (g ^ ((478151680 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_78 geometry_power_29
  decide

theorem geometry_A_80 : circleCM (g ^ (41944064 : Int)) = (⟨494932510,292984488⟩ : CM31Exact) := by
  change circleCM (g ^ ((8389632 : Int) + 33554432)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_64 geometry_power_25
  decide

theorem geometry_A_81 : circleCM (g ^ (578814976 : Int)) = (⟨292984488,1652551137⟩ : CM31Exact) := by
  change circleCM (g ^ ((41944064 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_80 geometry_power_29
  decide

theorem geometry_A_82 : circleCM (g ^ (310379520 : Int)) = (⟨1415786230,1111815158⟩ : CM31Exact) := by
  change circleCM (g ^ ((41944064 : Int) + 268435456)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_80 geometry_power_28
  decide

theorem geometry_A_83 : circleCM (g ^ (847250432 : Int)) = (⟨1111815158,731697417⟩ : CM31Exact) := by
  change circleCM (g ^ ((310379520 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_82 geometry_power_29
  decide

theorem geometry_A_84 : circleCM (g ^ (176161792 : Int)) = (⟨1150508049,626837953⟩ : CM31Exact) := by
  change circleCM (g ^ ((41944064 : Int) + 134217728)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_80 geometry_power_27
  decide

theorem geometry_A_85 : circleCM (g ^ (713032704 : Int)) = (⟨626837953,996975598⟩ : CM31Exact) := by
  change circleCM (g ^ ((176161792 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_84 geometry_power_29
  decide

theorem geometry_A_86 : circleCM (g ^ (444597248 : Int)) = (⟨317286896,920117449⟩ : CM31Exact) := by
  change circleCM (g ^ ((176161792 : Int) + 268435456)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_84 geometry_power_28
  decide

theorem geometry_A_87 : circleCM (g ^ (981468160 : Int)) = (⟨920117449,1830196751⟩ : CM31Exact) := by
  change circleCM (g ^ ((444597248 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_86 geometry_power_29
  decide

theorem geometry_A_88 : circleCM (g ^ (109052928 : Int)) = (⟨1935941148,1205027416⟩ : CM31Exact) := by
  change circleCM (g ^ ((41944064 : Int) + 67108864)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_80 geometry_power_26
  decide

theorem geometry_A_89 : circleCM (g ^ (645923840 : Int)) = (⟨1205027416,211542499⟩ : CM31Exact) := by
  change circleCM (g ^ ((109052928 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_88 geometry_power_29
  decide

theorem geometry_A_90 : circleCM (g ^ (377488384 : Int)) = (⟨809155383,303944815⟩ : CM31Exact) := by
  change circleCM (g ^ ((109052928 : Int) + 268435456)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_88 geometry_power_28
  decide

theorem geometry_A_91 : circleCM (g ^ (914359296 : Int)) = (⟨303944815,1338328264⟩ : CM31Exact) := by
  change circleCM (g ^ ((377488384 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_90 geometry_power_29
  decide

theorem geometry_A_92 : circleCM (g ^ (243270656 : Int)) = (⟨541880188,1280134915⟩ : CM31Exact) := by
  change circleCM (g ^ ((109052928 : Int) + 134217728)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_88 geometry_power_27
  decide

theorem geometry_A_93 : circleCM (g ^ (780141568 : Int)) = (⟨1280134915,1605603459⟩ : CM31Exact) := by
  change circleCM (g ^ ((243270656 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_92 geometry_power_29
  decide

theorem geometry_A_94 : circleCM (g ^ (511706112 : Int)) = (⟨1598024857,1875094528⟩ : CM31Exact) := by
  change circleCM (g ^ ((243270656 : Int) + 268435456)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_92 geometry_power_28
  decide

theorem geometry_A_95 : circleCM (g ^ (1048577024 : Int)) = (⟨1875094528,549458790⟩ : CM31Exact) := by
  change circleCM (g ^ ((511706112 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_94 geometry_power_29
  decide

theorem geometry_A_96 : circleCM (g ^ (25166848 : Int)) = (⟨405858396,413054922⟩ : CM31Exact) := by
  change circleCM (g ^ ((8389632 : Int) + 16777216)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_64 geometry_power_24
  decide

theorem geometry_A_97 : circleCM (g ^ (562037760 : Int)) = (⟨413054922,1741625251⟩ : CM31Exact) := by
  change circleCM (g ^ ((25166848 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_96 geometry_power_29
  decide

theorem geometry_A_98 : circleCM (g ^ (293602304 : Int)) = (⟨1343434959,1740046445⟩ : CM31Exact) := by
  change circleCM (g ^ ((25166848 : Int) + 268435456)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_96 geometry_power_28
  decide

theorem geometry_A_99 : circleCM (g ^ (830473216 : Int)) = (⟨1740046445,804048688⟩ : CM31Exact) := by
  change circleCM (g ^ ((293602304 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_98 geometry_power_29
  decide

theorem geometry_A_100 : circleCM (g ^ (159384576 : Int)) = (⟨1697594322,1318496168⟩ : CM31Exact) := by
  change circleCM (g ^ ((25166848 : Int) + 134217728)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_96 geometry_power_27
  decide

theorem geometry_A_101 : circleCM (g ^ (696255488 : Int)) = (⟨1318496168,449889325⟩ : CM31Exact) := by
  change circleCM (g ^ ((159384576 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_100 geometry_power_29
  decide

theorem geometry_A_102 : circleCM (g ^ (427820032 : Int)) = (⟨1908257733,904587623⟩ : CM31Exact) := by
  change circleCM (g ^ ((159384576 : Int) + 268435456)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_100 geometry_power_28
  decide

theorem geometry_A_103 : circleCM (g ^ (964690944 : Int)) = (⟨904587623,239225914⟩ : CM31Exact) := by
  change circleCM (g ^ ((427820032 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_102 geometry_power_29
  decide

theorem geometry_A_104 : circleCM (g ^ (92275712 : Int)) = (⟨1569205000,1460088186⟩ : CM31Exact) := by
  change circleCM (g ^ ((25166848 : Int) + 67108864)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_96 geometry_power_26
  decide

theorem geometry_A_105 : circleCM (g ^ (629146624 : Int)) = (⟨1460088186,578278647⟩ : CM31Exact) := by
  change circleCM (g ^ ((92275712 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_104 geometry_power_29
  decide

theorem geometry_A_106 : circleCM (g ^ (360711168 : Int)) = (⟨742503567,20511103⟩ : CM31Exact) := by
  change circleCM (g ^ ((92275712 : Int) + 268435456)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_104 geometry_power_28
  decide

theorem geometry_A_107 : circleCM (g ^ (897582080 : Int)) = (⟨20511103,1404980080⟩ : CM31Exact) := by
  change circleCM (g ^ ((360711168 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_106 geometry_power_29
  decide

theorem geometry_A_108 : circleCM (g ^ (226493440 : Int)) = (⟨924436841,179213100⟩ : CM31Exact) := by
  change circleCM (g ^ ((92275712 : Int) + 134217728)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_104 geometry_power_27
  decide

theorem geometry_A_109 : circleCM (g ^ (763364352 : Int)) = (⟨179213100,1223046806⟩ : CM31Exact) := by
  change circleCM (g ^ ((226493440 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_108 geometry_power_29
  decide

theorem geometry_A_110 : circleCM (g ^ (494928896 : Int)) = (⟨776651208,1692488596⟩ : CM31Exact) := by
  change circleCM (g ^ ((226493440 : Int) + 268435456)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_108 geometry_power_28
  decide

theorem geometry_A_111 : circleCM (g ^ (1031799808 : Int)) = (⟨1692488596,1370832439⟩ : CM31Exact) := by
  change circleCM (g ^ ((494928896 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_110 geometry_power_29
  decide

theorem geometry_A_112 : circleCM (g ^ (58721280 : Int)) = (⟨685109443,308131929⟩ : CM31Exact) := by
  change circleCM (g ^ ((25166848 : Int) + 33554432)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_96 geometry_power_25
  decide

theorem geometry_A_113 : circleCM (g ^ (595592192 : Int)) = (⟨308131929,1462374204⟩ : CM31Exact) := by
  change circleCM (g ^ ((58721280 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_112 geometry_power_29
  decide

theorem geometry_A_114 : circleCM (g ^ (327156736 : Int)) = (⟨1418607411,1674242439⟩ : CM31Exact) := by
  change circleCM (g ^ ((58721280 : Int) + 268435456)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_112 geometry_power_28
  decide

theorem geometry_A_115 : circleCM (g ^ (864027648 : Int)) = (⟨1674242439,728876236⟩ : CM31Exact) := by
  change circleCM (g ^ ((327156736 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_114 geometry_power_29
  decide

theorem geometry_A_116 : circleCM (g ^ (192939008 : Int)) = (⟨1831338762,818744620⟩ : CM31Exact) := by
  change circleCM (g ^ ((58721280 : Int) + 134217728)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_112 geometry_power_27
  decide

theorem geometry_A_117 : circleCM (g ^ (729809920 : Int)) = (⟨818744620,316144885⟩ : CM31Exact) := by
  change circleCM (g ^ ((192939008 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_116 geometry_power_29
  decide

theorem geometry_A_118 : circleCM (g ^ (461374464 : Int)) = (⟨136027637,84984741⟩ : CM31Exact) := by
  change circleCM (g ^ ((192939008 : Int) + 268435456)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_116 geometry_power_28
  decide

theorem geometry_A_119 : circleCM (g ^ (998245376 : Int)) = (⟨84984741,2011456010⟩ : CM31Exact) := by
  change circleCM (g ^ ((461374464 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_118 geometry_power_29
  decide

theorem geometry_A_120 : circleCM (g ^ (125830144 : Int)) = (⟨832857621,1800803482⟩ : CM31Exact) := by
  change circleCM (g ^ ((58721280 : Int) + 67108864)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_112 geometry_power_26
  decide

theorem geometry_A_121 : circleCM (g ^ (662701056 : Int)) = (⟨1800803482,1314626026⟩ : CM31Exact) := by
  change circleCM (g ^ ((125830144 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_120 geometry_power_29
  decide

theorem geometry_A_122 : circleCM (g ^ (394265600 : Int)) = (⟨1029184762,1463990705⟩ : CM31Exact) := by
  change circleCM (g ^ ((125830144 : Int) + 268435456)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_120 geometry_power_28
  decide

theorem geometry_A_123 : circleCM (g ^ (931136512 : Int)) = (⟨1463990705,1118298885⟩ : CM31Exact) := by
  change circleCM (g ^ ((394265600 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_122 geometry_power_29
  decide

theorem geometry_A_124 : circleCM (g ^ (260047872 : Int)) = (⟨1026246497,462715637⟩ : CM31Exact) := by
  change circleCM (g ^ ((125830144 : Int) + 134217728)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_120 geometry_power_27
  decide

theorem geometry_A_125 : circleCM (g ^ (796918784 : Int)) = (⟨462715637,1121237150⟩ : CM31Exact) := by
  change circleCM (g ^ ((260047872 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_124 geometry_power_29
  decide

theorem geometry_A_126 : circleCM (g ^ (528483328 : Int)) = (⟨1630230719,432660073⟩ : CM31Exact) := by
  change circleCM (g ^ ((260047872 : Int) + 268435456)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_124 geometry_power_28
  decide

theorem geometry_A_127 : circleCM (g ^ (1065354240 : Int)) = (⟨432660073,517252928⟩ : CM31Exact) := by
  change circleCM (g ^ ((528483328 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_126 geometry_power_29
  decide

theorem geometryABlock1_certificate (j : Fin 64) :
    CanonCM31 (geometryRawCM (geometryABlock1[j.val]' (by change j.val < 64; exact j.isLt))) ∧
    absCM31 (geometryRawCM (geometryABlock1[j.val]' (by change j.val < 64; exact j.isLt))) =
      circleCM (g ^ (1024 + 2097152 * (reverseBits 9 (64 + j.val) : Int))) := by
  rcases j with ⟨j,hj⟩
  interval_cases j
  all_goals simp only [geometryABlock1, List.getElem_cons_zero, List.getElem_cons_succ]
  · constructor
    · change 400584953 < 2147483647 ∧ 469433912 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (64 + 0) : Int)) = 8389632 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_64.symm
  · constructor
    · change 469433912 < 2147483647 ∧ 1746898694 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (64 + 1) : Int)) = 545260544 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_65.symm
  · constructor
    · change 932754395 < 2147483647 ∧ 1184859162 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (64 + 2) : Int)) = 276825088 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_66.symm
  · constructor
    · change 1184859162 < 2147483647 ∧ 1214729252 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (64 + 3) : Int)) = 813696000 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_67.symm
  · constructor
    · change 1636215277 < 2147483647 ∧ 965201017 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (64 + 4) : Int)) = 142607360 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_68.symm
  · constructor
    · change 965201017 < 2147483647 ∧ 511268370 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (64 + 5) : Int)) = 679478272 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_69.symm
  · constructor
    · change 993237774 < 2147483647 ∧ 289789953 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (64 + 6) : Int)) = 411042816 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_70.symm
  · constructor
    · change 289789953 < 2147483647 ∧ 1154245873 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (64 + 7) : Int)) = 947913728 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_71.symm
  · constructor
    · change 1844375598 < 2147483647 ∧ 1823771499 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (64 + 8) : Int)) = 75498496 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_72.symm
  · constructor
    · change 1823771499 < 2147483647 ∧ 303108049 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (64 + 9) : Int)) = 612369408 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_73.symm
  · constructor
    · change 1036868259 < 2147483647 ∧ 1302232773 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (64 + 10) : Int)) = 343933952 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_74.symm
  · constructor
    · change 1302232773 < 2147483647 ∧ 1110615388 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (64 + 11) : Int)) = 880804864 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_75.symm
  · constructor
    · change 1489475671 < 2147483647 ∧ 1590331411 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (64 + 12) : Int)) = 209716224 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_76.symm
  · constructor
    · change 1590331411 < 2147483647 ∧ 658007976 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (64 + 13) : Int)) = 746587136 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_77.symm
  · constructor
    · change 271955858 < 2147483647 ∧ 2011039234 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (64 + 14) : Int)) = 478151680 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_78.symm
  · constructor
    · change 2011039234 < 2147483647 ∧ 1875527789 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (64 + 15) : Int)) = 1015022592 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_79.symm
  · constructor
    · change 494932510 < 2147483647 ∧ 292984488 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (64 + 16) : Int)) = 41944064 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_80.symm
  · constructor
    · change 292984488 < 2147483647 ∧ 1652551137 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (64 + 17) : Int)) = 578814976 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_81.symm
  · constructor
    · change 1415786230 < 2147483647 ∧ 1111815158 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (64 + 18) : Int)) = 310379520 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_82.symm
  · constructor
    · change 1111815158 < 2147483647 ∧ 731697417 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (64 + 19) : Int)) = 847250432 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_83.symm
  · constructor
    · change 1150508049 < 2147483647 ∧ 626837953 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (64 + 20) : Int)) = 176161792 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_84.symm
  · constructor
    · change 626837953 < 2147483647 ∧ 996975598 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (64 + 21) : Int)) = 713032704 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_85.symm
  · constructor
    · change 317286896 < 2147483647 ∧ 920117449 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (64 + 22) : Int)) = 444597248 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_86.symm
  · constructor
    · change 920117449 < 2147483647 ∧ 1830196751 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (64 + 23) : Int)) = 981468160 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_87.symm
  · constructor
    · change 1935941148 < 2147483647 ∧ 1205027416 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (64 + 24) : Int)) = 109052928 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_88.symm
  · constructor
    · change 1205027416 < 2147483647 ∧ 211542499 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (64 + 25) : Int)) = 645923840 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_89.symm
  · constructor
    · change 809155383 < 2147483647 ∧ 303944815 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (64 + 26) : Int)) = 377488384 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_90.symm
  · constructor
    · change 303944815 < 2147483647 ∧ 1338328264 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (64 + 27) : Int)) = 914359296 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_91.symm
  · constructor
    · change 541880188 < 2147483647 ∧ 1280134915 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (64 + 28) : Int)) = 243270656 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_92.symm
  · constructor
    · change 1280134915 < 2147483647 ∧ 1605603459 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (64 + 29) : Int)) = 780141568 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_93.symm
  · constructor
    · change 1598024857 < 2147483647 ∧ 1875094528 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (64 + 30) : Int)) = 511706112 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_94.symm
  · constructor
    · change 1875094528 < 2147483647 ∧ 549458790 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (64 + 31) : Int)) = 1048577024 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_95.symm
  · constructor
    · change 405858396 < 2147483647 ∧ 413054922 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (64 + 32) : Int)) = 25166848 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_96.symm
  · constructor
    · change 413054922 < 2147483647 ∧ 1741625251 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (64 + 33) : Int)) = 562037760 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_97.symm
  · constructor
    · change 1343434959 < 2147483647 ∧ 1740046445 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (64 + 34) : Int)) = 293602304 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_98.symm
  · constructor
    · change 1740046445 < 2147483647 ∧ 804048688 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (64 + 35) : Int)) = 830473216 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_99.symm
  · constructor
    · change 1697594322 < 2147483647 ∧ 1318496168 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (64 + 36) : Int)) = 159384576 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_100.symm
  · constructor
    · change 1318496168 < 2147483647 ∧ 449889325 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (64 + 37) : Int)) = 696255488 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_101.symm
  · constructor
    · change 1908257733 < 2147483647 ∧ 904587623 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (64 + 38) : Int)) = 427820032 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_102.symm
  · constructor
    · change 904587623 < 2147483647 ∧ 239225914 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (64 + 39) : Int)) = 964690944 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_103.symm
  · constructor
    · change 1569205000 < 2147483647 ∧ 1460088186 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (64 + 40) : Int)) = 92275712 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_104.symm
  · constructor
    · change 1460088186 < 2147483647 ∧ 578278647 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (64 + 41) : Int)) = 629146624 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_105.symm
  · constructor
    · change 742503567 < 2147483647 ∧ 20511103 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (64 + 42) : Int)) = 360711168 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_106.symm
  · constructor
    · change 20511103 < 2147483647 ∧ 1404980080 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (64 + 43) : Int)) = 897582080 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_107.symm
  · constructor
    · change 924436841 < 2147483647 ∧ 179213100 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (64 + 44) : Int)) = 226493440 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_108.symm
  · constructor
    · change 179213100 < 2147483647 ∧ 1223046806 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (64 + 45) : Int)) = 763364352 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_109.symm
  · constructor
    · change 776651208 < 2147483647 ∧ 1692488596 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (64 + 46) : Int)) = 494928896 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_110.symm
  · constructor
    · change 1692488596 < 2147483647 ∧ 1370832439 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (64 + 47) : Int)) = 1031799808 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_111.symm
  · constructor
    · change 685109443 < 2147483647 ∧ 308131929 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (64 + 48) : Int)) = 58721280 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_112.symm
  · constructor
    · change 308131929 < 2147483647 ∧ 1462374204 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (64 + 49) : Int)) = 595592192 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_113.symm
  · constructor
    · change 1418607411 < 2147483647 ∧ 1674242439 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (64 + 50) : Int)) = 327156736 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_114.symm
  · constructor
    · change 1674242439 < 2147483647 ∧ 728876236 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (64 + 51) : Int)) = 864027648 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_115.symm
  · constructor
    · change 1831338762 < 2147483647 ∧ 818744620 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (64 + 52) : Int)) = 192939008 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_116.symm
  · constructor
    · change 818744620 < 2147483647 ∧ 316144885 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (64 + 53) : Int)) = 729809920 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_117.symm
  · constructor
    · change 136027637 < 2147483647 ∧ 84984741 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (64 + 54) : Int)) = 461374464 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_118.symm
  · constructor
    · change 84984741 < 2147483647 ∧ 2011456010 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (64 + 55) : Int)) = 998245376 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_119.symm
  · constructor
    · change 832857621 < 2147483647 ∧ 1800803482 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (64 + 56) : Int)) = 125830144 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_120.symm
  · constructor
    · change 1800803482 < 2147483647 ∧ 1314626026 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (64 + 57) : Int)) = 662701056 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_121.symm
  · constructor
    · change 1029184762 < 2147483647 ∧ 1463990705 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (64 + 58) : Int)) = 394265600 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_122.symm
  · constructor
    · change 1463990705 < 2147483647 ∧ 1118298885 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (64 + 59) : Int)) = 931136512 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_123.symm
  · constructor
    · change 1026246497 < 2147483647 ∧ 462715637 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (64 + 60) : Int)) = 260047872 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_124.symm
  · constructor
    · change 462715637 < 2147483647 ∧ 1121237150 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (64 + 61) : Int)) = 796918784 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_125.symm
  · constructor
    · change 1630230719 < 2147483647 ∧ 432660073 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (64 + 62) : Int)) = 528483328 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_126.symm
  · constructor
    · change 432660073 < 2147483647 ∧ 517252928 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (64 + 63) : Int)) = 1065354240 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_127.symm

#print axioms geometry_A_64
#print axioms geometry_A_65
#print axioms geometry_A_66
#print axioms geometry_A_67
#print axioms geometry_A_68
#print axioms geometry_A_69
#print axioms geometry_A_70
#print axioms geometry_A_71
#print axioms geometry_A_72
#print axioms geometry_A_73
#print axioms geometry_A_74
#print axioms geometry_A_75
#print axioms geometry_A_76
#print axioms geometry_A_77
#print axioms geometry_A_78
#print axioms geometry_A_79
#print axioms geometry_A_80
#print axioms geometry_A_81
#print axioms geometry_A_82
#print axioms geometry_A_83
#print axioms geometry_A_84
#print axioms geometry_A_85
#print axioms geometry_A_86
#print axioms geometry_A_87
#print axioms geometry_A_88
#print axioms geometry_A_89
#print axioms geometry_A_90
#print axioms geometry_A_91
#print axioms geometry_A_92
#print axioms geometry_A_93
#print axioms geometry_A_94
#print axioms geometry_A_95
#print axioms geometry_A_96
#print axioms geometry_A_97
#print axioms geometry_A_98
#print axioms geometry_A_99
#print axioms geometry_A_100
#print axioms geometry_A_101
#print axioms geometry_A_102
#print axioms geometry_A_103
#print axioms geometry_A_104
#print axioms geometry_A_105
#print axioms geometry_A_106
#print axioms geometry_A_107
#print axioms geometry_A_108
#print axioms geometry_A_109
#print axioms geometry_A_110
#print axioms geometry_A_111
#print axioms geometry_A_112
#print axioms geometry_A_113
#print axioms geometry_A_114
#print axioms geometry_A_115
#print axioms geometry_A_116
#print axioms geometry_A_117
#print axioms geometry_A_118
#print axioms geometry_A_119
#print axioms geometry_A_120
#print axioms geometry_A_121
#print axioms geometry_A_122
#print axioms geometry_A_123
#print axioms geometry_A_124
#print axioms geometry_A_125
#print axioms geometry_A_126
#print axioms geometry_A_127
#print axioms geometryABlock1_certificate
end AspisRefine
