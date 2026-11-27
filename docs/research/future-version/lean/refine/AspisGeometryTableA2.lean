import AspisGeometryTableA1

namespace AspisRefine
open AspisCircleGroupOrder AspisV8R15.ExactTowerBase

open Aeneas Aeneas.Std AspisX1 AspisV5FriBitReverse

def geometryABlock2 : List (U32 × U32) := [
  (789199007#u32,265368403#u32),
  (265368403#u32,1358284640#u32),
  (905527003#u32,2103042246#u32),
  (2103042246#u32,1241956644#u32),
  (966963960#u32,791773240#u32),
  (791773240#u32,1180519687#u32),
  (429418708#u32,1721759118#u32),
  (1721759118#u32,1718064939#u32),
  (226919109#u32,591805476#u32),
  (591805476#u32,1920564538#u32),
  (1601482956#u32,1555011007#u32),
  (1555011007#u32,546000691#u32),
  (925678133#u32,1851895798#u32),
  (1851895798#u32,1221805514#u32),
  (890643854#u32,2061547316#u32),
  (2061547316#u32,1256839793#u32),
  (2045776109#u32,764411913#u32),
  (764411913#u32,101707538#u32),
  (142321536#u32,2005775263#u32),
  (2005775263#u32,2005162111#u32),
  (852511271#u32,383685221#u32),
  (383685221#u32,1294972376#u32),
  (1850100142#u32,606004238#u32),
  (606004238#u32,297383505#u32),
  (1988413837#u32,422428418#u32),
  (422428418#u32,159069810#u32),
  (1145573298#u32,2059018920#u32),
  (2059018920#u32,1001910349#u32),
  (1024200565#u32,2131726269#u32),
  (2131726269#u32,1123283082#u32),
  (1335475227#u32,1076118019#u32),
  (1076118019#u32,812008420#u32),
  (430897376#u32,660937846#u32),
  (660937846#u32,1716586271#u32),
  (178995476#u32,298519990#u32),
  (298519990#u32,1968488171#u32),
  (1413092576#u32,2009537990#u32),
  (2009537990#u32,734391071#u32),
  (424922113#u32,74654605#u32),
  (74654605#u32,1722561534#u32),
  (665291814#u32,184778403#u32),
  (184778403#u32,1482191833#u32),
  (90485419#u32,2034131803#u32),
  (2034131803#u32,2056998228#u32),
  (1608154088#u32,833338502#u32),
  (833338502#u32,539329559#u32),
  (473403782#u32,542036433#u32),
  (542036433#u32,1674079865#u32),
  (955512264#u32,573921543#u32),
  (573921543#u32,1191971383#u32),
  (661117737#u32,832530753#u32),
  (832530753#u32,1486365910#u32),
  (251387545#u32,585003076#u32),
  (585003076#u32,1896096102#u32),
  (661565914#u32,1221956578#u32),
  (1221956578#u32,1485917733#u32),
  (420922661#u32,1190171598#u32),
  (1190171598#u32,1726560986#u32),
  (746184711#u32,1733602777#u32),
  (1733602777#u32,1401298936#u32),
  (1717922210#u32,1653599957#u32),
  (1653599957#u32,429561437#u32),
  (742148341#u32,1117355050#u32),
  (1117355050#u32,1405335306#u32)]

theorem geometry_A_128 : circleCM (g ^ (4195328 : Int)) = (⟨789199007,265368403⟩ : CM31Exact) := by
  change circleCM (g ^ ((1024 : Int) + 4194304)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_0 geometry_power_22
  decide

theorem geometry_A_129 : circleCM (g ^ (541066240 : Int)) = (⟨265368403,1358284640⟩ : CM31Exact) := by
  change circleCM (g ^ ((4195328 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_128 geometry_power_29
  decide

theorem geometry_A_130 : circleCM (g ^ (272630784 : Int)) = (⟨905527003,2103042246⟩ : CM31Exact) := by
  change circleCM (g ^ ((4195328 : Int) + 268435456)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_128 geometry_power_28
  decide

theorem geometry_A_131 : circleCM (g ^ (809501696 : Int)) = (⟨2103042246,1241956644⟩ : CM31Exact) := by
  change circleCM (g ^ ((272630784 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_130 geometry_power_29
  decide

theorem geometry_A_132 : circleCM (g ^ (138413056 : Int)) = (⟨966963960,791773240⟩ : CM31Exact) := by
  change circleCM (g ^ ((4195328 : Int) + 134217728)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_128 geometry_power_27
  decide

theorem geometry_A_133 : circleCM (g ^ (675283968 : Int)) = (⟨791773240,1180519687⟩ : CM31Exact) := by
  change circleCM (g ^ ((138413056 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_132 geometry_power_29
  decide

theorem geometry_A_134 : circleCM (g ^ (406848512 : Int)) = (⟨429418708,1721759118⟩ : CM31Exact) := by
  change circleCM (g ^ ((138413056 : Int) + 268435456)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_132 geometry_power_28
  decide

theorem geometry_A_135 : circleCM (g ^ (943719424 : Int)) = (⟨1721759118,1718064939⟩ : CM31Exact) := by
  change circleCM (g ^ ((406848512 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_134 geometry_power_29
  decide

theorem geometry_A_136 : circleCM (g ^ (71304192 : Int)) = (⟨226919109,591805476⟩ : CM31Exact) := by
  change circleCM (g ^ ((4195328 : Int) + 67108864)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_128 geometry_power_26
  decide

theorem geometry_A_137 : circleCM (g ^ (608175104 : Int)) = (⟨591805476,1920564538⟩ : CM31Exact) := by
  change circleCM (g ^ ((71304192 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_136 geometry_power_29
  decide

theorem geometry_A_138 : circleCM (g ^ (339739648 : Int)) = (⟨1601482956,1555011007⟩ : CM31Exact) := by
  change circleCM (g ^ ((71304192 : Int) + 268435456)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_136 geometry_power_28
  decide

theorem geometry_A_139 : circleCM (g ^ (876610560 : Int)) = (⟨1555011007,546000691⟩ : CM31Exact) := by
  change circleCM (g ^ ((339739648 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_138 geometry_power_29
  decide

theorem geometry_A_140 : circleCM (g ^ (205521920 : Int)) = (⟨925678133,1851895798⟩ : CM31Exact) := by
  change circleCM (g ^ ((71304192 : Int) + 134217728)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_136 geometry_power_27
  decide

theorem geometry_A_141 : circleCM (g ^ (742392832 : Int)) = (⟨1851895798,1221805514⟩ : CM31Exact) := by
  change circleCM (g ^ ((205521920 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_140 geometry_power_29
  decide

theorem geometry_A_142 : circleCM (g ^ (473957376 : Int)) = (⟨890643854,2061547316⟩ : CM31Exact) := by
  change circleCM (g ^ ((205521920 : Int) + 268435456)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_140 geometry_power_28
  decide

theorem geometry_A_143 : circleCM (g ^ (1010828288 : Int)) = (⟨2061547316,1256839793⟩ : CM31Exact) := by
  change circleCM (g ^ ((473957376 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_142 geometry_power_29
  decide

theorem geometry_A_144 : circleCM (g ^ (37749760 : Int)) = (⟨2045776109,764411913⟩ : CM31Exact) := by
  change circleCM (g ^ ((4195328 : Int) + 33554432)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_128 geometry_power_25
  decide

theorem geometry_A_145 : circleCM (g ^ (574620672 : Int)) = (⟨764411913,101707538⟩ : CM31Exact) := by
  change circleCM (g ^ ((37749760 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_144 geometry_power_29
  decide

theorem geometry_A_146 : circleCM (g ^ (306185216 : Int)) = (⟨142321536,2005775263⟩ : CM31Exact) := by
  change circleCM (g ^ ((37749760 : Int) + 268435456)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_144 geometry_power_28
  decide

theorem geometry_A_147 : circleCM (g ^ (843056128 : Int)) = (⟨2005775263,2005162111⟩ : CM31Exact) := by
  change circleCM (g ^ ((306185216 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_146 geometry_power_29
  decide

theorem geometry_A_148 : circleCM (g ^ (171967488 : Int)) = (⟨852511271,383685221⟩ : CM31Exact) := by
  change circleCM (g ^ ((37749760 : Int) + 134217728)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_144 geometry_power_27
  decide

theorem geometry_A_149 : circleCM (g ^ (708838400 : Int)) = (⟨383685221,1294972376⟩ : CM31Exact) := by
  change circleCM (g ^ ((171967488 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_148 geometry_power_29
  decide

theorem geometry_A_150 : circleCM (g ^ (440402944 : Int)) = (⟨1850100142,606004238⟩ : CM31Exact) := by
  change circleCM (g ^ ((171967488 : Int) + 268435456)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_148 geometry_power_28
  decide

theorem geometry_A_151 : circleCM (g ^ (977273856 : Int)) = (⟨606004238,297383505⟩ : CM31Exact) := by
  change circleCM (g ^ ((440402944 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_150 geometry_power_29
  decide

theorem geometry_A_152 : circleCM (g ^ (104858624 : Int)) = (⟨1988413837,422428418⟩ : CM31Exact) := by
  change circleCM (g ^ ((37749760 : Int) + 67108864)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_144 geometry_power_26
  decide

theorem geometry_A_153 : circleCM (g ^ (641729536 : Int)) = (⟨422428418,159069810⟩ : CM31Exact) := by
  change circleCM (g ^ ((104858624 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_152 geometry_power_29
  decide

theorem geometry_A_154 : circleCM (g ^ (373294080 : Int)) = (⟨1145573298,2059018920⟩ : CM31Exact) := by
  change circleCM (g ^ ((104858624 : Int) + 268435456)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_152 geometry_power_28
  decide

theorem geometry_A_155 : circleCM (g ^ (910164992 : Int)) = (⟨2059018920,1001910349⟩ : CM31Exact) := by
  change circleCM (g ^ ((373294080 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_154 geometry_power_29
  decide

theorem geometry_A_156 : circleCM (g ^ (239076352 : Int)) = (⟨1024200565,2131726269⟩ : CM31Exact) := by
  change circleCM (g ^ ((104858624 : Int) + 134217728)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_152 geometry_power_27
  decide

theorem geometry_A_157 : circleCM (g ^ (775947264 : Int)) = (⟨2131726269,1123283082⟩ : CM31Exact) := by
  change circleCM (g ^ ((239076352 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_156 geometry_power_29
  decide

theorem geometry_A_158 : circleCM (g ^ (507511808 : Int)) = (⟨1335475227,1076118019⟩ : CM31Exact) := by
  change circleCM (g ^ ((239076352 : Int) + 268435456)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_156 geometry_power_28
  decide

theorem geometry_A_159 : circleCM (g ^ (1044382720 : Int)) = (⟨1076118019,812008420⟩ : CM31Exact) := by
  change circleCM (g ^ ((507511808 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_158 geometry_power_29
  decide

theorem geometry_A_160 : circleCM (g ^ (20972544 : Int)) = (⟨430897376,660937846⟩ : CM31Exact) := by
  change circleCM (g ^ ((4195328 : Int) + 16777216)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_128 geometry_power_24
  decide

theorem geometry_A_161 : circleCM (g ^ (557843456 : Int)) = (⟨660937846,1716586271⟩ : CM31Exact) := by
  change circleCM (g ^ ((20972544 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_160 geometry_power_29
  decide

theorem geometry_A_162 : circleCM (g ^ (289408000 : Int)) = (⟨178995476,298519990⟩ : CM31Exact) := by
  change circleCM (g ^ ((20972544 : Int) + 268435456)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_160 geometry_power_28
  decide

theorem geometry_A_163 : circleCM (g ^ (826278912 : Int)) = (⟨298519990,1968488171⟩ : CM31Exact) := by
  change circleCM (g ^ ((289408000 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_162 geometry_power_29
  decide

theorem geometry_A_164 : circleCM (g ^ (155190272 : Int)) = (⟨1413092576,2009537990⟩ : CM31Exact) := by
  change circleCM (g ^ ((20972544 : Int) + 134217728)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_160 geometry_power_27
  decide

theorem geometry_A_165 : circleCM (g ^ (692061184 : Int)) = (⟨2009537990,734391071⟩ : CM31Exact) := by
  change circleCM (g ^ ((155190272 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_164 geometry_power_29
  decide

theorem geometry_A_166 : circleCM (g ^ (423625728 : Int)) = (⟨424922113,74654605⟩ : CM31Exact) := by
  change circleCM (g ^ ((155190272 : Int) + 268435456)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_164 geometry_power_28
  decide

theorem geometry_A_167 : circleCM (g ^ (960496640 : Int)) = (⟨74654605,1722561534⟩ : CM31Exact) := by
  change circleCM (g ^ ((423625728 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_166 geometry_power_29
  decide

theorem geometry_A_168 : circleCM (g ^ (88081408 : Int)) = (⟨665291814,184778403⟩ : CM31Exact) := by
  change circleCM (g ^ ((20972544 : Int) + 67108864)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_160 geometry_power_26
  decide

theorem geometry_A_169 : circleCM (g ^ (624952320 : Int)) = (⟨184778403,1482191833⟩ : CM31Exact) := by
  change circleCM (g ^ ((88081408 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_168 geometry_power_29
  decide

theorem geometry_A_170 : circleCM (g ^ (356516864 : Int)) = (⟨90485419,2034131803⟩ : CM31Exact) := by
  change circleCM (g ^ ((88081408 : Int) + 268435456)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_168 geometry_power_28
  decide

theorem geometry_A_171 : circleCM (g ^ (893387776 : Int)) = (⟨2034131803,2056998228⟩ : CM31Exact) := by
  change circleCM (g ^ ((356516864 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_170 geometry_power_29
  decide

theorem geometry_A_172 : circleCM (g ^ (222299136 : Int)) = (⟨1608154088,833338502⟩ : CM31Exact) := by
  change circleCM (g ^ ((88081408 : Int) + 134217728)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_168 geometry_power_27
  decide

theorem geometry_A_173 : circleCM (g ^ (759170048 : Int)) = (⟨833338502,539329559⟩ : CM31Exact) := by
  change circleCM (g ^ ((222299136 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_172 geometry_power_29
  decide

theorem geometry_A_174 : circleCM (g ^ (490734592 : Int)) = (⟨473403782,542036433⟩ : CM31Exact) := by
  change circleCM (g ^ ((222299136 : Int) + 268435456)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_172 geometry_power_28
  decide

theorem geometry_A_175 : circleCM (g ^ (1027605504 : Int)) = (⟨542036433,1674079865⟩ : CM31Exact) := by
  change circleCM (g ^ ((490734592 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_174 geometry_power_29
  decide

theorem geometry_A_176 : circleCM (g ^ (54526976 : Int)) = (⟨955512264,573921543⟩ : CM31Exact) := by
  change circleCM (g ^ ((20972544 : Int) + 33554432)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_160 geometry_power_25
  decide

theorem geometry_A_177 : circleCM (g ^ (591397888 : Int)) = (⟨573921543,1191971383⟩ : CM31Exact) := by
  change circleCM (g ^ ((54526976 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_176 geometry_power_29
  decide

theorem geometry_A_178 : circleCM (g ^ (322962432 : Int)) = (⟨661117737,832530753⟩ : CM31Exact) := by
  change circleCM (g ^ ((54526976 : Int) + 268435456)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_176 geometry_power_28
  decide

theorem geometry_A_179 : circleCM (g ^ (859833344 : Int)) = (⟨832530753,1486365910⟩ : CM31Exact) := by
  change circleCM (g ^ ((322962432 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_178 geometry_power_29
  decide

theorem geometry_A_180 : circleCM (g ^ (188744704 : Int)) = (⟨251387545,585003076⟩ : CM31Exact) := by
  change circleCM (g ^ ((54526976 : Int) + 134217728)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_176 geometry_power_27
  decide

theorem geometry_A_181 : circleCM (g ^ (725615616 : Int)) = (⟨585003076,1896096102⟩ : CM31Exact) := by
  change circleCM (g ^ ((188744704 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_180 geometry_power_29
  decide

theorem geometry_A_182 : circleCM (g ^ (457180160 : Int)) = (⟨661565914,1221956578⟩ : CM31Exact) := by
  change circleCM (g ^ ((188744704 : Int) + 268435456)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_180 geometry_power_28
  decide

theorem geometry_A_183 : circleCM (g ^ (994051072 : Int)) = (⟨1221956578,1485917733⟩ : CM31Exact) := by
  change circleCM (g ^ ((457180160 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_182 geometry_power_29
  decide

theorem geometry_A_184 : circleCM (g ^ (121635840 : Int)) = (⟨420922661,1190171598⟩ : CM31Exact) := by
  change circleCM (g ^ ((54526976 : Int) + 67108864)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_176 geometry_power_26
  decide

theorem geometry_A_185 : circleCM (g ^ (658506752 : Int)) = (⟨1190171598,1726560986⟩ : CM31Exact) := by
  change circleCM (g ^ ((121635840 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_184 geometry_power_29
  decide

theorem geometry_A_186 : circleCM (g ^ (390071296 : Int)) = (⟨746184711,1733602777⟩ : CM31Exact) := by
  change circleCM (g ^ ((121635840 : Int) + 268435456)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_184 geometry_power_28
  decide

theorem geometry_A_187 : circleCM (g ^ (926942208 : Int)) = (⟨1733602777,1401298936⟩ : CM31Exact) := by
  change circleCM (g ^ ((390071296 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_186 geometry_power_29
  decide

theorem geometry_A_188 : circleCM (g ^ (255853568 : Int)) = (⟨1717922210,1653599957⟩ : CM31Exact) := by
  change circleCM (g ^ ((121635840 : Int) + 134217728)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_184 geometry_power_27
  decide

theorem geometry_A_189 : circleCM (g ^ (792724480 : Int)) = (⟨1653599957,429561437⟩ : CM31Exact) := by
  change circleCM (g ^ ((255853568 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_188 geometry_power_29
  decide

theorem geometry_A_190 : circleCM (g ^ (524289024 : Int)) = (⟨742148341,1117355050⟩ : CM31Exact) := by
  change circleCM (g ^ ((255853568 : Int) + 268435456)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_188 geometry_power_28
  decide

theorem geometry_A_191 : circleCM (g ^ (1061159936 : Int)) = (⟨1117355050,1405335306⟩ : CM31Exact) := by
  change circleCM (g ^ ((524289024 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_190 geometry_power_29
  decide

theorem geometryABlock2_certificate (j : Fin 64) :
    CanonCM31 (geometryRawCM (geometryABlock2[j.val]' (by change j.val < 64; exact j.isLt))) ∧
    absCM31 (geometryRawCM (geometryABlock2[j.val]' (by change j.val < 64; exact j.isLt))) =
      circleCM (g ^ (1024 + 2097152 * (reverseBits 9 (128 + j.val) : Int))) := by
  rcases j with ⟨j,hj⟩
  interval_cases j
  all_goals simp only [geometryABlock2, List.getElem_cons_zero, List.getElem_cons_succ]
  · constructor
    · change 789199007 < 2147483647 ∧ 265368403 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (128 + 0) : Int)) = 4195328 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_128.symm
  · constructor
    · change 265368403 < 2147483647 ∧ 1358284640 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (128 + 1) : Int)) = 541066240 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_129.symm
  · constructor
    · change 905527003 < 2147483647 ∧ 2103042246 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (128 + 2) : Int)) = 272630784 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_130.symm
  · constructor
    · change 2103042246 < 2147483647 ∧ 1241956644 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (128 + 3) : Int)) = 809501696 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_131.symm
  · constructor
    · change 966963960 < 2147483647 ∧ 791773240 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (128 + 4) : Int)) = 138413056 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_132.symm
  · constructor
    · change 791773240 < 2147483647 ∧ 1180519687 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (128 + 5) : Int)) = 675283968 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_133.symm
  · constructor
    · change 429418708 < 2147483647 ∧ 1721759118 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (128 + 6) : Int)) = 406848512 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_134.symm
  · constructor
    · change 1721759118 < 2147483647 ∧ 1718064939 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (128 + 7) : Int)) = 943719424 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_135.symm
  · constructor
    · change 226919109 < 2147483647 ∧ 591805476 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (128 + 8) : Int)) = 71304192 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_136.symm
  · constructor
    · change 591805476 < 2147483647 ∧ 1920564538 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (128 + 9) : Int)) = 608175104 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_137.symm
  · constructor
    · change 1601482956 < 2147483647 ∧ 1555011007 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (128 + 10) : Int)) = 339739648 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_138.symm
  · constructor
    · change 1555011007 < 2147483647 ∧ 546000691 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (128 + 11) : Int)) = 876610560 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_139.symm
  · constructor
    · change 925678133 < 2147483647 ∧ 1851895798 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (128 + 12) : Int)) = 205521920 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_140.symm
  · constructor
    · change 1851895798 < 2147483647 ∧ 1221805514 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (128 + 13) : Int)) = 742392832 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_141.symm
  · constructor
    · change 890643854 < 2147483647 ∧ 2061547316 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (128 + 14) : Int)) = 473957376 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_142.symm
  · constructor
    · change 2061547316 < 2147483647 ∧ 1256839793 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (128 + 15) : Int)) = 1010828288 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_143.symm
  · constructor
    · change 2045776109 < 2147483647 ∧ 764411913 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (128 + 16) : Int)) = 37749760 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_144.symm
  · constructor
    · change 764411913 < 2147483647 ∧ 101707538 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (128 + 17) : Int)) = 574620672 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_145.symm
  · constructor
    · change 142321536 < 2147483647 ∧ 2005775263 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (128 + 18) : Int)) = 306185216 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_146.symm
  · constructor
    · change 2005775263 < 2147483647 ∧ 2005162111 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (128 + 19) : Int)) = 843056128 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_147.symm
  · constructor
    · change 852511271 < 2147483647 ∧ 383685221 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (128 + 20) : Int)) = 171967488 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_148.symm
  · constructor
    · change 383685221 < 2147483647 ∧ 1294972376 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (128 + 21) : Int)) = 708838400 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_149.symm
  · constructor
    · change 1850100142 < 2147483647 ∧ 606004238 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (128 + 22) : Int)) = 440402944 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_150.symm
  · constructor
    · change 606004238 < 2147483647 ∧ 297383505 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (128 + 23) : Int)) = 977273856 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_151.symm
  · constructor
    · change 1988413837 < 2147483647 ∧ 422428418 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (128 + 24) : Int)) = 104858624 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_152.symm
  · constructor
    · change 422428418 < 2147483647 ∧ 159069810 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (128 + 25) : Int)) = 641729536 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_153.symm
  · constructor
    · change 1145573298 < 2147483647 ∧ 2059018920 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (128 + 26) : Int)) = 373294080 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_154.symm
  · constructor
    · change 2059018920 < 2147483647 ∧ 1001910349 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (128 + 27) : Int)) = 910164992 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_155.symm
  · constructor
    · change 1024200565 < 2147483647 ∧ 2131726269 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (128 + 28) : Int)) = 239076352 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_156.symm
  · constructor
    · change 2131726269 < 2147483647 ∧ 1123283082 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (128 + 29) : Int)) = 775947264 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_157.symm
  · constructor
    · change 1335475227 < 2147483647 ∧ 1076118019 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (128 + 30) : Int)) = 507511808 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_158.symm
  · constructor
    · change 1076118019 < 2147483647 ∧ 812008420 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (128 + 31) : Int)) = 1044382720 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_159.symm
  · constructor
    · change 430897376 < 2147483647 ∧ 660937846 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (128 + 32) : Int)) = 20972544 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_160.symm
  · constructor
    · change 660937846 < 2147483647 ∧ 1716586271 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (128 + 33) : Int)) = 557843456 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_161.symm
  · constructor
    · change 178995476 < 2147483647 ∧ 298519990 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (128 + 34) : Int)) = 289408000 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_162.symm
  · constructor
    · change 298519990 < 2147483647 ∧ 1968488171 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (128 + 35) : Int)) = 826278912 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_163.symm
  · constructor
    · change 1413092576 < 2147483647 ∧ 2009537990 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (128 + 36) : Int)) = 155190272 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_164.symm
  · constructor
    · change 2009537990 < 2147483647 ∧ 734391071 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (128 + 37) : Int)) = 692061184 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_165.symm
  · constructor
    · change 424922113 < 2147483647 ∧ 74654605 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (128 + 38) : Int)) = 423625728 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_166.symm
  · constructor
    · change 74654605 < 2147483647 ∧ 1722561534 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (128 + 39) : Int)) = 960496640 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_167.symm
  · constructor
    · change 665291814 < 2147483647 ∧ 184778403 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (128 + 40) : Int)) = 88081408 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_168.symm
  · constructor
    · change 184778403 < 2147483647 ∧ 1482191833 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (128 + 41) : Int)) = 624952320 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_169.symm
  · constructor
    · change 90485419 < 2147483647 ∧ 2034131803 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (128 + 42) : Int)) = 356516864 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_170.symm
  · constructor
    · change 2034131803 < 2147483647 ∧ 2056998228 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (128 + 43) : Int)) = 893387776 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_171.symm
  · constructor
    · change 1608154088 < 2147483647 ∧ 833338502 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (128 + 44) : Int)) = 222299136 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_172.symm
  · constructor
    · change 833338502 < 2147483647 ∧ 539329559 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (128 + 45) : Int)) = 759170048 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_173.symm
  · constructor
    · change 473403782 < 2147483647 ∧ 542036433 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (128 + 46) : Int)) = 490734592 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_174.symm
  · constructor
    · change 542036433 < 2147483647 ∧ 1674079865 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (128 + 47) : Int)) = 1027605504 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_175.symm
  · constructor
    · change 955512264 < 2147483647 ∧ 573921543 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (128 + 48) : Int)) = 54526976 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_176.symm
  · constructor
    · change 573921543 < 2147483647 ∧ 1191971383 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (128 + 49) : Int)) = 591397888 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_177.symm
  · constructor
    · change 661117737 < 2147483647 ∧ 832530753 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (128 + 50) : Int)) = 322962432 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_178.symm
  · constructor
    · change 832530753 < 2147483647 ∧ 1486365910 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (128 + 51) : Int)) = 859833344 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_179.symm
  · constructor
    · change 251387545 < 2147483647 ∧ 585003076 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (128 + 52) : Int)) = 188744704 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_180.symm
  · constructor
    · change 585003076 < 2147483647 ∧ 1896096102 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (128 + 53) : Int)) = 725615616 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_181.symm
  · constructor
    · change 661565914 < 2147483647 ∧ 1221956578 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (128 + 54) : Int)) = 457180160 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_182.symm
  · constructor
    · change 1221956578 < 2147483647 ∧ 1485917733 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (128 + 55) : Int)) = 994051072 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_183.symm
  · constructor
    · change 420922661 < 2147483647 ∧ 1190171598 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (128 + 56) : Int)) = 121635840 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_184.symm
  · constructor
    · change 1190171598 < 2147483647 ∧ 1726560986 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (128 + 57) : Int)) = 658506752 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_185.symm
  · constructor
    · change 746184711 < 2147483647 ∧ 1733602777 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (128 + 58) : Int)) = 390071296 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_186.symm
  · constructor
    · change 1733602777 < 2147483647 ∧ 1401298936 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (128 + 59) : Int)) = 926942208 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_187.symm
  · constructor
    · change 1717922210 < 2147483647 ∧ 1653599957 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (128 + 60) : Int)) = 255853568 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_188.symm
  · constructor
    · change 1653599957 < 2147483647 ∧ 429561437 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (128 + 61) : Int)) = 792724480 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_189.symm
  · constructor
    · change 742148341 < 2147483647 ∧ 1117355050 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (128 + 62) : Int)) = 524289024 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_190.symm
  · constructor
    · change 1117355050 < 2147483647 ∧ 1405335306 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (128 + 63) : Int)) = 1061159936 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_191.symm

#print axioms geometry_A_128
#print axioms geometry_A_129
#print axioms geometry_A_130
#print axioms geometry_A_131
#print axioms geometry_A_132
#print axioms geometry_A_133
#print axioms geometry_A_134
#print axioms geometry_A_135
#print axioms geometry_A_136
#print axioms geometry_A_137
#print axioms geometry_A_138
#print axioms geometry_A_139
#print axioms geometry_A_140
#print axioms geometry_A_141
#print axioms geometry_A_142
#print axioms geometry_A_143
#print axioms geometry_A_144
#print axioms geometry_A_145
#print axioms geometry_A_146
#print axioms geometry_A_147
#print axioms geometry_A_148
#print axioms geometry_A_149
#print axioms geometry_A_150
#print axioms geometry_A_151
#print axioms geometry_A_152
#print axioms geometry_A_153
#print axioms geometry_A_154
#print axioms geometry_A_155
#print axioms geometry_A_156
#print axioms geometry_A_157
#print axioms geometry_A_158
#print axioms geometry_A_159
#print axioms geometry_A_160
#print axioms geometry_A_161
#print axioms geometry_A_162
#print axioms geometry_A_163
#print axioms geometry_A_164
#print axioms geometry_A_165
#print axioms geometry_A_166
#print axioms geometry_A_167
#print axioms geometry_A_168
#print axioms geometry_A_169
#print axioms geometry_A_170
#print axioms geometry_A_171
#print axioms geometry_A_172
#print axioms geometry_A_173
#print axioms geometry_A_174
#print axioms geometry_A_175
#print axioms geometry_A_176
#print axioms geometry_A_177
#print axioms geometry_A_178
#print axioms geometry_A_179
#print axioms geometry_A_180
#print axioms geometry_A_181
#print axioms geometry_A_182
#print axioms geometry_A_183
#print axioms geometry_A_184
#print axioms geometry_A_185
#print axioms geometry_A_186
#print axioms geometry_A_187
#print axioms geometry_A_188
#print axioms geometry_A_189
#print axioms geometry_A_190
#print axioms geometry_A_191
#print axioms geometryABlock2_certificate
end AspisRefine
