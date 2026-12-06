import AspisGeometryTableB1

namespace AspisRefine
open AspisCircleGroupOrder AspisV8R15.ExactTowerBase

open Aeneas Aeneas.Std AspisX1 AspisV5FriBitReverse

def geometryBBlock2 : List (U32 × U32) := [
  (1799120754#u32,343598868#u32),
  (1039404017#u32,1538341569#u32),
  (666420564#u32,2135132831#u32),
  (1006212893#u32,1489058627#u32),
  (844712212#u32,1454882131#u32),
  (1438323515#u32,1182923843#u32),
  (292417279#u32,377436135#u32),
  (1952780205#u32,81555357#u32),
  (521340221#u32,1824173925#u32),
  (1485690416#u32,559378410#u32),
  (1714778873#u32,1735902582#u32),
  (1180311432#u32,639492535#u32),
  (245650224#u32,1174726897#u32),
  (25525334#u32,2000505072#u32),
  (1606261854#u32,1606869623#u32),
  (1061095678#u32,38145073#u32),
  (124482577#u32,226221110#u32),
  (172504864#u32,1916272282#u32),
  (1564877543#u32,99597748#u32),
  (876115079#u32,1775942790#u32),
  (530115096#u32,90442098#u32),
  (1392272834#u32,993120013#u32),
  (399207028#u32,155898355#u32),
  (1327578729#u32,1084731515#u32),
  (607954189#u32,1091734815#u32),
  (1323669817#u32,933421634#u32),
  (1478673705#u32,1008068784#u32),
  (1962335487#u32,1399131158#u32),
  (1055871441#u32,345775465#u32),
  (711647904#u32,1091839298#u32),
  (881168337#u32,157473534#u32),
  (1723511612#u32,1949091952#u32),
  (263253631#u32,1948074535#u32),
  (804296458#u32,213396278#u32),
  (153716819#u32,2054656334#u32),
  (2104095544#u32,1435777142#u32),
  (1479292912#u32,403634516#u32),
  (565878948#u32,1786880501#u32),
  (682480399#u32,799350698#u32),
  (1340472519#u32,1675598842#u32),
  (735504938#u32,198004457#u32),
  (848969192#u32,1414511411#u32),
  (2083960347#u32,2126322313#u32),
  (1209545065#u32,1852982367#u32),
  (386684296#u32,1363813538#u32),
  (1083568418#u32,725197280#u32),
  (1439180125#u32,915904269#u32),
  (1480502711#u32,1450760425#u32),
  (1488671228#u32,939868393#u32),
  (1982402#u32,431614399#u32),
  (1542296538#u32,1163978019#u32),
  (1244152270#u32,498961107#u32),
  (1362074261#u32,2047718881#u32),
  (563752921#u32,1285853654#u32),
  (1834599352#u32,1895440138#u32),
  (1662799443#u32,1810348412#u32),
  (474711937#u32,1020011657#u32),
  (1134947640#u32,394118266#u32),
  (1739468984#u32,977169647#u32),
  (227977990#u32,1816535211#u32),
  (836848068#u32,529120781#u32),
  (210740911#u32,1280364462#u32),
  (581559614#u32,117257650#u32),
  (510094092#u32,641201894#u32)]

theorem geometry_B_128 : circleCM (g ^ (8192 : Int)) = (⟨1799120754,343598868⟩ : CM31Exact) := by
  change circleCM (g ^ ((0 : Int) + 8192)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_0 geometry_power_13
  decide

theorem geometry_B_129 : circleCM (g ^ (1056768 : Int)) = (⟨1039404017,1538341569⟩ : CM31Exact) := by
  change circleCM (g ^ ((8192 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_128 geometry_power_20
  decide

theorem geometry_B_130 : circleCM (g ^ (532480 : Int)) = (⟨666420564,2135132831⟩ : CM31Exact) := by
  change circleCM (g ^ ((8192 : Int) + 524288)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_128 geometry_power_19
  decide

theorem geometry_B_131 : circleCM (g ^ (1581056 : Int)) = (⟨1006212893,1489058627⟩ : CM31Exact) := by
  change circleCM (g ^ ((532480 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_130 geometry_power_20
  decide

theorem geometry_B_132 : circleCM (g ^ (270336 : Int)) = (⟨844712212,1454882131⟩ : CM31Exact) := by
  change circleCM (g ^ ((8192 : Int) + 262144)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_128 geometry_power_18
  decide

theorem geometry_B_133 : circleCM (g ^ (1318912 : Int)) = (⟨1438323515,1182923843⟩ : CM31Exact) := by
  change circleCM (g ^ ((270336 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_132 geometry_power_20
  decide

theorem geometry_B_134 : circleCM (g ^ (794624 : Int)) = (⟨292417279,377436135⟩ : CM31Exact) := by
  change circleCM (g ^ ((270336 : Int) + 524288)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_132 geometry_power_19
  decide

theorem geometry_B_135 : circleCM (g ^ (1843200 : Int)) = (⟨1952780205,81555357⟩ : CM31Exact) := by
  change circleCM (g ^ ((794624 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_134 geometry_power_20
  decide

theorem geometry_B_136 : circleCM (g ^ (139264 : Int)) = (⟨521340221,1824173925⟩ : CM31Exact) := by
  change circleCM (g ^ ((8192 : Int) + 131072)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_128 geometry_power_17
  decide

theorem geometry_B_137 : circleCM (g ^ (1187840 : Int)) = (⟨1485690416,559378410⟩ : CM31Exact) := by
  change circleCM (g ^ ((139264 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_136 geometry_power_20
  decide

theorem geometry_B_138 : circleCM (g ^ (663552 : Int)) = (⟨1714778873,1735902582⟩ : CM31Exact) := by
  change circleCM (g ^ ((139264 : Int) + 524288)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_136 geometry_power_19
  decide

theorem geometry_B_139 : circleCM (g ^ (1712128 : Int)) = (⟨1180311432,639492535⟩ : CM31Exact) := by
  change circleCM (g ^ ((663552 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_138 geometry_power_20
  decide

theorem geometry_B_140 : circleCM (g ^ (401408 : Int)) = (⟨245650224,1174726897⟩ : CM31Exact) := by
  change circleCM (g ^ ((139264 : Int) + 262144)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_136 geometry_power_18
  decide

theorem geometry_B_141 : circleCM (g ^ (1449984 : Int)) = (⟨25525334,2000505072⟩ : CM31Exact) := by
  change circleCM (g ^ ((401408 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_140 geometry_power_20
  decide

theorem geometry_B_142 : circleCM (g ^ (925696 : Int)) = (⟨1606261854,1606869623⟩ : CM31Exact) := by
  change circleCM (g ^ ((401408 : Int) + 524288)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_140 geometry_power_19
  decide

theorem geometry_B_143 : circleCM (g ^ (1974272 : Int)) = (⟨1061095678,38145073⟩ : CM31Exact) := by
  change circleCM (g ^ ((925696 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_142 geometry_power_20
  decide

theorem geometry_B_144 : circleCM (g ^ (73728 : Int)) = (⟨124482577,226221110⟩ : CM31Exact) := by
  change circleCM (g ^ ((8192 : Int) + 65536)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_128 geometry_power_16
  decide

theorem geometry_B_145 : circleCM (g ^ (1122304 : Int)) = (⟨172504864,1916272282⟩ : CM31Exact) := by
  change circleCM (g ^ ((73728 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_144 geometry_power_20
  decide

theorem geometry_B_146 : circleCM (g ^ (598016 : Int)) = (⟨1564877543,99597748⟩ : CM31Exact) := by
  change circleCM (g ^ ((73728 : Int) + 524288)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_144 geometry_power_19
  decide

theorem geometry_B_147 : circleCM (g ^ (1646592 : Int)) = (⟨876115079,1775942790⟩ : CM31Exact) := by
  change circleCM (g ^ ((598016 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_146 geometry_power_20
  decide

theorem geometry_B_148 : circleCM (g ^ (335872 : Int)) = (⟨530115096,90442098⟩ : CM31Exact) := by
  change circleCM (g ^ ((73728 : Int) + 262144)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_144 geometry_power_18
  decide

theorem geometry_B_149 : circleCM (g ^ (1384448 : Int)) = (⟨1392272834,993120013⟩ : CM31Exact) := by
  change circleCM (g ^ ((335872 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_148 geometry_power_20
  decide

theorem geometry_B_150 : circleCM (g ^ (860160 : Int)) = (⟨399207028,155898355⟩ : CM31Exact) := by
  change circleCM (g ^ ((335872 : Int) + 524288)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_148 geometry_power_19
  decide

theorem geometry_B_151 : circleCM (g ^ (1908736 : Int)) = (⟨1327578729,1084731515⟩ : CM31Exact) := by
  change circleCM (g ^ ((860160 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_150 geometry_power_20
  decide

theorem geometry_B_152 : circleCM (g ^ (204800 : Int)) = (⟨607954189,1091734815⟩ : CM31Exact) := by
  change circleCM (g ^ ((73728 : Int) + 131072)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_144 geometry_power_17
  decide

theorem geometry_B_153 : circleCM (g ^ (1253376 : Int)) = (⟨1323669817,933421634⟩ : CM31Exact) := by
  change circleCM (g ^ ((204800 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_152 geometry_power_20
  decide

theorem geometry_B_154 : circleCM (g ^ (729088 : Int)) = (⟨1478673705,1008068784⟩ : CM31Exact) := by
  change circleCM (g ^ ((204800 : Int) + 524288)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_152 geometry_power_19
  decide

theorem geometry_B_155 : circleCM (g ^ (1777664 : Int)) = (⟨1962335487,1399131158⟩ : CM31Exact) := by
  change circleCM (g ^ ((729088 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_154 geometry_power_20
  decide

theorem geometry_B_156 : circleCM (g ^ (466944 : Int)) = (⟨1055871441,345775465⟩ : CM31Exact) := by
  change circleCM (g ^ ((204800 : Int) + 262144)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_152 geometry_power_18
  decide

theorem geometry_B_157 : circleCM (g ^ (1515520 : Int)) = (⟨711647904,1091839298⟩ : CM31Exact) := by
  change circleCM (g ^ ((466944 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_156 geometry_power_20
  decide

theorem geometry_B_158 : circleCM (g ^ (991232 : Int)) = (⟨881168337,157473534⟩ : CM31Exact) := by
  change circleCM (g ^ ((466944 : Int) + 524288)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_156 geometry_power_19
  decide

theorem geometry_B_159 : circleCM (g ^ (2039808 : Int)) = (⟨1723511612,1949091952⟩ : CM31Exact) := by
  change circleCM (g ^ ((991232 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_158 geometry_power_20
  decide

theorem geometry_B_160 : circleCM (g ^ (40960 : Int)) = (⟨263253631,1948074535⟩ : CM31Exact) := by
  change circleCM (g ^ ((8192 : Int) + 32768)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_128 geometry_power_15
  decide

theorem geometry_B_161 : circleCM (g ^ (1089536 : Int)) = (⟨804296458,213396278⟩ : CM31Exact) := by
  change circleCM (g ^ ((40960 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_160 geometry_power_20
  decide

theorem geometry_B_162 : circleCM (g ^ (565248 : Int)) = (⟨153716819,2054656334⟩ : CM31Exact) := by
  change circleCM (g ^ ((40960 : Int) + 524288)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_160 geometry_power_19
  decide

theorem geometry_B_163 : circleCM (g ^ (1613824 : Int)) = (⟨2104095544,1435777142⟩ : CM31Exact) := by
  change circleCM (g ^ ((565248 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_162 geometry_power_20
  decide

theorem geometry_B_164 : circleCM (g ^ (303104 : Int)) = (⟨1479292912,403634516⟩ : CM31Exact) := by
  change circleCM (g ^ ((40960 : Int) + 262144)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_160 geometry_power_18
  decide

theorem geometry_B_165 : circleCM (g ^ (1351680 : Int)) = (⟨565878948,1786880501⟩ : CM31Exact) := by
  change circleCM (g ^ ((303104 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_164 geometry_power_20
  decide

theorem geometry_B_166 : circleCM (g ^ (827392 : Int)) = (⟨682480399,799350698⟩ : CM31Exact) := by
  change circleCM (g ^ ((303104 : Int) + 524288)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_164 geometry_power_19
  decide

theorem geometry_B_167 : circleCM (g ^ (1875968 : Int)) = (⟨1340472519,1675598842⟩ : CM31Exact) := by
  change circleCM (g ^ ((827392 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_166 geometry_power_20
  decide

theorem geometry_B_168 : circleCM (g ^ (172032 : Int)) = (⟨735504938,198004457⟩ : CM31Exact) := by
  change circleCM (g ^ ((40960 : Int) + 131072)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_160 geometry_power_17
  decide

theorem geometry_B_169 : circleCM (g ^ (1220608 : Int)) = (⟨848969192,1414511411⟩ : CM31Exact) := by
  change circleCM (g ^ ((172032 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_168 geometry_power_20
  decide

theorem geometry_B_170 : circleCM (g ^ (696320 : Int)) = (⟨2083960347,2126322313⟩ : CM31Exact) := by
  change circleCM (g ^ ((172032 : Int) + 524288)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_168 geometry_power_19
  decide

theorem geometry_B_171 : circleCM (g ^ (1744896 : Int)) = (⟨1209545065,1852982367⟩ : CM31Exact) := by
  change circleCM (g ^ ((696320 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_170 geometry_power_20
  decide

theorem geometry_B_172 : circleCM (g ^ (434176 : Int)) = (⟨386684296,1363813538⟩ : CM31Exact) := by
  change circleCM (g ^ ((172032 : Int) + 262144)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_168 geometry_power_18
  decide

theorem geometry_B_173 : circleCM (g ^ (1482752 : Int)) = (⟨1083568418,725197280⟩ : CM31Exact) := by
  change circleCM (g ^ ((434176 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_172 geometry_power_20
  decide

theorem geometry_B_174 : circleCM (g ^ (958464 : Int)) = (⟨1439180125,915904269⟩ : CM31Exact) := by
  change circleCM (g ^ ((434176 : Int) + 524288)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_172 geometry_power_19
  decide

theorem geometry_B_175 : circleCM (g ^ (2007040 : Int)) = (⟨1480502711,1450760425⟩ : CM31Exact) := by
  change circleCM (g ^ ((958464 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_174 geometry_power_20
  decide

theorem geometry_B_176 : circleCM (g ^ (106496 : Int)) = (⟨1488671228,939868393⟩ : CM31Exact) := by
  change circleCM (g ^ ((40960 : Int) + 65536)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_160 geometry_power_16
  decide

theorem geometry_B_177 : circleCM (g ^ (1155072 : Int)) = (⟨1982402,431614399⟩ : CM31Exact) := by
  change circleCM (g ^ ((106496 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_176 geometry_power_20
  decide

theorem geometry_B_178 : circleCM (g ^ (630784 : Int)) = (⟨1542296538,1163978019⟩ : CM31Exact) := by
  change circleCM (g ^ ((106496 : Int) + 524288)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_176 geometry_power_19
  decide

theorem geometry_B_179 : circleCM (g ^ (1679360 : Int)) = (⟨1244152270,498961107⟩ : CM31Exact) := by
  change circleCM (g ^ ((630784 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_178 geometry_power_20
  decide

theorem geometry_B_180 : circleCM (g ^ (368640 : Int)) = (⟨1362074261,2047718881⟩ : CM31Exact) := by
  change circleCM (g ^ ((106496 : Int) + 262144)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_176 geometry_power_18
  decide

theorem geometry_B_181 : circleCM (g ^ (1417216 : Int)) = (⟨563752921,1285853654⟩ : CM31Exact) := by
  change circleCM (g ^ ((368640 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_180 geometry_power_20
  decide

theorem geometry_B_182 : circleCM (g ^ (892928 : Int)) = (⟨1834599352,1895440138⟩ : CM31Exact) := by
  change circleCM (g ^ ((368640 : Int) + 524288)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_180 geometry_power_19
  decide

theorem geometry_B_183 : circleCM (g ^ (1941504 : Int)) = (⟨1662799443,1810348412⟩ : CM31Exact) := by
  change circleCM (g ^ ((892928 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_182 geometry_power_20
  decide

theorem geometry_B_184 : circleCM (g ^ (237568 : Int)) = (⟨474711937,1020011657⟩ : CM31Exact) := by
  change circleCM (g ^ ((106496 : Int) + 131072)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_176 geometry_power_17
  decide

theorem geometry_B_185 : circleCM (g ^ (1286144 : Int)) = (⟨1134947640,394118266⟩ : CM31Exact) := by
  change circleCM (g ^ ((237568 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_184 geometry_power_20
  decide

theorem geometry_B_186 : circleCM (g ^ (761856 : Int)) = (⟨1739468984,977169647⟩ : CM31Exact) := by
  change circleCM (g ^ ((237568 : Int) + 524288)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_184 geometry_power_19
  decide

theorem geometry_B_187 : circleCM (g ^ (1810432 : Int)) = (⟨227977990,1816535211⟩ : CM31Exact) := by
  change circleCM (g ^ ((761856 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_186 geometry_power_20
  decide

theorem geometry_B_188 : circleCM (g ^ (499712 : Int)) = (⟨836848068,529120781⟩ : CM31Exact) := by
  change circleCM (g ^ ((237568 : Int) + 262144)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_184 geometry_power_18
  decide

theorem geometry_B_189 : circleCM (g ^ (1548288 : Int)) = (⟨210740911,1280364462⟩ : CM31Exact) := by
  change circleCM (g ^ ((499712 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_188 geometry_power_20
  decide

theorem geometry_B_190 : circleCM (g ^ (1024000 : Int)) = (⟨581559614,117257650⟩ : CM31Exact) := by
  change circleCM (g ^ ((499712 : Int) + 524288)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_188 geometry_power_19
  decide

theorem geometry_B_191 : circleCM (g ^ (2072576 : Int)) = (⟨510094092,641201894⟩ : CM31Exact) := by
  change circleCM (g ^ ((1024000 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_190 geometry_power_20
  decide

theorem geometryBBlock2_certificate (j : Fin 64) :
    CanonCM31 (geometryRawCM (geometryBBlock2[j.val]' (by change j.val < 64; exact j.isLt))) ∧
    absCM31 (geometryRawCM (geometryBBlock2[j.val]' (by change j.val < 64; exact j.isLt))) =
      circleCM (g ^ (0 + 4096 * (reverseBits 9 (128 + j.val) : Int))) := by
  rcases j with ⟨j,hj⟩
  interval_cases j
  all_goals simp only [geometryBBlock2, List.getElem_cons_zero, List.getElem_cons_succ]
  · constructor
    · change 1799120754 < 2147483647 ∧ 343598868 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (128 + 0) : Int)) = 8192 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_128.symm
  · constructor
    · change 1039404017 < 2147483647 ∧ 1538341569 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (128 + 1) : Int)) = 1056768 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_129.symm
  · constructor
    · change 666420564 < 2147483647 ∧ 2135132831 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (128 + 2) : Int)) = 532480 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_130.symm
  · constructor
    · change 1006212893 < 2147483647 ∧ 1489058627 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (128 + 3) : Int)) = 1581056 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_131.symm
  · constructor
    · change 844712212 < 2147483647 ∧ 1454882131 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (128 + 4) : Int)) = 270336 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_132.symm
  · constructor
    · change 1438323515 < 2147483647 ∧ 1182923843 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (128 + 5) : Int)) = 1318912 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_133.symm
  · constructor
    · change 292417279 < 2147483647 ∧ 377436135 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (128 + 6) : Int)) = 794624 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_134.symm
  · constructor
    · change 1952780205 < 2147483647 ∧ 81555357 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (128 + 7) : Int)) = 1843200 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_135.symm
  · constructor
    · change 521340221 < 2147483647 ∧ 1824173925 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (128 + 8) : Int)) = 139264 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_136.symm
  · constructor
    · change 1485690416 < 2147483647 ∧ 559378410 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (128 + 9) : Int)) = 1187840 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_137.symm
  · constructor
    · change 1714778873 < 2147483647 ∧ 1735902582 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (128 + 10) : Int)) = 663552 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_138.symm
  · constructor
    · change 1180311432 < 2147483647 ∧ 639492535 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (128 + 11) : Int)) = 1712128 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_139.symm
  · constructor
    · change 245650224 < 2147483647 ∧ 1174726897 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (128 + 12) : Int)) = 401408 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_140.symm
  · constructor
    · change 25525334 < 2147483647 ∧ 2000505072 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (128 + 13) : Int)) = 1449984 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_141.symm
  · constructor
    · change 1606261854 < 2147483647 ∧ 1606869623 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (128 + 14) : Int)) = 925696 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_142.symm
  · constructor
    · change 1061095678 < 2147483647 ∧ 38145073 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (128 + 15) : Int)) = 1974272 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_143.symm
  · constructor
    · change 124482577 < 2147483647 ∧ 226221110 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (128 + 16) : Int)) = 73728 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_144.symm
  · constructor
    · change 172504864 < 2147483647 ∧ 1916272282 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (128 + 17) : Int)) = 1122304 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_145.symm
  · constructor
    · change 1564877543 < 2147483647 ∧ 99597748 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (128 + 18) : Int)) = 598016 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_146.symm
  · constructor
    · change 876115079 < 2147483647 ∧ 1775942790 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (128 + 19) : Int)) = 1646592 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_147.symm
  · constructor
    · change 530115096 < 2147483647 ∧ 90442098 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (128 + 20) : Int)) = 335872 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_148.symm
  · constructor
    · change 1392272834 < 2147483647 ∧ 993120013 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (128 + 21) : Int)) = 1384448 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_149.symm
  · constructor
    · change 399207028 < 2147483647 ∧ 155898355 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (128 + 22) : Int)) = 860160 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_150.symm
  · constructor
    · change 1327578729 < 2147483647 ∧ 1084731515 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (128 + 23) : Int)) = 1908736 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_151.symm
  · constructor
    · change 607954189 < 2147483647 ∧ 1091734815 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (128 + 24) : Int)) = 204800 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_152.symm
  · constructor
    · change 1323669817 < 2147483647 ∧ 933421634 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (128 + 25) : Int)) = 1253376 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_153.symm
  · constructor
    · change 1478673705 < 2147483647 ∧ 1008068784 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (128 + 26) : Int)) = 729088 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_154.symm
  · constructor
    · change 1962335487 < 2147483647 ∧ 1399131158 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (128 + 27) : Int)) = 1777664 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_155.symm
  · constructor
    · change 1055871441 < 2147483647 ∧ 345775465 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (128 + 28) : Int)) = 466944 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_156.symm
  · constructor
    · change 711647904 < 2147483647 ∧ 1091839298 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (128 + 29) : Int)) = 1515520 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_157.symm
  · constructor
    · change 881168337 < 2147483647 ∧ 157473534 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (128 + 30) : Int)) = 991232 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_158.symm
  · constructor
    · change 1723511612 < 2147483647 ∧ 1949091952 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (128 + 31) : Int)) = 2039808 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_159.symm
  · constructor
    · change 263253631 < 2147483647 ∧ 1948074535 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (128 + 32) : Int)) = 40960 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_160.symm
  · constructor
    · change 804296458 < 2147483647 ∧ 213396278 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (128 + 33) : Int)) = 1089536 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_161.symm
  · constructor
    · change 153716819 < 2147483647 ∧ 2054656334 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (128 + 34) : Int)) = 565248 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_162.symm
  · constructor
    · change 2104095544 < 2147483647 ∧ 1435777142 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (128 + 35) : Int)) = 1613824 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_163.symm
  · constructor
    · change 1479292912 < 2147483647 ∧ 403634516 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (128 + 36) : Int)) = 303104 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_164.symm
  · constructor
    · change 565878948 < 2147483647 ∧ 1786880501 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (128 + 37) : Int)) = 1351680 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_165.symm
  · constructor
    · change 682480399 < 2147483647 ∧ 799350698 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (128 + 38) : Int)) = 827392 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_166.symm
  · constructor
    · change 1340472519 < 2147483647 ∧ 1675598842 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (128 + 39) : Int)) = 1875968 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_167.symm
  · constructor
    · change 735504938 < 2147483647 ∧ 198004457 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (128 + 40) : Int)) = 172032 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_168.symm
  · constructor
    · change 848969192 < 2147483647 ∧ 1414511411 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (128 + 41) : Int)) = 1220608 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_169.symm
  · constructor
    · change 2083960347 < 2147483647 ∧ 2126322313 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (128 + 42) : Int)) = 696320 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_170.symm
  · constructor
    · change 1209545065 < 2147483647 ∧ 1852982367 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (128 + 43) : Int)) = 1744896 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_171.symm
  · constructor
    · change 386684296 < 2147483647 ∧ 1363813538 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (128 + 44) : Int)) = 434176 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_172.symm
  · constructor
    · change 1083568418 < 2147483647 ∧ 725197280 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (128 + 45) : Int)) = 1482752 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_173.symm
  · constructor
    · change 1439180125 < 2147483647 ∧ 915904269 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (128 + 46) : Int)) = 958464 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_174.symm
  · constructor
    · change 1480502711 < 2147483647 ∧ 1450760425 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (128 + 47) : Int)) = 2007040 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_175.symm
  · constructor
    · change 1488671228 < 2147483647 ∧ 939868393 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (128 + 48) : Int)) = 106496 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_176.symm
  · constructor
    · change 1982402 < 2147483647 ∧ 431614399 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (128 + 49) : Int)) = 1155072 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_177.symm
  · constructor
    · change 1542296538 < 2147483647 ∧ 1163978019 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (128 + 50) : Int)) = 630784 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_178.symm
  · constructor
    · change 1244152270 < 2147483647 ∧ 498961107 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (128 + 51) : Int)) = 1679360 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_179.symm
  · constructor
    · change 1362074261 < 2147483647 ∧ 2047718881 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (128 + 52) : Int)) = 368640 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_180.symm
  · constructor
    · change 563752921 < 2147483647 ∧ 1285853654 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (128 + 53) : Int)) = 1417216 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_181.symm
  · constructor
    · change 1834599352 < 2147483647 ∧ 1895440138 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (128 + 54) : Int)) = 892928 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_182.symm
  · constructor
    · change 1662799443 < 2147483647 ∧ 1810348412 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (128 + 55) : Int)) = 1941504 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_183.symm
  · constructor
    · change 474711937 < 2147483647 ∧ 1020011657 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (128 + 56) : Int)) = 237568 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_184.symm
  · constructor
    · change 1134947640 < 2147483647 ∧ 394118266 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (128 + 57) : Int)) = 1286144 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_185.symm
  · constructor
    · change 1739468984 < 2147483647 ∧ 977169647 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (128 + 58) : Int)) = 761856 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_186.symm
  · constructor
    · change 227977990 < 2147483647 ∧ 1816535211 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (128 + 59) : Int)) = 1810432 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_187.symm
  · constructor
    · change 836848068 < 2147483647 ∧ 529120781 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (128 + 60) : Int)) = 499712 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_188.symm
  · constructor
    · change 210740911 < 2147483647 ∧ 1280364462 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (128 + 61) : Int)) = 1548288 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_189.symm
  · constructor
    · change 581559614 < 2147483647 ∧ 117257650 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (128 + 62) : Int)) = 1024000 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_190.symm
  · constructor
    · change 510094092 < 2147483647 ∧ 641201894 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (128 + 63) : Int)) = 2072576 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_191.symm

#print axioms geometry_B_128
#print axioms geometry_B_129
#print axioms geometry_B_130
#print axioms geometry_B_131
#print axioms geometry_B_132
#print axioms geometry_B_133
#print axioms geometry_B_134
#print axioms geometry_B_135
#print axioms geometry_B_136
#print axioms geometry_B_137
#print axioms geometry_B_138
#print axioms geometry_B_139
#print axioms geometry_B_140
#print axioms geometry_B_141
#print axioms geometry_B_142
#print axioms geometry_B_143
#print axioms geometry_B_144
#print axioms geometry_B_145
#print axioms geometry_B_146
#print axioms geometry_B_147
#print axioms geometry_B_148
#print axioms geometry_B_149
#print axioms geometry_B_150
#print axioms geometry_B_151
#print axioms geometry_B_152
#print axioms geometry_B_153
#print axioms geometry_B_154
#print axioms geometry_B_155
#print axioms geometry_B_156
#print axioms geometry_B_157
#print axioms geometry_B_158
#print axioms geometry_B_159
#print axioms geometry_B_160
#print axioms geometry_B_161
#print axioms geometry_B_162
#print axioms geometry_B_163
#print axioms geometry_B_164
#print axioms geometry_B_165
#print axioms geometry_B_166
#print axioms geometry_B_167
#print axioms geometry_B_168
#print axioms geometry_B_169
#print axioms geometry_B_170
#print axioms geometry_B_171
#print axioms geometry_B_172
#print axioms geometry_B_173
#print axioms geometry_B_174
#print axioms geometry_B_175
#print axioms geometry_B_176
#print axioms geometry_B_177
#print axioms geometry_B_178
#print axioms geometry_B_179
#print axioms geometry_B_180
#print axioms geometry_B_181
#print axioms geometry_B_182
#print axioms geometry_B_183
#print axioms geometry_B_184
#print axioms geometry_B_185
#print axioms geometry_B_186
#print axioms geometry_B_187
#print axioms geometry_B_188
#print axioms geometry_B_189
#print axioms geometry_B_190
#print axioms geometry_B_191
#print axioms geometryBBlock2_certificate
end AspisRefine
