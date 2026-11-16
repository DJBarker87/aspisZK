import AspisGeometryTableA3

namespace AspisRefine
open AspisCircleGroupOrder AspisV8R15.ExactTowerBase

open Aeneas Aeneas.Std AspisX1 AspisV5FriBitReverse

def geometryABlock4 : List (U32 × U32) := [
  (785785922#u32,1967683322#u32),
  (1967683322#u32,1361697725#u32),
  (1302242334#u32,693913202#u32),
  (693913202#u32,845241313#u32),
  (1932511129#u32,687696804#u32),
  (687696804#u32,214972518#u32),
  (429857837#u32,1376073165#u32),
  (1376073165#u32,1717625810#u32),
  (778346524#u32,2089805548#u32),
  (2089805548#u32,1369137123#u32),
  (1132767988#u32,594038315#u32),
  (594038315#u32,1014715659#u32),
  (2078867071#u32,276497442#u32),
  (276497442#u32,68616576#u32),
  (22088804#u32,47256722#u32),
  (47256722#u32,2125394843#u32),
  (2089806413#u32,155403522#u32),
  (155403522#u32,57677234#u32),
  (396887507#u32,760876211#u32),
  (760876211#u32,1750596140#u32),
  (1005915392#u32,1867478512#u32),
  (1867478512#u32,1141568255#u32),
  (1098427204#u32,880292698#u32),
  (880292698#u32,1049056443#u32),
  (10571466#u32,1530894063#u32),
  (1530894063#u32,2136912181#u32),
  (1927076832#u32,605215390#u32),
  (605215390#u32,220406815#u32),
  (1461025413#u32,1421466600#u32),
  (1421466600#u32,686458234#u32),
  (725035983#u32,816938404#u32),
  (816938404#u32,1422447664#u32),
  (381944357#u32,1303428041#u32),
  (1303428041#u32,1765539290#u32),
  (1593271412#u32,1557280492#u32),
  (1557280492#u32,554212235#u32),
  (2095613886#u32,527857063#u32),
  (527857063#u32,51869761#u32),
  (2125667422#u32,1995711117#u32),
  (1995711117#u32,21816225#u32),
  (1589276025#u32,1583924546#u32),
  (1583924546#u32,558207622#u32),
  (425606435#u32,736395182#u32),
  (736395182#u32,1721877212#u32),
  (820025422#u32,857904003#u32),
  (857904003#u32,1327458225#u32),
  (367584259#u32,2107277889#u32),
  (2107277889#u32,1779899388#u32),
  (1845204024#u32,116979180#u32),
  (116979180#u32,302279623#u32),
  (1158837492#u32,819566845#u32),
  (819566845#u32,988646155#u32),
  (1766982315#u32,596409291#u32),
  (596409291#u32,380501332#u32),
  (1060867294#u32,1016052282#u32),
  (1016052282#u32,1086616353#u32),
  (15470579#u32,1643565293#u32),
  (1643565293#u32,2132013068#u32),
  (1886413538#u32,1618829578#u32),
  (1618829578#u32,261070109#u32),
  (1399753701#u32,1692335411#u32),
  (1692335411#u32,747729946#u32),
  (1150072909#u32,950473072#u32),
  (950473072#u32,997410738#u32)]

theorem geometry_A_256 : circleCM (g ^ (2098176 : Int)) = (⟨785785922,1967683322⟩ : CM31Exact) := by
  change circleCM (g ^ ((1024 : Int) + 2097152)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_0 geometry_power_21
  decide

theorem geometry_A_257 : circleCM (g ^ (538969088 : Int)) = (⟨1967683322,1361697725⟩ : CM31Exact) := by
  change circleCM (g ^ ((2098176 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_256 geometry_power_29
  decide

theorem geometry_A_258 : circleCM (g ^ (270533632 : Int)) = (⟨1302242334,693913202⟩ : CM31Exact) := by
  change circleCM (g ^ ((2098176 : Int) + 268435456)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_256 geometry_power_28
  decide

theorem geometry_A_259 : circleCM (g ^ (807404544 : Int)) = (⟨693913202,845241313⟩ : CM31Exact) := by
  change circleCM (g ^ ((270533632 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_258 geometry_power_29
  decide

theorem geometry_A_260 : circleCM (g ^ (136315904 : Int)) = (⟨1932511129,687696804⟩ : CM31Exact) := by
  change circleCM (g ^ ((2098176 : Int) + 134217728)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_256 geometry_power_27
  decide

theorem geometry_A_261 : circleCM (g ^ (673186816 : Int)) = (⟨687696804,214972518⟩ : CM31Exact) := by
  change circleCM (g ^ ((136315904 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_260 geometry_power_29
  decide

theorem geometry_A_262 : circleCM (g ^ (404751360 : Int)) = (⟨429857837,1376073165⟩ : CM31Exact) := by
  change circleCM (g ^ ((136315904 : Int) + 268435456)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_260 geometry_power_28
  decide

theorem geometry_A_263 : circleCM (g ^ (941622272 : Int)) = (⟨1376073165,1717625810⟩ : CM31Exact) := by
  change circleCM (g ^ ((404751360 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_262 geometry_power_29
  decide

theorem geometry_A_264 : circleCM (g ^ (69207040 : Int)) = (⟨778346524,2089805548⟩ : CM31Exact) := by
  change circleCM (g ^ ((2098176 : Int) + 67108864)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_256 geometry_power_26
  decide

theorem geometry_A_265 : circleCM (g ^ (606077952 : Int)) = (⟨2089805548,1369137123⟩ : CM31Exact) := by
  change circleCM (g ^ ((69207040 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_264 geometry_power_29
  decide

theorem geometry_A_266 : circleCM (g ^ (337642496 : Int)) = (⟨1132767988,594038315⟩ : CM31Exact) := by
  change circleCM (g ^ ((69207040 : Int) + 268435456)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_264 geometry_power_28
  decide

theorem geometry_A_267 : circleCM (g ^ (874513408 : Int)) = (⟨594038315,1014715659⟩ : CM31Exact) := by
  change circleCM (g ^ ((337642496 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_266 geometry_power_29
  decide

theorem geometry_A_268 : circleCM (g ^ (203424768 : Int)) = (⟨2078867071,276497442⟩ : CM31Exact) := by
  change circleCM (g ^ ((69207040 : Int) + 134217728)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_264 geometry_power_27
  decide

theorem geometry_A_269 : circleCM (g ^ (740295680 : Int)) = (⟨276497442,68616576⟩ : CM31Exact) := by
  change circleCM (g ^ ((203424768 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_268 geometry_power_29
  decide

theorem geometry_A_270 : circleCM (g ^ (471860224 : Int)) = (⟨22088804,47256722⟩ : CM31Exact) := by
  change circleCM (g ^ ((203424768 : Int) + 268435456)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_268 geometry_power_28
  decide

theorem geometry_A_271 : circleCM (g ^ (1008731136 : Int)) = (⟨47256722,2125394843⟩ : CM31Exact) := by
  change circleCM (g ^ ((471860224 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_270 geometry_power_29
  decide

theorem geometry_A_272 : circleCM (g ^ (35652608 : Int)) = (⟨2089806413,155403522⟩ : CM31Exact) := by
  change circleCM (g ^ ((2098176 : Int) + 33554432)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_256 geometry_power_25
  decide

theorem geometry_A_273 : circleCM (g ^ (572523520 : Int)) = (⟨155403522,57677234⟩ : CM31Exact) := by
  change circleCM (g ^ ((35652608 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_272 geometry_power_29
  decide

theorem geometry_A_274 : circleCM (g ^ (304088064 : Int)) = (⟨396887507,760876211⟩ : CM31Exact) := by
  change circleCM (g ^ ((35652608 : Int) + 268435456)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_272 geometry_power_28
  decide

theorem geometry_A_275 : circleCM (g ^ (840958976 : Int)) = (⟨760876211,1750596140⟩ : CM31Exact) := by
  change circleCM (g ^ ((304088064 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_274 geometry_power_29
  decide

theorem geometry_A_276 : circleCM (g ^ (169870336 : Int)) = (⟨1005915392,1867478512⟩ : CM31Exact) := by
  change circleCM (g ^ ((35652608 : Int) + 134217728)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_272 geometry_power_27
  decide

theorem geometry_A_277 : circleCM (g ^ (706741248 : Int)) = (⟨1867478512,1141568255⟩ : CM31Exact) := by
  change circleCM (g ^ ((169870336 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_276 geometry_power_29
  decide

theorem geometry_A_278 : circleCM (g ^ (438305792 : Int)) = (⟨1098427204,880292698⟩ : CM31Exact) := by
  change circleCM (g ^ ((169870336 : Int) + 268435456)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_276 geometry_power_28
  decide

theorem geometry_A_279 : circleCM (g ^ (975176704 : Int)) = (⟨880292698,1049056443⟩ : CM31Exact) := by
  change circleCM (g ^ ((438305792 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_278 geometry_power_29
  decide

theorem geometry_A_280 : circleCM (g ^ (102761472 : Int)) = (⟨10571466,1530894063⟩ : CM31Exact) := by
  change circleCM (g ^ ((35652608 : Int) + 67108864)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_272 geometry_power_26
  decide

theorem geometry_A_281 : circleCM (g ^ (639632384 : Int)) = (⟨1530894063,2136912181⟩ : CM31Exact) := by
  change circleCM (g ^ ((102761472 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_280 geometry_power_29
  decide

theorem geometry_A_282 : circleCM (g ^ (371196928 : Int)) = (⟨1927076832,605215390⟩ : CM31Exact) := by
  change circleCM (g ^ ((102761472 : Int) + 268435456)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_280 geometry_power_28
  decide

theorem geometry_A_283 : circleCM (g ^ (908067840 : Int)) = (⟨605215390,220406815⟩ : CM31Exact) := by
  change circleCM (g ^ ((371196928 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_282 geometry_power_29
  decide

theorem geometry_A_284 : circleCM (g ^ (236979200 : Int)) = (⟨1461025413,1421466600⟩ : CM31Exact) := by
  change circleCM (g ^ ((102761472 : Int) + 134217728)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_280 geometry_power_27
  decide

theorem geometry_A_285 : circleCM (g ^ (773850112 : Int)) = (⟨1421466600,686458234⟩ : CM31Exact) := by
  change circleCM (g ^ ((236979200 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_284 geometry_power_29
  decide

theorem geometry_A_286 : circleCM (g ^ (505414656 : Int)) = (⟨725035983,816938404⟩ : CM31Exact) := by
  change circleCM (g ^ ((236979200 : Int) + 268435456)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_284 geometry_power_28
  decide

theorem geometry_A_287 : circleCM (g ^ (1042285568 : Int)) = (⟨816938404,1422447664⟩ : CM31Exact) := by
  change circleCM (g ^ ((505414656 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_286 geometry_power_29
  decide

theorem geometry_A_288 : circleCM (g ^ (18875392 : Int)) = (⟨381944357,1303428041⟩ : CM31Exact) := by
  change circleCM (g ^ ((2098176 : Int) + 16777216)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_256 geometry_power_24
  decide

theorem geometry_A_289 : circleCM (g ^ (555746304 : Int)) = (⟨1303428041,1765539290⟩ : CM31Exact) := by
  change circleCM (g ^ ((18875392 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_288 geometry_power_29
  decide

theorem geometry_A_290 : circleCM (g ^ (287310848 : Int)) = (⟨1593271412,1557280492⟩ : CM31Exact) := by
  change circleCM (g ^ ((18875392 : Int) + 268435456)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_288 geometry_power_28
  decide

theorem geometry_A_291 : circleCM (g ^ (824181760 : Int)) = (⟨1557280492,554212235⟩ : CM31Exact) := by
  change circleCM (g ^ ((287310848 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_290 geometry_power_29
  decide

theorem geometry_A_292 : circleCM (g ^ (153093120 : Int)) = (⟨2095613886,527857063⟩ : CM31Exact) := by
  change circleCM (g ^ ((18875392 : Int) + 134217728)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_288 geometry_power_27
  decide

theorem geometry_A_293 : circleCM (g ^ (689964032 : Int)) = (⟨527857063,51869761⟩ : CM31Exact) := by
  change circleCM (g ^ ((153093120 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_292 geometry_power_29
  decide

theorem geometry_A_294 : circleCM (g ^ (421528576 : Int)) = (⟨2125667422,1995711117⟩ : CM31Exact) := by
  change circleCM (g ^ ((153093120 : Int) + 268435456)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_292 geometry_power_28
  decide

theorem geometry_A_295 : circleCM (g ^ (958399488 : Int)) = (⟨1995711117,21816225⟩ : CM31Exact) := by
  change circleCM (g ^ ((421528576 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_294 geometry_power_29
  decide

theorem geometry_A_296 : circleCM (g ^ (85984256 : Int)) = (⟨1589276025,1583924546⟩ : CM31Exact) := by
  change circleCM (g ^ ((18875392 : Int) + 67108864)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_288 geometry_power_26
  decide

theorem geometry_A_297 : circleCM (g ^ (622855168 : Int)) = (⟨1583924546,558207622⟩ : CM31Exact) := by
  change circleCM (g ^ ((85984256 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_296 geometry_power_29
  decide

theorem geometry_A_298 : circleCM (g ^ (354419712 : Int)) = (⟨425606435,736395182⟩ : CM31Exact) := by
  change circleCM (g ^ ((85984256 : Int) + 268435456)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_296 geometry_power_28
  decide

theorem geometry_A_299 : circleCM (g ^ (891290624 : Int)) = (⟨736395182,1721877212⟩ : CM31Exact) := by
  change circleCM (g ^ ((354419712 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_298 geometry_power_29
  decide

theorem geometry_A_300 : circleCM (g ^ (220201984 : Int)) = (⟨820025422,857904003⟩ : CM31Exact) := by
  change circleCM (g ^ ((85984256 : Int) + 134217728)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_296 geometry_power_27
  decide

theorem geometry_A_301 : circleCM (g ^ (757072896 : Int)) = (⟨857904003,1327458225⟩ : CM31Exact) := by
  change circleCM (g ^ ((220201984 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_300 geometry_power_29
  decide

theorem geometry_A_302 : circleCM (g ^ (488637440 : Int)) = (⟨367584259,2107277889⟩ : CM31Exact) := by
  change circleCM (g ^ ((220201984 : Int) + 268435456)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_300 geometry_power_28
  decide

theorem geometry_A_303 : circleCM (g ^ (1025508352 : Int)) = (⟨2107277889,1779899388⟩ : CM31Exact) := by
  change circleCM (g ^ ((488637440 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_302 geometry_power_29
  decide

theorem geometry_A_304 : circleCM (g ^ (52429824 : Int)) = (⟨1845204024,116979180⟩ : CM31Exact) := by
  change circleCM (g ^ ((18875392 : Int) + 33554432)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_288 geometry_power_25
  decide

theorem geometry_A_305 : circleCM (g ^ (589300736 : Int)) = (⟨116979180,302279623⟩ : CM31Exact) := by
  change circleCM (g ^ ((52429824 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_304 geometry_power_29
  decide

theorem geometry_A_306 : circleCM (g ^ (320865280 : Int)) = (⟨1158837492,819566845⟩ : CM31Exact) := by
  change circleCM (g ^ ((52429824 : Int) + 268435456)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_304 geometry_power_28
  decide

theorem geometry_A_307 : circleCM (g ^ (857736192 : Int)) = (⟨819566845,988646155⟩ : CM31Exact) := by
  change circleCM (g ^ ((320865280 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_306 geometry_power_29
  decide

theorem geometry_A_308 : circleCM (g ^ (186647552 : Int)) = (⟨1766982315,596409291⟩ : CM31Exact) := by
  change circleCM (g ^ ((52429824 : Int) + 134217728)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_304 geometry_power_27
  decide

theorem geometry_A_309 : circleCM (g ^ (723518464 : Int)) = (⟨596409291,380501332⟩ : CM31Exact) := by
  change circleCM (g ^ ((186647552 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_308 geometry_power_29
  decide

theorem geometry_A_310 : circleCM (g ^ (455083008 : Int)) = (⟨1060867294,1016052282⟩ : CM31Exact) := by
  change circleCM (g ^ ((186647552 : Int) + 268435456)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_308 geometry_power_28
  decide

theorem geometry_A_311 : circleCM (g ^ (991953920 : Int)) = (⟨1016052282,1086616353⟩ : CM31Exact) := by
  change circleCM (g ^ ((455083008 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_310 geometry_power_29
  decide

theorem geometry_A_312 : circleCM (g ^ (119538688 : Int)) = (⟨15470579,1643565293⟩ : CM31Exact) := by
  change circleCM (g ^ ((52429824 : Int) + 67108864)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_304 geometry_power_26
  decide

theorem geometry_A_313 : circleCM (g ^ (656409600 : Int)) = (⟨1643565293,2132013068⟩ : CM31Exact) := by
  change circleCM (g ^ ((119538688 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_312 geometry_power_29
  decide

theorem geometry_A_314 : circleCM (g ^ (387974144 : Int)) = (⟨1886413538,1618829578⟩ : CM31Exact) := by
  change circleCM (g ^ ((119538688 : Int) + 268435456)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_312 geometry_power_28
  decide

theorem geometry_A_315 : circleCM (g ^ (924845056 : Int)) = (⟨1618829578,261070109⟩ : CM31Exact) := by
  change circleCM (g ^ ((387974144 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_314 geometry_power_29
  decide

theorem geometry_A_316 : circleCM (g ^ (253756416 : Int)) = (⟨1399753701,1692335411⟩ : CM31Exact) := by
  change circleCM (g ^ ((119538688 : Int) + 134217728)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_312 geometry_power_27
  decide

theorem geometry_A_317 : circleCM (g ^ (790627328 : Int)) = (⟨1692335411,747729946⟩ : CM31Exact) := by
  change circleCM (g ^ ((253756416 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_316 geometry_power_29
  decide

theorem geometry_A_318 : circleCM (g ^ (522191872 : Int)) = (⟨1150072909,950473072⟩ : CM31Exact) := by
  change circleCM (g ^ ((253756416 : Int) + 268435456)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_316 geometry_power_28
  decide

theorem geometry_A_319 : circleCM (g ^ (1059062784 : Int)) = (⟨950473072,997410738⟩ : CM31Exact) := by
  change circleCM (g ^ ((522191872 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_318 geometry_power_29
  decide

theorem geometryABlock4_certificate (j : Fin 64) :
    CanonCM31 (geometryRawCM (geometryABlock4[j.val]' (by change j.val < 64; exact j.isLt))) ∧
    absCM31 (geometryRawCM (geometryABlock4[j.val]' (by change j.val < 64; exact j.isLt))) =
      circleCM (g ^ (1024 + 2097152 * (reverseBits 9 (256 + j.val) : Int))) := by
  rcases j with ⟨j,hj⟩
  interval_cases j
  all_goals simp only [geometryABlock4, List.getElem_cons_zero, List.getElem_cons_succ]
  · constructor
    · change 785785922 < 2147483647 ∧ 1967683322 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (256 + 0) : Int)) = 2098176 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_256.symm
  · constructor
    · change 1967683322 < 2147483647 ∧ 1361697725 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (256 + 1) : Int)) = 538969088 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_257.symm
  · constructor
    · change 1302242334 < 2147483647 ∧ 693913202 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (256 + 2) : Int)) = 270533632 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_258.symm
  · constructor
    · change 693913202 < 2147483647 ∧ 845241313 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (256 + 3) : Int)) = 807404544 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_259.symm
  · constructor
    · change 1932511129 < 2147483647 ∧ 687696804 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (256 + 4) : Int)) = 136315904 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_260.symm
  · constructor
    · change 687696804 < 2147483647 ∧ 214972518 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (256 + 5) : Int)) = 673186816 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_261.symm
  · constructor
    · change 429857837 < 2147483647 ∧ 1376073165 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (256 + 6) : Int)) = 404751360 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_262.symm
  · constructor
    · change 1376073165 < 2147483647 ∧ 1717625810 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (256 + 7) : Int)) = 941622272 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_263.symm
  · constructor
    · change 778346524 < 2147483647 ∧ 2089805548 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (256 + 8) : Int)) = 69207040 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_264.symm
  · constructor
    · change 2089805548 < 2147483647 ∧ 1369137123 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (256 + 9) : Int)) = 606077952 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_265.symm
  · constructor
    · change 1132767988 < 2147483647 ∧ 594038315 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (256 + 10) : Int)) = 337642496 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_266.symm
  · constructor
    · change 594038315 < 2147483647 ∧ 1014715659 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (256 + 11) : Int)) = 874513408 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_267.symm
  · constructor
    · change 2078867071 < 2147483647 ∧ 276497442 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (256 + 12) : Int)) = 203424768 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_268.symm
  · constructor
    · change 276497442 < 2147483647 ∧ 68616576 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (256 + 13) : Int)) = 740295680 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_269.symm
  · constructor
    · change 22088804 < 2147483647 ∧ 47256722 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (256 + 14) : Int)) = 471860224 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_270.symm
  · constructor
    · change 47256722 < 2147483647 ∧ 2125394843 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (256 + 15) : Int)) = 1008731136 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_271.symm
  · constructor
    · change 2089806413 < 2147483647 ∧ 155403522 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (256 + 16) : Int)) = 35652608 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_272.symm
  · constructor
    · change 155403522 < 2147483647 ∧ 57677234 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (256 + 17) : Int)) = 572523520 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_273.symm
  · constructor
    · change 396887507 < 2147483647 ∧ 760876211 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (256 + 18) : Int)) = 304088064 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_274.symm
  · constructor
    · change 760876211 < 2147483647 ∧ 1750596140 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (256 + 19) : Int)) = 840958976 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_275.symm
  · constructor
    · change 1005915392 < 2147483647 ∧ 1867478512 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (256 + 20) : Int)) = 169870336 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_276.symm
  · constructor
    · change 1867478512 < 2147483647 ∧ 1141568255 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (256 + 21) : Int)) = 706741248 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_277.symm
  · constructor
    · change 1098427204 < 2147483647 ∧ 880292698 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (256 + 22) : Int)) = 438305792 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_278.symm
  · constructor
    · change 880292698 < 2147483647 ∧ 1049056443 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (256 + 23) : Int)) = 975176704 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_279.symm
  · constructor
    · change 10571466 < 2147483647 ∧ 1530894063 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (256 + 24) : Int)) = 102761472 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_280.symm
  · constructor
    · change 1530894063 < 2147483647 ∧ 2136912181 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (256 + 25) : Int)) = 639632384 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_281.symm
  · constructor
    · change 1927076832 < 2147483647 ∧ 605215390 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (256 + 26) : Int)) = 371196928 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_282.symm
  · constructor
    · change 605215390 < 2147483647 ∧ 220406815 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (256 + 27) : Int)) = 908067840 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_283.symm
  · constructor
    · change 1461025413 < 2147483647 ∧ 1421466600 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (256 + 28) : Int)) = 236979200 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_284.symm
  · constructor
    · change 1421466600 < 2147483647 ∧ 686458234 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (256 + 29) : Int)) = 773850112 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_285.symm
  · constructor
    · change 725035983 < 2147483647 ∧ 816938404 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (256 + 30) : Int)) = 505414656 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_286.symm
  · constructor
    · change 816938404 < 2147483647 ∧ 1422447664 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (256 + 31) : Int)) = 1042285568 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_287.symm
  · constructor
    · change 381944357 < 2147483647 ∧ 1303428041 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (256 + 32) : Int)) = 18875392 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_288.symm
  · constructor
    · change 1303428041 < 2147483647 ∧ 1765539290 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (256 + 33) : Int)) = 555746304 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_289.symm
  · constructor
    · change 1593271412 < 2147483647 ∧ 1557280492 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (256 + 34) : Int)) = 287310848 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_290.symm
  · constructor
    · change 1557280492 < 2147483647 ∧ 554212235 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (256 + 35) : Int)) = 824181760 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_291.symm
  · constructor
    · change 2095613886 < 2147483647 ∧ 527857063 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (256 + 36) : Int)) = 153093120 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_292.symm
  · constructor
    · change 527857063 < 2147483647 ∧ 51869761 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (256 + 37) : Int)) = 689964032 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_293.symm
  · constructor
    · change 2125667422 < 2147483647 ∧ 1995711117 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (256 + 38) : Int)) = 421528576 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_294.symm
  · constructor
    · change 1995711117 < 2147483647 ∧ 21816225 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (256 + 39) : Int)) = 958399488 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_295.symm
  · constructor
    · change 1589276025 < 2147483647 ∧ 1583924546 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (256 + 40) : Int)) = 85984256 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_296.symm
  · constructor
    · change 1583924546 < 2147483647 ∧ 558207622 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (256 + 41) : Int)) = 622855168 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_297.symm
  · constructor
    · change 425606435 < 2147483647 ∧ 736395182 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (256 + 42) : Int)) = 354419712 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_298.symm
  · constructor
    · change 736395182 < 2147483647 ∧ 1721877212 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (256 + 43) : Int)) = 891290624 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_299.symm
  · constructor
    · change 820025422 < 2147483647 ∧ 857904003 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (256 + 44) : Int)) = 220201984 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_300.symm
  · constructor
    · change 857904003 < 2147483647 ∧ 1327458225 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (256 + 45) : Int)) = 757072896 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_301.symm
  · constructor
    · change 367584259 < 2147483647 ∧ 2107277889 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (256 + 46) : Int)) = 488637440 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_302.symm
  · constructor
    · change 2107277889 < 2147483647 ∧ 1779899388 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (256 + 47) : Int)) = 1025508352 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_303.symm
  · constructor
    · change 1845204024 < 2147483647 ∧ 116979180 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (256 + 48) : Int)) = 52429824 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_304.symm
  · constructor
    · change 116979180 < 2147483647 ∧ 302279623 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (256 + 49) : Int)) = 589300736 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_305.symm
  · constructor
    · change 1158837492 < 2147483647 ∧ 819566845 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (256 + 50) : Int)) = 320865280 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_306.symm
  · constructor
    · change 819566845 < 2147483647 ∧ 988646155 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (256 + 51) : Int)) = 857736192 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_307.symm
  · constructor
    · change 1766982315 < 2147483647 ∧ 596409291 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (256 + 52) : Int)) = 186647552 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_308.symm
  · constructor
    · change 596409291 < 2147483647 ∧ 380501332 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (256 + 53) : Int)) = 723518464 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_309.symm
  · constructor
    · change 1060867294 < 2147483647 ∧ 1016052282 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (256 + 54) : Int)) = 455083008 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_310.symm
  · constructor
    · change 1016052282 < 2147483647 ∧ 1086616353 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (256 + 55) : Int)) = 991953920 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_311.symm
  · constructor
    · change 15470579 < 2147483647 ∧ 1643565293 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (256 + 56) : Int)) = 119538688 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_312.symm
  · constructor
    · change 1643565293 < 2147483647 ∧ 2132013068 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (256 + 57) : Int)) = 656409600 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_313.symm
  · constructor
    · change 1886413538 < 2147483647 ∧ 1618829578 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (256 + 58) : Int)) = 387974144 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_314.symm
  · constructor
    · change 1618829578 < 2147483647 ∧ 261070109 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (256 + 59) : Int)) = 924845056 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_315.symm
  · constructor
    · change 1399753701 < 2147483647 ∧ 1692335411 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (256 + 60) : Int)) = 253756416 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_316.symm
  · constructor
    · change 1692335411 < 2147483647 ∧ 747729946 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (256 + 61) : Int)) = 790627328 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_317.symm
  · constructor
    · change 1150072909 < 2147483647 ∧ 950473072 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (256 + 62) : Int)) = 522191872 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_318.symm
  · constructor
    · change 950473072 < 2147483647 ∧ 997410738 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (256 + 63) : Int)) = 1059062784 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_319.symm

#print axioms geometry_A_256
#print axioms geometry_A_257
#print axioms geometry_A_258
#print axioms geometry_A_259
#print axioms geometry_A_260
#print axioms geometry_A_261
#print axioms geometry_A_262
#print axioms geometry_A_263
#print axioms geometry_A_264
#print axioms geometry_A_265
#print axioms geometry_A_266
#print axioms geometry_A_267
#print axioms geometry_A_268
#print axioms geometry_A_269
#print axioms geometry_A_270
#print axioms geometry_A_271
#print axioms geometry_A_272
#print axioms geometry_A_273
#print axioms geometry_A_274
#print axioms geometry_A_275
#print axioms geometry_A_276
#print axioms geometry_A_277
#print axioms geometry_A_278
#print axioms geometry_A_279
#print axioms geometry_A_280
#print axioms geometry_A_281
#print axioms geometry_A_282
#print axioms geometry_A_283
#print axioms geometry_A_284
#print axioms geometry_A_285
#print axioms geometry_A_286
#print axioms geometry_A_287
#print axioms geometry_A_288
#print axioms geometry_A_289
#print axioms geometry_A_290
#print axioms geometry_A_291
#print axioms geometry_A_292
#print axioms geometry_A_293
#print axioms geometry_A_294
#print axioms geometry_A_295
#print axioms geometry_A_296
#print axioms geometry_A_297
#print axioms geometry_A_298
#print axioms geometry_A_299
#print axioms geometry_A_300
#print axioms geometry_A_301
#print axioms geometry_A_302
#print axioms geometry_A_303
#print axioms geometry_A_304
#print axioms geometry_A_305
#print axioms geometry_A_306
#print axioms geometry_A_307
#print axioms geometry_A_308
#print axioms geometry_A_309
#print axioms geometry_A_310
#print axioms geometry_A_311
#print axioms geometry_A_312
#print axioms geometry_A_313
#print axioms geometry_A_314
#print axioms geometry_A_315
#print axioms geometry_A_316
#print axioms geometry_A_317
#print axioms geometry_A_318
#print axioms geometry_A_319
#print axioms geometryABlock4_certificate
end AspisRefine
