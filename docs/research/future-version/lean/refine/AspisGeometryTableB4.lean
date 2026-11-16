import AspisGeometryTableB3

namespace AspisRefine
open AspisCircleGroupOrder AspisV8R15.ExactTowerBase

open Aeneas Aeneas.Std AspisX1 AspisV5FriBitReverse

def geometryBBlock4 : List (U32 × U32) := [
  (595037635#u32,2111542451#u32),
  (433157739#u32,937025459#u32),
  (100684459#u32,1640456458#u32),
  (1936161103#u32,1911011743#u32),
  (2008329732#u32,1737289791#u32),
  (748970643#u32,485565246#u32),
  (1220431105#u32,100455014#u32),
  (1661468032#u32,1401616134#u32),
  (798338207#u32,2110850421#u32),
  (1219048271#u32,773733831#u32),
  (1789955189#u32,505997887#u32),
  (321157045#u32,133308492#u32),
  (1819903752#u32,1929668715#u32),
  (354559414#u32,1412186133#u32),
  (683528853#u32,193776762#u32),
  (1371420477#u32,247094679#u32),
  (1964662320#u32,1382435771#u32),
  (1249682376#u32,474254021#u32),
  (150937652#u32,383732090#u32),
  (588173577#u32,946133187#u32),
  (1250840269#u32,386418603#u32),
  (122969455#u32,311337502#u32),
  (332209582#u32,331411357#u32),
  (2021756148#u32,85056840#u32),
  (1631496031#u32,481893475#u32),
  (964719250#u32,1012108343#u32),
  (168460970#u32,1615303811#u32),
  (1764389290#u32,1617898495#u32),
  (422755315#u32,374503008#u32),
  (1920015819#u32,2017323756#u32),
  (719706205#u32,1755223690#u32),
  (1871020210#u32,2067959207#u32),
  (1421883301#u32,1767600112#u32),
  (1742158212#u32,947474543#u32),
  (848823435#u32,1634673682#u32),
  (47282233#u32,1973840192#u32),
  (1318914216#u32,1663922738#u32),
  (500001204#u32,1350892375#u32),
  (2079323762#u32,1208852267#u32),
  (1386607805#u32,2069854787#u32),
  (729011542#u32,952009042#u32),
  (1995718635#u32,990602029#u32),
  (1079208008#u32,2008108071#u32),
  (985150678#u32,1044660427#u32),
  (782570832#u32,476532960#u32),
  (649844810#u32,475157379#u32),
  (1462196868#u32,1013065725#u32),
  (405825245#u32,2000126861#u32),
  (606906923#u32,1264738384#u32),
  (875583808#u32,1932435950#u32),
  (1771477961#u32,772209956#u32),
  (1153435498#u32,735309441#u32),
  (291679777#u32,1578449442#u32),
  (1036739736#u32,4090232#u32),
  (1954195642#u32,800757595#u32),
  (3045475#u32,162418948#u32),
  (953139263#u32,265503960#u32),
  (1255153497#u32,1873206092#u32),
  (1109468214#u32,24685739#u32),
  (1194288306#u32,1664016260#u32),
  (1954241062#u32,1820169310#u32),
  (461636029#u32,555407991#u32),
  (878071934#u32,497955134#u32),
  (1274127696#u32,398642911#u32)]

theorem geometry_B_256 : circleCM (g ^ (4096 : Int)) = (⟨595037635,2111542451⟩ : CM31Exact) := by
  change circleCM (g ^ ((0 : Int) + 4096)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_0 geometry_power_12
  decide

theorem geometry_B_257 : circleCM (g ^ (1052672 : Int)) = (⟨433157739,937025459⟩ : CM31Exact) := by
  change circleCM (g ^ ((4096 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_256 geometry_power_20
  decide

theorem geometry_B_258 : circleCM (g ^ (528384 : Int)) = (⟨100684459,1640456458⟩ : CM31Exact) := by
  change circleCM (g ^ ((4096 : Int) + 524288)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_256 geometry_power_19
  decide

theorem geometry_B_259 : circleCM (g ^ (1576960 : Int)) = (⟨1936161103,1911011743⟩ : CM31Exact) := by
  change circleCM (g ^ ((528384 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_258 geometry_power_20
  decide

theorem geometry_B_260 : circleCM (g ^ (266240 : Int)) = (⟨2008329732,1737289791⟩ : CM31Exact) := by
  change circleCM (g ^ ((4096 : Int) + 262144)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_256 geometry_power_18
  decide

theorem geometry_B_261 : circleCM (g ^ (1314816 : Int)) = (⟨748970643,485565246⟩ : CM31Exact) := by
  change circleCM (g ^ ((266240 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_260 geometry_power_20
  decide

theorem geometry_B_262 : circleCM (g ^ (790528 : Int)) = (⟨1220431105,100455014⟩ : CM31Exact) := by
  change circleCM (g ^ ((266240 : Int) + 524288)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_260 geometry_power_19
  decide

theorem geometry_B_263 : circleCM (g ^ (1839104 : Int)) = (⟨1661468032,1401616134⟩ : CM31Exact) := by
  change circleCM (g ^ ((790528 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_262 geometry_power_20
  decide

theorem geometry_B_264 : circleCM (g ^ (135168 : Int)) = (⟨798338207,2110850421⟩ : CM31Exact) := by
  change circleCM (g ^ ((4096 : Int) + 131072)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_256 geometry_power_17
  decide

theorem geometry_B_265 : circleCM (g ^ (1183744 : Int)) = (⟨1219048271,773733831⟩ : CM31Exact) := by
  change circleCM (g ^ ((135168 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_264 geometry_power_20
  decide

theorem geometry_B_266 : circleCM (g ^ (659456 : Int)) = (⟨1789955189,505997887⟩ : CM31Exact) := by
  change circleCM (g ^ ((135168 : Int) + 524288)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_264 geometry_power_19
  decide

theorem geometry_B_267 : circleCM (g ^ (1708032 : Int)) = (⟨321157045,133308492⟩ : CM31Exact) := by
  change circleCM (g ^ ((659456 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_266 geometry_power_20
  decide

theorem geometry_B_268 : circleCM (g ^ (397312 : Int)) = (⟨1819903752,1929668715⟩ : CM31Exact) := by
  change circleCM (g ^ ((135168 : Int) + 262144)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_264 geometry_power_18
  decide

theorem geometry_B_269 : circleCM (g ^ (1445888 : Int)) = (⟨354559414,1412186133⟩ : CM31Exact) := by
  change circleCM (g ^ ((397312 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_268 geometry_power_20
  decide

theorem geometry_B_270 : circleCM (g ^ (921600 : Int)) = (⟨683528853,193776762⟩ : CM31Exact) := by
  change circleCM (g ^ ((397312 : Int) + 524288)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_268 geometry_power_19
  decide

theorem geometry_B_271 : circleCM (g ^ (1970176 : Int)) = (⟨1371420477,247094679⟩ : CM31Exact) := by
  change circleCM (g ^ ((921600 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_270 geometry_power_20
  decide

theorem geometry_B_272 : circleCM (g ^ (69632 : Int)) = (⟨1964662320,1382435771⟩ : CM31Exact) := by
  change circleCM (g ^ ((4096 : Int) + 65536)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_256 geometry_power_16
  decide

theorem geometry_B_273 : circleCM (g ^ (1118208 : Int)) = (⟨1249682376,474254021⟩ : CM31Exact) := by
  change circleCM (g ^ ((69632 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_272 geometry_power_20
  decide

theorem geometry_B_274 : circleCM (g ^ (593920 : Int)) = (⟨150937652,383732090⟩ : CM31Exact) := by
  change circleCM (g ^ ((69632 : Int) + 524288)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_272 geometry_power_19
  decide

theorem geometry_B_275 : circleCM (g ^ (1642496 : Int)) = (⟨588173577,946133187⟩ : CM31Exact) := by
  change circleCM (g ^ ((593920 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_274 geometry_power_20
  decide

theorem geometry_B_276 : circleCM (g ^ (331776 : Int)) = (⟨1250840269,386418603⟩ : CM31Exact) := by
  change circleCM (g ^ ((69632 : Int) + 262144)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_272 geometry_power_18
  decide

theorem geometry_B_277 : circleCM (g ^ (1380352 : Int)) = (⟨122969455,311337502⟩ : CM31Exact) := by
  change circleCM (g ^ ((331776 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_276 geometry_power_20
  decide

theorem geometry_B_278 : circleCM (g ^ (856064 : Int)) = (⟨332209582,331411357⟩ : CM31Exact) := by
  change circleCM (g ^ ((331776 : Int) + 524288)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_276 geometry_power_19
  decide

theorem geometry_B_279 : circleCM (g ^ (1904640 : Int)) = (⟨2021756148,85056840⟩ : CM31Exact) := by
  change circleCM (g ^ ((856064 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_278 geometry_power_20
  decide

theorem geometry_B_280 : circleCM (g ^ (200704 : Int)) = (⟨1631496031,481893475⟩ : CM31Exact) := by
  change circleCM (g ^ ((69632 : Int) + 131072)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_272 geometry_power_17
  decide

theorem geometry_B_281 : circleCM (g ^ (1249280 : Int)) = (⟨964719250,1012108343⟩ : CM31Exact) := by
  change circleCM (g ^ ((200704 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_280 geometry_power_20
  decide

theorem geometry_B_282 : circleCM (g ^ (724992 : Int)) = (⟨168460970,1615303811⟩ : CM31Exact) := by
  change circleCM (g ^ ((200704 : Int) + 524288)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_280 geometry_power_19
  decide

theorem geometry_B_283 : circleCM (g ^ (1773568 : Int)) = (⟨1764389290,1617898495⟩ : CM31Exact) := by
  change circleCM (g ^ ((724992 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_282 geometry_power_20
  decide

theorem geometry_B_284 : circleCM (g ^ (462848 : Int)) = (⟨422755315,374503008⟩ : CM31Exact) := by
  change circleCM (g ^ ((200704 : Int) + 262144)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_280 geometry_power_18
  decide

theorem geometry_B_285 : circleCM (g ^ (1511424 : Int)) = (⟨1920015819,2017323756⟩ : CM31Exact) := by
  change circleCM (g ^ ((462848 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_284 geometry_power_20
  decide

theorem geometry_B_286 : circleCM (g ^ (987136 : Int)) = (⟨719706205,1755223690⟩ : CM31Exact) := by
  change circleCM (g ^ ((462848 : Int) + 524288)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_284 geometry_power_19
  decide

theorem geometry_B_287 : circleCM (g ^ (2035712 : Int)) = (⟨1871020210,2067959207⟩ : CM31Exact) := by
  change circleCM (g ^ ((987136 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_286 geometry_power_20
  decide

theorem geometry_B_288 : circleCM (g ^ (36864 : Int)) = (⟨1421883301,1767600112⟩ : CM31Exact) := by
  change circleCM (g ^ ((4096 : Int) + 32768)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_256 geometry_power_15
  decide

theorem geometry_B_289 : circleCM (g ^ (1085440 : Int)) = (⟨1742158212,947474543⟩ : CM31Exact) := by
  change circleCM (g ^ ((36864 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_288 geometry_power_20
  decide

theorem geometry_B_290 : circleCM (g ^ (561152 : Int)) = (⟨848823435,1634673682⟩ : CM31Exact) := by
  change circleCM (g ^ ((36864 : Int) + 524288)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_288 geometry_power_19
  decide

theorem geometry_B_291 : circleCM (g ^ (1609728 : Int)) = (⟨47282233,1973840192⟩ : CM31Exact) := by
  change circleCM (g ^ ((561152 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_290 geometry_power_20
  decide

theorem geometry_B_292 : circleCM (g ^ (299008 : Int)) = (⟨1318914216,1663922738⟩ : CM31Exact) := by
  change circleCM (g ^ ((36864 : Int) + 262144)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_288 geometry_power_18
  decide

theorem geometry_B_293 : circleCM (g ^ (1347584 : Int)) = (⟨500001204,1350892375⟩ : CM31Exact) := by
  change circleCM (g ^ ((299008 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_292 geometry_power_20
  decide

theorem geometry_B_294 : circleCM (g ^ (823296 : Int)) = (⟨2079323762,1208852267⟩ : CM31Exact) := by
  change circleCM (g ^ ((299008 : Int) + 524288)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_292 geometry_power_19
  decide

theorem geometry_B_295 : circleCM (g ^ (1871872 : Int)) = (⟨1386607805,2069854787⟩ : CM31Exact) := by
  change circleCM (g ^ ((823296 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_294 geometry_power_20
  decide

theorem geometry_B_296 : circleCM (g ^ (167936 : Int)) = (⟨729011542,952009042⟩ : CM31Exact) := by
  change circleCM (g ^ ((36864 : Int) + 131072)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_288 geometry_power_17
  decide

theorem geometry_B_297 : circleCM (g ^ (1216512 : Int)) = (⟨1995718635,990602029⟩ : CM31Exact) := by
  change circleCM (g ^ ((167936 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_296 geometry_power_20
  decide

theorem geometry_B_298 : circleCM (g ^ (692224 : Int)) = (⟨1079208008,2008108071⟩ : CM31Exact) := by
  change circleCM (g ^ ((167936 : Int) + 524288)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_296 geometry_power_19
  decide

theorem geometry_B_299 : circleCM (g ^ (1740800 : Int)) = (⟨985150678,1044660427⟩ : CM31Exact) := by
  change circleCM (g ^ ((692224 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_298 geometry_power_20
  decide

theorem geometry_B_300 : circleCM (g ^ (430080 : Int)) = (⟨782570832,476532960⟩ : CM31Exact) := by
  change circleCM (g ^ ((167936 : Int) + 262144)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_296 geometry_power_18
  decide

theorem geometry_B_301 : circleCM (g ^ (1478656 : Int)) = (⟨649844810,475157379⟩ : CM31Exact) := by
  change circleCM (g ^ ((430080 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_300 geometry_power_20
  decide

theorem geometry_B_302 : circleCM (g ^ (954368 : Int)) = (⟨1462196868,1013065725⟩ : CM31Exact) := by
  change circleCM (g ^ ((430080 : Int) + 524288)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_300 geometry_power_19
  decide

theorem geometry_B_303 : circleCM (g ^ (2002944 : Int)) = (⟨405825245,2000126861⟩ : CM31Exact) := by
  change circleCM (g ^ ((954368 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_302 geometry_power_20
  decide

theorem geometry_B_304 : circleCM (g ^ (102400 : Int)) = (⟨606906923,1264738384⟩ : CM31Exact) := by
  change circleCM (g ^ ((36864 : Int) + 65536)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_288 geometry_power_16
  decide

theorem geometry_B_305 : circleCM (g ^ (1150976 : Int)) = (⟨875583808,1932435950⟩ : CM31Exact) := by
  change circleCM (g ^ ((102400 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_304 geometry_power_20
  decide

theorem geometry_B_306 : circleCM (g ^ (626688 : Int)) = (⟨1771477961,772209956⟩ : CM31Exact) := by
  change circleCM (g ^ ((102400 : Int) + 524288)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_304 geometry_power_19
  decide

theorem geometry_B_307 : circleCM (g ^ (1675264 : Int)) = (⟨1153435498,735309441⟩ : CM31Exact) := by
  change circleCM (g ^ ((626688 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_306 geometry_power_20
  decide

theorem geometry_B_308 : circleCM (g ^ (364544 : Int)) = (⟨291679777,1578449442⟩ : CM31Exact) := by
  change circleCM (g ^ ((102400 : Int) + 262144)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_304 geometry_power_18
  decide

theorem geometry_B_309 : circleCM (g ^ (1413120 : Int)) = (⟨1036739736,4090232⟩ : CM31Exact) := by
  change circleCM (g ^ ((364544 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_308 geometry_power_20
  decide

theorem geometry_B_310 : circleCM (g ^ (888832 : Int)) = (⟨1954195642,800757595⟩ : CM31Exact) := by
  change circleCM (g ^ ((364544 : Int) + 524288)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_308 geometry_power_19
  decide

theorem geometry_B_311 : circleCM (g ^ (1937408 : Int)) = (⟨3045475,162418948⟩ : CM31Exact) := by
  change circleCM (g ^ ((888832 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_310 geometry_power_20
  decide

theorem geometry_B_312 : circleCM (g ^ (233472 : Int)) = (⟨953139263,265503960⟩ : CM31Exact) := by
  change circleCM (g ^ ((102400 : Int) + 131072)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_304 geometry_power_17
  decide

theorem geometry_B_313 : circleCM (g ^ (1282048 : Int)) = (⟨1255153497,1873206092⟩ : CM31Exact) := by
  change circleCM (g ^ ((233472 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_312 geometry_power_20
  decide

theorem geometry_B_314 : circleCM (g ^ (757760 : Int)) = (⟨1109468214,24685739⟩ : CM31Exact) := by
  change circleCM (g ^ ((233472 : Int) + 524288)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_312 geometry_power_19
  decide

theorem geometry_B_315 : circleCM (g ^ (1806336 : Int)) = (⟨1194288306,1664016260⟩ : CM31Exact) := by
  change circleCM (g ^ ((757760 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_314 geometry_power_20
  decide

theorem geometry_B_316 : circleCM (g ^ (495616 : Int)) = (⟨1954241062,1820169310⟩ : CM31Exact) := by
  change circleCM (g ^ ((233472 : Int) + 262144)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_312 geometry_power_18
  decide

theorem geometry_B_317 : circleCM (g ^ (1544192 : Int)) = (⟨461636029,555407991⟩ : CM31Exact) := by
  change circleCM (g ^ ((495616 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_316 geometry_power_20
  decide

theorem geometry_B_318 : circleCM (g ^ (1019904 : Int)) = (⟨878071934,497955134⟩ : CM31Exact) := by
  change circleCM (g ^ ((495616 : Int) + 524288)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_316 geometry_power_19
  decide

theorem geometry_B_319 : circleCM (g ^ (2068480 : Int)) = (⟨1274127696,398642911⟩ : CM31Exact) := by
  change circleCM (g ^ ((1019904 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_318 geometry_power_20
  decide

theorem geometryBBlock4_certificate (j : Fin 64) :
    CanonCM31 (geometryRawCM (geometryBBlock4[j.val]' (by change j.val < 64; exact j.isLt))) ∧
    absCM31 (geometryRawCM (geometryBBlock4[j.val]' (by change j.val < 64; exact j.isLt))) =
      circleCM (g ^ (0 + 4096 * (reverseBits 9 (256 + j.val) : Int))) := by
  rcases j with ⟨j,hj⟩
  interval_cases j
  all_goals simp only [geometryBBlock4, List.getElem_cons_zero, List.getElem_cons_succ]
  · constructor
    · change 595037635 < 2147483647 ∧ 2111542451 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (256 + 0) : Int)) = 4096 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_256.symm
  · constructor
    · change 433157739 < 2147483647 ∧ 937025459 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (256 + 1) : Int)) = 1052672 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_257.symm
  · constructor
    · change 100684459 < 2147483647 ∧ 1640456458 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (256 + 2) : Int)) = 528384 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_258.symm
  · constructor
    · change 1936161103 < 2147483647 ∧ 1911011743 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (256 + 3) : Int)) = 1576960 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_259.symm
  · constructor
    · change 2008329732 < 2147483647 ∧ 1737289791 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (256 + 4) : Int)) = 266240 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_260.symm
  · constructor
    · change 748970643 < 2147483647 ∧ 485565246 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (256 + 5) : Int)) = 1314816 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_261.symm
  · constructor
    · change 1220431105 < 2147483647 ∧ 100455014 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (256 + 6) : Int)) = 790528 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_262.symm
  · constructor
    · change 1661468032 < 2147483647 ∧ 1401616134 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (256 + 7) : Int)) = 1839104 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_263.symm
  · constructor
    · change 798338207 < 2147483647 ∧ 2110850421 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (256 + 8) : Int)) = 135168 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_264.symm
  · constructor
    · change 1219048271 < 2147483647 ∧ 773733831 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (256 + 9) : Int)) = 1183744 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_265.symm
  · constructor
    · change 1789955189 < 2147483647 ∧ 505997887 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (256 + 10) : Int)) = 659456 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_266.symm
  · constructor
    · change 321157045 < 2147483647 ∧ 133308492 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (256 + 11) : Int)) = 1708032 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_267.symm
  · constructor
    · change 1819903752 < 2147483647 ∧ 1929668715 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (256 + 12) : Int)) = 397312 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_268.symm
  · constructor
    · change 354559414 < 2147483647 ∧ 1412186133 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (256 + 13) : Int)) = 1445888 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_269.symm
  · constructor
    · change 683528853 < 2147483647 ∧ 193776762 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (256 + 14) : Int)) = 921600 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_270.symm
  · constructor
    · change 1371420477 < 2147483647 ∧ 247094679 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (256 + 15) : Int)) = 1970176 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_271.symm
  · constructor
    · change 1964662320 < 2147483647 ∧ 1382435771 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (256 + 16) : Int)) = 69632 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_272.symm
  · constructor
    · change 1249682376 < 2147483647 ∧ 474254021 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (256 + 17) : Int)) = 1118208 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_273.symm
  · constructor
    · change 150937652 < 2147483647 ∧ 383732090 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (256 + 18) : Int)) = 593920 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_274.symm
  · constructor
    · change 588173577 < 2147483647 ∧ 946133187 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (256 + 19) : Int)) = 1642496 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_275.symm
  · constructor
    · change 1250840269 < 2147483647 ∧ 386418603 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (256 + 20) : Int)) = 331776 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_276.symm
  · constructor
    · change 122969455 < 2147483647 ∧ 311337502 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (256 + 21) : Int)) = 1380352 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_277.symm
  · constructor
    · change 332209582 < 2147483647 ∧ 331411357 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (256 + 22) : Int)) = 856064 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_278.symm
  · constructor
    · change 2021756148 < 2147483647 ∧ 85056840 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (256 + 23) : Int)) = 1904640 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_279.symm
  · constructor
    · change 1631496031 < 2147483647 ∧ 481893475 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (256 + 24) : Int)) = 200704 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_280.symm
  · constructor
    · change 964719250 < 2147483647 ∧ 1012108343 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (256 + 25) : Int)) = 1249280 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_281.symm
  · constructor
    · change 168460970 < 2147483647 ∧ 1615303811 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (256 + 26) : Int)) = 724992 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_282.symm
  · constructor
    · change 1764389290 < 2147483647 ∧ 1617898495 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (256 + 27) : Int)) = 1773568 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_283.symm
  · constructor
    · change 422755315 < 2147483647 ∧ 374503008 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (256 + 28) : Int)) = 462848 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_284.symm
  · constructor
    · change 1920015819 < 2147483647 ∧ 2017323756 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (256 + 29) : Int)) = 1511424 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_285.symm
  · constructor
    · change 719706205 < 2147483647 ∧ 1755223690 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (256 + 30) : Int)) = 987136 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_286.symm
  · constructor
    · change 1871020210 < 2147483647 ∧ 2067959207 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (256 + 31) : Int)) = 2035712 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_287.symm
  · constructor
    · change 1421883301 < 2147483647 ∧ 1767600112 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (256 + 32) : Int)) = 36864 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_288.symm
  · constructor
    · change 1742158212 < 2147483647 ∧ 947474543 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (256 + 33) : Int)) = 1085440 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_289.symm
  · constructor
    · change 848823435 < 2147483647 ∧ 1634673682 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (256 + 34) : Int)) = 561152 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_290.symm
  · constructor
    · change 47282233 < 2147483647 ∧ 1973840192 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (256 + 35) : Int)) = 1609728 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_291.symm
  · constructor
    · change 1318914216 < 2147483647 ∧ 1663922738 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (256 + 36) : Int)) = 299008 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_292.symm
  · constructor
    · change 500001204 < 2147483647 ∧ 1350892375 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (256 + 37) : Int)) = 1347584 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_293.symm
  · constructor
    · change 2079323762 < 2147483647 ∧ 1208852267 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (256 + 38) : Int)) = 823296 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_294.symm
  · constructor
    · change 1386607805 < 2147483647 ∧ 2069854787 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (256 + 39) : Int)) = 1871872 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_295.symm
  · constructor
    · change 729011542 < 2147483647 ∧ 952009042 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (256 + 40) : Int)) = 167936 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_296.symm
  · constructor
    · change 1995718635 < 2147483647 ∧ 990602029 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (256 + 41) : Int)) = 1216512 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_297.symm
  · constructor
    · change 1079208008 < 2147483647 ∧ 2008108071 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (256 + 42) : Int)) = 692224 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_298.symm
  · constructor
    · change 985150678 < 2147483647 ∧ 1044660427 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (256 + 43) : Int)) = 1740800 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_299.symm
  · constructor
    · change 782570832 < 2147483647 ∧ 476532960 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (256 + 44) : Int)) = 430080 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_300.symm
  · constructor
    · change 649844810 < 2147483647 ∧ 475157379 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (256 + 45) : Int)) = 1478656 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_301.symm
  · constructor
    · change 1462196868 < 2147483647 ∧ 1013065725 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (256 + 46) : Int)) = 954368 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_302.symm
  · constructor
    · change 405825245 < 2147483647 ∧ 2000126861 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (256 + 47) : Int)) = 2002944 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_303.symm
  · constructor
    · change 606906923 < 2147483647 ∧ 1264738384 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (256 + 48) : Int)) = 102400 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_304.symm
  · constructor
    · change 875583808 < 2147483647 ∧ 1932435950 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (256 + 49) : Int)) = 1150976 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_305.symm
  · constructor
    · change 1771477961 < 2147483647 ∧ 772209956 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (256 + 50) : Int)) = 626688 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_306.symm
  · constructor
    · change 1153435498 < 2147483647 ∧ 735309441 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (256 + 51) : Int)) = 1675264 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_307.symm
  · constructor
    · change 291679777 < 2147483647 ∧ 1578449442 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (256 + 52) : Int)) = 364544 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_308.symm
  · constructor
    · change 1036739736 < 2147483647 ∧ 4090232 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (256 + 53) : Int)) = 1413120 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_309.symm
  · constructor
    · change 1954195642 < 2147483647 ∧ 800757595 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (256 + 54) : Int)) = 888832 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_310.symm
  · constructor
    · change 3045475 < 2147483647 ∧ 162418948 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (256 + 55) : Int)) = 1937408 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_311.symm
  · constructor
    · change 953139263 < 2147483647 ∧ 265503960 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (256 + 56) : Int)) = 233472 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_312.symm
  · constructor
    · change 1255153497 < 2147483647 ∧ 1873206092 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (256 + 57) : Int)) = 1282048 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_313.symm
  · constructor
    · change 1109468214 < 2147483647 ∧ 24685739 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (256 + 58) : Int)) = 757760 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_314.symm
  · constructor
    · change 1194288306 < 2147483647 ∧ 1664016260 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (256 + 59) : Int)) = 1806336 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_315.symm
  · constructor
    · change 1954241062 < 2147483647 ∧ 1820169310 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (256 + 60) : Int)) = 495616 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_316.symm
  · constructor
    · change 461636029 < 2147483647 ∧ 555407991 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (256 + 61) : Int)) = 1544192 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_317.symm
  · constructor
    · change 878071934 < 2147483647 ∧ 497955134 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (256 + 62) : Int)) = 1019904 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_318.symm
  · constructor
    · change 1274127696 < 2147483647 ∧ 398642911 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (256 + 63) : Int)) = 2068480 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_319.symm

#print axioms geometry_B_256
#print axioms geometry_B_257
#print axioms geometry_B_258
#print axioms geometry_B_259
#print axioms geometry_B_260
#print axioms geometry_B_261
#print axioms geometry_B_262
#print axioms geometry_B_263
#print axioms geometry_B_264
#print axioms geometry_B_265
#print axioms geometry_B_266
#print axioms geometry_B_267
#print axioms geometry_B_268
#print axioms geometry_B_269
#print axioms geometry_B_270
#print axioms geometry_B_271
#print axioms geometry_B_272
#print axioms geometry_B_273
#print axioms geometry_B_274
#print axioms geometry_B_275
#print axioms geometry_B_276
#print axioms geometry_B_277
#print axioms geometry_B_278
#print axioms geometry_B_279
#print axioms geometry_B_280
#print axioms geometry_B_281
#print axioms geometry_B_282
#print axioms geometry_B_283
#print axioms geometry_B_284
#print axioms geometry_B_285
#print axioms geometry_B_286
#print axioms geometry_B_287
#print axioms geometry_B_288
#print axioms geometry_B_289
#print axioms geometry_B_290
#print axioms geometry_B_291
#print axioms geometry_B_292
#print axioms geometry_B_293
#print axioms geometry_B_294
#print axioms geometry_B_295
#print axioms geometry_B_296
#print axioms geometry_B_297
#print axioms geometry_B_298
#print axioms geometry_B_299
#print axioms geometry_B_300
#print axioms geometry_B_301
#print axioms geometry_B_302
#print axioms geometry_B_303
#print axioms geometry_B_304
#print axioms geometry_B_305
#print axioms geometry_B_306
#print axioms geometry_B_307
#print axioms geometry_B_308
#print axioms geometry_B_309
#print axioms geometry_B_310
#print axioms geometry_B_311
#print axioms geometry_B_312
#print axioms geometry_B_313
#print axioms geometry_B_314
#print axioms geometry_B_315
#print axioms geometry_B_316
#print axioms geometry_B_317
#print axioms geometry_B_318
#print axioms geometry_B_319
#print axioms geometryBBlock4_certificate
end AspisRefine
