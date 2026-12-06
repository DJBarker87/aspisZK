import AspisGeometryTableA4

namespace AspisRefine
open AspisCircleGroupOrder AspisV8R15.ExactTowerBase

open Aeneas Aeneas.Std AspisX1 AspisV5FriBitReverse

def geometryABlock5 : List (U32 × U32) := [
  (894752084#u32,1749876144#u32),
  (1749876144#u32,1252731563#u32),
  (1770167713#u32,338572024#u32),
  (338572024#u32,377315934#u32),
  (1674153723#u32,1322319557#u32),
  (1322319557#u32,473329924#u32),
  (1189130906#u32,937749255#u32),
  (937749255#u32,958352741#u32),
  (406765125#u32,1121751370#u32),
  (1121751370#u32,1740718522#u32),
  (667409179#u32,1770171037#u32),
  (1770171037#u32,1480074468#u32),
  (336549856#u32,2103544920#u32),
  (2103544920#u32,1810933791#u32),
  (1914474864#u32,440166738#u32),
  (440166738#u32,233008783#u32),
  (2003660710#u32,1164690642#u32),
  (1164690642#u32,143822937#u32),
  (440188121#u32,714460670#u32),
  (714460670#u32,1707295526#u32),
  (1894212231#u32,1899640059#u32),
  (1899640059#u32,253271416#u32),
  (1270997537#u32,1765408850#u32),
  (1765408850#u32,876486110#u32),
  (834173210#u32,2010056637#u32),
  (2010056637#u32,1313310437#u32),
  (1080830343#u32,1196541462#u32),
  (1196541462#u32,1066653304#u32),
  (703912353#u32,1783773358#u32),
  (1783773358#u32,1443571294#u32),
  (153621575#u32,797360221#u32),
  (797360221#u32,1993862072#u32),
  (635778846#u32,1298887220#u32),
  (1298887220#u32,1511704801#u32),
  (1420391248#u32,495658886#u32),
  (495658886#u32,727092399#u32),
  (1273099376#u32,2109025845#u32),
  (2109025845#u32,874384271#u32),
  (290670999#u32,484618707#u32),
  (484618707#u32,1856812648#u32),
  (1953093309#u32,1399852939#u32),
  (1399852939#u32,194390338#u32),
  (1931790297#u32,476503814#u32),
  (476503814#u32,215693350#u32),
  (1168611337#u32,1316554005#u32),
  (1316554005#u32,978872310#u32),
  (1318032416#u32,914753745#u32),
  (914753745#u32,829451231#u32),
  (1016770609#u32,602494260#u32),
  (602494260#u32,1130713038#u32),
  (45277316#u32,1384212302#u32),
  (1384212302#u32,2102206331#u32),
  (298013744#u32,1631477536#u32),
  (1631477536#u32,1849469903#u32),
  (1504211713#u32,91770747#u32),
  (91770747#u32,643271934#u32),
  (321646901#u32,781973549#u32),
  (781973549#u32,1825836746#u32),
  (1957773767#u32,58465136#u32),
  (58465136#u32,189709880#u32),
  (838659345#u32,1494392856#u32),
  (1494392856#u32,1308824302#u32),
  (1184172815#u32,1501800213#u32),
  (1501800213#u32,963310832#u32)]

theorem geometry_A_320 : circleCM (g ^ (10486784 : Int)) = (⟨894752084,1749876144⟩ : CM31Exact) := by
  change circleCM (g ^ ((2098176 : Int) + 8388608)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_256 geometry_power_23
  decide

theorem geometry_A_321 : circleCM (g ^ (547357696 : Int)) = (⟨1749876144,1252731563⟩ : CM31Exact) := by
  change circleCM (g ^ ((10486784 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_320 geometry_power_29
  decide

theorem geometry_A_322 : circleCM (g ^ (278922240 : Int)) = (⟨1770167713,338572024⟩ : CM31Exact) := by
  change circleCM (g ^ ((10486784 : Int) + 268435456)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_320 geometry_power_28
  decide

theorem geometry_A_323 : circleCM (g ^ (815793152 : Int)) = (⟨338572024,377315934⟩ : CM31Exact) := by
  change circleCM (g ^ ((278922240 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_322 geometry_power_29
  decide

theorem geometry_A_324 : circleCM (g ^ (144704512 : Int)) = (⟨1674153723,1322319557⟩ : CM31Exact) := by
  change circleCM (g ^ ((10486784 : Int) + 134217728)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_320 geometry_power_27
  decide

theorem geometry_A_325 : circleCM (g ^ (681575424 : Int)) = (⟨1322319557,473329924⟩ : CM31Exact) := by
  change circleCM (g ^ ((144704512 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_324 geometry_power_29
  decide

theorem geometry_A_326 : circleCM (g ^ (413139968 : Int)) = (⟨1189130906,937749255⟩ : CM31Exact) := by
  change circleCM (g ^ ((144704512 : Int) + 268435456)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_324 geometry_power_28
  decide

theorem geometry_A_327 : circleCM (g ^ (950010880 : Int)) = (⟨937749255,958352741⟩ : CM31Exact) := by
  change circleCM (g ^ ((413139968 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_326 geometry_power_29
  decide

theorem geometry_A_328 : circleCM (g ^ (77595648 : Int)) = (⟨406765125,1121751370⟩ : CM31Exact) := by
  change circleCM (g ^ ((10486784 : Int) + 67108864)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_320 geometry_power_26
  decide

theorem geometry_A_329 : circleCM (g ^ (614466560 : Int)) = (⟨1121751370,1740718522⟩ : CM31Exact) := by
  change circleCM (g ^ ((77595648 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_328 geometry_power_29
  decide

theorem geometry_A_330 : circleCM (g ^ (346031104 : Int)) = (⟨667409179,1770171037⟩ : CM31Exact) := by
  change circleCM (g ^ ((77595648 : Int) + 268435456)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_328 geometry_power_28
  decide

theorem geometry_A_331 : circleCM (g ^ (882902016 : Int)) = (⟨1770171037,1480074468⟩ : CM31Exact) := by
  change circleCM (g ^ ((346031104 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_330 geometry_power_29
  decide

theorem geometry_A_332 : circleCM (g ^ (211813376 : Int)) = (⟨336549856,2103544920⟩ : CM31Exact) := by
  change circleCM (g ^ ((77595648 : Int) + 134217728)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_328 geometry_power_27
  decide

theorem geometry_A_333 : circleCM (g ^ (748684288 : Int)) = (⟨2103544920,1810933791⟩ : CM31Exact) := by
  change circleCM (g ^ ((211813376 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_332 geometry_power_29
  decide

theorem geometry_A_334 : circleCM (g ^ (480248832 : Int)) = (⟨1914474864,440166738⟩ : CM31Exact) := by
  change circleCM (g ^ ((211813376 : Int) + 268435456)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_332 geometry_power_28
  decide

theorem geometry_A_335 : circleCM (g ^ (1017119744 : Int)) = (⟨440166738,233008783⟩ : CM31Exact) := by
  change circleCM (g ^ ((480248832 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_334 geometry_power_29
  decide

theorem geometry_A_336 : circleCM (g ^ (44041216 : Int)) = (⟨2003660710,1164690642⟩ : CM31Exact) := by
  change circleCM (g ^ ((10486784 : Int) + 33554432)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_320 geometry_power_25
  decide

theorem geometry_A_337 : circleCM (g ^ (580912128 : Int)) = (⟨1164690642,143822937⟩ : CM31Exact) := by
  change circleCM (g ^ ((44041216 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_336 geometry_power_29
  decide

theorem geometry_A_338 : circleCM (g ^ (312476672 : Int)) = (⟨440188121,714460670⟩ : CM31Exact) := by
  change circleCM (g ^ ((44041216 : Int) + 268435456)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_336 geometry_power_28
  decide

theorem geometry_A_339 : circleCM (g ^ (849347584 : Int)) = (⟨714460670,1707295526⟩ : CM31Exact) := by
  change circleCM (g ^ ((312476672 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_338 geometry_power_29
  decide

theorem geometry_A_340 : circleCM (g ^ (178258944 : Int)) = (⟨1894212231,1899640059⟩ : CM31Exact) := by
  change circleCM (g ^ ((44041216 : Int) + 134217728)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_336 geometry_power_27
  decide

theorem geometry_A_341 : circleCM (g ^ (715129856 : Int)) = (⟨1899640059,253271416⟩ : CM31Exact) := by
  change circleCM (g ^ ((178258944 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_340 geometry_power_29
  decide

theorem geometry_A_342 : circleCM (g ^ (446694400 : Int)) = (⟨1270997537,1765408850⟩ : CM31Exact) := by
  change circleCM (g ^ ((178258944 : Int) + 268435456)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_340 geometry_power_28
  decide

theorem geometry_A_343 : circleCM (g ^ (983565312 : Int)) = (⟨1765408850,876486110⟩ : CM31Exact) := by
  change circleCM (g ^ ((446694400 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_342 geometry_power_29
  decide

theorem geometry_A_344 : circleCM (g ^ (111150080 : Int)) = (⟨834173210,2010056637⟩ : CM31Exact) := by
  change circleCM (g ^ ((44041216 : Int) + 67108864)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_336 geometry_power_26
  decide

theorem geometry_A_345 : circleCM (g ^ (648020992 : Int)) = (⟨2010056637,1313310437⟩ : CM31Exact) := by
  change circleCM (g ^ ((111150080 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_344 geometry_power_29
  decide

theorem geometry_A_346 : circleCM (g ^ (379585536 : Int)) = (⟨1080830343,1196541462⟩ : CM31Exact) := by
  change circleCM (g ^ ((111150080 : Int) + 268435456)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_344 geometry_power_28
  decide

theorem geometry_A_347 : circleCM (g ^ (916456448 : Int)) = (⟨1196541462,1066653304⟩ : CM31Exact) := by
  change circleCM (g ^ ((379585536 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_346 geometry_power_29
  decide

theorem geometry_A_348 : circleCM (g ^ (245367808 : Int)) = (⟨703912353,1783773358⟩ : CM31Exact) := by
  change circleCM (g ^ ((111150080 : Int) + 134217728)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_344 geometry_power_27
  decide

theorem geometry_A_349 : circleCM (g ^ (782238720 : Int)) = (⟨1783773358,1443571294⟩ : CM31Exact) := by
  change circleCM (g ^ ((245367808 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_348 geometry_power_29
  decide

theorem geometry_A_350 : circleCM (g ^ (513803264 : Int)) = (⟨153621575,797360221⟩ : CM31Exact) := by
  change circleCM (g ^ ((245367808 : Int) + 268435456)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_348 geometry_power_28
  decide

theorem geometry_A_351 : circleCM (g ^ (1050674176 : Int)) = (⟨797360221,1993862072⟩ : CM31Exact) := by
  change circleCM (g ^ ((513803264 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_350 geometry_power_29
  decide

theorem geometry_A_352 : circleCM (g ^ (27264000 : Int)) = (⟨635778846,1298887220⟩ : CM31Exact) := by
  change circleCM (g ^ ((10486784 : Int) + 16777216)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_320 geometry_power_24
  decide

theorem geometry_A_353 : circleCM (g ^ (564134912 : Int)) = (⟨1298887220,1511704801⟩ : CM31Exact) := by
  change circleCM (g ^ ((27264000 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_352 geometry_power_29
  decide

theorem geometry_A_354 : circleCM (g ^ (295699456 : Int)) = (⟨1420391248,495658886⟩ : CM31Exact) := by
  change circleCM (g ^ ((27264000 : Int) + 268435456)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_352 geometry_power_28
  decide

theorem geometry_A_355 : circleCM (g ^ (832570368 : Int)) = (⟨495658886,727092399⟩ : CM31Exact) := by
  change circleCM (g ^ ((295699456 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_354 geometry_power_29
  decide

theorem geometry_A_356 : circleCM (g ^ (161481728 : Int)) = (⟨1273099376,2109025845⟩ : CM31Exact) := by
  change circleCM (g ^ ((27264000 : Int) + 134217728)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_352 geometry_power_27
  decide

theorem geometry_A_357 : circleCM (g ^ (698352640 : Int)) = (⟨2109025845,874384271⟩ : CM31Exact) := by
  change circleCM (g ^ ((161481728 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_356 geometry_power_29
  decide

theorem geometry_A_358 : circleCM (g ^ (429917184 : Int)) = (⟨290670999,484618707⟩ : CM31Exact) := by
  change circleCM (g ^ ((161481728 : Int) + 268435456)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_356 geometry_power_28
  decide

theorem geometry_A_359 : circleCM (g ^ (966788096 : Int)) = (⟨484618707,1856812648⟩ : CM31Exact) := by
  change circleCM (g ^ ((429917184 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_358 geometry_power_29
  decide

theorem geometry_A_360 : circleCM (g ^ (94372864 : Int)) = (⟨1953093309,1399852939⟩ : CM31Exact) := by
  change circleCM (g ^ ((27264000 : Int) + 67108864)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_352 geometry_power_26
  decide

theorem geometry_A_361 : circleCM (g ^ (631243776 : Int)) = (⟨1399852939,194390338⟩ : CM31Exact) := by
  change circleCM (g ^ ((94372864 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_360 geometry_power_29
  decide

theorem geometry_A_362 : circleCM (g ^ (362808320 : Int)) = (⟨1931790297,476503814⟩ : CM31Exact) := by
  change circleCM (g ^ ((94372864 : Int) + 268435456)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_360 geometry_power_28
  decide

theorem geometry_A_363 : circleCM (g ^ (899679232 : Int)) = (⟨476503814,215693350⟩ : CM31Exact) := by
  change circleCM (g ^ ((362808320 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_362 geometry_power_29
  decide

theorem geometry_A_364 : circleCM (g ^ (228590592 : Int)) = (⟨1168611337,1316554005⟩ : CM31Exact) := by
  change circleCM (g ^ ((94372864 : Int) + 134217728)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_360 geometry_power_27
  decide

theorem geometry_A_365 : circleCM (g ^ (765461504 : Int)) = (⟨1316554005,978872310⟩ : CM31Exact) := by
  change circleCM (g ^ ((228590592 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_364 geometry_power_29
  decide

theorem geometry_A_366 : circleCM (g ^ (497026048 : Int)) = (⟨1318032416,914753745⟩ : CM31Exact) := by
  change circleCM (g ^ ((228590592 : Int) + 268435456)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_364 geometry_power_28
  decide

theorem geometry_A_367 : circleCM (g ^ (1033896960 : Int)) = (⟨914753745,829451231⟩ : CM31Exact) := by
  change circleCM (g ^ ((497026048 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_366 geometry_power_29
  decide

theorem geometry_A_368 : circleCM (g ^ (60818432 : Int)) = (⟨1016770609,602494260⟩ : CM31Exact) := by
  change circleCM (g ^ ((27264000 : Int) + 33554432)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_352 geometry_power_25
  decide

theorem geometry_A_369 : circleCM (g ^ (597689344 : Int)) = (⟨602494260,1130713038⟩ : CM31Exact) := by
  change circleCM (g ^ ((60818432 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_368 geometry_power_29
  decide

theorem geometry_A_370 : circleCM (g ^ (329253888 : Int)) = (⟨45277316,1384212302⟩ : CM31Exact) := by
  change circleCM (g ^ ((60818432 : Int) + 268435456)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_368 geometry_power_28
  decide

theorem geometry_A_371 : circleCM (g ^ (866124800 : Int)) = (⟨1384212302,2102206331⟩ : CM31Exact) := by
  change circleCM (g ^ ((329253888 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_370 geometry_power_29
  decide

theorem geometry_A_372 : circleCM (g ^ (195036160 : Int)) = (⟨298013744,1631477536⟩ : CM31Exact) := by
  change circleCM (g ^ ((60818432 : Int) + 134217728)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_368 geometry_power_27
  decide

theorem geometry_A_373 : circleCM (g ^ (731907072 : Int)) = (⟨1631477536,1849469903⟩ : CM31Exact) := by
  change circleCM (g ^ ((195036160 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_372 geometry_power_29
  decide

theorem geometry_A_374 : circleCM (g ^ (463471616 : Int)) = (⟨1504211713,91770747⟩ : CM31Exact) := by
  change circleCM (g ^ ((195036160 : Int) + 268435456)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_372 geometry_power_28
  decide

theorem geometry_A_375 : circleCM (g ^ (1000342528 : Int)) = (⟨91770747,643271934⟩ : CM31Exact) := by
  change circleCM (g ^ ((463471616 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_374 geometry_power_29
  decide

theorem geometry_A_376 : circleCM (g ^ (127927296 : Int)) = (⟨321646901,781973549⟩ : CM31Exact) := by
  change circleCM (g ^ ((60818432 : Int) + 67108864)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_368 geometry_power_26
  decide

theorem geometry_A_377 : circleCM (g ^ (664798208 : Int)) = (⟨781973549,1825836746⟩ : CM31Exact) := by
  change circleCM (g ^ ((127927296 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_376 geometry_power_29
  decide

theorem geometry_A_378 : circleCM (g ^ (396362752 : Int)) = (⟨1957773767,58465136⟩ : CM31Exact) := by
  change circleCM (g ^ ((127927296 : Int) + 268435456)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_376 geometry_power_28
  decide

theorem geometry_A_379 : circleCM (g ^ (933233664 : Int)) = (⟨58465136,189709880⟩ : CM31Exact) := by
  change circleCM (g ^ ((396362752 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_378 geometry_power_29
  decide

theorem geometry_A_380 : circleCM (g ^ (262145024 : Int)) = (⟨838659345,1494392856⟩ : CM31Exact) := by
  change circleCM (g ^ ((127927296 : Int) + 134217728)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_376 geometry_power_27
  decide

theorem geometry_A_381 : circleCM (g ^ (799015936 : Int)) = (⟨1494392856,1308824302⟩ : CM31Exact) := by
  change circleCM (g ^ ((262145024 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_380 geometry_power_29
  decide

theorem geometry_A_382 : circleCM (g ^ (530580480 : Int)) = (⟨1184172815,1501800213⟩ : CM31Exact) := by
  change circleCM (g ^ ((262145024 : Int) + 268435456)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_380 geometry_power_28
  decide

theorem geometry_A_383 : circleCM (g ^ (1067451392 : Int)) = (⟨1501800213,963310832⟩ : CM31Exact) := by
  change circleCM (g ^ ((530580480 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_382 geometry_power_29
  decide

theorem geometryABlock5_certificate (j : Fin 64) :
    CanonCM31 (geometryRawCM (geometryABlock5[j.val]' (by change j.val < 64; exact j.isLt))) ∧
    absCM31 (geometryRawCM (geometryABlock5[j.val]' (by change j.val < 64; exact j.isLt))) =
      circleCM (g ^ (1024 + 2097152 * (reverseBits 9 (320 + j.val) : Int))) := by
  rcases j with ⟨j,hj⟩
  interval_cases j
  all_goals simp only [geometryABlock5, List.getElem_cons_zero, List.getElem_cons_succ]
  · constructor
    · change 894752084 < 2147483647 ∧ 1749876144 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (320 + 0) : Int)) = 10486784 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_320.symm
  · constructor
    · change 1749876144 < 2147483647 ∧ 1252731563 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (320 + 1) : Int)) = 547357696 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_321.symm
  · constructor
    · change 1770167713 < 2147483647 ∧ 338572024 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (320 + 2) : Int)) = 278922240 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_322.symm
  · constructor
    · change 338572024 < 2147483647 ∧ 377315934 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (320 + 3) : Int)) = 815793152 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_323.symm
  · constructor
    · change 1674153723 < 2147483647 ∧ 1322319557 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (320 + 4) : Int)) = 144704512 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_324.symm
  · constructor
    · change 1322319557 < 2147483647 ∧ 473329924 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (320 + 5) : Int)) = 681575424 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_325.symm
  · constructor
    · change 1189130906 < 2147483647 ∧ 937749255 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (320 + 6) : Int)) = 413139968 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_326.symm
  · constructor
    · change 937749255 < 2147483647 ∧ 958352741 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (320 + 7) : Int)) = 950010880 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_327.symm
  · constructor
    · change 406765125 < 2147483647 ∧ 1121751370 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (320 + 8) : Int)) = 77595648 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_328.symm
  · constructor
    · change 1121751370 < 2147483647 ∧ 1740718522 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (320 + 9) : Int)) = 614466560 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_329.symm
  · constructor
    · change 667409179 < 2147483647 ∧ 1770171037 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (320 + 10) : Int)) = 346031104 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_330.symm
  · constructor
    · change 1770171037 < 2147483647 ∧ 1480074468 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (320 + 11) : Int)) = 882902016 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_331.symm
  · constructor
    · change 336549856 < 2147483647 ∧ 2103544920 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (320 + 12) : Int)) = 211813376 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_332.symm
  · constructor
    · change 2103544920 < 2147483647 ∧ 1810933791 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (320 + 13) : Int)) = 748684288 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_333.symm
  · constructor
    · change 1914474864 < 2147483647 ∧ 440166738 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (320 + 14) : Int)) = 480248832 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_334.symm
  · constructor
    · change 440166738 < 2147483647 ∧ 233008783 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (320 + 15) : Int)) = 1017119744 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_335.symm
  · constructor
    · change 2003660710 < 2147483647 ∧ 1164690642 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (320 + 16) : Int)) = 44041216 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_336.symm
  · constructor
    · change 1164690642 < 2147483647 ∧ 143822937 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (320 + 17) : Int)) = 580912128 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_337.symm
  · constructor
    · change 440188121 < 2147483647 ∧ 714460670 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (320 + 18) : Int)) = 312476672 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_338.symm
  · constructor
    · change 714460670 < 2147483647 ∧ 1707295526 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (320 + 19) : Int)) = 849347584 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_339.symm
  · constructor
    · change 1894212231 < 2147483647 ∧ 1899640059 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (320 + 20) : Int)) = 178258944 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_340.symm
  · constructor
    · change 1899640059 < 2147483647 ∧ 253271416 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (320 + 21) : Int)) = 715129856 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_341.symm
  · constructor
    · change 1270997537 < 2147483647 ∧ 1765408850 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (320 + 22) : Int)) = 446694400 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_342.symm
  · constructor
    · change 1765408850 < 2147483647 ∧ 876486110 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (320 + 23) : Int)) = 983565312 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_343.symm
  · constructor
    · change 834173210 < 2147483647 ∧ 2010056637 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (320 + 24) : Int)) = 111150080 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_344.symm
  · constructor
    · change 2010056637 < 2147483647 ∧ 1313310437 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (320 + 25) : Int)) = 648020992 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_345.symm
  · constructor
    · change 1080830343 < 2147483647 ∧ 1196541462 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (320 + 26) : Int)) = 379585536 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_346.symm
  · constructor
    · change 1196541462 < 2147483647 ∧ 1066653304 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (320 + 27) : Int)) = 916456448 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_347.symm
  · constructor
    · change 703912353 < 2147483647 ∧ 1783773358 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (320 + 28) : Int)) = 245367808 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_348.symm
  · constructor
    · change 1783773358 < 2147483647 ∧ 1443571294 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (320 + 29) : Int)) = 782238720 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_349.symm
  · constructor
    · change 153621575 < 2147483647 ∧ 797360221 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (320 + 30) : Int)) = 513803264 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_350.symm
  · constructor
    · change 797360221 < 2147483647 ∧ 1993862072 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (320 + 31) : Int)) = 1050674176 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_351.symm
  · constructor
    · change 635778846 < 2147483647 ∧ 1298887220 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (320 + 32) : Int)) = 27264000 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_352.symm
  · constructor
    · change 1298887220 < 2147483647 ∧ 1511704801 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (320 + 33) : Int)) = 564134912 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_353.symm
  · constructor
    · change 1420391248 < 2147483647 ∧ 495658886 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (320 + 34) : Int)) = 295699456 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_354.symm
  · constructor
    · change 495658886 < 2147483647 ∧ 727092399 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (320 + 35) : Int)) = 832570368 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_355.symm
  · constructor
    · change 1273099376 < 2147483647 ∧ 2109025845 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (320 + 36) : Int)) = 161481728 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_356.symm
  · constructor
    · change 2109025845 < 2147483647 ∧ 874384271 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (320 + 37) : Int)) = 698352640 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_357.symm
  · constructor
    · change 290670999 < 2147483647 ∧ 484618707 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (320 + 38) : Int)) = 429917184 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_358.symm
  · constructor
    · change 484618707 < 2147483647 ∧ 1856812648 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (320 + 39) : Int)) = 966788096 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_359.symm
  · constructor
    · change 1953093309 < 2147483647 ∧ 1399852939 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (320 + 40) : Int)) = 94372864 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_360.symm
  · constructor
    · change 1399852939 < 2147483647 ∧ 194390338 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (320 + 41) : Int)) = 631243776 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_361.symm
  · constructor
    · change 1931790297 < 2147483647 ∧ 476503814 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (320 + 42) : Int)) = 362808320 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_362.symm
  · constructor
    · change 476503814 < 2147483647 ∧ 215693350 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (320 + 43) : Int)) = 899679232 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_363.symm
  · constructor
    · change 1168611337 < 2147483647 ∧ 1316554005 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (320 + 44) : Int)) = 228590592 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_364.symm
  · constructor
    · change 1316554005 < 2147483647 ∧ 978872310 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (320 + 45) : Int)) = 765461504 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_365.symm
  · constructor
    · change 1318032416 < 2147483647 ∧ 914753745 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (320 + 46) : Int)) = 497026048 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_366.symm
  · constructor
    · change 914753745 < 2147483647 ∧ 829451231 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (320 + 47) : Int)) = 1033896960 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_367.symm
  · constructor
    · change 1016770609 < 2147483647 ∧ 602494260 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (320 + 48) : Int)) = 60818432 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_368.symm
  · constructor
    · change 602494260 < 2147483647 ∧ 1130713038 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (320 + 49) : Int)) = 597689344 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_369.symm
  · constructor
    · change 45277316 < 2147483647 ∧ 1384212302 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (320 + 50) : Int)) = 329253888 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_370.symm
  · constructor
    · change 1384212302 < 2147483647 ∧ 2102206331 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (320 + 51) : Int)) = 866124800 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_371.symm
  · constructor
    · change 298013744 < 2147483647 ∧ 1631477536 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (320 + 52) : Int)) = 195036160 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_372.symm
  · constructor
    · change 1631477536 < 2147483647 ∧ 1849469903 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (320 + 53) : Int)) = 731907072 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_373.symm
  · constructor
    · change 1504211713 < 2147483647 ∧ 91770747 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (320 + 54) : Int)) = 463471616 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_374.symm
  · constructor
    · change 91770747 < 2147483647 ∧ 643271934 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (320 + 55) : Int)) = 1000342528 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_375.symm
  · constructor
    · change 321646901 < 2147483647 ∧ 781973549 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (320 + 56) : Int)) = 127927296 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_376.symm
  · constructor
    · change 781973549 < 2147483647 ∧ 1825836746 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (320 + 57) : Int)) = 664798208 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_377.symm
  · constructor
    · change 1957773767 < 2147483647 ∧ 58465136 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (320 + 58) : Int)) = 396362752 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_378.symm
  · constructor
    · change 58465136 < 2147483647 ∧ 189709880 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (320 + 59) : Int)) = 933233664 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_379.symm
  · constructor
    · change 838659345 < 2147483647 ∧ 1494392856 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (320 + 60) : Int)) = 262145024 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_380.symm
  · constructor
    · change 1494392856 < 2147483647 ∧ 1308824302 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (320 + 61) : Int)) = 799015936 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_381.symm
  · constructor
    · change 1184172815 < 2147483647 ∧ 1501800213 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (320 + 62) : Int)) = 530580480 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_382.symm
  · constructor
    · change 1501800213 < 2147483647 ∧ 963310832 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (320 + 63) : Int)) = 1067451392 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_383.symm

#print axioms geometry_A_320
#print axioms geometry_A_321
#print axioms geometry_A_322
#print axioms geometry_A_323
#print axioms geometry_A_324
#print axioms geometry_A_325
#print axioms geometry_A_326
#print axioms geometry_A_327
#print axioms geometry_A_328
#print axioms geometry_A_329
#print axioms geometry_A_330
#print axioms geometry_A_331
#print axioms geometry_A_332
#print axioms geometry_A_333
#print axioms geometry_A_334
#print axioms geometry_A_335
#print axioms geometry_A_336
#print axioms geometry_A_337
#print axioms geometry_A_338
#print axioms geometry_A_339
#print axioms geometry_A_340
#print axioms geometry_A_341
#print axioms geometry_A_342
#print axioms geometry_A_343
#print axioms geometry_A_344
#print axioms geometry_A_345
#print axioms geometry_A_346
#print axioms geometry_A_347
#print axioms geometry_A_348
#print axioms geometry_A_349
#print axioms geometry_A_350
#print axioms geometry_A_351
#print axioms geometry_A_352
#print axioms geometry_A_353
#print axioms geometry_A_354
#print axioms geometry_A_355
#print axioms geometry_A_356
#print axioms geometry_A_357
#print axioms geometry_A_358
#print axioms geometry_A_359
#print axioms geometry_A_360
#print axioms geometry_A_361
#print axioms geometry_A_362
#print axioms geometry_A_363
#print axioms geometry_A_364
#print axioms geometry_A_365
#print axioms geometry_A_366
#print axioms geometry_A_367
#print axioms geometry_A_368
#print axioms geometry_A_369
#print axioms geometry_A_370
#print axioms geometry_A_371
#print axioms geometry_A_372
#print axioms geometry_A_373
#print axioms geometry_A_374
#print axioms geometry_A_375
#print axioms geometry_A_376
#print axioms geometry_A_377
#print axioms geometry_A_378
#print axioms geometry_A_379
#print axioms geometry_A_380
#print axioms geometry_A_381
#print axioms geometry_A_382
#print axioms geometry_A_383
#print axioms geometryABlock5_certificate
end AspisRefine
