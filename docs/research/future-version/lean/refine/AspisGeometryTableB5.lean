import AspisGeometryTableB4

namespace AspisRefine
open AspisCircleGroupOrder AspisV8R15.ExactTowerBase

open Aeneas Aeneas.Std AspisX1 AspisV5FriBitReverse

def geometryBBlock5 : List (U32 × U32) := [
  (433600440#u32,167145119#u32),
  (257107986#u32,1260243949#u32),
  (2117360294#u32,299533990#u32),
  (1968789303#u32,1889430098#u32),
  (18918067#u32,521344418#u32),
  (212412059#u32,1208547549#u32),
  (526492512#u32,1146089824#u32),
  (1854906262#u32,225292938#u32),
  (2001642678#u32,1520422911#u32),
  (1151864086#u32,1548621786#u32),
  (1051514954#u32,1945490652#u32),
  (1231259954#u32,511844620#u32),
  (1936661821#u32,241049853#u32),
  (54857805#u32,2021489568#u32),
  (2138570352#u32,385731389#u32),
  (830229400#u32,1396231886#u32),
  (36975016#u32,821963373#u32),
  (110720662#u32,731152038#u32),
  (1672578949#u32,179250121#u32),
  (1682843627#u32,18309514#u32),
  (183117139#u32,65944434#u32),
  (1584827345#u32,909175004#u32),
  (1845239625#u32,562344050#u32),
  (1315215493#u32,454778943#u32),
  (1876139646#u32,119923533#u32),
  (750500769#u32,1547263668#u32),
  (849384769#u32,61803180#u32),
  (1513012924#u32,2142060978#u32),
  (174156438#u32,1448257952#u32),
  (1976764966#u32,602953694#u32),
  (1805314849#u32,466904232#u32),
  (963560469#u32,803989913#u32),
  (528497962#u32,2048433423#u32),
  (668998651#u32,249239603#u32),
  (58617043#u32,693726782#u32),
  (1475204899#u32,1648029352#u32),
  (1576856103#u32,1461690978#u32),
  (1488450015#u32,601243945#u32),
  (799756877#u32,308500462#u32),
  (571821609#u32,1489087773#u32),
  (1029245122#u32,1158447597#u32),
  (1058730422#u32,1950344727#u32),
  (1210158521#u32,1506582976#u32),
  (826608058#u32,2050139532#u32),
  (2076036242#u32,130048956#u32),
  (185991083#u32,1518281638#u32),
  (1797669071#u32,2141355836#u32),
  (413934600#u32,1586830163#u32),
  (845078094#u32,149898124#u32),
  (674296139#u32,317324829#u32),
  (25637092#u32,421692094#u32),
  (970891652#u32,610465777#u32),
  (647843950#u32,788293466#u32),
  (148228362#u32,590602766#u32),
  (69829270#u32,1352453515#u32),
  (1683233817#u32,1287709593#u32),
  (887385898#u32,608769478#u32),
  (1269707845#u32,1452388824#u32),
  (852276839#u32,226974950#u32),
  (412577235#u32,1997534047#u32),
  (1615674956#u32,1808914239#u32),
  (406123904#u32,764760651#u32),
  (2126452532#u32,708823575#u32),
  (1991612315#u32,1875574124#u32)]

theorem geometry_B_320 : circleCM (g ^ (20480 : Int)) = (⟨433600440,167145119⟩ : CM31Exact) := by
  change circleCM (g ^ ((4096 : Int) + 16384)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_256 geometry_power_14
  decide

theorem geometry_B_321 : circleCM (g ^ (1069056 : Int)) = (⟨257107986,1260243949⟩ : CM31Exact) := by
  change circleCM (g ^ ((20480 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_320 geometry_power_20
  decide

theorem geometry_B_322 : circleCM (g ^ (544768 : Int)) = (⟨2117360294,299533990⟩ : CM31Exact) := by
  change circleCM (g ^ ((20480 : Int) + 524288)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_320 geometry_power_19
  decide

theorem geometry_B_323 : circleCM (g ^ (1593344 : Int)) = (⟨1968789303,1889430098⟩ : CM31Exact) := by
  change circleCM (g ^ ((544768 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_322 geometry_power_20
  decide

theorem geometry_B_324 : circleCM (g ^ (282624 : Int)) = (⟨18918067,521344418⟩ : CM31Exact) := by
  change circleCM (g ^ ((20480 : Int) + 262144)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_320 geometry_power_18
  decide

theorem geometry_B_325 : circleCM (g ^ (1331200 : Int)) = (⟨212412059,1208547549⟩ : CM31Exact) := by
  change circleCM (g ^ ((282624 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_324 geometry_power_20
  decide

theorem geometry_B_326 : circleCM (g ^ (806912 : Int)) = (⟨526492512,1146089824⟩ : CM31Exact) := by
  change circleCM (g ^ ((282624 : Int) + 524288)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_324 geometry_power_19
  decide

theorem geometry_B_327 : circleCM (g ^ (1855488 : Int)) = (⟨1854906262,225292938⟩ : CM31Exact) := by
  change circleCM (g ^ ((806912 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_326 geometry_power_20
  decide

theorem geometry_B_328 : circleCM (g ^ (151552 : Int)) = (⟨2001642678,1520422911⟩ : CM31Exact) := by
  change circleCM (g ^ ((20480 : Int) + 131072)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_320 geometry_power_17
  decide

theorem geometry_B_329 : circleCM (g ^ (1200128 : Int)) = (⟨1151864086,1548621786⟩ : CM31Exact) := by
  change circleCM (g ^ ((151552 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_328 geometry_power_20
  decide

theorem geometry_B_330 : circleCM (g ^ (675840 : Int)) = (⟨1051514954,1945490652⟩ : CM31Exact) := by
  change circleCM (g ^ ((151552 : Int) + 524288)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_328 geometry_power_19
  decide

theorem geometry_B_331 : circleCM (g ^ (1724416 : Int)) = (⟨1231259954,511844620⟩ : CM31Exact) := by
  change circleCM (g ^ ((675840 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_330 geometry_power_20
  decide

theorem geometry_B_332 : circleCM (g ^ (413696 : Int)) = (⟨1936661821,241049853⟩ : CM31Exact) := by
  change circleCM (g ^ ((151552 : Int) + 262144)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_328 geometry_power_18
  decide

theorem geometry_B_333 : circleCM (g ^ (1462272 : Int)) = (⟨54857805,2021489568⟩ : CM31Exact) := by
  change circleCM (g ^ ((413696 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_332 geometry_power_20
  decide

theorem geometry_B_334 : circleCM (g ^ (937984 : Int)) = (⟨2138570352,385731389⟩ : CM31Exact) := by
  change circleCM (g ^ ((413696 : Int) + 524288)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_332 geometry_power_19
  decide

theorem geometry_B_335 : circleCM (g ^ (1986560 : Int)) = (⟨830229400,1396231886⟩ : CM31Exact) := by
  change circleCM (g ^ ((937984 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_334 geometry_power_20
  decide

theorem geometry_B_336 : circleCM (g ^ (86016 : Int)) = (⟨36975016,821963373⟩ : CM31Exact) := by
  change circleCM (g ^ ((20480 : Int) + 65536)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_320 geometry_power_16
  decide

theorem geometry_B_337 : circleCM (g ^ (1134592 : Int)) = (⟨110720662,731152038⟩ : CM31Exact) := by
  change circleCM (g ^ ((86016 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_336 geometry_power_20
  decide

theorem geometry_B_338 : circleCM (g ^ (610304 : Int)) = (⟨1672578949,179250121⟩ : CM31Exact) := by
  change circleCM (g ^ ((86016 : Int) + 524288)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_336 geometry_power_19
  decide

theorem geometry_B_339 : circleCM (g ^ (1658880 : Int)) = (⟨1682843627,18309514⟩ : CM31Exact) := by
  change circleCM (g ^ ((610304 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_338 geometry_power_20
  decide

theorem geometry_B_340 : circleCM (g ^ (348160 : Int)) = (⟨183117139,65944434⟩ : CM31Exact) := by
  change circleCM (g ^ ((86016 : Int) + 262144)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_336 geometry_power_18
  decide

theorem geometry_B_341 : circleCM (g ^ (1396736 : Int)) = (⟨1584827345,909175004⟩ : CM31Exact) := by
  change circleCM (g ^ ((348160 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_340 geometry_power_20
  decide

theorem geometry_B_342 : circleCM (g ^ (872448 : Int)) = (⟨1845239625,562344050⟩ : CM31Exact) := by
  change circleCM (g ^ ((348160 : Int) + 524288)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_340 geometry_power_19
  decide

theorem geometry_B_343 : circleCM (g ^ (1921024 : Int)) = (⟨1315215493,454778943⟩ : CM31Exact) := by
  change circleCM (g ^ ((872448 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_342 geometry_power_20
  decide

theorem geometry_B_344 : circleCM (g ^ (217088 : Int)) = (⟨1876139646,119923533⟩ : CM31Exact) := by
  change circleCM (g ^ ((86016 : Int) + 131072)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_336 geometry_power_17
  decide

theorem geometry_B_345 : circleCM (g ^ (1265664 : Int)) = (⟨750500769,1547263668⟩ : CM31Exact) := by
  change circleCM (g ^ ((217088 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_344 geometry_power_20
  decide

theorem geometry_B_346 : circleCM (g ^ (741376 : Int)) = (⟨849384769,61803180⟩ : CM31Exact) := by
  change circleCM (g ^ ((217088 : Int) + 524288)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_344 geometry_power_19
  decide

theorem geometry_B_347 : circleCM (g ^ (1789952 : Int)) = (⟨1513012924,2142060978⟩ : CM31Exact) := by
  change circleCM (g ^ ((741376 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_346 geometry_power_20
  decide

theorem geometry_B_348 : circleCM (g ^ (479232 : Int)) = (⟨174156438,1448257952⟩ : CM31Exact) := by
  change circleCM (g ^ ((217088 : Int) + 262144)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_344 geometry_power_18
  decide

theorem geometry_B_349 : circleCM (g ^ (1527808 : Int)) = (⟨1976764966,602953694⟩ : CM31Exact) := by
  change circleCM (g ^ ((479232 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_348 geometry_power_20
  decide

theorem geometry_B_350 : circleCM (g ^ (1003520 : Int)) = (⟨1805314849,466904232⟩ : CM31Exact) := by
  change circleCM (g ^ ((479232 : Int) + 524288)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_348 geometry_power_19
  decide

theorem geometry_B_351 : circleCM (g ^ (2052096 : Int)) = (⟨963560469,803989913⟩ : CM31Exact) := by
  change circleCM (g ^ ((1003520 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_350 geometry_power_20
  decide

theorem geometry_B_352 : circleCM (g ^ (53248 : Int)) = (⟨528497962,2048433423⟩ : CM31Exact) := by
  change circleCM (g ^ ((20480 : Int) + 32768)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_320 geometry_power_15
  decide

theorem geometry_B_353 : circleCM (g ^ (1101824 : Int)) = (⟨668998651,249239603⟩ : CM31Exact) := by
  change circleCM (g ^ ((53248 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_352 geometry_power_20
  decide

theorem geometry_B_354 : circleCM (g ^ (577536 : Int)) = (⟨58617043,693726782⟩ : CM31Exact) := by
  change circleCM (g ^ ((53248 : Int) + 524288)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_352 geometry_power_19
  decide

theorem geometry_B_355 : circleCM (g ^ (1626112 : Int)) = (⟨1475204899,1648029352⟩ : CM31Exact) := by
  change circleCM (g ^ ((577536 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_354 geometry_power_20
  decide

theorem geometry_B_356 : circleCM (g ^ (315392 : Int)) = (⟨1576856103,1461690978⟩ : CM31Exact) := by
  change circleCM (g ^ ((53248 : Int) + 262144)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_352 geometry_power_18
  decide

theorem geometry_B_357 : circleCM (g ^ (1363968 : Int)) = (⟨1488450015,601243945⟩ : CM31Exact) := by
  change circleCM (g ^ ((315392 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_356 geometry_power_20
  decide

theorem geometry_B_358 : circleCM (g ^ (839680 : Int)) = (⟨799756877,308500462⟩ : CM31Exact) := by
  change circleCM (g ^ ((315392 : Int) + 524288)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_356 geometry_power_19
  decide

theorem geometry_B_359 : circleCM (g ^ (1888256 : Int)) = (⟨571821609,1489087773⟩ : CM31Exact) := by
  change circleCM (g ^ ((839680 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_358 geometry_power_20
  decide

theorem geometry_B_360 : circleCM (g ^ (184320 : Int)) = (⟨1029245122,1158447597⟩ : CM31Exact) := by
  change circleCM (g ^ ((53248 : Int) + 131072)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_352 geometry_power_17
  decide

theorem geometry_B_361 : circleCM (g ^ (1232896 : Int)) = (⟨1058730422,1950344727⟩ : CM31Exact) := by
  change circleCM (g ^ ((184320 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_360 geometry_power_20
  decide

theorem geometry_B_362 : circleCM (g ^ (708608 : Int)) = (⟨1210158521,1506582976⟩ : CM31Exact) := by
  change circleCM (g ^ ((184320 : Int) + 524288)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_360 geometry_power_19
  decide

theorem geometry_B_363 : circleCM (g ^ (1757184 : Int)) = (⟨826608058,2050139532⟩ : CM31Exact) := by
  change circleCM (g ^ ((708608 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_362 geometry_power_20
  decide

theorem geometry_B_364 : circleCM (g ^ (446464 : Int)) = (⟨2076036242,130048956⟩ : CM31Exact) := by
  change circleCM (g ^ ((184320 : Int) + 262144)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_360 geometry_power_18
  decide

theorem geometry_B_365 : circleCM (g ^ (1495040 : Int)) = (⟨185991083,1518281638⟩ : CM31Exact) := by
  change circleCM (g ^ ((446464 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_364 geometry_power_20
  decide

theorem geometry_B_366 : circleCM (g ^ (970752 : Int)) = (⟨1797669071,2141355836⟩ : CM31Exact) := by
  change circleCM (g ^ ((446464 : Int) + 524288)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_364 geometry_power_19
  decide

theorem geometry_B_367 : circleCM (g ^ (2019328 : Int)) = (⟨413934600,1586830163⟩ : CM31Exact) := by
  change circleCM (g ^ ((970752 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_366 geometry_power_20
  decide

theorem geometry_B_368 : circleCM (g ^ (118784 : Int)) = (⟨845078094,149898124⟩ : CM31Exact) := by
  change circleCM (g ^ ((53248 : Int) + 65536)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_352 geometry_power_16
  decide

theorem geometry_B_369 : circleCM (g ^ (1167360 : Int)) = (⟨674296139,317324829⟩ : CM31Exact) := by
  change circleCM (g ^ ((118784 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_368 geometry_power_20
  decide

theorem geometry_B_370 : circleCM (g ^ (643072 : Int)) = (⟨25637092,421692094⟩ : CM31Exact) := by
  change circleCM (g ^ ((118784 : Int) + 524288)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_368 geometry_power_19
  decide

theorem geometry_B_371 : circleCM (g ^ (1691648 : Int)) = (⟨970891652,610465777⟩ : CM31Exact) := by
  change circleCM (g ^ ((643072 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_370 geometry_power_20
  decide

theorem geometry_B_372 : circleCM (g ^ (380928 : Int)) = (⟨647843950,788293466⟩ : CM31Exact) := by
  change circleCM (g ^ ((118784 : Int) + 262144)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_368 geometry_power_18
  decide

theorem geometry_B_373 : circleCM (g ^ (1429504 : Int)) = (⟨148228362,590602766⟩ : CM31Exact) := by
  change circleCM (g ^ ((380928 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_372 geometry_power_20
  decide

theorem geometry_B_374 : circleCM (g ^ (905216 : Int)) = (⟨69829270,1352453515⟩ : CM31Exact) := by
  change circleCM (g ^ ((380928 : Int) + 524288)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_372 geometry_power_19
  decide

theorem geometry_B_375 : circleCM (g ^ (1953792 : Int)) = (⟨1683233817,1287709593⟩ : CM31Exact) := by
  change circleCM (g ^ ((905216 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_374 geometry_power_20
  decide

theorem geometry_B_376 : circleCM (g ^ (249856 : Int)) = (⟨887385898,608769478⟩ : CM31Exact) := by
  change circleCM (g ^ ((118784 : Int) + 131072)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_368 geometry_power_17
  decide

theorem geometry_B_377 : circleCM (g ^ (1298432 : Int)) = (⟨1269707845,1452388824⟩ : CM31Exact) := by
  change circleCM (g ^ ((249856 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_376 geometry_power_20
  decide

theorem geometry_B_378 : circleCM (g ^ (774144 : Int)) = (⟨852276839,226974950⟩ : CM31Exact) := by
  change circleCM (g ^ ((249856 : Int) + 524288)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_376 geometry_power_19
  decide

theorem geometry_B_379 : circleCM (g ^ (1822720 : Int)) = (⟨412577235,1997534047⟩ : CM31Exact) := by
  change circleCM (g ^ ((774144 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_378 geometry_power_20
  decide

theorem geometry_B_380 : circleCM (g ^ (512000 : Int)) = (⟨1615674956,1808914239⟩ : CM31Exact) := by
  change circleCM (g ^ ((249856 : Int) + 262144)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_376 geometry_power_18
  decide

theorem geometry_B_381 : circleCM (g ^ (1560576 : Int)) = (⟨406123904,764760651⟩ : CM31Exact) := by
  change circleCM (g ^ ((512000 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_380 geometry_power_20
  decide

theorem geometry_B_382 : circleCM (g ^ (1036288 : Int)) = (⟨2126452532,708823575⟩ : CM31Exact) := by
  change circleCM (g ^ ((512000 : Int) + 524288)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_380 geometry_power_19
  decide

theorem geometry_B_383 : circleCM (g ^ (2084864 : Int)) = (⟨1991612315,1875574124⟩ : CM31Exact) := by
  change circleCM (g ^ ((1036288 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_382 geometry_power_20
  decide

theorem geometryBBlock5_certificate (j : Fin 64) :
    CanonCM31 (geometryRawCM (geometryBBlock5[j.val]' (by change j.val < 64; exact j.isLt))) ∧
    absCM31 (geometryRawCM (geometryBBlock5[j.val]' (by change j.val < 64; exact j.isLt))) =
      circleCM (g ^ (0 + 4096 * (reverseBits 9 (320 + j.val) : Int))) := by
  rcases j with ⟨j,hj⟩
  interval_cases j
  all_goals simp only [geometryBBlock5, List.getElem_cons_zero, List.getElem_cons_succ]
  · constructor
    · change 433600440 < 2147483647 ∧ 167145119 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (320 + 0) : Int)) = 20480 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_320.symm
  · constructor
    · change 257107986 < 2147483647 ∧ 1260243949 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (320 + 1) : Int)) = 1069056 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_321.symm
  · constructor
    · change 2117360294 < 2147483647 ∧ 299533990 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (320 + 2) : Int)) = 544768 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_322.symm
  · constructor
    · change 1968789303 < 2147483647 ∧ 1889430098 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (320 + 3) : Int)) = 1593344 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_323.symm
  · constructor
    · change 18918067 < 2147483647 ∧ 521344418 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (320 + 4) : Int)) = 282624 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_324.symm
  · constructor
    · change 212412059 < 2147483647 ∧ 1208547549 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (320 + 5) : Int)) = 1331200 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_325.symm
  · constructor
    · change 526492512 < 2147483647 ∧ 1146089824 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (320 + 6) : Int)) = 806912 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_326.symm
  · constructor
    · change 1854906262 < 2147483647 ∧ 225292938 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (320 + 7) : Int)) = 1855488 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_327.symm
  · constructor
    · change 2001642678 < 2147483647 ∧ 1520422911 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (320 + 8) : Int)) = 151552 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_328.symm
  · constructor
    · change 1151864086 < 2147483647 ∧ 1548621786 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (320 + 9) : Int)) = 1200128 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_329.symm
  · constructor
    · change 1051514954 < 2147483647 ∧ 1945490652 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (320 + 10) : Int)) = 675840 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_330.symm
  · constructor
    · change 1231259954 < 2147483647 ∧ 511844620 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (320 + 11) : Int)) = 1724416 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_331.symm
  · constructor
    · change 1936661821 < 2147483647 ∧ 241049853 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (320 + 12) : Int)) = 413696 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_332.symm
  · constructor
    · change 54857805 < 2147483647 ∧ 2021489568 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (320 + 13) : Int)) = 1462272 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_333.symm
  · constructor
    · change 2138570352 < 2147483647 ∧ 385731389 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (320 + 14) : Int)) = 937984 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_334.symm
  · constructor
    · change 830229400 < 2147483647 ∧ 1396231886 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (320 + 15) : Int)) = 1986560 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_335.symm
  · constructor
    · change 36975016 < 2147483647 ∧ 821963373 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (320 + 16) : Int)) = 86016 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_336.symm
  · constructor
    · change 110720662 < 2147483647 ∧ 731152038 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (320 + 17) : Int)) = 1134592 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_337.symm
  · constructor
    · change 1672578949 < 2147483647 ∧ 179250121 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (320 + 18) : Int)) = 610304 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_338.symm
  · constructor
    · change 1682843627 < 2147483647 ∧ 18309514 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (320 + 19) : Int)) = 1658880 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_339.symm
  · constructor
    · change 183117139 < 2147483647 ∧ 65944434 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (320 + 20) : Int)) = 348160 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_340.symm
  · constructor
    · change 1584827345 < 2147483647 ∧ 909175004 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (320 + 21) : Int)) = 1396736 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_341.symm
  · constructor
    · change 1845239625 < 2147483647 ∧ 562344050 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (320 + 22) : Int)) = 872448 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_342.symm
  · constructor
    · change 1315215493 < 2147483647 ∧ 454778943 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (320 + 23) : Int)) = 1921024 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_343.symm
  · constructor
    · change 1876139646 < 2147483647 ∧ 119923533 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (320 + 24) : Int)) = 217088 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_344.symm
  · constructor
    · change 750500769 < 2147483647 ∧ 1547263668 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (320 + 25) : Int)) = 1265664 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_345.symm
  · constructor
    · change 849384769 < 2147483647 ∧ 61803180 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (320 + 26) : Int)) = 741376 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_346.symm
  · constructor
    · change 1513012924 < 2147483647 ∧ 2142060978 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (320 + 27) : Int)) = 1789952 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_347.symm
  · constructor
    · change 174156438 < 2147483647 ∧ 1448257952 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (320 + 28) : Int)) = 479232 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_348.symm
  · constructor
    · change 1976764966 < 2147483647 ∧ 602953694 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (320 + 29) : Int)) = 1527808 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_349.symm
  · constructor
    · change 1805314849 < 2147483647 ∧ 466904232 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (320 + 30) : Int)) = 1003520 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_350.symm
  · constructor
    · change 963560469 < 2147483647 ∧ 803989913 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (320 + 31) : Int)) = 2052096 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_351.symm
  · constructor
    · change 528497962 < 2147483647 ∧ 2048433423 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (320 + 32) : Int)) = 53248 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_352.symm
  · constructor
    · change 668998651 < 2147483647 ∧ 249239603 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (320 + 33) : Int)) = 1101824 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_353.symm
  · constructor
    · change 58617043 < 2147483647 ∧ 693726782 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (320 + 34) : Int)) = 577536 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_354.symm
  · constructor
    · change 1475204899 < 2147483647 ∧ 1648029352 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (320 + 35) : Int)) = 1626112 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_355.symm
  · constructor
    · change 1576856103 < 2147483647 ∧ 1461690978 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (320 + 36) : Int)) = 315392 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_356.symm
  · constructor
    · change 1488450015 < 2147483647 ∧ 601243945 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (320 + 37) : Int)) = 1363968 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_357.symm
  · constructor
    · change 799756877 < 2147483647 ∧ 308500462 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (320 + 38) : Int)) = 839680 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_358.symm
  · constructor
    · change 571821609 < 2147483647 ∧ 1489087773 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (320 + 39) : Int)) = 1888256 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_359.symm
  · constructor
    · change 1029245122 < 2147483647 ∧ 1158447597 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (320 + 40) : Int)) = 184320 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_360.symm
  · constructor
    · change 1058730422 < 2147483647 ∧ 1950344727 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (320 + 41) : Int)) = 1232896 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_361.symm
  · constructor
    · change 1210158521 < 2147483647 ∧ 1506582976 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (320 + 42) : Int)) = 708608 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_362.symm
  · constructor
    · change 826608058 < 2147483647 ∧ 2050139532 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (320 + 43) : Int)) = 1757184 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_363.symm
  · constructor
    · change 2076036242 < 2147483647 ∧ 130048956 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (320 + 44) : Int)) = 446464 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_364.symm
  · constructor
    · change 185991083 < 2147483647 ∧ 1518281638 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (320 + 45) : Int)) = 1495040 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_365.symm
  · constructor
    · change 1797669071 < 2147483647 ∧ 2141355836 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (320 + 46) : Int)) = 970752 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_366.symm
  · constructor
    · change 413934600 < 2147483647 ∧ 1586830163 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (320 + 47) : Int)) = 2019328 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_367.symm
  · constructor
    · change 845078094 < 2147483647 ∧ 149898124 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (320 + 48) : Int)) = 118784 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_368.symm
  · constructor
    · change 674296139 < 2147483647 ∧ 317324829 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (320 + 49) : Int)) = 1167360 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_369.symm
  · constructor
    · change 25637092 < 2147483647 ∧ 421692094 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (320 + 50) : Int)) = 643072 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_370.symm
  · constructor
    · change 970891652 < 2147483647 ∧ 610465777 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (320 + 51) : Int)) = 1691648 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_371.symm
  · constructor
    · change 647843950 < 2147483647 ∧ 788293466 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (320 + 52) : Int)) = 380928 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_372.symm
  · constructor
    · change 148228362 < 2147483647 ∧ 590602766 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (320 + 53) : Int)) = 1429504 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_373.symm
  · constructor
    · change 69829270 < 2147483647 ∧ 1352453515 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (320 + 54) : Int)) = 905216 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_374.symm
  · constructor
    · change 1683233817 < 2147483647 ∧ 1287709593 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (320 + 55) : Int)) = 1953792 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_375.symm
  · constructor
    · change 887385898 < 2147483647 ∧ 608769478 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (320 + 56) : Int)) = 249856 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_376.symm
  · constructor
    · change 1269707845 < 2147483647 ∧ 1452388824 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (320 + 57) : Int)) = 1298432 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_377.symm
  · constructor
    · change 852276839 < 2147483647 ∧ 226974950 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (320 + 58) : Int)) = 774144 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_378.symm
  · constructor
    · change 412577235 < 2147483647 ∧ 1997534047 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (320 + 59) : Int)) = 1822720 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_379.symm
  · constructor
    · change 1615674956 < 2147483647 ∧ 1808914239 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (320 + 60) : Int)) = 512000 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_380.symm
  · constructor
    · change 406123904 < 2147483647 ∧ 764760651 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (320 + 61) : Int)) = 1560576 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_381.symm
  · constructor
    · change 2126452532 < 2147483647 ∧ 708823575 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (320 + 62) : Int)) = 1036288 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_382.symm
  · constructor
    · change 1991612315 < 2147483647 ∧ 1875574124 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (320 + 63) : Int)) = 2084864 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_383.symm

#print axioms geometry_B_320
#print axioms geometry_B_321
#print axioms geometry_B_322
#print axioms geometry_B_323
#print axioms geometry_B_324
#print axioms geometry_B_325
#print axioms geometry_B_326
#print axioms geometry_B_327
#print axioms geometry_B_328
#print axioms geometry_B_329
#print axioms geometry_B_330
#print axioms geometry_B_331
#print axioms geometry_B_332
#print axioms geometry_B_333
#print axioms geometry_B_334
#print axioms geometry_B_335
#print axioms geometry_B_336
#print axioms geometry_B_337
#print axioms geometry_B_338
#print axioms geometry_B_339
#print axioms geometry_B_340
#print axioms geometry_B_341
#print axioms geometry_B_342
#print axioms geometry_B_343
#print axioms geometry_B_344
#print axioms geometry_B_345
#print axioms geometry_B_346
#print axioms geometry_B_347
#print axioms geometry_B_348
#print axioms geometry_B_349
#print axioms geometry_B_350
#print axioms geometry_B_351
#print axioms geometry_B_352
#print axioms geometry_B_353
#print axioms geometry_B_354
#print axioms geometry_B_355
#print axioms geometry_B_356
#print axioms geometry_B_357
#print axioms geometry_B_358
#print axioms geometry_B_359
#print axioms geometry_B_360
#print axioms geometry_B_361
#print axioms geometry_B_362
#print axioms geometry_B_363
#print axioms geometry_B_364
#print axioms geometry_B_365
#print axioms geometry_B_366
#print axioms geometry_B_367
#print axioms geometry_B_368
#print axioms geometry_B_369
#print axioms geometry_B_370
#print axioms geometry_B_371
#print axioms geometry_B_372
#print axioms geometry_B_373
#print axioms geometry_B_374
#print axioms geometry_B_375
#print axioms geometry_B_376
#print axioms geometry_B_377
#print axioms geometry_B_378
#print axioms geometry_B_379
#print axioms geometry_B_380
#print axioms geometry_B_381
#print axioms geometry_B_382
#print axioms geometry_B_383
#print axioms geometryBBlock5_certificate
end AspisRefine
