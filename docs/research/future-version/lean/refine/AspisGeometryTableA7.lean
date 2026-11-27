import AspisGeometryTableA6

namespace AspisRefine
open AspisCircleGroupOrder AspisV8R15.ExactTowerBase

open Aeneas Aeneas.Std AspisX1 AspisV5FriBitReverse

def geometryABlock7 : List (U32 × U32) := [
  (300510473#u32,181714998#u32),
  (181714998#u32,1846973174#u32),
  (379559102#u32,697727211#u32),
  (697727211#u32,1767924545#u32),
  (1556533402#u32,2005793122#u32),
  (2005793122#u32,590950245#u32),
  (1694422100#u32,342104775#u32),
  (342104775#u32,453061547#u32),
  (512321057#u32,1271549173#u32),
  (1271549173#u32,1635162590#u32),
  (1502308947#u32,1936338240#u32),
  (1936338240#u32,645174700#u32),
  (1988815881#u32,645751943#u32),
  (645751943#u32,158667766#u32),
  (675847432#u32,1010741234#u32),
  (1010741234#u32,1471636215#u32),
  (501721213#u32,24836471#u32),
  (24836471#u32,1645762434#u32),
  (1358569314#u32,679273363#u32),
  (679273363#u32,788914333#u32),
  (1484722465#u32,1078988777#u32),
  (1078988777#u32,662761182#u32),
  (277190863#u32,2137253840#u32),
  (2137253840#u32,1870292784#u32),
  (816500702#u32,1764869715#u32),
  (1764869715#u32,1330982945#u32),
  (1259936220#u32,2067445894#u32),
  (2067445894#u32,887547427#u32),
  (1513273850#u32,1722220683#u32),
  (1722220683#u32,634209797#u32),
  (1564688601#u32,591957108#u32),
  (591957108#u32,582795046#u32),
  (1529521733#u32,1200601350#u32),
  (1200601350#u32,617961914#u32),
  (799417018#u32,157314149#u32),
  (157314149#u32,1348066629#u32),
  (1811854824#u32,734127761#u32),
  (734127761#u32,335628823#u32),
  (1312626624#u32,408174531#u32),
  (408174531#u32,834857023#u32),
  (388664435#u32,1700426073#u32),
  (1700426073#u32,1758819212#u32),
  (2129034372#u32,1920159279#u32),
  (1920159279#u32,18449275#u32),
  (1031337775#u32,1391460640#u32),
  (1391460640#u32,1116145872#u32),
  (2083000424#u32,83400055#u32),
  (83400055#u32,64483223#u32),
  (1755212887#u32,1545248590#u32),
  (1545248590#u32,392270760#u32),
  (97731769#u32,427520892#u32),
  (427520892#u32,2049751878#u32),
  (1461518819#u32,1258709018#u32),
  (1258709018#u32,685964828#u32),
  (822026787#u32,790328297#u32),
  (790328297#u32,1325456860#u32),
  (1887931203#u32,983768063#u32),
  (983768063#u32,259552444#u32),
  (1403104042#u32,1214106139#u32),
  (1214106139#u32,744379605#u32),
  (162197904#u32,1576977305#u32),
  (1576977305#u32,1985285743#u32),
  (1519708073#u32,1761924179#u32),
  (1761924179#u32,627775574#u32)]

theorem geometry_A_448 : circleCM (g ^ (14681088 : Int)) = (⟨300510473,181714998⟩ : CM31Exact) := by
  change circleCM (g ^ ((6292480 : Int) + 8388608)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_384 geometry_power_23
  decide

theorem geometry_A_449 : circleCM (g ^ (551552000 : Int)) = (⟨181714998,1846973174⟩ : CM31Exact) := by
  change circleCM (g ^ ((14681088 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_448 geometry_power_29
  decide

theorem geometry_A_450 : circleCM (g ^ (283116544 : Int)) = (⟨379559102,697727211⟩ : CM31Exact) := by
  change circleCM (g ^ ((14681088 : Int) + 268435456)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_448 geometry_power_28
  decide

theorem geometry_A_451 : circleCM (g ^ (819987456 : Int)) = (⟨697727211,1767924545⟩ : CM31Exact) := by
  change circleCM (g ^ ((283116544 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_450 geometry_power_29
  decide

theorem geometry_A_452 : circleCM (g ^ (148898816 : Int)) = (⟨1556533402,2005793122⟩ : CM31Exact) := by
  change circleCM (g ^ ((14681088 : Int) + 134217728)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_448 geometry_power_27
  decide

theorem geometry_A_453 : circleCM (g ^ (685769728 : Int)) = (⟨2005793122,590950245⟩ : CM31Exact) := by
  change circleCM (g ^ ((148898816 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_452 geometry_power_29
  decide

theorem geometry_A_454 : circleCM (g ^ (417334272 : Int)) = (⟨1694422100,342104775⟩ : CM31Exact) := by
  change circleCM (g ^ ((148898816 : Int) + 268435456)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_452 geometry_power_28
  decide

theorem geometry_A_455 : circleCM (g ^ (954205184 : Int)) = (⟨342104775,453061547⟩ : CM31Exact) := by
  change circleCM (g ^ ((417334272 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_454 geometry_power_29
  decide

theorem geometry_A_456 : circleCM (g ^ (81789952 : Int)) = (⟨512321057,1271549173⟩ : CM31Exact) := by
  change circleCM (g ^ ((14681088 : Int) + 67108864)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_448 geometry_power_26
  decide

theorem geometry_A_457 : circleCM (g ^ (618660864 : Int)) = (⟨1271549173,1635162590⟩ : CM31Exact) := by
  change circleCM (g ^ ((81789952 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_456 geometry_power_29
  decide

theorem geometry_A_458 : circleCM (g ^ (350225408 : Int)) = (⟨1502308947,1936338240⟩ : CM31Exact) := by
  change circleCM (g ^ ((81789952 : Int) + 268435456)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_456 geometry_power_28
  decide

theorem geometry_A_459 : circleCM (g ^ (887096320 : Int)) = (⟨1936338240,645174700⟩ : CM31Exact) := by
  change circleCM (g ^ ((350225408 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_458 geometry_power_29
  decide

theorem geometry_A_460 : circleCM (g ^ (216007680 : Int)) = (⟨1988815881,645751943⟩ : CM31Exact) := by
  change circleCM (g ^ ((81789952 : Int) + 134217728)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_456 geometry_power_27
  decide

theorem geometry_A_461 : circleCM (g ^ (752878592 : Int)) = (⟨645751943,158667766⟩ : CM31Exact) := by
  change circleCM (g ^ ((216007680 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_460 geometry_power_29
  decide

theorem geometry_A_462 : circleCM (g ^ (484443136 : Int)) = (⟨675847432,1010741234⟩ : CM31Exact) := by
  change circleCM (g ^ ((216007680 : Int) + 268435456)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_460 geometry_power_28
  decide

theorem geometry_A_463 : circleCM (g ^ (1021314048 : Int)) = (⟨1010741234,1471636215⟩ : CM31Exact) := by
  change circleCM (g ^ ((484443136 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_462 geometry_power_29
  decide

theorem geometry_A_464 : circleCM (g ^ (48235520 : Int)) = (⟨501721213,24836471⟩ : CM31Exact) := by
  change circleCM (g ^ ((14681088 : Int) + 33554432)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_448 geometry_power_25
  decide

theorem geometry_A_465 : circleCM (g ^ (585106432 : Int)) = (⟨24836471,1645762434⟩ : CM31Exact) := by
  change circleCM (g ^ ((48235520 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_464 geometry_power_29
  decide

theorem geometry_A_466 : circleCM (g ^ (316670976 : Int)) = (⟨1358569314,679273363⟩ : CM31Exact) := by
  change circleCM (g ^ ((48235520 : Int) + 268435456)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_464 geometry_power_28
  decide

theorem geometry_A_467 : circleCM (g ^ (853541888 : Int)) = (⟨679273363,788914333⟩ : CM31Exact) := by
  change circleCM (g ^ ((316670976 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_466 geometry_power_29
  decide

theorem geometry_A_468 : circleCM (g ^ (182453248 : Int)) = (⟨1484722465,1078988777⟩ : CM31Exact) := by
  change circleCM (g ^ ((48235520 : Int) + 134217728)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_464 geometry_power_27
  decide

theorem geometry_A_469 : circleCM (g ^ (719324160 : Int)) = (⟨1078988777,662761182⟩ : CM31Exact) := by
  change circleCM (g ^ ((182453248 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_468 geometry_power_29
  decide

theorem geometry_A_470 : circleCM (g ^ (450888704 : Int)) = (⟨277190863,2137253840⟩ : CM31Exact) := by
  change circleCM (g ^ ((182453248 : Int) + 268435456)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_468 geometry_power_28
  decide

theorem geometry_A_471 : circleCM (g ^ (987759616 : Int)) = (⟨2137253840,1870292784⟩ : CM31Exact) := by
  change circleCM (g ^ ((450888704 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_470 geometry_power_29
  decide

theorem geometry_A_472 : circleCM (g ^ (115344384 : Int)) = (⟨816500702,1764869715⟩ : CM31Exact) := by
  change circleCM (g ^ ((48235520 : Int) + 67108864)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_464 geometry_power_26
  decide

theorem geometry_A_473 : circleCM (g ^ (652215296 : Int)) = (⟨1764869715,1330982945⟩ : CM31Exact) := by
  change circleCM (g ^ ((115344384 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_472 geometry_power_29
  decide

theorem geometry_A_474 : circleCM (g ^ (383779840 : Int)) = (⟨1259936220,2067445894⟩ : CM31Exact) := by
  change circleCM (g ^ ((115344384 : Int) + 268435456)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_472 geometry_power_28
  decide

theorem geometry_A_475 : circleCM (g ^ (920650752 : Int)) = (⟨2067445894,887547427⟩ : CM31Exact) := by
  change circleCM (g ^ ((383779840 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_474 geometry_power_29
  decide

theorem geometry_A_476 : circleCM (g ^ (249562112 : Int)) = (⟨1513273850,1722220683⟩ : CM31Exact) := by
  change circleCM (g ^ ((115344384 : Int) + 134217728)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_472 geometry_power_27
  decide

theorem geometry_A_477 : circleCM (g ^ (786433024 : Int)) = (⟨1722220683,634209797⟩ : CM31Exact) := by
  change circleCM (g ^ ((249562112 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_476 geometry_power_29
  decide

theorem geometry_A_478 : circleCM (g ^ (517997568 : Int)) = (⟨1564688601,591957108⟩ : CM31Exact) := by
  change circleCM (g ^ ((249562112 : Int) + 268435456)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_476 geometry_power_28
  decide

theorem geometry_A_479 : circleCM (g ^ (1054868480 : Int)) = (⟨591957108,582795046⟩ : CM31Exact) := by
  change circleCM (g ^ ((517997568 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_478 geometry_power_29
  decide

theorem geometry_A_480 : circleCM (g ^ (31458304 : Int)) = (⟨1529521733,1200601350⟩ : CM31Exact) := by
  change circleCM (g ^ ((14681088 : Int) + 16777216)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_448 geometry_power_24
  decide

theorem geometry_A_481 : circleCM (g ^ (568329216 : Int)) = (⟨1200601350,617961914⟩ : CM31Exact) := by
  change circleCM (g ^ ((31458304 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_480 geometry_power_29
  decide

theorem geometry_A_482 : circleCM (g ^ (299893760 : Int)) = (⟨799417018,157314149⟩ : CM31Exact) := by
  change circleCM (g ^ ((31458304 : Int) + 268435456)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_480 geometry_power_28
  decide

theorem geometry_A_483 : circleCM (g ^ (836764672 : Int)) = (⟨157314149,1348066629⟩ : CM31Exact) := by
  change circleCM (g ^ ((299893760 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_482 geometry_power_29
  decide

theorem geometry_A_484 : circleCM (g ^ (165676032 : Int)) = (⟨1811854824,734127761⟩ : CM31Exact) := by
  change circleCM (g ^ ((31458304 : Int) + 134217728)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_480 geometry_power_27
  decide

theorem geometry_A_485 : circleCM (g ^ (702546944 : Int)) = (⟨734127761,335628823⟩ : CM31Exact) := by
  change circleCM (g ^ ((165676032 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_484 geometry_power_29
  decide

theorem geometry_A_486 : circleCM (g ^ (434111488 : Int)) = (⟨1312626624,408174531⟩ : CM31Exact) := by
  change circleCM (g ^ ((165676032 : Int) + 268435456)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_484 geometry_power_28
  decide

theorem geometry_A_487 : circleCM (g ^ (970982400 : Int)) = (⟨408174531,834857023⟩ : CM31Exact) := by
  change circleCM (g ^ ((434111488 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_486 geometry_power_29
  decide

theorem geometry_A_488 : circleCM (g ^ (98567168 : Int)) = (⟨388664435,1700426073⟩ : CM31Exact) := by
  change circleCM (g ^ ((31458304 : Int) + 67108864)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_480 geometry_power_26
  decide

theorem geometry_A_489 : circleCM (g ^ (635438080 : Int)) = (⟨1700426073,1758819212⟩ : CM31Exact) := by
  change circleCM (g ^ ((98567168 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_488 geometry_power_29
  decide

theorem geometry_A_490 : circleCM (g ^ (367002624 : Int)) = (⟨2129034372,1920159279⟩ : CM31Exact) := by
  change circleCM (g ^ ((98567168 : Int) + 268435456)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_488 geometry_power_28
  decide

theorem geometry_A_491 : circleCM (g ^ (903873536 : Int)) = (⟨1920159279,18449275⟩ : CM31Exact) := by
  change circleCM (g ^ ((367002624 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_490 geometry_power_29
  decide

theorem geometry_A_492 : circleCM (g ^ (232784896 : Int)) = (⟨1031337775,1391460640⟩ : CM31Exact) := by
  change circleCM (g ^ ((98567168 : Int) + 134217728)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_488 geometry_power_27
  decide

theorem geometry_A_493 : circleCM (g ^ (769655808 : Int)) = (⟨1391460640,1116145872⟩ : CM31Exact) := by
  change circleCM (g ^ ((232784896 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_492 geometry_power_29
  decide

theorem geometry_A_494 : circleCM (g ^ (501220352 : Int)) = (⟨2083000424,83400055⟩ : CM31Exact) := by
  change circleCM (g ^ ((232784896 : Int) + 268435456)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_492 geometry_power_28
  decide

theorem geometry_A_495 : circleCM (g ^ (1038091264 : Int)) = (⟨83400055,64483223⟩ : CM31Exact) := by
  change circleCM (g ^ ((501220352 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_494 geometry_power_29
  decide

theorem geometry_A_496 : circleCM (g ^ (65012736 : Int)) = (⟨1755212887,1545248590⟩ : CM31Exact) := by
  change circleCM (g ^ ((31458304 : Int) + 33554432)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_480 geometry_power_25
  decide

theorem geometry_A_497 : circleCM (g ^ (601883648 : Int)) = (⟨1545248590,392270760⟩ : CM31Exact) := by
  change circleCM (g ^ ((65012736 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_496 geometry_power_29
  decide

theorem geometry_A_498 : circleCM (g ^ (333448192 : Int)) = (⟨97731769,427520892⟩ : CM31Exact) := by
  change circleCM (g ^ ((65012736 : Int) + 268435456)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_496 geometry_power_28
  decide

theorem geometry_A_499 : circleCM (g ^ (870319104 : Int)) = (⟨427520892,2049751878⟩ : CM31Exact) := by
  change circleCM (g ^ ((333448192 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_498 geometry_power_29
  decide

theorem geometry_A_500 : circleCM (g ^ (199230464 : Int)) = (⟨1461518819,1258709018⟩ : CM31Exact) := by
  change circleCM (g ^ ((65012736 : Int) + 134217728)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_496 geometry_power_27
  decide

theorem geometry_A_501 : circleCM (g ^ (736101376 : Int)) = (⟨1258709018,685964828⟩ : CM31Exact) := by
  change circleCM (g ^ ((199230464 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_500 geometry_power_29
  decide

theorem geometry_A_502 : circleCM (g ^ (467665920 : Int)) = (⟨822026787,790328297⟩ : CM31Exact) := by
  change circleCM (g ^ ((199230464 : Int) + 268435456)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_500 geometry_power_28
  decide

theorem geometry_A_503 : circleCM (g ^ (1004536832 : Int)) = (⟨790328297,1325456860⟩ : CM31Exact) := by
  change circleCM (g ^ ((467665920 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_502 geometry_power_29
  decide

theorem geometry_A_504 : circleCM (g ^ (132121600 : Int)) = (⟨1887931203,983768063⟩ : CM31Exact) := by
  change circleCM (g ^ ((65012736 : Int) + 67108864)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_496 geometry_power_26
  decide

theorem geometry_A_505 : circleCM (g ^ (668992512 : Int)) = (⟨983768063,259552444⟩ : CM31Exact) := by
  change circleCM (g ^ ((132121600 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_504 geometry_power_29
  decide

theorem geometry_A_506 : circleCM (g ^ (400557056 : Int)) = (⟨1403104042,1214106139⟩ : CM31Exact) := by
  change circleCM (g ^ ((132121600 : Int) + 268435456)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_504 geometry_power_28
  decide

theorem geometry_A_507 : circleCM (g ^ (937427968 : Int)) = (⟨1214106139,744379605⟩ : CM31Exact) := by
  change circleCM (g ^ ((400557056 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_506 geometry_power_29
  decide

theorem geometry_A_508 : circleCM (g ^ (266339328 : Int)) = (⟨162197904,1576977305⟩ : CM31Exact) := by
  change circleCM (g ^ ((132121600 : Int) + 134217728)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_504 geometry_power_27
  decide

theorem geometry_A_509 : circleCM (g ^ (803210240 : Int)) = (⟨1576977305,1985285743⟩ : CM31Exact) := by
  change circleCM (g ^ ((266339328 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_508 geometry_power_29
  decide

theorem geometry_A_510 : circleCM (g ^ (534774784 : Int)) = (⟨1519708073,1761924179⟩ : CM31Exact) := by
  change circleCM (g ^ ((266339328 : Int) + 268435456)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_508 geometry_power_28
  decide

theorem geometry_A_511 : circleCM (g ^ (1071645696 : Int)) = (⟨1761924179,627775574⟩ : CM31Exact) := by
  change circleCM (g ^ ((534774784 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_510 geometry_power_29
  decide

theorem geometryABlock7_certificate (j : Fin 64) :
    CanonCM31 (geometryRawCM (geometryABlock7[j.val]' (by change j.val < 64; exact j.isLt))) ∧
    absCM31 (geometryRawCM (geometryABlock7[j.val]' (by change j.val < 64; exact j.isLt))) =
      circleCM (g ^ (1024 + 2097152 * (reverseBits 9 (448 + j.val) : Int))) := by
  rcases j with ⟨j,hj⟩
  interval_cases j
  all_goals simp only [geometryABlock7, List.getElem_cons_zero, List.getElem_cons_succ]
  · constructor
    · change 300510473 < 2147483647 ∧ 181714998 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (448 + 0) : Int)) = 14681088 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_448.symm
  · constructor
    · change 181714998 < 2147483647 ∧ 1846973174 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (448 + 1) : Int)) = 551552000 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_449.symm
  · constructor
    · change 379559102 < 2147483647 ∧ 697727211 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (448 + 2) : Int)) = 283116544 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_450.symm
  · constructor
    · change 697727211 < 2147483647 ∧ 1767924545 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (448 + 3) : Int)) = 819987456 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_451.symm
  · constructor
    · change 1556533402 < 2147483647 ∧ 2005793122 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (448 + 4) : Int)) = 148898816 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_452.symm
  · constructor
    · change 2005793122 < 2147483647 ∧ 590950245 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (448 + 5) : Int)) = 685769728 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_453.symm
  · constructor
    · change 1694422100 < 2147483647 ∧ 342104775 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (448 + 6) : Int)) = 417334272 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_454.symm
  · constructor
    · change 342104775 < 2147483647 ∧ 453061547 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (448 + 7) : Int)) = 954205184 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_455.symm
  · constructor
    · change 512321057 < 2147483647 ∧ 1271549173 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (448 + 8) : Int)) = 81789952 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_456.symm
  · constructor
    · change 1271549173 < 2147483647 ∧ 1635162590 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (448 + 9) : Int)) = 618660864 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_457.symm
  · constructor
    · change 1502308947 < 2147483647 ∧ 1936338240 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (448 + 10) : Int)) = 350225408 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_458.symm
  · constructor
    · change 1936338240 < 2147483647 ∧ 645174700 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (448 + 11) : Int)) = 887096320 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_459.symm
  · constructor
    · change 1988815881 < 2147483647 ∧ 645751943 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (448 + 12) : Int)) = 216007680 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_460.symm
  · constructor
    · change 645751943 < 2147483647 ∧ 158667766 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (448 + 13) : Int)) = 752878592 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_461.symm
  · constructor
    · change 675847432 < 2147483647 ∧ 1010741234 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (448 + 14) : Int)) = 484443136 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_462.symm
  · constructor
    · change 1010741234 < 2147483647 ∧ 1471636215 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (448 + 15) : Int)) = 1021314048 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_463.symm
  · constructor
    · change 501721213 < 2147483647 ∧ 24836471 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (448 + 16) : Int)) = 48235520 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_464.symm
  · constructor
    · change 24836471 < 2147483647 ∧ 1645762434 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (448 + 17) : Int)) = 585106432 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_465.symm
  · constructor
    · change 1358569314 < 2147483647 ∧ 679273363 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (448 + 18) : Int)) = 316670976 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_466.symm
  · constructor
    · change 679273363 < 2147483647 ∧ 788914333 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (448 + 19) : Int)) = 853541888 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_467.symm
  · constructor
    · change 1484722465 < 2147483647 ∧ 1078988777 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (448 + 20) : Int)) = 182453248 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_468.symm
  · constructor
    · change 1078988777 < 2147483647 ∧ 662761182 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (448 + 21) : Int)) = 719324160 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_469.symm
  · constructor
    · change 277190863 < 2147483647 ∧ 2137253840 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (448 + 22) : Int)) = 450888704 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_470.symm
  · constructor
    · change 2137253840 < 2147483647 ∧ 1870292784 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (448 + 23) : Int)) = 987759616 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_471.symm
  · constructor
    · change 816500702 < 2147483647 ∧ 1764869715 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (448 + 24) : Int)) = 115344384 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_472.symm
  · constructor
    · change 1764869715 < 2147483647 ∧ 1330982945 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (448 + 25) : Int)) = 652215296 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_473.symm
  · constructor
    · change 1259936220 < 2147483647 ∧ 2067445894 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (448 + 26) : Int)) = 383779840 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_474.symm
  · constructor
    · change 2067445894 < 2147483647 ∧ 887547427 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (448 + 27) : Int)) = 920650752 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_475.symm
  · constructor
    · change 1513273850 < 2147483647 ∧ 1722220683 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (448 + 28) : Int)) = 249562112 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_476.symm
  · constructor
    · change 1722220683 < 2147483647 ∧ 634209797 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (448 + 29) : Int)) = 786433024 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_477.symm
  · constructor
    · change 1564688601 < 2147483647 ∧ 591957108 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (448 + 30) : Int)) = 517997568 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_478.symm
  · constructor
    · change 591957108 < 2147483647 ∧ 582795046 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (448 + 31) : Int)) = 1054868480 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_479.symm
  · constructor
    · change 1529521733 < 2147483647 ∧ 1200601350 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (448 + 32) : Int)) = 31458304 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_480.symm
  · constructor
    · change 1200601350 < 2147483647 ∧ 617961914 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (448 + 33) : Int)) = 568329216 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_481.symm
  · constructor
    · change 799417018 < 2147483647 ∧ 157314149 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (448 + 34) : Int)) = 299893760 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_482.symm
  · constructor
    · change 157314149 < 2147483647 ∧ 1348066629 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (448 + 35) : Int)) = 836764672 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_483.symm
  · constructor
    · change 1811854824 < 2147483647 ∧ 734127761 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (448 + 36) : Int)) = 165676032 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_484.symm
  · constructor
    · change 734127761 < 2147483647 ∧ 335628823 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (448 + 37) : Int)) = 702546944 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_485.symm
  · constructor
    · change 1312626624 < 2147483647 ∧ 408174531 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (448 + 38) : Int)) = 434111488 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_486.symm
  · constructor
    · change 408174531 < 2147483647 ∧ 834857023 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (448 + 39) : Int)) = 970982400 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_487.symm
  · constructor
    · change 388664435 < 2147483647 ∧ 1700426073 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (448 + 40) : Int)) = 98567168 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_488.symm
  · constructor
    · change 1700426073 < 2147483647 ∧ 1758819212 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (448 + 41) : Int)) = 635438080 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_489.symm
  · constructor
    · change 2129034372 < 2147483647 ∧ 1920159279 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (448 + 42) : Int)) = 367002624 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_490.symm
  · constructor
    · change 1920159279 < 2147483647 ∧ 18449275 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (448 + 43) : Int)) = 903873536 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_491.symm
  · constructor
    · change 1031337775 < 2147483647 ∧ 1391460640 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (448 + 44) : Int)) = 232784896 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_492.symm
  · constructor
    · change 1391460640 < 2147483647 ∧ 1116145872 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (448 + 45) : Int)) = 769655808 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_493.symm
  · constructor
    · change 2083000424 < 2147483647 ∧ 83400055 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (448 + 46) : Int)) = 501220352 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_494.symm
  · constructor
    · change 83400055 < 2147483647 ∧ 64483223 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (448 + 47) : Int)) = 1038091264 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_495.symm
  · constructor
    · change 1755212887 < 2147483647 ∧ 1545248590 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (448 + 48) : Int)) = 65012736 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_496.symm
  · constructor
    · change 1545248590 < 2147483647 ∧ 392270760 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (448 + 49) : Int)) = 601883648 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_497.symm
  · constructor
    · change 97731769 < 2147483647 ∧ 427520892 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (448 + 50) : Int)) = 333448192 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_498.symm
  · constructor
    · change 427520892 < 2147483647 ∧ 2049751878 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (448 + 51) : Int)) = 870319104 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_499.symm
  · constructor
    · change 1461518819 < 2147483647 ∧ 1258709018 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (448 + 52) : Int)) = 199230464 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_500.symm
  · constructor
    · change 1258709018 < 2147483647 ∧ 685964828 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (448 + 53) : Int)) = 736101376 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_501.symm
  · constructor
    · change 822026787 < 2147483647 ∧ 790328297 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (448 + 54) : Int)) = 467665920 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_502.symm
  · constructor
    · change 790328297 < 2147483647 ∧ 1325456860 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (448 + 55) : Int)) = 1004536832 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_503.symm
  · constructor
    · change 1887931203 < 2147483647 ∧ 983768063 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (448 + 56) : Int)) = 132121600 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_504.symm
  · constructor
    · change 983768063 < 2147483647 ∧ 259552444 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (448 + 57) : Int)) = 668992512 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_505.symm
  · constructor
    · change 1403104042 < 2147483647 ∧ 1214106139 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (448 + 58) : Int)) = 400557056 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_506.symm
  · constructor
    · change 1214106139 < 2147483647 ∧ 744379605 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (448 + 59) : Int)) = 937427968 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_507.symm
  · constructor
    · change 162197904 < 2147483647 ∧ 1576977305 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (448 + 60) : Int)) = 266339328 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_508.symm
  · constructor
    · change 1576977305 < 2147483647 ∧ 1985285743 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (448 + 61) : Int)) = 803210240 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_509.symm
  · constructor
    · change 1519708073 < 2147483647 ∧ 1761924179 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (448 + 62) : Int)) = 534774784 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_510.symm
  · constructor
    · change 1761924179 < 2147483647 ∧ 627775574 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (448 + 63) : Int)) = 1071645696 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_511.symm

#print axioms geometry_A_448
#print axioms geometry_A_449
#print axioms geometry_A_450
#print axioms geometry_A_451
#print axioms geometry_A_452
#print axioms geometry_A_453
#print axioms geometry_A_454
#print axioms geometry_A_455
#print axioms geometry_A_456
#print axioms geometry_A_457
#print axioms geometry_A_458
#print axioms geometry_A_459
#print axioms geometry_A_460
#print axioms geometry_A_461
#print axioms geometry_A_462
#print axioms geometry_A_463
#print axioms geometry_A_464
#print axioms geometry_A_465
#print axioms geometry_A_466
#print axioms geometry_A_467
#print axioms geometry_A_468
#print axioms geometry_A_469
#print axioms geometry_A_470
#print axioms geometry_A_471
#print axioms geometry_A_472
#print axioms geometry_A_473
#print axioms geometry_A_474
#print axioms geometry_A_475
#print axioms geometry_A_476
#print axioms geometry_A_477
#print axioms geometry_A_478
#print axioms geometry_A_479
#print axioms geometry_A_480
#print axioms geometry_A_481
#print axioms geometry_A_482
#print axioms geometry_A_483
#print axioms geometry_A_484
#print axioms geometry_A_485
#print axioms geometry_A_486
#print axioms geometry_A_487
#print axioms geometry_A_488
#print axioms geometry_A_489
#print axioms geometry_A_490
#print axioms geometry_A_491
#print axioms geometry_A_492
#print axioms geometry_A_493
#print axioms geometry_A_494
#print axioms geometry_A_495
#print axioms geometry_A_496
#print axioms geometry_A_497
#print axioms geometry_A_498
#print axioms geometry_A_499
#print axioms geometry_A_500
#print axioms geometry_A_501
#print axioms geometry_A_502
#print axioms geometry_A_503
#print axioms geometry_A_504
#print axioms geometry_A_505
#print axioms geometry_A_506
#print axioms geometry_A_507
#print axioms geometry_A_508
#print axioms geometry_A_509
#print axioms geometry_A_510
#print axioms geometry_A_511
#print axioms geometryABlock7_certificate
end AspisRefine
