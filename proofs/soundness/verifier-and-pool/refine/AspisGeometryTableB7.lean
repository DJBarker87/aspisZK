import AspisGeometryTableB6

namespace AspisRefine
open AspisCircleGroupOrder AspisV8R15.ExactTowerBase

open Aeneas Aeneas.Std AspisX1 AspisV5FriBitReverse

def geometryBBlock7 : List (U32 × U32) := [
  (1124768046#u32,299494314#u32),
  (1055409021#u32,1215994438#u32),
  (333636023#u32,948573238#u32),
  (548067276#u32,713948312#u32),
  (1458581325#u32,1279621404#u32),
  (1873772561#u32,1110881047#u32),
  (994459063#u32,1883501554#u32),
  (308028775#u32,1118600221#u32),
  (1924483244#u32,1528988896#u32),
  (176039723#u32,154417691#u32),
  (841695573#u32,113926739#u32),
  (52691895#u32,801280851#u32),
  (1212320872#u32,1495300507#u32),
  (540487422#u32,1063443989#u32),
  (1994468584#u32,1611997849#u32),
  (2119188567#u32,919124989#u32),
  (1753543609#u32,1294275673#u32),
  (1908790330#u32,386453773#u32),
  (1573749961#u32,753946855#u32),
  (305276529#u32,1041544704#u32),
  (128738146#u32,457848703#u32),
  (582395095#u32,1653762059#u32),
  (1104635206#u32,858881536#u32),
  (1504303166#u32,365743328#u32),
  (122809504#u32,181977862#u32),
  (617875881#u32,1291144021#u32),
  (895013455#u32,284231781#u32),
  (1880738855#u32,621634671#u32),
  (1300871249#u32,1490001285#u32),
  (454136966#u32,941654637#u32),
  (277472845#u32,620479805#u32),
  (594888648#u32,735387713#u32),
  (1168068815#u32,1631133982#u32),
  (598225672#u32,477392696#u32),
  (1272345615#u32,2072662117#u32),
  (1788571406#u32,979662875#u32),
  (655623719#u32,353143806#u32),
  (1258493728#u32,1482265298#u32),
  (854296756#u32,1657148963#u32),
  (1287455995#u32,1262269285#u32),
  (1389630114#u32,73256692#u32),
  (463066423#u32,383444756#u32),
  (401706099#u32,967129345#u32),
  (1055629173#u32,1510653447#u32),
  (1775957340#u32,1042791219#u32),
  (1767305484#u32,1767768510#u32),
  (702523908#u32,198087577#u32),
  (498379185#u32,365852161#u32),
  (1029759507#u32,977441374#u32),
  (531874659#u32,2093948690#u32),
  (274337143#u32,1881376116#u32),
  (1734948438#u32,924408729#u32),
  (875099799#u32,1659345298#u32),
  (1568619121#u32,824042977#u32),
  (936298450#u32,1105042578#u32),
  (1577684276#u32,2022021752#u32),
  (404074859#u32,398369746#u32),
  (931704942#u32,1582955093#u32),
  (18011247#u32,565274326#u32),
  (931164423#u32,2037669329#u32),
  (1309629376#u32,2080668066#u32),
  (1286492231#u32,1508399759#u32),
  (1807661853#u32,544066780#u32),
  (1942053500#u32,1814876063#u32)]

theorem geometry_B_448 : circleCM (g ^ (28672 : Int)) = (⟨1124768046,299494314⟩ : CM31Exact) := by
  change circleCM (g ^ ((12288 : Int) + 16384)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_384 geometry_power_14
  decide

theorem geometry_B_449 : circleCM (g ^ (1077248 : Int)) = (⟨1055409021,1215994438⟩ : CM31Exact) := by
  change circleCM (g ^ ((28672 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_448 geometry_power_20
  decide

theorem geometry_B_450 : circleCM (g ^ (552960 : Int)) = (⟨333636023,948573238⟩ : CM31Exact) := by
  change circleCM (g ^ ((28672 : Int) + 524288)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_448 geometry_power_19
  decide

theorem geometry_B_451 : circleCM (g ^ (1601536 : Int)) = (⟨548067276,713948312⟩ : CM31Exact) := by
  change circleCM (g ^ ((552960 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_450 geometry_power_20
  decide

theorem geometry_B_452 : circleCM (g ^ (290816 : Int)) = (⟨1458581325,1279621404⟩ : CM31Exact) := by
  change circleCM (g ^ ((28672 : Int) + 262144)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_448 geometry_power_18
  decide

theorem geometry_B_453 : circleCM (g ^ (1339392 : Int)) = (⟨1873772561,1110881047⟩ : CM31Exact) := by
  change circleCM (g ^ ((290816 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_452 geometry_power_20
  decide

theorem geometry_B_454 : circleCM (g ^ (815104 : Int)) = (⟨994459063,1883501554⟩ : CM31Exact) := by
  change circleCM (g ^ ((290816 : Int) + 524288)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_452 geometry_power_19
  decide

theorem geometry_B_455 : circleCM (g ^ (1863680 : Int)) = (⟨308028775,1118600221⟩ : CM31Exact) := by
  change circleCM (g ^ ((815104 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_454 geometry_power_20
  decide

theorem geometry_B_456 : circleCM (g ^ (159744 : Int)) = (⟨1924483244,1528988896⟩ : CM31Exact) := by
  change circleCM (g ^ ((28672 : Int) + 131072)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_448 geometry_power_17
  decide

theorem geometry_B_457 : circleCM (g ^ (1208320 : Int)) = (⟨176039723,154417691⟩ : CM31Exact) := by
  change circleCM (g ^ ((159744 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_456 geometry_power_20
  decide

theorem geometry_B_458 : circleCM (g ^ (684032 : Int)) = (⟨841695573,113926739⟩ : CM31Exact) := by
  change circleCM (g ^ ((159744 : Int) + 524288)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_456 geometry_power_19
  decide

theorem geometry_B_459 : circleCM (g ^ (1732608 : Int)) = (⟨52691895,801280851⟩ : CM31Exact) := by
  change circleCM (g ^ ((684032 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_458 geometry_power_20
  decide

theorem geometry_B_460 : circleCM (g ^ (421888 : Int)) = (⟨1212320872,1495300507⟩ : CM31Exact) := by
  change circleCM (g ^ ((159744 : Int) + 262144)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_456 geometry_power_18
  decide

theorem geometry_B_461 : circleCM (g ^ (1470464 : Int)) = (⟨540487422,1063443989⟩ : CM31Exact) := by
  change circleCM (g ^ ((421888 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_460 geometry_power_20
  decide

theorem geometry_B_462 : circleCM (g ^ (946176 : Int)) = (⟨1994468584,1611997849⟩ : CM31Exact) := by
  change circleCM (g ^ ((421888 : Int) + 524288)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_460 geometry_power_19
  decide

theorem geometry_B_463 : circleCM (g ^ (1994752 : Int)) = (⟨2119188567,919124989⟩ : CM31Exact) := by
  change circleCM (g ^ ((946176 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_462 geometry_power_20
  decide

theorem geometry_B_464 : circleCM (g ^ (94208 : Int)) = (⟨1753543609,1294275673⟩ : CM31Exact) := by
  change circleCM (g ^ ((28672 : Int) + 65536)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_448 geometry_power_16
  decide

theorem geometry_B_465 : circleCM (g ^ (1142784 : Int)) = (⟨1908790330,386453773⟩ : CM31Exact) := by
  change circleCM (g ^ ((94208 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_464 geometry_power_20
  decide

theorem geometry_B_466 : circleCM (g ^ (618496 : Int)) = (⟨1573749961,753946855⟩ : CM31Exact) := by
  change circleCM (g ^ ((94208 : Int) + 524288)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_464 geometry_power_19
  decide

theorem geometry_B_467 : circleCM (g ^ (1667072 : Int)) = (⟨305276529,1041544704⟩ : CM31Exact) := by
  change circleCM (g ^ ((618496 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_466 geometry_power_20
  decide

theorem geometry_B_468 : circleCM (g ^ (356352 : Int)) = (⟨128738146,457848703⟩ : CM31Exact) := by
  change circleCM (g ^ ((94208 : Int) + 262144)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_464 geometry_power_18
  decide

theorem geometry_B_469 : circleCM (g ^ (1404928 : Int)) = (⟨582395095,1653762059⟩ : CM31Exact) := by
  change circleCM (g ^ ((356352 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_468 geometry_power_20
  decide

theorem geometry_B_470 : circleCM (g ^ (880640 : Int)) = (⟨1104635206,858881536⟩ : CM31Exact) := by
  change circleCM (g ^ ((356352 : Int) + 524288)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_468 geometry_power_19
  decide

theorem geometry_B_471 : circleCM (g ^ (1929216 : Int)) = (⟨1504303166,365743328⟩ : CM31Exact) := by
  change circleCM (g ^ ((880640 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_470 geometry_power_20
  decide

theorem geometry_B_472 : circleCM (g ^ (225280 : Int)) = (⟨122809504,181977862⟩ : CM31Exact) := by
  change circleCM (g ^ ((94208 : Int) + 131072)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_464 geometry_power_17
  decide

theorem geometry_B_473 : circleCM (g ^ (1273856 : Int)) = (⟨617875881,1291144021⟩ : CM31Exact) := by
  change circleCM (g ^ ((225280 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_472 geometry_power_20
  decide

theorem geometry_B_474 : circleCM (g ^ (749568 : Int)) = (⟨895013455,284231781⟩ : CM31Exact) := by
  change circleCM (g ^ ((225280 : Int) + 524288)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_472 geometry_power_19
  decide

theorem geometry_B_475 : circleCM (g ^ (1798144 : Int)) = (⟨1880738855,621634671⟩ : CM31Exact) := by
  change circleCM (g ^ ((749568 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_474 geometry_power_20
  decide

theorem geometry_B_476 : circleCM (g ^ (487424 : Int)) = (⟨1300871249,1490001285⟩ : CM31Exact) := by
  change circleCM (g ^ ((225280 : Int) + 262144)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_472 geometry_power_18
  decide

theorem geometry_B_477 : circleCM (g ^ (1536000 : Int)) = (⟨454136966,941654637⟩ : CM31Exact) := by
  change circleCM (g ^ ((487424 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_476 geometry_power_20
  decide

theorem geometry_B_478 : circleCM (g ^ (1011712 : Int)) = (⟨277472845,620479805⟩ : CM31Exact) := by
  change circleCM (g ^ ((487424 : Int) + 524288)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_476 geometry_power_19
  decide

theorem geometry_B_479 : circleCM (g ^ (2060288 : Int)) = (⟨594888648,735387713⟩ : CM31Exact) := by
  change circleCM (g ^ ((1011712 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_478 geometry_power_20
  decide

theorem geometry_B_480 : circleCM (g ^ (61440 : Int)) = (⟨1168068815,1631133982⟩ : CM31Exact) := by
  change circleCM (g ^ ((28672 : Int) + 32768)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_448 geometry_power_15
  decide

theorem geometry_B_481 : circleCM (g ^ (1110016 : Int)) = (⟨598225672,477392696⟩ : CM31Exact) := by
  change circleCM (g ^ ((61440 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_480 geometry_power_20
  decide

theorem geometry_B_482 : circleCM (g ^ (585728 : Int)) = (⟨1272345615,2072662117⟩ : CM31Exact) := by
  change circleCM (g ^ ((61440 : Int) + 524288)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_480 geometry_power_19
  decide

theorem geometry_B_483 : circleCM (g ^ (1634304 : Int)) = (⟨1788571406,979662875⟩ : CM31Exact) := by
  change circleCM (g ^ ((585728 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_482 geometry_power_20
  decide

theorem geometry_B_484 : circleCM (g ^ (323584 : Int)) = (⟨655623719,353143806⟩ : CM31Exact) := by
  change circleCM (g ^ ((61440 : Int) + 262144)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_480 geometry_power_18
  decide

theorem geometry_B_485 : circleCM (g ^ (1372160 : Int)) = (⟨1258493728,1482265298⟩ : CM31Exact) := by
  change circleCM (g ^ ((323584 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_484 geometry_power_20
  decide

theorem geometry_B_486 : circleCM (g ^ (847872 : Int)) = (⟨854296756,1657148963⟩ : CM31Exact) := by
  change circleCM (g ^ ((323584 : Int) + 524288)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_484 geometry_power_19
  decide

theorem geometry_B_487 : circleCM (g ^ (1896448 : Int)) = (⟨1287455995,1262269285⟩ : CM31Exact) := by
  change circleCM (g ^ ((847872 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_486 geometry_power_20
  decide

theorem geometry_B_488 : circleCM (g ^ (192512 : Int)) = (⟨1389630114,73256692⟩ : CM31Exact) := by
  change circleCM (g ^ ((61440 : Int) + 131072)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_480 geometry_power_17
  decide

theorem geometry_B_489 : circleCM (g ^ (1241088 : Int)) = (⟨463066423,383444756⟩ : CM31Exact) := by
  change circleCM (g ^ ((192512 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_488 geometry_power_20
  decide

theorem geometry_B_490 : circleCM (g ^ (716800 : Int)) = (⟨401706099,967129345⟩ : CM31Exact) := by
  change circleCM (g ^ ((192512 : Int) + 524288)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_488 geometry_power_19
  decide

theorem geometry_B_491 : circleCM (g ^ (1765376 : Int)) = (⟨1055629173,1510653447⟩ : CM31Exact) := by
  change circleCM (g ^ ((716800 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_490 geometry_power_20
  decide

theorem geometry_B_492 : circleCM (g ^ (454656 : Int)) = (⟨1775957340,1042791219⟩ : CM31Exact) := by
  change circleCM (g ^ ((192512 : Int) + 262144)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_488 geometry_power_18
  decide

theorem geometry_B_493 : circleCM (g ^ (1503232 : Int)) = (⟨1767305484,1767768510⟩ : CM31Exact) := by
  change circleCM (g ^ ((454656 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_492 geometry_power_20
  decide

theorem geometry_B_494 : circleCM (g ^ (978944 : Int)) = (⟨702523908,198087577⟩ : CM31Exact) := by
  change circleCM (g ^ ((454656 : Int) + 524288)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_492 geometry_power_19
  decide

theorem geometry_B_495 : circleCM (g ^ (2027520 : Int)) = (⟨498379185,365852161⟩ : CM31Exact) := by
  change circleCM (g ^ ((978944 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_494 geometry_power_20
  decide

theorem geometry_B_496 : circleCM (g ^ (126976 : Int)) = (⟨1029759507,977441374⟩ : CM31Exact) := by
  change circleCM (g ^ ((61440 : Int) + 65536)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_480 geometry_power_16
  decide

theorem geometry_B_497 : circleCM (g ^ (1175552 : Int)) = (⟨531874659,2093948690⟩ : CM31Exact) := by
  change circleCM (g ^ ((126976 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_496 geometry_power_20
  decide

theorem geometry_B_498 : circleCM (g ^ (651264 : Int)) = (⟨274337143,1881376116⟩ : CM31Exact) := by
  change circleCM (g ^ ((126976 : Int) + 524288)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_496 geometry_power_19
  decide

theorem geometry_B_499 : circleCM (g ^ (1699840 : Int)) = (⟨1734948438,924408729⟩ : CM31Exact) := by
  change circleCM (g ^ ((651264 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_498 geometry_power_20
  decide

theorem geometry_B_500 : circleCM (g ^ (389120 : Int)) = (⟨875099799,1659345298⟩ : CM31Exact) := by
  change circleCM (g ^ ((126976 : Int) + 262144)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_496 geometry_power_18
  decide

theorem geometry_B_501 : circleCM (g ^ (1437696 : Int)) = (⟨1568619121,824042977⟩ : CM31Exact) := by
  change circleCM (g ^ ((389120 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_500 geometry_power_20
  decide

theorem geometry_B_502 : circleCM (g ^ (913408 : Int)) = (⟨936298450,1105042578⟩ : CM31Exact) := by
  change circleCM (g ^ ((389120 : Int) + 524288)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_500 geometry_power_19
  decide

theorem geometry_B_503 : circleCM (g ^ (1961984 : Int)) = (⟨1577684276,2022021752⟩ : CM31Exact) := by
  change circleCM (g ^ ((913408 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_502 geometry_power_20
  decide

theorem geometry_B_504 : circleCM (g ^ (258048 : Int)) = (⟨404074859,398369746⟩ : CM31Exact) := by
  change circleCM (g ^ ((126976 : Int) + 131072)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_496 geometry_power_17
  decide

theorem geometry_B_505 : circleCM (g ^ (1306624 : Int)) = (⟨931704942,1582955093⟩ : CM31Exact) := by
  change circleCM (g ^ ((258048 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_504 geometry_power_20
  decide

theorem geometry_B_506 : circleCM (g ^ (782336 : Int)) = (⟨18011247,565274326⟩ : CM31Exact) := by
  change circleCM (g ^ ((258048 : Int) + 524288)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_504 geometry_power_19
  decide

theorem geometry_B_507 : circleCM (g ^ (1830912 : Int)) = (⟨931164423,2037669329⟩ : CM31Exact) := by
  change circleCM (g ^ ((782336 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_506 geometry_power_20
  decide

theorem geometry_B_508 : circleCM (g ^ (520192 : Int)) = (⟨1309629376,2080668066⟩ : CM31Exact) := by
  change circleCM (g ^ ((258048 : Int) + 262144)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_504 geometry_power_18
  decide

theorem geometry_B_509 : circleCM (g ^ (1568768 : Int)) = (⟨1286492231,1508399759⟩ : CM31Exact) := by
  change circleCM (g ^ ((520192 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_508 geometry_power_20
  decide

theorem geometry_B_510 : circleCM (g ^ (1044480 : Int)) = (⟨1807661853,544066780⟩ : CM31Exact) := by
  change circleCM (g ^ ((520192 : Int) + 524288)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_508 geometry_power_19
  decide

theorem geometry_B_511 : circleCM (g ^ (2093056 : Int)) = (⟨1942053500,1814876063⟩ : CM31Exact) := by
  change circleCM (g ^ ((1044480 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_510 geometry_power_20
  decide

theorem geometryBBlock7_certificate (j : Fin 64) :
    CanonCM31 (geometryRawCM (geometryBBlock7[j.val]' (by change j.val < 64; exact j.isLt))) ∧
    absCM31 (geometryRawCM (geometryBBlock7[j.val]' (by change j.val < 64; exact j.isLt))) =
      circleCM (g ^ (0 + 4096 * (reverseBits 9 (448 + j.val) : Int))) := by
  rcases j with ⟨j,hj⟩
  interval_cases j
  all_goals simp only [geometryBBlock7, List.getElem_cons_zero, List.getElem_cons_succ]
  · constructor
    · change 1124768046 < 2147483647 ∧ 299494314 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (448 + 0) : Int)) = 28672 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_448.symm
  · constructor
    · change 1055409021 < 2147483647 ∧ 1215994438 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (448 + 1) : Int)) = 1077248 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_449.symm
  · constructor
    · change 333636023 < 2147483647 ∧ 948573238 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (448 + 2) : Int)) = 552960 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_450.symm
  · constructor
    · change 548067276 < 2147483647 ∧ 713948312 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (448 + 3) : Int)) = 1601536 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_451.symm
  · constructor
    · change 1458581325 < 2147483647 ∧ 1279621404 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (448 + 4) : Int)) = 290816 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_452.symm
  · constructor
    · change 1873772561 < 2147483647 ∧ 1110881047 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (448 + 5) : Int)) = 1339392 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_453.symm
  · constructor
    · change 994459063 < 2147483647 ∧ 1883501554 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (448 + 6) : Int)) = 815104 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_454.symm
  · constructor
    · change 308028775 < 2147483647 ∧ 1118600221 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (448 + 7) : Int)) = 1863680 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_455.symm
  · constructor
    · change 1924483244 < 2147483647 ∧ 1528988896 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (448 + 8) : Int)) = 159744 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_456.symm
  · constructor
    · change 176039723 < 2147483647 ∧ 154417691 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (448 + 9) : Int)) = 1208320 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_457.symm
  · constructor
    · change 841695573 < 2147483647 ∧ 113926739 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (448 + 10) : Int)) = 684032 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_458.symm
  · constructor
    · change 52691895 < 2147483647 ∧ 801280851 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (448 + 11) : Int)) = 1732608 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_459.symm
  · constructor
    · change 1212320872 < 2147483647 ∧ 1495300507 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (448 + 12) : Int)) = 421888 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_460.symm
  · constructor
    · change 540487422 < 2147483647 ∧ 1063443989 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (448 + 13) : Int)) = 1470464 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_461.symm
  · constructor
    · change 1994468584 < 2147483647 ∧ 1611997849 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (448 + 14) : Int)) = 946176 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_462.symm
  · constructor
    · change 2119188567 < 2147483647 ∧ 919124989 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (448 + 15) : Int)) = 1994752 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_463.symm
  · constructor
    · change 1753543609 < 2147483647 ∧ 1294275673 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (448 + 16) : Int)) = 94208 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_464.symm
  · constructor
    · change 1908790330 < 2147483647 ∧ 386453773 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (448 + 17) : Int)) = 1142784 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_465.symm
  · constructor
    · change 1573749961 < 2147483647 ∧ 753946855 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (448 + 18) : Int)) = 618496 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_466.symm
  · constructor
    · change 305276529 < 2147483647 ∧ 1041544704 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (448 + 19) : Int)) = 1667072 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_467.symm
  · constructor
    · change 128738146 < 2147483647 ∧ 457848703 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (448 + 20) : Int)) = 356352 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_468.symm
  · constructor
    · change 582395095 < 2147483647 ∧ 1653762059 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (448 + 21) : Int)) = 1404928 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_469.symm
  · constructor
    · change 1104635206 < 2147483647 ∧ 858881536 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (448 + 22) : Int)) = 880640 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_470.symm
  · constructor
    · change 1504303166 < 2147483647 ∧ 365743328 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (448 + 23) : Int)) = 1929216 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_471.symm
  · constructor
    · change 122809504 < 2147483647 ∧ 181977862 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (448 + 24) : Int)) = 225280 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_472.symm
  · constructor
    · change 617875881 < 2147483647 ∧ 1291144021 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (448 + 25) : Int)) = 1273856 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_473.symm
  · constructor
    · change 895013455 < 2147483647 ∧ 284231781 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (448 + 26) : Int)) = 749568 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_474.symm
  · constructor
    · change 1880738855 < 2147483647 ∧ 621634671 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (448 + 27) : Int)) = 1798144 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_475.symm
  · constructor
    · change 1300871249 < 2147483647 ∧ 1490001285 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (448 + 28) : Int)) = 487424 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_476.symm
  · constructor
    · change 454136966 < 2147483647 ∧ 941654637 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (448 + 29) : Int)) = 1536000 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_477.symm
  · constructor
    · change 277472845 < 2147483647 ∧ 620479805 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (448 + 30) : Int)) = 1011712 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_478.symm
  · constructor
    · change 594888648 < 2147483647 ∧ 735387713 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (448 + 31) : Int)) = 2060288 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_479.symm
  · constructor
    · change 1168068815 < 2147483647 ∧ 1631133982 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (448 + 32) : Int)) = 61440 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_480.symm
  · constructor
    · change 598225672 < 2147483647 ∧ 477392696 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (448 + 33) : Int)) = 1110016 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_481.symm
  · constructor
    · change 1272345615 < 2147483647 ∧ 2072662117 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (448 + 34) : Int)) = 585728 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_482.symm
  · constructor
    · change 1788571406 < 2147483647 ∧ 979662875 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (448 + 35) : Int)) = 1634304 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_483.symm
  · constructor
    · change 655623719 < 2147483647 ∧ 353143806 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (448 + 36) : Int)) = 323584 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_484.symm
  · constructor
    · change 1258493728 < 2147483647 ∧ 1482265298 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (448 + 37) : Int)) = 1372160 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_485.symm
  · constructor
    · change 854296756 < 2147483647 ∧ 1657148963 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (448 + 38) : Int)) = 847872 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_486.symm
  · constructor
    · change 1287455995 < 2147483647 ∧ 1262269285 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (448 + 39) : Int)) = 1896448 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_487.symm
  · constructor
    · change 1389630114 < 2147483647 ∧ 73256692 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (448 + 40) : Int)) = 192512 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_488.symm
  · constructor
    · change 463066423 < 2147483647 ∧ 383444756 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (448 + 41) : Int)) = 1241088 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_489.symm
  · constructor
    · change 401706099 < 2147483647 ∧ 967129345 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (448 + 42) : Int)) = 716800 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_490.symm
  · constructor
    · change 1055629173 < 2147483647 ∧ 1510653447 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (448 + 43) : Int)) = 1765376 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_491.symm
  · constructor
    · change 1775957340 < 2147483647 ∧ 1042791219 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (448 + 44) : Int)) = 454656 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_492.symm
  · constructor
    · change 1767305484 < 2147483647 ∧ 1767768510 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (448 + 45) : Int)) = 1503232 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_493.symm
  · constructor
    · change 702523908 < 2147483647 ∧ 198087577 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (448 + 46) : Int)) = 978944 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_494.symm
  · constructor
    · change 498379185 < 2147483647 ∧ 365852161 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (448 + 47) : Int)) = 2027520 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_495.symm
  · constructor
    · change 1029759507 < 2147483647 ∧ 977441374 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (448 + 48) : Int)) = 126976 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_496.symm
  · constructor
    · change 531874659 < 2147483647 ∧ 2093948690 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (448 + 49) : Int)) = 1175552 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_497.symm
  · constructor
    · change 274337143 < 2147483647 ∧ 1881376116 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (448 + 50) : Int)) = 651264 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_498.symm
  · constructor
    · change 1734948438 < 2147483647 ∧ 924408729 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (448 + 51) : Int)) = 1699840 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_499.symm
  · constructor
    · change 875099799 < 2147483647 ∧ 1659345298 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (448 + 52) : Int)) = 389120 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_500.symm
  · constructor
    · change 1568619121 < 2147483647 ∧ 824042977 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (448 + 53) : Int)) = 1437696 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_501.symm
  · constructor
    · change 936298450 < 2147483647 ∧ 1105042578 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (448 + 54) : Int)) = 913408 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_502.symm
  · constructor
    · change 1577684276 < 2147483647 ∧ 2022021752 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (448 + 55) : Int)) = 1961984 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_503.symm
  · constructor
    · change 404074859 < 2147483647 ∧ 398369746 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (448 + 56) : Int)) = 258048 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_504.symm
  · constructor
    · change 931704942 < 2147483647 ∧ 1582955093 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (448 + 57) : Int)) = 1306624 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_505.symm
  · constructor
    · change 18011247 < 2147483647 ∧ 565274326 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (448 + 58) : Int)) = 782336 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_506.symm
  · constructor
    · change 931164423 < 2147483647 ∧ 2037669329 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (448 + 59) : Int)) = 1830912 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_507.symm
  · constructor
    · change 1309629376 < 2147483647 ∧ 2080668066 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (448 + 60) : Int)) = 520192 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_508.symm
  · constructor
    · change 1286492231 < 2147483647 ∧ 1508399759 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (448 + 61) : Int)) = 1568768 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_509.symm
  · constructor
    · change 1807661853 < 2147483647 ∧ 544066780 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (448 + 62) : Int)) = 1044480 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_510.symm
  · constructor
    · change 1942053500 < 2147483647 ∧ 1814876063 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (448 + 63) : Int)) = 2093056 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_511.symm

#print axioms geometry_B_448
#print axioms geometry_B_449
#print axioms geometry_B_450
#print axioms geometry_B_451
#print axioms geometry_B_452
#print axioms geometry_B_453
#print axioms geometry_B_454
#print axioms geometry_B_455
#print axioms geometry_B_456
#print axioms geometry_B_457
#print axioms geometry_B_458
#print axioms geometry_B_459
#print axioms geometry_B_460
#print axioms geometry_B_461
#print axioms geometry_B_462
#print axioms geometry_B_463
#print axioms geometry_B_464
#print axioms geometry_B_465
#print axioms geometry_B_466
#print axioms geometry_B_467
#print axioms geometry_B_468
#print axioms geometry_B_469
#print axioms geometry_B_470
#print axioms geometry_B_471
#print axioms geometry_B_472
#print axioms geometry_B_473
#print axioms geometry_B_474
#print axioms geometry_B_475
#print axioms geometry_B_476
#print axioms geometry_B_477
#print axioms geometry_B_478
#print axioms geometry_B_479
#print axioms geometry_B_480
#print axioms geometry_B_481
#print axioms geometry_B_482
#print axioms geometry_B_483
#print axioms geometry_B_484
#print axioms geometry_B_485
#print axioms geometry_B_486
#print axioms geometry_B_487
#print axioms geometry_B_488
#print axioms geometry_B_489
#print axioms geometry_B_490
#print axioms geometry_B_491
#print axioms geometry_B_492
#print axioms geometry_B_493
#print axioms geometry_B_494
#print axioms geometry_B_495
#print axioms geometry_B_496
#print axioms geometry_B_497
#print axioms geometry_B_498
#print axioms geometry_B_499
#print axioms geometry_B_500
#print axioms geometry_B_501
#print axioms geometry_B_502
#print axioms geometry_B_503
#print axioms geometry_B_504
#print axioms geometry_B_505
#print axioms geometry_B_506
#print axioms geometry_B_507
#print axioms geometry_B_508
#print axioms geometry_B_509
#print axioms geometry_B_510
#print axioms geometry_B_511
#print axioms geometryBBlock7_certificate
end AspisRefine
