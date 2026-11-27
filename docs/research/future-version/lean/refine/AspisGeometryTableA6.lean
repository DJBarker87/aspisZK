import AspisGeometryTableA5

namespace AspisRefine
open AspisCircleGroupOrder AspisV8R15.ExactTowerBase

open Aeneas Aeneas.Std AspisX1 AspisV5FriBitReverse

def geometryABlock6 : List (U32 × U32) := [
  (1421224217#u32,977701755#u32),
  (977701755#u32,726259430#u32),
  (1514835708#u32,825288080#u32),
  (825288080#u32,632647939#u32),
  (963110699#u32,493845922#u32),
  (493845922#u32,1184372948#u32),
  (845600471#u32,1262183431#u32),
  (1262183431#u32,1301883176#u32),
  (779436839#u32,223436892#u32),
  (223436892#u32,1368046808#u32),
  (1371651014#u32,244997852#u32),
  (244997852#u32,775832633#u32),
  (1368395169#u32,2122900869#u32),
  (2122900869#u32,779088478#u32),
  (2039730200#u32,1811033336#u32),
  (1811033336#u32,107753447#u32),
  (162657442#u32,1560528002#u32),
  (1560528002#u32,1984826205#u32),
  (1553098421#u32,1743803217#u32),
  (1743803217#u32,594385226#u32),
  (24486645#u32,110112918#u32),
  (110112918#u32,2122997002#u32),
  (1774553093#u32,1188070682#u32),
  (1188070682#u32,372930554#u32),
  (534092016#u32,1184883641#u32),
  (1184883641#u32,1613391631#u32),
  (1045751413#u32,627353290#u32),
  (627353290#u32,1101732234#u32),
  (903868214#u32,1028549284#u32),
  (1028549284#u32,1243615433#u32),
  (753759022#u32,1035405166#u32),
  (1035405166#u32,1393724625#u32),
  (1952803077#u32,464954162#u32),
  (464954162#u32,194680570#u32),
  (102502428#u32,487991121#u32),
  (487991121#u32,2044981219#u32),
  (286638124#u32,1789802823#u32),
  (1789802823#u32,1860845523#u32),
  (2092563395#u32,1015929240#u32),
  (1015929240#u32,54920252#u32),
  (324159263#u32,1533483219#u32),
  (1533483219#u32,1823324384#u32),
  (804875961#u32,1759135764#u32),
  (1759135764#u32,1342607686#u32),
  (706014569#u32,1757890570#u32),
  (1757890570#u32,1441469078#u32),
  (448402140#u32,760266418#u32),
  (760266418#u32,1699081507#u32),
  (375974868#u32,1233265083#u32),
  (1233265083#u32,1771508779#u32),
  (113762283#u32,452178713#u32),
  (452178713#u32,2033721364#u32),
  (931200852#u32,642566420#u32),
  (642566420#u32,1216282795#u32),
  (1681153485#u32,1692397259#u32),
  (1692397259#u32,466330162#u32),
  (285193818#u32,765163688#u32),
  (765163688#u32,1862289829#u32),
  (394346139#u32,1629953179#u32),
  (1629953179#u32,1753137508#u32),
  (1937755996#u32,1620967529#u32),
  (1620967529#u32,209727651#u32),
  (1742951453#u32,411462942#u32),
  (411462942#u32,404532194#u32)]

theorem geometry_A_384 : circleCM (g ^ (6292480 : Int)) = (⟨1421224217,977701755⟩ : CM31Exact) := by
  change circleCM (g ^ ((2098176 : Int) + 4194304)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_256 geometry_power_22
  decide

theorem geometry_A_385 : circleCM (g ^ (543163392 : Int)) = (⟨977701755,726259430⟩ : CM31Exact) := by
  change circleCM (g ^ ((6292480 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_384 geometry_power_29
  decide

theorem geometry_A_386 : circleCM (g ^ (274727936 : Int)) = (⟨1514835708,825288080⟩ : CM31Exact) := by
  change circleCM (g ^ ((6292480 : Int) + 268435456)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_384 geometry_power_28
  decide

theorem geometry_A_387 : circleCM (g ^ (811598848 : Int)) = (⟨825288080,632647939⟩ : CM31Exact) := by
  change circleCM (g ^ ((274727936 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_386 geometry_power_29
  decide

theorem geometry_A_388 : circleCM (g ^ (140510208 : Int)) = (⟨963110699,493845922⟩ : CM31Exact) := by
  change circleCM (g ^ ((6292480 : Int) + 134217728)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_384 geometry_power_27
  decide

theorem geometry_A_389 : circleCM (g ^ (677381120 : Int)) = (⟨493845922,1184372948⟩ : CM31Exact) := by
  change circleCM (g ^ ((140510208 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_388 geometry_power_29
  decide

theorem geometry_A_390 : circleCM (g ^ (408945664 : Int)) = (⟨845600471,1262183431⟩ : CM31Exact) := by
  change circleCM (g ^ ((140510208 : Int) + 268435456)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_388 geometry_power_28
  decide

theorem geometry_A_391 : circleCM (g ^ (945816576 : Int)) = (⟨1262183431,1301883176⟩ : CM31Exact) := by
  change circleCM (g ^ ((408945664 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_390 geometry_power_29
  decide

theorem geometry_A_392 : circleCM (g ^ (73401344 : Int)) = (⟨779436839,223436892⟩ : CM31Exact) := by
  change circleCM (g ^ ((6292480 : Int) + 67108864)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_384 geometry_power_26
  decide

theorem geometry_A_393 : circleCM (g ^ (610272256 : Int)) = (⟨223436892,1368046808⟩ : CM31Exact) := by
  change circleCM (g ^ ((73401344 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_392 geometry_power_29
  decide

theorem geometry_A_394 : circleCM (g ^ (341836800 : Int)) = (⟨1371651014,244997852⟩ : CM31Exact) := by
  change circleCM (g ^ ((73401344 : Int) + 268435456)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_392 geometry_power_28
  decide

theorem geometry_A_395 : circleCM (g ^ (878707712 : Int)) = (⟨244997852,775832633⟩ : CM31Exact) := by
  change circleCM (g ^ ((341836800 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_394 geometry_power_29
  decide

theorem geometry_A_396 : circleCM (g ^ (207619072 : Int)) = (⟨1368395169,2122900869⟩ : CM31Exact) := by
  change circleCM (g ^ ((73401344 : Int) + 134217728)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_392 geometry_power_27
  decide

theorem geometry_A_397 : circleCM (g ^ (744489984 : Int)) = (⟨2122900869,779088478⟩ : CM31Exact) := by
  change circleCM (g ^ ((207619072 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_396 geometry_power_29
  decide

theorem geometry_A_398 : circleCM (g ^ (476054528 : Int)) = (⟨2039730200,1811033336⟩ : CM31Exact) := by
  change circleCM (g ^ ((207619072 : Int) + 268435456)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_396 geometry_power_28
  decide

theorem geometry_A_399 : circleCM (g ^ (1012925440 : Int)) = (⟨1811033336,107753447⟩ : CM31Exact) := by
  change circleCM (g ^ ((476054528 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_398 geometry_power_29
  decide

theorem geometry_A_400 : circleCM (g ^ (39846912 : Int)) = (⟨162657442,1560528002⟩ : CM31Exact) := by
  change circleCM (g ^ ((6292480 : Int) + 33554432)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_384 geometry_power_25
  decide

theorem geometry_A_401 : circleCM (g ^ (576717824 : Int)) = (⟨1560528002,1984826205⟩ : CM31Exact) := by
  change circleCM (g ^ ((39846912 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_400 geometry_power_29
  decide

theorem geometry_A_402 : circleCM (g ^ (308282368 : Int)) = (⟨1553098421,1743803217⟩ : CM31Exact) := by
  change circleCM (g ^ ((39846912 : Int) + 268435456)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_400 geometry_power_28
  decide

theorem geometry_A_403 : circleCM (g ^ (845153280 : Int)) = (⟨1743803217,594385226⟩ : CM31Exact) := by
  change circleCM (g ^ ((308282368 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_402 geometry_power_29
  decide

theorem geometry_A_404 : circleCM (g ^ (174064640 : Int)) = (⟨24486645,110112918⟩ : CM31Exact) := by
  change circleCM (g ^ ((39846912 : Int) + 134217728)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_400 geometry_power_27
  decide

theorem geometry_A_405 : circleCM (g ^ (710935552 : Int)) = (⟨110112918,2122997002⟩ : CM31Exact) := by
  change circleCM (g ^ ((174064640 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_404 geometry_power_29
  decide

theorem geometry_A_406 : circleCM (g ^ (442500096 : Int)) = (⟨1774553093,1188070682⟩ : CM31Exact) := by
  change circleCM (g ^ ((174064640 : Int) + 268435456)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_404 geometry_power_28
  decide

theorem geometry_A_407 : circleCM (g ^ (979371008 : Int)) = (⟨1188070682,372930554⟩ : CM31Exact) := by
  change circleCM (g ^ ((442500096 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_406 geometry_power_29
  decide

theorem geometry_A_408 : circleCM (g ^ (106955776 : Int)) = (⟨534092016,1184883641⟩ : CM31Exact) := by
  change circleCM (g ^ ((39846912 : Int) + 67108864)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_400 geometry_power_26
  decide

theorem geometry_A_409 : circleCM (g ^ (643826688 : Int)) = (⟨1184883641,1613391631⟩ : CM31Exact) := by
  change circleCM (g ^ ((106955776 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_408 geometry_power_29
  decide

theorem geometry_A_410 : circleCM (g ^ (375391232 : Int)) = (⟨1045751413,627353290⟩ : CM31Exact) := by
  change circleCM (g ^ ((106955776 : Int) + 268435456)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_408 geometry_power_28
  decide

theorem geometry_A_411 : circleCM (g ^ (912262144 : Int)) = (⟨627353290,1101732234⟩ : CM31Exact) := by
  change circleCM (g ^ ((375391232 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_410 geometry_power_29
  decide

theorem geometry_A_412 : circleCM (g ^ (241173504 : Int)) = (⟨903868214,1028549284⟩ : CM31Exact) := by
  change circleCM (g ^ ((106955776 : Int) + 134217728)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_408 geometry_power_27
  decide

theorem geometry_A_413 : circleCM (g ^ (778044416 : Int)) = (⟨1028549284,1243615433⟩ : CM31Exact) := by
  change circleCM (g ^ ((241173504 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_412 geometry_power_29
  decide

theorem geometry_A_414 : circleCM (g ^ (509608960 : Int)) = (⟨753759022,1035405166⟩ : CM31Exact) := by
  change circleCM (g ^ ((241173504 : Int) + 268435456)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_412 geometry_power_28
  decide

theorem geometry_A_415 : circleCM (g ^ (1046479872 : Int)) = (⟨1035405166,1393724625⟩ : CM31Exact) := by
  change circleCM (g ^ ((509608960 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_414 geometry_power_29
  decide

theorem geometry_A_416 : circleCM (g ^ (23069696 : Int)) = (⟨1952803077,464954162⟩ : CM31Exact) := by
  change circleCM (g ^ ((6292480 : Int) + 16777216)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_384 geometry_power_24
  decide

theorem geometry_A_417 : circleCM (g ^ (559940608 : Int)) = (⟨464954162,194680570⟩ : CM31Exact) := by
  change circleCM (g ^ ((23069696 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_416 geometry_power_29
  decide

theorem geometry_A_418 : circleCM (g ^ (291505152 : Int)) = (⟨102502428,487991121⟩ : CM31Exact) := by
  change circleCM (g ^ ((23069696 : Int) + 268435456)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_416 geometry_power_28
  decide

theorem geometry_A_419 : circleCM (g ^ (828376064 : Int)) = (⟨487991121,2044981219⟩ : CM31Exact) := by
  change circleCM (g ^ ((291505152 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_418 geometry_power_29
  decide

theorem geometry_A_420 : circleCM (g ^ (157287424 : Int)) = (⟨286638124,1789802823⟩ : CM31Exact) := by
  change circleCM (g ^ ((23069696 : Int) + 134217728)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_416 geometry_power_27
  decide

theorem geometry_A_421 : circleCM (g ^ (694158336 : Int)) = (⟨1789802823,1860845523⟩ : CM31Exact) := by
  change circleCM (g ^ ((157287424 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_420 geometry_power_29
  decide

theorem geometry_A_422 : circleCM (g ^ (425722880 : Int)) = (⟨2092563395,1015929240⟩ : CM31Exact) := by
  change circleCM (g ^ ((157287424 : Int) + 268435456)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_420 geometry_power_28
  decide

theorem geometry_A_423 : circleCM (g ^ (962593792 : Int)) = (⟨1015929240,54920252⟩ : CM31Exact) := by
  change circleCM (g ^ ((425722880 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_422 geometry_power_29
  decide

theorem geometry_A_424 : circleCM (g ^ (90178560 : Int)) = (⟨324159263,1533483219⟩ : CM31Exact) := by
  change circleCM (g ^ ((23069696 : Int) + 67108864)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_416 geometry_power_26
  decide

theorem geometry_A_425 : circleCM (g ^ (627049472 : Int)) = (⟨1533483219,1823324384⟩ : CM31Exact) := by
  change circleCM (g ^ ((90178560 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_424 geometry_power_29
  decide

theorem geometry_A_426 : circleCM (g ^ (358614016 : Int)) = (⟨804875961,1759135764⟩ : CM31Exact) := by
  change circleCM (g ^ ((90178560 : Int) + 268435456)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_424 geometry_power_28
  decide

theorem geometry_A_427 : circleCM (g ^ (895484928 : Int)) = (⟨1759135764,1342607686⟩ : CM31Exact) := by
  change circleCM (g ^ ((358614016 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_426 geometry_power_29
  decide

theorem geometry_A_428 : circleCM (g ^ (224396288 : Int)) = (⟨706014569,1757890570⟩ : CM31Exact) := by
  change circleCM (g ^ ((90178560 : Int) + 134217728)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_424 geometry_power_27
  decide

theorem geometry_A_429 : circleCM (g ^ (761267200 : Int)) = (⟨1757890570,1441469078⟩ : CM31Exact) := by
  change circleCM (g ^ ((224396288 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_428 geometry_power_29
  decide

theorem geometry_A_430 : circleCM (g ^ (492831744 : Int)) = (⟨448402140,760266418⟩ : CM31Exact) := by
  change circleCM (g ^ ((224396288 : Int) + 268435456)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_428 geometry_power_28
  decide

theorem geometry_A_431 : circleCM (g ^ (1029702656 : Int)) = (⟨760266418,1699081507⟩ : CM31Exact) := by
  change circleCM (g ^ ((492831744 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_430 geometry_power_29
  decide

theorem geometry_A_432 : circleCM (g ^ (56624128 : Int)) = (⟨375974868,1233265083⟩ : CM31Exact) := by
  change circleCM (g ^ ((23069696 : Int) + 33554432)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_416 geometry_power_25
  decide

theorem geometry_A_433 : circleCM (g ^ (593495040 : Int)) = (⟨1233265083,1771508779⟩ : CM31Exact) := by
  change circleCM (g ^ ((56624128 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_432 geometry_power_29
  decide

theorem geometry_A_434 : circleCM (g ^ (325059584 : Int)) = (⟨113762283,452178713⟩ : CM31Exact) := by
  change circleCM (g ^ ((56624128 : Int) + 268435456)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_432 geometry_power_28
  decide

theorem geometry_A_435 : circleCM (g ^ (861930496 : Int)) = (⟨452178713,2033721364⟩ : CM31Exact) := by
  change circleCM (g ^ ((325059584 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_434 geometry_power_29
  decide

theorem geometry_A_436 : circleCM (g ^ (190841856 : Int)) = (⟨931200852,642566420⟩ : CM31Exact) := by
  change circleCM (g ^ ((56624128 : Int) + 134217728)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_432 geometry_power_27
  decide

theorem geometry_A_437 : circleCM (g ^ (727712768 : Int)) = (⟨642566420,1216282795⟩ : CM31Exact) := by
  change circleCM (g ^ ((190841856 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_436 geometry_power_29
  decide

theorem geometry_A_438 : circleCM (g ^ (459277312 : Int)) = (⟨1681153485,1692397259⟩ : CM31Exact) := by
  change circleCM (g ^ ((190841856 : Int) + 268435456)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_436 geometry_power_28
  decide

theorem geometry_A_439 : circleCM (g ^ (996148224 : Int)) = (⟨1692397259,466330162⟩ : CM31Exact) := by
  change circleCM (g ^ ((459277312 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_438 geometry_power_29
  decide

theorem geometry_A_440 : circleCM (g ^ (123732992 : Int)) = (⟨285193818,765163688⟩ : CM31Exact) := by
  change circleCM (g ^ ((56624128 : Int) + 67108864)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_432 geometry_power_26
  decide

theorem geometry_A_441 : circleCM (g ^ (660603904 : Int)) = (⟨765163688,1862289829⟩ : CM31Exact) := by
  change circleCM (g ^ ((123732992 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_440 geometry_power_29
  decide

theorem geometry_A_442 : circleCM (g ^ (392168448 : Int)) = (⟨394346139,1629953179⟩ : CM31Exact) := by
  change circleCM (g ^ ((123732992 : Int) + 268435456)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_440 geometry_power_28
  decide

theorem geometry_A_443 : circleCM (g ^ (929039360 : Int)) = (⟨1629953179,1753137508⟩ : CM31Exact) := by
  change circleCM (g ^ ((392168448 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_442 geometry_power_29
  decide

theorem geometry_A_444 : circleCM (g ^ (257950720 : Int)) = (⟨1937755996,1620967529⟩ : CM31Exact) := by
  change circleCM (g ^ ((123732992 : Int) + 134217728)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_440 geometry_power_27
  decide

theorem geometry_A_445 : circleCM (g ^ (794821632 : Int)) = (⟨1620967529,209727651⟩ : CM31Exact) := by
  change circleCM (g ^ ((257950720 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_444 geometry_power_29
  decide

theorem geometry_A_446 : circleCM (g ^ (526386176 : Int)) = (⟨1742951453,411462942⟩ : CM31Exact) := by
  change circleCM (g ^ ((257950720 : Int) + 268435456)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_444 geometry_power_28
  decide

theorem geometry_A_447 : circleCM (g ^ (1063257088 : Int)) = (⟨411462942,404532194⟩ : CM31Exact) := by
  change circleCM (g ^ ((526386176 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_446 geometry_power_29
  decide

theorem geometryABlock6_certificate (j : Fin 64) :
    CanonCM31 (geometryRawCM (geometryABlock6[j.val]' (by change j.val < 64; exact j.isLt))) ∧
    absCM31 (geometryRawCM (geometryABlock6[j.val]' (by change j.val < 64; exact j.isLt))) =
      circleCM (g ^ (1024 + 2097152 * (reverseBits 9 (384 + j.val) : Int))) := by
  rcases j with ⟨j,hj⟩
  interval_cases j
  all_goals simp only [geometryABlock6, List.getElem_cons_zero, List.getElem_cons_succ]
  · constructor
    · change 1421224217 < 2147483647 ∧ 977701755 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (384 + 0) : Int)) = 6292480 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_384.symm
  · constructor
    · change 977701755 < 2147483647 ∧ 726259430 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (384 + 1) : Int)) = 543163392 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_385.symm
  · constructor
    · change 1514835708 < 2147483647 ∧ 825288080 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (384 + 2) : Int)) = 274727936 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_386.symm
  · constructor
    · change 825288080 < 2147483647 ∧ 632647939 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (384 + 3) : Int)) = 811598848 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_387.symm
  · constructor
    · change 963110699 < 2147483647 ∧ 493845922 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (384 + 4) : Int)) = 140510208 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_388.symm
  · constructor
    · change 493845922 < 2147483647 ∧ 1184372948 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (384 + 5) : Int)) = 677381120 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_389.symm
  · constructor
    · change 845600471 < 2147483647 ∧ 1262183431 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (384 + 6) : Int)) = 408945664 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_390.symm
  · constructor
    · change 1262183431 < 2147483647 ∧ 1301883176 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (384 + 7) : Int)) = 945816576 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_391.symm
  · constructor
    · change 779436839 < 2147483647 ∧ 223436892 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (384 + 8) : Int)) = 73401344 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_392.symm
  · constructor
    · change 223436892 < 2147483647 ∧ 1368046808 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (384 + 9) : Int)) = 610272256 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_393.symm
  · constructor
    · change 1371651014 < 2147483647 ∧ 244997852 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (384 + 10) : Int)) = 341836800 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_394.symm
  · constructor
    · change 244997852 < 2147483647 ∧ 775832633 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (384 + 11) : Int)) = 878707712 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_395.symm
  · constructor
    · change 1368395169 < 2147483647 ∧ 2122900869 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (384 + 12) : Int)) = 207619072 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_396.symm
  · constructor
    · change 2122900869 < 2147483647 ∧ 779088478 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (384 + 13) : Int)) = 744489984 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_397.symm
  · constructor
    · change 2039730200 < 2147483647 ∧ 1811033336 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (384 + 14) : Int)) = 476054528 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_398.symm
  · constructor
    · change 1811033336 < 2147483647 ∧ 107753447 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (384 + 15) : Int)) = 1012925440 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_399.symm
  · constructor
    · change 162657442 < 2147483647 ∧ 1560528002 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (384 + 16) : Int)) = 39846912 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_400.symm
  · constructor
    · change 1560528002 < 2147483647 ∧ 1984826205 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (384 + 17) : Int)) = 576717824 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_401.symm
  · constructor
    · change 1553098421 < 2147483647 ∧ 1743803217 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (384 + 18) : Int)) = 308282368 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_402.symm
  · constructor
    · change 1743803217 < 2147483647 ∧ 594385226 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (384 + 19) : Int)) = 845153280 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_403.symm
  · constructor
    · change 24486645 < 2147483647 ∧ 110112918 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (384 + 20) : Int)) = 174064640 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_404.symm
  · constructor
    · change 110112918 < 2147483647 ∧ 2122997002 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (384 + 21) : Int)) = 710935552 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_405.symm
  · constructor
    · change 1774553093 < 2147483647 ∧ 1188070682 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (384 + 22) : Int)) = 442500096 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_406.symm
  · constructor
    · change 1188070682 < 2147483647 ∧ 372930554 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (384 + 23) : Int)) = 979371008 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_407.symm
  · constructor
    · change 534092016 < 2147483647 ∧ 1184883641 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (384 + 24) : Int)) = 106955776 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_408.symm
  · constructor
    · change 1184883641 < 2147483647 ∧ 1613391631 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (384 + 25) : Int)) = 643826688 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_409.symm
  · constructor
    · change 1045751413 < 2147483647 ∧ 627353290 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (384 + 26) : Int)) = 375391232 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_410.symm
  · constructor
    · change 627353290 < 2147483647 ∧ 1101732234 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (384 + 27) : Int)) = 912262144 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_411.symm
  · constructor
    · change 903868214 < 2147483647 ∧ 1028549284 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (384 + 28) : Int)) = 241173504 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_412.symm
  · constructor
    · change 1028549284 < 2147483647 ∧ 1243615433 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (384 + 29) : Int)) = 778044416 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_413.symm
  · constructor
    · change 753759022 < 2147483647 ∧ 1035405166 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (384 + 30) : Int)) = 509608960 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_414.symm
  · constructor
    · change 1035405166 < 2147483647 ∧ 1393724625 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (384 + 31) : Int)) = 1046479872 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_415.symm
  · constructor
    · change 1952803077 < 2147483647 ∧ 464954162 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (384 + 32) : Int)) = 23069696 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_416.symm
  · constructor
    · change 464954162 < 2147483647 ∧ 194680570 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (384 + 33) : Int)) = 559940608 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_417.symm
  · constructor
    · change 102502428 < 2147483647 ∧ 487991121 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (384 + 34) : Int)) = 291505152 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_418.symm
  · constructor
    · change 487991121 < 2147483647 ∧ 2044981219 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (384 + 35) : Int)) = 828376064 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_419.symm
  · constructor
    · change 286638124 < 2147483647 ∧ 1789802823 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (384 + 36) : Int)) = 157287424 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_420.symm
  · constructor
    · change 1789802823 < 2147483647 ∧ 1860845523 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (384 + 37) : Int)) = 694158336 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_421.symm
  · constructor
    · change 2092563395 < 2147483647 ∧ 1015929240 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (384 + 38) : Int)) = 425722880 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_422.symm
  · constructor
    · change 1015929240 < 2147483647 ∧ 54920252 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (384 + 39) : Int)) = 962593792 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_423.symm
  · constructor
    · change 324159263 < 2147483647 ∧ 1533483219 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (384 + 40) : Int)) = 90178560 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_424.symm
  · constructor
    · change 1533483219 < 2147483647 ∧ 1823324384 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (384 + 41) : Int)) = 627049472 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_425.symm
  · constructor
    · change 804875961 < 2147483647 ∧ 1759135764 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (384 + 42) : Int)) = 358614016 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_426.symm
  · constructor
    · change 1759135764 < 2147483647 ∧ 1342607686 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (384 + 43) : Int)) = 895484928 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_427.symm
  · constructor
    · change 706014569 < 2147483647 ∧ 1757890570 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (384 + 44) : Int)) = 224396288 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_428.symm
  · constructor
    · change 1757890570 < 2147483647 ∧ 1441469078 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (384 + 45) : Int)) = 761267200 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_429.symm
  · constructor
    · change 448402140 < 2147483647 ∧ 760266418 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (384 + 46) : Int)) = 492831744 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_430.symm
  · constructor
    · change 760266418 < 2147483647 ∧ 1699081507 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (384 + 47) : Int)) = 1029702656 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_431.symm
  · constructor
    · change 375974868 < 2147483647 ∧ 1233265083 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (384 + 48) : Int)) = 56624128 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_432.symm
  · constructor
    · change 1233265083 < 2147483647 ∧ 1771508779 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (384 + 49) : Int)) = 593495040 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_433.symm
  · constructor
    · change 113762283 < 2147483647 ∧ 452178713 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (384 + 50) : Int)) = 325059584 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_434.symm
  · constructor
    · change 452178713 < 2147483647 ∧ 2033721364 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (384 + 51) : Int)) = 861930496 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_435.symm
  · constructor
    · change 931200852 < 2147483647 ∧ 642566420 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (384 + 52) : Int)) = 190841856 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_436.symm
  · constructor
    · change 642566420 < 2147483647 ∧ 1216282795 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (384 + 53) : Int)) = 727712768 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_437.symm
  · constructor
    · change 1681153485 < 2147483647 ∧ 1692397259 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (384 + 54) : Int)) = 459277312 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_438.symm
  · constructor
    · change 1692397259 < 2147483647 ∧ 466330162 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (384 + 55) : Int)) = 996148224 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_439.symm
  · constructor
    · change 285193818 < 2147483647 ∧ 765163688 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (384 + 56) : Int)) = 123732992 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_440.symm
  · constructor
    · change 765163688 < 2147483647 ∧ 1862289829 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (384 + 57) : Int)) = 660603904 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_441.symm
  · constructor
    · change 394346139 < 2147483647 ∧ 1629953179 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (384 + 58) : Int)) = 392168448 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_442.symm
  · constructor
    · change 1629953179 < 2147483647 ∧ 1753137508 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (384 + 59) : Int)) = 929039360 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_443.symm
  · constructor
    · change 1937755996 < 2147483647 ∧ 1620967529 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (384 + 60) : Int)) = 257950720 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_444.symm
  · constructor
    · change 1620967529 < 2147483647 ∧ 209727651 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (384 + 61) : Int)) = 794821632 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_445.symm
  · constructor
    · change 1742951453 < 2147483647 ∧ 411462942 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (384 + 62) : Int)) = 526386176 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_446.symm
  · constructor
    · change 411462942 < 2147483647 ∧ 404532194 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (384 + 63) : Int)) = 1063257088 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_447.symm

#print axioms geometry_A_384
#print axioms geometry_A_385
#print axioms geometry_A_386
#print axioms geometry_A_387
#print axioms geometry_A_388
#print axioms geometry_A_389
#print axioms geometry_A_390
#print axioms geometry_A_391
#print axioms geometry_A_392
#print axioms geometry_A_393
#print axioms geometry_A_394
#print axioms geometry_A_395
#print axioms geometry_A_396
#print axioms geometry_A_397
#print axioms geometry_A_398
#print axioms geometry_A_399
#print axioms geometry_A_400
#print axioms geometry_A_401
#print axioms geometry_A_402
#print axioms geometry_A_403
#print axioms geometry_A_404
#print axioms geometry_A_405
#print axioms geometry_A_406
#print axioms geometry_A_407
#print axioms geometry_A_408
#print axioms geometry_A_409
#print axioms geometry_A_410
#print axioms geometry_A_411
#print axioms geometry_A_412
#print axioms geometry_A_413
#print axioms geometry_A_414
#print axioms geometry_A_415
#print axioms geometry_A_416
#print axioms geometry_A_417
#print axioms geometry_A_418
#print axioms geometry_A_419
#print axioms geometry_A_420
#print axioms geometry_A_421
#print axioms geometry_A_422
#print axioms geometry_A_423
#print axioms geometry_A_424
#print axioms geometry_A_425
#print axioms geometry_A_426
#print axioms geometry_A_427
#print axioms geometry_A_428
#print axioms geometry_A_429
#print axioms geometry_A_430
#print axioms geometry_A_431
#print axioms geometry_A_432
#print axioms geometry_A_433
#print axioms geometry_A_434
#print axioms geometry_A_435
#print axioms geometry_A_436
#print axioms geometry_A_437
#print axioms geometry_A_438
#print axioms geometry_A_439
#print axioms geometry_A_440
#print axioms geometry_A_441
#print axioms geometry_A_442
#print axioms geometry_A_443
#print axioms geometry_A_444
#print axioms geometry_A_445
#print axioms geometry_A_446
#print axioms geometry_A_447
#print axioms geometryABlock6_certificate
end AspisRefine
