import AspisGeometryTableB5

namespace AspisRefine
open AspisCircleGroupOrder AspisV8R15.ExactTowerBase

open Aeneas Aeneas.Std AspisX1 AspisV5FriBitReverse

def geometryBBlock6 : List (U32 × U32) := [
  (1475016787#u32,1876816901#u32),
  (1065576003#u32,1260155159#u32),
  (150344386#u32,103390841#u32),
  (1736259183#u32,993645757#u32),
  (458199028#u32,2319221#u32),
  (870734736#u32,2085864614#u32),
  (1388011311#u32,312501879#u32),
  (1669933146#u32,467772885#u32),
  (957870942#u32,905094216#u32),
  (1326380755#u32,140779095#u32),
  (1569000839#u32,48016228#u32),
  (139466273#u32,1803083243#u32),
  (1681738638#u32,1038838871#u32),
  (1677449438#u32,113082240#u32),
  (1490057922#u32,1016920220#u32),
  (1801577965#u32,1312472321#u32),
  (1214106985#u32,780900129#u32),
  (1907575337#u32,569832496#u32),
  (582949328#u32,603337063#u32),
  (2009192190#u32,566186921#u32),
  (236415000#u32,1220441885#u32),
  (1100966113#u32,642444966#u32),
  (2086832175#u32,647027993#u32),
  (442183737#u32,184219552#u32),
  (891287480#u32,1172290213#u32),
  (398898618#u32,2000607785#u32),
  (991079294#u32,1616314544#u32),
  (641638338#u32,1769768123#u32),
  (1085445012#u32,1626464664#u32),
  (1917457045#u32,820650395#u32),
  (1885905244#u32,1519283397#u32),
  (2098046315#u32,239316783#u32),
  (1984370174#u32,548484416#u32),
  (1760363481#u32,2129820178#u32),
  (1997990904#u32,355093967#u32),
  (1980954341#u32,561676940#u32),
  (207319829#u32,330698049#u32),
  (480315830#u32,137067372#u32),
  (1608197410#u32,953495473#u32),
  (1433755461#u32,316564196#u32),
  (591304555#u32,68989614#u32),
  (569540672#u32,885330917#u32),
  (865056590#u32,1396323689#u32),
  (237150930#u32,715611246#u32),
  (1167250594#u32,1854887903#u32),
  (112696124#u32,268389163#u32),
  (719959488#u32,88680757#u32),
  (498135791#u32,1918711876#u32),
  (854984042#u32,63484416#u32),
  (512573355#u32,559650698#u32),
  (450129036#u32,2130393939#u32),
  (934129539#u32,1082077994#u32),
  (787391422#u32,234435571#u32),
  (808165703#u32,1317710352#u32),
  (92769725#u32,1231653419#u32),
  (1699669774#u32,817702196#u32),
  (1696657789#u32,2121958423#u32),
  (181669902#u32,1993442275#u32),
  (1735177288#u32,1041858071#u32),
  (265914936#u32,748543764#u32),
  (2077839401#u32,709133143#u32),
  (479770865#u32,2027287932#u32),
  (1742529025#u32,278083478#u32),
  (1334313253#u32,1249554241#u32)]

theorem geometry_B_384 : circleCM (g ^ (12288 : Int)) = (⟨1475016787,1876816901⟩ : CM31Exact) := by
  change circleCM (g ^ ((4096 : Int) + 8192)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_256 geometry_power_13
  decide

theorem geometry_B_385 : circleCM (g ^ (1060864 : Int)) = (⟨1065576003,1260155159⟩ : CM31Exact) := by
  change circleCM (g ^ ((12288 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_384 geometry_power_20
  decide

theorem geometry_B_386 : circleCM (g ^ (536576 : Int)) = (⟨150344386,103390841⟩ : CM31Exact) := by
  change circleCM (g ^ ((12288 : Int) + 524288)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_384 geometry_power_19
  decide

theorem geometry_B_387 : circleCM (g ^ (1585152 : Int)) = (⟨1736259183,993645757⟩ : CM31Exact) := by
  change circleCM (g ^ ((536576 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_386 geometry_power_20
  decide

theorem geometry_B_388 : circleCM (g ^ (274432 : Int)) = (⟨458199028,2319221⟩ : CM31Exact) := by
  change circleCM (g ^ ((12288 : Int) + 262144)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_384 geometry_power_18
  decide

theorem geometry_B_389 : circleCM (g ^ (1323008 : Int)) = (⟨870734736,2085864614⟩ : CM31Exact) := by
  change circleCM (g ^ ((274432 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_388 geometry_power_20
  decide

theorem geometry_B_390 : circleCM (g ^ (798720 : Int)) = (⟨1388011311,312501879⟩ : CM31Exact) := by
  change circleCM (g ^ ((274432 : Int) + 524288)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_388 geometry_power_19
  decide

theorem geometry_B_391 : circleCM (g ^ (1847296 : Int)) = (⟨1669933146,467772885⟩ : CM31Exact) := by
  change circleCM (g ^ ((798720 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_390 geometry_power_20
  decide

theorem geometry_B_392 : circleCM (g ^ (143360 : Int)) = (⟨957870942,905094216⟩ : CM31Exact) := by
  change circleCM (g ^ ((12288 : Int) + 131072)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_384 geometry_power_17
  decide

theorem geometry_B_393 : circleCM (g ^ (1191936 : Int)) = (⟨1326380755,140779095⟩ : CM31Exact) := by
  change circleCM (g ^ ((143360 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_392 geometry_power_20
  decide

theorem geometry_B_394 : circleCM (g ^ (667648 : Int)) = (⟨1569000839,48016228⟩ : CM31Exact) := by
  change circleCM (g ^ ((143360 : Int) + 524288)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_392 geometry_power_19
  decide

theorem geometry_B_395 : circleCM (g ^ (1716224 : Int)) = (⟨139466273,1803083243⟩ : CM31Exact) := by
  change circleCM (g ^ ((667648 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_394 geometry_power_20
  decide

theorem geometry_B_396 : circleCM (g ^ (405504 : Int)) = (⟨1681738638,1038838871⟩ : CM31Exact) := by
  change circleCM (g ^ ((143360 : Int) + 262144)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_392 geometry_power_18
  decide

theorem geometry_B_397 : circleCM (g ^ (1454080 : Int)) = (⟨1677449438,113082240⟩ : CM31Exact) := by
  change circleCM (g ^ ((405504 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_396 geometry_power_20
  decide

theorem geometry_B_398 : circleCM (g ^ (929792 : Int)) = (⟨1490057922,1016920220⟩ : CM31Exact) := by
  change circleCM (g ^ ((405504 : Int) + 524288)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_396 geometry_power_19
  decide

theorem geometry_B_399 : circleCM (g ^ (1978368 : Int)) = (⟨1801577965,1312472321⟩ : CM31Exact) := by
  change circleCM (g ^ ((929792 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_398 geometry_power_20
  decide

theorem geometry_B_400 : circleCM (g ^ (77824 : Int)) = (⟨1214106985,780900129⟩ : CM31Exact) := by
  change circleCM (g ^ ((12288 : Int) + 65536)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_384 geometry_power_16
  decide

theorem geometry_B_401 : circleCM (g ^ (1126400 : Int)) = (⟨1907575337,569832496⟩ : CM31Exact) := by
  change circleCM (g ^ ((77824 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_400 geometry_power_20
  decide

theorem geometry_B_402 : circleCM (g ^ (602112 : Int)) = (⟨582949328,603337063⟩ : CM31Exact) := by
  change circleCM (g ^ ((77824 : Int) + 524288)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_400 geometry_power_19
  decide

theorem geometry_B_403 : circleCM (g ^ (1650688 : Int)) = (⟨2009192190,566186921⟩ : CM31Exact) := by
  change circleCM (g ^ ((602112 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_402 geometry_power_20
  decide

theorem geometry_B_404 : circleCM (g ^ (339968 : Int)) = (⟨236415000,1220441885⟩ : CM31Exact) := by
  change circleCM (g ^ ((77824 : Int) + 262144)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_400 geometry_power_18
  decide

theorem geometry_B_405 : circleCM (g ^ (1388544 : Int)) = (⟨1100966113,642444966⟩ : CM31Exact) := by
  change circleCM (g ^ ((339968 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_404 geometry_power_20
  decide

theorem geometry_B_406 : circleCM (g ^ (864256 : Int)) = (⟨2086832175,647027993⟩ : CM31Exact) := by
  change circleCM (g ^ ((339968 : Int) + 524288)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_404 geometry_power_19
  decide

theorem geometry_B_407 : circleCM (g ^ (1912832 : Int)) = (⟨442183737,184219552⟩ : CM31Exact) := by
  change circleCM (g ^ ((864256 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_406 geometry_power_20
  decide

theorem geometry_B_408 : circleCM (g ^ (208896 : Int)) = (⟨891287480,1172290213⟩ : CM31Exact) := by
  change circleCM (g ^ ((77824 : Int) + 131072)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_400 geometry_power_17
  decide

theorem geometry_B_409 : circleCM (g ^ (1257472 : Int)) = (⟨398898618,2000607785⟩ : CM31Exact) := by
  change circleCM (g ^ ((208896 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_408 geometry_power_20
  decide

theorem geometry_B_410 : circleCM (g ^ (733184 : Int)) = (⟨991079294,1616314544⟩ : CM31Exact) := by
  change circleCM (g ^ ((208896 : Int) + 524288)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_408 geometry_power_19
  decide

theorem geometry_B_411 : circleCM (g ^ (1781760 : Int)) = (⟨641638338,1769768123⟩ : CM31Exact) := by
  change circleCM (g ^ ((733184 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_410 geometry_power_20
  decide

theorem geometry_B_412 : circleCM (g ^ (471040 : Int)) = (⟨1085445012,1626464664⟩ : CM31Exact) := by
  change circleCM (g ^ ((208896 : Int) + 262144)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_408 geometry_power_18
  decide

theorem geometry_B_413 : circleCM (g ^ (1519616 : Int)) = (⟨1917457045,820650395⟩ : CM31Exact) := by
  change circleCM (g ^ ((471040 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_412 geometry_power_20
  decide

theorem geometry_B_414 : circleCM (g ^ (995328 : Int)) = (⟨1885905244,1519283397⟩ : CM31Exact) := by
  change circleCM (g ^ ((471040 : Int) + 524288)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_412 geometry_power_19
  decide

theorem geometry_B_415 : circleCM (g ^ (2043904 : Int)) = (⟨2098046315,239316783⟩ : CM31Exact) := by
  change circleCM (g ^ ((995328 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_414 geometry_power_20
  decide

theorem geometry_B_416 : circleCM (g ^ (45056 : Int)) = (⟨1984370174,548484416⟩ : CM31Exact) := by
  change circleCM (g ^ ((12288 : Int) + 32768)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_384 geometry_power_15
  decide

theorem geometry_B_417 : circleCM (g ^ (1093632 : Int)) = (⟨1760363481,2129820178⟩ : CM31Exact) := by
  change circleCM (g ^ ((45056 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_416 geometry_power_20
  decide

theorem geometry_B_418 : circleCM (g ^ (569344 : Int)) = (⟨1997990904,355093967⟩ : CM31Exact) := by
  change circleCM (g ^ ((45056 : Int) + 524288)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_416 geometry_power_19
  decide

theorem geometry_B_419 : circleCM (g ^ (1617920 : Int)) = (⟨1980954341,561676940⟩ : CM31Exact) := by
  change circleCM (g ^ ((569344 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_418 geometry_power_20
  decide

theorem geometry_B_420 : circleCM (g ^ (307200 : Int)) = (⟨207319829,330698049⟩ : CM31Exact) := by
  change circleCM (g ^ ((45056 : Int) + 262144)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_416 geometry_power_18
  decide

theorem geometry_B_421 : circleCM (g ^ (1355776 : Int)) = (⟨480315830,137067372⟩ : CM31Exact) := by
  change circleCM (g ^ ((307200 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_420 geometry_power_20
  decide

theorem geometry_B_422 : circleCM (g ^ (831488 : Int)) = (⟨1608197410,953495473⟩ : CM31Exact) := by
  change circleCM (g ^ ((307200 : Int) + 524288)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_420 geometry_power_19
  decide

theorem geometry_B_423 : circleCM (g ^ (1880064 : Int)) = (⟨1433755461,316564196⟩ : CM31Exact) := by
  change circleCM (g ^ ((831488 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_422 geometry_power_20
  decide

theorem geometry_B_424 : circleCM (g ^ (176128 : Int)) = (⟨591304555,68989614⟩ : CM31Exact) := by
  change circleCM (g ^ ((45056 : Int) + 131072)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_416 geometry_power_17
  decide

theorem geometry_B_425 : circleCM (g ^ (1224704 : Int)) = (⟨569540672,885330917⟩ : CM31Exact) := by
  change circleCM (g ^ ((176128 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_424 geometry_power_20
  decide

theorem geometry_B_426 : circleCM (g ^ (700416 : Int)) = (⟨865056590,1396323689⟩ : CM31Exact) := by
  change circleCM (g ^ ((176128 : Int) + 524288)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_424 geometry_power_19
  decide

theorem geometry_B_427 : circleCM (g ^ (1748992 : Int)) = (⟨237150930,715611246⟩ : CM31Exact) := by
  change circleCM (g ^ ((700416 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_426 geometry_power_20
  decide

theorem geometry_B_428 : circleCM (g ^ (438272 : Int)) = (⟨1167250594,1854887903⟩ : CM31Exact) := by
  change circleCM (g ^ ((176128 : Int) + 262144)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_424 geometry_power_18
  decide

theorem geometry_B_429 : circleCM (g ^ (1486848 : Int)) = (⟨112696124,268389163⟩ : CM31Exact) := by
  change circleCM (g ^ ((438272 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_428 geometry_power_20
  decide

theorem geometry_B_430 : circleCM (g ^ (962560 : Int)) = (⟨719959488,88680757⟩ : CM31Exact) := by
  change circleCM (g ^ ((438272 : Int) + 524288)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_428 geometry_power_19
  decide

theorem geometry_B_431 : circleCM (g ^ (2011136 : Int)) = (⟨498135791,1918711876⟩ : CM31Exact) := by
  change circleCM (g ^ ((962560 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_430 geometry_power_20
  decide

theorem geometry_B_432 : circleCM (g ^ (110592 : Int)) = (⟨854984042,63484416⟩ : CM31Exact) := by
  change circleCM (g ^ ((45056 : Int) + 65536)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_416 geometry_power_16
  decide

theorem geometry_B_433 : circleCM (g ^ (1159168 : Int)) = (⟨512573355,559650698⟩ : CM31Exact) := by
  change circleCM (g ^ ((110592 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_432 geometry_power_20
  decide

theorem geometry_B_434 : circleCM (g ^ (634880 : Int)) = (⟨450129036,2130393939⟩ : CM31Exact) := by
  change circleCM (g ^ ((110592 : Int) + 524288)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_432 geometry_power_19
  decide

theorem geometry_B_435 : circleCM (g ^ (1683456 : Int)) = (⟨934129539,1082077994⟩ : CM31Exact) := by
  change circleCM (g ^ ((634880 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_434 geometry_power_20
  decide

theorem geometry_B_436 : circleCM (g ^ (372736 : Int)) = (⟨787391422,234435571⟩ : CM31Exact) := by
  change circleCM (g ^ ((110592 : Int) + 262144)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_432 geometry_power_18
  decide

theorem geometry_B_437 : circleCM (g ^ (1421312 : Int)) = (⟨808165703,1317710352⟩ : CM31Exact) := by
  change circleCM (g ^ ((372736 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_436 geometry_power_20
  decide

theorem geometry_B_438 : circleCM (g ^ (897024 : Int)) = (⟨92769725,1231653419⟩ : CM31Exact) := by
  change circleCM (g ^ ((372736 : Int) + 524288)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_436 geometry_power_19
  decide

theorem geometry_B_439 : circleCM (g ^ (1945600 : Int)) = (⟨1699669774,817702196⟩ : CM31Exact) := by
  change circleCM (g ^ ((897024 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_438 geometry_power_20
  decide

theorem geometry_B_440 : circleCM (g ^ (241664 : Int)) = (⟨1696657789,2121958423⟩ : CM31Exact) := by
  change circleCM (g ^ ((110592 : Int) + 131072)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_432 geometry_power_17
  decide

theorem geometry_B_441 : circleCM (g ^ (1290240 : Int)) = (⟨181669902,1993442275⟩ : CM31Exact) := by
  change circleCM (g ^ ((241664 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_440 geometry_power_20
  decide

theorem geometry_B_442 : circleCM (g ^ (765952 : Int)) = (⟨1735177288,1041858071⟩ : CM31Exact) := by
  change circleCM (g ^ ((241664 : Int) + 524288)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_440 geometry_power_19
  decide

theorem geometry_B_443 : circleCM (g ^ (1814528 : Int)) = (⟨265914936,748543764⟩ : CM31Exact) := by
  change circleCM (g ^ ((765952 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_442 geometry_power_20
  decide

theorem geometry_B_444 : circleCM (g ^ (503808 : Int)) = (⟨2077839401,709133143⟩ : CM31Exact) := by
  change circleCM (g ^ ((241664 : Int) + 262144)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_440 geometry_power_18
  decide

theorem geometry_B_445 : circleCM (g ^ (1552384 : Int)) = (⟨479770865,2027287932⟩ : CM31Exact) := by
  change circleCM (g ^ ((503808 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_444 geometry_power_20
  decide

theorem geometry_B_446 : circleCM (g ^ (1028096 : Int)) = (⟨1742529025,278083478⟩ : CM31Exact) := by
  change circleCM (g ^ ((503808 : Int) + 524288)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_444 geometry_power_19
  decide

theorem geometry_B_447 : circleCM (g ^ (2076672 : Int)) = (⟨1334313253,1249554241⟩ : CM31Exact) := by
  change circleCM (g ^ ((1028096 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_446 geometry_power_20
  decide

theorem geometryBBlock6_certificate (j : Fin 64) :
    CanonCM31 (geometryRawCM (geometryBBlock6[j.val]' (by change j.val < 64; exact j.isLt))) ∧
    absCM31 (geometryRawCM (geometryBBlock6[j.val]' (by change j.val < 64; exact j.isLt))) =
      circleCM (g ^ (0 + 4096 * (reverseBits 9 (384 + j.val) : Int))) := by
  rcases j with ⟨j,hj⟩
  interval_cases j
  all_goals simp only [geometryBBlock6, List.getElem_cons_zero, List.getElem_cons_succ]
  · constructor
    · change 1475016787 < 2147483647 ∧ 1876816901 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (384 + 0) : Int)) = 12288 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_384.symm
  · constructor
    · change 1065576003 < 2147483647 ∧ 1260155159 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (384 + 1) : Int)) = 1060864 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_385.symm
  · constructor
    · change 150344386 < 2147483647 ∧ 103390841 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (384 + 2) : Int)) = 536576 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_386.symm
  · constructor
    · change 1736259183 < 2147483647 ∧ 993645757 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (384 + 3) : Int)) = 1585152 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_387.symm
  · constructor
    · change 458199028 < 2147483647 ∧ 2319221 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (384 + 4) : Int)) = 274432 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_388.symm
  · constructor
    · change 870734736 < 2147483647 ∧ 2085864614 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (384 + 5) : Int)) = 1323008 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_389.symm
  · constructor
    · change 1388011311 < 2147483647 ∧ 312501879 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (384 + 6) : Int)) = 798720 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_390.symm
  · constructor
    · change 1669933146 < 2147483647 ∧ 467772885 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (384 + 7) : Int)) = 1847296 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_391.symm
  · constructor
    · change 957870942 < 2147483647 ∧ 905094216 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (384 + 8) : Int)) = 143360 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_392.symm
  · constructor
    · change 1326380755 < 2147483647 ∧ 140779095 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (384 + 9) : Int)) = 1191936 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_393.symm
  · constructor
    · change 1569000839 < 2147483647 ∧ 48016228 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (384 + 10) : Int)) = 667648 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_394.symm
  · constructor
    · change 139466273 < 2147483647 ∧ 1803083243 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (384 + 11) : Int)) = 1716224 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_395.symm
  · constructor
    · change 1681738638 < 2147483647 ∧ 1038838871 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (384 + 12) : Int)) = 405504 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_396.symm
  · constructor
    · change 1677449438 < 2147483647 ∧ 113082240 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (384 + 13) : Int)) = 1454080 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_397.symm
  · constructor
    · change 1490057922 < 2147483647 ∧ 1016920220 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (384 + 14) : Int)) = 929792 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_398.symm
  · constructor
    · change 1801577965 < 2147483647 ∧ 1312472321 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (384 + 15) : Int)) = 1978368 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_399.symm
  · constructor
    · change 1214106985 < 2147483647 ∧ 780900129 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (384 + 16) : Int)) = 77824 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_400.symm
  · constructor
    · change 1907575337 < 2147483647 ∧ 569832496 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (384 + 17) : Int)) = 1126400 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_401.symm
  · constructor
    · change 582949328 < 2147483647 ∧ 603337063 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (384 + 18) : Int)) = 602112 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_402.symm
  · constructor
    · change 2009192190 < 2147483647 ∧ 566186921 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (384 + 19) : Int)) = 1650688 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_403.symm
  · constructor
    · change 236415000 < 2147483647 ∧ 1220441885 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (384 + 20) : Int)) = 339968 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_404.symm
  · constructor
    · change 1100966113 < 2147483647 ∧ 642444966 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (384 + 21) : Int)) = 1388544 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_405.symm
  · constructor
    · change 2086832175 < 2147483647 ∧ 647027993 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (384 + 22) : Int)) = 864256 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_406.symm
  · constructor
    · change 442183737 < 2147483647 ∧ 184219552 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (384 + 23) : Int)) = 1912832 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_407.symm
  · constructor
    · change 891287480 < 2147483647 ∧ 1172290213 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (384 + 24) : Int)) = 208896 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_408.symm
  · constructor
    · change 398898618 < 2147483647 ∧ 2000607785 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (384 + 25) : Int)) = 1257472 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_409.symm
  · constructor
    · change 991079294 < 2147483647 ∧ 1616314544 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (384 + 26) : Int)) = 733184 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_410.symm
  · constructor
    · change 641638338 < 2147483647 ∧ 1769768123 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (384 + 27) : Int)) = 1781760 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_411.symm
  · constructor
    · change 1085445012 < 2147483647 ∧ 1626464664 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (384 + 28) : Int)) = 471040 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_412.symm
  · constructor
    · change 1917457045 < 2147483647 ∧ 820650395 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (384 + 29) : Int)) = 1519616 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_413.symm
  · constructor
    · change 1885905244 < 2147483647 ∧ 1519283397 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (384 + 30) : Int)) = 995328 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_414.symm
  · constructor
    · change 2098046315 < 2147483647 ∧ 239316783 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (384 + 31) : Int)) = 2043904 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_415.symm
  · constructor
    · change 1984370174 < 2147483647 ∧ 548484416 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (384 + 32) : Int)) = 45056 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_416.symm
  · constructor
    · change 1760363481 < 2147483647 ∧ 2129820178 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (384 + 33) : Int)) = 1093632 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_417.symm
  · constructor
    · change 1997990904 < 2147483647 ∧ 355093967 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (384 + 34) : Int)) = 569344 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_418.symm
  · constructor
    · change 1980954341 < 2147483647 ∧ 561676940 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (384 + 35) : Int)) = 1617920 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_419.symm
  · constructor
    · change 207319829 < 2147483647 ∧ 330698049 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (384 + 36) : Int)) = 307200 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_420.symm
  · constructor
    · change 480315830 < 2147483647 ∧ 137067372 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (384 + 37) : Int)) = 1355776 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_421.symm
  · constructor
    · change 1608197410 < 2147483647 ∧ 953495473 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (384 + 38) : Int)) = 831488 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_422.symm
  · constructor
    · change 1433755461 < 2147483647 ∧ 316564196 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (384 + 39) : Int)) = 1880064 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_423.symm
  · constructor
    · change 591304555 < 2147483647 ∧ 68989614 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (384 + 40) : Int)) = 176128 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_424.symm
  · constructor
    · change 569540672 < 2147483647 ∧ 885330917 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (384 + 41) : Int)) = 1224704 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_425.symm
  · constructor
    · change 865056590 < 2147483647 ∧ 1396323689 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (384 + 42) : Int)) = 700416 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_426.symm
  · constructor
    · change 237150930 < 2147483647 ∧ 715611246 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (384 + 43) : Int)) = 1748992 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_427.symm
  · constructor
    · change 1167250594 < 2147483647 ∧ 1854887903 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (384 + 44) : Int)) = 438272 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_428.symm
  · constructor
    · change 112696124 < 2147483647 ∧ 268389163 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (384 + 45) : Int)) = 1486848 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_429.symm
  · constructor
    · change 719959488 < 2147483647 ∧ 88680757 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (384 + 46) : Int)) = 962560 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_430.symm
  · constructor
    · change 498135791 < 2147483647 ∧ 1918711876 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (384 + 47) : Int)) = 2011136 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_431.symm
  · constructor
    · change 854984042 < 2147483647 ∧ 63484416 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (384 + 48) : Int)) = 110592 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_432.symm
  · constructor
    · change 512573355 < 2147483647 ∧ 559650698 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (384 + 49) : Int)) = 1159168 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_433.symm
  · constructor
    · change 450129036 < 2147483647 ∧ 2130393939 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (384 + 50) : Int)) = 634880 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_434.symm
  · constructor
    · change 934129539 < 2147483647 ∧ 1082077994 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (384 + 51) : Int)) = 1683456 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_435.symm
  · constructor
    · change 787391422 < 2147483647 ∧ 234435571 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (384 + 52) : Int)) = 372736 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_436.symm
  · constructor
    · change 808165703 < 2147483647 ∧ 1317710352 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (384 + 53) : Int)) = 1421312 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_437.symm
  · constructor
    · change 92769725 < 2147483647 ∧ 1231653419 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (384 + 54) : Int)) = 897024 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_438.symm
  · constructor
    · change 1699669774 < 2147483647 ∧ 817702196 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (384 + 55) : Int)) = 1945600 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_439.symm
  · constructor
    · change 1696657789 < 2147483647 ∧ 2121958423 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (384 + 56) : Int)) = 241664 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_440.symm
  · constructor
    · change 181669902 < 2147483647 ∧ 1993442275 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (384 + 57) : Int)) = 1290240 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_441.symm
  · constructor
    · change 1735177288 < 2147483647 ∧ 1041858071 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (384 + 58) : Int)) = 765952 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_442.symm
  · constructor
    · change 265914936 < 2147483647 ∧ 748543764 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (384 + 59) : Int)) = 1814528 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_443.symm
  · constructor
    · change 2077839401 < 2147483647 ∧ 709133143 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (384 + 60) : Int)) = 503808 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_444.symm
  · constructor
    · change 479770865 < 2147483647 ∧ 2027287932 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (384 + 61) : Int)) = 1552384 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_445.symm
  · constructor
    · change 1742529025 < 2147483647 ∧ 278083478 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (384 + 62) : Int)) = 1028096 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_446.symm
  · constructor
    · change 1334313253 < 2147483647 ∧ 1249554241 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (384 + 63) : Int)) = 2076672 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_447.symm

#print axioms geometry_B_384
#print axioms geometry_B_385
#print axioms geometry_B_386
#print axioms geometry_B_387
#print axioms geometry_B_388
#print axioms geometry_B_389
#print axioms geometry_B_390
#print axioms geometry_B_391
#print axioms geometry_B_392
#print axioms geometry_B_393
#print axioms geometry_B_394
#print axioms geometry_B_395
#print axioms geometry_B_396
#print axioms geometry_B_397
#print axioms geometry_B_398
#print axioms geometry_B_399
#print axioms geometry_B_400
#print axioms geometry_B_401
#print axioms geometry_B_402
#print axioms geometry_B_403
#print axioms geometry_B_404
#print axioms geometry_B_405
#print axioms geometry_B_406
#print axioms geometry_B_407
#print axioms geometry_B_408
#print axioms geometry_B_409
#print axioms geometry_B_410
#print axioms geometry_B_411
#print axioms geometry_B_412
#print axioms geometry_B_413
#print axioms geometry_B_414
#print axioms geometry_B_415
#print axioms geometry_B_416
#print axioms geometry_B_417
#print axioms geometry_B_418
#print axioms geometry_B_419
#print axioms geometry_B_420
#print axioms geometry_B_421
#print axioms geometry_B_422
#print axioms geometry_B_423
#print axioms geometry_B_424
#print axioms geometry_B_425
#print axioms geometry_B_426
#print axioms geometry_B_427
#print axioms geometry_B_428
#print axioms geometry_B_429
#print axioms geometry_B_430
#print axioms geometry_B_431
#print axioms geometry_B_432
#print axioms geometry_B_433
#print axioms geometry_B_434
#print axioms geometry_B_435
#print axioms geometry_B_436
#print axioms geometry_B_437
#print axioms geometry_B_438
#print axioms geometry_B_439
#print axioms geometry_B_440
#print axioms geometry_B_441
#print axioms geometry_B_442
#print axioms geometry_B_443
#print axioms geometry_B_444
#print axioms geometry_B_445
#print axioms geometry_B_446
#print axioms geometry_B_447
#print axioms geometryBBlock6_certificate
end AspisRefine
