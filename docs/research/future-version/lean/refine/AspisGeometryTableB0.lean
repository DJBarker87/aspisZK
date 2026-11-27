import AspisGeometryTableShape

namespace AspisRefine
open AspisCircleGroupOrder AspisV8R15.ExactTowerBase

open Aeneas Aeneas.Std AspisX1 AspisV5FriBitReverse

def geometryBBlock0 : List (U32 × U32) := [
  (1#u32,0#u32),
  (996212859#u32,1140996376#u32),
  (2015554631#u32,1088093947#u32),
  (816867225#u32,1001272228#u32),
  (1420207432#u32,2023238517#u32),
  (816861480#u32,962195439#u32),
  (1720479643#u32,177413607#u32),
  (451378731#u32,1322552846#u32),
  (1330239767#u32,1446369578#u32),
  (829529542#u32,1666749290#u32),
  (1801405099#u32,774845311#u32),
  (1643336673#u32,2137148295#u32),
  (113986326#u32,1659849761#u32),
  (754227675#u32,49211602#u32),
  (1719877370#u32,1305056920#u32),
  (124061924#u32,222841901#u32),
  (1543902459#u32,1632329423#u32),
  (1497033183#u32,266384758#u32),
  (238192698#u32,21195821#u32),
  (1718190259#u32,219728259#u32),
  (837291277#u32,535367851#u32),
  (28838794#u32,517661087#u32),
  (1008640538#u32,1400738499#u32),
  (18889267#u32,303036586#u32),
  (1338697498#u32,1881711368#u32),
  (1486319117#u32,1051308334#u32),
  (57413392#u32,1672717428#u32),
  (1698380290#u32,1660014787#u32),
  (1128628559#u32,487113817#u32),
  (1021297342#u32,1410478134#u32),
  (36983955#u32,1951442989#u32),
  (498386322#u32,1121034294#u32),
  (1389168750#u32,838891026#u32),
  (1636834739#u32,1597012617#u32),
  (1454515876#u32,223346768#u32),
  (1756352277#u32,1351837341#u32),
  (240698073#u32,476721530#u32),
  (427864406#u32,1584676261#u32),
  (185070104#u32,2052638160#u32),
  (1275605666#u32,2095784385#u32),
  (296310565#u32,109983397#u32),
  (72206514#u32,1289188236#u32),
  (709836333#u32,1607887694#u32),
  (1513780754#u32,2116268837#u32),
  (472230981#u32,1127178204#u32),
  (337258740#u32,799789868#u32),
  (954563443#u32,1672118401#u32),
  (1873486026#u32,204075296#u32),
  (13191618#u32,303576968#u32),
  (1514546700#u32,482975034#u32),
  (1820378488#u32,1427649814#u32),
  (20135698#u32,907128133#u32),
  (1363572456#u32,1209117074#u32),
  (1184836041#u32,810606909#u32),
  (483972604#u32,51373831#u32),
  (309323555#u32,1207665785#u32),
  (1577483195#u32,846841358#u32),
  (472215603#u32,885906123#u32),
  (1804344690#u32,999799715#u32),
  (175617284#u32,1795732353#u32),
  (389608651#u32,1555639321#u32),
  (594200728#u32,1849269846#u32),
  (329547558#u32,1589038929#u32),
  (2118815938#u32,2129511119#u32)]

theorem geometry_B_0 : circleCM (g ^ (0 : Int)) = (⟨1,0⟩ : CM31Exact) := by
  rw [zpow_zero]
  rfl

theorem geometry_B_1 : circleCM (g ^ (1048576 : Int)) = (⟨996212859,1140996376⟩ : CM31Exact) := by
  change circleCM (g ^ ((0 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_0 geometry_power_20
  decide

theorem geometry_B_2 : circleCM (g ^ (524288 : Int)) = (⟨2015554631,1088093947⟩ : CM31Exact) := by
  change circleCM (g ^ ((0 : Int) + 524288)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_0 geometry_power_19
  decide

theorem geometry_B_3 : circleCM (g ^ (1572864 : Int)) = (⟨816867225,1001272228⟩ : CM31Exact) := by
  change circleCM (g ^ ((524288 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_2 geometry_power_20
  decide

theorem geometry_B_4 : circleCM (g ^ (262144 : Int)) = (⟨1420207432,2023238517⟩ : CM31Exact) := by
  change circleCM (g ^ ((0 : Int) + 262144)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_0 geometry_power_18
  decide

theorem geometry_B_5 : circleCM (g ^ (1310720 : Int)) = (⟨816861480,962195439⟩ : CM31Exact) := by
  change circleCM (g ^ ((262144 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_4 geometry_power_20
  decide

theorem geometry_B_6 : circleCM (g ^ (786432 : Int)) = (⟨1720479643,177413607⟩ : CM31Exact) := by
  change circleCM (g ^ ((262144 : Int) + 524288)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_4 geometry_power_19
  decide

theorem geometry_B_7 : circleCM (g ^ (1835008 : Int)) = (⟨451378731,1322552846⟩ : CM31Exact) := by
  change circleCM (g ^ ((786432 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_6 geometry_power_20
  decide

theorem geometry_B_8 : circleCM (g ^ (131072 : Int)) = (⟨1330239767,1446369578⟩ : CM31Exact) := by
  change circleCM (g ^ ((0 : Int) + 131072)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_0 geometry_power_17
  decide

theorem geometry_B_9 : circleCM (g ^ (1179648 : Int)) = (⟨829529542,1666749290⟩ : CM31Exact) := by
  change circleCM (g ^ ((131072 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_8 geometry_power_20
  decide

theorem geometry_B_10 : circleCM (g ^ (655360 : Int)) = (⟨1801405099,774845311⟩ : CM31Exact) := by
  change circleCM (g ^ ((131072 : Int) + 524288)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_8 geometry_power_19
  decide

theorem geometry_B_11 : circleCM (g ^ (1703936 : Int)) = (⟨1643336673,2137148295⟩ : CM31Exact) := by
  change circleCM (g ^ ((655360 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_10 geometry_power_20
  decide

theorem geometry_B_12 : circleCM (g ^ (393216 : Int)) = (⟨113986326,1659849761⟩ : CM31Exact) := by
  change circleCM (g ^ ((131072 : Int) + 262144)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_8 geometry_power_18
  decide

theorem geometry_B_13 : circleCM (g ^ (1441792 : Int)) = (⟨754227675,49211602⟩ : CM31Exact) := by
  change circleCM (g ^ ((393216 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_12 geometry_power_20
  decide

theorem geometry_B_14 : circleCM (g ^ (917504 : Int)) = (⟨1719877370,1305056920⟩ : CM31Exact) := by
  change circleCM (g ^ ((393216 : Int) + 524288)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_12 geometry_power_19
  decide

theorem geometry_B_15 : circleCM (g ^ (1966080 : Int)) = (⟨124061924,222841901⟩ : CM31Exact) := by
  change circleCM (g ^ ((917504 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_14 geometry_power_20
  decide

theorem geometry_B_16 : circleCM (g ^ (65536 : Int)) = (⟨1543902459,1632329423⟩ : CM31Exact) := by
  change circleCM (g ^ ((0 : Int) + 65536)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_0 geometry_power_16
  decide

theorem geometry_B_17 : circleCM (g ^ (1114112 : Int)) = (⟨1497033183,266384758⟩ : CM31Exact) := by
  change circleCM (g ^ ((65536 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_16 geometry_power_20
  decide

theorem geometry_B_18 : circleCM (g ^ (589824 : Int)) = (⟨238192698,21195821⟩ : CM31Exact) := by
  change circleCM (g ^ ((65536 : Int) + 524288)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_16 geometry_power_19
  decide

theorem geometry_B_19 : circleCM (g ^ (1638400 : Int)) = (⟨1718190259,219728259⟩ : CM31Exact) := by
  change circleCM (g ^ ((589824 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_18 geometry_power_20
  decide

theorem geometry_B_20 : circleCM (g ^ (327680 : Int)) = (⟨837291277,535367851⟩ : CM31Exact) := by
  change circleCM (g ^ ((65536 : Int) + 262144)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_16 geometry_power_18
  decide

theorem geometry_B_21 : circleCM (g ^ (1376256 : Int)) = (⟨28838794,517661087⟩ : CM31Exact) := by
  change circleCM (g ^ ((327680 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_20 geometry_power_20
  decide

theorem geometry_B_22 : circleCM (g ^ (851968 : Int)) = (⟨1008640538,1400738499⟩ : CM31Exact) := by
  change circleCM (g ^ ((327680 : Int) + 524288)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_20 geometry_power_19
  decide

theorem geometry_B_23 : circleCM (g ^ (1900544 : Int)) = (⟨18889267,303036586⟩ : CM31Exact) := by
  change circleCM (g ^ ((851968 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_22 geometry_power_20
  decide

theorem geometry_B_24 : circleCM (g ^ (196608 : Int)) = (⟨1338697498,1881711368⟩ : CM31Exact) := by
  change circleCM (g ^ ((65536 : Int) + 131072)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_16 geometry_power_17
  decide

theorem geometry_B_25 : circleCM (g ^ (1245184 : Int)) = (⟨1486319117,1051308334⟩ : CM31Exact) := by
  change circleCM (g ^ ((196608 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_24 geometry_power_20
  decide

theorem geometry_B_26 : circleCM (g ^ (720896 : Int)) = (⟨57413392,1672717428⟩ : CM31Exact) := by
  change circleCM (g ^ ((196608 : Int) + 524288)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_24 geometry_power_19
  decide

theorem geometry_B_27 : circleCM (g ^ (1769472 : Int)) = (⟨1698380290,1660014787⟩ : CM31Exact) := by
  change circleCM (g ^ ((720896 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_26 geometry_power_20
  decide

theorem geometry_B_28 : circleCM (g ^ (458752 : Int)) = (⟨1128628559,487113817⟩ : CM31Exact) := by
  change circleCM (g ^ ((196608 : Int) + 262144)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_24 geometry_power_18
  decide

theorem geometry_B_29 : circleCM (g ^ (1507328 : Int)) = (⟨1021297342,1410478134⟩ : CM31Exact) := by
  change circleCM (g ^ ((458752 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_28 geometry_power_20
  decide

theorem geometry_B_30 : circleCM (g ^ (983040 : Int)) = (⟨36983955,1951442989⟩ : CM31Exact) := by
  change circleCM (g ^ ((458752 : Int) + 524288)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_28 geometry_power_19
  decide

theorem geometry_B_31 : circleCM (g ^ (2031616 : Int)) = (⟨498386322,1121034294⟩ : CM31Exact) := by
  change circleCM (g ^ ((983040 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_30 geometry_power_20
  decide

theorem geometry_B_32 : circleCM (g ^ (32768 : Int)) = (⟨1389168750,838891026⟩ : CM31Exact) := by
  change circleCM (g ^ ((0 : Int) + 32768)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_0 geometry_power_15
  decide

theorem geometry_B_33 : circleCM (g ^ (1081344 : Int)) = (⟨1636834739,1597012617⟩ : CM31Exact) := by
  change circleCM (g ^ ((32768 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_32 geometry_power_20
  decide

theorem geometry_B_34 : circleCM (g ^ (557056 : Int)) = (⟨1454515876,223346768⟩ : CM31Exact) := by
  change circleCM (g ^ ((32768 : Int) + 524288)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_32 geometry_power_19
  decide

theorem geometry_B_35 : circleCM (g ^ (1605632 : Int)) = (⟨1756352277,1351837341⟩ : CM31Exact) := by
  change circleCM (g ^ ((557056 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_34 geometry_power_20
  decide

theorem geometry_B_36 : circleCM (g ^ (294912 : Int)) = (⟨240698073,476721530⟩ : CM31Exact) := by
  change circleCM (g ^ ((32768 : Int) + 262144)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_32 geometry_power_18
  decide

theorem geometry_B_37 : circleCM (g ^ (1343488 : Int)) = (⟨427864406,1584676261⟩ : CM31Exact) := by
  change circleCM (g ^ ((294912 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_36 geometry_power_20
  decide

theorem geometry_B_38 : circleCM (g ^ (819200 : Int)) = (⟨185070104,2052638160⟩ : CM31Exact) := by
  change circleCM (g ^ ((294912 : Int) + 524288)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_36 geometry_power_19
  decide

theorem geometry_B_39 : circleCM (g ^ (1867776 : Int)) = (⟨1275605666,2095784385⟩ : CM31Exact) := by
  change circleCM (g ^ ((819200 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_38 geometry_power_20
  decide

theorem geometry_B_40 : circleCM (g ^ (163840 : Int)) = (⟨296310565,109983397⟩ : CM31Exact) := by
  change circleCM (g ^ ((32768 : Int) + 131072)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_32 geometry_power_17
  decide

theorem geometry_B_41 : circleCM (g ^ (1212416 : Int)) = (⟨72206514,1289188236⟩ : CM31Exact) := by
  change circleCM (g ^ ((163840 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_40 geometry_power_20
  decide

theorem geometry_B_42 : circleCM (g ^ (688128 : Int)) = (⟨709836333,1607887694⟩ : CM31Exact) := by
  change circleCM (g ^ ((163840 : Int) + 524288)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_40 geometry_power_19
  decide

theorem geometry_B_43 : circleCM (g ^ (1736704 : Int)) = (⟨1513780754,2116268837⟩ : CM31Exact) := by
  change circleCM (g ^ ((688128 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_42 geometry_power_20
  decide

theorem geometry_B_44 : circleCM (g ^ (425984 : Int)) = (⟨472230981,1127178204⟩ : CM31Exact) := by
  change circleCM (g ^ ((163840 : Int) + 262144)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_40 geometry_power_18
  decide

theorem geometry_B_45 : circleCM (g ^ (1474560 : Int)) = (⟨337258740,799789868⟩ : CM31Exact) := by
  change circleCM (g ^ ((425984 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_44 geometry_power_20
  decide

theorem geometry_B_46 : circleCM (g ^ (950272 : Int)) = (⟨954563443,1672118401⟩ : CM31Exact) := by
  change circleCM (g ^ ((425984 : Int) + 524288)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_44 geometry_power_19
  decide

theorem geometry_B_47 : circleCM (g ^ (1998848 : Int)) = (⟨1873486026,204075296⟩ : CM31Exact) := by
  change circleCM (g ^ ((950272 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_46 geometry_power_20
  decide

theorem geometry_B_48 : circleCM (g ^ (98304 : Int)) = (⟨13191618,303576968⟩ : CM31Exact) := by
  change circleCM (g ^ ((32768 : Int) + 65536)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_32 geometry_power_16
  decide

theorem geometry_B_49 : circleCM (g ^ (1146880 : Int)) = (⟨1514546700,482975034⟩ : CM31Exact) := by
  change circleCM (g ^ ((98304 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_48 geometry_power_20
  decide

theorem geometry_B_50 : circleCM (g ^ (622592 : Int)) = (⟨1820378488,1427649814⟩ : CM31Exact) := by
  change circleCM (g ^ ((98304 : Int) + 524288)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_48 geometry_power_19
  decide

theorem geometry_B_51 : circleCM (g ^ (1671168 : Int)) = (⟨20135698,907128133⟩ : CM31Exact) := by
  change circleCM (g ^ ((622592 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_50 geometry_power_20
  decide

theorem geometry_B_52 : circleCM (g ^ (360448 : Int)) = (⟨1363572456,1209117074⟩ : CM31Exact) := by
  change circleCM (g ^ ((98304 : Int) + 262144)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_48 geometry_power_18
  decide

theorem geometry_B_53 : circleCM (g ^ (1409024 : Int)) = (⟨1184836041,810606909⟩ : CM31Exact) := by
  change circleCM (g ^ ((360448 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_52 geometry_power_20
  decide

theorem geometry_B_54 : circleCM (g ^ (884736 : Int)) = (⟨483972604,51373831⟩ : CM31Exact) := by
  change circleCM (g ^ ((360448 : Int) + 524288)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_52 geometry_power_19
  decide

theorem geometry_B_55 : circleCM (g ^ (1933312 : Int)) = (⟨309323555,1207665785⟩ : CM31Exact) := by
  change circleCM (g ^ ((884736 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_54 geometry_power_20
  decide

theorem geometry_B_56 : circleCM (g ^ (229376 : Int)) = (⟨1577483195,846841358⟩ : CM31Exact) := by
  change circleCM (g ^ ((98304 : Int) + 131072)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_48 geometry_power_17
  decide

theorem geometry_B_57 : circleCM (g ^ (1277952 : Int)) = (⟨472215603,885906123⟩ : CM31Exact) := by
  change circleCM (g ^ ((229376 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_56 geometry_power_20
  decide

theorem geometry_B_58 : circleCM (g ^ (753664 : Int)) = (⟨1804344690,999799715⟩ : CM31Exact) := by
  change circleCM (g ^ ((229376 : Int) + 524288)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_56 geometry_power_19
  decide

theorem geometry_B_59 : circleCM (g ^ (1802240 : Int)) = (⟨175617284,1795732353⟩ : CM31Exact) := by
  change circleCM (g ^ ((753664 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_58 geometry_power_20
  decide

theorem geometry_B_60 : circleCM (g ^ (491520 : Int)) = (⟨389608651,1555639321⟩ : CM31Exact) := by
  change circleCM (g ^ ((229376 : Int) + 262144)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_56 geometry_power_18
  decide

theorem geometry_B_61 : circleCM (g ^ (1540096 : Int)) = (⟨594200728,1849269846⟩ : CM31Exact) := by
  change circleCM (g ^ ((491520 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_60 geometry_power_20
  decide

theorem geometry_B_62 : circleCM (g ^ (1015808 : Int)) = (⟨329547558,1589038929⟩ : CM31Exact) := by
  change circleCM (g ^ ((491520 : Int) + 524288)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_60 geometry_power_19
  decide

theorem geometry_B_63 : circleCM (g ^ (2064384 : Int)) = (⟨2118815938,2129511119⟩ : CM31Exact) := by
  change circleCM (g ^ ((1015808 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_62 geometry_power_20
  decide

theorem geometryBBlock0_certificate (j : Fin 64) :
    CanonCM31 (geometryRawCM (geometryBBlock0[j.val]' (by change j.val < 64; exact j.isLt))) ∧
    absCM31 (geometryRawCM (geometryBBlock0[j.val]' (by change j.val < 64; exact j.isLt))) =
      circleCM (g ^ (0 + 4096 * (reverseBits 9 (0 + j.val) : Int))) := by
  rcases j with ⟨j,hj⟩
  interval_cases j
  all_goals simp only [geometryBBlock0, List.getElem_cons_zero, List.getElem_cons_succ]
  · constructor
    · change 1 < 2147483647 ∧ 0 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (0 + 0) : Int)) = 0 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one] using geometry_B_0.symm
  · constructor
    · change 996212859 < 2147483647 ∧ 1140996376 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (0 + 1) : Int)) = 1048576 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_1.symm
  · constructor
    · change 2015554631 < 2147483647 ∧ 1088093947 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (0 + 2) : Int)) = 524288 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_2.symm
  · constructor
    · change 816867225 < 2147483647 ∧ 1001272228 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (0 + 3) : Int)) = 1572864 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_3.symm
  · constructor
    · change 1420207432 < 2147483647 ∧ 2023238517 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (0 + 4) : Int)) = 262144 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_4.symm
  · constructor
    · change 816861480 < 2147483647 ∧ 962195439 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (0 + 5) : Int)) = 1310720 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_5.symm
  · constructor
    · change 1720479643 < 2147483647 ∧ 177413607 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (0 + 6) : Int)) = 786432 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_6.symm
  · constructor
    · change 451378731 < 2147483647 ∧ 1322552846 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (0 + 7) : Int)) = 1835008 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_7.symm
  · constructor
    · change 1330239767 < 2147483647 ∧ 1446369578 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (0 + 8) : Int)) = 131072 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_8.symm
  · constructor
    · change 829529542 < 2147483647 ∧ 1666749290 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (0 + 9) : Int)) = 1179648 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_9.symm
  · constructor
    · change 1801405099 < 2147483647 ∧ 774845311 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (0 + 10) : Int)) = 655360 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_10.symm
  · constructor
    · change 1643336673 < 2147483647 ∧ 2137148295 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (0 + 11) : Int)) = 1703936 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_11.symm
  · constructor
    · change 113986326 < 2147483647 ∧ 1659849761 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (0 + 12) : Int)) = 393216 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_12.symm
  · constructor
    · change 754227675 < 2147483647 ∧ 49211602 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (0 + 13) : Int)) = 1441792 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_13.symm
  · constructor
    · change 1719877370 < 2147483647 ∧ 1305056920 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (0 + 14) : Int)) = 917504 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_14.symm
  · constructor
    · change 124061924 < 2147483647 ∧ 222841901 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (0 + 15) : Int)) = 1966080 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_15.symm
  · constructor
    · change 1543902459 < 2147483647 ∧ 1632329423 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (0 + 16) : Int)) = 65536 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_16.symm
  · constructor
    · change 1497033183 < 2147483647 ∧ 266384758 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (0 + 17) : Int)) = 1114112 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_17.symm
  · constructor
    · change 238192698 < 2147483647 ∧ 21195821 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (0 + 18) : Int)) = 589824 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_18.symm
  · constructor
    · change 1718190259 < 2147483647 ∧ 219728259 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (0 + 19) : Int)) = 1638400 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_19.symm
  · constructor
    · change 837291277 < 2147483647 ∧ 535367851 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (0 + 20) : Int)) = 327680 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_20.symm
  · constructor
    · change 28838794 < 2147483647 ∧ 517661087 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (0 + 21) : Int)) = 1376256 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_21.symm
  · constructor
    · change 1008640538 < 2147483647 ∧ 1400738499 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (0 + 22) : Int)) = 851968 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_22.symm
  · constructor
    · change 18889267 < 2147483647 ∧ 303036586 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (0 + 23) : Int)) = 1900544 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_23.symm
  · constructor
    · change 1338697498 < 2147483647 ∧ 1881711368 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (0 + 24) : Int)) = 196608 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_24.symm
  · constructor
    · change 1486319117 < 2147483647 ∧ 1051308334 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (0 + 25) : Int)) = 1245184 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_25.symm
  · constructor
    · change 57413392 < 2147483647 ∧ 1672717428 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (0 + 26) : Int)) = 720896 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_26.symm
  · constructor
    · change 1698380290 < 2147483647 ∧ 1660014787 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (0 + 27) : Int)) = 1769472 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_27.symm
  · constructor
    · change 1128628559 < 2147483647 ∧ 487113817 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (0 + 28) : Int)) = 458752 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_28.symm
  · constructor
    · change 1021297342 < 2147483647 ∧ 1410478134 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (0 + 29) : Int)) = 1507328 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_29.symm
  · constructor
    · change 36983955 < 2147483647 ∧ 1951442989 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (0 + 30) : Int)) = 983040 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_30.symm
  · constructor
    · change 498386322 < 2147483647 ∧ 1121034294 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (0 + 31) : Int)) = 2031616 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_31.symm
  · constructor
    · change 1389168750 < 2147483647 ∧ 838891026 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (0 + 32) : Int)) = 32768 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_32.symm
  · constructor
    · change 1636834739 < 2147483647 ∧ 1597012617 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (0 + 33) : Int)) = 1081344 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_33.symm
  · constructor
    · change 1454515876 < 2147483647 ∧ 223346768 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (0 + 34) : Int)) = 557056 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_34.symm
  · constructor
    · change 1756352277 < 2147483647 ∧ 1351837341 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (0 + 35) : Int)) = 1605632 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_35.symm
  · constructor
    · change 240698073 < 2147483647 ∧ 476721530 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (0 + 36) : Int)) = 294912 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_36.symm
  · constructor
    · change 427864406 < 2147483647 ∧ 1584676261 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (0 + 37) : Int)) = 1343488 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_37.symm
  · constructor
    · change 185070104 < 2147483647 ∧ 2052638160 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (0 + 38) : Int)) = 819200 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_38.symm
  · constructor
    · change 1275605666 < 2147483647 ∧ 2095784385 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (0 + 39) : Int)) = 1867776 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_39.symm
  · constructor
    · change 296310565 < 2147483647 ∧ 109983397 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (0 + 40) : Int)) = 163840 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_40.symm
  · constructor
    · change 72206514 < 2147483647 ∧ 1289188236 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (0 + 41) : Int)) = 1212416 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_41.symm
  · constructor
    · change 709836333 < 2147483647 ∧ 1607887694 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (0 + 42) : Int)) = 688128 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_42.symm
  · constructor
    · change 1513780754 < 2147483647 ∧ 2116268837 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (0 + 43) : Int)) = 1736704 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_43.symm
  · constructor
    · change 472230981 < 2147483647 ∧ 1127178204 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (0 + 44) : Int)) = 425984 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_44.symm
  · constructor
    · change 337258740 < 2147483647 ∧ 799789868 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (0 + 45) : Int)) = 1474560 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_45.symm
  · constructor
    · change 954563443 < 2147483647 ∧ 1672118401 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (0 + 46) : Int)) = 950272 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_46.symm
  · constructor
    · change 1873486026 < 2147483647 ∧ 204075296 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (0 + 47) : Int)) = 1998848 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_47.symm
  · constructor
    · change 13191618 < 2147483647 ∧ 303576968 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (0 + 48) : Int)) = 98304 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_48.symm
  · constructor
    · change 1514546700 < 2147483647 ∧ 482975034 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (0 + 49) : Int)) = 1146880 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_49.symm
  · constructor
    · change 1820378488 < 2147483647 ∧ 1427649814 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (0 + 50) : Int)) = 622592 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_50.symm
  · constructor
    · change 20135698 < 2147483647 ∧ 907128133 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (0 + 51) : Int)) = 1671168 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_51.symm
  · constructor
    · change 1363572456 < 2147483647 ∧ 1209117074 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (0 + 52) : Int)) = 360448 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_52.symm
  · constructor
    · change 1184836041 < 2147483647 ∧ 810606909 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (0 + 53) : Int)) = 1409024 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_53.symm
  · constructor
    · change 483972604 < 2147483647 ∧ 51373831 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (0 + 54) : Int)) = 884736 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_54.symm
  · constructor
    · change 309323555 < 2147483647 ∧ 1207665785 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (0 + 55) : Int)) = 1933312 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_55.symm
  · constructor
    · change 1577483195 < 2147483647 ∧ 846841358 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (0 + 56) : Int)) = 229376 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_56.symm
  · constructor
    · change 472215603 < 2147483647 ∧ 885906123 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (0 + 57) : Int)) = 1277952 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_57.symm
  · constructor
    · change 1804344690 < 2147483647 ∧ 999799715 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (0 + 58) : Int)) = 753664 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_58.symm
  · constructor
    · change 175617284 < 2147483647 ∧ 1795732353 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (0 + 59) : Int)) = 1802240 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_59.symm
  · constructor
    · change 389608651 < 2147483647 ∧ 1555639321 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (0 + 60) : Int)) = 491520 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_60.symm
  · constructor
    · change 594200728 < 2147483647 ∧ 1849269846 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (0 + 61) : Int)) = 1540096 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_61.symm
  · constructor
    · change 329547558 < 2147483647 ∧ 1589038929 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (0 + 62) : Int)) = 1015808 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_62.symm
  · constructor
    · change 2118815938 < 2147483647 ∧ 2129511119 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (0 + 63) : Int)) = 2064384 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_63.symm

#print axioms geometry_B_0
#print axioms geometry_B_1
#print axioms geometry_B_2
#print axioms geometry_B_3
#print axioms geometry_B_4
#print axioms geometry_B_5
#print axioms geometry_B_6
#print axioms geometry_B_7
#print axioms geometry_B_8
#print axioms geometry_B_9
#print axioms geometry_B_10
#print axioms geometry_B_11
#print axioms geometry_B_12
#print axioms geometry_B_13
#print axioms geometry_B_14
#print axioms geometry_B_15
#print axioms geometry_B_16
#print axioms geometry_B_17
#print axioms geometry_B_18
#print axioms geometry_B_19
#print axioms geometry_B_20
#print axioms geometry_B_21
#print axioms geometry_B_22
#print axioms geometry_B_23
#print axioms geometry_B_24
#print axioms geometry_B_25
#print axioms geometry_B_26
#print axioms geometry_B_27
#print axioms geometry_B_28
#print axioms geometry_B_29
#print axioms geometry_B_30
#print axioms geometry_B_31
#print axioms geometry_B_32
#print axioms geometry_B_33
#print axioms geometry_B_34
#print axioms geometry_B_35
#print axioms geometry_B_36
#print axioms geometry_B_37
#print axioms geometry_B_38
#print axioms geometry_B_39
#print axioms geometry_B_40
#print axioms geometry_B_41
#print axioms geometry_B_42
#print axioms geometry_B_43
#print axioms geometry_B_44
#print axioms geometry_B_45
#print axioms geometry_B_46
#print axioms geometry_B_47
#print axioms geometry_B_48
#print axioms geometry_B_49
#print axioms geometry_B_50
#print axioms geometry_B_51
#print axioms geometry_B_52
#print axioms geometry_B_53
#print axioms geometry_B_54
#print axioms geometry_B_55
#print axioms geometry_B_56
#print axioms geometry_B_57
#print axioms geometry_B_58
#print axioms geometry_B_59
#print axioms geometry_B_60
#print axioms geometry_B_61
#print axioms geometry_B_62
#print axioms geometry_B_63
#print axioms geometryBBlock0_certificate
end AspisRefine
