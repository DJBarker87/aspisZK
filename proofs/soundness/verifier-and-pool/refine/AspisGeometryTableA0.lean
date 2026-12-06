import AspisGeometryTableShape

namespace AspisRefine
open AspisCircleGroupOrder AspisV8R15.ExactTowerBase

open Aeneas Aeneas.Std AspisX1 AspisV5FriBitReverse

def geometryABlock0 : List (U32 × U32) := [
  (1022251061#u32,788094511#u32),
  (788094511#u32,1125232586#u32),
  (1462922215#u32,117240331#u32),
  (117240331#u32,684561432#u32),
  (479936188#u32,217587789#u32),
  (217587789#u32,1667547459#u32),
  (797223315#u32,1892184156#u32),
  (1892184156#u32,1350260332#u32),
  (1601663285#u32,2022005567#u32),
  (2022005567#u32,545820362#u32),
  (1715132412#u32,1963268365#u32),
  (1963268365#u32,432351235#u32),
  (1329069890#u32,1640136239#u32),
  (1640136239#u32,818413757#u32),
  (1052324090#u32,1064735370#u32),
  (1064735370#u32,1095159557#u32),
  (119109612#u32,1742172267#u32),
  (1742172267#u32,2028374035#u32),
  (1949036272#u32,2084561085#u32),
  (2084561085#u32,198447375#u32),
  (1276985988#u32,456990464#u32),
  (456990464#u32,870497659#u32),
  (818046810#u32,1849544479#u32),
  (1849544479#u32,1329436837#u32),
  (1068288753#u32,675427495#u32),
  (675427495#u32,1079194894#u32),
  (2144102382#u32,886761621#u32),
  (886761621#u32,3381265#u32),
  (1542630618#u32,1177056098#u32),
  (1177056098#u32,604853029#u32),
  (270443035#u32,1665395253#u32),
  (1665395253#u32,1877040612#u32),
  (1319895764#u32,573785706#u32),
  (573785706#u32,827587883#u32),
  (614428895#u32,566940551#u32),
  (566940551#u32,1533054752#u32),
  (1614159808#u32,1309336248#u32),
  (1309336248#u32,533323839#u32),
  (20753985#u32,1635511764#u32),
  (1635511764#u32,2126729662#u32),
  (1685341984#u32,359481912#u32),
  (359481912#u32,462141663#u32),
  (1152154081#u32,2106306808#u32),
  (2106306808#u32,995329566#u32),
  (638582271#u32,300788326#u32),
  (300788326#u32,1508901376#u32),
  (1412610045#u32,1446210525#u32),
  (1446210525#u32,734873602#u32),
  (1747362177#u32,1031300071#u32),
  (1031300071#u32,400121470#u32),
  (45393311#u32,1630721361#u32),
  (1630721361#u32,2102090336#u32),
  (628786761#u32,140902127#u32),
  (140902127#u32,1518696886#u32),
  (1117531616#u32,1012065003#u32),
  (1012065003#u32,1029952031#u32),
  (320524274#u32,1536842560#u32),
  (1536842560#u32,1826959373#u32),
  (362376885#u32,1168590975#u32),
  (1168590975#u32,1785106762#u32),
  (1108016105#u32,252024370#u32),
  (252024370#u32,1039467542#u32),
  (1225642256#u32,1294224634#u32),
  (1294224634#u32,921841391#u32)]

theorem geometry_A_0 : circleCM (g ^ (1024 : Int)) = (⟨1022251061,788094511⟩ : CM31Exact) := by
  exact geometry_power_10

theorem geometry_A_1 : circleCM (g ^ (536871936 : Int)) = (⟨788094511,1125232586⟩ : CM31Exact) := by
  change circleCM (g ^ ((1024 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_0 geometry_power_29
  decide

theorem geometry_A_2 : circleCM (g ^ (268436480 : Int)) = (⟨1462922215,117240331⟩ : CM31Exact) := by
  change circleCM (g ^ ((1024 : Int) + 268435456)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_0 geometry_power_28
  decide

theorem geometry_A_3 : circleCM (g ^ (805307392 : Int)) = (⟨117240331,684561432⟩ : CM31Exact) := by
  change circleCM (g ^ ((268436480 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_2 geometry_power_29
  decide

theorem geometry_A_4 : circleCM (g ^ (134218752 : Int)) = (⟨479936188,217587789⟩ : CM31Exact) := by
  change circleCM (g ^ ((1024 : Int) + 134217728)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_0 geometry_power_27
  decide

theorem geometry_A_5 : circleCM (g ^ (671089664 : Int)) = (⟨217587789,1667547459⟩ : CM31Exact) := by
  change circleCM (g ^ ((134218752 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_4 geometry_power_29
  decide

theorem geometry_A_6 : circleCM (g ^ (402654208 : Int)) = (⟨797223315,1892184156⟩ : CM31Exact) := by
  change circleCM (g ^ ((134218752 : Int) + 268435456)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_4 geometry_power_28
  decide

theorem geometry_A_7 : circleCM (g ^ (939525120 : Int)) = (⟨1892184156,1350260332⟩ : CM31Exact) := by
  change circleCM (g ^ ((402654208 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_6 geometry_power_29
  decide

theorem geometry_A_8 : circleCM (g ^ (67109888 : Int)) = (⟨1601663285,2022005567⟩ : CM31Exact) := by
  change circleCM (g ^ ((1024 : Int) + 67108864)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_0 geometry_power_26
  decide

theorem geometry_A_9 : circleCM (g ^ (603980800 : Int)) = (⟨2022005567,545820362⟩ : CM31Exact) := by
  change circleCM (g ^ ((67109888 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_8 geometry_power_29
  decide

theorem geometry_A_10 : circleCM (g ^ (335545344 : Int)) = (⟨1715132412,1963268365⟩ : CM31Exact) := by
  change circleCM (g ^ ((67109888 : Int) + 268435456)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_8 geometry_power_28
  decide

theorem geometry_A_11 : circleCM (g ^ (872416256 : Int)) = (⟨1963268365,432351235⟩ : CM31Exact) := by
  change circleCM (g ^ ((335545344 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_10 geometry_power_29
  decide

theorem geometry_A_12 : circleCM (g ^ (201327616 : Int)) = (⟨1329069890,1640136239⟩ : CM31Exact) := by
  change circleCM (g ^ ((67109888 : Int) + 134217728)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_8 geometry_power_27
  decide

theorem geometry_A_13 : circleCM (g ^ (738198528 : Int)) = (⟨1640136239,818413757⟩ : CM31Exact) := by
  change circleCM (g ^ ((201327616 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_12 geometry_power_29
  decide

theorem geometry_A_14 : circleCM (g ^ (469763072 : Int)) = (⟨1052324090,1064735370⟩ : CM31Exact) := by
  change circleCM (g ^ ((201327616 : Int) + 268435456)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_12 geometry_power_28
  decide

theorem geometry_A_15 : circleCM (g ^ (1006633984 : Int)) = (⟨1064735370,1095159557⟩ : CM31Exact) := by
  change circleCM (g ^ ((469763072 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_14 geometry_power_29
  decide

theorem geometry_A_16 : circleCM (g ^ (33555456 : Int)) = (⟨119109612,1742172267⟩ : CM31Exact) := by
  change circleCM (g ^ ((1024 : Int) + 33554432)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_0 geometry_power_25
  decide

theorem geometry_A_17 : circleCM (g ^ (570426368 : Int)) = (⟨1742172267,2028374035⟩ : CM31Exact) := by
  change circleCM (g ^ ((33555456 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_16 geometry_power_29
  decide

theorem geometry_A_18 : circleCM (g ^ (301990912 : Int)) = (⟨1949036272,2084561085⟩ : CM31Exact) := by
  change circleCM (g ^ ((33555456 : Int) + 268435456)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_16 geometry_power_28
  decide

theorem geometry_A_19 : circleCM (g ^ (838861824 : Int)) = (⟨2084561085,198447375⟩ : CM31Exact) := by
  change circleCM (g ^ ((301990912 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_18 geometry_power_29
  decide

theorem geometry_A_20 : circleCM (g ^ (167773184 : Int)) = (⟨1276985988,456990464⟩ : CM31Exact) := by
  change circleCM (g ^ ((33555456 : Int) + 134217728)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_16 geometry_power_27
  decide

theorem geometry_A_21 : circleCM (g ^ (704644096 : Int)) = (⟨456990464,870497659⟩ : CM31Exact) := by
  change circleCM (g ^ ((167773184 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_20 geometry_power_29
  decide

theorem geometry_A_22 : circleCM (g ^ (436208640 : Int)) = (⟨818046810,1849544479⟩ : CM31Exact) := by
  change circleCM (g ^ ((167773184 : Int) + 268435456)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_20 geometry_power_28
  decide

theorem geometry_A_23 : circleCM (g ^ (973079552 : Int)) = (⟨1849544479,1329436837⟩ : CM31Exact) := by
  change circleCM (g ^ ((436208640 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_22 geometry_power_29
  decide

theorem geometry_A_24 : circleCM (g ^ (100664320 : Int)) = (⟨1068288753,675427495⟩ : CM31Exact) := by
  change circleCM (g ^ ((33555456 : Int) + 67108864)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_16 geometry_power_26
  decide

theorem geometry_A_25 : circleCM (g ^ (637535232 : Int)) = (⟨675427495,1079194894⟩ : CM31Exact) := by
  change circleCM (g ^ ((100664320 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_24 geometry_power_29
  decide

theorem geometry_A_26 : circleCM (g ^ (369099776 : Int)) = (⟨2144102382,886761621⟩ : CM31Exact) := by
  change circleCM (g ^ ((100664320 : Int) + 268435456)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_24 geometry_power_28
  decide

theorem geometry_A_27 : circleCM (g ^ (905970688 : Int)) = (⟨886761621,3381265⟩ : CM31Exact) := by
  change circleCM (g ^ ((369099776 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_26 geometry_power_29
  decide

theorem geometry_A_28 : circleCM (g ^ (234882048 : Int)) = (⟨1542630618,1177056098⟩ : CM31Exact) := by
  change circleCM (g ^ ((100664320 : Int) + 134217728)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_24 geometry_power_27
  decide

theorem geometry_A_29 : circleCM (g ^ (771752960 : Int)) = (⟨1177056098,604853029⟩ : CM31Exact) := by
  change circleCM (g ^ ((234882048 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_28 geometry_power_29
  decide

theorem geometry_A_30 : circleCM (g ^ (503317504 : Int)) = (⟨270443035,1665395253⟩ : CM31Exact) := by
  change circleCM (g ^ ((234882048 : Int) + 268435456)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_28 geometry_power_28
  decide

theorem geometry_A_31 : circleCM (g ^ (1040188416 : Int)) = (⟨1665395253,1877040612⟩ : CM31Exact) := by
  change circleCM (g ^ ((503317504 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_30 geometry_power_29
  decide

theorem geometry_A_32 : circleCM (g ^ (16778240 : Int)) = (⟨1319895764,573785706⟩ : CM31Exact) := by
  change circleCM (g ^ ((1024 : Int) + 16777216)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_0 geometry_power_24
  decide

theorem geometry_A_33 : circleCM (g ^ (553649152 : Int)) = (⟨573785706,827587883⟩ : CM31Exact) := by
  change circleCM (g ^ ((16778240 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_32 geometry_power_29
  decide

theorem geometry_A_34 : circleCM (g ^ (285213696 : Int)) = (⟨614428895,566940551⟩ : CM31Exact) := by
  change circleCM (g ^ ((16778240 : Int) + 268435456)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_32 geometry_power_28
  decide

theorem geometry_A_35 : circleCM (g ^ (822084608 : Int)) = (⟨566940551,1533054752⟩ : CM31Exact) := by
  change circleCM (g ^ ((285213696 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_34 geometry_power_29
  decide

theorem geometry_A_36 : circleCM (g ^ (150995968 : Int)) = (⟨1614159808,1309336248⟩ : CM31Exact) := by
  change circleCM (g ^ ((16778240 : Int) + 134217728)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_32 geometry_power_27
  decide

theorem geometry_A_37 : circleCM (g ^ (687866880 : Int)) = (⟨1309336248,533323839⟩ : CM31Exact) := by
  change circleCM (g ^ ((150995968 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_36 geometry_power_29
  decide

theorem geometry_A_38 : circleCM (g ^ (419431424 : Int)) = (⟨20753985,1635511764⟩ : CM31Exact) := by
  change circleCM (g ^ ((150995968 : Int) + 268435456)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_36 geometry_power_28
  decide

theorem geometry_A_39 : circleCM (g ^ (956302336 : Int)) = (⟨1635511764,2126729662⟩ : CM31Exact) := by
  change circleCM (g ^ ((419431424 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_38 geometry_power_29
  decide

theorem geometry_A_40 : circleCM (g ^ (83887104 : Int)) = (⟨1685341984,359481912⟩ : CM31Exact) := by
  change circleCM (g ^ ((16778240 : Int) + 67108864)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_32 geometry_power_26
  decide

theorem geometry_A_41 : circleCM (g ^ (620758016 : Int)) = (⟨359481912,462141663⟩ : CM31Exact) := by
  change circleCM (g ^ ((83887104 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_40 geometry_power_29
  decide

theorem geometry_A_42 : circleCM (g ^ (352322560 : Int)) = (⟨1152154081,2106306808⟩ : CM31Exact) := by
  change circleCM (g ^ ((83887104 : Int) + 268435456)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_40 geometry_power_28
  decide

theorem geometry_A_43 : circleCM (g ^ (889193472 : Int)) = (⟨2106306808,995329566⟩ : CM31Exact) := by
  change circleCM (g ^ ((352322560 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_42 geometry_power_29
  decide

theorem geometry_A_44 : circleCM (g ^ (218104832 : Int)) = (⟨638582271,300788326⟩ : CM31Exact) := by
  change circleCM (g ^ ((83887104 : Int) + 134217728)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_40 geometry_power_27
  decide

theorem geometry_A_45 : circleCM (g ^ (754975744 : Int)) = (⟨300788326,1508901376⟩ : CM31Exact) := by
  change circleCM (g ^ ((218104832 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_44 geometry_power_29
  decide

theorem geometry_A_46 : circleCM (g ^ (486540288 : Int)) = (⟨1412610045,1446210525⟩ : CM31Exact) := by
  change circleCM (g ^ ((218104832 : Int) + 268435456)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_44 geometry_power_28
  decide

theorem geometry_A_47 : circleCM (g ^ (1023411200 : Int)) = (⟨1446210525,734873602⟩ : CM31Exact) := by
  change circleCM (g ^ ((486540288 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_46 geometry_power_29
  decide

theorem geometry_A_48 : circleCM (g ^ (50332672 : Int)) = (⟨1747362177,1031300071⟩ : CM31Exact) := by
  change circleCM (g ^ ((16778240 : Int) + 33554432)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_32 geometry_power_25
  decide

theorem geometry_A_49 : circleCM (g ^ (587203584 : Int)) = (⟨1031300071,400121470⟩ : CM31Exact) := by
  change circleCM (g ^ ((50332672 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_48 geometry_power_29
  decide

theorem geometry_A_50 : circleCM (g ^ (318768128 : Int)) = (⟨45393311,1630721361⟩ : CM31Exact) := by
  change circleCM (g ^ ((50332672 : Int) + 268435456)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_48 geometry_power_28
  decide

theorem geometry_A_51 : circleCM (g ^ (855639040 : Int)) = (⟨1630721361,2102090336⟩ : CM31Exact) := by
  change circleCM (g ^ ((318768128 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_50 geometry_power_29
  decide

theorem geometry_A_52 : circleCM (g ^ (184550400 : Int)) = (⟨628786761,140902127⟩ : CM31Exact) := by
  change circleCM (g ^ ((50332672 : Int) + 134217728)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_48 geometry_power_27
  decide

theorem geometry_A_53 : circleCM (g ^ (721421312 : Int)) = (⟨140902127,1518696886⟩ : CM31Exact) := by
  change circleCM (g ^ ((184550400 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_52 geometry_power_29
  decide

theorem geometry_A_54 : circleCM (g ^ (452985856 : Int)) = (⟨1117531616,1012065003⟩ : CM31Exact) := by
  change circleCM (g ^ ((184550400 : Int) + 268435456)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_52 geometry_power_28
  decide

theorem geometry_A_55 : circleCM (g ^ (989856768 : Int)) = (⟨1012065003,1029952031⟩ : CM31Exact) := by
  change circleCM (g ^ ((452985856 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_54 geometry_power_29
  decide

theorem geometry_A_56 : circleCM (g ^ (117441536 : Int)) = (⟨320524274,1536842560⟩ : CM31Exact) := by
  change circleCM (g ^ ((50332672 : Int) + 67108864)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_48 geometry_power_26
  decide

theorem geometry_A_57 : circleCM (g ^ (654312448 : Int)) = (⟨1536842560,1826959373⟩ : CM31Exact) := by
  change circleCM (g ^ ((117441536 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_56 geometry_power_29
  decide

theorem geometry_A_58 : circleCM (g ^ (385876992 : Int)) = (⟨362376885,1168590975⟩ : CM31Exact) := by
  change circleCM (g ^ ((117441536 : Int) + 268435456)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_56 geometry_power_28
  decide

theorem geometry_A_59 : circleCM (g ^ (922747904 : Int)) = (⟨1168590975,1785106762⟩ : CM31Exact) := by
  change circleCM (g ^ ((385876992 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_58 geometry_power_29
  decide

theorem geometry_A_60 : circleCM (g ^ (251659264 : Int)) = (⟨1108016105,252024370⟩ : CM31Exact) := by
  change circleCM (g ^ ((117441536 : Int) + 134217728)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_56 geometry_power_27
  decide

theorem geometry_A_61 : circleCM (g ^ (788530176 : Int)) = (⟨252024370,1039467542⟩ : CM31Exact) := by
  change circleCM (g ^ ((251659264 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_60 geometry_power_29
  decide

theorem geometry_A_62 : circleCM (g ^ (520094720 : Int)) = (⟨1225642256,1294224634⟩ : CM31Exact) := by
  change circleCM (g ^ ((251659264 : Int) + 268435456)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_60 geometry_power_28
  decide

theorem geometry_A_63 : circleCM (g ^ (1056965632 : Int)) = (⟨1294224634,921841391⟩ : CM31Exact) := by
  change circleCM (g ^ ((520094720 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_62 geometry_power_29
  decide

theorem geometryABlock0_certificate (j : Fin 64) :
    CanonCM31 (geometryRawCM (geometryABlock0[j.val]' (by change j.val < 64; exact j.isLt))) ∧
    absCM31 (geometryRawCM (geometryABlock0[j.val]' (by change j.val < 64; exact j.isLt))) =
      circleCM (g ^ (1024 + 2097152 * (reverseBits 9 (0 + j.val) : Int))) := by
  rcases j with ⟨j,hj⟩
  interval_cases j
  all_goals simp only [geometryABlock0, List.getElem_cons_zero, List.getElem_cons_succ]
  · constructor
    · change 1022251061 < 2147483647 ∧ 788094511 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (0 + 0) : Int)) = 1024 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_0.symm
  · constructor
    · change 788094511 < 2147483647 ∧ 1125232586 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (0 + 1) : Int)) = 536871936 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_1.symm
  · constructor
    · change 1462922215 < 2147483647 ∧ 117240331 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (0 + 2) : Int)) = 268436480 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_2.symm
  · constructor
    · change 117240331 < 2147483647 ∧ 684561432 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (0 + 3) : Int)) = 805307392 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_3.symm
  · constructor
    · change 479936188 < 2147483647 ∧ 217587789 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (0 + 4) : Int)) = 134218752 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_4.symm
  · constructor
    · change 217587789 < 2147483647 ∧ 1667547459 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (0 + 5) : Int)) = 671089664 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_5.symm
  · constructor
    · change 797223315 < 2147483647 ∧ 1892184156 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (0 + 6) : Int)) = 402654208 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_6.symm
  · constructor
    · change 1892184156 < 2147483647 ∧ 1350260332 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (0 + 7) : Int)) = 939525120 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_7.symm
  · constructor
    · change 1601663285 < 2147483647 ∧ 2022005567 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (0 + 8) : Int)) = 67109888 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_8.symm
  · constructor
    · change 2022005567 < 2147483647 ∧ 545820362 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (0 + 9) : Int)) = 603980800 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_9.symm
  · constructor
    · change 1715132412 < 2147483647 ∧ 1963268365 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (0 + 10) : Int)) = 335545344 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_10.symm
  · constructor
    · change 1963268365 < 2147483647 ∧ 432351235 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (0 + 11) : Int)) = 872416256 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_11.symm
  · constructor
    · change 1329069890 < 2147483647 ∧ 1640136239 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (0 + 12) : Int)) = 201327616 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_12.symm
  · constructor
    · change 1640136239 < 2147483647 ∧ 818413757 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (0 + 13) : Int)) = 738198528 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_13.symm
  · constructor
    · change 1052324090 < 2147483647 ∧ 1064735370 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (0 + 14) : Int)) = 469763072 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_14.symm
  · constructor
    · change 1064735370 < 2147483647 ∧ 1095159557 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (0 + 15) : Int)) = 1006633984 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_15.symm
  · constructor
    · change 119109612 < 2147483647 ∧ 1742172267 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (0 + 16) : Int)) = 33555456 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_16.symm
  · constructor
    · change 1742172267 < 2147483647 ∧ 2028374035 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (0 + 17) : Int)) = 570426368 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_17.symm
  · constructor
    · change 1949036272 < 2147483647 ∧ 2084561085 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (0 + 18) : Int)) = 301990912 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_18.symm
  · constructor
    · change 2084561085 < 2147483647 ∧ 198447375 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (0 + 19) : Int)) = 838861824 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_19.symm
  · constructor
    · change 1276985988 < 2147483647 ∧ 456990464 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (0 + 20) : Int)) = 167773184 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_20.symm
  · constructor
    · change 456990464 < 2147483647 ∧ 870497659 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (0 + 21) : Int)) = 704644096 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_21.symm
  · constructor
    · change 818046810 < 2147483647 ∧ 1849544479 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (0 + 22) : Int)) = 436208640 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_22.symm
  · constructor
    · change 1849544479 < 2147483647 ∧ 1329436837 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (0 + 23) : Int)) = 973079552 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_23.symm
  · constructor
    · change 1068288753 < 2147483647 ∧ 675427495 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (0 + 24) : Int)) = 100664320 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_24.symm
  · constructor
    · change 675427495 < 2147483647 ∧ 1079194894 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (0 + 25) : Int)) = 637535232 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_25.symm
  · constructor
    · change 2144102382 < 2147483647 ∧ 886761621 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (0 + 26) : Int)) = 369099776 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_26.symm
  · constructor
    · change 886761621 < 2147483647 ∧ 3381265 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (0 + 27) : Int)) = 905970688 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_27.symm
  · constructor
    · change 1542630618 < 2147483647 ∧ 1177056098 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (0 + 28) : Int)) = 234882048 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_28.symm
  · constructor
    · change 1177056098 < 2147483647 ∧ 604853029 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (0 + 29) : Int)) = 771752960 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_29.symm
  · constructor
    · change 270443035 < 2147483647 ∧ 1665395253 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (0 + 30) : Int)) = 503317504 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_30.symm
  · constructor
    · change 1665395253 < 2147483647 ∧ 1877040612 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (0 + 31) : Int)) = 1040188416 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_31.symm
  · constructor
    · change 1319895764 < 2147483647 ∧ 573785706 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (0 + 32) : Int)) = 16778240 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_32.symm
  · constructor
    · change 573785706 < 2147483647 ∧ 827587883 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (0 + 33) : Int)) = 553649152 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_33.symm
  · constructor
    · change 614428895 < 2147483647 ∧ 566940551 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (0 + 34) : Int)) = 285213696 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_34.symm
  · constructor
    · change 566940551 < 2147483647 ∧ 1533054752 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (0 + 35) : Int)) = 822084608 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_35.symm
  · constructor
    · change 1614159808 < 2147483647 ∧ 1309336248 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (0 + 36) : Int)) = 150995968 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_36.symm
  · constructor
    · change 1309336248 < 2147483647 ∧ 533323839 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (0 + 37) : Int)) = 687866880 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_37.symm
  · constructor
    · change 20753985 < 2147483647 ∧ 1635511764 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (0 + 38) : Int)) = 419431424 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_38.symm
  · constructor
    · change 1635511764 < 2147483647 ∧ 2126729662 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (0 + 39) : Int)) = 956302336 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_39.symm
  · constructor
    · change 1685341984 < 2147483647 ∧ 359481912 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (0 + 40) : Int)) = 83887104 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_40.symm
  · constructor
    · change 359481912 < 2147483647 ∧ 462141663 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (0 + 41) : Int)) = 620758016 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_41.symm
  · constructor
    · change 1152154081 < 2147483647 ∧ 2106306808 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (0 + 42) : Int)) = 352322560 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_42.symm
  · constructor
    · change 2106306808 < 2147483647 ∧ 995329566 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (0 + 43) : Int)) = 889193472 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_43.symm
  · constructor
    · change 638582271 < 2147483647 ∧ 300788326 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (0 + 44) : Int)) = 218104832 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_44.symm
  · constructor
    · change 300788326 < 2147483647 ∧ 1508901376 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (0 + 45) : Int)) = 754975744 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_45.symm
  · constructor
    · change 1412610045 < 2147483647 ∧ 1446210525 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (0 + 46) : Int)) = 486540288 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_46.symm
  · constructor
    · change 1446210525 < 2147483647 ∧ 734873602 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (0 + 47) : Int)) = 1023411200 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_47.symm
  · constructor
    · change 1747362177 < 2147483647 ∧ 1031300071 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (0 + 48) : Int)) = 50332672 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_48.symm
  · constructor
    · change 1031300071 < 2147483647 ∧ 400121470 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (0 + 49) : Int)) = 587203584 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_49.symm
  · constructor
    · change 45393311 < 2147483647 ∧ 1630721361 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (0 + 50) : Int)) = 318768128 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_50.symm
  · constructor
    · change 1630721361 < 2147483647 ∧ 2102090336 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (0 + 51) : Int)) = 855639040 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_51.symm
  · constructor
    · change 628786761 < 2147483647 ∧ 140902127 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (0 + 52) : Int)) = 184550400 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_52.symm
  · constructor
    · change 140902127 < 2147483647 ∧ 1518696886 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (0 + 53) : Int)) = 721421312 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_53.symm
  · constructor
    · change 1117531616 < 2147483647 ∧ 1012065003 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (0 + 54) : Int)) = 452985856 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_54.symm
  · constructor
    · change 1012065003 < 2147483647 ∧ 1029952031 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (0 + 55) : Int)) = 989856768 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_55.symm
  · constructor
    · change 320524274 < 2147483647 ∧ 1536842560 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (0 + 56) : Int)) = 117441536 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_56.symm
  · constructor
    · change 1536842560 < 2147483647 ∧ 1826959373 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (0 + 57) : Int)) = 654312448 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_57.symm
  · constructor
    · change 362376885 < 2147483647 ∧ 1168590975 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (0 + 58) : Int)) = 385876992 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_58.symm
  · constructor
    · change 1168590975 < 2147483647 ∧ 1785106762 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (0 + 59) : Int)) = 922747904 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_59.symm
  · constructor
    · change 1108016105 < 2147483647 ∧ 252024370 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (0 + 60) : Int)) = 251659264 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_60.symm
  · constructor
    · change 252024370 < 2147483647 ∧ 1039467542 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (0 + 61) : Int)) = 788530176 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_61.symm
  · constructor
    · change 1225642256 < 2147483647 ∧ 1294224634 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (0 + 62) : Int)) = 520094720 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_62.symm
  · constructor
    · change 1294224634 < 2147483647 ∧ 921841391 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (0 + 63) : Int)) = 1056965632 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_63.symm

#print axioms geometry_A_0
#print axioms geometry_A_1
#print axioms geometry_A_2
#print axioms geometry_A_3
#print axioms geometry_A_4
#print axioms geometry_A_5
#print axioms geometry_A_6
#print axioms geometry_A_7
#print axioms geometry_A_8
#print axioms geometry_A_9
#print axioms geometry_A_10
#print axioms geometry_A_11
#print axioms geometry_A_12
#print axioms geometry_A_13
#print axioms geometry_A_14
#print axioms geometry_A_15
#print axioms geometry_A_16
#print axioms geometry_A_17
#print axioms geometry_A_18
#print axioms geometry_A_19
#print axioms geometry_A_20
#print axioms geometry_A_21
#print axioms geometry_A_22
#print axioms geometry_A_23
#print axioms geometry_A_24
#print axioms geometry_A_25
#print axioms geometry_A_26
#print axioms geometry_A_27
#print axioms geometry_A_28
#print axioms geometry_A_29
#print axioms geometry_A_30
#print axioms geometry_A_31
#print axioms geometry_A_32
#print axioms geometry_A_33
#print axioms geometry_A_34
#print axioms geometry_A_35
#print axioms geometry_A_36
#print axioms geometry_A_37
#print axioms geometry_A_38
#print axioms geometry_A_39
#print axioms geometry_A_40
#print axioms geometry_A_41
#print axioms geometry_A_42
#print axioms geometry_A_43
#print axioms geometry_A_44
#print axioms geometry_A_45
#print axioms geometry_A_46
#print axioms geometry_A_47
#print axioms geometry_A_48
#print axioms geometry_A_49
#print axioms geometry_A_50
#print axioms geometry_A_51
#print axioms geometry_A_52
#print axioms geometry_A_53
#print axioms geometry_A_54
#print axioms geometry_A_55
#print axioms geometry_A_56
#print axioms geometry_A_57
#print axioms geometry_A_58
#print axioms geometry_A_59
#print axioms geometry_A_60
#print axioms geometry_A_61
#print axioms geometry_A_62
#print axioms geometry_A_63
#print axioms geometryABlock0_certificate
end AspisRefine
