import AspisPinnedSecondEncoder17
import AspisPinnedNaturalEvalCells
import AspisPinnedScalarHornerCells
import R1NaturalEmbedding
import AspisPinnedFinalCoordinates
import AspisPinnedSecondValue18
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AspisR1 AspisCircleTensorBinding AspisCircleGroupOrder
open AspisRefine.Pinned
attribute [local irreducible] naturalEval FinalMessageValues word
theorem CirclePower951525376 : (g^(951525376:Nat)).val = (990614993,1386370362) := by
  exact circle_power_even 475762688 1101401237 1343466215 990614993 1386370362 CirclePower475762688 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-591816785981296056) 990614993 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2959390702137415910) 1386370362 2147483647).mpr (by norm_num))
theorem SecondEncoder18X : AspisV5FriReleasedLineGeometry.storedLine16X ⟨30350,by omega⟩ = (990614993:ZMod AspisCircleGroupOrder.P) := by
  unfold AspisV5FriReleasedLineGeometry.storedLine16X AspisV5FriReleasedLineGeometry.storedLine16Point AspisV5FriReleasedLineGeometry.line16Point
  change AspisCircleGroupOrder.X (g^(951525376:Int)) = _
  exact circle_nat_coordinate 951525376 990614993 1386370362 CirclePower951525376
theorem SecondEncoder18Double0 : doubledFactor ((word 990614993 0 0 0 0 0 0 0)) 1 = (word 1371490195 0 0 0 0 0 0 0) := by
  have h : doubledFactor (990614993 : ZMod AspisCircleGroupOrder.P) 1 = 1371490195 := doubled_cell _ _ (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1962636128712780097) 1371490195 2147483647).mpr (by norm_num))
  have hm := congrArg (algebraMap (ZMod AspisCircleGroupOrder.P) WideExact) h
  rw [NaturalEmbedding.map_doubledFactor] at hm
  rw [show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (990614993:ZMod AspisCircleGroupOrder.P) = (word 990614993 0 0 0 0 0 0 0) from embedded_scalar_word 990614993,show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (1371490195:ZMod AspisCircleGroupOrder.P) = (word 1371490195 0 0 0 0 0 0 0) from embedded_scalar_word 1371490195] at hm
  exact hm
theorem SecondEncoder18Double1 : doubledFactor ((word 1371490195 0 0 0 0 0 0 0)) 1 = (word 925115821 0 0 0 0 0 0 0) := by
  have h : doubledFactor (1371490195 : ZMod AspisCircleGroupOrder.P) 1 = 925115821 := doubled_cell _ _ (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3761970709962276049) 925115821 2147483647).mpr (by norm_num))
  have hm := congrArg (algebraMap (ZMod AspisCircleGroupOrder.P) WideExact) h
  rw [NaturalEmbedding.map_doubledFactor] at hm
  rw [show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (1371490195:ZMod AspisCircleGroupOrder.P) = (word 1371490195 0 0 0 0 0 0 0) from embedded_scalar_word 1371490195,show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (925115821:ZMod AspisCircleGroupOrder.P) = (word 925115821 0 0 0 0 0 0 0) from embedded_scalar_word 925115821] at hm
  exact hm
theorem SecondEncoder18Double2 : doubledFactor ((word 925115821 0 0 0 0 0 0 0)) 1 = (word 401154813 0 0 0 0 0 0 0) := by
  have h : doubledFactor (925115821 : ZMod AspisCircleGroupOrder.P) 1 = 401154813 := doubled_cell _ _ (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1711678564529008081) 401154813 2147483647).mpr (by norm_num))
  have hm := congrArg (algebraMap (ZMod AspisCircleGroupOrder.P) WideExact) h
  rw [NaturalEmbedding.map_doubledFactor] at hm
  rw [show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (925115821:ZMod AspisCircleGroupOrder.P) = (word 925115821 0 0 0 0 0 0 0) from embedded_scalar_word 925115821,show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (401154813:ZMod AspisCircleGroupOrder.P) = (word 401154813 0 0 0 0 0 0 0) from embedded_scalar_word 401154813] at hm
  exact hm
theorem SecondEncoder18Double3 : doubledFactor ((word 401154813 0 0 0 0 0 0 0)) 1 = (word 1603485305 0 0 0 0 0 0 0) := by
  have h : doubledFactor (401154813 : ZMod AspisCircleGroupOrder.P) 1 = 1603485305 := doubled_cell _ _ (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (321850367986129937) 1603485305 2147483647).mpr (by norm_num))
  have hm := congrArg (algebraMap (ZMod AspisCircleGroupOrder.P) WideExact) h
  rw [NaturalEmbedding.map_doubledFactor] at hm
  rw [show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (401154813:ZMod AspisCircleGroupOrder.P) = (word 401154813 0 0 0 0 0 0 0) from embedded_scalar_word 401154813,show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (1603485305:ZMod AspisCircleGroupOrder.P) = (word 1603485305 0 0 0 0 0 0 0) from embedded_scalar_word 1603485305] at hm
  exact hm
theorem SecondEncoder18Double4 : doubledFactor ((word 1603485305 0 0 0 0 0 0 0)) 1 = (word 1193549468 0 0 0 0 0 0 0) := by
  have h : doubledFactor (1603485305 : ZMod AspisCircleGroupOrder.P) 1 = 1193549468 := doubled_cell _ _ (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (5142330246701886049) 1193549468 2147483647).mpr (by norm_num))
  have hm := congrArg (algebraMap (ZMod AspisCircleGroupOrder.P) WideExact) h
  rw [NaturalEmbedding.map_doubledFactor] at hm
  rw [show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (1603485305:ZMod AspisCircleGroupOrder.P) = (word 1603485305 0 0 0 0 0 0 0) from embedded_scalar_word 1603485305,show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (1193549468:ZMod AspisCircleGroupOrder.P) = (word 1193549468 0 0 0 0 0 0 0) from embedded_scalar_word 1193549468] at hm
  exact hm
theorem SecondEncoder18Double5 : doubledFactor ((word 1193549468 0 0 0 0 0 0 0)) 1 = (word 505812588 0 0 0 0 0 0 0) := by
  have h : doubledFactor (1193549468 : ZMod AspisCircleGroupOrder.P) 1 = 505812588 := doubled_cell _ _ (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2849120665126166047) 505812588 2147483647).mpr (by norm_num))
  have hm := congrArg (algebraMap (ZMod AspisCircleGroupOrder.P) WideExact) h
  rw [NaturalEmbedding.map_doubledFactor] at hm
  rw [show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (1193549468:ZMod AspisCircleGroupOrder.P) = (word 1193549468 0 0 0 0 0 0 0) from embedded_scalar_word 1193549468,show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (505812588:ZMod AspisCircleGroupOrder.P) = (word 505812588 0 0 0 0 0 0 0) from embedded_scalar_word 505812588] at hm
  exact hm
theorem SecondEncoder18Twice0 : doubledFactor (word 990614993 0 0 0 0 0 0 0) 2 = (word 925115821 0 0 0 0 0 0 0) := by
  rw [show (2:Nat) = 1+1 from rfl,AspisV5FriNaturalBasisRadix4.doubledFactor_add,SecondEncoder18Double0,SecondEncoder18Double1]
theorem SecondEncoder18Twice2 : doubledFactor (word 925115821 0 0 0 0 0 0 0) 2 = (word 1603485305 0 0 0 0 0 0 0) := by
  rw [show (2:Nat) = 1+1 from rfl,AspisV5FriNaturalBasisRadix4.doubledFactor_add,SecondEncoder18Double2,SecondEncoder18Double3]
theorem SecondEncoder18Twice4 : doubledFactor (word 1603485305 0 0 0 0 0 0 0) 2 = (word 505812588 0 0 0 0 0 0 0) := by
  rw [show (2:Nat) = 1+1 from rfl,AspisV5FriNaturalBasisRadix4.doubledFactor_add,SecondEncoder18Double4,SecondEncoder18Double5]
theorem SecondEncoder18N2_0Even : (word 1213667367 813612957 1407149891 1066313972 1402109752 1212378485 230946242 1892204200) + (word 1603485305 0 0 0 0 0 0 0) * (word 751593879 808070751 1584866399 35810466 1361495387 1063123509 215986458 1841095909) = (word 1118818691 825058018 1058320920 415317690 1737159127 84355857 837667755 1257231174) := by
  exact scalar_horner_cells 1603485305 1213667367 813612957 1407149891 1066313972 1402109752 1212378485 230946242 1892204200 751593879 808070751 1584866399 35810466 1361495387 1063123509 215986458 1841095909 1118818691 825058018 1058320920 415317690 1737159127 84355857 837667755 1257231174
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1205169741518115462) 1118818691 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1295729575442427012) 825058018 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2541309982591916586) 1058320920 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (57421557062516102) 415317690 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2183137847281897787) 1737159127 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1704702925293913730) 84355857 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (346331111712945932) 837667755 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2952170237069321445) 1257231174 2147483647).mpr (by norm_num))
theorem SecondEncoder18N2_0Odd : (word 965491571 1577915901 90082722 1860944331 981936563 583530391 400888017 390354927) + (word 1603485305 0 0 0 0 0 0 0) * (word 1302875526 934732730 698845500 1146617063 597313715 1779758593 1722077052 1102277409) = (word 684561027 1913493798 2035889556 812591382 846026451 1259147902 2061733834 218478121) := by
  exact scalar_horner_cells 1603485305 965491571 1577915901 90082722 1860944331 981936563 583530391 400888017 390354927 1302875526 934732730 698845500 1146617063 597313715 1779758593 1722077052 1102277409 684561027 1913493798 2035889556 812591382 846026451 1259147902 2061733834 218478121
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2089141761150637001) 684561027 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1498830198235448551) 1913493798 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1120588489805460222) 2035889556 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1838583612843703546) 812591382 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (957783765459394638) 846026451 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2853816750906506256) 1259147902 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2761325247360608877) 2061733834 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1767485627755329672) 218478121 2147483647).mpr (by norm_num))
theorem SecondEncoder18N2_0Join : (word 1118818691 825058018 1058320920 415317690 1737159127 84355857 837667755 1257231174) + (word 1193549468 0 0 0 0 0 0 0) * (word 684561027 1913493798 2035889556 812591382 846026451 1259147902 2061733834 218478121) = (word 1027210799 472179735 2113563164 525479877 1225487716 2123866554 1109917161 1774483973) := by
  exact scalar_horner_cells 1193549468 1118818691 825058018 1058320920 415317690 1737159127 84355857 837667755 1257231174 684561027 1913493798 2035889556 812591382 846026451 1259147902 2061733834 218478121 1027210799 472179735 2113563164 525479877 1225487716 2123866554 1109917161 1774483973
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (817057450708202327) 1027210799 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2283849505449257482) 472179735 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2429934897528877128) 2113563164 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (969868012102802466) 525479877 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1009774422242137195) 1225487716 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1502855308649771993) 2123866554 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2460781321565968067) 1109917161 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (260764446346420802) 1774483973 2147483647).mpr (by norm_num))
theorem SecondEncoder18N2_0 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨0+16*j.val,by omega⟩) (word 1603485305 0 0 0 0 0 0 0) = (word 1027210799 472179735 2113563164 525479877 1225487716 2123866554 1109917161 1774483973) := by
  rw [natural_eval_four (n := 1),SecondEncoder18Double4,SecondEncoder18Twice4]
  have hl0 : laneCoefficients 1 0 (fun j : Fin 4 => FinalMessageValues ⟨0+16*j.val,by omega⟩) = (fun j : Fin 1 => FinalMessageValues ⟨0+64*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 0+16*(4*j.val+0) = 0+64*j.val
    omega
  rw [hl0]
  rw [natural_eval_one]
  simp only [Fin.val_zero,Nat.mul_zero,Nat.add_zero]
  rw [final_coordinate00]
  have hl1 : laneCoefficients 1 1 (fun j : Fin 4 => FinalMessageValues ⟨0+16*j.val,by omega⟩) = (fun j : Fin 1 => FinalMessageValues ⟨16+64*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 0+16*(4*j.val+1) = 16+64*j.val
    omega
  rw [hl1]
  rw [natural_eval_one]
  simp only [Fin.val_zero,Nat.mul_zero,Nat.add_zero]
  rw [final_coordinate16]
  have hl2 : laneCoefficients 1 2 (fun j : Fin 4 => FinalMessageValues ⟨0+16*j.val,by omega⟩) = (fun j : Fin 1 => FinalMessageValues ⟨32+64*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 0+16*(4*j.val+2) = 32+64*j.val
    omega
  rw [hl2]
  rw [natural_eval_one]
  simp only [Fin.val_zero,Nat.mul_zero,Nat.add_zero]
  rw [final_coordinate32]
  have hl3 : laneCoefficients 1 3 (fun j : Fin 4 => FinalMessageValues ⟨0+16*j.val,by omega⟩) = (fun j : Fin 1 => FinalMessageValues ⟨48+64*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 0+16*(4*j.val+3) = 48+64*j.val
    omega
  rw [hl3]
  rw [natural_eval_one]
  simp only [Fin.val_zero,Nat.mul_zero,Nat.add_zero]
  rw [final_coordinate48]
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1193549468 0 0 0 0 0 0 0)*b) SecondEncoder18N2_0Even SecondEncoder18N2_0Odd) SecondEncoder18N2_0Join
theorem SecondEncoder18N2_4Even : (word 826798254 1904578664 1291927052 1994897758 289426841 727445281 869799204 1927009626) + (word 1603485305 0 0 0 0 0 0 0) * (word 1427230089 1648723266 2446663 1517011596 2000549500 628428508 932028528 208088860) = (word 1386829554 116272464 976133848 987534290 1433992833 26555612 477040363 1197521691) := by
  exact scalar_horner_cells 1603485305 826798254 1904578664 1291927052 1994897758 289426841 727445281 869799204 1927009626 1427230089 1648723266 2446663 1517011596 2000549500 628428508 932028528 208088860 1386829554 116272464 976133848 987534290 1433992833 26555612 477040363 1197521691
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2288542475392140399) 1386829554 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2643703530947184794) 116272464 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3923189458714267) 976133848 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2432505803695494538) 987534290 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3207851725464524341) 1433992833 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1007675878548520221) 26555612 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1494494049358580244) 477040363 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (333667431071211926) 1197521691 2147483647).mpr (by norm_num))
theorem SecondEncoder18N2_4Odd : (word 97059888 1029978200 684868367 976842103 2067396965 1332387641 1084141282 1404862811) + (word 1603485305 0 0 0 0 0 0 0) * (word 1258828241 1939959230 1850357758 1336006516 73321534 1793716322 799233515 500617635) = (word 1522701050 1505095277 2125083324 251139055 1314711882 911185613 35928975 1760285762) := by
  exact scalar_horner_cells 1603485305 97059888 1029978200 684868367 976842103 2067396965 1332387641 1084141282 1404862811 1258828241 1939959230 1850357758 1336006516 73321534 1793716322 799233515 500617635 1522701050 1505095277 2125083324 251139055 1314711882 911185613 35928975 1760285762
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2018512586059558393) 1522701050 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3110696118634093350) 1505095277 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2967021474630614557) 2125083324 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2142266816767089483) 251139055 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (117570004376454835) 1314711882 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2876197764998035851) 911185613 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1281559197650138357) 35928975 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (802733022551216486) 1760285762 2147483647).mpr (by norm_num))
theorem SecondEncoder18N2_4Join : (word 1386829554 116272464 976133848 987534290 1433992833 26555612 477040363 1197521691) + (word 1193549468 0 0 0 0 0 0 0) * (word 1522701050 1505095277 2125083324 251139055 1314711882 911185613 35928975 1760285762) = (word 571325759 2011986075 1756215221 189566943 2036562399 465869005 868929484 999176827) := by
  exact scalar_horner_cells 1193549468 1386829554 116272464 976133848 987534290 1433992833 26555612 477040363 1197521691 1522701050 1505095277 2125083324 251139055 1314711882 911185613 35928975 1760285762 571325759 2011986075 1756215221 189566943 2036562399 465869005 868929484 999176827
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1817419029537370954) 571325759 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1796405667268935100) 2011986075 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2536392071792005480) 1756215221 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (299746886476807030) 189566943 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1569173668768371609) 2036562399 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1087545103671959496) 465869005 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (42883009474075663) 868929484 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2100988135960596307) 999176827 2147483647).mpr (by norm_num))
theorem SecondEncoder18N2_4 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨4+16*j.val,by omega⟩) (word 1603485305 0 0 0 0 0 0 0) = (word 571325759 2011986075 1756215221 189566943 2036562399 465869005 868929484 999176827) := by
  rw [natural_eval_four (n := 1),SecondEncoder18Double4,SecondEncoder18Twice4]
  have hl0 : laneCoefficients 1 0 (fun j : Fin 4 => FinalMessageValues ⟨4+16*j.val,by omega⟩) = (fun j : Fin 1 => FinalMessageValues ⟨4+64*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 4+16*(4*j.val+0) = 4+64*j.val
    omega
  rw [hl0]
  rw [natural_eval_one]
  simp only [Fin.val_zero,Nat.mul_zero,Nat.add_zero]
  rw [final_coordinate04]
  have hl1 : laneCoefficients 1 1 (fun j : Fin 4 => FinalMessageValues ⟨4+16*j.val,by omega⟩) = (fun j : Fin 1 => FinalMessageValues ⟨20+64*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 4+16*(4*j.val+1) = 20+64*j.val
    omega
  rw [hl1]
  rw [natural_eval_one]
  simp only [Fin.val_zero,Nat.mul_zero,Nat.add_zero]
  rw [final_coordinate20]
  have hl2 : laneCoefficients 1 2 (fun j : Fin 4 => FinalMessageValues ⟨4+16*j.val,by omega⟩) = (fun j : Fin 1 => FinalMessageValues ⟨36+64*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 4+16*(4*j.val+2) = 36+64*j.val
    omega
  rw [hl2]
  rw [natural_eval_one]
  simp only [Fin.val_zero,Nat.mul_zero,Nat.add_zero]
  rw [final_coordinate36]
  have hl3 : laneCoefficients 1 3 (fun j : Fin 4 => FinalMessageValues ⟨4+16*j.val,by omega⟩) = (fun j : Fin 1 => FinalMessageValues ⟨52+64*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 4+16*(4*j.val+3) = 52+64*j.val
    omega
  rw [hl3]
  rw [natural_eval_one]
  simp only [Fin.val_zero,Nat.mul_zero,Nat.add_zero]
  rw [final_coordinate52]
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1193549468 0 0 0 0 0 0 0)*b) SecondEncoder18N2_4Even SecondEncoder18N2_4Odd) SecondEncoder18N2_4Join
theorem SecondEncoder18N2_8Even : (word 40985726 2077261552 815186184 1221210842 1266598038 1679999064 600855812 1700107522) + (word 1603485305 0 0 0 0 0 0 0) * (word 2032020984 1186504707 368739285 347985122 1258351098 1129109443 119468654 1066674864) = (word 1487857818 1398553514 245685499 995446222 1344723216 1139763391 211990516 1463647506) := by
  exact scalar_horner_cells 1603485305 40985726 2077261552 815186184 1221210842 1266598038 1679999064 600855812 1700107522 2032020984 1186504707 368739285 347985122 1258351098 1129109443 119468654 1066674864 1487857818 1398553514 245685499 995446222 1344723216 1139763391 211990516 1463647506
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3258315787336625846) 1487857818 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1902542864065092187) 1398553514 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (591268025688893109) 245685499 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (557989030706843052) 995446222 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2017747495440212928) 1344723216 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1810510401267234179) 1139763391 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (191566231697985282) 211990516 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1710397471336981042) 1463647506 2147483647).mpr (by norm_num))
theorem SecondEncoder18N2_8Odd : (word 304505542 569595373 1126667917 1742760777 2052679802 970299213 2121408984 1852620772) + (word 1603485305 0 0 0 0 0 0 0) * (word 750890526 2056811945 1172644005 256225607 1486534926 1124832238 110081123 294948549) = (word 1619144308 588713743 2018209797 820818665 192874081 769384091 1020105410 1534553128) := by
  exact scalar_horner_cells 1603485305 304505542 569595373 1126667917 1742760777 2052679802 970299213 2121408984 1852620772 750890526 2056811945 1172644005 256225607 1486534926 1124832238 110081123 294948549 1619144308 588713743 2018209797 820818665 192874081 769384091 1020105410 1534553128
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1204041924409225972) 1619144308 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3298067729525563598) 588713743 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1880317431140514442) 2018209797 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (410853997331965912) 820818665 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2383636911262942232) 192874081 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1803651965193561803) 769384091 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (176513465209806499) 1020105410 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (472945665905193217) 1534553128 2147483647).mpr (by norm_num))
theorem SecondEncoder18N2_8Join : (word 1487857818 1398553514 245685499 995446222 1344723216 1139763391 211990516 1463647506) + (word 1193549468 0 0 0 0 0 0 0) * (word 1619144308 588713743 2018209797 820818665 192874081 769384091 1020105410 1534553128) = (word 1399341248 1137302537 441286694 729725773 123063856 1581916027 1143869935 321266407) := by
  exact scalar_horner_cells 1193549468 1487857818 1398553514 245685499 995446222 1344723216 1139763391 211990516 1463647506 1619144308 588713743 2018209797 820818665 192874081 769384091 1020105410 1534553128 1399341248 1137302537 441286694 729725773 123063856 1581916027 1143869935 321266407
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1932528828916485962) 1399341248 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (702658976160492238) 1137302537 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2408833229767423495) 441286694 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (979687681930666442) 729725773 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (230204758113262124) 123063856 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (918297973640476979) 1581916027 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1217546269621412396) 1143869935 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1831565071005783410) 321266407 2147483647).mpr (by norm_num))
theorem SecondEncoder18N2_8 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨8+16*j.val,by omega⟩) (word 1603485305 0 0 0 0 0 0 0) = (word 1399341248 1137302537 441286694 729725773 123063856 1581916027 1143869935 321266407) := by
  rw [natural_eval_four (n := 1),SecondEncoder18Double4,SecondEncoder18Twice4]
  have hl0 : laneCoefficients 1 0 (fun j : Fin 4 => FinalMessageValues ⟨8+16*j.val,by omega⟩) = (fun j : Fin 1 => FinalMessageValues ⟨8+64*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 8+16*(4*j.val+0) = 8+64*j.val
    omega
  rw [hl0]
  rw [natural_eval_one]
  simp only [Fin.val_zero,Nat.mul_zero,Nat.add_zero]
  rw [final_coordinate08]
  have hl1 : laneCoefficients 1 1 (fun j : Fin 4 => FinalMessageValues ⟨8+16*j.val,by omega⟩) = (fun j : Fin 1 => FinalMessageValues ⟨24+64*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 8+16*(4*j.val+1) = 24+64*j.val
    omega
  rw [hl1]
  rw [natural_eval_one]
  simp only [Fin.val_zero,Nat.mul_zero,Nat.add_zero]
  rw [final_coordinate24]
  have hl2 : laneCoefficients 1 2 (fun j : Fin 4 => FinalMessageValues ⟨8+16*j.val,by omega⟩) = (fun j : Fin 1 => FinalMessageValues ⟨40+64*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 8+16*(4*j.val+2) = 40+64*j.val
    omega
  rw [hl2]
  rw [natural_eval_one]
  simp only [Fin.val_zero,Nat.mul_zero,Nat.add_zero]
  rw [final_coordinate40]
  have hl3 : laneCoefficients 1 3 (fun j : Fin 4 => FinalMessageValues ⟨8+16*j.val,by omega⟩) = (fun j : Fin 1 => FinalMessageValues ⟨56+64*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 8+16*(4*j.val+3) = 56+64*j.val
    omega
  rw [hl3]
  rw [natural_eval_one]
  simp only [Fin.val_zero,Nat.mul_zero,Nat.add_zero]
  rw [final_coordinate56]
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1193549468 0 0 0 0 0 0 0)*b) SecondEncoder18N2_8Even SecondEncoder18N2_8Odd) SecondEncoder18N2_8Join
theorem SecondEncoder18N2_12Even : (word 791729310 1099013888 1545474896 546014370 1055382302 600854957 2017071000 1058194325) + (word 1603485305 0 0 0 0 0 0 0) * (word 770888467 789102194 1194338439 133011904 1639320894 179525265 1889270345 1780791738) = (word 424494733 1733809978 1063161665 2051090235 1790486020 768328612 462510068 1249440851) := by
  exact scalar_horner_cells 1603485305 791729310 1099013888 1545474896 546014370 1055382302 600854957 2017071000 1058194325 770888467 789102194 1194338439 133011904 1639320894 179525265 1889270345 1780791738 424494733 1733809978 1063161665 2051090235 1790486020 768328612 462510068 1249440851
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1236108329420206745) 424494733 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1265313773321273058) 1733809978 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1915104137678613791) 1063161665 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (213282634000085090) 2051090235 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2628626964763844972) 1790486020 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (287866124904585782) 768328612 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3029417237396851225) 462510068 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2855473384206604415) 1249440851 2147483647).mpr (by norm_num))
theorem SecondEncoder18N2_12Odd : (word 878102572 1824698862 588449883 976673936 1935660151 432607327 1589278674 1719400223) + (word 1603485305 0 0 0 0 0 0 0) * (word 1048225283 566912653 422006833 857647012 404532783 1625677519 1380713545 1934286288) = (word 266592295 963995552 1509878389 363159464 1394315434 480023773 2014331641 1797087056) := by
  exact scalar_horner_cells 1603485305 878102572 1824698862 588449883 976673936 1935660151 432607327 1589278674 1719400223 1048225283 566912653 422006833 857647012 404532783 1625677519 1380713545 1934286288 266592295 963995552 1509878389 363159464 1394315434 480023773 2014331641 1797087056
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1680813838498068887) 266592295 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (909036110128763027) 963995552 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (676681755913538948) 1509878389 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1375224381595832596) 363159464 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (648662374866913966) 1394315434 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2606750012817965622) 480023773 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2213953881411234899) 2014331641 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3101599640190398063) 1797087056 2147483647).mpr (by norm_num))
theorem SecondEncoder18N2_12Join : (word 424494733 1733809978 1063161665 2051090235 1790486020 768328612 462510068 1249440851) + (word 1193549468 0 0 0 0 0 0 0) * (word 266592295 963995552 1509878389 363159464 1394315434 480023773 2014331641 1797087056) = (word 1539265162 1064768248 329773010 602208347 1989244795 1084444100 1779579935 1414720978) := by
  exact scalar_horner_cells 1193549468 424494733 1733809978 1063161665 2051090235 1790486020 768328612 462510068 1249440851 266592295 963995552 1509878389 363159464 1394315434 480023773 2014331641 1797087056 1539265162 1064768248 329773010 602208347 1989244795 1084444100 1779579935 1414720978
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (318191092294643793) 1539265162 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1150576379977776314) 1064768248 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1802114548998808717) 329773010 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (433448787107455387) 602208347 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1664184446265375132) 1989244795 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (572932119659831376) 1084444100 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2404204458953627056) 1779579935 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2144912300887927059) 1414720978 2147483647).mpr (by norm_num))
theorem SecondEncoder18N2_12 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨12+16*j.val,by omega⟩) (word 1603485305 0 0 0 0 0 0 0) = (word 1539265162 1064768248 329773010 602208347 1989244795 1084444100 1779579935 1414720978) := by
  rw [natural_eval_four (n := 1),SecondEncoder18Double4,SecondEncoder18Twice4]
  have hl0 : laneCoefficients 1 0 (fun j : Fin 4 => FinalMessageValues ⟨12+16*j.val,by omega⟩) = (fun j : Fin 1 => FinalMessageValues ⟨12+64*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 12+16*(4*j.val+0) = 12+64*j.val
    omega
  rw [hl0]
  rw [natural_eval_one]
  simp only [Fin.val_zero,Nat.mul_zero,Nat.add_zero]
  rw [final_coordinate12]
  have hl1 : laneCoefficients 1 1 (fun j : Fin 4 => FinalMessageValues ⟨12+16*j.val,by omega⟩) = (fun j : Fin 1 => FinalMessageValues ⟨28+64*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 12+16*(4*j.val+1) = 28+64*j.val
    omega
  rw [hl1]
  rw [natural_eval_one]
  simp only [Fin.val_zero,Nat.mul_zero,Nat.add_zero]
  rw [final_coordinate28]
  have hl2 : laneCoefficients 1 2 (fun j : Fin 4 => FinalMessageValues ⟨12+16*j.val,by omega⟩) = (fun j : Fin 1 => FinalMessageValues ⟨44+64*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 12+16*(4*j.val+2) = 44+64*j.val
    omega
  rw [hl2]
  rw [natural_eval_one]
  simp only [Fin.val_zero,Nat.mul_zero,Nat.add_zero]
  rw [final_coordinate44]
  have hl3 : laneCoefficients 1 3 (fun j : Fin 4 => FinalMessageValues ⟨12+16*j.val,by omega⟩) = (fun j : Fin 1 => FinalMessageValues ⟨60+64*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 12+16*(4*j.val+3) = 60+64*j.val
    omega
  rw [hl3]
  rw [natural_eval_one]
  simp only [Fin.val_zero,Nat.mul_zero,Nat.add_zero]
  rw [final_coordinate60]
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1193549468 0 0 0 0 0 0 0)*b) SecondEncoder18N2_12Even SecondEncoder18N2_12Odd) SecondEncoder18N2_12Join
theorem SecondEncoder18N1_0Even : (word 1027210799 472179735 2113563164 525479877 1225487716 2123866554 1109917161 1774483973) + (word 925115821 0 0 0 0 0 0 0) * (word 571325759 2011986075 1756215221 189566943 2036562399 465869005 868929484 999176827) = (word 1902412278 1255556471 1014557961 2081733413 1921585706 1079170659 893299800 2001319117) := by
  exact scalar_horner_cells 925115821 1027210799 472179735 2113563164 525479877 1225487716 2123866554 1109917161 1774483973 571325759 2011986075 1756215221 189566943 2036562399 465869005 868929484 999176827 1902412278 1255556471 1014557961 2081733413 1921585706 1079170659 893299800 2001319117
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (528542499622943938) 1902412278 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1861320150086372310) 1255556471 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1624702488141674605) 1014557961 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (175371378633385080) 2081733413 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1884056096994102295) 1921585706 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (430982789162894659) 1079170659 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (803860414091683525) 893299800 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (924354292408763940) 2001319117 2147483647).mpr (by norm_num))
theorem SecondEncoder18N1_0Odd : (word 1399341248 1137302537 441286694 729725773 123063856 1581916027 1143869935 321266407) + (word 925115821 0 0 0 0 0 0 0) * (word 1539265162 1064768248 329773010 602208347 1989244795 1084444100 1779579935 1414720978) = (word 1670322250 1798740979 141795617 241319290 457724022 1313566030 1614739473 1064019494) := by
  exact scalar_horner_cells 925115821 1399341248 1137302537 441286694 729725773 123063856 1581916027 1143869935 321266407 1539265162 1064768248 329773010 602208347 1989244795 1084444100 1779579935 1414720978 1670322250 1798740979 141795617 241319290 457724022 1313566030 1614739473 1064019494
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1423998555479669250) 1670322250 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (985033953060554145) 1798740979 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (305078229331077904) 141795617 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (557112470077683660) 241319290 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1840281831819465551) 457724022 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1003236395482022127) 1313566030 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1646317553746521570) 1614739473 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1308780759369659345) 1064019494 2147483647).mpr (by norm_num))
theorem SecondEncoder18N1_0Join : (word 1902412278 1255556471 1014557961 2081733413 1921585706 1079170659 893299800 2001319117) + (word 401154813 0 0 0 0 0 0 0) * (word 1670322250 1798740979 141795617 241319290 457724022 1313566030 1614739473 1064019494) = (word 721183527 1505149274 297973861 739216006 1580134997 838885585 283096231 523030401) := by
  exact scalar_horner_cells 401154813 1902412278 1255556471 1014557961 2081733413 1921585706 1079170659 893299800 2001319117 1670322250 1798740979 141795617 241319290 457724022 1313566030 1614739473 1064019494 721183527 1505149274 297973861 739216006 1580134997 838885585 283096231 523030401
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (670057811750901528) 721183527 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (721573602321738398) 1505149274 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (56881995236412582) 297973861 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (96806396734976183) 739216006 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (183618196372603592) 1580134997 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (526943336206973049) 838885585 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (647760512228333349) 283096231 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (426836543145243739) 523030401 2147483647).mpr (by norm_num))
theorem SecondEncoder18N1_0 : naturalEval (fun j : Fin 16 => FinalMessageValues ⟨0+4*j.val,by omega⟩) (word 925115821 0 0 0 0 0 0 0) = (word 721183527 1505149274 297973861 739216006 1580134997 838885585 283096231 523030401) := by
  rw [natural_eval_four (n := 4),SecondEncoder18Double2,SecondEncoder18Twice2]
  have hl0 : laneCoefficients 4 0 (fun j : Fin 16 => FinalMessageValues ⟨0+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨0+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 0+4*(4*j.val+0) = 0+16*j.val
    omega
  rw [hl0]
  rw [SecondEncoder18N2_0]
  have hl1 : laneCoefficients 4 1 (fun j : Fin 16 => FinalMessageValues ⟨0+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨4+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 0+4*(4*j.val+1) = 4+16*j.val
    omega
  rw [hl1]
  rw [SecondEncoder18N2_4]
  have hl2 : laneCoefficients 4 2 (fun j : Fin 16 => FinalMessageValues ⟨0+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨8+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 0+4*(4*j.val+2) = 8+16*j.val
    omega
  rw [hl2]
  rw [SecondEncoder18N2_8]
  have hl3 : laneCoefficients 4 3 (fun j : Fin 16 => FinalMessageValues ⟨0+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨12+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 0+4*(4*j.val+3) = 12+16*j.val
    omega
  rw [hl3]
  rw [SecondEncoder18N2_12]
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 401154813 0 0 0 0 0 0 0)*b) SecondEncoder18N1_0Even SecondEncoder18N1_0Odd) SecondEncoder18N1_0Join
theorem SecondEncoder18N2_1Even : (word 2002895451 953660078 557004559 920382345 1892417994 1292801089 1711431510 1448758410) + (word 1603485305 0 0 0 0 0 0 0) * (word 1240286347 673037698 1145852876 1041509897 748559103 1277064078 817980808 343424958) = (word 119862656 275118467 1790276010 1712406382 349057461 1825554498 830598112 1308835006) := by
  exact scalar_horner_cells 1603485305 2002895451 953660078 557004559 920382345 1892417994 1292801089 1711431510 1448758410 1240286347 673037698 1145852876 1041509897 748559103 1277064078 817980808 343424958 119862656 275118467 1790276010 1712406382 349057461 1825554498 830598112 1308835006
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1988780933409526286) 119862656 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1079206059407687968) 275118467 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1837358248914991739) 1790276010 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1670045815771945930) 1712406382 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1200303523476899409) 349057461 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2047753483909174879) 1825554498 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1311620207111457950) 830598112 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (550676874972000600) 1308835006 2147483647).mpr (by norm_num))
theorem SecondEncoder18N2_1Odd : (word 1472111981 135957766 700456534 1921974776 1274128909 1677442717 949319292 707987642) + (word 1603485305 0 0 0 0 0 0 0) * (word 586924800 1377695922 325141626 1964622932 1501305823 1360114342 938685863 1726292752) = (word 1830218076 872868412 131433469 1224014370 725149017 1786234767 53748444 704833711) := by
  exact scalar_horner_cells 1603485305 1472111981 135957766 700456534 1921974776 1274128909 1677442717 949319292 707987642 586924800 1377695922 325141626 1964622932 1501305823 1360114342 938685863 1726292752 1830218076 872868412 131433469 1224014370 725149017 1786234767 53748444 704833711
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (941125293412175981) 1830218076 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2209115165821383976) 872868412 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (521359820035262464) 131433469 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3150244003249989036) 1224014370 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2407321826765559924) 725149017 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2180923362194187027) 1786234767 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1505168988281062507) 53748444 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2768085060667997002) 704833711 2147483647).mpr (by norm_num))
theorem SecondEncoder18N2_1Join : (word 119862656 275118467 1790276010 1712406382 349057461 1825554498 830598112 1308835006) + (word 1193549468 0 0 0 0 0 0 0) * (word 1830218076 872868412 131433469 1224014370 725149017 1786234767 53748444 704833711) = (word 1107652489 1164591715 1966615289 1409163582 501490559 1266194750 773113012 402850129) := by
  exact scalar_horner_cells 1193549468 119862656 275118467 1790276010 1712406382 349057461 1825554498 830598112 1308835006 1830218076 872868412 131433469 1224014370 725149017 1786234767 53748444 704833711 1107652489 1164591715 1966615289 1409163582 501490559 1266194750 773113012 402850129
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2184455811053646224) 1107652489 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1041811629051723283) 1164591715 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (156872348792620502) 1966615289 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1460921701850261542) 1409163582 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (865501223810130417) 501490559 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2131959557701508454) 1266194750 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (64151427572625904) 773113012 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (841253902101350754) 402850129 2147483647).mpr (by norm_num))
theorem SecondEncoder18N2_1 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨1+16*j.val,by omega⟩) (word 1603485305 0 0 0 0 0 0 0) = (word 1107652489 1164591715 1966615289 1409163582 501490559 1266194750 773113012 402850129) := by
  rw [natural_eval_four (n := 1),SecondEncoder18Double4,SecondEncoder18Twice4]
  have hl0 : laneCoefficients 1 0 (fun j : Fin 4 => FinalMessageValues ⟨1+16*j.val,by omega⟩) = (fun j : Fin 1 => FinalMessageValues ⟨1+64*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 1+16*(4*j.val+0) = 1+64*j.val
    omega
  rw [hl0]
  rw [natural_eval_one]
  simp only [Fin.val_zero,Nat.mul_zero,Nat.add_zero]
  rw [final_coordinate01]
  have hl1 : laneCoefficients 1 1 (fun j : Fin 4 => FinalMessageValues ⟨1+16*j.val,by omega⟩) = (fun j : Fin 1 => FinalMessageValues ⟨17+64*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 1+16*(4*j.val+1) = 17+64*j.val
    omega
  rw [hl1]
  rw [natural_eval_one]
  simp only [Fin.val_zero,Nat.mul_zero,Nat.add_zero]
  rw [final_coordinate17]
  have hl2 : laneCoefficients 1 2 (fun j : Fin 4 => FinalMessageValues ⟨1+16*j.val,by omega⟩) = (fun j : Fin 1 => FinalMessageValues ⟨33+64*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 1+16*(4*j.val+2) = 33+64*j.val
    omega
  rw [hl2]
  rw [natural_eval_one]
  simp only [Fin.val_zero,Nat.mul_zero,Nat.add_zero]
  rw [final_coordinate33]
  have hl3 : laneCoefficients 1 3 (fun j : Fin 4 => FinalMessageValues ⟨1+16*j.val,by omega⟩) = (fun j : Fin 1 => FinalMessageValues ⟨49+64*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 1+16*(4*j.val+3) = 49+64*j.val
    omega
  rw [hl3]
  rw [natural_eval_one]
  simp only [Fin.val_zero,Nat.mul_zero,Nat.add_zero]
  rw [final_coordinate49]
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1193549468 0 0 0 0 0 0 0)*b) SecondEncoder18N2_1Even SecondEncoder18N2_1Odd) SecondEncoder18N2_1Join
theorem SecondEncoder18N2_5Even : (word 701766016 1786921711 929497062 45896138 1452004862 952601227 536486153 158584055) + (word 1603485305 0 0 0 0 0 0 0) * (word 1365805159 507202732 734531367 1262848629 1131543424 67322234 1552721576 1738479331) = (word 1043578676 41021951 699888564 310791284 1865475065 1245319552 1046769877 971562630) := by
  exact scalar_horner_cells 1603485305 701766016 1786921711 929497062 45896138 1452004862 952601227 536486153 158584055 1365805159 507202732 734531367 1262848629 1131543424 67322234 1552721576 1738479331 1043578676 41021951 699888564 310791284 1865475065 1245319552 1046769877 971562630
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2190048502651454511) 1043578676 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (813292129204774971) 41021951 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1177810253975558997) 699888564 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2024959219086792983) 310791284 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1814413253805389182) 1865475065 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (107950213871372597) 1245319552 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2489766230408926833) 1046769877 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2787626060463315010) 971562630 2147483647).mpr (by norm_num))
theorem SecondEncoder18N2_5Odd : (word 1699573066 1829985965 1037842756 1048156995 495356252 1641777978 2106411162 827264285) + (word 1603485305 0 0 0 0 0 0 0) * (word 1580943388 847150595 933493053 1665921149 192178774 494935171 1063671361 2136126097) = (word 1564061726 198090633 726434189 1451762306 993866807 1821426645 326741457 502884684) := by
  exact scalar_horner_cells 1603485305 1699573066 1829985965 1037842756 1048156995 495356252 1641777978 2106411162 827264285 1580943388 847150595 933493053 1665921149 192178774 494935171 1063671361 2136126097 1564061726 198090633 726434189 1451762306 993866807 1821426645 326741457 502884684
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2535019492394486406) 1564061726 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1358393532034492440) 198090633 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1496842393842928921) 726434189 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2671280082758372440) 1451762306 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (308155840537272322) 993866807 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (793621275267940133) 1821426645 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1705581398819261267) 326741457 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3425246806993768870) 502884684 2147483647).mpr (by norm_num))
theorem SecondEncoder18N2_5Join : (word 1043578676 41021951 699888564 310791284 1865475065 1245319552 1046769877 971562630) + (word 1193549468 0 0 0 0 0 0 0) * (word 1564061726 198090633 726434189 1451762306 993866807 1821426645 326741457 502884684) = (word 436659122 1608591592 1852412763 1508277707 1849938389 1118784666 1377818492 731168399) := by
  exact scalar_horner_cells 1193549468 1043578676 41021951 699888564 310791284 1865475065 1245319552 1046769877 971562630 1564061726 198090633 726434189 1451762306 993866807 1821426645 326741457 502884684 436659122 1608591592 1852412763 1508277707 1849938389 1118784666 1377818492 731168399
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1866785042030040444) 436659122 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (236430969673955195) 1608591592 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (867035140517850016) 1852412763 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1732750128299544492) 1508277707 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1186229200623183741) 1849938389 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2173962804386094412) 1118784666 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (389982093222664753) 1377818492 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (600217748025110742) 731168399 2147483647).mpr (by norm_num))
theorem SecondEncoder18N2_5 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨5+16*j.val,by omega⟩) (word 1603485305 0 0 0 0 0 0 0) = (word 436659122 1608591592 1852412763 1508277707 1849938389 1118784666 1377818492 731168399) := by
  rw [natural_eval_four (n := 1),SecondEncoder18Double4,SecondEncoder18Twice4]
  have hl0 : laneCoefficients 1 0 (fun j : Fin 4 => FinalMessageValues ⟨5+16*j.val,by omega⟩) = (fun j : Fin 1 => FinalMessageValues ⟨5+64*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 5+16*(4*j.val+0) = 5+64*j.val
    omega
  rw [hl0]
  rw [natural_eval_one]
  simp only [Fin.val_zero,Nat.mul_zero,Nat.add_zero]
  rw [final_coordinate05]
  have hl1 : laneCoefficients 1 1 (fun j : Fin 4 => FinalMessageValues ⟨5+16*j.val,by omega⟩) = (fun j : Fin 1 => FinalMessageValues ⟨21+64*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 5+16*(4*j.val+1) = 21+64*j.val
    omega
  rw [hl1]
  rw [natural_eval_one]
  simp only [Fin.val_zero,Nat.mul_zero,Nat.add_zero]
  rw [final_coordinate21]
  have hl2 : laneCoefficients 1 2 (fun j : Fin 4 => FinalMessageValues ⟨5+16*j.val,by omega⟩) = (fun j : Fin 1 => FinalMessageValues ⟨37+64*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 5+16*(4*j.val+2) = 37+64*j.val
    omega
  rw [hl2]
  rw [natural_eval_one]
  simp only [Fin.val_zero,Nat.mul_zero,Nat.add_zero]
  rw [final_coordinate37]
  have hl3 : laneCoefficients 1 3 (fun j : Fin 4 => FinalMessageValues ⟨5+16*j.val,by omega⟩) = (fun j : Fin 1 => FinalMessageValues ⟨53+64*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 5+16*(4*j.val+3) = 53+64*j.val
    omega
  rw [hl3]
  rw [natural_eval_one]
  simp only [Fin.val_zero,Nat.mul_zero,Nat.add_zero]
  rw [final_coordinate53]
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1193549468 0 0 0 0 0 0 0)*b) SecondEncoder18N2_5Even SecondEncoder18N2_5Odd) SecondEncoder18N2_5Join
theorem SecondEncoder18N2_9Even : (word 1738068416 1038636041 1981653355 1620136026 1954754734 1932749779 1253966448 1154563041) + (word 1603485305 0 0 0 0 0 0 0) * (word 919343220 499620580 1936402594 675935549 1080748348 573538804 1303715547 1571772747) = (word 1636773348 1273768071 1087332236 1745304780 756377950 1640203737 429486793 1700234164) := by
  exact scalar_horner_cells 1603485305 1738068416 1038636041 1981653355 1620136026 1954754734 1932749779 1253966448 1154563041 919343220 499620580 1936402594 675935549 1080748348 573538804 1303715547 1571772747 1636773348 1273768071 1087332236 1745304780 756377950 1640203737 429486793 1700234164
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1474153345259450516) 1636773348 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (801134259144212941) 1273768071 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3104993106024534525) 1087332236 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1083852721568743471) 1745304780 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1732964096375780874) 756377950 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (919661045994024999) 1640203737 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2090488722768503283) 429486793 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2520314503768545876) 1700234164 2147483647).mpr (by norm_num))
theorem SecondEncoder18N2_9Odd : (word 3437992 831071894 2089413953 1804944823 557041174 557859801 1525194956 653704742) + (word 1603485305 0 0 0 0 0 0 0) * (word 1872533969 1705733611 332232435 260704632 1979911412 1286223411 2039816679 1787653285) = (word 1674798572 1661613245 617104902 899752595 2046951969 1549517075 2080974017 829265714) := by
  exact scalar_horner_cells 1603485305 3437992 831071894 2089413953 1804944823 557041174 557859801 1525194956 653704742 1872533969 1705733611 332232435 260704632 1979911412 1286223411 2039816679 1787653285 1674798572 1661613245 617104902 899752595 2046951969 1549517075 2080974017 829265714
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3002580702408263537) 1674798572 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2735118780314158249) 1661613245 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (532729829456281628) 617104902 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (418036048162377583) 899752595 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3174758854900841834) 2046951969 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2062440339043335156) 1549517075 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3270816071195597051) 2080974017 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2866475773586181667) 829265714 2147483647).mpr (by norm_num))
theorem SecondEncoder18N2_9Join : (word 1636773348 1273768071 1087332236 1745304780 756377950 1640203737 429486793 1700234164) + (word 1193549468 0 0 0 0 0 0 0) * (word 1674798572 1661613245 617104902 899752595 2046951969 1549517075 2080974017 829265714) = (word 2097045393 1693584770 978859819 935332787 2046959206 156130411 948865284 408436399) := by
  exact scalar_horner_cells 1193549468 1636773348 1273768071 1087332236 1745304780 756377950 1640203737 429486793 1700234164 1674798572 1661613245 617104902 899752595 2046951969 1549517075 2080974017 829265714 2097045393 1693584770 978859819 935332787 2046959206 156130411 948865284 408436399
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1998954946254533044) 2097045393 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1983217605865271731) 1693584770 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (736545228569624372) 978859819 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1073899232839174240) 935332787 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2443138434377880442) 2046959206 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1849425282163369837) 156130411 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2483745431341659749) 948865284 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (989769653475574316) 408436399 2147483647).mpr (by norm_num))
theorem SecondEncoder18N2_9 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨9+16*j.val,by omega⟩) (word 1603485305 0 0 0 0 0 0 0) = (word 2097045393 1693584770 978859819 935332787 2046959206 156130411 948865284 408436399) := by
  rw [natural_eval_four (n := 1),SecondEncoder18Double4,SecondEncoder18Twice4]
  have hl0 : laneCoefficients 1 0 (fun j : Fin 4 => FinalMessageValues ⟨9+16*j.val,by omega⟩) = (fun j : Fin 1 => FinalMessageValues ⟨9+64*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 9+16*(4*j.val+0) = 9+64*j.val
    omega
  rw [hl0]
  rw [natural_eval_one]
  simp only [Fin.val_zero,Nat.mul_zero,Nat.add_zero]
  rw [final_coordinate09]
  have hl1 : laneCoefficients 1 1 (fun j : Fin 4 => FinalMessageValues ⟨9+16*j.val,by omega⟩) = (fun j : Fin 1 => FinalMessageValues ⟨25+64*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 9+16*(4*j.val+1) = 25+64*j.val
    omega
  rw [hl1]
  rw [natural_eval_one]
  simp only [Fin.val_zero,Nat.mul_zero,Nat.add_zero]
  rw [final_coordinate25]
  have hl2 : laneCoefficients 1 2 (fun j : Fin 4 => FinalMessageValues ⟨9+16*j.val,by omega⟩) = (fun j : Fin 1 => FinalMessageValues ⟨41+64*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 9+16*(4*j.val+2) = 41+64*j.val
    omega
  rw [hl2]
  rw [natural_eval_one]
  simp only [Fin.val_zero,Nat.mul_zero,Nat.add_zero]
  rw [final_coordinate41]
  have hl3 : laneCoefficients 1 3 (fun j : Fin 4 => FinalMessageValues ⟨9+16*j.val,by omega⟩) = (fun j : Fin 1 => FinalMessageValues ⟨57+64*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 9+16*(4*j.val+3) = 57+64*j.val
    omega
  rw [hl3]
  rw [natural_eval_one]
  simp only [Fin.val_zero,Nat.mul_zero,Nat.add_zero]
  rw [final_coordinate57]
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1193549468 0 0 0 0 0 0 0)*b) SecondEncoder18N2_9Even SecondEncoder18N2_9Odd) SecondEncoder18N2_9Join
theorem SecondEncoder18N2_13Even : (word 2040755468 716815140 1477303637 773613905 1592352310 281416948 631311106 1835926509) + (word 1603485305 0 0 0 0 0 0 0) * (word 1958184019 1834450816 1665574902 1894693592 1896311131 662530775 324417899 1624795963) = (word 909939255 303740704 1736669405 646848863 798276121 1524574509 1730893224 1575093302) := by
  exact scalar_horner_cells 1603485305 2040755468 716815140 1477303637 773613905 1592352310 281416948 631311106 1835926509 1958184019 1834450816 1665574902 1894693592 1896311131 662530775 324417899 1624795963 909939255 303740704 1736669405 646848863 798276121 1524574509 1730893224 1575093302
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3139919300993096263) 909939255 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2941514926918074020) 303740704 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2670724881211118747) 1736669405 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3038113333023279465) 646848863 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3040707033858782265) 798276121 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1062358362104178323) 1524574509 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (520199334356785301) 1730893224 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2605336452129750224) 1575093302 2147483647).mpr (by norm_num))
theorem SecondEncoder18N2_13Odd : (word 1897859934 1013484353 991383237 885856602 900455215 488174219 1228912004 1510512964) + (word 1603485305 0 0 0 0 0 0 0) * (word 379945446 565465623 1186479859 1113874840 2047470627 1185494922 238835888 1128623140) = (word 1019873438 467960983 1321402997 163375697 1002811890 1300790992 1760651975 485512987) := by
  exact scalar_horner_cells 1603485305 1897859934 1013484353 991383237 885856602 900455215 488174219 1228912004 1510512964 379945446 565465623 1186479859 1113874840 2047470627 1185494922 238835888 1128623140 1019873438 467960983 1321402997 163375697 1002811890 1300790992 1760651975 485512987
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (609236941260530964) 1019873438 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (906715817976654368) 467960983 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1902503019576355232) 1321402997 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1786081938435082802) 163375697 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3283089063714091450) 1002811890 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1900923687067295429) 1300790992 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (382969837943537844) 1760651975 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1809730621383470664) 485512987 2147483647).mpr (by norm_num))
theorem SecondEncoder18N2_13Join : (word 909939255 303740704 1736669405 646848863 798276121 1524574509 1730893224 1575093302) + (word 1193549468 0 0 0 0 0 0 0) * (word 1019873438 467960983 1321402997 163375697 1002811890 1300790992 1760651975 485512987) = (word 408784547 1856099744 937235253 686813738 203951147 1228957491 337329958 2003680639) := by
  exact scalar_horner_cells 1193549468 909939255 303740704 1736669405 646848863 798276121 1524574509 1730893224 1575093302 1019873438 467960983 1321402997 163375697 1002811890 1300790992 1760651975 485512987 408784547 1856099744 937235253 686813738 203951147 1228957491 337329958 2003680639
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1217269400262170239) 408784547 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (558534582608147748) 1856099744 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1577159845819625001) 937235253 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (194996976885328059) 686813738 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1196905598611850641) 203951147 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1552558398005366765) 1228957491 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2101425229825292524) 337329958 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (579483768916034218) 2003680639 2147483647).mpr (by norm_num))
theorem SecondEncoder18N2_13 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨13+16*j.val,by omega⟩) (word 1603485305 0 0 0 0 0 0 0) = (word 408784547 1856099744 937235253 686813738 203951147 1228957491 337329958 2003680639) := by
  rw [natural_eval_four (n := 1),SecondEncoder18Double4,SecondEncoder18Twice4]
  have hl0 : laneCoefficients 1 0 (fun j : Fin 4 => FinalMessageValues ⟨13+16*j.val,by omega⟩) = (fun j : Fin 1 => FinalMessageValues ⟨13+64*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 13+16*(4*j.val+0) = 13+64*j.val
    omega
  rw [hl0]
  rw [natural_eval_one]
  simp only [Fin.val_zero,Nat.mul_zero,Nat.add_zero]
  rw [final_coordinate13]
  have hl1 : laneCoefficients 1 1 (fun j : Fin 4 => FinalMessageValues ⟨13+16*j.val,by omega⟩) = (fun j : Fin 1 => FinalMessageValues ⟨29+64*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 13+16*(4*j.val+1) = 29+64*j.val
    omega
  rw [hl1]
  rw [natural_eval_one]
  simp only [Fin.val_zero,Nat.mul_zero,Nat.add_zero]
  rw [final_coordinate29]
  have hl2 : laneCoefficients 1 2 (fun j : Fin 4 => FinalMessageValues ⟨13+16*j.val,by omega⟩) = (fun j : Fin 1 => FinalMessageValues ⟨45+64*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 13+16*(4*j.val+2) = 45+64*j.val
    omega
  rw [hl2]
  rw [natural_eval_one]
  simp only [Fin.val_zero,Nat.mul_zero,Nat.add_zero]
  rw [final_coordinate45]
  have hl3 : laneCoefficients 1 3 (fun j : Fin 4 => FinalMessageValues ⟨13+16*j.val,by omega⟩) = (fun j : Fin 1 => FinalMessageValues ⟨61+64*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 13+16*(4*j.val+3) = 61+64*j.val
    omega
  rw [hl3]
  rw [natural_eval_one]
  simp only [Fin.val_zero,Nat.mul_zero,Nat.add_zero]
  rw [final_coordinate61]
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1193549468 0 0 0 0 0 0 0)*b) SecondEncoder18N2_13Even SecondEncoder18N2_13Odd) SecondEncoder18N2_13Join
theorem SecondEncoder18N1_1Even : (word 1107652489 1164591715 1966615289 1409163582 501490559 1266194750 773113012 402850129) + (word 925115821 0 0 0 0 0 0 0) * (word 436659122 1608591592 1852412763 1508277707 1849938389 1118784666 1377818492 731168399) = (word 634673219 1567244875 1245278715 1496704964 1669398817 711182121 1552887608 586460031) := by
  exact scalar_horner_cells 925115821 1107652489 1164591715 1966615289 1409163582 501490559 1266194750 773113012 402850129 436659122 1608591592 1852412763 1508277707 1849938389 1118784666 1377818492 731168399 634673219 1567244875 1245278715 1496704964 1669398817 711182121 1552887608 586460031
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (403960263253821651) 634673219 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1488133532451368747) 1567244875 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1713696356040238712) 1245278715 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1395331570616466029) 1496704964 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1711407272040642928) 1669398817 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1035005396074995536) 711182121 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1274641686188674944) 1552887608 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (676415454132990708) 586460031 2147483647).mpr (by norm_num))
theorem SecondEncoder18N1_1Odd : (word 2097045393 1693584770 978859819 935332787 2046959206 156130411 948865284 408436399) + (word 925115821 0 0 0 0 0 0 0) * (word 408784547 1856099744 937235253 686813738 203951147 1228957491 337329958 2003680639) = (word 406873983 643322498 487170012 896626092 1931293319 1886967014 1394218601 1278446067) := by
  exact scalar_horner_cells 925115821 2097045393 1693584770 978859819 935332787 2046959206 156130411 948865284 408436399 408784547 1856099744 937235253 686813738 203951147 1228957491 337329958 2003680639 406873983 643322498 487170012 896626092 1931293319 1886967014 1394218601 1278446067
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (378173053907063480) 406873983 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1717107240222034594) 643322498 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (867051161528097532) 487170012 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (635382256039281685) 896626092 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (188678434847755893) 1931293319 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1136928018416695522) 1886967014 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (312069281991930802) 1394218601 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1853636659778726018) 1278446067 2147483647).mpr (by norm_num))
theorem SecondEncoder18N1_1Join : (word 634673219 1567244875 1245278715 1496704964 1669398817 711182121 1552887608 586460031) + (word 401154813 0 0 0 0 0 0 0) * (word 406873983 643322498 487170012 896626092 1931293319 1886967014 1394218601 1278446067) = (word 1264074044 1260701402 211829910 174578571 997312574 1651329898 1483232056 1000166421) := by
  exact scalar_horner_cells 401154813 634673219 1567244875 1245278715 1496704964 1669398817 711182121 1552887608 586460031 406873983 643322498 487170012 896626092 1931293319 1886967014 1394218601 1278446067 1264074044 1260701402 211829910 174578571 997312574 1651329898 1483232056 1000166421
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (163219457199603398) 1264074044 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (258071917951127749) 1260701402 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (195430596308346471) 211829910 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (359685873763885760) 174578571 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (774747611900993164) 997312574 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (756965900349520503) 1651329898 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (559297503718164221) 1483232056 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (512854793524430502) 1000166421 2147483647).mpr (by norm_num))
theorem SecondEncoder18N1_1 : naturalEval (fun j : Fin 16 => FinalMessageValues ⟨1+4*j.val,by omega⟩) (word 925115821 0 0 0 0 0 0 0) = (word 1264074044 1260701402 211829910 174578571 997312574 1651329898 1483232056 1000166421) := by
  rw [natural_eval_four (n := 4),SecondEncoder18Double2,SecondEncoder18Twice2]
  have hl0 : laneCoefficients 4 0 (fun j : Fin 16 => FinalMessageValues ⟨1+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨1+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 1+4*(4*j.val+0) = 1+16*j.val
    omega
  rw [hl0]
  rw [SecondEncoder18N2_1]
  have hl1 : laneCoefficients 4 1 (fun j : Fin 16 => FinalMessageValues ⟨1+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨5+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 1+4*(4*j.val+1) = 5+16*j.val
    omega
  rw [hl1]
  rw [SecondEncoder18N2_5]
  have hl2 : laneCoefficients 4 2 (fun j : Fin 16 => FinalMessageValues ⟨1+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨9+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 1+4*(4*j.val+2) = 9+16*j.val
    omega
  rw [hl2]
  rw [SecondEncoder18N2_9]
  have hl3 : laneCoefficients 4 3 (fun j : Fin 16 => FinalMessageValues ⟨1+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨13+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 1+4*(4*j.val+3) = 13+16*j.val
    omega
  rw [hl3]
  rw [SecondEncoder18N2_13]
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 401154813 0 0 0 0 0 0 0)*b) SecondEncoder18N1_1Even SecondEncoder18N1_1Odd) SecondEncoder18N1_1Join
theorem SecondEncoder18N2_2Even : (word 1880912690 660280061 1186833777 297197628 922682951 1337023565 545965685 366803473) + (word 1603485305 0 0 0 0 0 0 0) * (word 1211672466 2007098220 1990770429 1774169198 175930457 1287461035 641631008 1061682432) = (word 1748771811 1816886818 564260476 489810929 1206046391 965283342 533128284 1684654182) := by
  exact scalar_horner_cells 1603485305 1880912690 660280061 1186833777 297197628 922682951 1337023565 545965685 366803473 1211672466 2007098220 1990770429 1774169198 175930457 1287461035 641631008 1061682432 1748771811 1816886818 564260476 489810929 1206046391 965283342 533128284 1684654182
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1942898995585024820) 1748771811 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3218352502121937161) 1816886818 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3192171129716879622) 564260476 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2844854237873833018) 489810929 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (282101903424117336) 1206046391 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2064424851719614240) 965283342 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1028845893106303125) 533128284 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1702392178655465233) 1684654182 2147483647).mpr (by norm_num))
theorem SecondEncoder18N2_2Odd : (word 695333426 1459316988 1376598833 2061015321 1079705427 1111491005 1442601209 1057885874) + (word 1603485305 0 0 0 0 0 0 0) * (word 1729631629 1975984695 467054622 1860482885 712707596 907524256 642022818 1288910147) = (word 956153808 585772686 1362172474 1942110086 1183300986 510712329 1633800479 1637783283) := by
  exact scalar_horner_cells 1603485305 695333426 1459316988 1376598833 2061015321 1079705427 1111491005 1442601209 1057885874 1729631629 1975984695 467054622 1860482885 712707596 907524256 642022818 1288910147 956153808 585772686 1362172474 1942110086 1183300986 510712329 1633800479 1637783283
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2773438900860045271) 956153808 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3168462422796723963) 585772686 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (748915224385928543) 1362172474 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2983256968362520246) 1942110086 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1142816158027582207) 1183300986 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1455201809538549085) 510712329 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1029474155580290699) 1633800479 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2066748481237775709) 1637783283 2147483647).mpr (by norm_num))
theorem SecondEncoder18N2_2Join : (word 1748771811 1816886818 564260476 489810929 1206046391 965283342 533128284 1684654182) + (word 1193549468 0 0 0 0 0 0 0) * (word 956153808 585772686 1362172474 1942110086 1183300986 510712329 1633800479 1637783283) = (word 675560456 634667188 1340660634 1144045350 1294582580 956967296 627028492 1277936168) := by
  exact scalar_horner_cells 1193549468 1748771811 1816886818 564260476 489810929 1206046391 965283342 533128284 1684654182 956153808 585772686 1362172474 1942110086 1183300986 510712329 1633800479 1637783283 675560456 634667188 1340660634 1144045350 1294582580 956967296 627028492 1277936168
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1141216870613345955) 675560456 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (699148679561117866) 634667188 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1625820232231204308) 1340660634 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2318004460432545177) 1144045350 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1412328263530221839) 1294582580 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (609560429544274314) 956967296 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1950021693061723456) 627028492 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1954775367808597626) 1277936168 2147483647).mpr (by norm_num))
theorem SecondEncoder18N2_2 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨2+16*j.val,by omega⟩) (word 1603485305 0 0 0 0 0 0 0) = (word 675560456 634667188 1340660634 1144045350 1294582580 956967296 627028492 1277936168) := by
  rw [natural_eval_four (n := 1),SecondEncoder18Double4,SecondEncoder18Twice4]
  have hl0 : laneCoefficients 1 0 (fun j : Fin 4 => FinalMessageValues ⟨2+16*j.val,by omega⟩) = (fun j : Fin 1 => FinalMessageValues ⟨2+64*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 2+16*(4*j.val+0) = 2+64*j.val
    omega
  rw [hl0]
  rw [natural_eval_one]
  simp only [Fin.val_zero,Nat.mul_zero,Nat.add_zero]
  rw [final_coordinate02]
  have hl1 : laneCoefficients 1 1 (fun j : Fin 4 => FinalMessageValues ⟨2+16*j.val,by omega⟩) = (fun j : Fin 1 => FinalMessageValues ⟨18+64*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 2+16*(4*j.val+1) = 18+64*j.val
    omega
  rw [hl1]
  rw [natural_eval_one]
  simp only [Fin.val_zero,Nat.mul_zero,Nat.add_zero]
  rw [final_coordinate18]
  have hl2 : laneCoefficients 1 2 (fun j : Fin 4 => FinalMessageValues ⟨2+16*j.val,by omega⟩) = (fun j : Fin 1 => FinalMessageValues ⟨34+64*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 2+16*(4*j.val+2) = 34+64*j.val
    omega
  rw [hl2]
  rw [natural_eval_one]
  simp only [Fin.val_zero,Nat.mul_zero,Nat.add_zero]
  rw [final_coordinate34]
  have hl3 : laneCoefficients 1 3 (fun j : Fin 4 => FinalMessageValues ⟨2+16*j.val,by omega⟩) = (fun j : Fin 1 => FinalMessageValues ⟨50+64*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 2+16*(4*j.val+3) = 50+64*j.val
    omega
  rw [hl3]
  rw [natural_eval_one]
  simp only [Fin.val_zero,Nat.mul_zero,Nat.add_zero]
  rw [final_coordinate50]
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1193549468 0 0 0 0 0 0 0)*b) SecondEncoder18N2_2Even SecondEncoder18N2_2Odd) SecondEncoder18N2_2Join
theorem SecondEncoder18N2_6Even : (word 1734560868 546381972 1639882131 1252371562 893595628 1094481224 76206554 443509071) + (word 1603485305 0 0 0 0 0 0 0) * (word 1400394723 422684986 1748176610 103254916 107062810 1179612014 1103261431 804441243) = (word 641744864 1428422635 923739376 1686438853 1800851135 157843842 1111493208 932054187) := by
  exact scalar_horner_cells 1603485305 1734560868 546381972 1639882131 1252371562 893595628 1094481224 76206554 443509071 1400394723 422684986 1748176610 103254916 107062810 1179612014 1103261431 804441243 641744864 1428422635 923739376 1686438853 1800851135 157843842 1111493208 932054187
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2245512361264606383) 641744864 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (677769164241512702) 1428422635 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2803175506319598181) 923739376 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (165567741727380942) 1686438853 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (171673643440602678) 1800851135 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1891490531144935494) 157843842 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1769063492257978009) 1111493208 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1289909712329943186) 932054187 2147483647).mpr (by norm_num))
theorem SecondEncoder18N2_6Odd : (word 654256867 1416688936 190582695 1719892130 2022121743 182689139 1423723770 1484067363) + (word 1603485305 0 0 0 0 0 0 0) * (word 2026615258 1349724939 646327374 191484995 1347318141 1997866085 2125028805 1540710641) = (word 1958291920 1202715861 1057999435 888124147 919905448 1154268341 156351748 1270825951) := by
  exact scalar_horner_cells 1603485305 654256867 1416688936 190582695 1719892130 2022121743 182689139 1423723770 1484067363 2026615258 1349724939 646327374 191484995 1347318141 1997866085 2125028805 1540710641 1958291920 1202715861 1057999435 888124147 919905448 1154268341 156351748 1270825951
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3249647785746040557) 1958291920 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2164264106895210331) 1202715861 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1036376446618821765) 1057999435 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (307043377330390605) 888124147 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2160404842275539748) 919905448 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3203548908838070064) 1154268341 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3407452462942934295) 156351748 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2470506873584697868) 1270825951 2147483647).mpr (by norm_num))
theorem SecondEncoder18N2_6Join : (word 641744864 1428422635 923739376 1686438853 1800851135 157843842 1111493208 932054187) + (word 1193549468 0 0 0 0 0 0 0) * (word 1958291920 1202715861 1057999435 888124147 919905448 1154268341 156351748 1270825951) = (word 1276886991 1825497241 1627112031 1780903727 508576096 1459204227 972269784 1485109789) := by
  exact scalar_horner_cells 1193549468 641744864 1428422635 923739376 1686438853 1800851135 157843842 1111493208 932054187 1958291920 1202715861 1057999435 888124147 919905448 1154268341 156351748 1270825951 1276886991 1825497241 1627112031 1780903727 508576096 1459204227 972269784 1485109789
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2337318279946443424) 1276886991 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1435500877480134583) 1825497241 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1262774663712289956) 1627112031 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1060020104856242649) 1780903727 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1097952659871552799) 508576096 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1377676364487636430) 1459204227 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (186613546757763272) 972269784 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1516793638668698255) 1485109789 2147483647).mpr (by norm_num))
theorem SecondEncoder18N2_6 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨6+16*j.val,by omega⟩) (word 1603485305 0 0 0 0 0 0 0) = (word 1276886991 1825497241 1627112031 1780903727 508576096 1459204227 972269784 1485109789) := by
  rw [natural_eval_four (n := 1),SecondEncoder18Double4,SecondEncoder18Twice4]
  have hl0 : laneCoefficients 1 0 (fun j : Fin 4 => FinalMessageValues ⟨6+16*j.val,by omega⟩) = (fun j : Fin 1 => FinalMessageValues ⟨6+64*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 6+16*(4*j.val+0) = 6+64*j.val
    omega
  rw [hl0]
  rw [natural_eval_one]
  simp only [Fin.val_zero,Nat.mul_zero,Nat.add_zero]
  rw [final_coordinate06]
  have hl1 : laneCoefficients 1 1 (fun j : Fin 4 => FinalMessageValues ⟨6+16*j.val,by omega⟩) = (fun j : Fin 1 => FinalMessageValues ⟨22+64*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 6+16*(4*j.val+1) = 22+64*j.val
    omega
  rw [hl1]
  rw [natural_eval_one]
  simp only [Fin.val_zero,Nat.mul_zero,Nat.add_zero]
  rw [final_coordinate22]
  have hl2 : laneCoefficients 1 2 (fun j : Fin 4 => FinalMessageValues ⟨6+16*j.val,by omega⟩) = (fun j : Fin 1 => FinalMessageValues ⟨38+64*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 6+16*(4*j.val+2) = 38+64*j.val
    omega
  rw [hl2]
  rw [natural_eval_one]
  simp only [Fin.val_zero,Nat.mul_zero,Nat.add_zero]
  rw [final_coordinate38]
  have hl3 : laneCoefficients 1 3 (fun j : Fin 4 => FinalMessageValues ⟨6+16*j.val,by omega⟩) = (fun j : Fin 1 => FinalMessageValues ⟨54+64*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 6+16*(4*j.val+3) = 54+64*j.val
    omega
  rw [hl3]
  rw [natural_eval_one]
  simp only [Fin.val_zero,Nat.mul_zero,Nat.add_zero]
  rw [final_coordinate54]
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1193549468 0 0 0 0 0 0 0)*b) SecondEncoder18N2_6Even SecondEncoder18N2_6Odd) SecondEncoder18N2_6Join
theorem SecondEncoder18N2_10Even : (word 81466254 1563301421 217830750 1781109876 1736384049 144298571 839653157 1077327547) + (word 1603485305 0 0 0 0 0 0 0) * (word 1077550674 1865434086 1617690904 189370635 1377716938 1338708756 227398819 1443889058) = (word 2058766568 1166515195 420691359 2010014284 859592204 172306706 340585857 1979229800) := by
  exact scalar_horner_cells 1603485305 81466254 1563301421 217830750 1781109876 1736384049 144298571 839653157 1077327547 1077550674 1865434086 1617690904 189370635 1377716938 1338708756 227398819 1443889058 2058766568 1166515195 420691359 2010014284 859592204 172306706 340585857 1979229800
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1727836671233311824) 2058766568 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2991196145910407651) 1166515195 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2593943592813996470) 420691359 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (303653032202128551) 2010014284 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2209148866268980139) 859592204 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2146599818065129151) 172306706 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (364630665480507952) 340585857 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2315254887630620237) 1979229800 2147483647).mpr (by norm_num))
theorem SecondEncoder18N2_10Odd : (word 1327547215 1198723222 1626757231 1539824390 917129150 1477045477 1691691957 647484010) + (word 1603485305 0 0 0 0 0 0 0) * (word 922278865 1324991809 1249854805 904317839 2113865559 1300060568 100017089 2028993762) = (word 17577695 932332570 2086132631 1468465166 1711606193 1746944515 2115721741 1566069135) := by
  exact scalar_horner_cells 1603485305 1327547215 1198723222 1626757231 1539824390 917129150 1477045477 1691691957 647484010 922278865 1324991809 1249854805 904317839 2113865559 1300060568 100017089 2028993762 17577695 932332570 2086132631 1468465166 1711606193 1746944515 2115721741 1566069135
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1478860608467126040) 17577695 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2124604896175589967) 932332570 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2004123814827897756) 2086132631 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1450060367425680285) 1468465166 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3389552361519239645) 1711606193 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2084628017874998717) 1746944515 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (160375934152069102) 2115721741 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3253461681951151420) 1566069135 2147483647).mpr (by norm_num))
theorem SecondEncoder18N2_10Join : (word 2058766568 1166515195 420691359 2010014284 859592204 172306706 340585857 1979229800) + (word 1193549468 0 0 0 0 0 0 0) * (word 17577695 932332570 2086132631 1468465166 1711606193 1746944515 2115721741 1566069135) = (word 495381740 791607303 833655267 884057027 570986777 485821309 745542970 106328052) := by
  exact scalar_horner_cells 1193549468 2058766568 1166515195 420691359 2010014284 859592204 172306706 340585857 1979229800 17577695 932332570 2086132631 1468465166 1711606193 1746944515 2115721741 1566069135 495381740 791607303 833655267 884057027 570986777 485821309 745542970 106328052
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (20979850574682828) 495381740 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1112785044089087955) 791607303 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2489902492328181667) 833655267 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1752685819665845972) 884057027 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2042886661940247528) 570986777 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2085064696676074726) 485821309 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2525218558747169645) 745542970 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1869180984909699980) 106328052 2147483647).mpr (by norm_num))
theorem SecondEncoder18N2_10 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨10+16*j.val,by omega⟩) (word 1603485305 0 0 0 0 0 0 0) = (word 495381740 791607303 833655267 884057027 570986777 485821309 745542970 106328052) := by
  rw [natural_eval_four (n := 1),SecondEncoder18Double4,SecondEncoder18Twice4]
  have hl0 : laneCoefficients 1 0 (fun j : Fin 4 => FinalMessageValues ⟨10+16*j.val,by omega⟩) = (fun j : Fin 1 => FinalMessageValues ⟨10+64*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 10+16*(4*j.val+0) = 10+64*j.val
    omega
  rw [hl0]
  rw [natural_eval_one]
  simp only [Fin.val_zero,Nat.mul_zero,Nat.add_zero]
  rw [final_coordinate10]
  have hl1 : laneCoefficients 1 1 (fun j : Fin 4 => FinalMessageValues ⟨10+16*j.val,by omega⟩) = (fun j : Fin 1 => FinalMessageValues ⟨26+64*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 10+16*(4*j.val+1) = 26+64*j.val
    omega
  rw [hl1]
  rw [natural_eval_one]
  simp only [Fin.val_zero,Nat.mul_zero,Nat.add_zero]
  rw [final_coordinate26]
  have hl2 : laneCoefficients 1 2 (fun j : Fin 4 => FinalMessageValues ⟨10+16*j.val,by omega⟩) = (fun j : Fin 1 => FinalMessageValues ⟨42+64*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 10+16*(4*j.val+2) = 42+64*j.val
    omega
  rw [hl2]
  rw [natural_eval_one]
  simp only [Fin.val_zero,Nat.mul_zero,Nat.add_zero]
  rw [final_coordinate42]
  have hl3 : laneCoefficients 1 3 (fun j : Fin 4 => FinalMessageValues ⟨10+16*j.val,by omega⟩) = (fun j : Fin 1 => FinalMessageValues ⟨58+64*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 10+16*(4*j.val+3) = 58+64*j.val
    omega
  rw [hl3]
  rw [natural_eval_one]
  simp only [Fin.val_zero,Nat.mul_zero,Nat.add_zero]
  rw [final_coordinate58]
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1193549468 0 0 0 0 0 0 0)*b) SecondEncoder18N2_10Even SecondEncoder18N2_10Odd) SecondEncoder18N2_10Join
theorem SecondEncoder18N2_14Even : (word 957752921 125264841 891846573 610486465 2109076135 49218582 372688874 8561597) + (word 1603485305 0 0 0 0 0 0 0) * (word 1004505928 1022597149 1565631316 1432639353 1457205385 158525068 1613242693 976766208) = (word 143078580 513488868 1362557671 792568520 395749773 730204655 1051237693 1883897084) := by
  exact scalar_horner_cells 1603485305 957752921 125264841 891846573 610486465 2109076135 49218582 372688874 8561597 1004505928 1022597149 1565631316 1432639353 1457205385 158525068 1613242693 976766208 143078580 513488868 1362557671 792568520 395749773 730204655 1051237693 1883897084
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1610710495291140961) 143078580 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1639719501481660286) 513488868 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2510466809145657953) 1362557671 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2297216150510694130) 792568520 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2336607423323443560) 395749773 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (254192617061344322) 730204655 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2586810951996815239) 1051237693 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1566230260957135037) 1883897084 2147483647).mpr (by norm_num))
theorem SecondEncoder18N2_14Odd : (word 1592261697 61738824 1565083106 77946543 938268265 953093326 1649156379 497586824) + (word 1603485305 0 0 0 0 0 0 0) * (word 854945702 941065007 1023041188 1402387984 1060180522 960615987 1540585618 1851075825) = (word 1112718674 661613629 876589296 1518804281 735163633 1373069169 786042696 1955746167) := by
  exact scalar_horner_cells 1603485305 1592261697 61738824 1565083106 77946543 938268265 953093326 1649156379 497586824 854945702 941065007 1023041188 1402387984 1060180522 960615987 1540585618 1851075825 1112718674 661613629 876589296 1518804281 735163633 1373069169 786042696 1955746167
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1370892871322170807) 1112718674 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1508983909835960959) 661613629 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1640431512932825446) 876589296 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2248708524330521663) 1518804281 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1699983888612497475) 735163633 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1540333619855664361) 1373069169 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2470306401206499869) 786042696 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2968172884325838449) 1955746167 2147483647).mpr (by norm_num))
theorem SecondEncoder18N2_14Join : (word 143078580 513488868 1362557671 792568520 395749773 730204655 1051237693 1883897084) + (word 1193549468 0 0 0 0 0 0 0) * (word 1112718674 661613629 876589296 1518804281 735163633 1373069169 786042696 1955746167) = (word 663145169 1856979422 764215221 1280613728 1070848572 945029089 293505568 1434821048) := by
  exact scalar_horner_cells 1193549468 143078580 513488868 1362557671 792568520 395749773 730204655 1051237693 1883897084 1112718674 661613629 876589296 1518804281 735163633 1373069169 786042696 1955746167 663145169 1856979422 764215221 1280613728 1070848572 945029089 293505568 1434821048
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1328084781529444012) 663145169 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (789668595427988240) 1856979422 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1046252689257852199) 764215221 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1812768042376241028) 1280613728 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (877454163455847017) 1070848572 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1638825976917356747) 945029089 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (938180842687323421) 293505568 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2334279799049786240) 1434821048 2147483647).mpr (by norm_num))
theorem SecondEncoder18N2_14 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨14+16*j.val,by omega⟩) (word 1603485305 0 0 0 0 0 0 0) = (word 663145169 1856979422 764215221 1280613728 1070848572 945029089 293505568 1434821048) := by
  rw [natural_eval_four (n := 1),SecondEncoder18Double4,SecondEncoder18Twice4]
  have hl0 : laneCoefficients 1 0 (fun j : Fin 4 => FinalMessageValues ⟨14+16*j.val,by omega⟩) = (fun j : Fin 1 => FinalMessageValues ⟨14+64*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 14+16*(4*j.val+0) = 14+64*j.val
    omega
  rw [hl0]
  rw [natural_eval_one]
  simp only [Fin.val_zero,Nat.mul_zero,Nat.add_zero]
  rw [final_coordinate14]
  have hl1 : laneCoefficients 1 1 (fun j : Fin 4 => FinalMessageValues ⟨14+16*j.val,by omega⟩) = (fun j : Fin 1 => FinalMessageValues ⟨30+64*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 14+16*(4*j.val+1) = 30+64*j.val
    omega
  rw [hl1]
  rw [natural_eval_one]
  simp only [Fin.val_zero,Nat.mul_zero,Nat.add_zero]
  rw [final_coordinate30]
  have hl2 : laneCoefficients 1 2 (fun j : Fin 4 => FinalMessageValues ⟨14+16*j.val,by omega⟩) = (fun j : Fin 1 => FinalMessageValues ⟨46+64*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 14+16*(4*j.val+2) = 46+64*j.val
    omega
  rw [hl2]
  rw [natural_eval_one]
  simp only [Fin.val_zero,Nat.mul_zero,Nat.add_zero]
  rw [final_coordinate46]
  have hl3 : laneCoefficients 1 3 (fun j : Fin 4 => FinalMessageValues ⟨14+16*j.val,by omega⟩) = (fun j : Fin 1 => FinalMessageValues ⟨62+64*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 14+16*(4*j.val+3) = 62+64*j.val
    omega
  rw [hl3]
  rw [natural_eval_one]
  simp only [Fin.val_zero,Nat.mul_zero,Nat.add_zero]
  rw [final_coordinate62]
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1193549468 0 0 0 0 0 0 0)*b) SecondEncoder18N2_14Even SecondEncoder18N2_14Odd) SecondEncoder18N2_14Join
theorem SecondEncoder18N1_2Even : (word 675560456 634667188 1340660634 1144045350 1294582580 956967296 627028492 1277936168) + (word 925115821 0 0 0 0 0 0 0) * (word 1276886991 1825497241 1627112031 1780903727 508576096 1459204227 972269784 1485109789) = (word 748892299 930857937 625377709 2006067901 1097325738 858602163 1170674727 1667570606) := by
  exact scalar_horner_cells 925115821 675560456 634667188 1340660634 1144045350 1294582580 956967296 627028492 1277936168 1276886991 1825497241 1627112031 1780903727 508576096 1459204227 972269784 1485109789 748892299 930857937 625377709 2006067901 1097325738 858602163 1170674727 1667570606
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1181268357678745067) 748892299 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1688796379475617049) 930857937 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1505267083758203085) 625377709 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1647542214669610217) 2006067901 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (470491793886597396) 1097325738 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1349932917424742663) 858602163 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (899462160085681156) 1170674727 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1373898563003807937) 1667570606 2147483647).mpr (by norm_num))
theorem SecondEncoder18N1_2Odd : (word 495381740 791607303 833655267 884057027 570986777 485821309 745542970 106328052) + (word 925115821 0 0 0 0 0 0 0) * (word 663145169 1856979422 764215221 1280613728 1070848572 945029089 293505568 1434821048) = (word 1280919002 1963598137 1191312164 1728104326 313312714 1016888241 485711089 213640075) := by
  exact scalar_horner_cells 925115821 495381740 791607303 833655267 884057027 570986777 485821309 745542970 106328052 663145169 1856979422 764215221 1280613728 1070848572 945029089 293505568 1434821048 1280919002 1963598137 1191312164 1728104326 313312714 1016888241 485711089 213640075
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (613486087957000489) 1280919002 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1717921043355242765) 1963598137 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (706987592429766708) 1191312164 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1184716021246647715) 1728104326 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (990658956423444389) 313312714 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (874261362024938378) 1016888241 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (271526645253934298) 485711089 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1327375651914928460) 213640075 2147483647).mpr (by norm_num))
theorem SecondEncoder18N1_2Join : (word 748892299 930857937 625377709 2006067901 1097325738 858602163 1170674727 1667570606) + (word 401154813 0 0 0 0 0 0 0) * (word 1280919002 1963598137 1191312164 1728104326 313312714 1016888241 485711089 213640075) = (word 869353194 749087117 1922968677 336258457 1455634545 1756134980 2019780080 103900784) := by
  exact scalar_horner_cells 401154813 748892299 930857937 625377709 2006067901 1097325738 858602163 1170674727 1667570606 1280919002 1963598137 1191312164 1728104326 313312714 1016888241 485711089 213640075 869353194 749087117 1922968677 336258457 1455634545 1756134980 2019780080 103900784
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (513846823464348925) 869353194 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (787706844386241318) 749087117 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (477900608999423041) 1922968677 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (693237369747088939) 336258457 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (125686904292518220) 1455634545 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (407929613018856096) 1756134980 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (194845342250496084) 2019780080 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (85702746003501581) 103900784 2147483647).mpr (by norm_num))
theorem SecondEncoder18N1_2 : naturalEval (fun j : Fin 16 => FinalMessageValues ⟨2+4*j.val,by omega⟩) (word 925115821 0 0 0 0 0 0 0) = (word 869353194 749087117 1922968677 336258457 1455634545 1756134980 2019780080 103900784) := by
  rw [natural_eval_four (n := 4),SecondEncoder18Double2,SecondEncoder18Twice2]
  have hl0 : laneCoefficients 4 0 (fun j : Fin 16 => FinalMessageValues ⟨2+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨2+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 2+4*(4*j.val+0) = 2+16*j.val
    omega
  rw [hl0]
  rw [SecondEncoder18N2_2]
  have hl1 : laneCoefficients 4 1 (fun j : Fin 16 => FinalMessageValues ⟨2+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨6+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 2+4*(4*j.val+1) = 6+16*j.val
    omega
  rw [hl1]
  rw [SecondEncoder18N2_6]
  have hl2 : laneCoefficients 4 2 (fun j : Fin 16 => FinalMessageValues ⟨2+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨10+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 2+4*(4*j.val+2) = 10+16*j.val
    omega
  rw [hl2]
  rw [SecondEncoder18N2_10]
  have hl3 : laneCoefficients 4 3 (fun j : Fin 16 => FinalMessageValues ⟨2+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨14+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 2+4*(4*j.val+3) = 14+16*j.val
    omega
  rw [hl3]
  rw [SecondEncoder18N2_14]
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 401154813 0 0 0 0 0 0 0)*b) SecondEncoder18N1_2Even SecondEncoder18N1_2Odd) SecondEncoder18N1_2Join
theorem SecondEncoder18N2_3Even : (word 1362666293 911857269 1552563394 149296628 952313246 2120128743 646266367 770823197) + (word 1603485305 0 0 0 0 0 0 0) * (word 756028143 1888813554 1972575303 2070576874 666077865 1433541773 1072857355 967758545) = (word 877280430 1128691548 2105228195 998097226 1810139642 2080127358 2037739950 280441419) := by
  exact scalar_horner_cells 1603485305 1362666293 911857269 1552563394 149296628 952313246 2120128743 646266367 770823197 756028143 1888813554 1972575303 2070576874 666077865 1433541773 1072857355 967758545 877280430 1128691548 2105228195 998097226 1810139642 2080127358 2037739950 280441419
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1212280018829604908) 877280430 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3028684778635681239) 1128691548 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3162995512918985809) 2105228195 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3320139590481133198) 998097226 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1068046069465587071) 1810139642 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2298663169229274508) 2080127358 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1720311003749934642) 2037739950 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1551786606466504422) 280441419 2147483647).mpr (by norm_num))
theorem SecondEncoder18N2_3Odd : (word 773225407 536336896 1832688748 694768904 178865529 179821784 1259195074 2106577592) + (word 1603485305 0 0 0 0 0 0 0) * (word 1233431217 770320347 296381319 130711738 1626102696 179322177 1006726690 1818054735) = (word 2024411221 1398101354 1904865120 1508670169 1516909223 438871973 146484096 241488825) := by
  exact scalar_horner_cells 1603485305 773225407 536336896 1832688748 694768904 178865529 179821784 1259195074 2106577592 1233431217 770320347 296381319 130711738 1626102696 179322177 1006726690 1818054735 2024411221 1398101354 1904865120 1508670169 1516909223 438871973 146484096 241488825
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1977788831960991592) 2024411221 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1235197357093337731) 1398101354 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (475243091525706043) 1904865120 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (209594351768778994) 1508670169 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2607431777635747809) 1516909223 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (287540475859930769) 438871973 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1614271454825485524) 146484096 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2915224053364746767) 241488825 2147483647).mpr (by norm_num))
theorem SecondEncoder18N2_3Join : (word 877280430 1128691548 2105228195 998097226 1810139642 2080127358 2037739950 280441419) + (word 1193549468 0 0 0 0 0 0 0) * (word 2024411221 1398101354 1904865120 1508670169 1516909223 438871973 146484096 241488825) = (word 1272612921 578931011 1613817565 1702664110 424109397 354789049 1568095370 1140580932) := by
  exact scalar_horner_cells 1193549468 877280430 1128691548 2105228195 998097226 1810139642 2080127358 2037739950 280441419 2024411221 1398101354 1904865120 1508670169 1516909223 438871973 146484096 241488825 1272612921 578931011 1613817565 1702664110 424109397 354789049 1568095370 1140580932
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2416234936715060858) 1272612921 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1668703128405471220) 578931011 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2273550752692984355) 1613817565 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1800672478595517318) 1702664110 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1810506197926083006) 424109397 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (523815411974387722) 354789049 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (174836016889000878) 1568095370 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (288228858887136519) 1140580932 2147483647).mpr (by norm_num))
theorem SecondEncoder18N2_3 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨3+16*j.val,by omega⟩) (word 1603485305 0 0 0 0 0 0 0) = (word 1272612921 578931011 1613817565 1702664110 424109397 354789049 1568095370 1140580932) := by
  rw [natural_eval_four (n := 1),SecondEncoder18Double4,SecondEncoder18Twice4]
  have hl0 : laneCoefficients 1 0 (fun j : Fin 4 => FinalMessageValues ⟨3+16*j.val,by omega⟩) = (fun j : Fin 1 => FinalMessageValues ⟨3+64*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 3+16*(4*j.val+0) = 3+64*j.val
    omega
  rw [hl0]
  rw [natural_eval_one]
  simp only [Fin.val_zero,Nat.mul_zero,Nat.add_zero]
  rw [final_coordinate03]
  have hl1 : laneCoefficients 1 1 (fun j : Fin 4 => FinalMessageValues ⟨3+16*j.val,by omega⟩) = (fun j : Fin 1 => FinalMessageValues ⟨19+64*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 3+16*(4*j.val+1) = 19+64*j.val
    omega
  rw [hl1]
  rw [natural_eval_one]
  simp only [Fin.val_zero,Nat.mul_zero,Nat.add_zero]
  rw [final_coordinate19]
  have hl2 : laneCoefficients 1 2 (fun j : Fin 4 => FinalMessageValues ⟨3+16*j.val,by omega⟩) = (fun j : Fin 1 => FinalMessageValues ⟨35+64*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 3+16*(4*j.val+2) = 35+64*j.val
    omega
  rw [hl2]
  rw [natural_eval_one]
  simp only [Fin.val_zero,Nat.mul_zero,Nat.add_zero]
  rw [final_coordinate35]
  have hl3 : laneCoefficients 1 3 (fun j : Fin 4 => FinalMessageValues ⟨3+16*j.val,by omega⟩) = (fun j : Fin 1 => FinalMessageValues ⟨51+64*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 3+16*(4*j.val+3) = 51+64*j.val
    omega
  rw [hl3]
  rw [natural_eval_one]
  simp only [Fin.val_zero,Nat.mul_zero,Nat.add_zero]
  rw [final_coordinate51]
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1193549468 0 0 0 0 0 0 0)*b) SecondEncoder18N2_3Even SecondEncoder18N2_3Odd) SecondEncoder18N2_3Join
theorem SecondEncoder18N2_7Even : (word 569767527 1427717573 1504072235 766459532 1136083084 527494939 376967863 1273957856) + (word 1603485305 0 0 0 0 0 0 0) * (word 1353093512 731853579 67160740 1619860889 236269217 1263539210 832904608 769335086) = (word 1564481114 110648826 709034738 192943877 486290548 220128622 312572719 632639434) := by
  exact scalar_horner_cells 1603485305 569767527 1427717573 1504072235 766459532 1136083084 527494939 376967863 1273957856 1353093512 731853579 67160740 1619860889 236269217 1263539210 832904608 769335086 1564481114 110648826 709034738 192943877 486290548 220128622 312572719 632639434
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2169665563352608687) 1564481114 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1173516460765874168) 110648826 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (107691261166997935) 709034738 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2597423132422195677) 192943877 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (378854218619439269) 486290548 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2026066556053803989) 220128622 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1335550299771753303) 312572719 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1233617506295869086) 632639434 2147483647).mpr (by norm_num))
theorem SecondEncoder18N2_7Odd : (word 588560971 1983147768 828165522 132028568 1093531756 2016444521 874627610 1900437752) + (word 1603485305 0 0 0 0 0 0 0) * (word 903084279 1434180133 2016368744 570529293 939267574 739215321 923820497 911424067) = (word 832010119 447136339 748432224 315684486 1421176019 938441253 363928621 1086482426) := by
  exact scalar_horner_cells 1603485305 588560971 1983147768 828165522 132028568 1093531756 2016444521 874627610 1900437752 903084279 1434180133 2016368744 570529293 939267574 739215321 923820497 911424067 832010119 447136339 748432224 315684486 1421176019 938441253 363928621 1086482426
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1448082371141581066) 832010119 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2299686769971593333) 447136339 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3233217651293472442) 748432224 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (914835337529567933) 315684486 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1506101753465531826) 1421176019 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1185320906470802426) 938441253 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1481332592271924195) 363928621 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1461455099958273187) 1086482426 2147483647).mpr (by norm_num))
theorem SecondEncoder18N2_7Join : (word 1564481114 110648826 709034738 192943877 486290548 220128622 312572719 632639434) + (word 1193549468 0 0 0 0 0 0 0) * (word 832010119 447136339 748432224 315684486 1421176019 938441253 363928621 1086482426) = (word 823837025 913868702 2026760216 1594309808 772270 1118324853 155076924 2105676792) := by
  exact scalar_horner_cells 1193549468 1564481114 110648826 709034738 192943877 486290548 220128622 312572719 632639434 832010119 447136339 748432224 315684486 1421176019 938441253 363928621 1086482426 823837025 913868702 2026760216 1594309808 772270 1118324853 155076924 2105676792
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (993045236467547806) 823837025 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (533679339647566478) 913868702 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (893290883498291570) 2026760216 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (376785050514097325) 1594309808 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1696243881898098440) 772270 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1120076058487532026) 1118324853 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (434366812297096347) 155076924 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1296770522176288802) 2105676792 2147483647).mpr (by norm_num))
theorem SecondEncoder18N2_7 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨7+16*j.val,by omega⟩) (word 1603485305 0 0 0 0 0 0 0) = (word 823837025 913868702 2026760216 1594309808 772270 1118324853 155076924 2105676792) := by
  rw [natural_eval_four (n := 1),SecondEncoder18Double4,SecondEncoder18Twice4]
  have hl0 : laneCoefficients 1 0 (fun j : Fin 4 => FinalMessageValues ⟨7+16*j.val,by omega⟩) = (fun j : Fin 1 => FinalMessageValues ⟨7+64*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 7+16*(4*j.val+0) = 7+64*j.val
    omega
  rw [hl0]
  rw [natural_eval_one]
  simp only [Fin.val_zero,Nat.mul_zero,Nat.add_zero]
  rw [final_coordinate07]
  have hl1 : laneCoefficients 1 1 (fun j : Fin 4 => FinalMessageValues ⟨7+16*j.val,by omega⟩) = (fun j : Fin 1 => FinalMessageValues ⟨23+64*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 7+16*(4*j.val+1) = 23+64*j.val
    omega
  rw [hl1]
  rw [natural_eval_one]
  simp only [Fin.val_zero,Nat.mul_zero,Nat.add_zero]
  rw [final_coordinate23]
  have hl2 : laneCoefficients 1 2 (fun j : Fin 4 => FinalMessageValues ⟨7+16*j.val,by omega⟩) = (fun j : Fin 1 => FinalMessageValues ⟨39+64*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 7+16*(4*j.val+2) = 39+64*j.val
    omega
  rw [hl2]
  rw [natural_eval_one]
  simp only [Fin.val_zero,Nat.mul_zero,Nat.add_zero]
  rw [final_coordinate39]
  have hl3 : laneCoefficients 1 3 (fun j : Fin 4 => FinalMessageValues ⟨7+16*j.val,by omega⟩) = (fun j : Fin 1 => FinalMessageValues ⟨55+64*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 7+16*(4*j.val+3) = 55+64*j.val
    omega
  rw [hl3]
  rw [natural_eval_one]
  simp only [Fin.val_zero,Nat.mul_zero,Nat.add_zero]
  rw [final_coordinate55]
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1193549468 0 0 0 0 0 0 0)*b) SecondEncoder18N2_7Even SecondEncoder18N2_7Odd) SecondEncoder18N2_7Join
theorem SecondEncoder18N2_11Even : (word 1706684148 921988922 1154085551 662839737 1908473997 360723301 765506805 1449232563) + (word 1603485305 0 0 0 0 0 0 0) * (word 1339962493 1073833835 520806336 1910940601 598849932 1244099351 2020040453 2037057138) = (word 954257194 367388265 1703672867 1483965989 1975292662 110673967 1682312787 27675531) := by
  exact scalar_horner_cells 1603485305 1706684148 921988922 1154085551 662839737 1908473997 360723301 765506805 1449232563 1339962493 1073833835 520806336 1910940601 598849932 1244099351 2020040453 2037057138 954257194 367388265 1703672867 1483965989 1975292662 110673967 1682312787 27675531
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2148610168483349513) 954257194 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1721876775356283597) 367388265 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (835105307680978031) 1703672867 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3064165173094208042) 1483965989 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (960247067770723257) 1975292662 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1994895027649260356) 110673967 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3239105182656549970) 1682312787 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3266391187677589653) 27675531 2147483647).mpr (by norm_num))
theorem SecondEncoder18N2_11Odd : (word 181495091 1917637105 1800899294 432504816 181186600 268396836 1557560603 1348734091) + (word 1603485305 0 0 0 0 0 0 0) * (word 1392561343 462937713 362938346 1686835687 79801046 1812202781 437866733 131412183) = (word 678396126 57788500 979979011 428918834 941979861 443619067 1392177920 4878611) := by
  exact scalar_horner_cells 1603485305 181495091 1917637105 1800899294 432504816 181186600 268396836 1557560603 1348734091 1392561343 462937713 362938346 1686835687 79801046 1812202781 437866733 131412183 678396126 57788500 979979011 428918834 941979861 443619067 1392177920 4878611
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2232951649993059706) 678396126 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (742313821843444570) 57788500 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (581966306232904824) 979979011 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2704816236486584351) 428918834 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (127959804765815630) 941979861 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2905840529282030041) 443619067 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (702112873471419168) 1392177920 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (210717505687204906) 4878611 2147483647).mpr (by norm_num))
theorem SecondEncoder18N2_11Join : (word 954257194 367388265 1703672867 1483965989 1975292662 110673967 1682312787 27675531) + (word 1193549468 0 0 0 0 0 0 0) * (word 678396126 57788500 979979011 428918834 941979861 443619067 1392177920 4878611) = (word 899587317 2121262986 1449324328 2002839166 1088670656 1261591555 936034186 337169625) := by
  exact scalar_horner_cells 1193549468 954257194 367388265 1703672867 1483965989 1975292662 110673967 1682312787 27675531 678396126 57788500 979979011 428918834 941979861 443619067 1392177920 4878611 899587317 2121262986 1449324328 2002839166 1088670656 1261591555 936034186 337169625
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (809699336234818162) 899587317 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (68973433798906265) 2121262986 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1169653428933889015) 1449324328 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (511935847619846301) 2002839166 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1124299563938556610) 1088670656 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (529481301523180323) 1261591555 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1661633217459659347) 936034186 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (5822863591304479) 337169625 2147483647).mpr (by norm_num))
theorem SecondEncoder18N2_11 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨11+16*j.val,by omega⟩) (word 1603485305 0 0 0 0 0 0 0) = (word 899587317 2121262986 1449324328 2002839166 1088670656 1261591555 936034186 337169625) := by
  rw [natural_eval_four (n := 1),SecondEncoder18Double4,SecondEncoder18Twice4]
  have hl0 : laneCoefficients 1 0 (fun j : Fin 4 => FinalMessageValues ⟨11+16*j.val,by omega⟩) = (fun j : Fin 1 => FinalMessageValues ⟨11+64*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 11+16*(4*j.val+0) = 11+64*j.val
    omega
  rw [hl0]
  rw [natural_eval_one]
  simp only [Fin.val_zero,Nat.mul_zero,Nat.add_zero]
  rw [final_coordinate11]
  have hl1 : laneCoefficients 1 1 (fun j : Fin 4 => FinalMessageValues ⟨11+16*j.val,by omega⟩) = (fun j : Fin 1 => FinalMessageValues ⟨27+64*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 11+16*(4*j.val+1) = 27+64*j.val
    omega
  rw [hl1]
  rw [natural_eval_one]
  simp only [Fin.val_zero,Nat.mul_zero,Nat.add_zero]
  rw [final_coordinate27]
  have hl2 : laneCoefficients 1 2 (fun j : Fin 4 => FinalMessageValues ⟨11+16*j.val,by omega⟩) = (fun j : Fin 1 => FinalMessageValues ⟨43+64*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 11+16*(4*j.val+2) = 43+64*j.val
    omega
  rw [hl2]
  rw [natural_eval_one]
  simp only [Fin.val_zero,Nat.mul_zero,Nat.add_zero]
  rw [final_coordinate43]
  have hl3 : laneCoefficients 1 3 (fun j : Fin 4 => FinalMessageValues ⟨11+16*j.val,by omega⟩) = (fun j : Fin 1 => FinalMessageValues ⟨59+64*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 11+16*(4*j.val+3) = 59+64*j.val
    omega
  rw [hl3]
  rw [natural_eval_one]
  simp only [Fin.val_zero,Nat.mul_zero,Nat.add_zero]
  rw [final_coordinate59]
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1193549468 0 0 0 0 0 0 0)*b) SecondEncoder18N2_11Even SecondEncoder18N2_11Odd) SecondEncoder18N2_11Join
theorem SecondEncoder18N2_15Even : (word 1739234899 1697759587 959978287 1273913376 1086921205 2138272825 1925879882 1533915518) + (word 1603485305 0 0 0 0 0 0 0) * (word 1773492390 1851153202 1624910221 909678176 2081799927 1049870639 1464528567 94345376) = (word 437906033 875691196 1303263612 1119163023 1489768441 1774832396 407422623 853966957) := by
  exact scalar_horner_cells 1603485305 1739234899 1697759587 959978287 1273913376 1086921205 2138272825 1925879882 1533915518 1773492390 1851153202 1624910221 909678176 2081799927 1049870639 1464528567 94345376 437906033 875691196 1303263612 1119163023 1489768441 1774832396 407422623 853966957
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2843768987633563849) 437906033 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2968296958408456197) 875691196 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2605519662277780692) 1303263612 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1458655588769117056) 1119163023 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3338135591981493940) 1489768441 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1683452143925732720) 1774832396 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2348350037863087817) 407422623 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (151281425544615198) 853966957 2147483647).mpr (by norm_num))
theorem SecondEncoder18N2_15Odd : (word 1640131817 189315871 550290793 1859592344 626169717 439822314 1890981756 859698715) + (word 1603485305 0 0 0 0 0 0 0) * (word 32228253 2052381846 1573135816 1915509097 317914350 219372887 1175271043 1147703641) = (word 2066225407 441124583 595886595 1191187006 272493562 1689371118 1588590906 202212487) := by
  exact scalar_horner_cells 1603485305 1640131817 189315871 550290793 1859592344 626169717 439822314 1890981756 859698715 32228253 2052381846 1573135816 1915509097 317914350 219372887 1175271043 1147703641 2066225407 441124583 595886595 1191187006 272493562 1689371118 1588590906 202212487
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (51677531731453982) 2066225407 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3290964130499088901) 441124583 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2522500164275474673) 595886595 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3071490690492911929) 1191187006 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (509770989099796467) 272493562 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (351761201059747849) 1689371118 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1884529848733504871) 1588590906 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1840325923698194220) 202212487 2147483647).mpr (by norm_num))
theorem SecondEncoder18N2_15Join : (word 437906033 875691196 1303263612 1119163023 1489768441 1774832396 407422623 853966957) + (word 1193549468 0 0 0 0 0 0 0) * (word 2066225407 441124583 595886595 1191187006 272493562 1689371118 1588590906 202212487) = (word 1522927213 483544248 718492465 1930528629 241047171 440721338 1099023960 995752675) := by
  exact scalar_horner_cells 1193549468 437906033 875691196 1303263612 1119163023 1489768441 1774832396 407422623 853966957 2066225407 441124583 595886595 1191187006 272493562 1689371118 1588590906 202212487 1522927213 483544248 718492465 1930528629 241047171 440721338 1099023960 995752675
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2466142235730839509) 1522927213 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (526504012237063040) 483544248 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (711220129753845072) 718492465 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1421740618418975831) 1930528629 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (325234547448293457) 241047171 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2016348000918297620) 440721338 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1896061831133360631) 1099023960 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (241350607135773873) 995752675 2147483647).mpr (by norm_num))
theorem SecondEncoder18N2_15 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨15+16*j.val,by omega⟩) (word 1603485305 0 0 0 0 0 0 0) = (word 1522927213 483544248 718492465 1930528629 241047171 440721338 1099023960 995752675) := by
  rw [natural_eval_four (n := 1),SecondEncoder18Double4,SecondEncoder18Twice4]
  have hl0 : laneCoefficients 1 0 (fun j : Fin 4 => FinalMessageValues ⟨15+16*j.val,by omega⟩) = (fun j : Fin 1 => FinalMessageValues ⟨15+64*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 15+16*(4*j.val+0) = 15+64*j.val
    omega
  rw [hl0]
  rw [natural_eval_one]
  simp only [Fin.val_zero,Nat.mul_zero,Nat.add_zero]
  rw [final_coordinate15]
  have hl1 : laneCoefficients 1 1 (fun j : Fin 4 => FinalMessageValues ⟨15+16*j.val,by omega⟩) = (fun j : Fin 1 => FinalMessageValues ⟨31+64*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 15+16*(4*j.val+1) = 31+64*j.val
    omega
  rw [hl1]
  rw [natural_eval_one]
  simp only [Fin.val_zero,Nat.mul_zero,Nat.add_zero]
  rw [final_coordinate31]
  have hl2 : laneCoefficients 1 2 (fun j : Fin 4 => FinalMessageValues ⟨15+16*j.val,by omega⟩) = (fun j : Fin 1 => FinalMessageValues ⟨47+64*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 15+16*(4*j.val+2) = 47+64*j.val
    omega
  rw [hl2]
  rw [natural_eval_one]
  simp only [Fin.val_zero,Nat.mul_zero,Nat.add_zero]
  rw [final_coordinate47]
  have hl3 : laneCoefficients 1 3 (fun j : Fin 4 => FinalMessageValues ⟨15+16*j.val,by omega⟩) = (fun j : Fin 1 => FinalMessageValues ⟨63+64*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 15+16*(4*j.val+3) = 63+64*j.val
    omega
  rw [hl3]
  rw [natural_eval_one]
  simp only [Fin.val_zero,Nat.mul_zero,Nat.add_zero]
  rw [final_coordinate63]
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1193549468 0 0 0 0 0 0 0)*b) SecondEncoder18N2_15Even SecondEncoder18N2_15Odd) SecondEncoder18N2_15Join
theorem SecondEncoder18N1_3Even : (word 1272612921 578931011 1613817565 1702664110 424109397 354789049 1568095370 1140580932) + (word 925115821 0 0 0 0 0 0 0) * (word 823837025 913868702 2026760216 1594309808 772270 1118324853 155076924 2105676792) = (word 1991088344 2034135357 1162661448 718666932 1874607225 1669507295 1368376779 783781624) := by
  exact scalar_horner_cells 925115821 1272612921 578931011 1613817565 1702664110 424109397 354789049 1568095370 1140580932 823837025 913868702 2026760216 1594309808 772270 1118324853 155076924 2105676792 1991088344 2034135357 1162661448 718666932 1874607225 1669507295 1368376779 783781624
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (762144667025685446) 1991088344 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (845434395115865353) 2034135357 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1874987942808794901) 1162661448 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1474921228658936478) 718666932 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (714439619193067) 1874607225 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1034580014882588362) 1669507295 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (143464117432509974) 1368376779 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1947994915332307164) 783781624 2147483647).mpr (by norm_num))
theorem SecondEncoder18N1_3Odd : (word 899587317 2121262986 1449324328 2002839166 1088670656 1261591555 936034186 337169625) + (word 925115821 0 0 0 0 0 0 0) * (word 1522927213 483544248 718492465 1930528629 241047171 440721338 1099023960 995752675) = (word 634220235 1005508731 512696847 601055377 1700162980 2005692913 650167300 1470600148) := by
  exact scalar_horner_cells 925115821 899587317 2121262986 1449324328 2002839166 1088670656 1261591555 936034186 337169625 1522927213 483544248 718492465 1930528629 241047171 440721338 1099023960 995752675 634220235 1005508731 512696847 601055377 1700162980 2005692913 650167300 1470600148
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1408884059877324190) 634220235 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (447334436099610594) 1005508731 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (664688748090113093) 512696847 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1785962579584178575) 601055377 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (222996552588063047) 1700162980 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (407718283697680053) 2005692913 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1016724453990105346) 650167300 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (921186553782740800) 1470600148 2147483647).mpr (by norm_num))
theorem SecondEncoder18N1_3Join : (word 1991088344 2034135357 1162661448 718666932 1874607225 1669507295 1368376779 783781624) + (word 401154813 0 0 0 0 0 0 0) * (word 634220235 1005508731 512696847 601055377 1700162980 2005692913 650167300 1470600148) = (word 910021033 221236443 1503909408 389671404 703101512 572473563 50019957 961188621) := by
  exact scalar_horner_cells 401154813 1991088344 2034135357 1162661448 718666932 1874607225 1669507295 1368376779 783781624 634220235 1005508731 512696847 601055377 1700162980 2005692913 650167300 1470600148 910021033 221236443 1503909408 389671404 703101512 572473563 50019957 961188621
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (254420501763329399) 910021033 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (403364668988307660) 221236443 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (205670808946636059) 1503909408 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (241116258081746433) 389671404 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (682028564186029965) 703101512 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (804593367119447564) 572473563 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (260817743018591679) 50019957 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (589938328152493948) 961188621 2147483647).mpr (by norm_num))
theorem SecondEncoder18N1_3 : naturalEval (fun j : Fin 16 => FinalMessageValues ⟨3+4*j.val,by omega⟩) (word 925115821 0 0 0 0 0 0 0) = (word 910021033 221236443 1503909408 389671404 703101512 572473563 50019957 961188621) := by
  rw [natural_eval_four (n := 4),SecondEncoder18Double2,SecondEncoder18Twice2]
  have hl0 : laneCoefficients 4 0 (fun j : Fin 16 => FinalMessageValues ⟨3+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨3+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 3+4*(4*j.val+0) = 3+16*j.val
    omega
  rw [hl0]
  rw [SecondEncoder18N2_3]
  have hl1 : laneCoefficients 4 1 (fun j : Fin 16 => FinalMessageValues ⟨3+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨7+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 3+4*(4*j.val+1) = 7+16*j.val
    omega
  rw [hl1]
  rw [SecondEncoder18N2_7]
  have hl2 : laneCoefficients 4 2 (fun j : Fin 16 => FinalMessageValues ⟨3+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨11+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 3+4*(4*j.val+2) = 11+16*j.val
    omega
  rw [hl2]
  rw [SecondEncoder18N2_11]
  have hl3 : laneCoefficients 4 3 (fun j : Fin 16 => FinalMessageValues ⟨3+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨15+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 3+4*(4*j.val+3) = 15+16*j.val
    omega
  rw [hl3]
  rw [SecondEncoder18N2_15]
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 401154813 0 0 0 0 0 0 0)*b) SecondEncoder18N1_3Even SecondEncoder18N1_3Odd) SecondEncoder18N1_3Join
theorem SecondEncoder18N0_0Even : (word 721183527 1505149274 297973861 739216006 1580134997 838885585 283096231 523030401) + (word 990614993 0 0 0 0 0 0 0) * (word 1264074044 1260701402 211829910 174578571 997312574 1651329898 1483232056 1000166421) = (word 570411810 109165594 852166917 442990158 531977883 51703223 447435820 1811257267) := by
  exact scalar_horner_cells 990614993 721183527 1505149274 297973861 739216006 1580134997 838885585 283096231 523030401 1264074044 1260701402 211829910 174578571 997312574 1651329898 1483232056 1000166421 570411810 109165594 852166917 442990158 531977883 51703223 447435820 1811257267
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1252210700969725219) 570411810 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1248869712022469460) 109165594 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (209841885109814491) 852166917 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (172940150628331009) 442990158 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (987952790091956979) 531977883 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1635832156186846299) 51703223 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1469311913054911839) 447435820 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (990779852660780454) 1811257267 2147483647).mpr (by norm_num))
theorem SecondEncoder18N0_0Odd : (word 869353194 749087117 1922968677 336258457 1455634545 1756134980 2019780080 103900784) + (word 990614993 0 0 0 0 0 0 0) * (word 910021033 221236443 1503909408 389671404 703101512 572473563 50019957 961188621) = (word 93926996 258349392 968506936 995362625 1227352222 1192650388 1245876308 514233420) := by
  exact scalar_horner_cells 990614993 869353194 749087117 1922968677 336258457 1455634545 1756134980 2019780080 103900784 910021033 221236443 1503909408 389671404 703101512 572473563 50019957 961188621 93926996 258349392 968506936 995362625 1227352222 1192650388 1245876308 514233420
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (901480480104500963) 93926996 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (219160138182877016) 258349392 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1489795209601522821) 968506936 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (386014335482018629) 995362625 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (696502900843803961) 1227352222 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (567100896360065039) 1192650388 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (49550521373195381) 1245876308 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (952167859167495437) 514233420 2147483647).mpr (by norm_num))
theorem SecondEncoder18N0_0Join : (word 570411810 109165594 852166917 442990158 531977883 51703223 447435820 1811257267) + (word 1371490195 0 0 0 0 0 0 0) * (word 93926996 258349392 968506936 995362625 1227352222 1192650388 1245876308 514233420) = (word 2001378175 1806504964 1218734781 437093576 1841188606 355944650 654612631 2097482468) := by
  exact scalar_horner_cells 1371490195 570411810 109165594 852166917 442990158 531977883 51703223 447435820 1811257267 93926996 258349392 968506936 995362625 1227352222 1192650388 1245876308 514233420 2001378175 1806504964 1218734781 437093576 1841188606 355944650 654612631 2097482468
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (128819954630216030) 2001378175 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (354323658121377034) 1806504964 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1328297767365659437) 1218734781 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1365130081099952033) 437093576 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1683301538816441173) 1841188606 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1635708313256648883) 355944650 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1708707141052235880) 654612631 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (705266095282574167) 2097482468 2147483647).mpr (by norm_num))
theorem SecondEncoder18N0_0 : naturalEval (fun j : Fin 64 => FinalMessageValues ⟨0+1*j.val,by omega⟩) (word 990614993 0 0 0 0 0 0 0) = (word 2001378175 1806504964 1218734781 437093576 1841188606 355944650 654612631 2097482468) := by
  rw [natural_eval_four (n := 16),SecondEncoder18Double0,SecondEncoder18Twice0]
  have hl0 : laneCoefficients 16 0 (fun j : Fin 64 => FinalMessageValues ⟨0+1*j.val,by omega⟩) = (fun j : Fin 16 => FinalMessageValues ⟨0+4*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 0+1*(4*j.val+0) = 0+4*j.val
    omega
  rw [hl0]
  rw [SecondEncoder18N1_0]
  have hl1 : laneCoefficients 16 1 (fun j : Fin 64 => FinalMessageValues ⟨0+1*j.val,by omega⟩) = (fun j : Fin 16 => FinalMessageValues ⟨1+4*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 0+1*(4*j.val+1) = 1+4*j.val
    omega
  rw [hl1]
  rw [SecondEncoder18N1_1]
  have hl2 : laneCoefficients 16 2 (fun j : Fin 64 => FinalMessageValues ⟨0+1*j.val,by omega⟩) = (fun j : Fin 16 => FinalMessageValues ⟨2+4*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 0+1*(4*j.val+2) = 2+4*j.val
    omega
  rw [hl2]
  rw [SecondEncoder18N1_2]
  have hl3 : laneCoefficients 16 3 (fun j : Fin 64 => FinalMessageValues ⟨0+1*j.val,by omega⟩) = (fun j : Fin 16 => FinalMessageValues ⟨3+4*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 0+1*(4*j.val+3) = 3+4*j.val
    omega
  rw [hl3]
  rw [SecondEncoder18N1_3]
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1371490195 0 0 0 0 0 0 0)*b) SecondEncoder18N0_0Even SecondEncoder18N0_0Odd) SecondEncoder18N0_0Join
theorem SecondEncoder18Actual : ConcreteProjection.secondEncoder FinalMessageValues
    (parentIndex (pinnedQueries ⟨18,by omega⟩)) = Second18Value := by
  unfold ConcreteProjection.secondEncoder
  change naturalEval FinalMessageValues (algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (AspisV5FriReleasedLineGeometry.storedLine16X ⟨30350,by omega⟩)) = _
  rw [SecondEncoder18X]
  rw [show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (990614993:ZMod AspisCircleGroupOrder.P) = (word 990614993 0 0 0 0 0 0 0) from embedded_scalar_word 990614993,Second18Value]
  simpa only [Nat.one_mul,Nat.zero_add] using SecondEncoder18N0_0
#print axioms SecondEncoder18X
#print axioms SecondEncoder18Actual
end AspisRefine.PinnedArithmetic
