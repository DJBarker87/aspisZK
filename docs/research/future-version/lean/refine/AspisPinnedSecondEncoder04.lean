import AspisPinnedSecondEncoder03
import AspisPinnedNaturalEvalCells
import AspisPinnedScalarHornerCells
import R1NaturalEmbedding
import AspisPinnedFinalCoordinates
import AspisPinnedSecondValue04
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AspisR1 AspisCircleTensorBinding AspisCircleGroupOrder
open AspisRefine.Pinned
attribute [local irreducible] naturalEval FinalMessageValues word
theorem CirclePower829005824 : (g^(829005824:Nat)).val = (1636178003,1781480915) := by
  exact circle_power_even 414502912 1721215010 168922505 1636178003 1781480915 CirclePower414502912 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2934046297953825075) 1636178003 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (581503902265600100) 1781480915 2147483647).mpr (by norm_num))
theorem SecondEncoder04X : AspisV5FriReleasedLineGeometry.storedLine16X ⟨52038,by omega⟩ = (1636178003:ZMod AspisCircleGroupOrder.P) := by
  unfold AspisV5FriReleasedLineGeometry.storedLine16X AspisV5FriReleasedLineGeometry.storedLine16Point AspisV5FriReleasedLineGeometry.line16Point
  change AspisCircleGroupOrder.X (g^(829005824:Int)) = _
  exact circle_nat_coordinate 829005824 1636178003 1781480915 CirclePower829005824
theorem SecondEncoder04Double0 : doubledFactor ((word 1636178003 0 0 0 0 0 0 0)) 1 = (word 1392699523 0 0 0 0 0 0 0) := by
  have h : doubledFactor (1636178003 : ZMod AspisCircleGroupOrder.P) 1 = 1392699523 := doubled_cell _ _ (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (5354156915002136017) 1392699523 2147483647).mpr (by norm_num))
  have hm := congrArg (algebraMap (ZMod AspisCircleGroupOrder.P) WideExact) h
  rw [NaturalEmbedding.map_doubledFactor] at hm
  rw [show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (1636178003:ZMod AspisCircleGroupOrder.P) = (word 1636178003 0 0 0 0 0 0 0) from embedded_scalar_word 1636178003,show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (1392699523:ZMod AspisCircleGroupOrder.P) = (word 1392699523 0 0 0 0 0 0 0) from embedded_scalar_word 1392699523] at hm
  exact hm
theorem SecondEncoder04Double1 : doubledFactor ((word 1392699523 0 0 0 0 0 0 0)) 1 = (word 975106375 0 0 0 0 0 0 0) := by
  have h : doubledFactor (1392699523 : ZMod AspisCircleGroupOrder.P) 1 = 975106375 := doubled_cell _ _ (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3879223922728855057) 975106375 2147483647).mpr (by norm_num))
  have hm := congrArg (algebraMap (ZMod AspisCircleGroupOrder.P) WideExact) h
  rw [NaturalEmbedding.map_doubledFactor] at hm
  rw [show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (1392699523:ZMod AspisCircleGroupOrder.P) = (word 1392699523 0 0 0 0 0 0 0) from embedded_scalar_word 1392699523,show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (975106375:ZMod AspisCircleGroupOrder.P) = (word 975106375 0 0 0 0 0 0 0) from embedded_scalar_word 975106375] at hm
  exact hm
theorem SecondEncoder04Double2 : doubledFactor ((word 975106375 0 0 0 0 0 0 0)) 1 = (word 1826465703 0 0 0 0 0 0 0) := by
  have h : doubledFactor (975106375 : ZMod AspisCircleGroupOrder.P) 1 = 1826465703 := doubled_cell _ _ (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1901664885131281249) 1826465703 2147483647).mpr (by norm_num))
  have hm := congrArg (algebraMap (ZMod AspisCircleGroupOrder.P) WideExact) h
  rw [NaturalEmbedding.map_doubledFactor] at hm
  rw [show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (975106375:ZMod AspisCircleGroupOrder.P) = (word 975106375 0 0 0 0 0 0 0) from embedded_scalar_word 975106375,show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (1826465703:ZMod AspisCircleGroupOrder.P) = (word 1826465703 0 0 0 0 0 0 0) from embedded_scalar_word 1826465703] at hm
  exact hm
theorem SecondEncoder04Double3 : doubledFactor ((word 1826465703 0 0 0 0 0 0 0)) 1 = (word 1366405985 0 0 0 0 0 0 0) := by
  have h : doubledFactor (1826465703 : ZMod AspisCircleGroupOrder.P) 1 = 1366405985 := doubled_cell _ _ (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (6671953928470568417) 1366405985 2147483647).mpr (by norm_num))
  have hm := congrArg (algebraMap (ZMod AspisCircleGroupOrder.P) WideExact) h
  rw [NaturalEmbedding.map_doubledFactor] at hm
  rw [show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (1826465703:ZMod AspisCircleGroupOrder.P) = (word 1826465703 0 0 0 0 0 0 0) from embedded_scalar_word 1826465703,show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (1366405985:ZMod AspisCircleGroupOrder.P) = (word 1366405985 0 0 0 0 0 0 0) from embedded_scalar_word 1366405985] at hm
  exact hm
theorem SecondEncoder04Double4 : doubledFactor ((word 1366405985 0 0 0 0 0 0 0)) 1 = (word 1581919630 0 0 0 0 0 0 0) := by
  have h : doubledFactor (1366405985 : ZMod AspisCircleGroupOrder.P) 1 = 1581919630 := doubled_cell _ _ (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3734130631687640449) 1581919630 2147483647).mpr (by norm_num))
  have hm := congrArg (algebraMap (ZMod AspisCircleGroupOrder.P) WideExact) h
  rw [NaturalEmbedding.map_doubledFactor] at hm
  rw [show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (1366405985:ZMod AspisCircleGroupOrder.P) = (word 1366405985 0 0 0 0 0 0 0) from embedded_scalar_word 1366405985,show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (1581919630:ZMod AspisCircleGroupOrder.P) = (word 1581919630 0 0 0 0 0 0 0) from embedded_scalar_word 1581919630] at hm
  exact hm
theorem SecondEncoder04Double5 : doubledFactor ((word 1581919630 0 0 0 0 0 0 0)) 1 = (word 1464906066 0 0 0 0 0 0 0) := by
  have h : doubledFactor (1581919630 : ZMod AspisCircleGroupOrder.P) 1 = 1464906066 := doubled_cell _ _ (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (5004939431558673799) 1464906066 2147483647).mpr (by norm_num))
  have hm := congrArg (algebraMap (ZMod AspisCircleGroupOrder.P) WideExact) h
  rw [NaturalEmbedding.map_doubledFactor] at hm
  rw [show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (1581919630:ZMod AspisCircleGroupOrder.P) = (word 1581919630 0 0 0 0 0 0 0) from embedded_scalar_word 1581919630,show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (1464906066:ZMod AspisCircleGroupOrder.P) = (word 1464906066 0 0 0 0 0 0 0) from embedded_scalar_word 1464906066] at hm
  exact hm
theorem SecondEncoder04Twice0 : doubledFactor (word 1636178003 0 0 0 0 0 0 0) 2 = (word 975106375 0 0 0 0 0 0 0) := by
  rw [show (2:Nat) = 1+1 from rfl,AspisV5FriNaturalBasisRadix4.doubledFactor_add,SecondEncoder04Double0,SecondEncoder04Double1]
theorem SecondEncoder04Twice2 : doubledFactor (word 975106375 0 0 0 0 0 0 0) 2 = (word 1366405985 0 0 0 0 0 0 0) := by
  rw [show (2:Nat) = 1+1 from rfl,AspisV5FriNaturalBasisRadix4.doubledFactor_add,SecondEncoder04Double2,SecondEncoder04Double3]
theorem SecondEncoder04Twice4 : doubledFactor (word 1366405985 0 0 0 0 0 0 0) 2 = (word 1464906066 0 0 0 0 0 0 0) := by
  rw [show (2:Nat) = 1+1 from rfl,AspisV5FriNaturalBasisRadix4.doubledFactor_add,SecondEncoder04Double4,SecondEncoder04Double5]
theorem SecondEncoder04N2_0Even : (word 1213667367 813612957 1407149891 1066313972 1402109752 1212378485 230946242 1892204200) + (word 1366405985 0 0 0 0 0 0 0) * (word 751593879 808070751 1584866399 35810466 1361495387 1063123509 215986458 1841095909) = (word 784848237 343619761 1182591703 1466746486 1259308683 1602817188 1174813747 1565498322) := by
  exact scalar_horner_cells 1366405985 1213667367 813612957 1407149891 1066313972 1402109752 1212378485 230946242 1892204200 751593879 808070751 1584866399 35810466 1361495387 1063123509 215986458 1841095909 784848237 343619761 1182591703 1466746486 1259308683 1602817188 1174813747 1565498322
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1026982375768633182) 784848237 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1104152711283457692) 343619761 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2165570934426147906) 1182591703 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (48931636134352982) 1466746486 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1860355446748800947) 1259308683 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1452658326704179850) 1602817188 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (295125189121097372) 1174813747 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2515684470908819565) 1565498322 2147483647).mpr (by norm_num))
theorem SecondEncoder04N2_0Odd : (word 965491571 1577915901 90082722 1860944331 981936563 583530391 400888017 390354927) + (word 1366405985 0 0 0 0 0 0 0) * (word 1302875526 934732730 698845500 1146617063 597313715 1779758593 1722077052 1102277409) = (word 605407665 1579263772 483100285 1049329105 1769742496 665608144 1282857841 1418127538) := by
  exact scalar_horner_cells 1366405985 965491571 1577915901 90082722 1860944331 981936563 583530391 400888017 390354927 1302875526 934732730 698845500 1146617063 597313715 1779758593 1722077052 1102277409 605407665 1579263772 483100285 1049329105 1769742496 665608144 1282857841 1418127538
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1780256917401914681) 605407665 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1277224398225304951) 1579263772 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (954906673880400222) 483100285 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1566744419247266386) 1049329105 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (816173036080520838) 1769742496 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2431872793913909496) 665608144 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2353056390884844237) 1282857841 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1506158449178247792) 1418127538 2147483647).mpr (by norm_num))
theorem SecondEncoder04N2_0Join : (word 784848237 343619761 1182591703 1466746486 1259308683 1602817188 1174813747 1565498322) + (word 1581919630 0 0 0 0 0 0 0) * (word 605407665 1579263772 483100285 1049329105 1769742496 665608144 1282857841 1418127538) = (word 1829813289 284498407 1633526746 1483144369 463079567 1566004775 964979446 1422133125) := by
  exact scalar_horner_cells 1581919630 784848237 343619761 1182591703 1466746486 1259308683 1602817188 1174813747 1565498322 605407665 1579263772 483100285 1049329105 1769742496 665608144 1282857841 1418127538 1829813289 284498407 1633526746 1483144369 463079567 1566004775 964979446 1422133125
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (957706270200812187) 1829813289 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2498268362218264121) 284498407 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (764225825282686253) 1633526746 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1659954310996577636) 1483144369 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2799590395726905163) 463079567 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1052938590484283908) 1566004775 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2029378002352132577) 964979446 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2243363791771269262) 1422133125 2147483647).mpr (by norm_num))
theorem SecondEncoder04N2_0 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨0+16*j.val,by omega⟩) (word 1366405985 0 0 0 0 0 0 0) = (word 1829813289 284498407 1633526746 1483144369 463079567 1566004775 964979446 1422133125) := by
  rw [natural_eval_four (n := 1),SecondEncoder04Double4,SecondEncoder04Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1581919630 0 0 0 0 0 0 0)*b) SecondEncoder04N2_0Even SecondEncoder04N2_0Odd) SecondEncoder04N2_0Join
theorem SecondEncoder04N2_4Even : (word 826798254 1904578664 1291927052 1994897758 289426841 727445281 869799204 1927009626) + (word 1366405985 0 0 0 0 0 0 0) * (word 1427230089 1648723266 2446663 1517011596 2000549500 628428508 932028528 208088860) = (word 676819351 1018396118 288748564 2014893920 1739491422 2030812601 746137597 2066060095) := by
  exact scalar_horner_cells 1366405985 826798254 1904578664 1291927052 1994897758 289426841 727445281 869799204 1927009626 1427230089 1648723266 2446663 1517011596 2000549500 628428508 932028528 208088860 676819351 1018396118 288748564 2014893920 1739491422 2030812601 746137597 2066060095
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1950175736408480919) 676819351 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2252825340175725674) 1018396118 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3343136258405107) 288748564 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2072853726083699818) 2014893920 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2733562810378184341) 1739491422 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (858688475203265661) 2030812601 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1273529359719739284) 746137597 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (284333865642836726) 2066060095 2147483647).mpr (by norm_num))
theorem SecondEncoder04N2_4Odd : (word 97059888 1029978200 684868367 976842103 2067396965 1332387641 1084141282 1404862811) + (word 1366405985 0 0 0 0 0 0 0) * (word 1258828241 1939959230 1850357758 1336006516 73321534 1793716322 799233515 500617635) = (word 2092424521 1169917271 862127057 286348092 874157555 1181498580 1755331392 94788414) := by
  exact scalar_horner_cells 1366405985 97059888 1029978200 684868367 976842103 2067396965 1332387641 1084141282 1404862811 1258828241 1939959230 1850357758 1336006516 73321534 1793716322 799233515 500617635 2092424521 1169917271 862127057 286348092 874157555 1181498580 1755331392 94788414
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1720070442686482273) 2092424521 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2650771903557969750) 1169917271 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2528339915607249997) 862127057 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1825527300438240363) 286348092 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (100186984954377955) 874157555 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2450944719105374811) 1181498580 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1092077459392728557) 1755331392 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (684046934065408286) 94788414 2147483647).mpr (by norm_num))
theorem SecondEncoder04N2_4Join : (word 676819351 1018396118 288748564 2014893920 1739491422 2030812601 746137597 2066060095) + (word 1581919630 0 0 0 0 0 0 0) * (word 2092424521 1169917271 862127057 286348092 874157555 1181498580 1755331392 94788414) = (word 1228100166 296476223 2014465367 524364768 862528561 820972449 1297519327 59475669) := by
  exact scalar_horner_cells 1581919630 676819351 1018396118 288748564 2014893920 1739491422 2030812601 746137597 2066060095 2092424521 1169917271 862127057 286348092 874157555 1181498580 1755331392 94788414 1228100166 296476223 2014465367 524364768 862528561 820972449 1297519327 59475669
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3310047424740066581) 1228100166 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1850715097489325848) 296476223 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1363815715311177474) 2014465367 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (452979669762739880) 524364768 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1382846997706796072) 862528561 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1869035798549938001) 820972449 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2776793186906162557) 1297519327 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (149947654869226915) 59475669 2147483647).mpr (by norm_num))
theorem SecondEncoder04N2_4 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨4+16*j.val,by omega⟩) (word 1366405985 0 0 0 0 0 0 0) = (word 1228100166 296476223 2014465367 524364768 862528561 820972449 1297519327 59475669) := by
  rw [natural_eval_four (n := 1),SecondEncoder04Double4,SecondEncoder04Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1581919630 0 0 0 0 0 0 0)*b) SecondEncoder04N2_4Even SecondEncoder04N2_4Odd) SecondEncoder04N2_4Join
theorem SecondEncoder04N2_8Even : (word 40985726 2077261552 815186184 1221210842 1266598038 1679999064 600855812 1700107522) + (word 1366405985 0 0 0 0 0 0 0) * (word 2032020984 1186504707 368739285 347985122 1258351098 1129109443 119468654 1066674864) = (word 277735150 553246831 1387376927 1736863706 1803840075 973292268 1327694696 1182207645) := by
  exact scalar_horner_cells 1366405985 40985726 2077261552 815186184 1221210842 1266598038 1679999064 600855812 1700107522 2032020984 1186504707 368739285 347985122 1258351098 1129109443 119468654 1066674864 277735150 553246831 1387376927 1736863706 1803840075 973292268 1327694696 1182207645
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2776565634224174966) 277735150 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1621247134952732947) 553246831 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (503847566743806909) 1387376927 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (475488954612966012) 1736863706 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1719418472805119568) 1803840075 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1542821902315215419) 973292268 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (163242684446350002) 1327694696 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1457510919918768562) 1182207645 2147483647).mpr (by norm_num))
theorem SecondEncoder04N2_8Odd : (word 304505542 569595373 1126667917 1742760777 2052679802 970299213 2121408984 1852620772) + (word 1366405985 0 0 0 0 0 0 0) * (word 750890526 2056811945 1172644005 256225607 1486534926 1124832238 110081123 294948549) = (word 1778427911 1721202385 1058695413 759949133 300740263 2120151109 1827043473 1554986923) := by
  exact scalar_horner_cells 1366405985 304505542 569595373 1126667917 1742760777 2052679802 970299213 2121408984 1852620772 750890526 2056811945 1172644005 256225607 1486534926 1124832238 110081123 294948549 1778427911 1721202385 1058695413 759949133 300740263 2120151109 1827043473 1554986923
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1026021309110703652) 1778427911 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2810440152237086198) 1721202385 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1602307787833037842) 1058695413 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (350108204657818672) 759949133 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2031210221850611912) 300740263 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1536977503094443643) 2120151109 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (150415507424130139) 1827043473 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (403019464473286537) 1554986923 2147483647).mpr (by norm_num))
theorem SecondEncoder04N2_8Join : (word 277735150 553246831 1387376927 1736863706 1803840075 973292268 1327694696 1182207645) + (word 1581919630 0 0 0 0 0 0 0) * (word 1778427911 1721202385 1058695413 759949133 300740263 2120151109 1827043473 1554986923) = (word 1821392720 182269107 1931014355 585712494 1583253643 703700610 575520097 572875170) := by
  exact scalar_horner_cells 1581919630 277735150 553246831 1387376927 1736863706 1803840075 973292268 1327694696 1182207645 1778427911 1721202385 1058695413 759949133 300740263 2120151109 1827043473 1554986923 1821392720 182269107 1931014355 585712494 1583253643 703700610 575520097 572875170
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2813330023228528080) 1821392720 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2722803840587564381) 182269107 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1674771057403034117) 1931014355 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1202178453031044496) 585712494 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (475746927374902765) 1583253643 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3353908658866661938) 703700610 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2890235936129769686) 575520097 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2459864339069206135) 572875170 2147483647).mpr (by norm_num))
theorem SecondEncoder04N2_8 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨8+16*j.val,by omega⟩) (word 1366405985 0 0 0 0 0 0 0) = (word 1821392720 182269107 1931014355 585712494 1583253643 703700610 575520097 572875170) := by
  rw [natural_eval_four (n := 1),SecondEncoder04Double4,SecondEncoder04Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1581919630 0 0 0 0 0 0 0)*b) SecondEncoder04N2_8Even SecondEncoder04N2_8Odd) SecondEncoder04N2_8Join
theorem SecondEncoder04N2_12Even : (word 791729310 1099013888 1545474896 546014370 1055382302 600854957 2017071000 1058194325) + (word 1366405985 0 0 0 0 0 0 0) * (word 770888467 789102194 1194338439 133011904 1639320894 179525265 1889270345 1780791738) = (word 761827878 1899679320 1234602340 1725918347 1152334244 890994615 238332967 1031649219) := by
  exact scalar_horner_cells 1366405985 791729310 1099013888 1545474896 546014370 1055382302 600854957 2017071000 1058194325 770888467 789102194 1194338439 133011904 1639320894 179525265 1889270345 1780791738 761827878 1899679320 1234602340 1725918347 1152334244 890994615 238332967 1031649219
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1053346615868004305) 761827878 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1078233961757244978) 1899679320 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1631951192710632311) 1234602340 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (181748262247859810) 1725918347 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2239977881952532892) 1152334244 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (245304397155565982) 890994615 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2581510308708085825) 238332967 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2433284489899946255) 1031649219 2147483647).mpr (by norm_num))
theorem SecondEncoder04N2_12Odd : (word 878102572 1824698862 588449883 976673936 1935660151 432607327 1589278674 1719400223) + (word 1366405985 0 0 0 0 0 0 0) * (word 1048225283 566912653 422006833 857647012 404532783 1625677519 1380713545 1934286288) = (word 83354931 920993098 514647712 200727678 1964982940 565429127 1713199010 1897807095) := by
  exact scalar_horner_cells 1366405985 878102572 1824698862 588449883 976673936 1935660151 432607327 1589278674 1719400223 1048225283 566912653 422006833 857647012 404532783 1625677519 1380713545 1934286288 83354931 920993098 514647712 200727678 1964982940 565429127 1713199010 1897807095
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1432301301197621327) 83354931 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (774632843856127067) 920993098 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (576632662910545388) 514647712 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1171894011190840756) 200727678 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (552756017755566406) 1964982940 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2221335492074158542) 565429127 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1886615253047845499) 1713199010 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2643020362346033903) 1897807095 2147483647).mpr (by norm_num))
theorem SecondEncoder04N2_12Join : (word 761827878 1899679320 1234602340 1725918347 1152334244 890994615 238332967 1031649219) + (word 1581919630 0 0 0 0 0 0 0) * (word 83354931 920993098 514647712 200727678 1964982940 565429127 1713199010 1897807095) = (word 10131671 1006434424 853628514 2009864533 437939417 805976860 1995406252 1907668552) := by
  exact scalar_horner_cells 1581919630 761827878 1899679320 1234602340 1725918347 1152334244 890994615 238332967 1031649219 83354931 920993098 514647712 200727678 1964982940 565429127 1713199010 1897807095 10131671 1006434424 853628514 2009864533 437939417 805976860 1995406252 1907668552
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (131860802368023408) 10131671 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1456937062720393060) 1006434424 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (814131319381988900) 853628514 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (317535055838437487) 2009864533 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3108445086553446444) 437939417 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (894463436266057625) 805976860 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2710143144253899267) 1995406252 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3002178298565424069) 1907668552 2147483647).mpr (by norm_num))
theorem SecondEncoder04N2_12 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨12+16*j.val,by omega⟩) (word 1366405985 0 0 0 0 0 0 0) = (word 10131671 1006434424 853628514 2009864533 437939417 805976860 1995406252 1907668552) := by
  rw [natural_eval_four (n := 1),SecondEncoder04Double4,SecondEncoder04Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1581919630 0 0 0 0 0 0 0)*b) SecondEncoder04N2_12Even SecondEncoder04N2_12Odd) SecondEncoder04N2_12Join
theorem SecondEncoder04N1_0Even : (word 1829813289 284498407 1633526746 1483144369 463079567 1566004775 964979446 1422133125) + (word 975106375 0 0 0 0 0 0 0) * (word 1228100166 296476223 2014465367 524364768 862528561 820972449 1297519327 59475669) = (word 741435102 490812076 1710706598 1345920483 1206600985 1722566231 202048111 989267475) := by
  exact scalar_horner_cells 975106375 1829813289 284498407 1633526746 1483144369 463079567 1566004775 964979446 1422133125 1228100166 296476223 2014465367 524364768 862528561 820972449 1297519327 59475669 741435102 490812076 1710706598 1345920483 1206600985 1722566231 202048111 989267475
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1197528302834971539) 741435102 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (289095855367720032) 490812076 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1964318023211941371) 1710706598 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (511311429585340369) 1345920483 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (841057098913755942) 1206600985 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (800535470285267150) 1722566231 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1265219368408389071) 202048111 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (57995105421423000) 989267475 2147483647).mpr (by norm_num))
theorem SecondEncoder04N1_0Odd : (word 1821392720 182269107 1931014355 585712494 1583253643 703700610 575520097 572875170) + (word 975106375 0 0 0 0 0 0 0) * (word 10131671 1006434424 853628514 2009864533 437939417 805976860 1995406252 1907668552) = (word 1087061138 1027356399 478187487 1891156002 1936935538 2038800130 1045379697 720312035) := by
  exact scalar_horner_cells 975106375 1821392720 182269107 1931014355 585712494 1583253643 703700610 575520097 572875170 10131671 1006434424 853628514 2009864533 437939417 805976860 1995406252 1907668552 1087061138 1027356399 478187487 1891156002 1936935538 2038800130 1045379697 720312035
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (9879458802895345) 1087061138 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (981380623044122107) 1027356399 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (832378607814191105) 478187487 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1959831719600410369) 1891156002 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (427037518963737018) 1936935538 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (785913174992183110) 2038800130 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1945733357615576597) 1045379697 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1860179767015094170) 720312035 2147483647).mpr (by norm_num))
theorem SecondEncoder04N1_0Join : (word 741435102 490812076 1710706598 1345920483 1206600985 1722566231 202048111 989267475) + (word 1826465703 0 0 0 0 0 0 0) * (word 1087061138 1027356399 478187487 1891156002 1936935538 2038800130 1045379697 720312035) = (word 510580476 1271319066 997226449 1934472910 206333582 1537637551 895850717 1599610241) := by
  exact scalar_horner_cells 1826465703 741435102 490812076 1710706598 1345920483 1206600985 1722566231 202048111 989267475 1087061138 1027356399 478187487 1891156002 1936935538 2038800130 1045379697 720312035 510580476 1271319066 997226449 1934472910 206333582 1537637551 895850717 1599610241
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1985479886362585116) 510580476 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1876431228021895573) 1271319066 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (873393046319964959) 997226449 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3454131578021519889) 1934472910 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3537746330285454199) 206333582 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3723798514439507621) 1537637551 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1909350163385080102) 895850717 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1315625228374903080) 1599610241 2147483647).mpr (by norm_num))
theorem SecondEncoder04N1_0 : naturalEval (fun j : Fin 16 => FinalMessageValues ⟨0+4*j.val,by omega⟩) (word 975106375 0 0 0 0 0 0 0) = (word 510580476 1271319066 997226449 1934472910 206333582 1537637551 895850717 1599610241) := by
  rw [natural_eval_four (n := 4),SecondEncoder04Double2,SecondEncoder04Twice2]
  have hl0 : laneCoefficients 4 0 (fun j : Fin 16 => FinalMessageValues ⟨0+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨0+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 0+4*(4*j.val+0) = 0+16*j.val
    omega
  rw [hl0]
  rw [SecondEncoder04N2_0]
  have hl1 : laneCoefficients 4 1 (fun j : Fin 16 => FinalMessageValues ⟨0+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨4+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 0+4*(4*j.val+1) = 4+16*j.val
    omega
  rw [hl1]
  rw [SecondEncoder04N2_4]
  have hl2 : laneCoefficients 4 2 (fun j : Fin 16 => FinalMessageValues ⟨0+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨8+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 0+4*(4*j.val+2) = 8+16*j.val
    omega
  rw [hl2]
  rw [SecondEncoder04N2_8]
  have hl3 : laneCoefficients 4 3 (fun j : Fin 16 => FinalMessageValues ⟨0+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨12+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 0+4*(4*j.val+3) = 12+16*j.val
    omega
  rw [hl3]
  rw [SecondEncoder04N2_12]
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1826465703 0 0 0 0 0 0 0)*b) SecondEncoder04N1_0Even SecondEncoder04N1_0Odd) SecondEncoder04N1_0Join
theorem SecondEncoder04N2_1Even : (word 2002895451 953660078 557004559 920382345 1892417994 1292801089 1711431510 1448758410) + (word 1366405985 0 0 0 0 0 0 0) * (word 1240286347 673037698 1145852876 1041509897 748559103 1277064078 817980808 343424958) = (word 1285209207 428268374 355963771 724210148 461846682 260147646 290824494 2053149878) := by
  exact scalar_horner_cells 1366405985 2002895451 953660078 557004559 920382345 1892417994 1292801089 1711431510 1448758410 1240286347 673037698 1145852876 1041509897 748559103 1277064078 817980808 343424958 1285209207 428268374 355963771 724210148 461846682 260147646 290824494 2053149878
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1694734689657482246) 1285209207 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (919642739631482608) 428268374 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1565700228252867419) 355963771 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1423125357617915890) 724210148 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1022835640357849449) 461846682 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1744988000700507919) 260147646 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1117693873377767390) 290824494 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (469257919458332040) 2053149878 2147483647).mpr (by norm_num))
theorem SecondEncoder04N2_1Odd : (word 1472111981 135957766 700456534 1921974776 1274128909 1677442717 949319292 707987642) + (word 1366405985 0 0 0 0 0 0 0) * (word 586924800 1377695922 325141626 1964622932 1501305823 1360114342 938685863 1726292752) = (word 1270803740 1730946914 1688937196 1563391204 282340648 276150221 596716245 705816694) := by
  exact scalar_horner_cells 1366405985 1472111981 135957766 700456534 1921974776 1274128909 1677442717 949319292 707987642 586924800 1377695922 325141626 1964622932 1501305823 1360114342 938685863 1726292752 1270803740 1730946914 1688937196 1563391204 282340648 276150221 596716245 705816694
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (801977560937039981) 1270803740 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1882491953466850936) 1730946914 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (444275464439488144) 1688937196 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2684472534475022796) 1563391204 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2051393263136679564) 282340648 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1858468378870579587) 276150221 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1282625982187409347) 596716245 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2358816748902908362) 705816694 2147483647).mpr (by norm_num))
theorem SecondEncoder04N2_1Join : (word 1285209207 428268374 355963771 724210148 461846682 260147646 290824494 2053149878) + (word 1581919630 0 0 0 0 0 0 0) * (word 1270803740 1730946914 1688937196 1563391204 282340648 276150221 596716245 705816694) = (word 1779714422 1095050461 195588813 2039895757 119398043 1434354520 36179038 457559093) := by
  exact scalar_horner_cells 1581919630 1285209207 428268374 355963771 724210148 461846682 260147646 290824494 2053149878 1270803740 1730946914 1688937196 1563391204 282340648 276150221 596716245 705816694 1779714422 1095050461 195588813 2039895757 119398043 1434354520 36179038 457559093
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2010309383468625407) 1779714422 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2738218902172790194) 1095050461 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2671762904545521251) 195588813 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2473159235701144668) 2039895757 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (446640213879966922) 119398043 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (436847455688885876) 1434354520 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (943957141796213844) 36179038 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1116545285473453098) 457559093 2147483647).mpr (by norm_num))
theorem SecondEncoder04N2_1 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨1+16*j.val,by omega⟩) (word 1366405985 0 0 0 0 0 0 0) = (word 1779714422 1095050461 195588813 2039895757 119398043 1434354520 36179038 457559093) := by
  rw [natural_eval_four (n := 1),SecondEncoder04Double4,SecondEncoder04Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1581919630 0 0 0 0 0 0 0)*b) SecondEncoder04N2_1Even SecondEncoder04N2_1Odd) SecondEncoder04N2_1Join
theorem SecondEncoder04N2_5Even : (word 701766016 1786921711 929497062 45896138 1452004862 952601227 536486153 158584055) + (word 1366405985 0 0 0 0 0 0 0) * (word 1365805159 507202732 734531367 1262848629 1131543424 67322234 1552721576 1738479331) = (word 437470263 750712152 1407156284 2054124957 1174449098 137578420 2094528005 954067487) := by
  exact scalar_horner_cells 1366405985 701766016 1786921711 929497062 45896138 1452004862 952601227 536486153 158584055 1365805159 507202732 734531367 1262848629 1131543424 67322234 1552721576 1738479331 437470263 750712152 1407156284 2054124957 1174449098 137578420 2094528005 954067487
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1866244344303242631) 437470263 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (693044850400072731) 750712152 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1003668056968528557) 1407156284 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1725563924860540703) 2054124957 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1546147708292997502) 1174449098 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (91989504413771717) 137578420 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2121648055021518513) 2094528005 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2375468562835780090) 954067487 2147483647).mpr (by norm_num))
theorem SecondEncoder04N2_5Odd : (word 1699573066 1829985965 1037842756 1048156995 495356252 1641777978 2106411162 827264285) + (word 1366405985 0 0 0 0 0 0 0) * (word 1580943388 847150595 933493053 1665921149 192178774 494935171 1063671361 2136126097) = (word 2038467564 865148157 1855422677 1791124481 138202640 1055799385 1571520002 1183090558) := by
  exact scalar_horner_cells 1366405985 1699573066 1829985965 1037842756 1048156995 495356252 1641777978 2106411162 827264285 1580943388 847150595 933493053 1665921149 192178774 494935171 1063671361 2136126097 2038467564 865148157 1855422677 1791124481 138202640 1055799385 1571520002 1183090558
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2160210509008950246) 2038467564 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1157551645034297040) 865148157 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1275530495612964961) 1855422677 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2276324629579833760) 1791124481 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (262594227478918642) 138202640 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (676282381483176413) 1055799385 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1453406915849906747) 1571520002 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2918815484482754830) 1183090558 2147483647).mpr (by norm_num))
theorem SecondEncoder04N2_5Join : (word 437470263 750712152 1407156284 2054124957 1174449098 137578420 2094528005 954067487) + (word 1581919630 0 0 0 0 0 0 0) * (word 2038467564 865148157 1855422677 1791124481 138202640 1055799385 1571520002 1183090558) = (word 196226416 913569335 311935218 1925561085 2124756499 1985189777 78802471 1150314811) := by
  exact scalar_horner_cells 1581919630 437470263 750712152 1407156284 2054124957 1174449098 137578420 2094528005 954067487 2038467564 865148157 1855422677 1791124481 138202640 1055799385 1571520002 1183090558 196226416 913569335 311935218 1925561085 2124756499 1985189777 78802471 1150314811
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3224691855047351583) 196226416 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1368594853167334062) 913569335 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2935129556100605794) 311935218 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2833414978321586987) 1925561085 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (218625470308272298) 2124756499 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1670189772611005970) 1985189777 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2486018342195967265) 78802471 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1871554178721921027) 1150314811 2147483647).mpr (by norm_num))
theorem SecondEncoder04N2_5 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨5+16*j.val,by omega⟩) (word 1366405985 0 0 0 0 0 0 0) = (word 196226416 913569335 311935218 1925561085 2124756499 1985189777 78802471 1150314811) := by
  rw [natural_eval_four (n := 1),SecondEncoder04Double4,SecondEncoder04Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1581919630 0 0 0 0 0 0 0)*b) SecondEncoder04N2_5Even SecondEncoder04N2_5Odd) SecondEncoder04N2_5Join
theorem SecondEncoder04N2_9Even : (word 1738068416 1038636041 1981653355 1620136026 1954754734 1932749779 1253966448 1154563041) + (word 1366405985 0 0 0 0 0 0 0) * (word 919343220 499620580 1936402594 675935549 1080748348 573538804 1303715547 1571772747) = (word 1954412815 762197092 437494494 27294313 915629227 1166390109 2081323197 1080602853) := by
  exact scalar_horner_cells 1366405985 1738068416 1038636041 1981653355 1620136026 1954754734 1932749779 1253966448 1154563041 919343220 499620580 1936402594 675935549 1080748348 573538804 1303715547 1571772747 1954412815 762197092 437494494 27294313 915629227 1166390109 2081323197 1080602853
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1256196079815240116) 1954412815 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (682684551779807341) 762197092 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2645912095792778445) 437494494 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (923602381247996791) 27294313 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1476741012940817514) 915629227 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (783686856348091719) 1166390109 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1781404727412315243) 2081323197 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2147679689715253836) 1080602853 2147483647).mpr (by norm_num))
theorem SecondEncoder04N2_9Odd : (word 3437992 831071894 2089413953 1804944823 557041174 557859801 1525194956 653704742) + (word 1366405985 0 0 0 0 0 0 0) * (word 1872533969 1705733611 332232435 260704632 1979911412 1286223411 2039816679 1787653285) = (word 391978713 902097154 409765054 56421329 825560272 1911506476 242376147 1462070424) := by
  exact scalar_horner_cells 1366405985 3437992 831071894 2089413953 1804944823 557041174 557859801 1525194956 653704742 1872533969 1705733611 332232435 260704632 1979911412 1286223411 2039816679 1787653285 391978713 902097154 409765054 56421329 825560272 1911506476 242376147 1462070424
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2558641622360842457) 391978713 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2330724615717133729) 902097154 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (453964389684537428) 409765054 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (356228371286967343) 56421329 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2705362803683641994) 825560272 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1757503367395374636) 1911506476 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2787217720013618771) 242376147 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2442660148382615467) 1462070424 2147483647).mpr (by norm_num))
theorem SecondEncoder04N2_9Join : (word 1954412815 762197092 437494494 27294313 915629227 1166390109 2081323197 1080602853) + (word 1581919630 0 0 0 0 0 0 0) * (word 391978713 902097154 409765054 56421329 825560272 1911506476 242376147 1462070424) = (word 1921066811 1540133271 1854178091 528692591 228624803 1278876207 1033828081 526623132) := by
  exact scalar_horner_cells 1581919630 1954412815 762197092 437494494 27294313 915629227 1166390109 2081323197 1080602853 391978713 902097154 409765054 56421329 825560272 1911506476 242376147 1462070424 1921066811 1540133271 1854178091 528692591 228624803 1278876207 1033828081 526623132
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (620078822591249005) 1921066811 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1427045196841930112) 1540133271 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (648215383048104514) 1854178091 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (89254007923082583) 528692591 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1305970000940568587) 228624803 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3023849618422913989) 1278876207 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (383419586864388807) 1033828081 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2312877905248625973) 526623132 2147483647).mpr (by norm_num))
theorem SecondEncoder04N2_9 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨9+16*j.val,by omega⟩) (word 1366405985 0 0 0 0 0 0 0) = (word 1921066811 1540133271 1854178091 528692591 228624803 1278876207 1033828081 526623132) := by
  rw [natural_eval_four (n := 1),SecondEncoder04Double4,SecondEncoder04Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1581919630 0 0 0 0 0 0 0)*b) SecondEncoder04N2_9Even SecondEncoder04N2_9Odd) SecondEncoder04N2_9Join
theorem SecondEncoder04N2_13Even : (word 2040755468 716815140 1477303637 773613905 1592352310 281416948 631311106 1835926509) + (word 1366405985 0 0 0 0 0 0 0) * (word 1958184019 1834450816 1665574902 1894693592 1896311131 662530775 324417899 1624795963) = (word 2056876240 1410992589 369453398 2120851562 1970864718 34035479 50027291 806543595) := by
  exact scalar_horner_cells 1366405985 2040755468 716815140 1477303637 773613905 1592352310 281416948 631311106 1835926509 1958184019 1834450816 1665574902 1894693592 1896311131 662530775 324417899 1624795963 2056876240 1410992589 369453398 2120851562 1970864718 34035479 50027291 806543595
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2675674365333709183) 2056876240 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2506604574887348900) 1410992589 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2275851516035892107) 369453398 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2588920664623562025) 2120851562 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2591130880412871345) 1970864718 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (905286016488105323) 34035479 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (443286559466036621) 50027291 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2220130930082965064) 806543595 2147483647).mpr (by norm_num))
theorem SecondEncoder04N2_13Odd : (word 1897859934 1013484353 991383237 885856602 900455215 488174219 1228912004 1510512964) + (word 1366405985 0 0 0 0 0 0 0) * (word 379945446 565465623 1186479859 1113874840 2047470627 1185494922 238835888 1128623140) = (word 1788342161 800769879 875395953 1667881821 2141486249 267146596 1054815629 749039335) := by
  exact scalar_horner_cells 1366405985 1897859934 1013484353 991383237 885856602 900455215 488174219 1228912004 1510512964 379945446 565465623 1186479859 1113874840 2047470627 1185494922 238835888 1128623140 1788342161 800769879 875395953 1667881821 2141486249 267146596 1054815629 749039335
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (519159733285754244) 1788342161 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (772655612592438008) 800769879 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1621213181410939352) 875395953 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1522005248802774002) 1667881821 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2797676119744957810) 2141486249 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1619867357096082389) 267146596 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (326346788024901684) 1054815629 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1542157414816005864) 749039335 2147483647).mpr (by norm_num))
theorem SecondEncoder04N2_13Join : (word 2056876240 1410992589 369453398 2120851562 1970864718 34035479 50027291 806543595) + (word 1581919630 0 0 0 0 0 0 0) * (word 1788342161 800769879 875395953 1667881821 2141486249 267146596 1054815629 749039335) = (word 476850676 1460517483 1493983880 382599342 562077983 1422135696 239547152 167664903) := by
  exact scalar_horner_cells 1581919630 2056876240 1410992589 369453398 2120851562 1970864718 34035479 50027291 806543595 1788342161 800769879 875395953 1667881821 2141486249 267146596 1054815629 749039335 476850676 1460517483 1493983880 382599342 562077983 1422135696 239547152 167664903
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2829013571699396670) 476850676 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1266753592113817359) 1460517483 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1384806042442710788) 1493983880 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2638454995280897792) 382599342 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3387659136639032588) 562077983 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (422604444334114959) 1422135696 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1668633549595924561) 239547152 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1184920028485189645) 167664903 2147483647).mpr (by norm_num))
theorem SecondEncoder04N2_13 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨13+16*j.val,by omega⟩) (word 1366405985 0 0 0 0 0 0 0) = (word 476850676 1460517483 1493983880 382599342 562077983 1422135696 239547152 167664903) := by
  rw [natural_eval_four (n := 1),SecondEncoder04Double4,SecondEncoder04Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1581919630 0 0 0 0 0 0 0)*b) SecondEncoder04N2_13Even SecondEncoder04N2_13Odd) SecondEncoder04N2_13Join
theorem SecondEncoder04N1_1Even : (word 1779714422 1095050461 195588813 2039895757 119398043 1434354520 36179038 457559093) + (word 975106375 0 0 0 0 0 0 0) * (word 196226416 913569335 311935218 1925561085 2124756499 1985189777 78802471 1150314811) = (word 498394092 1868819073 154143222 1664661347 210975443 722831584 168512709 1685031255) := by
  exact scalar_horner_cells 975106375 1779714422 1095050461 195588813 2039895757 119398043 1434354520 36179038 457559093 196226416 913569335 311935218 1925561085 2124756499 1985189777 78802471 1150314811 498394092 1868819073 154143222 1664661347 210975443 722831584 168512709 1685031255
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (191341630964716422) 498394092 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (890827283658061086) 1868819073 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (304170019854403563) 154143222 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1877626891475312632) 1664661347 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2071863607616979168) 210975443 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1935771208571882895) 722831584 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (76840791874031663) 168512709 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1121679305920579218) 1685031255 2147483647).mpr (by norm_num))
theorem SecondEncoder04N1_1Odd : (word 1921066811 1540133271 1854178091 528692591 228624803 1278876207 1033828081 526623132) + (word 975106375 0 0 0 0 0 0 0) * (word 476850676 1460517483 1493983880 382599342 562077983 1422135696 239547152 167664903) = (word 1736400855 724255757 1309999691 1812467524 1725155978 947969745 1556866846 1541321256) := by
  exact scalar_horner_cells 975106375 1921066811 1540133271 1854178091 528692591 228624803 1278876207 1033828081 526623132 476850676 1460517483 1493983880 382599342 562077983 1422135696 239547152 167664903 1736400855 724255757 1309999691 1812467524 1725155978 947969745 1556866846 1541321256
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (464980136011726311) 1736400855 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1424159910012387396) 724255757 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1456793207389413091) 1309999691 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (373075057983697841) 1812467524 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (548085824699066428) 1725155978 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1386733584563538207) 947969745 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (233583956062122081) 1556866846 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (163491116305679757) 1541321256 2147483647).mpr (by norm_num))
theorem SecondEncoder04N1_1Join : (word 498394092 1868819073 154143222 1664661347 210975443 722831584 168512709 1685031255) + (word 1826465703 0 0 0 0 0 0 0) * (word 1736400855 724255757 1309999691 1812467524 1725155978 947969745 1556866846 1541321256) = (word 32726150 837946534 244016734 1476782347 846406680 1325190842 312893425 328783510) := by
  exact scalar_horner_cells 1826465703 498394092 1868819073 154143222 1664661347 210975443 722831584 168512709 1685031255 1736400855 724255757 1309999691 1812467524 1725155978 947969745 1556866846 1541321256 32726150 837946534 244016734 1476782347 846406680 1325190842 312893425 328783510
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3171476608815770157) 32726150 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1322828302229621244) 837946534 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2392669506706240995) 244016734 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3310409772051990719) 1476782347 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3150938226353397977) 846406680 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1731434227446987319) 1325190842 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2843563898525295447) 312893425 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2815170413073914223) 328783510 2147483647).mpr (by norm_num))
theorem SecondEncoder04N1_1 : naturalEval (fun j : Fin 16 => FinalMessageValues ⟨1+4*j.val,by omega⟩) (word 975106375 0 0 0 0 0 0 0) = (word 32726150 837946534 244016734 1476782347 846406680 1325190842 312893425 328783510) := by
  rw [natural_eval_four (n := 4),SecondEncoder04Double2,SecondEncoder04Twice2]
  have hl0 : laneCoefficients 4 0 (fun j : Fin 16 => FinalMessageValues ⟨1+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨1+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 1+4*(4*j.val+0) = 1+16*j.val
    omega
  rw [hl0]
  rw [SecondEncoder04N2_1]
  have hl1 : laneCoefficients 4 1 (fun j : Fin 16 => FinalMessageValues ⟨1+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨5+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 1+4*(4*j.val+1) = 5+16*j.val
    omega
  rw [hl1]
  rw [SecondEncoder04N2_5]
  have hl2 : laneCoefficients 4 2 (fun j : Fin 16 => FinalMessageValues ⟨1+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨9+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 1+4*(4*j.val+2) = 9+16*j.val
    omega
  rw [hl2]
  rw [SecondEncoder04N2_9]
  have hl3 : laneCoefficients 4 3 (fun j : Fin 16 => FinalMessageValues ⟨1+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨13+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 1+4*(4*j.val+3) = 13+16*j.val
    omega
  rw [hl3]
  rw [SecondEncoder04N2_13]
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1826465703 0 0 0 0 0 0 0)*b) SecondEncoder04N1_1Even SecondEncoder04N1_1Odd) SecondEncoder04N1_1Join
theorem SecondEncoder04N2_2Even : (word 1880912690 660280061 1186833777 297197628 922682951 1337023565 545965685 366803473) + (word 1366405985 0 0 0 0 0 0 0) * (word 1211672466 2007098220 1990770429 1774169198 175930457 1287461035 641631008 1061682432) = (word 1109723337 142702950 1617304173 1455381104 1309767240 1256593967 1834966359 995007335) := by
  exact scalar_horner_cells 1366405985 1880912690 660280061 1186833777 297197628 922682951 1337023565 545965685 366803473 1211672466 2007098220 1990770429 1774169198 175930457 1287461035 641631008 1061682432 1109723337 142702950 1617304173 1455381104 1309767240 1256593967 1834966359 995007335
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1655636511283021700) 1109723337 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2742511020951126761) 142702950 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2720200630133451342) 1617304173 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2424235410847047658) 1455381104 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (240392430311268096) 1309767240 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1759194465015318040) 1256593967 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (876728450038748565) 1834966359 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1450689229620958993) 995007335 2147483647).mpr (by norm_num))
theorem SecondEncoder04N2_2Odd : (word 695333426 1459316988 1376598833 2061015321 1079705427 1111491005 1442601209 1057885874) + (word 1366405985 0 0 0 0 0 0 0) * (word 1729631629 1975984695 467054622 1860482885 712707596 907524256 642022818 1288910147) = (word 1920566527 9664341 1216317069 1823180426 2116112621 408937970 144936692 1875377128) := by
  exact scalar_horner_cells 1366405985 695333426 1459316988 1376598833 2061015321 1079705427 1111491005 1442601209 1057885874 1729631629 1975984695 467054622 1860482885 712707596 907524256 642022818 1288910147 1920566527 9664341 1216317069 1823180426 2116112621 408937970 144936692 1875377128
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2363379010406232991) 1920566527 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2699997314975716563) 9664341 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (638186232199311503) 1216317069 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2542174951115082046) 1823180426 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (973847925809067487) 2116112621 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1240046576042563165) 408937970 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (877263822464366939) 144936692 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1761174540045915669) 1875377128 2147483647).mpr (by norm_num))
theorem SecondEncoder04N2_2Join : (word 1109723337 142702950 1617304173 1455381104 1309767240 1256593967 1834966359 995007335) + (word 1581919630 0 0 0 0 0 0 0) * (word 1920566527 9664341 1216317069 1823180426 2116112621 408937970 144936692 1875377128) = (word 100087270 2068200611 1643327482 612052385 1731301971 292273511 1763617612 921420412) := by
  exact scalar_horner_cells 1581919630 1109723337 142702950 1617304173 1455381104 1309767240 1256593967 1834966359 995007335 1920566527 9664341 1216317069 1823180426 2116112621 408937970 144936692 1875377128 100087270 2068200611 1643327482 612052385 1731301971 292273511 1763617612 921420412
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3038181890891948347) 100087270 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (15288210881616780) 2068200611 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1924115849372468643) 1643327482 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2884124906376543484) 612052385 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3347520095760417470) 1731301971 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (646907003451945067) 292273511 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (229278200017030319) 1763617612 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2966695893431229975) 921420412 2147483647).mpr (by norm_num))
theorem SecondEncoder04N2_2 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨2+16*j.val,by omega⟩) (word 1366405985 0 0 0 0 0 0 0) = (word 100087270 2068200611 1643327482 612052385 1731301971 292273511 1763617612 921420412) := by
  rw [natural_eval_four (n := 1),SecondEncoder04Double4,SecondEncoder04Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1581919630 0 0 0 0 0 0 0)*b) SecondEncoder04N2_2Even SecondEncoder04N2_2Odd) SecondEncoder04N2_2Join
theorem SecondEncoder04N2_6Even : (word 1734560868 546381972 1639882131 1252371562 893595628 1094481224 76206554 443509071) + (word 1366405985 0 0 0 0 0 0 0) * (word 1400394723 422684986 1748176610 103254916 107062810 1179612014 1103261431 804441243) = (word 972167345 39295947 1720591802 593318721 1995490312 1633146798 783025783 74223119) := by
  exact scalar_horner_cells 1366405985 1734560868 546381972 1639882131 1252371562 893595628 1094481224 76206554 443509071 1400394723 422684986 1748176610 103254916 107062810 1179612014 1103261431 804441243 972167345 39295947 1720591802 593318721 1995490312 1633146798 783025783 74223119
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1913507732604178023) 972167345 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (577559295186423182) 39295947 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2388718984380892981) 1720591802 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (141088136455443822) 593318721 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (146291265248513478) 1995490312 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1611828917001985014) 1633146798 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1507503022414271089) 783025783 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1099193329459548426) 74223119 2147483647).mpr (by norm_num))
theorem SecondEncoder04N2_6Odd : (word 654256867 1416688936 190582695 1719892130 2022121743 182689139 1423723770 1484067363) + (word 1366405985 0 0 0 0 0 0 0) * (word 2026615258 1349724939 646327374 191484995 1347318141 1997866085 2125028805 1540710641) = (word 564080677 87575803 1243513774 618519236 400589321 222755568 1227244540 484895455) := by
  exact scalar_horner_cells 1366405985 654256867 1416688936 190582695 1719892130 2022121743 182689139 1423723770 1484067363 2026615258 1349724939 646327374 191484995 1347318141 1997866085 2125028805 1540710641 564080677 87575803 1243513774 618519236 400589321 222755568 1227244540 484895455
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2769179218477775997) 564080677 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1844272236170048851) 87575803 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (883145592293516085) 1243513774 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (261646244925587205) 618519236 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1840983573583595628) 400589321 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2729896175955207864) 222755568 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2903652078873121695) 1227244540 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2105236242499653748) 484895455 2147483647).mpr (by norm_num))
theorem SecondEncoder04N2_6Join : (word 972167345 39295947 1720591802 593318721 1995490312 1633146798 783025783 74223119) + (word 1581919630 0 0 0 0 0 0 0) * (word 564080677 87575803 1243513774 618519236 400589321 222755568 1227244540 484895455) = (word 1965797777 998296821 193340152 1706125826 579153872 1811614425 1620280916 2139905285) := by
  exact scalar_horner_cells 1581919630 972167345 39295947 1720591802 593318721 1995490312 1633146798 783025783 74223119 564080677 87575803 1243513774 618519236 400589321 222755568 1227244540 484895455 1965797777 998296821 193340152 1706125826 579153872 1811614425 1620280916 2139905285
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (892330296822156855) 1965797777 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (138537881918008837) 998296821 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1967138850986575422) 193340152 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (978447721554321401) 1706125826 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (633700112453761542) 579153872 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (352381407344146638) 1811614425 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1941402229419345983) 1620280916 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (767065638836504769) 2139905285 2147483647).mpr (by norm_num))
theorem SecondEncoder04N2_6 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨6+16*j.val,by omega⟩) (word 1366405985 0 0 0 0 0 0 0) = (word 1965797777 998296821 193340152 1706125826 579153872 1811614425 1620280916 2139905285) := by
  rw [natural_eval_four (n := 1),SecondEncoder04Double4,SecondEncoder04Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1581919630 0 0 0 0 0 0 0)*b) SecondEncoder04N2_6Even SecondEncoder04N2_6Odd) SecondEncoder04N2_6Join
theorem SecondEncoder04N2_10Even : (word 81466254 1563301421 217830750 1781109876 1736384049 144298571 839653157 1077327547) + (word 1366405985 0 0 0 0 0 0 0) * (word 1077550674 1865434086 1617690904 189370635 1377716938 1338708756 227398819 1443889058) = (word 2065939232 1127674297 1805518496 696110892 1420742626 897346571 2013949099 1531538333) := by
  exact scalar_horner_cells 1366405985 81466254 1563301421 217830750 1781109876 1736384049 144298571 839653157 1077327547 1077550674 1865434086 1617690904 189370635 1377716938 1338708756 227398819 1443889058 2065939232 1127674297 1805518496 696110892 1420742626 897346571 2013949099 1531538333
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1472371690175850144) 2065939232 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2548940301296706131) 1127674297 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2210422533323491190) 1805518496 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (258757170828360351) 696110892 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1882520671455457979) 1420742626 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1829219656514603231) 897346571 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (310719108103184872) 2013949099 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1972938651604539677) 1531538333 2147483647).mpr (by norm_num))
theorem SecondEncoder04N2_10Odd : (word 1327547215 1198723222 1626757231 1539824390 917129150 1477045477 1691691957 647484010) + (word 1366405985 0 0 0 0 0 0 0) * (word 922278865 1324991809 1249854805 904317839 2113865559 1300060568 100017089 2028993762) = (word 1884979286 770996024 1200997190 1677387599 1526739729 798248817 521451805 906884460) := by
  exact scalar_horner_cells 1366405985 1327547215 1198723222 1626757231 1539824390 917129150 1477045477 1691691957 647484010 922278865 1324991809 1249854805 904317839 2113865559 1300060568 100017089 2028993762 1884979286 770996024 1200997190 1677387599 1526739729 798248817 521451805 906884460
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1260207362302554240) 1884979286 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1810476739092300087) 770996024 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1707809087559765156) 1200997190 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1235665309091690805) 1677387599 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2888398552220099765) 1526739729 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1776410542454744957) 798248817 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (136663950703569622) 521451805 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2772429220571949580) 906884460 2147483647).mpr (by norm_num))
theorem SecondEncoder04N2_10Join : (word 2065939232 1127674297 1805518496 696110892 1420742626 897346571 2013949099 1531538333) + (word 1581919630 0 0 0 0 0 0 0) * (word 1884979286 770996024 1200997190 1677387599 1526739729 798248817 521451805 906884460) = (word 897948515 1641026566 1325079787 1640968831 465044050 1131271869 425356990 204807440) := by
  exact scalar_horner_cells 1581919630 2065939232 1127674297 1805518496 696110892 1420742626 897346571 2013949099 1531538333 1884979286 770996024 1200997190 1677387599 1526739729 798248817 521451805 906884460 897948515 1641026566 1325079787 1640968831 465044050 1131271869 425356990 204807440
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2981885736732723412) 897948515 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1219653746145225417) 1641026566 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1899881032241358196) 1325079787 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2653492370672779262) 1640968831 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2415179548626722896) 465044050 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1262765474133924281) 1131271869 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (824894848442381249) 425356990 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1434618330947488133) 204807440 2147483647).mpr (by norm_num))
theorem SecondEncoder04N2_10 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨10+16*j.val,by omega⟩) (word 1366405985 0 0 0 0 0 0 0) = (word 897948515 1641026566 1325079787 1640968831 465044050 1131271869 425356990 204807440) := by
  rw [natural_eval_four (n := 1),SecondEncoder04Double4,SecondEncoder04Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1581919630 0 0 0 0 0 0 0)*b) SecondEncoder04N2_10Even SecondEncoder04N2_10Odd) SecondEncoder04N2_10Join
theorem SecondEncoder04N2_14Even : (word 957752921 125264841 891846573 610486465 2109076135 49218582 372688874 8561597) + (word 1366405985 0 0 0 0 0 0 0) * (word 1004505928 1022597149 1565631316 1432639353 1457205385 158525068 1613242693 976766208) = (word 537782790 1807063167 230665398 1146118709 644873601 75193780 1448243531 35593131) := by
  exact scalar_horner_cells 1366405985 957752921 125264841 891846573 610486465 2109076135 49218582 372688874 8561597 1004505928 1022597149 1565631316 1432639353 1457205385 158525068 1613242693 976766208 537782790 1807063167 230665398 1146118709 644873601 75193780 1448243531 35593131
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1372562912944932001) 537782790 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1397282864762801606) 1807063167 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2139288001377672833) 230665398 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1957566986896214170) 1146118709 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1991134161547305360) 644873601 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (216609601736950562) 75193780 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2204344471345406479) 1448243531 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1334659192565516477) 35593131 2147483647).mpr (by norm_num))
theorem SecondEncoder04N2_14Odd : (word 1592261697 61738824 1565083106 77946543 938268265 953093326 1649156379 497586824) + (word 1366405985 0 0 0 0 0 0 0) * (word 854945702 941065007 1023041188 1402387984 1060180522 960615987 1540585618 1851075825) = (word 967504101 532698488 1501849702 1105737533 1878476210 1199072522 798640666 1475347738) := by
  exact scalar_horner_cells 1366405985 1592261697 61738824 1565083106 77946543 938268265 953093326 1649156379 497586824 854945702 941065007 1023041188 1402387984 1060180522 960615987 1540585618 1851075825 967504101 532698488 1501849702 1105737533 1878476210 1199072522 798640666 1475347738
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1168202925655088167) 967504101 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1285876857900605719) 532698488 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1397889603749793286) 1501849702 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1916231334707630783) 1105737533 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1448637011379492435) 1878476210 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1312591434876575521) 1199072522 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2105065410489280109) 798640666 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2529321086466399449) 1475347738 2147483647).mpr (by norm_num))
theorem SecondEncoder04N2_14Join : (word 537782790 1807063167 230665398 1146118709 644873601 75193780 1448243531 35593131) + (word 1581919630 0 0 0 0 0 0 0) * (word 967504101 532698488 1501849702 1105737533 1878476210 1199072522 798640666 1475347738) = (word 199540302 863944274 1593352285 855865681 214395450 1754267773 2005074502 1081261029) := by
  exact scalar_horner_cells 1581919630 537782790 1807063167 230665398 1146118709 644873601 75193780 1448243531 35593131 967504101 532698488 1501849702 1105737533 1878476210 1199072522 798640666 1475347738 199540302 863944274 1593352285 855865681 214395450 1754267773 2005074502 1081261029
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1530513730015185420) 199540302 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (842686196845582607) 863944274 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2375805525134115658) 1593352285 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1749187910226591499) 855865681 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2971598391731875901) 214395450 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1896836360420600640) 1754267773 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1263385348309917111) 2005074502 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2333881547853890071) 1081261029 2147483647).mpr (by norm_num))
theorem SecondEncoder04N2_14 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨14+16*j.val,by omega⟩) (word 1366405985 0 0 0 0 0 0 0) = (word 199540302 863944274 1593352285 855865681 214395450 1754267773 2005074502 1081261029) := by
  rw [natural_eval_four (n := 1),SecondEncoder04Double4,SecondEncoder04Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1581919630 0 0 0 0 0 0 0)*b) SecondEncoder04N2_14Even SecondEncoder04N2_14Odd) SecondEncoder04N2_14Join
theorem SecondEncoder04N1_2Even : (word 100087270 2068200611 1643327482 612052385 1731301971 292273511 1763617612 921420412) + (word 975106375 0 0 0 0 0 0 0) * (word 1965797777 998296821 193340152 1706125826 579153872 1811614425 1620280916 2139905285) = (word 91297198 1588361423 694021060 1810132861 640767735 2042094561 87044630 2095821656) := by
  exact scalar_horner_cells 975106375 100087270 2068200611 1643327482 612052385 1731301971 292273511 1763617612 921420412 1965797777 998296821 193340152 1706125826 579153872 1811614425 1620280916 2139905285 91297198 1588361423 694021060 1810132861 640767735 2042094561 87044630 2095821656
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1916861944413615645) 91297198 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (973445596367534486) 1588361423 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (188527216401996482) 694021060 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1663654170096793135) 1810132861 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (564736634424435971) 640767735 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1766516775151732886) 2042094561 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1579946252246057112) 87044630 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2086635286221112287) 2095821656 2147483647).mpr (by norm_num))
theorem SecondEncoder04N1_2Odd : (word 897948515 1641026566 1325079787 1640968831 465044050 1131271869 425356990 204807440) + (word 975106375 0 0 0 0 0 0 0) * (word 199540302 863944274 1593352285 855865681 214395450 1754267773 2005074502 1081261029) = (word 1470650184 1948250055 1022149035 1973616872 2124449117 1676946810 1783379755 1929601046) := by
  exact scalar_horner_cells 975106375 897948515 1641026566 1325079787 1640968831 465044050 1131271869 425356990 204807440 199540302 863944274 1593352285 855865681 214395450 1754267773 2005074502 1081261029 1470650184 1948250055 1022149035 1973616872 2124449117 1676946810 1783379755 1929601046
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (194573021447573765) 1470650184 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (842437570863173316) 1948250055 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1553687972049396662) 1022149035 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (834560083327785206) 1973616872 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (209058370531037800) 2124449117 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1710597690040624744) 1676946810 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1955160929675507240) 1783379755 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1054344522621767315) 1929601046 2147483647).mpr (by norm_num))
theorem SecondEncoder04N1_2Join : (word 91297198 1588361423 694021060 1810132861 640767735 2042094561 87044630 2095821656) + (word 1826465703 0 0 0 0 0 0 0) * (word 1470650184 1948250055 1022149035 1973616872 2124449117 1676946810 1783379755 1929601046) = (word 149410498 1249623598 1654068044 187079966 1088665898 117522777 862756225 1419624254) := by
  exact scalar_horner_cells 1826465703 91297198 1588361423 694021060 1810132861 640767735 2042094561 87044630 2095821656 1470650184 1948250055 1022149035 1973616872 2124449117 1676946810 1783379755 1929601046 149410498 1249623598 1654068044 187079966 1088665898 117522777 862756225 1419624254
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2686092122277936550) 149410498 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3558411907913725088) 1249623598 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1866920156476067665) 1654068044 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3604743529380273877) 187079966 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3880233450609901986) 1088665898 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3062885836262351991) 117522777 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3257281958019087395) 862756225 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3524350133087746994) 1419624254 2147483647).mpr (by norm_num))
theorem SecondEncoder04N1_2 : naturalEval (fun j : Fin 16 => FinalMessageValues ⟨2+4*j.val,by omega⟩) (word 975106375 0 0 0 0 0 0 0) = (word 149410498 1249623598 1654068044 187079966 1088665898 117522777 862756225 1419624254) := by
  rw [natural_eval_four (n := 4),SecondEncoder04Double2,SecondEncoder04Twice2]
  have hl0 : laneCoefficients 4 0 (fun j : Fin 16 => FinalMessageValues ⟨2+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨2+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 2+4*(4*j.val+0) = 2+16*j.val
    omega
  rw [hl0]
  rw [SecondEncoder04N2_2]
  have hl1 : laneCoefficients 4 1 (fun j : Fin 16 => FinalMessageValues ⟨2+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨6+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 2+4*(4*j.val+1) = 6+16*j.val
    omega
  rw [hl1]
  rw [SecondEncoder04N2_6]
  have hl2 : laneCoefficients 4 2 (fun j : Fin 16 => FinalMessageValues ⟨2+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨10+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 2+4*(4*j.val+2) = 10+16*j.val
    omega
  rw [hl2]
  rw [SecondEncoder04N2_10]
  have hl3 : laneCoefficients 4 3 (fun j : Fin 16 => FinalMessageValues ⟨2+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨14+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 2+4*(4*j.val+3) = 14+16*j.val
    omega
  rw [hl3]
  rw [SecondEncoder04N2_14]
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1826465703 0 0 0 0 0 0 0)*b) SecondEncoder04N1_2Even SecondEncoder04N1_2Odd) SecondEncoder04N1_2Join
theorem SecondEncoder04N2_3Even : (word 1362666293 911857269 1552563394 149296628 952313246 2120128743 646266367 770823197) + (word 1366405985 0 0 0 0 0 0 0) * (word 756028143 1888813554 1972575303 2070576874 666077865 1433541773 1072857355 967758545) = (word 951590935 1151342004 53748019 550424551 345685130 372055522 187570055 445429475) := by
  exact scalar_horner_cells 1366405985 1362666293 911857269 1552563394 149296628 952313246 2120128743 646266367 770823197 756028143 1888813554 1972575303 2070576874 666077865 1433541773 1072857355 967758545 951590935 1151342004 53748019 550424551 345685130 372055522 187570055 445429475
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1033041380786302148) 951590935 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2580886145646577959) 1151342004 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2695338701434951849) 53748019 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2829248633185487518) 550424551 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (910132782164335271) 345685130 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1958800060494840148) 372055522 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1465958711569536042) 187570055 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1322351068693715022) 445429475 2147483647).mpr (by norm_num))
theorem SecondEncoder04N2_3Odd : (word 773225407 536336896 1832688748 694768904 178865529 179821784 1259195074 2106577592) + (word 1366405985 0 0 0 0 0 0 0) * (word 1233431217 770320347 296381319 130711738 1626102696 179322177 1006726690 1818054735) = (word 1419587066 1064373059 13846740 1714764456 1663181470 1943112396 214597809 48549048) := by
  exact scalar_horner_cells 1366405985 773225407 536336896 1832688748 694768904 178865529 179821784 1259195074 2106577592 1233431217 770320347 296381319 130711738 1626102696 179322177 1006726690 1818054735 1419587066 1064373059 13846740 1714764456 1663181470 1943112396 214597809 48549048
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1685367797767859152) 1419587066 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1052570333044413691) 1064373059 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (404977209956482963) 13846740 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (178605301807720834) 1714764456 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2221916456217901089) 1663181470 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (245026896075851129) 1943112396 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1375597375734434724) 214597809 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2484200873068166567) 48549048 2147483647).mpr (by norm_num))
theorem SecondEncoder04N2_3Join : (word 951590935 1151342004 53748019 550424551 345685130 372055522 187570055 445429475) + (word 1581919630 0 0 0 0 0 0 0) * (word 1419587066 1064373059 13846740 1714764456 1663181470 1943112396 214597809 48549048) = (word 496306563 1583932434 35090104 494875473 1616001694 102168405 1991685846 751063192) := by
  exact scalar_horner_cells 1581919630 951590935 1151342004 53748019 550424551 345685130 372055522 187570055 445429475 1419587066 1064373059 13846740 1714764456 1663181470 1943112396 214597809 48549048 496306563 1583932434 35090104 494875473 1616001694 102168405 1991685846 751063192
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2245672647151096515) 496306563 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1683752636826590174) 1583932434 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (21904429871254219) 35090104 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2712619554323095831) 494875473 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2631019415990941230) 1616001694 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3073847642900789002) 102168405 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (339476486799660725) 1991685846 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (76800692494441715) 751063192 2147483647).mpr (by norm_num))
theorem SecondEncoder04N2_3 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨3+16*j.val,by omega⟩) (word 1366405985 0 0 0 0 0 0 0) = (word 496306563 1583932434 35090104 494875473 1616001694 102168405 1991685846 751063192) := by
  rw [natural_eval_four (n := 1),SecondEncoder04Double4,SecondEncoder04Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1581919630 0 0 0 0 0 0 0)*b) SecondEncoder04N2_3Even SecondEncoder04N2_3Odd) SecondEncoder04N2_3Join
theorem SecondEncoder04N2_7Even : (word 569767527 1427717573 1504072235 766459532 1136083084 527494939 376967863 1273957856) + (word 1366405985 0 0 0 0 0 0 0) * (word 1353093512 731853579 67160740 1619860889 236269217 1263539210 832904608 769335086) = (word 556678938 1270399978 1150538970 634487075 2019518590 1495341008 754303597 1363045822) := by
  exact scalar_horner_cells 1366405985 569767527 1427717573 1504072235 766459532 1136083084 527494939 376967863 1273957856 1353093512 731853579 67160740 1619860889 236269217 1263539210 832904608 769335086 556678938 1270399978 1150538970 634487075 2019518590 1495341008 754303597 1363045822
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1848875073631236847) 556678938 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1000009111916987888) 1270399978 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (91768838597101135) 1150538970 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2213387614363480197) 634487075 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (322839673316146829) 2019518590 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1726507539353666789) 1495341008 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1138085841682246743) 754303597 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1051224067254847566) 1363045822 2147483647).mpr (by norm_num))
theorem SecondEncoder04N2_7Odd : (word 588560971 1983147768 828165522 132028568 1093531756 2016444521 874627610 1900437752) + (word 1366405985 0 0 0 0 0 0 0) * (word 903084279 1434180133 2016368744 570529293 939267574 739215321 923820497 911424067) = (word 1841412351 694371628 276741414 1958985863 1715637640 1105308687 1996897490 1169177045) := by
  exact scalar_horner_cells 1366405985 588560971 1983147768 828165522 132028568 1093531756 2016444521 874627610 1900437752 903084279 1434180133 2016368744 570529293 939267574 739215321 923820497 911424067 1841412351 694371628 276741414 1958985863 1715637640 1105308687 1996897490 1169177045
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1233979764373570786) 1841412351 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1959672319282443773) 694371628 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2755178320596698362) 276741414 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (779574640705047173) 1958985863 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1283420835723562146) 1715637640 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1010068240834540706) 1105308687 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1262313857041102155) 1996897490 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1245375301922278747) 1169177045 2147483647).mpr (by norm_num))
theorem SecondEncoder04N2_7Join : (word 556678938 1270399978 1150538970 634487075 2019518590 1495341008 754303597 1363045822) + (word 1581919630 0 0 0 0 0 0 0) * (word 1841412351 694371628 276741414 1958985863 1715637640 1105308687 1996897490 1169177045) = (word 2092404342 2032582973 1598230522 1648849698 147780798 2120946535 1400764299 336642060) := by
  exact scalar_horner_cells 1581919630 556678938 1270399978 1150538970 634487075 2019518590 1495341008 754303597 1363045822 1841412351 694371628 276741414 1958985863 1715637640 1105308687 1996897490 1169177045 2092404342 2032582973 1598230522 1648849698 147780798 2120946535 1400764299 336642060
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2912966345528029068) 2092404342 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1098440110118657618) 2032582973 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (437782676391095790) 1598230522 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3098958192206677765) 1648849698 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2714000862702391790) 147780798 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1748509510670166818) 2120946535 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3158931339283032297) 1400764299 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1849544119793939172) 336642060 2147483647).mpr (by norm_num))
theorem SecondEncoder04N2_7 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨7+16*j.val,by omega⟩) (word 1366405985 0 0 0 0 0 0 0) = (word 2092404342 2032582973 1598230522 1648849698 147780798 2120946535 1400764299 336642060) := by
  rw [natural_eval_four (n := 1),SecondEncoder04Double4,SecondEncoder04Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1581919630 0 0 0 0 0 0 0)*b) SecondEncoder04N2_7Even SecondEncoder04N2_7Odd) SecondEncoder04N2_7Join
theorem SecondEncoder04N2_11Even : (word 1706684148 921988922 1154085551 662839737 1908473997 360723301 765506805 1449232563) + (word 1366405985 0 0 0 0 0 0 0) * (word 1339962493 1073833835 520806336 1910940601 598849932 1244099351 2020040453 2037057138) = (word 1922943136 482422311 970747681 713205417 106389232 121747888 1728942841 1694778525) := by
  exact scalar_horner_cells 1366405985 1706684148 921988922 1154085551 662839737 1908473997 360723301 765506805 1449232563 1339962493 1073833835 520806336 1910940601 598849932 1244099351 2020040453 2037057138 1922943136 482422311 970747681 713205417 106389232 121747888 1728942841 1694778525
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1830932771817404753) 1922943136 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1467292979961491397) 482422311 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (711632895690406511) 970747681 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2611120674848736722) 713205417 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (818272133110117017) 106389232 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1699944799501739036) 121747888 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2760195365686818010) 1728942841 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2783447066599403493) 1694778525 2147483647).mpr (by norm_num))
theorem SecondEncoder04N2_11Odd : (word 181495091 1917637105 1800899294 432504816 181186600 268396836 1557560603 1348734091) + (word 1366405985 0 0 0 0 0 0 0) * (word 1392561343 462937713 362938346 1686835687 79801046 1812202781 437866733 131412183) = (word 292012842 433109828 1907874767 770580088 1679742204 10493514 977015307 1949614361) := by
  exact scalar_horner_cells 1366405985 181495091 1917637105 1800899294 432504816 181186600 268396836 1557560603 1348734091 1392561343 462937713 362938346 1686835687 79801046 1812202781 437866733 131412183 292012842 433109828 1907874767 770580088 1679742204 10493514 977015307 1949614361
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1902804153736332946) 292012842 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (632560863643049410) 433109828 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (495921129961300104) 1907874767 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2304902378860891511) 770580088 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (109040627044846910) 1679742204 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2476204726260441121) 10493514 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (598303726161157608) 977015307 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (179562394701849346) 1949614361 2147483647).mpr (by norm_num))
theorem SecondEncoder04N2_11Join : (word 1922943136 482422311 970747681 713205417 106389232 121747888 1728942841 1694778525) + (word 1581919630 0 0 0 0 0 0 0) * (word 292012842 433109828 1907874767 770580088 1679742204 10493514 977015307 1949614361) = (word 980465006 1277182273 2132192035 7872924 1568307350 1933540292 798974152 1963776805) := by
  exact scalar_horner_cells 1581919630 1922943136 482422311 970747681 713205417 106389232 121747888 1728942841 1694778525 292012842 433109828 1907874767 770580088 1679742204 10493514 977015307 1949614361 980465006 1277182273 2132192035 7872924 1568307350 1933540292 798974152 1963776805
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (461940848894831596) 980465006 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (685144939341545951) 1277182273 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3018104546469723891) 2132192035 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1218995768407532857) 7872924 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2657217165953453752) 1568307350 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (16599895906027708) 1933540292 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1545559694682719251) 798974152 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3084133230290584955) 1963776805 2147483647).mpr (by norm_num))
theorem SecondEncoder04N2_11 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨11+16*j.val,by omega⟩) (word 1366405985 0 0 0 0 0 0 0) = (word 980465006 1277182273 2132192035 7872924 1568307350 1933540292 798974152 1963776805) := by
  rw [natural_eval_four (n := 1),SecondEncoder04Double4,SecondEncoder04Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1581919630 0 0 0 0 0 0 0)*b) SecondEncoder04N2_11Even SecondEncoder04N2_11Odd) SecondEncoder04N2_11Join
theorem SecondEncoder04N2_15Even : (word 1739234899 1697759587 959978287 1273913376 1086921205 2138272825 1925879882 1533915518) + (word 1366405985 0 0 0 0 0 0 0) * (word 1773492390 1851153202 1624910221 909678176 2081799927 1049870639 1464528567 94345376) = (word 753266575 1861545448 684492603 1264874394 982001276 1377016427 1751840301 382886778) := by
  exact scalar_horner_cells 1366405985 1739234899 1697759587 959978287 1273913376 1086921205 2138272825 1925879882 1533915518 1773492390 1851153202 1624910221 909678176 2081799927 1049870639 1464528567 94345376 753266575 1861545448 684492603 1264874394 982001276 1377016427 1751840301 382886778
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2423310617787189049) 753266575 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2529426816062473557) 1861545448 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2220287052022050972) 684492603 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1242989705384196736) 1264874394 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2844583880912284300) 982001276 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1434549526743647240) 1377016427 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2001140601078153377) 1751840301 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (128914087957390878) 382886778 2147483647).mpr (by norm_num))
theorem SecondEncoder04N2_15Odd : (word 1640131817 189315871 550290793 1859592344 626169717 439822314 1890981756 859698715) + (word 1366405985 0 0 0 0 0 0 0) * (word 32228253 2052381846 1573135816 1915509097 317914350 219372887 1175271043 1147703641) = (word 2086942979 1572442086 2138790058 757590046 962293955 1535785309 1748692596 961426429) := by
  exact scalar_horner_cells 1366405985 1640131817 189315871 550290793 1859592344 626169717 439822314 1890981756 859698715 32228253 2052381846 1573135816 1915509097 317914350 219372887 1175271043 1147703641 2086942979 1572442086 2138790058 757590046 962293955 1535785309 1748692596 961426429
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (44036879425426022) 2086942979 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2804386838069064181) 1572442086 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2149542194750549553) 2138790058 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2617363096322337889) 757590046 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (434400071183554467) 962293955 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (299752426183351009) 1535785309 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1605897389043374111) 1748692596 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1568229124928390100) 961426429 2147483647).mpr (by norm_num))
theorem SecondEncoder04N2_15Join : (word 753266575 1861545448 684492603 1264874394 982001276 1377016427 1751840301 382886778) + (word 1581919630 0 0 0 0 0 0 0) * (word 2086942979 1572442086 2138790058 757590046 962293955 1535785309 1748692596 961426429) = (word 990037582 1538573260 2027556178 423883737 2058444220 1663390623 1733643469 917460633) := by
  exact scalar_horner_cells 1581919630 753266575 1861545448 684492603 1264874394 982001276 1377016427 1751840301 382886778 2086942979 1572442086 2138790058 757590046 962293955 1535785309 1748692596 961426429 990037582 1538573260 2027556178 423883737 2058444220 1663390623 1733643469 917460633
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3301376065924044345) 990037582 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2487477004743093628) 1538573260 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3383393977883531143) 2027556178 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1198446566524877374) 423883737 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1522271698226837926) 2058444220 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2429488929149732097) 1663390623 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2766291146199899781) 1733643469 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1520899341218788048) 917460633 2147483647).mpr (by norm_num))
theorem SecondEncoder04N2_15 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨15+16*j.val,by omega⟩) (word 1366405985 0 0 0 0 0 0 0) = (word 990037582 1538573260 2027556178 423883737 2058444220 1663390623 1733643469 917460633) := by
  rw [natural_eval_four (n := 1),SecondEncoder04Double4,SecondEncoder04Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1581919630 0 0 0 0 0 0 0)*b) SecondEncoder04N2_15Even SecondEncoder04N2_15Odd) SecondEncoder04N2_15Join
theorem SecondEncoder04N1_3Even : (word 496306563 1583932434 35090104 494875473 1616001694 102168405 1991685846 751063192) + (word 975106375 0 0 0 0 0 0 0) * (word 2092404342 2032582973 1598230522 1648849698 147780798 2120946535 1400764299 336642060) = (word 672134375 574341633 1044947348 21972459 1684201810 948331541 1524857974 1152995505) := by
  exact scalar_horner_cells 975106375 496306563 1583932434 35090104 494875473 1616001694 102168405 1991685846 751063192 2092404342 2032582973 1598230522 1648849698 147780798 2120946535 1400764299 336642060 672134375 574341633 1044947348 21972459 1684201810 948331541 1524857974 1152995505
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2040316813458186813) 672134375 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1981984616272685309) 574341633 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1558444770756867854) 1044947348 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1607803852431500223) 21972459 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (144101999848388944) 1684201810 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2068148487414829030) 948331541 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1365894199818991971) 1524857974 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (328261819550195692) 1152995505 2147483647).mpr (by norm_num))
theorem SecondEncoder04N1_3Odd : (word 980465006 1277182273 2132192035 7872924 1568307350 1933540292 798974152 1963776805) + (word 975106375 0 0 0 0 0 0 0) * (word 990037582 1538573260 2027556178 423883737 2058444220 1663390623 1733643469 917460633) = (word 953460942 992063177 613848020 1137111510 698841868 368655717 1183206454 418812927) := by
  exact scalar_horner_cells 975106375 980465006 1277182273 2132192035 7872924 1568307350 1933540292 798974152 1963776805 990037582 1538573260 2027556178 423883737 2058444220 1663390623 1733643469 917460633 953460942 992063177 613848020 1137111510 698841868 368655717 1183206454 418812927
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (965391958678250256) 953460942 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1500272595507714773) 992063177 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1977082956970626785) 613848020 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (413331734215396299) 1137111510 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2007202083072209850) 698841868 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1621982802536061917) 368655717 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1690486799397989027) 1183206454 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (894621714013612180) 418812927 2147483647).mpr (by norm_num))
theorem SecondEncoder04N1_3Join : (word 672134375 574341633 1044947348 21972459 1684201810 948331541 1524857974 1152995505) + (word 1826465703 0 0 0 0 0 0 0) * (word 953460942 992063177 613848020 1137111510 698841868 368655717 1183206454 418812927) = (word 1192512850 269072181 68470147 1195171029 1051880370 1410051297 1188027965 1417509975) := by
  exact scalar_horner_cells 1826465703 672134375 574341633 1044947348 21972459 1684201810 948331541 1524857974 1152995505 953460942 992063177 613848020 1137111510 698841868 368655717 1183206454 418812927 1192512850 269072181 68470147 1195171029 1051880370 1410051297 1188027965 1417509975
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1741463710385206601) 1192512850 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1811969368574060064) 269072181 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1121172356429405408) 68470147 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2076895173523513989) 1195171029 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1276410705406655014) 1051880370 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (673337024263705592) 1410051297 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2161086009324105136) 1188027965 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (764947448291538186) 1417509975 2147483647).mpr (by norm_num))
theorem SecondEncoder04N1_3 : naturalEval (fun j : Fin 16 => FinalMessageValues ⟨3+4*j.val,by omega⟩) (word 975106375 0 0 0 0 0 0 0) = (word 1192512850 269072181 68470147 1195171029 1051880370 1410051297 1188027965 1417509975) := by
  rw [natural_eval_four (n := 4),SecondEncoder04Double2,SecondEncoder04Twice2]
  have hl0 : laneCoefficients 4 0 (fun j : Fin 16 => FinalMessageValues ⟨3+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨3+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 3+4*(4*j.val+0) = 3+16*j.val
    omega
  rw [hl0]
  rw [SecondEncoder04N2_3]
  have hl1 : laneCoefficients 4 1 (fun j : Fin 16 => FinalMessageValues ⟨3+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨7+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 3+4*(4*j.val+1) = 7+16*j.val
    omega
  rw [hl1]
  rw [SecondEncoder04N2_7]
  have hl2 : laneCoefficients 4 2 (fun j : Fin 16 => FinalMessageValues ⟨3+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨11+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 3+4*(4*j.val+2) = 11+16*j.val
    omega
  rw [hl2]
  rw [SecondEncoder04N2_11]
  have hl3 : laneCoefficients 4 3 (fun j : Fin 16 => FinalMessageValues ⟨3+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨15+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 3+4*(4*j.val+3) = 15+16*j.val
    omega
  rw [hl3]
  rw [SecondEncoder04N2_15]
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1826465703 0 0 0 0 0 0 0)*b) SecondEncoder04N1_3Even SecondEncoder04N1_3Odd) SecondEncoder04N1_3Join
theorem SecondEncoder04N0_0Even : (word 510580476 1271319066 997226449 1934472910 206333582 1537637551 895850717 1599610241) + (word 1636178003 0 0 0 0 0 0 0) * (word 32726150 837946534 244016734 1476782347 846406680 1325190842 312893425 328783510) = (word 1185078703 1499608165 1115969681 1961098980 1443067344 378095442 1907419756 1165367931) := by
  exact scalar_horner_cells 1636178003 510580476 1271319066 997226449 1934472910 206333582 1537637551 895850717 1599610241 32726150 837946534 244016734 1476782347 846406680 1325190842 312893425 328783510 1185078703 1499608165 1115969681 1961098980 1443067344 378095442 1907419756 1165367931
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (53545807263458926) 1185078703 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1371029687892210668) 1499608165 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (399254813531928651) 1115969681 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2416278793314585951) 1961098980 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1384871991614593622) 1443067344 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2168248106995086077) 378095442 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (511949340164180992) 1907419756 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (537948348410740771) 1165367931 2147483647).mpr (by norm_num))
theorem SecondEncoder04N0_0Odd : (word 149410498 1249623598 1654068044 187079966 1088665898 117522777 862756225 1419624254) + (word 1636178003 0 0 0 0 0 0 0) * (word 1192512850 269072181 68470147 1195171029 1051880370 1410051297 1188027965 1417509975) = (word 1020292531 1841645163 814049528 1532686023 1338390576 1573800832 1284053188 1239339802) := by
  exact scalar_horner_cells 1636178003 149410498 1249623598 1654068044 187079966 1088665898 117522777 862756225 1419624254 1192512850 269072181 68470147 1195171029 1051880370 1410051297 1188027965 1417509975 1020292531 1841645163 814049528 1532686023 1338390576 1573800832 1284053188 1239339802
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1951163293614249048) 1020292531 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (440249985021058141) 1841645163 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (112029350037644485) 814049528 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1955512547659755053) 1532686023 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1721063524270167008) 1338390576 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2307094915370542668) 1573800832 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1943825224144610120) 1284053188 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2319298641547704179) 1239339802 2147483647).mpr (by norm_num))
theorem SecondEncoder04N0_0Join : (word 1185078703 1499608165 1115969681 1961098980 1443067344 378095442 1907419756 1165367931) + (word 1392699523 0 0 0 0 0 0 0) * (word 1020292531 1841645163 814049528 1532686023 1338390576 1573800832 1284053188 1239339802) = (word 1418445092 1378656075 1464953795 983404781 2138705617 1599852646 1232394739 1172822871) := by
  exact scalar_horner_cells 1392699523 1185078703 1499608165 1115969681 1961098980 1443067344 378095442 1907419756 1165367931 1020292531 1841645163 814049528 1532686023 1338390576 1573800832 1284053188 1239339802 1418445092 1378656075 1464953795 983404781 2138705617 1599852646 1232394739 1172822871
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1420960922429241416) 1418445092 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2564858341544965414) 1378656075 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1133726390459944825) 1464953795 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2134571095101966009) 983404781 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1863975918225962592) 2138705617 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2191831668401498578) 1599852646 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1788300264341649080) 1232394739 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1726027952245682377) 1172822871 2147483647).mpr (by norm_num))
theorem SecondEncoder04N0_0 : naturalEval (fun j : Fin 64 => FinalMessageValues ⟨0+1*j.val,by omega⟩) (word 1636178003 0 0 0 0 0 0 0) = (word 1418445092 1378656075 1464953795 983404781 2138705617 1599852646 1232394739 1172822871) := by
  rw [natural_eval_four (n := 16),SecondEncoder04Double0,SecondEncoder04Twice0]
  have hl0 : laneCoefficients 16 0 (fun j : Fin 64 => FinalMessageValues ⟨0+1*j.val,by omega⟩) = (fun j : Fin 16 => FinalMessageValues ⟨0+4*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 0+1*(4*j.val+0) = 0+4*j.val
    omega
  rw [hl0]
  rw [SecondEncoder04N1_0]
  have hl1 : laneCoefficients 16 1 (fun j : Fin 64 => FinalMessageValues ⟨0+1*j.val,by omega⟩) = (fun j : Fin 16 => FinalMessageValues ⟨1+4*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 0+1*(4*j.val+1) = 1+4*j.val
    omega
  rw [hl1]
  rw [SecondEncoder04N1_1]
  have hl2 : laneCoefficients 16 2 (fun j : Fin 64 => FinalMessageValues ⟨0+1*j.val,by omega⟩) = (fun j : Fin 16 => FinalMessageValues ⟨2+4*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 0+1*(4*j.val+2) = 2+4*j.val
    omega
  rw [hl2]
  rw [SecondEncoder04N1_2]
  have hl3 : laneCoefficients 16 3 (fun j : Fin 64 => FinalMessageValues ⟨0+1*j.val,by omega⟩) = (fun j : Fin 16 => FinalMessageValues ⟨3+4*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 0+1*(4*j.val+3) = 3+4*j.val
    omega
  rw [hl3]
  rw [SecondEncoder04N1_3]
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1392699523 0 0 0 0 0 0 0)*b) SecondEncoder04N0_0Even SecondEncoder04N0_0Odd) SecondEncoder04N0_0Join
theorem SecondEncoder04Actual : ConcreteProjection.secondEncoder FinalMessageValues
    (parentIndex (pinnedQueries ⟨4,by omega⟩)) = Second04Value := by
  unfold ConcreteProjection.secondEncoder
  change naturalEval FinalMessageValues (algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (AspisV5FriReleasedLineGeometry.storedLine16X ⟨52038,by omega⟩)) = _
  rw [SecondEncoder04X]
  rw [show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (1636178003:ZMod AspisCircleGroupOrder.P) = (word 1636178003 0 0 0 0 0 0 0) from embedded_scalar_word 1636178003,Second04Value]
  simpa only [Nat.one_mul,Nat.zero_add] using SecondEncoder04N0_0
#print axioms SecondEncoder04X
#print axioms SecondEncoder04Actual
end AspisRefine.PinnedArithmetic
