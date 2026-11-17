import AspisPinnedSecondEncoder00
import AspisPinnedNaturalEvalCells
import AspisPinnedScalarHornerCells
import R1NaturalEmbedding
import AspisPinnedFinalCoordinates
import AspisPinnedSecondValue01
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AspisR1 AspisCircleTensorBinding AspisCircleGroupOrder
open AspisRefine.Pinned
attribute [local irreducible] naturalEval FinalMessageValues word
theorem CirclePower2115543040 : (g^(2115543040:Nat)).val = (1528133027,550481324) := by
  exact circle_power_even 1057771520 1715299288 1636884420 1528133027 550481324 CirclePower1057771520 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (262861042974570544) 1528133027 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (5615493360328585920) 550481324 2147483647).mpr (by norm_num))
theorem SecondEncoder01X : AspisV5FriReleasedLineGeometry.storedLine16X ⟨35903,by omega⟩ = (1528133027:ZMod AspisCircleGroupOrder.P) := by
  unfold AspisV5FriReleasedLineGeometry.storedLine16X AspisV5FriReleasedLineGeometry.storedLine16Point AspisV5FriReleasedLineGeometry.line16Point
  change AspisCircleGroupOrder.X (g^(2115543040:Int)) = _
  exact circle_nat_coordinate 2115543040 1528133027 550481324 CirclePower2115543040
theorem SecondEncoder01Double0 : doubledFactor ((word 1528133027 0 0 0 0 0 0 0)) 1 = (word 1262082379 0 0 0 0 0 0 0) := by
  have h : doubledFactor (1528133027 : ZMod AspisCircleGroupOrder.P) 1 = 1262082379 := doubled_cell _ _ (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (4670381096416365457) 1262082379 2147483647).mpr (by norm_num))
  have hm := congrArg (algebraMap (ZMod AspisCircleGroupOrder.P) WideExact) h
  rw [NaturalEmbedding.map_doubledFactor] at hm
  rw [show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (1528133027:ZMod AspisCircleGroupOrder.P) = (word 1528133027 0 0 0 0 0 0 0) from embedded_scalar_word 1528133027,show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (1262082379:ZMod AspisCircleGroupOrder.P) = (word 1262082379 0 0 0 0 0 0 0) from embedded_scalar_word 1262082379] at hm
  exact hm
theorem SecondEncoder01Double1 : doubledFactor ((word 1262082379 0 0 0 0 0 0 0)) 1 = (word 874004867 0 0 0 0 0 0 0) := by
  have h : doubledFactor (1262082379 : ZMod AspisCircleGroupOrder.P) 1 = 874004867 := doubled_cell _ _ (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3185703862764599281) 874004867 2147483647).mpr (by norm_num))
  have hm := congrArg (algebraMap (ZMod AspisCircleGroupOrder.P) WideExact) h
  rw [NaturalEmbedding.map_doubledFactor] at hm
  rw [show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (1262082379:ZMod AspisCircleGroupOrder.P) = (word 1262082379 0 0 0 0 0 0 0) from embedded_scalar_word 1262082379,show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (874004867:ZMod AspisCircleGroupOrder.P) = (word 874004867 0 0 0 0 0 0 0) from embedded_scalar_word 874004867] at hm
  exact hm
theorem SecondEncoder01Double2 : doubledFactor ((word 874004867 0 0 0 0 0 0 0)) 1 = (word 1292830135 0 0 0 0 0 0 0) := by
  have h : doubledFactor (874004867 : ZMod AspisCircleGroupOrder.P) 1 = 1292830135 := doubled_cell _ _ (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1527769015079375377) 1292830135 2147483647).mpr (by norm_num))
  have hm := congrArg (algebraMap (ZMod AspisCircleGroupOrder.P) WideExact) h
  rw [NaturalEmbedding.map_doubledFactor] at hm
  rw [show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (874004867:ZMod AspisCircleGroupOrder.P) = (word 874004867 0 0 0 0 0 0 0) from embedded_scalar_word 874004867,show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (1292830135:ZMod AspisCircleGroupOrder.P) = (word 1292830135 0 0 0 0 0 0 0) from embedded_scalar_word 1292830135] at hm
  exact hm
theorem SecondEncoder01Double3 : doubledFactor ((word 1292830135 0 0 0 0 0 0 0)) 1 = (word 1609399016 0 0 0 0 0 0 0) := by
  have h : doubledFactor (1292830135 : ZMod AspisCircleGroupOrder.P) 1 = 1609399016 := doubled_cell _ _ (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3342819515928236449) 1609399016 2147483647).mpr (by norm_num))
  have hm := congrArg (algebraMap (ZMod AspisCircleGroupOrder.P) WideExact) h
  rw [NaturalEmbedding.map_doubledFactor] at hm
  rw [show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (1292830135:ZMod AspisCircleGroupOrder.P) = (word 1292830135 0 0 0 0 0 0 0) from embedded_scalar_word 1292830135,show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (1609399016:ZMod AspisCircleGroupOrder.P) = (word 1609399016 0 0 0 0 0 0 0) from embedded_scalar_word 1609399016] at hm
  exact hm
theorem SecondEncoder01Double4 : doubledFactor ((word 1609399016 0 0 0 0 0 0 0)) 1 = (word 149707412 0 0 0 0 0 0 0) := by
  have h : doubledFactor (1609399016 : ZMod AspisCircleGroupOrder.P) 1 = 149707412 := doubled_cell _ _ (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (5180330385403536511) 149707412 2147483647).mpr (by norm_num))
  have hm := congrArg (algebraMap (ZMod AspisCircleGroupOrder.P) WideExact) h
  rw [NaturalEmbedding.map_doubledFactor] at hm
  rw [show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (1609399016:ZMod AspisCircleGroupOrder.P) = (word 1609399016 0 0 0 0 0 0 0) from embedded_scalar_word 1609399016,show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (149707412:ZMod AspisCircleGroupOrder.P) = (word 149707412 0 0 0 0 0 0 0) from embedded_scalar_word 149707412] at hm
  exact hm
theorem SecondEncoder01Double5 : doubledFactor ((word 149707412 0 0 0 0 0 0 0)) 1 = (word 1125599904 0 0 0 0 0 0 0) := by
  have h : doubledFactor (149707412 : ZMod AspisCircleGroupOrder.P) 1 = 1125599904 := doubled_cell _ _ (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (44824618415475487) 1125599904 2147483647).mpr (by norm_num))
  have hm := congrArg (algebraMap (ZMod AspisCircleGroupOrder.P) WideExact) h
  rw [NaturalEmbedding.map_doubledFactor] at hm
  rw [show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (149707412:ZMod AspisCircleGroupOrder.P) = (word 149707412 0 0 0 0 0 0 0) from embedded_scalar_word 149707412,show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (1125599904:ZMod AspisCircleGroupOrder.P) = (word 1125599904 0 0 0 0 0 0 0) from embedded_scalar_word 1125599904] at hm
  exact hm
theorem SecondEncoder01Twice0 : doubledFactor (word 1528133027 0 0 0 0 0 0 0) 2 = (word 874004867 0 0 0 0 0 0 0) := by
  rw [show (2:Nat) = 1+1 from rfl,AspisV5FriNaturalBasisRadix4.doubledFactor_add,SecondEncoder01Double0,SecondEncoder01Double1]
theorem SecondEncoder01Twice2 : doubledFactor (word 874004867 0 0 0 0 0 0 0) 2 = (word 1609399016 0 0 0 0 0 0 0) := by
  rw [show (2:Nat) = 1+1 from rfl,AspisV5FriNaturalBasisRadix4.doubledFactor_add,SecondEncoder01Double2,SecondEncoder01Double3]
theorem SecondEncoder01Twice4 : doubledFactor (word 1609399016 0 0 0 0 0 0 0) 2 = (word 1125599904 0 0 0 0 0 0 0) := by
  rw [show (2:Nat) = 1+1 from rfl,AspisV5FriNaturalBasisRadix4.doubledFactor_add,SecondEncoder01Double4,SecondEncoder01Double5]
theorem SecondEncoder01N2_0Even : (word 1213667367 813612957 1407149891 1066313972 1402109752 1212378485 230946242 1892204200) + (word 1609399016 0 0 0 0 0 0 0) * (word 751593879 808070751 1584866399 35810466 1361495387 1063123509 215986458 1841095909) = (word 927371997 1138603641 1793872808 1209651758 265489888 2084159498 2006630733 508304178) := by
  exact scalar_horner_cells 1609399016 1213667367 813612957 1407149891 1066313972 1402109752 1212378485 230946242 1892204200 751593879 808070751 1584866399 35810466 1361495387 1063123509 215986458 1841095909 927371997 1138603641 1793872808 1209651758 265489888 2084159498 2006630733 508304178
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1209614450507890431) 927371997 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1300508272331393973) 1138603641 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2550682424449213275) 1793872808 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (57633329809215428) 1209651758 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2191189337528448944) 265489888 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1710989930483445629) 2084159498 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (347608393205471570) 2006630733 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2963057946198429744) 508304178 2147483647).mpr (by norm_num))
theorem SecondEncoder01N2_0Odd : (word 965491571 1577915901 90082722 1860944331 981936563 583530391 400888017 390354927) + (word 1609399016 0 0 0 0 0 0 0) * (word 1302875526 934732730 698845500 1146617063 597313715 1779758593 1722077052 1102277409) = (word 138761886 121976243 207430672 1531061089 1516497338 812696000 249230055 1085617828) := by
  exact scalar_horner_cells 1609399016 965491571 1577915901 90082722 1860944331 981936563 583530391 400888017 390354927 1302875526 934732730 698845500 1146617063 597313715 1779758593 1722077052 1102277409 138761886 121976243 207430672 1531061089 1516497338 812696000 249230055 1085617828
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2096846590480373987) 138761886 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1504357937462909581) 121976243 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1124721260126110722) 207430672 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1845364374781954339) 1531061089 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (961316106146241003) 1516497338 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2864341728875274879) 812696000 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2771509113365868849) 249230055 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1774004177793984471) 1085617828 2147483647).mpr (by norm_num))
theorem SecondEncoder01N2_0Join : (word 927371997 1138603641 1793872808 1209651758 265489888 2084159498 2006630733 508304178) + (word 149707412 0 0 0 0 0 0 0) * (word 138761886 121976243 207430672 1531061089 1516497338 812696000 249230055 1085617828) = (word 705416529 1715957776 252670884 1989084413 1065793585 1105707347 764510779 1073228115) := by
  exact scalar_horner_cells 149707412 927371997 1138603641 1793872808 1209651758 265489888 2084159498 2006630733 508304178 138761886 121976243 207430672 1531061089 1516497338 812696000 249230055 1085617828 705416529 1715957776 252670884 1989084413 1065793585 1105707347 764510779 1073228115
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (20773683764671029) 705416529 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (18260748803616757) 1715957776 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (31053910868413672) 252670884 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (229211194457743426) 1989084413 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (227030892042359144) 1065793585 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (121666616986911498) 1105707347 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (37311588533298393) 764510779 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (162525035959245314) 1073228115 2147483647).mpr (by norm_num))
theorem SecondEncoder01N2_0 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨0+16*j.val,by omega⟩) (word 1609399016 0 0 0 0 0 0 0) = (word 705416529 1715957776 252670884 1989084413 1065793585 1105707347 764510779 1073228115) := by
  rw [natural_eval_four (n := 1),SecondEncoder01Double4,SecondEncoder01Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 149707412 0 0 0 0 0 0 0)*b) SecondEncoder01N2_0Even SecondEncoder01N2_0Odd) SecondEncoder01N2_0Join
theorem SecondEncoder01N2_4Even : (word 826798254 1904578664 1291927052 1994897758 289426841 727445281 869799204 1927009626) + (word 1609399016 0 0 0 0 0 0 0) * (word 1427230089 1648723266 2446663 1517011596 2000549500 628428508 932028528 208088860) = (word 603163144 1204270133 89216755 380009724 923270691 1749327421 1274612042 1728673447) := by
  exact scalar_horner_cells 1609399016 826798254 1904578664 1291927052 1994897758 289426841 727445281 869799204 1927009626 1427230089 1648723266 2446663 1517011596 2000549500 628428508 932028528 208088860 603163144 1204270133 89216755 380009724 923270691 1749327421 1274612042 1728673447
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2296982701668990678) 603163144 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2653453603861284920) 1204270133 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3937658316610660) 89216755 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2441476971857887294) 380009724 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3219682397048718841) 923270691 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1011392223128993409) 1749327421 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1500005796716927652) 1274612042 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (334898008451571386) 1728673447 2147483647).mpr (by norm_num))
theorem SecondEncoder01N2_4Odd : (word 97059888 1029978200 684868367 976842103 2067396965 1332387641 1084141282 1404862811) + (word 1609399016 0 0 0 0 0 0 0) * (word 1258828241 1939959230 1850357758 1336006516 73321534 1793716322 799233515 500617635) = (word 1387007433 1737134056 1704051232 1134809759 958731492 1758799938 651765194 1704326929) := by
  exact scalar_horner_cells 1609399016 97059888 1029978200 684868367 976842103 2067396965 1332387641 1084141282 1404862811 1258828241 1939959230 1850357758 1336006516 73321534 1793716322 799233515 500617635 1387007433 1737134056 1704051232 1134809759 958731492 1758799938 651765194 1704326929
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2025956932475470744) 1387007433 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3122168476872095880) 1737134056 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2977963955658034495) 1704051232 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2150167573196830359) 1134809759 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (118003606738607509) 958731492 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2886805284942326793) 1758799938 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1286285633679362522) 651765194 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (805693530566109971) 1704326929 2147483647).mpr (by norm_num))
theorem SecondEncoder01N2_4Join : (word 603163144 1204270133 89216755 380009724 923270691 1749327421 1274612042 1728673447) + (word 149707412 0 0 0 0 0 0 0) * (word 1387007433 1737134056 1704051232 1134809759 958731492 1758799938 651765194 1704326929) = (word 1867748562 1267879954 2020178482 1890798075 805048336 667811355 1102656586 760822351) := by
  exact scalar_horner_cells 149707412 603163144 1204270133 89216755 380009724 923270691 1749327421 1274612042 1728673447 1387007433 1737134056 1704051232 1134809759 958731492 1758799938 651765194 1704326929 1867748562 1267879954 2020178482 1890798075 805048336 667811355 1102656586 760822351
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (207645293822356540) 1867748562 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (260061845025093205) 1267879954 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (255109099947348339) 2020178482 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (169889432512243432) 1890798075 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (143529211393489395) 805048336 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (263305388693067877) 667811355 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (97574081700029970) 1102656586 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (255150375471171195) 760822351 2147483647).mpr (by norm_num))
theorem SecondEncoder01N2_4 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨4+16*j.val,by omega⟩) (word 1609399016 0 0 0 0 0 0 0) = (word 1867748562 1267879954 2020178482 1890798075 805048336 667811355 1102656586 760822351) := by
  rw [natural_eval_four (n := 1),SecondEncoder01Double4,SecondEncoder01Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 149707412 0 0 0 0 0 0 0)*b) SecondEncoder01N2_4Even SecondEncoder01N2_4Odd) SecondEncoder01N2_4Join
theorem SecondEncoder01N2_8Even : (word 40985726 2077261552 815186184 1221210842 1266598038 1679999064 600855812 1700107522) + (word 1609399016 0 0 0 0 0 0 0) * (word 2032020984 1186504707 368739285 347985122 1258351098 1129109443 119468654 1066674864) = (word 420501898 69872684 639332571 252457745 1316734084 1334844442 512795333 613028245) := by
  exact scalar_horner_cells 1609399016 40985726 2077261552 815186184 1221210842 1266598038 1679999064 600855812 1700107522 2032020984 1186504707 368739285 347985122 1258351098 1129109443 119468654 1066674864 420501898 69872684 639332571 252457745 1316734084 1334844442 512795333 613028245
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3270332572181937470) 420501898 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1909559510002429864) 69872684 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (593448643254729744) 639332571 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (560046914150650794) 252457745 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2025189020170317606) 1316734084 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1817187628200507152) 1334844442 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (192272734791300276) 512795333 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1716705478213641346) 613028245 2147483647).mpr (by norm_num))
theorem SecondEncoder01N2_8Odd : (word 304505542 569595373 1126667917 1742760777 2052679802 970299213 2121408984 1852620772) + (word 1609399016 0 0 0 0 0 0 0) * (word 750890526 2056811945 1172644005 256225607 1486534926 1124832238 110081123 294948549) = (word 1677148870 1686510698 1954449835 2024929512 1226768914 2020085400 775331283 2108023892) := by
  exact scalar_horner_cells 1609399016 304505542 569595373 1126667917 1742760777 2052679802 970299213 2121408984 1852620772 750890526 2056811945 1172644005 256225607 1486534926 1124832238 110081123 294948549 1677148870 1686510698 1954449835 2024929512 1226768914 2020085400 775331283 2108023892
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1208482473972627958) 1677148870 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3310231120949641493) 1686510698 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1887252108891966997) 1954449835 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (412369241522563489) 2024929512 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2392427849206712618) 1226768914 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1810303897972577021) 2020085400 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (177164453157783952) 775331283 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (474689906383848556) 2108023892 2147483647).mpr (by norm_num))
theorem SecondEncoder01N2_8Join : (word 420501898 69872684 639332571 252457745 1316734084 1334844442 512795333 613028245) + (word 149707412 0 0 0 0 0 0 0) * (word 1677148870 1686510698 1954449835 2024929512 1226768914 2020085400 775331283 2108023892) = (word 385653455 1349115297 1164716559 633054795 2027175927 1029624307 593284613 1089076017) := by
  exact scalar_horner_cells 149707412 420501898 69872684 639332571 252457745 1316734084 1334844442 512795333 613028245 1677148870 1686510698 1954449835 2024929512 1226768914 2020085400 775331283 2108023892 385653455 1349115297 1164716559 633054795 2027175927 1029624307 593284613 1089076017
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (251081617286926338) 385653455 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (252483151977766260) 1349115297 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (292595627321009591) 1164716559 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (303146956976400689) 633054795 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (183656400553724652) 2027175927 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (302421758587829242) 1029624307 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (116072840333364929) 593284613 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (315586801918515749) 1089076017 2147483647).mpr (by norm_num))
theorem SecondEncoder01N2_8 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨8+16*j.val,by omega⟩) (word 1609399016 0 0 0 0 0 0 0) = (word 385653455 1349115297 1164716559 633054795 2027175927 1029624307 593284613 1089076017) := by
  rw [natural_eval_four (n := 1),SecondEncoder01Double4,SecondEncoder01Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 149707412 0 0 0 0 0 0 0)*b) SecondEncoder01N2_8Even SecondEncoder01N2_8Odd) SecondEncoder01N2_8Join
theorem SecondEncoder01N2_12Even : (word 791729310 1099013888 1545474896 546014370 1055382302 600854957 2017071000 1058194325) + (word 1609399016 0 0 0 0 0 0 0) * (word 770888467 789102194 1194338439 133011904 1639320894 179525265 1889270345 1780791738) = (word 601728056 1291471619 644347203 668297290 466865674 1222235049 2077580401 932964329) := by
  exact scalar_horner_cells 1609399016 791729310 1099013888 1545474896 546014370 1055382302 600854957 2017071000 1058194325 770888467 789102194 1194338439 133011904 1639320894 179525265 1889270345 1780791738 601728056 1291471619 644347203 668297290 466865674 1222235049 2077580401 932964329
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1240667141027277782) 601728056 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1269980295646054992) 1291471619 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1922167110043050920) 644347203 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (214069227959900834) 668297290 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2638321434767222606) 466865674 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (288927785438994197) 1222235049 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3040589836218051520) 2077580401 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2866004471896324133) 932964329 2147483647).mpr (by norm_num))
theorem SecondEncoder01N2_12Odd : (word 878102572 1824698862 588449883 976673936 1935660151 432607327 1589278674 1719400223) + (word 1609399016 0 0 0 0 0 0 0) * (word 1048225283 566912653 422006833 857647012 404532783 1625677519 1380713545 1934286288) = (word 1127521072 1575664903 706864953 1594263924 1022696088 1435173886 2045460206 1879151507) := by
  exact scalar_horner_cells 1609399016 878102572 1824698862 588449883 976673936 1935660151 432607327 1589278674 1719400223 1048225283 566912653 422006833 857647012 404532783 1625677519 1380713545 1934286288 1127521072 1575664903 706864953 1594263924 1022696088 1435173886 2045460206 1879151507
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1687012739884624100) 1127521072 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (912388667720848310) 1575664903 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (679177382363926211) 706864953 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1380296258164814128) 1594263924 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (651054664835601679) 1022696088 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2616363799844528631) 1435173886 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2222119022290150394) 2045460206 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3113038450288892831) 1879151507 2147483647).mpr (by norm_num))
theorem SecondEncoder01N2_12Join : (word 601728056 1291471619 644347203 668297290 466865674 1222235049 2077580401 932964329) + (word 149707412 0 0 0 0 0 0 0) * (word 1127521072 1575664903 706864953 1594263924 1022696088 1435173886 2045460206 1879151507) = (word 298163768 539238434 1623693053 1098876733 1296072351 1086198681 668810747 834261577) := by
  exact scalar_horner_cells 149707412 601728056 1291471619 644347203 668297290 466865674 1222235049 2077580401 932964329 1127521072 1575664903 706864953 1594263924 1022696088 1435173886 2045460206 1879151507 298163768 539238434 1623693053 1098876733 1296072351 1086198681 668810747 834261577
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (168798262266313720) 298163768 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (235888716098832655) 539238434 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (105822923391478839) 1623693053 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (238673126775301978) 1098876733 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (153105185063869930) 1296072351 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (214856169465278081) 1086198681 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (306220555866827273) 668810747 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (281322909801834213) 834261577 2147483647).mpr (by norm_num))
theorem SecondEncoder01N2_12 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨12+16*j.val,by omega⟩) (word 1609399016 0 0 0 0 0 0 0) = (word 298163768 539238434 1623693053 1098876733 1296072351 1086198681 668810747 834261577) := by
  rw [natural_eval_four (n := 1),SecondEncoder01Double4,SecondEncoder01Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 149707412 0 0 0 0 0 0 0)*b) SecondEncoder01N2_12Even SecondEncoder01N2_12Odd) SecondEncoder01N2_12Join
theorem SecondEncoder01N1_0Even : (word 705416529 1715957776 252670884 1989084413 1065793585 1105707347 764510779 1073228115) + (word 874004867 0 0 0 0 0 0 0) * (word 1867748562 1267879954 2020178482 1890798075 805048336 667811355 1102656586 760822351) = (word 597251043 15515115 1119967302 1098697929 580812474 1284562526 1598930868 843834977) := by
  exact scalar_horner_cells 874004867 705416529 1715957776 252670884 1989084413 1065793585 1105707347 764510779 1073228115 1867748562 1267879954 2020178482 1890798075 805048336 667811355 1102656586 760822351 597251043 15515115 1119967302 1098697929 580812474 1284562526 1598930868 843834977
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1632421334225667783) 597251043 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1108133252283693894) 15515115 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1765645825729342778) 1119967302 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1652566722053315438) 1098697929 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (703616164900044897) 580812474 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (583670375613572132) 1284562526 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (963727223558114841) 1598930868 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (664962438769610432) 843834977 2147483647).mpr (by norm_num))
theorem SecondEncoder01N1_0Odd : (word 385653455 1349115297 1164716559 633054795 2027175927 1029624307 593284613 1089076017) + (word 874004867 0 0 0 0 0 0 0) * (word 298163768 539238434 1623693053 1098876733 1296072351 1086198681 668810747 834261577) = (word 415526884 1733539150 738203346 934580194 726942055 642658043 303148935 7997765) := by
  exact scalar_horner_cells 874004867 385653455 1349115297 1164716559 633054795 2027175927 1029624307 593284613 1089076017 298163768 539238434 1623693053 1098876733 1296072351 1086198681 668810747 834261577 415526884 1733539150 738203346 934580194 726942055 642658043 303148935 7997765
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (260596584780712311) 415526884 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (471297017138573575) 1733539150 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1419115632000805510) 738203346 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (960423613508114306) 934580194 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1132773544785308244) 726942055 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (949342934752604734) 642658043 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (584543848573190262) 303148935 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (729148679738171276) 7997765 2147483647).mpr (by norm_num))
theorem SecondEncoder01N1_0Join : (word 597251043 15515115 1119967302 1098697929 580812474 1284562526 1598930868 843834977) + (word 1292830135 0 0 0 0 0 0 0) * (word 415526884 1733539150 738203346 934580194 726942055 642658043 303148935 7997765) = (word 1601820494 1410619946 1376713240 606484875 725550978 203678190 287940270 940267418) := by
  exact scalar_horner_cells 1292830135 597251043 15515115 1119967302 1098697929 580812474 1284562526 1598930868 843834977 415526884 1733539150 738203346 934580194 726942055 642658043 303148935 7997765 1601820494 1410619946 1376713240 606484875 725550978 203678190 287940270 940267418
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (537205678135100383) 1601820494 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2241171653337800365) 1410619946 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (954371532586599012) 1376713240 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1208253439476044119) 606484875 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (939812595683639899) 725550978 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (830847685775088331) 203678190 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (391920080160087093) 287940270 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (10339752448483252) 940267418 2147483647).mpr (by norm_num))
theorem SecondEncoder01N1_0 : naturalEval (fun j : Fin 16 => FinalMessageValues ⟨0+4*j.val,by omega⟩) (word 874004867 0 0 0 0 0 0 0) = (word 1601820494 1410619946 1376713240 606484875 725550978 203678190 287940270 940267418) := by
  rw [natural_eval_four (n := 4),SecondEncoder01Double2,SecondEncoder01Twice2]
  have hl0 : laneCoefficients 4 0 (fun j : Fin 16 => FinalMessageValues ⟨0+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨0+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 0+4*(4*j.val+0) = 0+16*j.val
    omega
  rw [hl0]
  rw [SecondEncoder01N2_0]
  have hl1 : laneCoefficients 4 1 (fun j : Fin 16 => FinalMessageValues ⟨0+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨4+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 0+4*(4*j.val+1) = 4+16*j.val
    omega
  rw [hl1]
  rw [SecondEncoder01N2_4]
  have hl2 : laneCoefficients 4 2 (fun j : Fin 16 => FinalMessageValues ⟨0+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨8+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 0+4*(4*j.val+2) = 8+16*j.val
    omega
  rw [hl2]
  rw [SecondEncoder01N2_8]
  have hl3 : laneCoefficients 4 3 (fun j : Fin 16 => FinalMessageValues ⟨0+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨12+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 0+4*(4*j.val+3) = 12+16*j.val
    omega
  rw [hl3]
  rw [SecondEncoder01N2_12]
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1292830135 0 0 0 0 0 0 0)*b) SecondEncoder01N1_0Even SecondEncoder01N1_0Odd) SecondEncoder01N1_0Join
theorem SecondEncoder01N2_1Even : (word 2002895451 953660078 557004559 920382345 1892417994 1292801089 1711431510 1448758410) + (word 1609399016 0 0 0 0 0 0 0) * (word 1240286347 673037698 1145852876 1041509897 748559103 1277064078 817980808 343424958) = (word 1244159872 226878651 1633271048 988878037 2037718657 825936942 1528508632 1173476951) := by
  exact scalar_horner_cells 1609399016 2002895451 953660078 557004559 920382345 1892417994 1292801089 1711431510 1448758410 1240286347 673037698 1145852876 1041509897 748559103 1277064078 817980808 343424958 1244159872 226878651 1633271048 988878037 2037718657 825936942 1528508632 1173476951
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1996115628422930003) 1244159872 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1083186209845765246) 226878651 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1844134491672174575) 1633271048 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1676205004306443697) 988878037 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1204730285678460642) 2037718657 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2055305671794948337) 825936942 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1316457509213516438) 1528508632 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (552707790923799738) 1173476951 2147483647).mpr (by norm_num))
theorem SecondEncoder01N2_1Odd : (word 1472111981 135957766 700456534 1921974776 1274128909 1677442717 949319292 707987642) + (word 1609399016 0 0 0 0 0 0 0) * (word 586924800 1377695922 325141626 1964622932 1501305823 1360114342 938685863 1726292752) = (word 671948774 1142774594 1308653165 520050678 1530287245 93867074 588839857 1333618256) := by
  exact scalar_horner_cells 1609399016 1472111981 135957766 700456534 1921974776 1274128909 1677442717 949319292 707987642 586924800 1377695922 325141626 1964622932 1501305823 1360114342 938685863 1726292752 671948774 1142774594 1308653165 520050678 1530287245 93867074 588839857 1333618256
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (944596197058108781) 671948774 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2217262461349970518) 1142774594 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (523282613645496550) 1308653165 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3161862215493809688) 520050678 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2416200115525399077) 1530287245 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2188966685339730189) 93867074 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1510720105194630100) 588839857 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2778293857104719674) 1333618256 2147483647).mpr (by norm_num))
theorem SecondEncoder01N2_1Join : (word 1244159872 226878651 1633271048 988878037 2037718657 825936942 1528508632 1173476951) + (word 149707412 0 0 0 0 0 0 0) * (word 671948774 1142774594 1308653165 520050678 1530287245 93867074 588839857 1333618256) = (word 701002497 1982559978 1026332032 879598918 787440646 1431433180 2141670349 666090097) := by
  exact scalar_horner_cells 149707412 1244159872 226878651 1633271048 988878037 2037718657 825936942 1528508632 1173476951 671948774 1142774594 1308653165 520050678 1530287245 93867074 588839857 1333618256 701002497 1982559978 1026332032 879598918 787440646 1431433180 2141670349 666090097
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (100595713196272760) 701002497 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (171081827193969379) 1982559978 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (195915080171030028) 1026332032 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (77855442101103373) 879598918 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (229095345103278597) 787440646 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (14052597546489430) 1431433180 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (88153692602428716) 2141670349 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (199652538875190423) 666090097 2147483647).mpr (by norm_num))
theorem SecondEncoder01N2_1 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨1+16*j.val,by omega⟩) (word 1609399016 0 0 0 0 0 0 0) = (word 701002497 1982559978 1026332032 879598918 787440646 1431433180 2141670349 666090097) := by
  rw [natural_eval_four (n := 1),SecondEncoder01Double4,SecondEncoder01Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 149707412 0 0 0 0 0 0 0)*b) SecondEncoder01N2_1Even SecondEncoder01N2_1Odd) SecondEncoder01N2_1Join
theorem SecondEncoder01N2_5Even : (word 701766016 1786921711 929497062 45896138 1452004862 952601227 536486153 158584055) + (word 1609399016 0 0 0 0 0 0 0) * (word 1365805159 507202732 734531367 1262848629 1131543424 67322234 1552721576 1738479331) = (word 2129554380 2024657034 1557661427 796381598 1337883766 1340268949 1841386052 2102922171) := by
  exact scalar_horner_cells 1609399016 701766016 1786921711 929497062 45896138 1452004862 952601227 536486153 158584055 1365805159 507202732 734531367 1262848629 1131543424 67322234 1552721576 1738479331 2129554380 2024657034 1557661427 796381598 1337883766 1340268949 1841386052 2102922171
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2198125479644089560) 2129554380 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (816291579580233423) 2024657034 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1182154060200431934) 1557661427 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2032427340915445202) 796381598 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1821104874598875646) 1337883766 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (108348338107122971) 1340268949 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2498948577072855369) 1841386052 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2797906924806322351) 2102922171 2147483647).mpr (by norm_num))
theorem SecondEncoder01N2_5Odd : (word 1699573066 1829985965 1037842756 1048156995 495356252 1641777978 2106411162 827264285) + (word 1609399016 0 0 0 0 0 0 0) * (word 1580943388 847150595 933493053 1665921149 192178774 494935171 1063671361 2136126097) = (word 2012148334 1667338141 1500059792 1024111868 1575455428 1139712164 1612120547 2080543853) := by
  exact scalar_horner_cells 1609399016 1699573066 1829985965 1037842756 1048156995 495356252 1641777978 2106411162 827264285 1580943388 847150595 933493053 1665921149 192178774 494935171 1063671361 2136126097 2012148334 1667338141 1500059792 1024111868 1575455428 1139712164 1612120547 2080543853
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2544368734698479274) 2012148334 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1363403335826800485) 1667338141 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1502362801978878604) 1500059792 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2681131858982346379) 1024111868 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (309292330267042636) 1575455428 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (796548178832969714) 1139712164 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1711871643847191938) 1612120547 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3437879239390984837) 2080543853 2147483647).mpr (by norm_num))
theorem SecondEncoder01N2_5Join : (word 2129554380 2024657034 1557661427 796381598 1337883766 1340268949 1841386052 2102922171) + (word 149707412 0 0 0 0 0 0 0) * (word 2012148334 1667338141 1500059792 1024111868 1575455428 1139712164 1612120547 2080543853) = (word 1276224505 222012541 725124295 2044358029 329219022 910017146 1840190985 1545949833) := by
  exact scalar_horner_cells 149707412 2129554380 2024657034 1557661427 796381598 1337883766 1340268949 1841386052 2102922171 2012148334 1667338141 1500059792 1024111868 1575455428 1139712164 1612120547 2080543853 1276224505 222012541 725124295 2044358029 329219022 910017146 1840190985 1545949833
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (301233521772805988) 1276224505 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (249612880042658126) 222012541 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (224570070863239731) 725124295 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (153317138153147214) 2044358029 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (235857356185116102) 329219022 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (170623359837628517) 910017146 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (241346396764780416) 1840190985 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (311472837888060607) 1545949833 2147483647).mpr (by norm_num))
theorem SecondEncoder01N2_5 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨5+16*j.val,by omega⟩) (word 1609399016 0 0 0 0 0 0 0) = (word 1276224505 222012541 725124295 2044358029 329219022 910017146 1840190985 1545949833) := by
  rw [natural_eval_four (n := 1),SecondEncoder01Double4,SecondEncoder01Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 149707412 0 0 0 0 0 0 0)*b) SecondEncoder01N2_5Even SecondEncoder01N2_5Odd) SecondEncoder01N2_5Join
theorem SecondEncoder01N2_9Even : (word 1738068416 1038636041 1981653355 1620136026 1954754734 1932749779 1253966448 1154563041) + (word 1609399016 0 0 0 0 0 0 0) * (word 919343220 499620580 1936402594 675935549 1080748348 573538804 1303715547 1571772747) = (word 1087644043 1912782795 856773537 1830896965 694158328 112338993 395440072 32299712) := by
  exact scalar_horner_cells 1609399016 1738068416 1038636041 1981653355 1620136026 1954754734 1932749779 1253966448 1154563041 919343220 499620580 1936402594 675935549 1080748348 573538804 1303715547 1571772747 1087644043 1912782795 856773537 1830896965 694158328 112338993 395440072 32299712
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1479590075372339936) 1087644043 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (804088870863985321) 1912782795 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3116444431345100859) 856773537 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1087850009060155810) 1830896965 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1739355329769580302) 694158328 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (923052788728166643) 112338993 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2098198519739668200) 395440072 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2529609513551979993) 32299712 2147483647).mpr (by norm_num))
theorem SecondEncoder01N2_9Odd : (word 3437992 831071894 2089413953 1804944823 557041174 557859801 1525194956 653704742) + (word 1609399016 0 0 0 0 0 0 0) * (word 1872533969 1705733611 332232435 260704632 1979911412 1286223411 2039816679 1787653285) = (word 277856858 1258790444 876331828 552489472 1786315210 218186001 321958446 1015250044) := by
  exact scalar_horner_cells 1609399016 3437992 831071894 2089413953 1804944823 557041174 557859801 1525194956 653704742 1872533969 1705733611 332232435 260704632 1979911412 1286223411 2039816679 1787653285 277856858 1258790444 876331828 552489472 1786315210 218186001 321958446 1015250044
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3013654327138612496) 277856858 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2745205995932598670) 1258790444 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (534694556061697913) 876331828 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (419577780012386935) 552489472 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3186467478797011766) 1786315210 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2070046692577423377) 218186001 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3282878957528182820) 321958446 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2877047438481872302) 1015250044 2147483647).mpr (by norm_num))
theorem SecondEncoder01N2_9Join : (word 1087644043 1912782795 856773537 1830896965 694158328 112338993 395440072 32299712) + (word 149707412 0 0 0 0 0 0 0) * (word 277856858 1258790444 876331828 552489472 1786315210 218186001 321958446 1015250044) = (word 1516483199 902868546 2144511242 1510498586 1067072336 14669722 35363040 1581014903) := by
  exact scalar_horner_cells 149707412 1087644043 1912782795 856773537 1830896965 694158328 112338993 395440072 32299712 277856858 1258790444 876331828 552489472 1786315210 218186001 321958446 1015250044 1516483199 902868546 2144511242 1510498586 1067072336 14669722 35363040 1581014903
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (41597232205275539) 1516483199 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (188450261534353723) 902868546 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (131193370879882673) 2144511242 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (82711770841263429) 1510498586 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (267424627799494848) 1067072336 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (32664061656678405) 14669722 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (48199566117641824) 35363040 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (151990456652425840) 1581014903 2147483647).mpr (by norm_num))
theorem SecondEncoder01N2_9 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨9+16*j.val,by omega⟩) (word 1609399016 0 0 0 0 0 0 0) = (word 1516483199 902868546 2144511242 1510498586 1067072336 14669722 35363040 1581014903) := by
  rw [natural_eval_four (n := 1),SecondEncoder01Double4,SecondEncoder01Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 149707412 0 0 0 0 0 0 0)*b) SecondEncoder01N2_9Even SecondEncoder01N2_9Odd) SecondEncoder01N2_9Join
theorem SecondEncoder01N2_13Even : (word 2040755468 716815140 1477303637 773613905 1592352310 281416948 631311106 1835926509) + (word 1609399016 0 0 0 0 0 0 0) * (word 1958184019 1834450816 1665574902 1894693592 1896311131 662530775 324417899 1624795963) = (word 1515368024 1345983685 256241941 1109090868 2026531617 1862055738 783216847 1205640368) := by
  exact scalar_horner_cells 1609399016 2040755468 716815140 1477303637 773613905 1592352310 281416948 631311106 1835926509 1958184019 1834450816 1665574902 1894693592 1896311131 662530775 324417899 1624795963 1515368024 1345983685 256241941 1109090868 2026531617 1862055738 783216847 1205640368
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3151499435366280772) 1515368024 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2952363338887612196) 1345983685 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2680574609830400069) 256241941 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3049318003359919377) 1109090868 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3051921269853599406) 2026531617 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1066276377636134348) 1862055738 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (522117848054698490) 783216847 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2614945025888898917) 1205640368 2147483647).mpr (by norm_num))
theorem SecondEncoder01N2_13Odd : (word 1897859934 1013484353 991383237 885856602 900455215 488174219 1228912004 1510512964) + (word 1609399016 0 0 0 0 0 0 0) * (word 379945446 565465623 1186479859 1113874840 2047470627 1185494922 238835888 1128623140) = (word 65747561 1484735299 1225202882 700557606 2114933175 547470334 1741629502 305796938) := by
  exact scalar_horner_cells 1609399016 1897859934 1013484353 991383237 885856602 900455215 488174219 1228912004 1510512964 379945446 565465623 1186479859 1113874840 2047470627 1185494922 238835888 1128623140 65747561 1484735299 1225202882 700557606 2114933175 547470334 1741629502 305796938
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (611483828823941070) 65747561 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (910059818251511321) 1484735299 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1909519518569801981) 1225202882 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1792669072329014042) 700557606 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3295197213283158247) 2114933175 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1907934361427970971) 547470334 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (384382244361598212) 1741629502 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1816404972461343204) 305796938 2147483647).mpr (by norm_num))
theorem SecondEncoder01N2_13Join : (word 1515368024 1345983685 256241941 1109090868 2026531617 1862055738 783216847 1205640368) + (word 149707412 0 0 0 0 0 0 0) * (word 65747561 1484735299 1225202882 700557606 2114933175 547470334 1741629502 305796938) = (word 1911246124 1466032889 1601048531 494517595 1373485436 1761808156 385655443 119496942) := by
  exact scalar_horner_cells 149707412 1515368024 1345983685 256241941 1109090868 2026531617 1862055738 783216847 1205640368 65747561 1484735299 1225202882 700557606 2114933175 547470334 1741629502 305796938 1911246124 1466032889 1601048531 494517595 1373485436 1761808156 385655443 119496942
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (9842898717990156) 1911246124 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (222275880464319873) 1466032889 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (183421952895403325) 1601048531 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (104878667260266540) 494517595 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (316621174208724717) 1373485436 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (81960368711971346) 1761808156 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (260734846190485671) 385655443 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (45780069391144824) 119496942 2147483647).mpr (by norm_num))
theorem SecondEncoder01N2_13 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨13+16*j.val,by omega⟩) (word 1609399016 0 0 0 0 0 0 0) = (word 1911246124 1466032889 1601048531 494517595 1373485436 1761808156 385655443 119496942) := by
  rw [natural_eval_four (n := 1),SecondEncoder01Double4,SecondEncoder01Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 149707412 0 0 0 0 0 0 0)*b) SecondEncoder01N2_13Even SecondEncoder01N2_13Odd) SecondEncoder01N2_13Join
theorem SecondEncoder01N1_1Even : (word 701002497 1982559978 1026332032 879598918 787440646 1431433180 2141670349 666090097) + (word 874004867 0 0 0 0 0 0 0) * (word 1276224505 222012541 725124295 2044358029 329219022 910017146 1840190985 1545949833) = (word 599730503 898571433 621688062 534007105 860327598 1590742179 643024212 2132434748) := by
  exact scalar_horner_cells 874004867 701002497 1982559978 1026332032 879598918 787440646 1431433180 2141670349 666090097 1276224505 222012541 725124295 2044358029 329219022 910017146 1840190985 1545949833 599730503 898571433 621688062 534007105 860327598 1590742179 643024212 2132434748
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1115426429455668332) 599730503 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (194040043351597025) 898571433 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (633762164036275797) 621688062 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1786778868116126061) 534007105 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (287739028324420720) 860327598 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (795359416088882762) 1590742179 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1608335879241194344) 643024212 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1351167678845927308) 2132434748 2147483647).mpr (by norm_num))
theorem SecondEncoder01N1_1Odd : (word 1516483199 902868546 2144511242 1510498586 1067072336 14669722 35363040 1581014903) + (word 874004867 0 0 0 0 0 0 0) * (word 1911246124 1466032889 1601048531 494517595 1373485436 1761808156 385655443 119496942) = (word 1054968266 1181835254 1170742508 552561794 622475416 1235473251 231545415 1813872681) := by
  exact scalar_horner_cells 874004867 1516483199 902868546 2144511242 1510498586 1067072336 14669722 35363040 1581014903 1911246124 1466032889 1601048531 494517595 1373485436 1761808156 385655443 119496942 1054968266 1181835254 1170742508 552561794 622475416 1235473251 231545415 1813872681
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1670438415927368707) 1054968266 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1281319881070939309) 1181835254 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1399324210541711619) 1170742508 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (432210786357633451) 552561794 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1200432956884689348) 622475416 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1539828903078964974) 1235473251 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (337064734202404121) 231545415 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (104440910480631617) 1813872681 2147483647).mpr (by norm_num))
theorem SecondEncoder01N1_1Join : (word 599730503 898571433 621688062 534007105 860327598 1590742179 643024212 2132434748) + (word 1292830135 0 0 0 0 0 0 0) * (word 1054968266 1181835254 1170742508 552561794 622475416 1235473251 231545415 1813872681) = (word 2035984589 256703404 1199706025 1636519164 1532959772 204474639 1928130954 1949251821) := by
  exact scalar_horner_cells 1292830135 599730503 898571433 621688062 534007105 860327598 1590742179 643024212 2132434748 1054968266 1181835254 1170742508 552561794 622475416 1235473251 231545415 1813872681 2035984589 256703404 1199706025 1636519164 1532959772 204474639 1928130954 1949251821
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1363894766353226413) 2035984589 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1527912231875150723) 256703404 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1513571195289566642) 1199706025 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (714368539266869295) 1636519164 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (804754976961788758) 1532959772 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1597257051469961064) 204474639 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (299348890776105237) 1928130954 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2345029265182476683) 1949251821 2147483647).mpr (by norm_num))
theorem SecondEncoder01N1_1 : naturalEval (fun j : Fin 16 => FinalMessageValues ⟨1+4*j.val,by omega⟩) (word 874004867 0 0 0 0 0 0 0) = (word 2035984589 256703404 1199706025 1636519164 1532959772 204474639 1928130954 1949251821) := by
  rw [natural_eval_four (n := 4),SecondEncoder01Double2,SecondEncoder01Twice2]
  have hl0 : laneCoefficients 4 0 (fun j : Fin 16 => FinalMessageValues ⟨1+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨1+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 1+4*(4*j.val+0) = 1+16*j.val
    omega
  rw [hl0]
  rw [SecondEncoder01N2_1]
  have hl1 : laneCoefficients 4 1 (fun j : Fin 16 => FinalMessageValues ⟨1+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨5+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 1+4*(4*j.val+1) = 5+16*j.val
    omega
  rw [hl1]
  rw [SecondEncoder01N2_5]
  have hl2 : laneCoefficients 4 2 (fun j : Fin 16 => FinalMessageValues ⟨1+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨9+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 1+4*(4*j.val+2) = 9+16*j.val
    omega
  rw [hl2]
  rw [SecondEncoder01N2_9]
  have hl3 : laneCoefficients 4 3 (fun j : Fin 16 => FinalMessageValues ⟨1+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨13+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 1+4*(4*j.val+3) = 13+16*j.val
    omega
  rw [hl3]
  rw [SecondEncoder01N2_13]
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1292830135 0 0 0 0 0 0 0)*b) SecondEncoder01N1_1Even SecondEncoder01N1_1Odd) SecondEncoder01N1_1Join
theorem SecondEncoder01N2_2Even : (word 1880912690 660280061 1186833777 297197628 922682951 1337023565 545965685 366803473) + (word 1609399016 0 0 0 0 0 0 0) * (word 1211672466 2007098220 1990770429 1774169198 175930457 1287461035 641631008 1061682432) = (word 1771695648 823574598 1188409563 44958806 944961993 2107829603 1962423614 639178725) := by
  exact scalar_horner_cells 1609399016 1880912690 660280061 1186833777 297197628 922682951 1337023565 545965685 366803473 1211672466 2007098220 1990770429 1774169198 175930457 1287461035 641631008 1061682432 1771695648 823574598 1188409563 44958806 944961993 2107829603 1962423614 639178725
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1950064476375606146) 1771695648 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3230221900943631581) 823574598 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3203943970701331641) 1188409563 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2855346161775906796) 44958806 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (283142305302913263) 944961993 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2072038524204365125) 2107829603 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1032640313456253813) 1962423614 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1708670661732090385) 639178725 2147483647).mpr (by norm_num))
theorem SecondEncoder01N2_2Odd : (word 695333426 1459316988 1376598833 2061015321 1079705427 1111491005 1442601209 1057885874) + (word 1609399016 0 0 0 0 0 0 0) * (word 1729631629 1975984695 467054622 1860482885 712707596 907524256 642022818 1288910147) = (word 626446735 1743777798 523116373 309464990 2038667074 174426529 831863959 1802668999) := by
  exact scalar_horner_cells 1609399016 695333426 1459316988 1376598833 2061015321 1079705427 1111491005 1442601209 1057885874 1729631629 1975984695 467054622 1860482885 712707596 907524256 642022818 1288910147 626446735 1743777798 523116373 309464990 2038667074 174426529 831863959 1802668999
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2783667442450410490) 626446735 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3180147825223377108) 1743777798 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (751677250441650785) 523116373 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2994259326464856481) 309464990 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1147030904777830963) 2038667074 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1460568645714023101) 174426529 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1033270892981348297) 831863959 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2074370723352101226) 1802668999 2147483647).mpr (by norm_num))
theorem SecondEncoder01N2_2Join : (word 1771695648 823574598 1188409563 44958806 944961993 2107829603 1962423614 639178725) + (word 149707412 0 0 0 0 0 0 0) * (word 626446735 1743777798 523116373 309464990 2038667074 174426529 831863959 1802668999) = (word 803584612 519473838 286008591 487442434 1155807745 467575715 758461586 610757864) := by
  exact scalar_horner_cells 149707412 1771695648 823574598 1188409563 44958806 944961993 2107829603 1962423614 639178725 626446735 1743777798 523116373 309464990 2038667074 174426529 831863959 1802668999 803584612 519473838 286008591 487442434 1155807745 467575715 758461586 610757864
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (93783721224395468) 803584612 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (261056462065213374) 519473838 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (78314399565066239) 286008591 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (46329202802464686) 487442434 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (305203572523114481) 1155807745 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (26112946348562551) 467575715 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (124536202400387722) 758461586 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (269872911172099313) 610757864 2147483647).mpr (by norm_num))
theorem SecondEncoder01N2_2 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨2+16*j.val,by omega⟩) (word 1609399016 0 0 0 0 0 0 0) = (word 803584612 519473838 286008591 487442434 1155807745 467575715 758461586 610757864) := by
  rw [natural_eval_four (n := 1),SecondEncoder01Double4,SecondEncoder01Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 149707412 0 0 0 0 0 0 0)*b) SecondEncoder01N2_2Even SecondEncoder01N2_2Odd) SecondEncoder01N2_2Join
theorem SecondEncoder01N2_6Even : (word 1734560868 546381972 1639882131 1252371562 893595628 1094481224 76206554 443509071) + (word 1609399016 0 0 0 0 0 0 0) * (word 1400394723 422684986 1748176610 103254916 107062810 1179612014 1103261431 804441243) = (word 153004881 1674296033 409798151 1623836855 2009361329 969336643 1519675187 1483267387) := by
  exact scalar_horner_cells 1609399016 1734560868 546381972 1639882131 1252371562 893595628 1094481224 76206554 443509071 1400394723 422684986 1748176610 103254916 107062810 1179612014 1103261431 804441243 153004881 1674296033 409798151 1623836855 2009361329 969336643 1519675187 1483267387
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2253793890942353436) 153004881 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (680268801092755748) 1674296033 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2813513717568097891) 409798151 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (166178361459934218) 1623836855 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (172306781957790588) 2009361329 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1898466415687859448) 969336643 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1775587861518358450) 1519675187 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1294666945357525959) 1483267387 2147483647).mpr (by norm_num))
theorem SecondEncoder01N2_6Odd : (word 654256867 1416688936 190582695 1719892130 2022121743 182689139 1423723770 1484067363) + (word 1609399016 0 0 0 0 0 0 0) * (word 2026615258 1349724939 646327374 191484995 1347318141 1997866085 2125028805 1540710641) = (word 431196056 1238167952 2032562340 354974669 1369162477 1606894464 509008978 888636866) := by
  exact scalar_horner_cells 1609399016 654256867 1416688936 190582695 1719892130 2022121743 182689139 1423723770 1484067363 2026615258 1349724939 646327374 191484995 1347318141 1997866085 2125028805 1540710641 431196056 1238167952 2032562340 354974669 1369162477 1606894464 509008978 888636866
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3261632602690042995) 431196056 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2172245990113948960) 1238167952 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1040198639920046679) 2032562340 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (308175764251657050) 354974669 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2168372492386470999) 1369162477 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3215363711481461499) 1606894464 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3420019269162379650) 509008978 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2479618191050196619) 888636866 2147483647).mpr (by norm_num))
theorem SecondEncoder01N2_6Join : (word 153004881 1674296033 409798151 1623836855 2009361329 969336643 1519675187 1483267387) + (word 149707412 0 0 0 0 0 0 0) * (word 431196056 1238167952 2032562340 354974669 1369162477 1606894464 509008978 888636866) = (word 1149185244 1360598865 635562108 1647117973 142924756 1734491302 469110271 1594993561) := by
  exact scalar_horner_cells 149707412 153004881 1674296033 409798151 1623836855 2009361329 969336643 1519675187 1483267387 431196056 1238167952 2032562340 354974669 1369162477 1606894464 509008978 888636866 1149185244 1360598865 635562108 1647117973 142924756 1734491302 469110271 1594993561
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (64553245761371953) 1149185244 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (185362921389556257) 1360598865 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (304289648059862231) 635562108 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (53142340645383483) 1647117973 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (204973773048540853) 142924756 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (240564012531903811) 1734491302 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (76202418300820123) 469110271 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (133035526899918179) 1594993561 2147483647).mpr (by norm_num))
theorem SecondEncoder01N2_6 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨6+16*j.val,by omega⟩) (word 1609399016 0 0 0 0 0 0 0) = (word 1149185244 1360598865 635562108 1647117973 142924756 1734491302 469110271 1594993561) := by
  rw [natural_eval_four (n := 1),SecondEncoder01Double4,SecondEncoder01Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 149707412 0 0 0 0 0 0 0)*b) SecondEncoder01N2_6Even SecondEncoder01N2_6Odd) SecondEncoder01N2_6Join
theorem SecondEncoder01N2_10Even : (word 81466254 1563301421 217830750 1781109876 1736384049 144298571 839653157 1077327547) + (word 1609399016 0 0 0 0 0 0 0) * (word 1077550674 1865434086 1617690904 189370635 1377716938 1338708756 227398819 1443889058) = (word 470150567 713643812 450711678 412667680 857997236 1896572723 1945756237 1711481224) := by
  exact scalar_horner_cells 1609399016 81466254 1563301421 217830750 1781109876 1736384049 144298571 839653157 1077327547 1077550674 1865434086 1617690904 189370635 1377716938 1338708756 227398819 1443889058 470150567 713643812 450711678 412667680 857997236 1896572723 1945756237 1711481224
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1734208994507203038) 470150567 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3002227783984560797) 713643812 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2603510149307581214) 450711678 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (304772915409405036) 412667680 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2217296286080117057) 857997236 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2154516554761282667) 1896572723 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (365975436377815261) 1945756237 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2323793630235694475) 1711481224 2147483647).mpr (by norm_num))
theorem SecondEncoder01N2_10Odd : (word 1327547215 1198723222 1626757231 1539824390 917129150 1477045477 1691691957 647484010) + (word 1609399016 0 0 0 0 0 0 0) * (word 922278865 1324991809 1249854805 904317839 2113865559 1300060568 100017089 2028993762) = (word 1914258284 1496036401 2111659035 1589298889 1648389944 1646287780 1444170398 1953837412) := by
  exact scalar_horner_cells 1609399016 1327547215 1198723222 1626757231 1539824390 917129150 1477045477 1691691957 647484010 922278865 1324991809 1249854805 904317839 2113865559 1300060568 100017089 2028993762 1914258284 1496036401 2111659035 1589298889 1648389944 1646287780 1444170398 1953837412
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1484314699136144055) 1914258284 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2132440514811383166) 1496036401 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2011515094936629111) 2111659035 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1455408241777670814) 1589298889 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3402053151528019094) 1648389944 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2092316200356646565) 1646287780 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (160967406311476381) 1444170398 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3265460564680422202) 1953837412 2147483647).mpr (by norm_num))
theorem SecondEncoder01N2_10Join : (word 470150567 713643812 450711678 412667680 857997236 1896572723 1945756237 1711481224) + (word 149707412 0 0 0 0 0 0 0) * (word 1914258284 1496036401 2111659035 1589298889 1648389944 1646287780 1444170398 1953837412) = (word 64562080 1082794089 2061651214 375192872 1979150171 771702999 429443235 493827307) := by
  exact scalar_horner_cells 149707412 470150567 713643812 450711678 412667680 857997236 1896572723 1945756237 1711481224 1914258284 1496036401 2111659035 1589298889 1648389944 1646287780 1444170398 1953837412 64562080 1082794089 2061651214 375192872 1979150171 771702999 429443235 493827307
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (286578654067351575) 64562080 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (223967738565148024) 1082794089 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (316131009606979098) 2061651214 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (237929823979332948) 375192872 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (246776193341062164) 1979150171 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (246461484847598083) 771702999 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (216203014717346213) 429443235 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (292503944130778968) 493827307 2147483647).mpr (by norm_num))
theorem SecondEncoder01N2_10 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨10+16*j.val,by omega⟩) (word 1609399016 0 0 0 0 0 0 0) = (word 64562080 1082794089 2061651214 375192872 1979150171 771702999 429443235 493827307) := by
  rw [natural_eval_four (n := 1),SecondEncoder01Double4,SecondEncoder01Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 149707412 0 0 0 0 0 0 0)*b) SecondEncoder01N2_10Even SecondEncoder01N2_10Odd) SecondEncoder01N2_10Join
theorem SecondEncoder01N2_14Even : (word 957752921 125264841 891846573 610486465 2109076135 49218582 372688874 8561597) + (word 1609399016 0 0 0 0 0 0 0) * (word 1004505928 1022597149 1565631316 1432639353 1457205385 158525068 1613242693 976766208) = (word 1519627870 507375749 1437484489 2063998749 812125204 1067416035 174129094 553972490) := by
  exact scalar_horner_cells 1609399016 957752921 125264841 891846573 610486465 2109076135 49218582 372688874 8561597 1004505928 1022597149 1565631316 1432639353 1457205385 158525068 1613242693 976766208 1519627870 507375749 1437484489 2063998749 812125204 1067416035 174129094 553972490
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1616650853047119769) 1519627870 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1645766845490270225) 507375749 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2519725500281031629) 1437484489 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2305688365611563113) 2063998749 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2345224914837977295) 812125204 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (255130088499751670) 1067416035 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2596351203056078962) 174129094 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1572006574025812925) 553972490 2147483647).mpr (by norm_num))
theorem SecondEncoder01N2_14Odd : (word 1592261697 61738824 1565083106 77946543 938268265 953093326 1649156379 497586824) + (word 1609399016 0 0 0 0 0 0 0) * (word 854945702 941065007 1023041188 1402387984 1060180522 960615987 1540585618 1851075825) = (word 560528110 453893282 416294625 1061827486 1967847805 1638764769 1935821473 252776946) := by
  exact scalar_horner_cells 1609399016 1592261697 61738824 1565083106 77946543 938268265 953093326 1649156379 497586824 854945702 941065007 1023041188 1402387984 1060180522 960615987 1540585618 1851075825 560528110 453893282 416294625 1061827486 1967847805 1638764769 1935821473 252776946
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1375948773124490929) 560528110 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1514549096319571936) 453893282 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1646481482859754114) 416294625 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2257001841577770287) 1061827486 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1706253489827434617) 1967847805 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1546014425184762118) 1638764769 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2479416979322108267) 1935821473 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2979119611793975024) 252776946 2147483647).mpr (by norm_num))
theorem SecondEncoder01N2_14Join : (word 1519627870 507375749 1437484489 2063998749 812125204 1067416035 174129094 553972490) + (word 149707412 0 0 0 0 0 0 0) * (word 560528110 453893282 416294625 1061827486 1967847805 1638764769 1935821473 252776946) = (word 1496886488 420299947 1020702114 841155400 1256161068 1528925223 703066724 1935100467) := by
  exact scalar_horner_cells 149707412 1519627870 507375749 1437484489 2063998749 812125204 1067416035 174129094 553972490 560528110 453893282 416294625 1061827486 1967847805 1638764769 1935821473 252776946 1496886488 420299947 1020702114 841155400 1256161068 1528925223 703066724 1935100467
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (83915214220979190) 1496886488 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (67951189079781933) 420299947 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (62322392375744989) 1020702114 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (158963446983524981) 841155400 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (294601402908555864) 1256161068 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (245335233511183863) 1528925223 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (289806822990986970) 703066724 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (37842582952896242) 1935100467 2147483647).mpr (by norm_num))
theorem SecondEncoder01N2_14 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨14+16*j.val,by omega⟩) (word 1609399016 0 0 0 0 0 0 0) = (word 1496886488 420299947 1020702114 841155400 1256161068 1528925223 703066724 1935100467) := by
  rw [natural_eval_four (n := 1),SecondEncoder01Double4,SecondEncoder01Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 149707412 0 0 0 0 0 0 0)*b) SecondEncoder01N2_14Even SecondEncoder01N2_14Odd) SecondEncoder01N2_14Join
theorem SecondEncoder01N1_2Even : (word 803584612 519473838 286008591 487442434 1155807745 467575715 758461586 610757864) + (word 874004867 0 0 0 0 0 0 0) * (word 1149185244 1360598865 635562108 1647117973 142924756 1734491302 469110271 1594993561) = (word 132001817 1112709584 1522044084 1387323550 201925137 103633550 485842737 403523298) := by
  exact scalar_horner_cells 874004867 803584612 519473838 286008591 487442434 1155807745 467575715 758461586 610757864 1149185244 1360598865 635562108 1647117973 142924756 1734491302 469110271 1594993561 132001817 1112709584 1522044084 1387323550 201925137 103633550 485842737 403523298
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1004393497144167160) 132001817 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1189170030564149793) 1112709584 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (555484375958788227) 1522044084 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1439589125412617025) 1387323550 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (124916933514595197) 201925137 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1515953840184742549) 103633550 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (410004660772150543) 485842737 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1394032135758419251) 403523298 2147483647).mpr (by norm_num))
theorem SecondEncoder01N1_2Odd : (word 64562080 1082794089 2061651214 375192872 1979150171 771702999 429443235 493827307) + (word 874004867 0 0 0 0 0 0 0) * (word 1496886488 420299947 1020702114 841155400 1256161068 1528925223 703066724 1935100467) = (word 1212964010 654168607 1724253922 625257615 3713732 159303083 172187960 1286238607) := by
  exact scalar_horner_cells 874004867 64562080 1082794089 2061651214 375192872 1979150171 771702999 429443235 493827307 1496886488 420299947 1020702114 841155400 1256161068 1528925223 703066724 1935100467 1212964010 654168607 1724253922 625257615 3713732 159303083 172187960 1286238607
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1308286075923099176) 1212964010 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (367344200360636138) 654168607 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (892098617454840052) 1724253922 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (735173913878524672) 625257615 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1097890889147068127) 3713732 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1336288086952763340) 159303083 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (614483739031188943) 172187960 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1691287226785800196) 1286238607 2147483647).mpr (by norm_num))
theorem SecondEncoder01N1_2Join : (word 132001817 1112709584 1522044084 1387323550 201925137 103633550 485842737 403523298) + (word 1292830135 0 0 0 0 0 0 0) * (word 1212964010 654168607 1724253922 625257615 3713732 159303083 172187960 1286238607) = (word 1874865034 1361620188 1334252082 66565468 1165960589 1399150331 1417392911 312788689) := by
  exact scalar_horner_cells 1292830135 132001817 1112709584 1522044084 1387323550 201925137 103633550 485842737 403523298 1212964010 654168607 1724253922 625257615 3713732 159303083 172187960 1286238607 1874865034 1361620188 1334252082 66565468 1165960589 1399150331 1417392911 312788689
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1568156424930443167) 1874865034 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (845728889613281529) 1361620188 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2229167432275583554) 1334252082 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (808351888197551575) 66565468 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (4801224844838957) 1165960589 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (205951826404439755) 1399150331 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (222609784058017337) 1417392911 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1662888032333545243) 312788689 2147483647).mpr (by norm_num))
theorem SecondEncoder01N1_2 : naturalEval (fun j : Fin 16 => FinalMessageValues ⟨2+4*j.val,by omega⟩) (word 874004867 0 0 0 0 0 0 0) = (word 1874865034 1361620188 1334252082 66565468 1165960589 1399150331 1417392911 312788689) := by
  rw [natural_eval_four (n := 4),SecondEncoder01Double2,SecondEncoder01Twice2]
  have hl0 : laneCoefficients 4 0 (fun j : Fin 16 => FinalMessageValues ⟨2+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨2+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 2+4*(4*j.val+0) = 2+16*j.val
    omega
  rw [hl0]
  rw [SecondEncoder01N2_2]
  have hl1 : laneCoefficients 4 1 (fun j : Fin 16 => FinalMessageValues ⟨2+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨6+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 2+4*(4*j.val+1) = 6+16*j.val
    omega
  rw [hl1]
  rw [SecondEncoder01N2_6]
  have hl2 : laneCoefficients 4 2 (fun j : Fin 16 => FinalMessageValues ⟨2+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨10+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 2+4*(4*j.val+2) = 10+16*j.val
    omega
  rw [hl2]
  rw [SecondEncoder01N2_10]
  have hl3 : laneCoefficients 4 3 (fun j : Fin 16 => FinalMessageValues ⟨2+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨14+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 2+4*(4*j.val+3) = 14+16*j.val
    omega
  rw [hl3]
  rw [SecondEncoder01N2_14]
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1292830135 0 0 0 0 0 0 0)*b) SecondEncoder01N1_2Even SecondEncoder01N1_2Odd) SecondEncoder01N1_2Join
theorem SecondEncoder01N2_3Even : (word 1362666293 911857269 1552563394 149296628 952313246 2120128743 646266367 770823197) + (word 1609399016 0 0 0 0 0 0 0) * (word 756028143 1888813554 1972575303 2070576874 666077865 1433541773 1072857355 967758545) = (word 718813923 800744759 1680737631 1392812518 1992507965 1358291765 1743064615 714096914) := by
  exact scalar_horner_cells 1609399016 1362666293 911857269 1552563394 149296628 952313246 2120128743 646266367 770823197 756028143 1888813554 1972575303 2070576874 666077865 1433541773 1072857355 967758545 718813923 800744759 1680737631 1392812518 1992507965 1358291765 1743064615 714096914
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1216750950775173581) 718813923 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3039854676126920133) 800744759 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3174660753186665242) 1680737631 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3332384383717252612) 1392812518 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1071985061462694086) 1992507965 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2307140720981224111) 1358291765 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1726655572091629047) 1743064615 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1557509650819414917) 714096914 2147483647).mpr (by norm_num))
theorem SecondEncoder01N2_3Odd : (word 773225407 536336896 1832688748 694768904 178865529 179821784 1259195074 2106577592) + (word 1609399016 0 0 0 0 0 0 0) * (word 1233431217 770320347 296381319 130711738 1626102696 179322177 1006726690 1818054735) = (word 1939825426 542265265 1495574292 1917804943 2142610546 332397515 457716116 633310912) := by
  exact scalar_horner_cells 1609399016 773225407 536336896 1832688748 694768904 178865529 179821784 1259195074 2106577592 1233431217 770320347 296381319 130711738 1626102696 179322177 1006726690 1818054735 1939825426 542265265 1495574292 1917804943 2142610546 332397515 457716116 633310912
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1985082987716707879) 1939825426 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1239752809002915448) 542265265 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (476995804992070852) 1495574292 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (210367343211618712) 1917804943 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2617048079036212665) 2142610546 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (288600935390599616) 332397515 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1620224945526132114) 457716116 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2925975503649718352) 633310912 2147483647).mpr (by norm_num))
theorem SecondEncoder01N2_3Join : (word 718813923 800744759 1680737631 1392812518 1992507965 1358291765 1743064615 714096914) + (word 149707412 0 0 0 0 0 0 0) * (word 1939825426 542265265 1495574292 1917804943 2142610546 332397515 457716116 633310912) = (word 2021215020 1354859816 2093124105 1090607083 1502974899 1547593675 1701225274 1897919715) := by
  exact scalar_horner_cells 149707412 718813923 800744759 1680737631 1392812518 1992507965 1358291765 1743064615 714096914 1939825426 542265265 1495574292 1917804943 2142610546 332397515 457716116 633310912 2021215020 1354859816 2093124105 1090607083 1502974899 1547593675 1701225274 1897919715
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (290406244977071435) 2021215020 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (81181130241388939) 1354859816 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (223898558389789935) 2093124105 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (287109616130150034) 1090607083 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (320764681758074917) 1502974899 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (49762373084172945) 1547593675 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (68523496900116407) 1701225274 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (94811338340976658) 1897919715 2147483647).mpr (by norm_num))
theorem SecondEncoder01N2_3 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨3+16*j.val,by omega⟩) (word 1609399016 0 0 0 0 0 0 0) = (word 2021215020 1354859816 2093124105 1090607083 1502974899 1547593675 1701225274 1897919715) := by
  rw [natural_eval_four (n := 1),SecondEncoder01Double4,SecondEncoder01Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 149707412 0 0 0 0 0 0 0)*b) SecondEncoder01N2_3Even SecondEncoder01N2_3Odd) SecondEncoder01N2_3Join
theorem SecondEncoder01N2_7Even : (word 569767527 1427717573 1504072235 766459532 1136083084 527494939 376967863 1273957856) + (word 1609399016 0 0 0 0 0 0 0) * (word 1353093512 731853579 67160740 1619860889 236269217 1263539210 832904608 769335086) = (word 161344389 848483399 1405362816 1672337706 331158990 88278433 915264280 1498607732) := by
  exact scalar_horner_cells 1609399016 569767527 1427717573 1504072235 766459532 1136083084 527494939 376967863 1273957856 1353093512 731853579 67160740 1619860889 236269217 1263539210 832904608 769335086 161344389 848483399 1405362816 1672337706 331158990 88278433 915264280 1498607732
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2177667367338551719) 161344389 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1177844431326395837) 848483399 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (108088430373904075) 1405362816 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2607002521579944756) 1672337706 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (380251446486973556) 331158990 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2033538761778912299) 88278433 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1340475856914033591) 915264280 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1238167131656633232) 1498607732 2147483647).mpr (by norm_num))
theorem SecondEncoder01N2_7Odd : (word 588560971 1983147768 828165522 132028568 1093531756 2016444521 874627610 1900437752) + (word 1609399016 0 0 0 0 0 0 0) * (word 903084279 1434180133 2016368744 570529293 939267574 739215321 923820497 911424067) = (word 1037451541 1673086927 1992333952 1901464404 1758204459 954944757 811160400 1278520114) := by
  exact scalar_horner_cells 1609399016 588560971 1983147768 828165522 132028568 1093531756 2016444521 874627610 1900437752 903084279 1434180133 2016368744 570529293 939267574 739215321 923820497 911424067 1037451541 1673086927 1992333952 1901464404 1758204459 954944757 811160400 1278520114
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1453422950576230435) 1037451541 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2308168096800096896) 1673086927 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3245141873314921426) 1992333952 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (918209282885404256) 1901464404 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1511656310449838940) 1758204459 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1189692412245968657) 954944757 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1486795799707058562) 811160400 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1466844998488955824) 1278520114 2147483647).mpr (by norm_num))
theorem SecondEncoder01N2_7Join : (word 161344389 848483399 1405362816 1672337706 331158990 88278433 915264280 1498607732) + (word 149707412 0 0 0 0 0 0 0) * (word 1037451541 1673086927 1992333952 1901464404 1758204459 954944757 811160400 1278520114) = (word 1208516740 783734430 666223950 1119786312 118290487 1143829553 1654323573 1398636312) := by
  exact scalar_horner_cells 149707412 161344389 848483399 1405362816 1672337706 331158990 88278433 915264280 1498607732 1037451541 1673086927 1992333952 1901464404 1758204459 954944757 811160400 1278520114 1208516740 783734430 666223950 1119786312 118290487 1143829553 1654323573 1398636312
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (155314185439866281) 1208516740 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (250473514740686323) 783734430 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (298267161199015040) 666223950 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (284663316605300154) 1119786312 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (263216239654909098) 118290487 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (142962308261717317) 1143829553 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (121436725116149080) 1654323573 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (191403938955492700) 1398636312 2147483647).mpr (by norm_num))
theorem SecondEncoder01N2_7 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨7+16*j.val,by omega⟩) (word 1609399016 0 0 0 0 0 0 0) = (word 1208516740 783734430 666223950 1119786312 118290487 1143829553 1654323573 1398636312) := by
  rw [natural_eval_four (n := 1),SecondEncoder01Double4,SecondEncoder01Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 149707412 0 0 0 0 0 0 0)*b) SecondEncoder01N2_7Even SecondEncoder01N2_7Odd) SecondEncoder01N2_7Join
theorem SecondEncoder01N2_11Even : (word 1706684148 921988922 1154085551 662839737 1908473997 360723301 765506805 1449232563) + (word 1609399016 0 0 0 0 0 0 0) * (word 1339962493 1073833835 520806336 1910940601 598849932 1244099351 2020040453 2037057138) = (word 1655778127 109703427 290054833 1496197966 1385824379 1660375527 997478150 16410509) := by
  exact scalar_horner_cells 1609399016 1706684148 921988922 1154085551 662839737 1908473997 360723301 765506805 1449232563 1339962493 1073833835 520806336 1910940601 598849932 1244099351 2020040453 2037057138 1655778127 109703427 290054833 1496197966 1385824379 1660375527 997478150 16410509
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2156534319417791036) 1655778127 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1728227118318495282) 109703427 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (838185205839050927) 290054833 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3075465923546688353) 1496197966 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (963788493200940909) 1385824379 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2002252271666361917) 1660375527 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3251051118103901053) 997478150 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3278437754882208771) 16410509 2147483647).mpr (by norm_num))
theorem SecondEncoder01N2_11Odd : (word 181495091 1917637105 1800899294 432504816 181186600 268396836 1557560603 1348734091) + (word 1609399016 0 0 0 0 0 0 0) * (word 1392561343 462937713 362938346 1686835687 79801046 1812202781 437866733 131412183) = (word 1361416047 1178282786 200628632 361533596 996675082 769671265 105970659 147359717) := by
  exact scalar_horner_cells 1609399016 181495091 1917637105 1800899294 432504816 181186600 268396836 1557560603 1348734091 1392561343 462937713 362938346 1686835687 79801046 1812202781 437866733 131412183 1361416047 1178282786 200628632 361533596 996675082 769671265 105970659 147359717
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2241186855325333579) 1361416047 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (745051501689127513) 1178282786 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (584112618721966830) 200628632 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2714791695243988808) 361533596 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (128431725089357336) 996675082 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2916557372802260332) 769671265 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (704702290786895331) 105970659 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (211494639359346019) 147359717 2147483647).mpr (by norm_num))
theorem SecondEncoder01N2_11Join : (word 1655778127 109703427 290054833 1496197966 1385824379 1660375527 997478150 16410509) + (word 149707412 0 0 0 0 0 0 0) * (word 1361416047 1178282786 200628632 361533596 996675082 769671265 105970659 147359717) = (word 953240863 1176909351 362187006 1788424434 84792584 601710063 680031689 73939553) := by
  exact scalar_horner_cells 149707412 1655778127 109703427 290054833 1496197966 1385824379 1660375527 997478150 16410509 1361416047 1178282786 200628632 361533596 996675082 769671265 105970659 147359717 953240863 1176909351 362187006 1788424434 84792584 601710063 680031689 73939553
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (203814074707418491) 953240863 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (176397666605913259) 1176909351 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (30035593559875217) 362187006 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (54124260504411518) 1788424434 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (149209648516932163) 84792584 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (115225494834291707) 601710063 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (15864594104302658) 680031689 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (22060841881532913) 73939553 2147483647).mpr (by norm_num))
theorem SecondEncoder01N2_11 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨11+16*j.val,by omega⟩) (word 1609399016 0 0 0 0 0 0 0) = (word 953240863 1176909351 362187006 1788424434 84792584 601710063 680031689 73939553) := by
  rw [natural_eval_four (n := 1),SecondEncoder01Double4,SecondEncoder01Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 149707412 0 0 0 0 0 0 0)*b) SecondEncoder01N2_11Even SecondEncoder01N2_11Odd) SecondEncoder01N2_11Join
theorem SecondEncoder01N2_15Even : (word 1739234899 1697759587 959978287 1273913376 1086921205 2138272825 1925879882 1533915518) + (word 1609399016 0 0 0 0 0 0 0) * (word 1773492390 1851153202 1624910221 909678176 2081799927 1049870639 1464528567 94345376) = (word 455657430 1491404858 165253311 1717763986 1646869234 399749085 1850521054 857941164) := by
  exact scalar_horner_cells 1609399016 1739234899 1697759587 959978287 1273913376 1086921205 2138272825 1925879882 1533915518 1773492390 1851153202 1624910221 909678176 2081799927 1049870639 1464528567 94345376 455657430 1491404858 165253311 1717763986 1646869234 399749085 1850521054 857941164
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2854256909088723139) 455657430 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2979244143461808819) 1491404858 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2615128911725720823) 165253311 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1464035162604988192) 1717763986 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3350446755109593037) 1646869234 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1689660775472164049) 399749085 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2357010836559569954) 1850521054 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (151839356832465534) 857941164 2147483647).mpr (by norm_num))
theorem SecondEncoder01N2_15Odd : (word 1640131817 189315871 550290793 1859592344 626169717 439822314 1890981756 859698715) + (word 1609399016 0 0 0 0 0 0 0) * (word 32228253 2052381846 1573135816 1915509097 317914350 219372887 1175271043 1147703641) = (word 1466831040 366743902 217964011 476704732 647674616 1788270193 24162917 1357881328) := by
  exact scalar_horner_cells 1609399016 1640131817 189315871 550290793 1859592344 626169717 439822314 1890981756 859698715 32228253 2052381846 1573135816 1915509097 317914350 219372887 1175271043 1147703641 1466831040 366743902 217964011 476704732 647674616 1788270193 24162917 1357881328
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (51868120305730865) 1466831040 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3303101323597979407) 366743902 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2531803234855047849) 217964011 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3082818457710440896) 476704732 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (511651042688449317) 647674616 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (353058508914701506) 1788270193 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1891480062028475444) 24162917 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1847113111344715971) 1357881328 2147483647).mpr (by norm_num))
theorem SecondEncoder01N2_15Join : (word 455657430 1491404858 165253311 1717763986 1646869234 399749085 1850521054 857941164) + (word 149707412 0 0 0 0 0 0 0) * (word 1466831040 366743902 217964011 476704732 647674616 1788270193 24162917 1357881328) = (word 1338394799 1315454176 976115132 314579246 950630044 2114298400 2137067062 852125824) := by
  exact scalar_horner_cells 149707412 455657430 1491404858 165253311 1717763986 1646869234 399749085 1850521054 857941164 1466831040 366743902 217964011 476704732 647674616 1788270193 24162917 1357881328 1338394799 1315454176 976115132 314579246 950630044 2114298400 2137067062 852125824
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (219595479295325910) 1338394799 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (54904281926606482) 1315454176 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (32630828161202843) 976115132 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (71366233433637570) 314579246 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (96961692226323026) 950630044 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (267717302950519601) 2114298400 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3617369620961858) 2137067062 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (203284900275944300) 852125824 2147483647).mpr (by norm_num))
theorem SecondEncoder01N2_15 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨15+16*j.val,by omega⟩) (word 1609399016 0 0 0 0 0 0 0) = (word 1338394799 1315454176 976115132 314579246 950630044 2114298400 2137067062 852125824) := by
  rw [natural_eval_four (n := 1),SecondEncoder01Double4,SecondEncoder01Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 149707412 0 0 0 0 0 0 0)*b) SecondEncoder01N2_15Even SecondEncoder01N2_15Odd) SecondEncoder01N2_15Join
theorem SecondEncoder01N1_3Even : (word 2021215020 1354859816 2093124105 1090607083 1502974899 1547593675 1701225274 1897919715) + (word 874004867 0 0 0 0 0 0 0) * (word 1208516740 783734430 666223950 1119786312 118290487 1143829553 1654323573 1398636312) = (word 1998957924 1856149347 1566092675 106501710 876947897 1045999741 52732920 1131077120) := by
  exact scalar_horner_cells 874004867 2021215020 1354859816 2093124105 1090607083 1502974899 1547593675 1701225274 1897919715 1208516740 783734430 666223950 1119786312 118290487 1143829553 1654323573 1398636312 1998957924 1856149347 1566092675 106501710 876947897 1045999741 52732920 1131077120
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1056249514632188600) 1998957924 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (684987707610330626) 1856149347 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (582282976905088755) 1566092675 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (978698687778587587) 106501710 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (103386462860775128) 876947897 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (999712597888028126) 1045999741 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1445886856096055065) 52732920 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1222414945748850219) 1131077120 2147483647).mpr (by norm_num))
theorem SecondEncoder01N1_3Odd : (word 953240863 1176909351 362187006 1788424434 84792584 601710063 680031689 73939553) + (word 874004867 0 0 0 0 0 0 0) * (word 1338394799 1315454176 976115132 314579246 950630044 2114298400 2137067062 852125824) = (word 1620875573 836464943 1885273469 87841109 1888663505 1966317498 2092302997 1194331719) := by
  exact scalar_horner_cells 874004867 953240863 1176909351 362187006 1788424434 84792584 601710063 680031689 73939553 1338394799 1315454176 976115132 314579246 950630044 2114298400 2137067062 852125824 1620875573 836464943 1885273469 87841109 1888663505 1966317498 2092302997 1194331719
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1169763569246727596) 1620875573 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1149713353316383943) 836464943 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (853129376482534450) 1885273469 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (274943793849614716) 87841109 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (830855285257216732) 1888663505 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1847907092492022863) 1966317498 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1867807013973422443) 2092302997 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (744762117546324961) 1194331719 2147483647).mpr (by norm_num))
theorem SecondEncoder01N1_3Join : (word 1998957924 1856149347 1566092675 106501710 876947897 1045999741 52732920 1131077120) + (word 1292830135 0 0 0 0 0 0 0) * (word 1620875573 836464943 1885273469 87841109 1888663505 1966317498 2092302997 1194331719) = (word 995739164 1048266500 1126999938 1113425436 1891769836 483610578 2048689646 1930475815) := by
  exact scalar_horner_cells 1292830135 1998957924 1856149347 1566092675 106501710 876947897 1045999741 52732920 1131077120 1620875573 836464943 1885273469 87841109 1888663505 1966317498 2092302997 1194331719 995739164 1048266500 1126999938 1113425436 1891769836 483610578 2048689646 1930475815
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2095516787858750279) 995739164 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1081407087037606652) 1048266500 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2437338355005280990) 1126999938 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (113563632913521425) 1113425436 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2441721095015671072) 1891769836 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2542114517438201971) 483610578 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2704992366125147515) 2048689646 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1544068038640629185) 1930475815 2147483647).mpr (by norm_num))
theorem SecondEncoder01N1_3 : naturalEval (fun j : Fin 16 => FinalMessageValues ⟨3+4*j.val,by omega⟩) (word 874004867 0 0 0 0 0 0 0) = (word 995739164 1048266500 1126999938 1113425436 1891769836 483610578 2048689646 1930475815) := by
  rw [natural_eval_four (n := 4),SecondEncoder01Double2,SecondEncoder01Twice2]
  have hl0 : laneCoefficients 4 0 (fun j : Fin 16 => FinalMessageValues ⟨3+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨3+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 3+4*(4*j.val+0) = 3+16*j.val
    omega
  rw [hl0]
  rw [SecondEncoder01N2_3]
  have hl1 : laneCoefficients 4 1 (fun j : Fin 16 => FinalMessageValues ⟨3+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨7+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 3+4*(4*j.val+1) = 7+16*j.val
    omega
  rw [hl1]
  rw [SecondEncoder01N2_7]
  have hl2 : laneCoefficients 4 2 (fun j : Fin 16 => FinalMessageValues ⟨3+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨11+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 3+4*(4*j.val+2) = 11+16*j.val
    omega
  rw [hl2]
  rw [SecondEncoder01N2_11]
  have hl3 : laneCoefficients 4 3 (fun j : Fin 16 => FinalMessageValues ⟨3+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨15+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 3+4*(4*j.val+3) = 15+16*j.val
    omega
  rw [hl3]
  rw [SecondEncoder01N2_15]
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1292830135 0 0 0 0 0 0 0)*b) SecondEncoder01N1_3Even SecondEncoder01N1_3Odd) SecondEncoder01N1_3Join
theorem SecondEncoder01N0_0Even : (word 1601820494 1410619946 1376713240 606484875 725550978 203678190 287940270 940267418) + (word 1528133027 0 0 0 0 0 0 0) * (word 2035984589 256703404 1199706025 1636519164 1532959772 204474639 1928130954 1949251821) = (word 562351935 354254924 1506190308 337431867 1408739558 1589949184 948253635 71234689) := by
  exact scalar_horner_cells 1528133027 1601820494 1410619946 1376713240 606484875 725550978 203678190 287940270 940267418 2035984589 256703404 1199706025 1636519164 1532959772 204474639 1928130954 1949251821 562351935 354254924 1506190308 337431867 1408739558 1589949184 948253635 71234689
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3111255294515741397) 562351935 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (392276951206343854) 354254924 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1833310400870100915) 1506190308 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2500818984433314303) 337431867 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2342566457381140822) 1408739558 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (312464449243480443) 1589949184 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2946440591476358028) 948253635 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2978716086550259585) 71234689 2147483647).mpr (by norm_num))
theorem SecondEncoder01N0_0Odd : (word 1874865034 1361620188 1334252082 66565468 1165960589 1399150331 1417392911 312788689) + (word 1528133027 0 0 0 0 0 0 0) * (word 995739164 1048266500 1126999938 1113425436 1891769836 483610578 2048689646 1930475815) = (word 536600957 1558566539 553330207 659849950 1901983633 136917914 189104057 1509796806) := by
  exact scalar_horner_cells 1528133027 1874865034 1361620188 1334252082 66565468 1165960589 1399150331 1417392911 312788689 995739164 1048266500 1126999938 1113425436 1891769836 483610578 2048689646 1930475815 536600957 1558566539 553330207 659849950 1901983633 136917914 189104057 1509796806
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1521621904660634462) 536600957 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1601890661109315688) 1558566539 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1722205828019004408) 553330207 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1701462181920040240) 659849950 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2890875967039934161) 1901983633 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (739021297847509937) 136917914 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3130670311542931353) 189104057 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2950023851039030694) 1509796806 2147483647).mpr (by norm_num))
theorem SecondEncoder01N0_0Join : (word 562351935 354254924 1506190308 337431867 1408739558 1589949184 948253635 71234689) + (word 1262082379 0 0 0 0 0 0 0) * (word 536600957 1558566539 553330207 659849950 1901983633 136917914 189104057 1509796806) = (word 1762909811 1406850504 200549924 22584666 239232189 1336553358 418791650 1579445220) := by
  exact scalar_horner_cells 1262082379 562351935 354254924 1506190308 337431867 1408739558 1589949184 948253635 71234689 536600957 1558566539 553330207 659849950 1901983633 136917914 189104057 1509796806 1762909811 1406850504 200549924 22584666 239232189 1336553358 418791650 1579445220
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (677234612946588638) 1762909811 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1967039365725171205) 1406850504 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (698348305529312761) 200549924 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (832784995016462917) 22584666 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2400460029764442465) 239232189 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (172801688218786590) 1336553358 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (238664899085365238) 418791650 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1905487944794316163) 1579445220 2147483647).mpr (by norm_num))
theorem SecondEncoder01N0_0 : naturalEval (fun j : Fin 64 => FinalMessageValues ⟨0+1*j.val,by omega⟩) (word 1528133027 0 0 0 0 0 0 0) = (word 1762909811 1406850504 200549924 22584666 239232189 1336553358 418791650 1579445220) := by
  rw [natural_eval_four (n := 16),SecondEncoder01Double0,SecondEncoder01Twice0]
  have hl0 : laneCoefficients 16 0 (fun j : Fin 64 => FinalMessageValues ⟨0+1*j.val,by omega⟩) = (fun j : Fin 16 => FinalMessageValues ⟨0+4*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 0+1*(4*j.val+0) = 0+4*j.val
    omega
  rw [hl0]
  rw [SecondEncoder01N1_0]
  have hl1 : laneCoefficients 16 1 (fun j : Fin 64 => FinalMessageValues ⟨0+1*j.val,by omega⟩) = (fun j : Fin 16 => FinalMessageValues ⟨1+4*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 0+1*(4*j.val+1) = 1+4*j.val
    omega
  rw [hl1]
  rw [SecondEncoder01N1_1]
  have hl2 : laneCoefficients 16 2 (fun j : Fin 64 => FinalMessageValues ⟨0+1*j.val,by omega⟩) = (fun j : Fin 16 => FinalMessageValues ⟨2+4*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 0+1*(4*j.val+2) = 2+4*j.val
    omega
  rw [hl2]
  rw [SecondEncoder01N1_2]
  have hl3 : laneCoefficients 16 3 (fun j : Fin 64 => FinalMessageValues ⟨0+1*j.val,by omega⟩) = (fun j : Fin 16 => FinalMessageValues ⟨3+4*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 0+1*(4*j.val+3) = 3+4*j.val
    omega
  rw [hl3]
  rw [SecondEncoder01N1_3]
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1262082379 0 0 0 0 0 0 0)*b) SecondEncoder01N0_0Even SecondEncoder01N0_0Odd) SecondEncoder01N0_0Join
theorem SecondEncoder01Actual : ConcreteProjection.secondEncoder FinalMessageValues
    (parentIndex (pinnedQueries ⟨1,by omega⟩)) = Second01Value := by
  unfold ConcreteProjection.secondEncoder
  change naturalEval FinalMessageValues (algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (AspisV5FriReleasedLineGeometry.storedLine16X ⟨35903,by omega⟩)) = _
  rw [SecondEncoder01X]
  rw [show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (1528133027:ZMod AspisCircleGroupOrder.P) = (word 1528133027 0 0 0 0 0 0 0) from embedded_scalar_word 1528133027,Second01Value]
  simpa only [Nat.one_mul,Nat.zero_add] using SecondEncoder01N0_0
#print axioms SecondEncoder01X
#print axioms SecondEncoder01Actual
end AspisRefine.PinnedArithmetic
