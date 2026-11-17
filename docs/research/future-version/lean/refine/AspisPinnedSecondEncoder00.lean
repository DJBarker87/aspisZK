import AspisPinnedSecondGeometry21
import AspisPinnedNaturalEvalCells
import AspisPinnedScalarHornerCells
import R1NaturalEmbedding
import AspisPinnedFinalCoordinates
import AspisPinnedSecondValue00
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AspisR1 AspisCircleTensorBinding AspisCircleGroupOrder
open AspisRefine.Pinned
attribute [local irreducible] naturalEval FinalMessageValues word
theorem CirclePower1516904448 : (g^(1516904448:Nat)).val = (1403778369,268194052) := by
  exact circle_power_even 758452224 1330212365 1314242217 1403778369 268194052 CirclePower758452224 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (42232331053818136) 1403778369 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3496442495316826410) 268194052 2147483647).mpr (by norm_num))
theorem SecondEncoder00X : AspisV5FriReleasedLineGeometry.storedLine16X ⟨11053,by omega⟩ = (1403778369:ZMod AspisCircleGroupOrder.P) := by
  unfold AspisV5FriReleasedLineGeometry.storedLine16X AspisV5FriReleasedLineGeometry.storedLine16Point AspisV5FriReleasedLineGeometry.line16Point
  change AspisCircleGroupOrder.X (g^(1516904448:Int)) = _
  exact circle_nat_coordinate 1516904448 1403778369 268194052 CirclePower1516904448
theorem SecondEncoder00Double0 : doubledFactor ((word 1403778369 0 0 0 0 0 0 0)) 1 = (word 1492829992 0 0 0 0 0 0 0) := by
  have h : doubledFactor (1403778369 : ZMod AspisCircleGroupOrder.P) 1 = 1492829992 := doubled_cell _ _ (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3941187418544600321) 1492829992 2147483647).mpr (by norm_num))
  have hm := congrArg (algebraMap (ZMod AspisCircleGroupOrder.P) WideExact) h
  rw [NaturalEmbedding.map_doubledFactor] at hm
  rw [show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (1403778369:ZMod AspisCircleGroupOrder.P) = (word 1403778369 0 0 0 0 0 0 0) from embedded_scalar_word 1403778369,show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (1492829992:ZMod AspisCircleGroupOrder.P) = (word 1492829992 0 0 0 0 0 0 0) from embedded_scalar_word 1492829992] at hm
  exact hm
theorem SecondEncoder00Double1 : doubledFactor ((word 1492829992 0 0 0 0 0 0 0)) 1 = (word 634644180 0 0 0 0 0 0 0) := by
  have h : doubledFactor (1492829992 : ZMod AspisCircleGroupOrder.P) 1 = 634644180 := doubled_cell _ _ (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (4457082770029440127) 634644180 2147483647).mpr (by norm_num))
  have hm := congrArg (algebraMap (ZMod AspisCircleGroupOrder.P) WideExact) h
  rw [NaturalEmbedding.map_doubledFactor] at hm
  rw [show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (1492829992:ZMod AspisCircleGroupOrder.P) = (word 1492829992 0 0 0 0 0 0 0) from embedded_scalar_word 1492829992,show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (634644180:ZMod AspisCircleGroupOrder.P) = (word 634644180 0 0 0 0 0 0 0) from embedded_scalar_word 634644180] at hm
  exact hm
theorem SecondEncoder00Double2 : doubledFactor ((word 634644180 0 0 0 0 0 0 0)) 1 = (word 1234108317 0 0 0 0 0 0 0) := by
  have h : doubledFactor (634644180 : ZMod AspisCircleGroupOrder.P) 1 = 1234108317 := doubled_cell _ _ (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (805546470415744799) 1234108317 2147483647).mpr (by norm_num))
  have hm := congrArg (algebraMap (ZMod AspisCircleGroupOrder.P) WideExact) h
  rw [NaturalEmbedding.map_doubledFactor] at hm
  rw [show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (634644180:ZMod AspisCircleGroupOrder.P) = (word 634644180 0 0 0 0 0 0 0) from embedded_scalar_word 634644180,show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (1234108317:ZMod AspisCircleGroupOrder.P) = (word 1234108317 0 0 0 0 0 0 0) from embedded_scalar_word 1234108317] at hm
  exact hm
theorem SecondEncoder00Double3 : doubledFactor ((word 1234108317 0 0 0 0 0 0 0)) 1 = (word 190300978 0 0 0 0 0 0 0) := by
  have h : doubledFactor (1234108317 : ZMod AspisCircleGroupOrder.P) 1 = 190300978 := doubled_cell _ _ (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3046046676177144977) 190300978 2147483647).mpr (by norm_num))
  have hm := congrArg (algebraMap (ZMod AspisCircleGroupOrder.P) WideExact) h
  rw [NaturalEmbedding.map_doubledFactor] at hm
  rw [show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (1234108317:ZMod AspisCircleGroupOrder.P) = (word 1234108317 0 0 0 0 0 0 0) from embedded_scalar_word 1234108317,show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (190300978:ZMod AspisCircleGroupOrder.P) = (word 190300978 0 0 0 0 0 0 0) from embedded_scalar_word 190300978] at hm
  exact hm
theorem SecondEncoder00Double4 : doubledFactor ((word 190300978 0 0 0 0 0 0 0)) 1 = (word 463802105 0 0 0 0 0 0 0) := by
  have h : doubledFactor (190300978 : ZMod AspisCircleGroupOrder.P) 1 = 463802105 := doubled_cell _ _ (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (72428924455512967) 463802105 2147483647).mpr (by norm_num))
  have hm := congrArg (algebraMap (ZMod AspisCircleGroupOrder.P) WideExact) h
  rw [NaturalEmbedding.map_doubledFactor] at hm
  rw [show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (190300978:ZMod AspisCircleGroupOrder.P) = (word 190300978 0 0 0 0 0 0 0) from embedded_scalar_word 190300978,show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (463802105:ZMod AspisCircleGroupOrder.P) = (word 463802105 0 0 0 0 0 0 0) from embedded_scalar_word 463802105] at hm
  exact hm
theorem SecondEncoder00Double5 : doubledFactor ((word 463802105 0 0 0 0 0 0 0)) 1 = (word 866470580 0 0 0 0 0 0 0) := by
  have h : doubledFactor (463802105 : ZMod AspisCircleGroupOrder.P) 1 = 866470580 := doubled_cell _ _ (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (430224785204862049) 866470580 2147483647).mpr (by norm_num))
  have hm := congrArg (algebraMap (ZMod AspisCircleGroupOrder.P) WideExact) h
  rw [NaturalEmbedding.map_doubledFactor] at hm
  rw [show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (463802105:ZMod AspisCircleGroupOrder.P) = (word 463802105 0 0 0 0 0 0 0) from embedded_scalar_word 463802105,show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (866470580:ZMod AspisCircleGroupOrder.P) = (word 866470580 0 0 0 0 0 0 0) from embedded_scalar_word 866470580] at hm
  exact hm
theorem SecondEncoder00Twice0 : doubledFactor (word 1403778369 0 0 0 0 0 0 0) 2 = (word 634644180 0 0 0 0 0 0 0) := by
  rw [show (2:Nat) = 1+1 from rfl,AspisV5FriNaturalBasisRadix4.doubledFactor_add,SecondEncoder00Double0,SecondEncoder00Double1]
theorem SecondEncoder00Twice2 : doubledFactor (word 634644180 0 0 0 0 0 0 0) 2 = (word 190300978 0 0 0 0 0 0 0) := by
  rw [show (2:Nat) = 1+1 from rfl,AspisV5FriNaturalBasisRadix4.doubledFactor_add,SecondEncoder00Double2,SecondEncoder00Double3]
theorem SecondEncoder00Twice4 : doubledFactor (word 190300978 0 0 0 0 0 0 0) 2 = (word 866470580 0 0 0 0 0 0 0) := by
  rw [show (2:Nat) = 1+1 from rfl,AspisV5FriNaturalBasisRadix4.doubledFactor_add,SecondEncoder00Double4,SecondEncoder00Double5]
theorem SecondEncoder00N2_0Even : (word 1213667367 813612957 1407149891 1066313972 1402109752 1212378485 230946242 1892204200) + (word 190300978 0 0 0 0 0 0 0) * (word 751593879 808070751 1584866399 35810466 1361495387 1063123509 215986458 1841095909) = (word 536544505 362533190 25223419 1145418389 932664591 315961554 1146447802 1821662154) := by
  exact scalar_horner_cells 190300978 1213667367 813612957 1407149891 1066313972 1402109752 1212378485 230946242 1892204200 751593879 808070751 1584866399 35810466 1361495387 1063123509 215986458 1841095909 536544505 362533190 25223419 1145418389 932664591 315961554 1146447802 1821662154
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (143029051446181029) 536544505 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (153776655022107435) 362533190 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (301601627136188113) 25223419 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (6814767768749720) 1145418389 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (259093905090698238) 932664591 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (202313444709870287) 315961554 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (41102434423102166) 1146447802 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (350362353966703202) 1821662154 2147483647).mpr (by norm_num))
theorem SecondEncoder00N2_0Odd : (word 965491571 1577915901 90082722 1860944331 981936563 583530391 400888017 390354927) + (word 190300978 0 0 0 0 0 0 0) * (word 1302875526 934732730 698845500 1146617063 597313715 1779758593 1722077052 1102277409) = (word 954476314 1986144552 11863178 860784556 486957329 16797682 241014122 1878187705) := by
  exact scalar_horner_cells 190300978 965491571 1577915901 90082722 1860944331 981936563 583530391 400888017 390354927 1302875526 934732730 698845500 1146617063 597313715 1779758593 1722077052 1102277409 954476314 1986144552 11863178 860784556 486957329 16797682 241014122 1878187705
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (247938487775555999) 954476314 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (177880554265525841) 1986144552 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (132990982210981722) 11863178 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (218202350341331945) 860784556 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (113669385119249833) 486957329 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (338689801435334345) 16797682 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (327712947587844873) 241014122 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (209764469350360929) 1878187705 2147483647).mpr (by norm_num))
theorem SecondEncoder00N2_0Join : (word 536544505 362533190 25223419 1145418389 932664591 315961554 1146447802 1821662154) + (word 463802105 0 0 0 0 0 0 0) * (word 954476314 1986144552 11863178 860784556 486957329 16797682 241014122 1878187705) = (word 1846801988 1907320382 317386647 402901691 760509104 498305686 1509149609 1080537826) := by
  exact scalar_horner_cells 463802105 536544505 362533190 25223419 1145418389 932664591 315961554 1146447802 1821662154 954476314 1986144552 11863178 860784556 486957329 16797682 241014122 1878187705 1846801988 1907320382 317386647 402901691 760509104 498305686 1509149609 1080537826
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (442688124142385475) 1846801988 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (921178024414415150) 1907320382 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (5502166953613109) 317386647 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (399233690169708769) 402901691 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (225851835168042136) 760509104 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (7790800586682164) 498305686 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (111782858264774612) 1509149609 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (871107412985781179) 1080537826 2147483647).mpr (by norm_num))
theorem SecondEncoder00N2_0 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨0+16*j.val,by omega⟩) (word 190300978 0 0 0 0 0 0 0) = (word 1846801988 1907320382 317386647 402901691 760509104 498305686 1509149609 1080537826) := by
  rw [natural_eval_four (n := 1),SecondEncoder00Double4,SecondEncoder00Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 463802105 0 0 0 0 0 0 0)*b) SecondEncoder00N2_0Even SecondEncoder00N2_0Odd) SecondEncoder00N2_0Join
theorem SecondEncoder00N2_4Even : (word 826798254 1904578664 1291927052 1994897758 289426841 727445281 869799204 1927009626) + (word 190300978 0 0 0 0 0 0 0) * (word 1427230089 1648723266 2446663 1517011596 2000549500 628428508 932028528 208088860) = (word 577391598 1069430749 1281706455 1589354128 818936564 715139087 1236467144 797096939) := by
  exact scalar_horner_cells 190300978 826798254 1904578664 1291927052 1994897758 289426841 727445281 869799204 1927009626 1427230089 1648723266 2446663 1517011596 2000549500 628428508 932028528 208088860 577391598 1069430749 1281706455 1589354128 818936564 715139087 1236467144 797096939
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (271603282594525296) 577391598 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (313753651875732812) 1069430749 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (465603653663466) 1281706455 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (288688792351038646) 1589354128 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (380706526676837841) 818936564 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (119590560402926105) 715139087 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (177365941272099588) 1236467144 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (39599515495914706) 797096939 2147483647).mpr (by norm_num))
theorem SecondEncoder00N2_4Odd : (word 97059888 1029978200 684868367 976842103 2067396965 1332387641 1084141282 1404862811) + (word 190300978 0 0 0 0 0 0 0) * (word 1258828241 1939959230 1850357758 1336006516 73321534 1793716322 799233515 500617635) = (word 1526863943 1230276848 923773981 1248682003 516308008 1409130769 1225599700 191530937) := by
  exact scalar_horner_cells 190300978 97059888 1029978200 684868367 976842103 2067396965 1332387641 1084141282 1404862811 1258828241 1939959230 1850357758 1336006516 73321534 1793716322 799233515 500617635 1526863943 1230276848 923773981 1248682003 516308008 1409130769 1225599700 191530937
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (239556245493379586) 1526863943 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (369176139779105140) 1230276848 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (352124891682155691) 923773981 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (254243347586014751) 1248682003 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (13953161696057217) 516308008 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (341345971663550557) 1409130769 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (152094920639018952) 1225599700 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (95268026949409841) 191530937 2147483647).mpr (by norm_num))
theorem SecondEncoder00N2_4Join : (word 577391598 1069430749 1281706455 1589354128 818936564 715139087 1236467144 797096939) + (word 463802105 0 0 0 0 0 0 0) * (word 1526863943 1230276848 923773981 1248682003 516308008 1409130769 1225599700 191530937) = (word 2066913140 1425731004 1067620095 1001465602 2069376431 1748602454 373569674 490802726) := by
  exact scalar_horner_cells 463802105 577391598 1069430749 1281706455 1589354128 818936564 715139087 1236467144 797096939 1526863943 1230276848 923773981 1248682003 516308008 1409130769 1225599700 191530937 2066913140 1425731004 1067620095 1001465602 2069376431 1748602454 373569674 490802726
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (708162711389391613) 2066913140 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (570604992904595789) 1425731004 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (428448318213736460) 1067620095 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (579141343056370443) 1001465602 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (239464741757693404) 2069376431 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (653557817597607832) 1748602454 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (568435721983835644) 373569674 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (88832452550319324) 490802726 2147483647).mpr (by norm_num))
theorem SecondEncoder00N2_4 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨4+16*j.val,by omega⟩) (word 190300978 0 0 0 0 0 0 0) = (word 2066913140 1425731004 1067620095 1001465602 2069376431 1748602454 373569674 490802726) := by
  rw [natural_eval_four (n := 1),SecondEncoder00Double4,SecondEncoder00Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 463802105 0 0 0 0 0 0 0)*b) SecondEncoder00N2_4Even SecondEncoder00N2_4Odd) SecondEncoder00N2_4Join
theorem SecondEncoder00N2_8Even : (word 40985726 2077261552 815186184 1221210842 1266598038 1679999064 600855812 1700107522) + (word 190300978 0 0 0 0 0 0 0) * (word 2032020984 1186504707 368739285 347985122 1258351098 1129109443 119468654 1066674864) = (word 2036197911 1980457884 1145395392 2141877745 1820418693 1270492373 948503354 1144802999) := by
  exact scalar_horner_cells 190300978 40985726 2077261552 815186184 1221210842 1266598038 1679999064 600855812 1700107522 2032020984 1186504707 368739285 347985122 1258351098 1129109443 119468654 1066674864 2036197911 1980457884 1145395392 2141877745 1820418693 1270492373 948503354 1144802999
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (386695580612708078) 2036197911 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (225793008220964998) 1980457884 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (70171447377706914) 1145395392 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (66221910267260158) 2141877745 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (239465445883371882) 1820418693 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (214870632951934318) 1270492373 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (22735002297399424) 948503354 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (202989271527324514) 1144802999 2147483647).mpr (by norm_num))
theorem SecondEncoder00N2_8Odd : (word 304505542 569595373 1126667917 1742760777 2052679802 970299213 2121408984 1852620772) + (word 190300978 0 0 0 0 0 0 0) * (word 750890526 2056811945 1172644005 256225607 1486534926 1124832238 110081123 294948549) = (word 1371837309 2141598879 654983912 1191286284 690176870 697941148 1277468509 62030700) := by
  exact scalar_horner_cells 190300978 304505542 569595373 1126667917 1742760777 2052679802 970299213 2121408984 1852620772 750890526 2056811945 1172644005 256225607 1486534926 1124832238 110081123 294948549 1371837309 2141598879 654983912 1191286284 690176870 697941148 1277468509 62030700
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (142895201773239970) 1371837309 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (391413325265177583) 2141598879 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (223155302124004807) 654983912 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (48759985343504423) 1191286284 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (282889052301637430) 690176870 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (214056675947627977) 697941148 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (20948547487647278) 1277468509 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (56128999187001694) 62030700 2147483647).mpr (by norm_num))
theorem SecondEncoder00N2_8Join : (word 2036197911 1980457884 1145395392 2141877745 1820418693 1270492373 948503354 1144802999) + (word 463802105 0 0 0 0 0 0 0) * (word 1371837309 2141598879 654983912 1191286284 690176870 697941148 1277468509 62030700) = (word 299637952 10612364 1826594384 796652958 421396792 941308773 1598162026 964065032) := by
  exact scalar_horner_cells 463802105 2036197911 1980457884 1145395392 2141877745 1820418693 1270492373 948503354 1144802999 1371837309 2141598879 654983912 1191286284 690176870 697941148 1277468509 62030700 299637952 10612364 1826594384 796652958 421396792 941308773 1598162026 964065032
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (636261033667933356) 299637952 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (993278070126298179) 10612364 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (303782918272130152) 1826594384 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (552521088318705565) 796652958 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (320105486948730043) 421396792 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (323706574879008913) 941308773 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (592492584493914799) 1598162026 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (28769970379426499) 964065032 2147483647).mpr (by norm_num))
theorem SecondEncoder00N2_8 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨8+16*j.val,by omega⟩) (word 190300978 0 0 0 0 0 0 0) = (word 299637952 10612364 1826594384 796652958 421396792 941308773 1598162026 964065032) := by
  rw [natural_eval_four (n := 1),SecondEncoder00Double4,SecondEncoder00Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 463802105 0 0 0 0 0 0 0)*b) SecondEncoder00N2_8Even SecondEncoder00N2_8Odd) SecondEncoder00N2_8Join
theorem SecondEncoder00N2_12Even : (word 791729310 1099013888 1545474896 546014370 1055382302 600854957 2017071000 1058194325) + (word 190300978 0 0 0 0 0 0 0) * (word 770888467 789102194 1194338439 133011904 1639320894 179525265 1889270345 1780791738) = (word 804054677 1026598733 194299253 704947950 860311324 2097245349 35662363 425043635) := by
  exact scalar_horner_cells 190300978 791729310 1099013888 1545474896 546014370 1055382302 600854957 2017071000 1058194325 770888467 789102194 1194338439 133011904 1639320894 179525265 1889270345 1780791738 804054677 1026598733 194299253 704947950 860311324 2097245349 35662363 425043635
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (146700829990750036) 804054677 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (150166920359159620) 1026598733 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (227283774550168238) 194299253 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (25312295962856482) 704947950 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (311964370439416634) 860311324 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (34163834106064127) 2097245349 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (359529996376968410) 35662363 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (338886410413914089) 425043635 2147483647).mpr (by norm_num))
theorem SecondEncoder00N2_12Odd : (word 878102572 1824698862 588449883 976673936 1935660151 432607327 1589278674 1719400223) + (word 190300978 0 0 0 0 0 0 0) * (word 1048225283 566912653 422006833 857647012 404532783 1625677519 1380713545 1934286288) = (word 1716379306 508670050 1555539173 422131147 985900513 1163227892 2012274333 1308112259) := by
  exact scalar_horner_cells 190300978 878102572 1824698862 588449883 976673936 1935660151 432607327 1589278674 1719400223 1048225283 566912653 422006833 857647012 404532783 1625677519 1380713545 1934286288 1716379306 508670050 1555539173 422131147 985900513 1163227892 2012274333 1308112259
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (199478297397329346) 1716379306 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (107884034131173496) 508670050 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (80308313631032557) 1555539173 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (163211066139051672) 422131147 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (76982986173621925) 985900513 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (309368022210920909) 1163227892 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (262751139540625684) 2012274333 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (368096574057789887) 1308112259 2147483647).mpr (by norm_num))
theorem SecondEncoder00N2_12Join : (word 804054677 1026598733 194299253 704947950 860311324 2097245349 35662363 425043635) + (word 463802105 0 0 0 0 0 0 0) * (word 1716379306 508670050 1555539173 422131147 985900513 1163227892 2012274333 1308112259) = (word 2072125247 1040246445 1205336717 2119251658 1079771398 2074411643 2074984523 1643430779) := by
  exact scalar_horner_cells 463802105 804054677 1026598733 194299253 704947950 860311324 2097245349 35662363 425043635 1716379306 508670050 1555539173 422131147 985900513 1163227892 2012274333 1308112259 2072125247 1040246445 1205336717 2119251658 1079771398 2074411643 2074984523 1643430779
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (796060335905293807) 2072125247 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (235922240967053983) 1040246445 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (721462343041658418) 1205336717 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (195785315269612385) 2119251658 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (457262734110291189) 1079771398 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (539507547001558009) 2074411643 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (933297071518533328) 2074984523 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (606705219725548830) 1643430779 2147483647).mpr (by norm_num))
theorem SecondEncoder00N2_12 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨12+16*j.val,by omega⟩) (word 190300978 0 0 0 0 0 0 0) = (word 2072125247 1040246445 1205336717 2119251658 1079771398 2074411643 2074984523 1643430779) := by
  rw [natural_eval_four (n := 1),SecondEncoder00Double4,SecondEncoder00Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 463802105 0 0 0 0 0 0 0)*b) SecondEncoder00N2_12Even SecondEncoder00N2_12Odd) SecondEncoder00N2_12Join
theorem SecondEncoder00N1_0Even : (word 1846801988 1907320382 317386647 402901691 760509104 498305686 1509149609 1080537826) + (word 634644180 0 0 0 0 0 0 0) * (word 2066913140 1425731004 1067620095 1001465602 2069376431 1748602454 373569674 490802726) = (word 621817261 2049205642 993291567 839773013 571879579 15588296 663826150 485804656) := by
  exact scalar_horner_cells 634644180 1846801988 1907320382 317386647 402901691 760509104 498305686 1509149609 1080537826 2066913140 1425731004 1067620095 1001465602 2069376431 1748602454 373569674 490802726 621817261 2049205642 993291567 839773013 571879579 15588296 663826150 485804656
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1311754396713327188) 621817261 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (904831885841477102) 2049205642 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (677558880060183747) 993291567 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (635574316182398051) 839773013 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1313317708923830684) 571879579 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1109740371063123406) 15588296 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (237083820937746929) 663826150 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (311485094664572506) 485804656 2147483647).mpr (by norm_num))
theorem SecondEncoder00N1_0Odd : (word 299637952 10612364 1826594384 796652958 421396792 941308773 1598162026 964065032) + (word 634644180 0 0 0 0 0 0 0) * (word 2072125247 1040246445 1205336717 2119251658 1079771398 2074411643 2074984523 1643430779) = (word 1109240622 1552567242 1866999575 1103718504 1462854197 1407659764 1598463376 1109181830) := by
  exact scalar_horner_cells 634644180 299637952 10612364 1826594384 796652958 421396792 941308773 1598162026 964065032 2072125247 1040246445 1205336717 2119251658 1079771398 2074411643 2074984523 1643430779 1109240622 1552567242 1866999575 1103718504 1462854197 1407659764 1598463376 1109181830
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1315062228539250412) 1109240622 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (660186352095552464) 1552567242 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (764959934210951444) 1866999575 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1344970731501703398) 1103718504 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (685270633892560432) 1462854197 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1316513277095496513) 1407659764 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1316876852710188166) 1598463376 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1042993780089281252) 1109181830 2147483647).mpr (by norm_num))
theorem SecondEncoder00N1_0Join : (word 621817261 2049205642 993291567 839773013 571879579 15588296 663826150 485804656) + (word 1234108317 0 0 0 0 0 0 0) * (word 1109240622 1552567242 1866999575 1103718504 1462854197 1407659764 1598463376 1109181830) = (word 1984414581 1437423583 1461307355 1628497784 347326727 218777657 426964653 1034726454) := by
  exact scalar_horner_cells 1234108317 621817261 2049205642 993291567 839773013 571879579 15588296 663826150 485804656 1109240622 1552567242 1866999575 1103718504 1462854197 1407659764 1598463376 1109181830 1984414581 1437423583 1461307355 1628497784 347326727 218777657 426964653 1034726454
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1368923077786270435) 1984414581 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1916036148103157356) 1437423583 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2304079704336256842) 1461307355 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1362108186252970781) 1628497784 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1805320531647936028) 347326727 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1737204622274245484) 218777657 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1972676947405324342) 426964653 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1368850521954084766) 1034726454 2147483647).mpr (by norm_num))
theorem SecondEncoder00N1_0 : naturalEval (fun j : Fin 16 => FinalMessageValues ⟨0+4*j.val,by omega⟩) (word 634644180 0 0 0 0 0 0 0) = (word 1984414581 1437423583 1461307355 1628497784 347326727 218777657 426964653 1034726454) := by
  rw [natural_eval_four (n := 4),SecondEncoder00Double2,SecondEncoder00Twice2]
  have hl0 : laneCoefficients 4 0 (fun j : Fin 16 => FinalMessageValues ⟨0+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨0+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 0+4*(4*j.val+0) = 0+16*j.val
    omega
  rw [hl0]
  rw [SecondEncoder00N2_0]
  have hl1 : laneCoefficients 4 1 (fun j : Fin 16 => FinalMessageValues ⟨0+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨4+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 0+4*(4*j.val+1) = 4+16*j.val
    omega
  rw [hl1]
  rw [SecondEncoder00N2_4]
  have hl2 : laneCoefficients 4 2 (fun j : Fin 16 => FinalMessageValues ⟨0+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨8+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 0+4*(4*j.val+2) = 8+16*j.val
    omega
  rw [hl2]
  rw [SecondEncoder00N2_8]
  have hl3 : laneCoefficients 4 3 (fun j : Fin 16 => FinalMessageValues ⟨0+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨12+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 0+4*(4*j.val+3) = 12+16*j.val
    omega
  rw [hl3]
  rw [SecondEncoder00N2_12]
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1234108317 0 0 0 0 0 0 0)*b) SecondEncoder00N1_0Even SecondEncoder00N1_0Odd) SecondEncoder00N1_0Join
theorem SecondEncoder00N2_1Even : (word 2002895451 953660078 557004559 920382345 1892417994 1292801089 1711431510 1448758410) + (word 190300978 0 0 0 0 0 0 0) * (word 1240286347 673037698 1145852876 1041509897 748559103 1277064078 817980808 343424958) = (word 1840847462 918342591 1615944738 1131221154 1004188267 1124540082 430495853 1137104915) := by
  exact scalar_horner_cells 190300978 2002895451 953660078 557004559 920382345 1892417994 1292801089 1711431510 1448758410 1240286347 673037698 1145852876 1041509897 748559103 1277064078 817980808 343424958 1840847462 918342591 1615944738 1131221154 1004188267 1124540082 430495853 1137104915
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (236027706837042817) 1840847462 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (128079733113928722) 918342591 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (218056923503917287) 1615944738 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (198200352916161611) 1131221154 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (142451531284120728) 1004188267 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (243026544304869373) 1124540082 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (155662549459061734) 430495853 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (65354106825767334) 1137104915 2147483647).mpr (by norm_num))
theorem SecondEncoder00N2_1Odd : (word 1472111981 135957766 700456534 1921974776 1274128909 1677442717 949319292 707987642) + (word 190300978 0 0 0 0 0 0 0) * (word 586924800 1377695922 325141626 1964622932 1501305823 1360114342 938685863 1726292752) = (word 982342311 405378754 253104567 1359992662 1696660945 337522700 1437231447 1882673028) := by
  exact scalar_horner_cells 190300978 1472111981 135957766 700456534 1921974776 1274128909 1677442717 949319292 707987642 586924800 1377695922 325141626 1964622932 1501305823 1360114342 938685863 1726292752 982342311 405378754 253104567 1359992662 1696660945 337522700 1437231447 1882673028
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (111692364924566381) 982342311 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (262176881479169482) 405378754 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (61874770116766762) 253104567 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (373869667282802272) 1359992662 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (285699967668123803) 1696660945 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (258831091151869193) 337522700 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (178632838712993306) 1437231447 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (328515199727899098) 1882673028 2147483647).mpr (by norm_num))
theorem SecondEncoder00N2_1Join : (word 1840847462 918342591 1615944738 1131221154 1004188267 1124540082 430495853 1137104915) + (word 463802105 0 0 0 0 0 0 0) * (word 982342311 405378754 253104567 1359992662 1696660945 337522700 1437231447 1882673028) = (word 863222533 598800558 2096477460 1737234075 526343834 991482309 1656715765 876398250) := by
  exact scalar_horner_cells 463802105 1840847462 918342591 1615944738 1131221154 1004188267 1124540082 430495853 1137104915 982342311 405378754 253104567 1359992662 1696660945 337522700 1437231447 1882673028 863222533 598800558 2096477460 1737234075 526343834 991482309 1656715765 876398250
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (455612433513212117) 863222533 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (188015520345819761) 598800558 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (117390432575658273) 2096477460 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (630767460551374664) 1737234075 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (786914918766477492) 526343834 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (156543739869823582) 991482309 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (666590970921291788) 1656715765 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (873187714550228855) 876398250 2147483647).mpr (by norm_num))
theorem SecondEncoder00N2_1 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨1+16*j.val,by omega⟩) (word 190300978 0 0 0 0 0 0 0) = (word 863222533 598800558 2096477460 1737234075 526343834 991482309 1656715765 876398250) := by
  rw [natural_eval_four (n := 1),SecondEncoder00Double4,SecondEncoder00Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 463802105 0 0 0 0 0 0 0)*b) SecondEncoder00N2_1Even SecondEncoder00N2_1Odd) SecondEncoder00N2_1Join
theorem SecondEncoder00N2_5Even : (word 701766016 1786921711 929497062 45896138 1452004862 952601227 536486153 158584055) + (word 190300978 0 0 0 0 0 0 0) * (word 1365805159 507202732 734531367 1262848629 1131543424 67322234 1552721576 1738479331) = (word 2136801160 1923093382 2133254287 1245122967 1406893806 2065386068 967848167 105440875) := by
  exact scalar_horner_cells 190300978 701766016 1786921711 929497062 45896138 1452004862 952601227 536486153 158584055 1365805159 507202732 734531367 1262848629 1131543424 67322234 1552721576 1738479331 2136801160 1923093382 2133254287 1245122967 1406893806 2065386068 967848167 105440875
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (259914058216911518) 2136801160 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (96521177730793607) 1923093382 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (139782038441273988) 2133254287 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (240321329210555300) 1245122967 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (215333821688673534) 1406893806 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (12811487923946079) 2065386068 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (295484435010987481) 967848167 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (330834317080669773) 105440875 2147483647).mpr (by norm_num))
theorem SecondEncoder00N2_5Odd : (word 1699573066 1829985965 1037842756 1048156995 495356252 1641777978 2106411162 827264285) + (word 190300978 0 0 0 0 0 0 0) * (word 1580943388 847150595 933493053 1665921149 192178774 494935171 1063671361 2136126097) = (word 850168563 474137106 1516608486 499476066 1568713699 247145044 1945298931 50972711) := by
  exact scalar_horner_cells 190300978 1699573066 1829985965 1037842756 1048156995 495356252 1641777978 2106411162 827264285 1580943388 847150595 933493053 1665921149 192178774 494935171 1063671361 2136126097 850168563 474137106 1516608486 499476066 1568713699 247145044 1945298931 50972711
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (300855074598606530) 850168563 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (161213588571767875) 474137106 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (177644641979948590) 1516608486 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (317026424973740717) 499476066 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (36571809138397224) 1568713699 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (94186648729675216) 247145044 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (202417702375302220) 1945298931 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (406506886217687151) 50972711 2147483647).mpr (by norm_num))
theorem SecondEncoder00N2_5Join : (word 2136801160 1923093382 2133254287 1245122967 1406893806 2065386068 967848167 105440875) + (word 463802105 0 0 0 0 0 0 0) * (word 850168563 474137106 1516608486 499476066 1568713699 247145044 1945298931 50972711) = (word 1935289739 400578901 1262884790 1684605555 501862345 173194810 55367647 579449225) := by
  exact scalar_horner_cells 463802105 2136801160 1923093382 2133254287 1245122967 1406893806 2065386068 967848167 105440875 850168563 474137106 1516608486 499476066 1568713699 247145044 1945298931 50972711 1935289739 400578901 1262884790 1684605555 501862345 173194810 55367647 579449225
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (394309971261026275) 1935289739 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (219905789744501512) 400578901 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (703406210400917317) 1262884790 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (231658052053041897) 1684605555 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (727572717145430201) 501862345 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (114626393712903688) 173194810 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (902233740019897922) 55367647 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (23641250764797530) 579449225 2147483647).mpr (by norm_num))
theorem SecondEncoder00N2_5 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨5+16*j.val,by omega⟩) (word 190300978 0 0 0 0 0 0 0) = (word 1935289739 400578901 1262884790 1684605555 501862345 173194810 55367647 579449225) := by
  rw [natural_eval_four (n := 1),SecondEncoder00Double4,SecondEncoder00Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 463802105 0 0 0 0 0 0 0)*b) SecondEncoder00N2_5Even SecondEncoder00N2_5Odd) SecondEncoder00N2_5Join
theorem SecondEncoder00N2_9Even : (word 1738068416 1038636041 1981653355 1620136026 1954754734 1932749779 1253966448 1154563041) + (word 190300978 0 0 0 0 0 0 0) * (word 919343220 499620580 1936402594 675935549 1080748348 573538804 1303715547 1571772747) = (word 608403478 201315062 1883721573 253601805 1445383512 2037067538 1525592696 1004477248) := by
  exact scalar_horner_cells 190300978 1738068416 1038636041 1981653355 1620136026 1954754734 1932749779 1253966448 1154563041 919343220 499620580 1936402594 675935549 1080748348 573538804 1303715547 1571772747 608403478 201315062 1883721573 253601805 1445383512 2037067538 1525592696 1004477248
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (174951915621737576) 608403478 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (95078286041563281) 201315062 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (368499309421590287) 1883721573 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (128631197659802948) 253601805 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (205667469551039078) 1445383512 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (109144997254900091) 2037067538 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (248098344881871414) 1525592696 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (299109892102409607) 1004477248 2147483647).mpr (by norm_num))
theorem SecondEncoder00N2_9Odd : (word 3437992 831071894 2089413953 1804944823 557041174 557859801 1525194956 653704742) + (word 190300978 0 0 0 0 0 0 0) * (word 1872533969 1705733611 332232435 260704632 1979911412 1286223411 2039816679 1787653285) = (word 1625272150 513675390 1000111562 2062158716 1846236900 1692918801 807625370 1021041491) := by
  exact scalar_horner_cells 190300978 3437992 831071894 2089413953 1804944823 557041174 557859801 1525194956 653704742 1872533969 1705733611 332232435 260704632 1979911412 1286223411 2039816679 1787653285 1625272150 513675390 1000111562 2062158716 1846236900 1692918801 807625370 1021041491
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (356345045642359674) 1625272150 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (324602775211843452) 513675390 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (63224159393235383) 1000111562 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (49612348243674919) 2062158716 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (376779078614002110) 1846236900 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (244769573597655759) 1692918801 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (388179110479607018) 807625370 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (340192169114117472) 1021041491 2147483647).mpr (by norm_num))
theorem SecondEncoder00N2_9Join : (word 608403478 201315062 1883721573 253601805 1445383512 2037067538 1525592696 1004477248) + (word 463802105 0 0 0 0 0 0 0) * (word 1625272150 513675390 1000111562 2062158716 1846236900 1692918801 807625370 1021041491) = (word 1120262501 1786221652 1752208923 2128312872 581375214 758184561 1919258701 509203398) := by
  exact scalar_horner_cells 463802105 608403478 201315062 1883721573 253601805 1445383512 2037067538 1525592696 1004477248 1625272150 513675390 1000111562 2062158716 1846236900 1692918801 807625370 1021041491 1120262501 1786221652 1752208923 2128312872 581375214 758184561 1919258701 509203398
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (753804644976279228) 1120262501 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (238243727370011012) 1786221652 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (463853849574159583) 1752208923 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (956433553578498985) 2128312872 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (856288561994058012) 581375214 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (785179305534943643) 758184561 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (374578348182996546) 1919258701 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (473561193822615803) 509203398 2147483647).mpr (by norm_num))
theorem SecondEncoder00N2_9 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨9+16*j.val,by omega⟩) (word 190300978 0 0 0 0 0 0 0) = (word 1120262501 1786221652 1752208923 2128312872 581375214 758184561 1919258701 509203398) := by
  rw [natural_eval_four (n := 1),SecondEncoder00Double4,SecondEncoder00Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 463802105 0 0 0 0 0 0 0)*b) SecondEncoder00N2_9Even SecondEncoder00N2_9Odd) SecondEncoder00N2_9Join
theorem SecondEncoder00N2_13Even : (word 2040755468 716815140 1477303637 773613905 1592352310 281416948 631311106 1835926509) + (word 190300978 0 0 0 0 0 0 0) * (word 1958184019 1834450816 1665574902 1894693592 1896311131 662530775 324417899 1624795963) = (word 584274523 169844560 1026634043 1719230986 1485661553 1597477527 944270831 872605299) := by
  exact scalar_horner_cells 190300978 2040755468 716815140 1477303637 773613905 1592352310 281416948 631311106 1835926509 1958184019 1834450816 1665574902 1894693592 1896311131 662530775 324417899 1624795963 584274523 169844560 1026634043 1719230986 1485661553 1597477527 944270831 872605299
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (372644335960426050) 584274523 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (349097785094513188) 169844560 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (316960534260157793) 1026634043 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (360562044341546881) 1719230986 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (360869864413938428) 1485661553 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (126080254719014898) 1597477527 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (61737044091716328) 944270831 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (309200262645278323) 872605299 2147483647).mpr (by norm_num))
theorem SecondEncoder00N2_13Odd : (word 1897859934 1013484353 991383237 885856602 900455215 488174219 1228912004 1510512964) + (word 190300978 0 0 0 0 0 0 0) * (word 379945446 565465623 1186479859 1113874840 2047470627 1185494922 238835888 1128623140) = (word 2022726779 301315011 1054868919 1531516646 1714432553 597485322 1034553917 824785757) := by
  exact scalar_horner_cells 190300978 1897859934 1013484353 991383237 885856602 900455215 488174219 1228912004 1510512964 379945446 565465623 1186479859 1113874840 2047470627 1185494922 238835888 1128623140 2022726779 301315011 1054868919 1531516646 1714432553 597485322 1034553917 824785757
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (72303991858306122) 2022726779 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (107608662095763647) 301315011 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (225788278536385339) 1054868919 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (211971472307450122) 1531516646 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (389635663644828421) 1714432553 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (225600843558807935) 597485322 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (45450704296810468) 1034553917 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (214778088845943884) 824785757 2147483647).mpr (by norm_num))
theorem SecondEncoder00N2_13Join : (word 584274523 169844560 1026634043 1719230986 1485661553 1597477527 944270831 872605299) + (word 463802105 0 0 0 0 0 0 0) * (word 2022726779 301315011 1054868919 1531516646 1714432553 597485322 1034553917 824785757) = (word 2057104305 1669340857 787355537 1204182394 1966314561 379182202 350100437 1659621716) := by
  exact scalar_horner_cells 463802105 584274523 169844560 1026634043 1719230986 1485661553 1597477527 944270831 872605299 2022726779 301315011 1054868919 1531516646 1714432553 597485322 1034553917 824785757 2057104305 1669340857 787355537 1204182394 1966314561 379182202 350100437 1659621716
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (938144938524344318) 2057104305 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (139750536539742715) 1669340857 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (489250426157908538) 787355537 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (710320645976570816) 1204182394 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (795157428447585618) 1966314561 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (277114951647680337) 379182202 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (479828285384866116) 350100437 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (382537371143223784) 1659621716 2147483647).mpr (by norm_num))
theorem SecondEncoder00N2_13 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨13+16*j.val,by omega⟩) (word 190300978 0 0 0 0 0 0 0) = (word 2057104305 1669340857 787355537 1204182394 1966314561 379182202 350100437 1659621716) := by
  rw [natural_eval_four (n := 1),SecondEncoder00Double4,SecondEncoder00Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 463802105 0 0 0 0 0 0 0)*b) SecondEncoder00N2_13Even SecondEncoder00N2_13Odd) SecondEncoder00N2_13Join
theorem SecondEncoder00N1_1Even : (word 863222533 598800558 2096477460 1737234075 526343834 991482309 1656715765 876398250) + (word 634644180 0 0 0 0 0 0 0) * (word 1935289739 400578901 1262884790 1684605555 501862345 173194810 55367647 579449225) = (word 28597240 1792717254 999275505 1197582103 1311777404 1298233293 1360741799 786750643) := by
  exact scalar_horner_cells 634644180 863222533 598800558 2096477460 1737234075 526343834 991482309 1656715765 876398250 1935289739 400578901 1262884790 1684605555 501862345 173194810 55367647 579449225 28597240 1792717254 999275505 1197582103 1311777404 1298233293 1360741799 786750643
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1228220370333291553) 28597240 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (254225068749246738) 1792717254 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (801482484080499660) 999275505 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1069125112813653975) 1197582103 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (318504016941745934) 1311777404 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (109917079164188109) 1298233293 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (35138756585560225) 1360741799 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (367744079128158750) 786750643 2147483647).mpr (by norm_num))
theorem SecondEncoder00N1_1Odd : (word 1120262501 1786221652 1752208923 2128312872 581375214 758184561 1919258701 509203398) + (word 634644180 0 0 0 0 0 0 0) * (word 2057104305 1669340857 787355537 1204182394 1966314561 379182202 350100437 1659621716) = (word 1150903780 420347148 506061852 1776330915 1103507454 32313240 118471297 825004791) := by
  exact scalar_horner_cells 634644180 1120262501 1786221652 1752208923 2128312872 581375214 758184561 1919258701 509203398 2057104305 1669340857 787355537 1204182394 1966314561 379182202 350100437 1659621716 1150903780 420347148 506061852 1776330915 1103507454 32313240 118471297 825004791
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1305529275941457401) 1150903780 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1059437461117483912) 420347148 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (499690610900033583) 506061852 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (764227350138879792) 1776330915 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1247910092769280194) 1103507454 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (240645778417068921) 32313240 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (222189206676765361) 118471297 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1053269263570216278) 825004791 2147483647).mpr (by norm_num))
theorem SecondEncoder00N1_1Join : (word 28597240 1792717254 999275505 1197582103 1311777404 1298233293 1360741799 786750643) + (word 1234108317 0 0 0 0 0 0 0) * (word 1150903780 420347148 506061852 1776330915 1103507454 32313240 118471297 825004791) = (word 271193107 244043265 173415403 1080416486 1094325720 498584000 287572399 1306747557) := by
  exact scalar_horner_cells 1234108317 28597240 1792717254 999275505 1197582103 1311777404 1298233293 1360741799 786750643 1150903780 420347148 506061852 1776330915 1103507454 32313240 118471297 825004791 271193107 244043265 173415403 1080416486 1094325720 498584000 287572399 1306747557
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1420339926993335500) 271193107 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (518753913166747170) 244043265 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (624535141468898589) 173415403 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2192184757143302158) 1080416486 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1361847728164672322) 1094325720 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (39878039531450373) 498584000 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (146206414314218948) 287572399 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1018145274924697390) 1306747557 2147483647).mpr (by norm_num))
theorem SecondEncoder00N1_1 : naturalEval (fun j : Fin 16 => FinalMessageValues ⟨1+4*j.val,by omega⟩) (word 634644180 0 0 0 0 0 0 0) = (word 271193107 244043265 173415403 1080416486 1094325720 498584000 287572399 1306747557) := by
  rw [natural_eval_four (n := 4),SecondEncoder00Double2,SecondEncoder00Twice2]
  have hl0 : laneCoefficients 4 0 (fun j : Fin 16 => FinalMessageValues ⟨1+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨1+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 1+4*(4*j.val+0) = 1+16*j.val
    omega
  rw [hl0]
  rw [SecondEncoder00N2_1]
  have hl1 : laneCoefficients 4 1 (fun j : Fin 16 => FinalMessageValues ⟨1+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨5+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 1+4*(4*j.val+1) = 5+16*j.val
    omega
  rw [hl1]
  rw [SecondEncoder00N2_5]
  have hl2 : laneCoefficients 4 2 (fun j : Fin 16 => FinalMessageValues ⟨1+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨9+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 1+4*(4*j.val+2) = 9+16*j.val
    omega
  rw [hl2]
  rw [SecondEncoder00N2_9]
  have hl3 : laneCoefficients 4 3 (fun j : Fin 16 => FinalMessageValues ⟨1+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨13+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 1+4*(4*j.val+3) = 13+16*j.val
    omega
  rw [hl3]
  rw [SecondEncoder00N2_13]
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1234108317 0 0 0 0 0 0 0)*b) SecondEncoder00N1_1Even SecondEncoder00N1_1Odd) SecondEncoder00N1_1Join
theorem SecondEncoder00N2_2Even : (word 1880912690 660280061 1186833777 297197628 922682951 1337023565 545965685 366803473) + (word 190300978 0 0 0 0 0 0 0) * (word 1211672466 2007098220 1990770429 1774169198 175930457 1287461035 641631008 1061682432) = (word 1909835457 1300410904 1319929322 373248532 741604851 408177759 702896841 1212086077) := by
  exact scalar_horner_cells 190300978 1880912690 660280061 1186833777 297197628 922682951 1337023565 545965685 366803473 1211672466 2007098220 1990770429 1774169198 175930457 1287461035 641631008 1061682432 1909835457 1300410904 1319929322 373248532 741604851 408177759 702896841 1212086077
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (230582457176384438) 1909835457 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (381952754868339221) 1300410904 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (378845560799013339) 1319929322 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (337626133814073272) 373248532 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (33479738949769897) 741604851 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (245005095434415795) 408177759 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (122103008883491509) 702896841 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (202039205501821969) 1212086077 2147483647).mpr (by norm_num))
theorem SecondEncoder00N2_2Odd : (word 695333426 1459316988 1376598833 2061015321 1079705427 1111491005 1442601209 1057885874) + (word 190300978 0 0 0 0 0 0 0) * (word 1729631629 1975984695 467054622 1860482885 712707596 907524256 642022818 1288910147) = (word 262033452 252762784 1892418703 610575332 367957324 128913784 646015058 594825746) := by
  exact scalar_horner_cells 190300978 695333426 1459316988 1376598833 2061015321 1079705427 1111491005 1442601209 1057885874 1729631629 1975984695 467054622 1860482885 712707596 907524256 642022818 1288910147 262033452 252762784 1892418703 610575332 367957324 128913784 646015058 594825746
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (329150591273766588) 262033452 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (376031821430848698) 252762784 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (88880952722619149) 1892418703 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (354051714628776851) 610575332 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (135628953626534315) 367957324 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (172702754587013373) 128913784 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (122177571606317213) 646015058 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (245280862586109640) 594825746 2147483647).mpr (by norm_num))
theorem SecondEncoder00N2_2Join : (word 1909835457 1300410904 1319929322 373248532 741604851 408177759 702896841 1212086077) + (word 463802105 0 0 0 0 0 0 0) * (word 262033452 252762784 1892418703 610575332 367957324 128913784 646015058 594825746) = (word 519025246 758977363 1256473639 854154087 1344665722 277983321 480461278 1948387366) := by
  exact scalar_horner_cells 463802105 1909835457 1300410904 1319929322 373248532 741604851 408177759 702896841 1212086077 262033452 252762784 1892418703 610575332 367957324 128913784 646015058 594825746 519025246 758977363 1256473639 854154087 1344665722 277983321 480461278 1948387366
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (121531668527851917) 519025246 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (117231912585271224) 758977363 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (877707779312699137) 1256473639 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (283186124615922392) 854154087 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (170659382162971871) 1344665722 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (59790484790893079) 277983321 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (299623144464993931) 480461278 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (275881434315081407) 1948387366 2147483647).mpr (by norm_num))
theorem SecondEncoder00N2_2 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨2+16*j.val,by omega⟩) (word 190300978 0 0 0 0 0 0 0) = (word 519025246 758977363 1256473639 854154087 1344665722 277983321 480461278 1948387366) := by
  rw [natural_eval_four (n := 1),SecondEncoder00Double4,SecondEncoder00Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 463802105 0 0 0 0 0 0 0)*b) SecondEncoder00N2_2Even SecondEncoder00N2_2Odd) SecondEncoder00N2_2Join
theorem SecondEncoder00N2_6Even : (word 1734560868 546381972 1639882131 1252371562 893595628 1094481224 76206554 443509071) + (word 190300978 0 0 0 0 0 0 0) * (word 1400394723 422684986 1748176610 103254916 107062810 1179612014 1103261431 804441243) = (word 659827203 1662838431 1847034009 873207411 1732391776 2085278696 1338994448 530722384) := by
  exact scalar_horner_cells 190300978 1734560868 546381972 1639882131 1252371562 893595628 1094481224 76206554 443509071 1400394723 422684986 1748176610 103254916 107062810 1179612014 1103261431 804441243 659827203 1662838431 1847034009 873207411 1732391776 2085278696 1338994448 530722384
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (266496487107499962) 659827203 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (80437366768098280) 1662838431 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (332679720239606711) 1847034009 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (19649512750479410) 873207411 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (20374158344023808) 1732391776 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (224481321019230916) 2085278696 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (209951729385186072) 1338994448 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (153085955729944725) 530722384 2147483647).mpr (by norm_num))
theorem SecondEncoder00N2_6Odd : (word 654256867 1416688936 190582695 1719892130 2022121743 182689139 1423723770 1484067363) + (word 190300978 0 0 0 0 0 0 0) * (word 2026615258 1349724939 646327374 191484995 1347318141 1997866085 2125028805 1540710641) = (word 1091258728 1704381687 826020515 1118167628 1608798210 792190063 1955205832 637788573) := by
  exact scalar_horner_cells 190300978 654256867 1416688936 190582695 1719892130 2022121743 182689139 1423723770 1484067363 2026615258 1349724939 646327374 191484995 1347318141 1997866085 2125028805 1540710641 1091258728 1704381687 826020515 1118167628 1608798210 792190063 1955205832 637788573
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (385666866281379191) 1091258728 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (256853977339379278) 1704381687 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (122996731570954467) 826020515 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (36439783540717240) 1118167628 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (256395961931563641) 1608798210 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (380195870071220269) 792190063 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (404395061293395060) 1955205832 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (293198743281374261) 637788573 2147483647).mpr (by norm_num))
theorem SecondEncoder00N2_6Join : (word 659827203 1662838431 1847034009 873207411 1732391776 2085278696 1338994448 530722384) + (word 463802105 0 0 0 0 0 0 0) * (word 1091258728 1704381687 826020515 1118167628 1608798210 792190063 1955205832 637788573) = (word 1600553423 807638113 1497084997 119949757 78901690 1248590311 53873453 1361448207) := by
  exact scalar_horner_cells 463802105 659827203 1662838431 1847034009 873207411 1732391776 2085278696 1338994448 530722384 1091258728 1704381687 826020515 1118167628 1608798210 792190063 1955205832 637788573 1600553423 807638113 1497084997 119949757 78901690 1248590311 53873453 1361448207
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (506128095805849643) 1600553423 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (790495815816889566) 807638113 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (383110055477218084) 1497084997 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (518608500482464351) 119949757 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (746163998050623826) 78901690 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (367419420864761311) 1248590311 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (906828581928870808) 53873453 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (295807683233068549) 1361448207 2147483647).mpr (by norm_num))
theorem SecondEncoder00N2_6 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨6+16*j.val,by omega⟩) (word 190300978 0 0 0 0 0 0 0) = (word 1600553423 807638113 1497084997 119949757 78901690 1248590311 53873453 1361448207) := by
  rw [natural_eval_four (n := 1),SecondEncoder00Double4,SecondEncoder00Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 463802105 0 0 0 0 0 0 0)*b) SecondEncoder00N2_6Even SecondEncoder00N2_6Odd) SecondEncoder00N2_6Join
theorem SecondEncoder00N2_10Even : (word 81466254 1563301421 217830750 1781109876 1736384049 144298571 839653157 1077327547) + (word 190300978 0 0 0 0 0 0 0) * (word 1077550674 1865434086 1617690904 189370635 1377716938 1338708756 227398819 1443889058) = (word 786202015 1465380172 379369625 1824545096 609124324 749334924 642794323 482176117) := by
  exact scalar_horner_cells 190300978 81466254 1563301421 217830750 1781109876 1736384049 144298571 839653157 1077327547 1077550674 1865434086 1617690904 189370635 1377716938 1338708756 227398819 1443889058 786202015 1465380172 379369625 1824545096 609124324 749334924 642794323 482176117
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (205058947188225426) 786202015 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (354993932523637529) 1465380172 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (307848161350734862) 379369625 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (36037418826090906) 1824545096 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (262180882444949413) 609124324 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (254757585668261939) 749334924 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (43274218491398139) 642794323 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (274773500938226271) 482176117 2147483647).mpr (by norm_num))
theorem SecondEncoder00N2_10Odd : (word 1327547215 1198723222 1626757231 1539824390 917129150 1477045477 1691691957 647484010) + (word 190300978 0 0 0 0 0 0 0) * (word 922278865 1324991809 1249854805 904317839 2113865559 1300060568 100017089 2028993762) = (word 1326577919 1351792495 488547867 122246276 1540114904 2001345446 2118281181 1151133652) := by
  exact scalar_horner_cells 190300978 1327547215 1198723222 1626757231 1539824390 917129150 1477045477 1691691957 647484010 922278865 1324991809 1249854805 904317839 2113865559 1300060568 100017089 2028993762 1326577919 1351792495 488547867 122246276 1540114904 2001345446 2118281181 1151133652
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (175510571325777185) 1326577919 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (252147238293412424) 1351792495 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (237848593376256521) 488547867 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (172092570724370932) 122246276 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (402270684155345852) 1540114904 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (247402799026680981) 2001345446 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (19033351545104999) 2118281181 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (386119497911983246) 1151133652 2147483647).mpr (by norm_num))
theorem SecondEncoder00N2_10Join : (word 786202015 1465380172 379369625 1824545096 609124324 749334924 642794323 482176117) + (word 463802105 0 0 0 0 0 0 0) * (word 1326577919 1351792495 488547867 122246276 1540114904 2001345446 2118281181 1151133652) = (word 90464407 1023820674 87213776 1817813729 236427940 788750163 1917530511 1149113561) := by
  exact scalar_horner_cells 463802105 786202015 1465380172 379369625 1824545096 609124324 749334924 642794323 482176117 1326577919 1351792495 488547867 122246276 1540114904 2001345446 2118281181 1151133652 90464407 1023820674 87213776 1817813729 236427940 788750163 1917530511 1149113561
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (615269632064921510) 90464407 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (626964206169582147) 1023820674 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (226589529487229660) 87213776 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (56698081961756076) 1817813729 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (714308535026197244) 236427940 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (928228231436298754) 788750163 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (982463271372480328) 1917530511 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (533898211416113577) 1149113561 2147483647).mpr (by norm_num))
theorem SecondEncoder00N2_10 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨10+16*j.val,by omega⟩) (word 190300978 0 0 0 0 0 0 0) = (word 90464407 1023820674 87213776 1817813729 236427940 788750163 1917530511 1149113561) := by
  rw [natural_eval_four (n := 1),SecondEncoder00Double4,SecondEncoder00Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 463802105 0 0 0 0 0 0 0)*b) SecondEncoder00N2_10Even SecondEncoder00N2_10Odd) SecondEncoder00N2_10Join
theorem SecondEncoder00N2_14Even : (word 957752921 125264841 891846573 610486465 2109076135 49218582 372688874 8561597) + (word 190300978 0 0 0 0 0 0 0) * (word 1004505928 1022597149 1565631316 1432639353 1457205385 158525068 1613242693 976766208) = (word 614299040 1915415049 1146380778 894285139 1405037572 1063717311 1029519145 876076722) := by
  exact scalar_horner_cells 190300978 957752921 125264841 891846573 610486465 2109076135 49218582 372688874 8561597 1004505928 1022597149 1565631316 1432639353 1457205385 158525068 1613242693 976766208 614299040 1915415049 1146380778 894285139 1405037572 1063717311 1029519145 876076722
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (191158461462950505) 614299040 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (194601237679976563) 1915415049 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (297941171514073621) 1146380778 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (272632670607673699) 894285139 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (277307612021442665) 1405037572 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (30167475527135086) 1063717311 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (307001662601942628) 1029519145 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (185879564668313021) 876076722 2147483647).mpr (by norm_num))
theorem SecondEncoder00N2_14Odd : (word 1592261697 61738824 1565083106 77946543 938268265 953093326 1649156379 497586824) + (word 190300978 0 0 0 0 0 0 0) * (word 854945702 941065007 1023041188 1402387984 1060180522 960615987 1540585618 1851075825) = (word 1590772941 2356801 929694006 2041901585 1882713060 255567421 775030208 909436060) := by
  exact scalar_horner_cells 190300978 1592261697 61738824 1565083106 77946543 938268265 953093326 1649156379 497586824 854945702 941065007 1023041188 1402387984 1060180522 960615987 1540585618 1851075825 1590772941 2356801 929694006 2041901585 1882713060 255567421 775030208 909436060
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (162697004819758253) 1590772941 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (179085591255415670) 2356801 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (194685740175764970) 929694006 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (266875804968594895) 2041901585 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (201753391131418781) 1882713060 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (182806162761628612) 255567421 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (293174951447290783) 775030208 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (352261540347243674) 909436060 2147483647).mpr (by norm_num))
theorem SecondEncoder00N2_14Join : (word 614299040 1915415049 1146380778 894285139 1405037572 1063717311 1029519145 876076722) + (word 463802105 0 0 0 0 0 0 0) * (word 1590772941 2356801 929694006 2041901585 1882713060 255567421 775030208 909436060) = (word 1535639650 529121684 2084984018 1707618920 926586305 1797147345 1729064450 711708973) := by
  exact scalar_horner_cells 463802105 614299040 1915415049 1146380778 894285139 1405037572 1063717311 1029519145 876076722 1590772941 2356801 929694006 2041901585 1882713060 255567421 775030208 909436060 1535639650 529121684 2084984018 1707618920 926586305 1797147345 1729064450 711708973
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (737803839227139845) 1535639650 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1093091180281154) 529121684 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (431194038135063408) 2084984018 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (947038254220121564) 1707618920 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (873206281744028872) 926586305 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (118532708892938516) 1797147345 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (359460642938506985) 1729064450 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (421798359866983022) 711708973 2147483647).mpr (by norm_num))
theorem SecondEncoder00N2_14 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨14+16*j.val,by omega⟩) (word 190300978 0 0 0 0 0 0 0) = (word 1535639650 529121684 2084984018 1707618920 926586305 1797147345 1729064450 711708973) := by
  rw [natural_eval_four (n := 1),SecondEncoder00Double4,SecondEncoder00Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 463802105 0 0 0 0 0 0 0)*b) SecondEncoder00N2_14Even SecondEncoder00N2_14Odd) SecondEncoder00N2_14Join
theorem SecondEncoder00N1_2Even : (word 519025246 758977363 1256473639 854154087 1344665722 277983321 480461278 1948387366) + (word 634644180 0 0 0 0 0 0 0) * (word 1600553423 807638113 1497084997 119949757 78901690 1248590311 53873453 1361448207) = (word 1027718228 1630540801 2089387709 516038974 593790 652580885 192471358 1572383081) := by
  exact scalar_horner_cells 634644180 519025246 758977363 1256473639 854154087 1344665722 277983321 480461278 1948387366 1600553423 807638113 1497084997 119949757 78901690 1248590311 53873453 1361448207 1027718228 1630540801 2089387709 516038974 593790 652580885 192471358 1572383081
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1015781915205053386) 1027718228 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (512562828720609703) 1630540801 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (950116281567841099) 2089387709 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (76125416026618347) 516038974 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (50074499695329922) 593790 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (792410574358523301) 652580885 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (34190473883414818) 192471358 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (864035182892372626) 1572383081 2147483647).mpr (by norm_num))
theorem SecondEncoder00N1_2Odd : (word 90464407 1023820674 87213776 1817813729 236427940 788750163 1917530511 1149113561) + (word 634644180 0 0 0 0 0 0 0) * (word 1535639650 529121684 2084984018 1707618920 926586305 1797147345 1729064450 711708973) = (word 405771548 424907260 125157705 1161375523 1351377389 440152355 1006840398 961945807) := by
  exact scalar_horner_cells 634644180 90464407 1023820674 87213776 1817813729 236427940 788750163 1917530511 1149113561 1535639650 529121684 2084984018 1707618920 926586305 1797147345 1729064450 711708973 405771548 424907260 125157705 1161375523 1351377389 440152355 1006840398 961945807
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (974584766540201407) 405771548 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (335803998286219794) 424907260 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1323222972503929016) 125157705 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1083730411053699329) 1161375523 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (588052605972382840) 1351377389 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1140549103895452263) 440152355 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1097340691954931511) 1006840398 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (451681958717340701) 961945807 2147483647).mpr (by norm_num))
theorem SecondEncoder00N1_2Join : (word 1027718228 1630540801 2089387709 516038974 593790 652580885 192471358 1572383081) + (word 1234108317 0 0 0 0 0 0 0) * (word 405771548 424907260 125157705 1161375523 1351377389 440152355 1006840398 961945807) = (word 929381024 204510233 1729119558 1358551364 1349270855 2118073020 1481531023 754853407) := by
  exact scalar_horner_cells 1234108317 1027718228 1630540801 2089387709 516038974 593790 652580885 192471358 1572383081 405771548 424907260 125157705 1161375523 1351377389 440152355 1006840398 961945807 929381024 204510233 1729119558 1358551364 1349270855 2118073020 1481531023 754853407
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (500766043216482944) 929381024 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (524381585150222221) 204510233 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (154458166766520194) 1729119558 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1433263192610563765) 1358551364 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1667746075171238103) 1349270855 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (543195682705217420) 2118073020 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1242550109255861524) 1481531023 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1187145322494359900) 754853407 2147483647).mpr (by norm_num))
theorem SecondEncoder00N1_2 : naturalEval (fun j : Fin 16 => FinalMessageValues ⟨2+4*j.val,by omega⟩) (word 634644180 0 0 0 0 0 0 0) = (word 929381024 204510233 1729119558 1358551364 1349270855 2118073020 1481531023 754853407) := by
  rw [natural_eval_four (n := 4),SecondEncoder00Double2,SecondEncoder00Twice2]
  have hl0 : laneCoefficients 4 0 (fun j : Fin 16 => FinalMessageValues ⟨2+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨2+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 2+4*(4*j.val+0) = 2+16*j.val
    omega
  rw [hl0]
  rw [SecondEncoder00N2_2]
  have hl1 : laneCoefficients 4 1 (fun j : Fin 16 => FinalMessageValues ⟨2+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨6+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 2+4*(4*j.val+1) = 6+16*j.val
    omega
  rw [hl1]
  rw [SecondEncoder00N2_6]
  have hl2 : laneCoefficients 4 2 (fun j : Fin 16 => FinalMessageValues ⟨2+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨10+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 2+4*(4*j.val+2) = 10+16*j.val
    omega
  rw [hl2]
  rw [SecondEncoder00N2_10]
  have hl3 : laneCoefficients 4 3 (fun j : Fin 16 => FinalMessageValues ⟨2+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨14+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 2+4*(4*j.val+3) = 14+16*j.val
    omega
  rw [hl3]
  rw [SecondEncoder00N2_14]
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1234108317 0 0 0 0 0 0 0)*b) SecondEncoder00N1_2Even SecondEncoder00N1_2Odd) SecondEncoder00N1_2Join
theorem SecondEncoder00N2_3Even : (word 1362666293 911857269 1552563394 149296628 952313246 2120128743 646266367 770823197) + (word 190300978 0 0 0 0 0 0 0) * (word 756028143 1888813554 1972575303 2070576874 666077865 1433541773 1072857355 967758545) = (word 352299561 1294437594 358357336 2094326566 577149982 1692727234 898990740 1104135895) := by
  exact scalar_horner_cells 190300978 1362666293 911857269 1552563394 149296628 952313246 2120128743 646266367 770823197 756028143 1888813554 1972575303 2070576874 666077865 1433541773 1072857355 967758545 352299561 1294437594 358357336 2094326566 577149982 1692727234 898990740 1104135895
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (143872896371090147) 352299561 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (359443067497713081) 1294437594 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (375383010892109728) 358357336 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (394032804295679400) 2094326566 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (126755270085965216) 577149982 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (272804403525882737) 1692727234 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (204165804557259557) 898990740 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (184165398352180207) 1104135895 2147483647).mpr (by norm_num))
theorem SecondEncoder00N2_3Odd : (word 773225407 536336896 1832688748 694768904 178865529 179821784 1259195074 2106577592) + (word 190300978 0 0 0 0 0 0 0) * (word 1233431217 770320347 296381319 130711738 1626102696 179322177 1006726690 1818054735) = (word 1001354309 1821249118 165622734 753591793 1767041181 2094387171 51935064 1969815738) := by
  exact scalar_horner_cells 190300978 773225407 536336896 1832688748 694768904 178865529 179821784 1259195074 2106577592 1233431217 770320347 296381319 130711738 1626102696 179322177 1006726690 1818054735 1001354309 1821249118 165622734 753591793 1767041181 2094387171 51935064 1969815738
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (234723167664055633) 1001354309 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (146592715943736262) 1821249118 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (56401656699318730) 165622734 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (24874572272248668) 753591793 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (309448933556102217) 1767041181 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (34125185840010890) 2094387171 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (191581074944897894) 51935064 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (345977596234608422) 1969815738 2147483647).mpr (by norm_num))
theorem SecondEncoder00N2_3Join : (word 352299561 1294437594 358357336 2094326566 577149982 1692727234 898990740 1104135895) + (word 463802105 0 0 0 0 0 0 0) * (word 1001354309 1821249118 165622734 753591793 1767041181 2094387171 51935064 1969815738) = (word 2137030899 1814338849 70422660 787099934 800309526 192915872 1129025087 1647916287) := by
  exact scalar_horner_cells 463802105 352299561 1294437594 358357336 2094326566 577149982 1692727234 898990740 1104135895 1001354309 1821249118 165622734 753591793 1767041181 2094387171 51935064 1969815738 2137030899 1814338849 70422660 787099934 800309526 192915872 1129025087 1647916287
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (464430236717320006) 2137030899 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (844699175952230984) 1814338849 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (76816173023412406) 70422660 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (349517461998450831) 787099934 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (819557419946635987) 800309526 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (971381180287522189) 192915872 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (24087592905500460) 1129025087 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (913604686850664385) 1647916287 2147483647).mpr (by norm_num))
theorem SecondEncoder00N2_3 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨3+16*j.val,by omega⟩) (word 190300978 0 0 0 0 0 0 0) = (word 2137030899 1814338849 70422660 787099934 800309526 192915872 1129025087 1647916287) := by
  rw [natural_eval_four (n := 1),SecondEncoder00Double4,SecondEncoder00Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 463802105 0 0 0 0 0 0 0)*b) SecondEncoder00N2_3Even SecondEncoder00N2_3Odd) SecondEncoder00N2_3Join
theorem SecondEncoder00N2_7Even : (word 569767527 1427717573 1504072235 766459532 1136083084 527494939 376967863 1273957856) + (word 190300978 0 0 0 0 0 0 0) * (word 1353093512 731853579 67160740 1619860889 236269217 1263539210 832904608 769335086) = (word 397842349 1940729352 641704514 827843872 1800763615 409664527 68089458 1076720743) := by
  exact scalar_horner_cells 190300978 569767527 1427717573 1504072235 766459532 1136083084 527494939 376967863 1273957856 1353093512 731853579 67160740 1619860889 236269217 1263539210 832904608 769335086 397842349 1940729352 641704514 827843872 1800763615 409664527 68089458 1076720743
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (257495019228822263) 397842349 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (139272453264217835) 1940729352 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (12780756009275955) 641704514 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (308261112167108974) 827843872 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (44962264202477310) 1800763615 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (240452747931842319) 409664527 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (158502561860074487) 68089458 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (146405220549471964) 1076720743 2147483647).mpr (by norm_num))
theorem SecondEncoder00N2_7Odd : (word 588560971 1983147768 828165522 132028568 1093531756 2016444521 874627610 1900437752) + (word 190300978 0 0 0 0 0 0 0) * (word 903084279 1434180133 2016368744 570529293 939267574 739215321 923820497 911424067) = (word 1523949335 1085635196 1223803632 1911046646 1119138066 1767497527 767506799 629027194) := by
  exact scalar_horner_cells 190300978 588560971 1983147768 828165522 132028568 1093531756 2016444521 874627610 1900437752 903084279 1434180133 2016368744 570529293 939267574 739215321 923820497 911424067 1523949335 1085635196 1223803632 1911046646 1119138066 1767497527 767506799 629027194
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (171857822098685833) 1523949335 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (272925883921217842) 1085635196 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (383716944819997154) 1223803632 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (108572282567577122) 1911046646 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (178743539029419128) 1119138066 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (140673400555328459) 1767497527 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (175803944950173676) 767506799 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (173444893223275278) 629027194 2147483647).mpr (by norm_num))
theorem SecondEncoder00N2_7Join : (word 397842349 1940729352 641704514 827843872 1800763615 409664527 68089458 1076720743) + (word 463802105 0 0 0 0 0 0 0) * (word 1523949335 1085635196 1223803632 1911046646 1119138066 1767497527 767506799 629027194) = (word 715311258 1690948092 1451257086 1040409096 1137103221 1027467728 1000225120 1750808463) := by
  exact scalar_horner_cells 463802105 397842349 1940729352 641704514 827843872 1800763615 409664527 68089458 1076720743 1523949335 1085635196 1223803632 1911046646 1119138066 1767497527 767506799 629027194 715311258 1690948092 1451257086 1040409096 1137103221 1027467728 1000225120 1750808463
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (706810909884192524) 715311258 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (503519891107616932) 1690948092 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (567602701269949874) 1451257086 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (886347457995833702) 1040409096 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (519058592597192545) 1137103221 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (819769074014558862) 1027467728 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (355971269046101353) 1000225120 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (291744137756164113) 1750808463 2147483647).mpr (by norm_num))
theorem SecondEncoder00N2_7 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨7+16*j.val,by omega⟩) (word 190300978 0 0 0 0 0 0 0) = (word 715311258 1690948092 1451257086 1040409096 1137103221 1027467728 1000225120 1750808463) := by
  rw [natural_eval_four (n := 1),SecondEncoder00Double4,SecondEncoder00Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 463802105 0 0 0 0 0 0 0)*b) SecondEncoder00N2_7Even SecondEncoder00N2_7Odd) SecondEncoder00N2_7Join
theorem SecondEncoder00N2_11Even : (word 1706684148 921988922 1154085551 662839737 1908473997 360723301 765506805 1449232563) + (word 190300978 0 0 0 0 0 0 0) * (word 1339962493 1073833835 520806336 1910940601 598849932 1244099351 2020040453 2037057138) = (word 2108309940 218768531 1784225316 909832546 1619697938 1044541100 2073068280 884085612) := by
  exact scalar_horner_cells 190300978 1706684148 921988922 1154085551 662839737 1908473997 360723301 765506805 1449232563 1339962493 1073833835 520806336 1910940601 598849932 1244099351 2020040453 2037057138 2108309940 218768531 1784225316 909832546 1619697938 1044541100 2073068280 884085612
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (254996174607902302) 2108309940 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (204351629931979552) 218768531 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (99109956243482159) 1784225316 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (363653865933047515) 909832546 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (113961729643307493) 1619697938 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (236753323585188579) 1044541100 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (384415674570969839) 2073068280 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (387653967052513527) 884085612 2147483647).mpr (by norm_num))
theorem SecondEncoder00N2_11Odd : (word 181495091 1917637105 1800899294 432504816 181186600 268396836 1557560603 1348734091) + (word 190300978 0 0 0 0 0 0 0) * (word 1392561343 462937713 362938346 1686835687 79801046 1812202781 437866733 131412183) = (word 775084600 2050969454 324765098 922605425 1055324037 1041950642 1883759707 318639253) := by
  exact scalar_horner_cells 190300978 181495091 1917637105 1800899294 432504816 181186600 268396836 1557560603 1348734091 1392561343 462937713 362938346 1686835687 79801046 1812202781 437866733 131412183 775084600 2050969454 324765098 922605425 1055324037 1041950642 1883759707 318639253
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (265005785679388545) 775084600 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (88097501454620419) 2050969454 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (69067523998401682) 324765098 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (321006481393906702) 922605425 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (15186217280409588) 1055324037 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (344863961827016654) 1041950642 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (83326469081125477) 1883759707 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (25007868294749065) 318639253 2147483647).mpr (by norm_num))
theorem SecondEncoder00N2_11Join : (word 2108309940 218768531 1784225316 909832546 1619697938 1044541100 2073068280 884085612) + (word 463802105 0 0 0 0 0 0 0) * (word 775084600 2050969454 324765098 922605425 1055324037 1041950642 1883759707 318639253) = (word 1294065449 1363372347 1483583726 1738482019 1309244604 1211976096 2145488245 1772063413) := by
  exact scalar_horner_cells 463802105 2108309940 218768531 1784225316 909832546 1619697938 1044541100 2073068280 884085612 775084600 2050969454 324765098 922605425 1055324037 1041950642 1883759707 318639253 1294065449 1363372347 1483583726 1738482019 1309244604 1211976096 2145488245 1772063413
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (359485871141392940) 1294065449 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (951243950274669201) 1363372347 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (150626737867156606) 1483583726 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (427906339109252171) 1738482019 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (489461511437395823) 1309244604 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (483258902110242510) 1211976096 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (873691719493851515) 2145488245 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (147785557161113177) 1772063413 2147483647).mpr (by norm_num))
theorem SecondEncoder00N2_11 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨11+16*j.val,by omega⟩) (word 190300978 0 0 0 0 0 0 0) = (word 1294065449 1363372347 1483583726 1738482019 1309244604 1211976096 2145488245 1772063413) := by
  rw [natural_eval_four (n := 1),SecondEncoder00Double4,SecondEncoder00Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 463802105 0 0 0 0 0 0 0)*b) SecondEncoder00N2_11Even SecondEncoder00N2_11Odd) SecondEncoder00N2_11Join
theorem SecondEncoder00N2_15Even : (word 1739234899 1697759587 959978287 1273913376 1086921205 2138272825 1925879882 1533915518) + (word 190300978 0 0 0 0 0 0 0) * (word 1773492390 1851153202 1624910221 909678176 2081799927 1049870639 1464528567 94345376) = (word 2070180051 1733016050 133875526 1022683378 460225950 1979356892 405792665 1153102569) := by
  exact scalar_horner_cells 190300978 1739234899 1697759587 959978287 1273913376 1086921205 2138272825 1925879882 1533915518 1773492390 1851153202 1624910221 909678176 2081799927 1049870639 1464528567 94345376 2070180051 1733016050 133875526 1022683378 460225950 1979356892 405792665 1153102569
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (337497338031792319) 2070180051 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (352276266466191143) 1733016050 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (309222005178474425) 133875526 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (173112647831969504) 1022683378 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (396168563195349811) 460225950 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (199791411513457767) 1979356892 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (278701220534918408) 405792665 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (17954018856493246) 1153102569 2147483647).mpr (by norm_num))
theorem SecondEncoder00N2_15Odd : (word 1640131817 189315871 550290793 1859592344 626169717 439822314 1890981756 859698715) + (word 190300978 0 0 0 0 0 0 0) * (word 32228253 2052381846 1573135816 1915509097 317914350 219372887 1175271043 1147703641) = (word 290835600 129187227 1361748999 1936239114 536946619 1590839559 1569370256 1957693535) := by
  exact scalar_horner_cells 190300978 1640131817 189315871 550290793 1859592344 626169717 439822314 1890981756 859698715 32228253 2052381846 1573135816 1915509097 317914350 219372887 1175271043 1147703641 290835600 129187227 1361748999 1936239114 536946619 1590839559 1569370256 1957693535
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (6133069705263251) 290835600 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (390570272712561259) 129187227 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (299369284861918841) 1361748999 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (364523256386589210) 1936239114 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (60499412351404017) 536946619 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (41746875382605800) 1590839559 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (223655230788961810) 1569370256 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (218409126196159613) 1957693535 2147483647).mpr (by norm_num))
theorem SecondEncoder00N2_15Join : (word 2070180051 1733016050 133875526 1022683378 460225950 1979356892 405792665 1153102569) + (word 463802105 0 0 0 0 0 0 0) * (word 290835600 129187227 1361748999 1936239114 536946619 1590839559 1569370256 1957693535) = (word 362200235 1100078248 1450663204 1986903797 673898526 327131709 985752736 1742136229) := by
  exact scalar_horner_cells 463802105 2070180051 1733016050 133875526 1022683378 460225950 1979356892 405792665 1153102569 290835600 129187227 1361748999 1936239114 536946619 1590839559 1569370256 1957693535 362200235 1100078248 1450663204 1986903797 673898526 327131709 985752736 1742136229
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (134890165559118051) 362200235 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (59917309554728885) 1100078248 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (631582052351718421) 1450663204 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (898031777879218348) 1986903797 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (249036972625058945) 673898526 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (737834738160828587) 327131709 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (727877228662981545) 985752736 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (907982383630993744) 1742136229 2147483647).mpr (by norm_num))
theorem SecondEncoder00N2_15 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨15+16*j.val,by omega⟩) (word 190300978 0 0 0 0 0 0 0) = (word 362200235 1100078248 1450663204 1986903797 673898526 327131709 985752736 1742136229) := by
  rw [natural_eval_four (n := 1),SecondEncoder00Double4,SecondEncoder00Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 463802105 0 0 0 0 0 0 0)*b) SecondEncoder00N2_15Even SecondEncoder00N2_15Odd) SecondEncoder00N2_15Join
theorem SecondEncoder00N1_3Even : (word 2137030899 1814338849 70422660 787099934 800309526 192915872 1129025087 1647916287) + (word 634644180 0 0 0 0 0 0 0) * (word 715311258 1690948092 1451257086 1040409096 1137103221 1027467728 1000225120 1750808463) = (word 871407538 1382816502 761485839 448148349 285147261 996110838 94224555 1449251337) := by
  exact scalar_horner_cells 634644180 2137030899 1814338849 70422660 787099934 800309526 192915872 1129025087 1647916287 715311258 1690948092 1451257086 1040409096 1137103221 1027467728 1000225120 1750808463 871407538 1382816502 761485839 448148349 285147261 996110838 94224555 1449251337
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (453968128915209339) 871407538 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1073150367084243409) 1382816502 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (921031863384082140) 761485839 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (660289578382561214) 448148349 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (721655942067213306) 285147261 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (652076413905938912) 996110838 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (634787052226826687) 94224555 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1111140402985611627) 1449251337 2147483647).mpr (by norm_num))
theorem SecondEncoder00N1_3Odd : (word 1294065449 1363372347 1483583726 1738482019 1309244604 1211976096 2145488245 1772063413) + (word 634644180 0 0 0 0 0 0 0) * (word 362200235 1100078248 1450663204 1986903797 673898526 327131709 985752736 1742136229) = (word 1506414264 1680198356 1127141468 67119605 830401914 683450009 162385357 281629349) := by
  exact scalar_horner_cells 634644180 1294065449 1363372347 1483583726 1738482019 1309244604 1211976096 2145488245 1772063413 362200235 1100078248 1450663204 1986903797 673898526 327131709 985752736 1742136229 1506414264 1680198356 1127141468 67119605 830401914 683450009 162385357 281629349
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (229868272431447749) 1506414264 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (698158259001168987) 1680198356 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (920654961042336446) 1127141468 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1260976932724433479) 67119605 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (427685778745723284) 830401914 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (207612236422279716) 683450009 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (625602238966964725) 162385357 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1105636620274060633) 281629349 2147483647).mpr (by norm_num))
theorem SecondEncoder00N1_3Join : (word 871407538 1382816502 761485839 448148349 285147261 996110838 94224555 1449251337) + (word 1234108317 0 0 0 0 0 0 0) * (word 1506414264 1680198356 1127141468 67119605 830401914 683450009 162385357 281629349) = (word 1596881510 298326675 2018019176 1573751255 2055264613 1246638552 930748903 425160250) := by
  exact scalar_horner_cells 1234108317 871407538 1382816502 761485839 448148349 285147261 996110838 94224555 1449251337 1506414264 1680198356 1127141468 67119605 830401914 683450009 162385357 281629349 1596881510 298326675 2018019176 1573751255 2055264613 1246638552 930748903 425160250
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1859078372921241226) 1596881510 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2073546766732143354) 298326675 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1391014660855875195) 2018019176 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (82832863212403134) 1573751255 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1024805908805265999) 2055264613 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (843451341356735691) 1246638552 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (200401119726938724) 930748903 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (347561123361446970) 425160250 2147483647).mpr (by norm_num))
theorem SecondEncoder00N1_3 : naturalEval (fun j : Fin 16 => FinalMessageValues ⟨3+4*j.val,by omega⟩) (word 634644180 0 0 0 0 0 0 0) = (word 1596881510 298326675 2018019176 1573751255 2055264613 1246638552 930748903 425160250) := by
  rw [natural_eval_four (n := 4),SecondEncoder00Double2,SecondEncoder00Twice2]
  have hl0 : laneCoefficients 4 0 (fun j : Fin 16 => FinalMessageValues ⟨3+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨3+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 3+4*(4*j.val+0) = 3+16*j.val
    omega
  rw [hl0]
  rw [SecondEncoder00N2_3]
  have hl1 : laneCoefficients 4 1 (fun j : Fin 16 => FinalMessageValues ⟨3+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨7+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 3+4*(4*j.val+1) = 7+16*j.val
    omega
  rw [hl1]
  rw [SecondEncoder00N2_7]
  have hl2 : laneCoefficients 4 2 (fun j : Fin 16 => FinalMessageValues ⟨3+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨11+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 3+4*(4*j.val+2) = 11+16*j.val
    omega
  rw [hl2]
  rw [SecondEncoder00N2_11]
  have hl3 : laneCoefficients 4 3 (fun j : Fin 16 => FinalMessageValues ⟨3+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨15+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 3+4*(4*j.val+3) = 15+16*j.val
    omega
  rw [hl3]
  rw [SecondEncoder00N2_15]
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1234108317 0 0 0 0 0 0 0)*b) SecondEncoder00N1_3Even SecondEncoder00N1_3Odd) SecondEncoder00N1_3Join
theorem SecondEncoder00N0_0Even : (word 1984414581 1437423583 1461307355 1628497784 347326727 218777657 426964653 1034726454) + (word 1403778369 0 0 0 0 0 0 0) * (word 271193107 244043265 173415403 1080416486 1094325720 498584000 287572399 1306747557) = (word 1919880060 1249955161 1030323832 1362863607 88496029 326523716 1364016933 938587669) := by
  exact scalar_horner_cells 1403778369 1984414581 1437423583 1461307355 1628497784 347326727 218777657 426964653 1034726454 271193107 244043265 173415403 1080416486 1094325720 498584000 287572399 1306747557 1919880060 1249955161 1030323832 1362863607 88496029 326523716 1364016933 938587669
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (380695019412917064) 1919880060 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (342582657944558368) 1249955161 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (243436793044125062) 1030323832 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1516665294186289118) 1362863607 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1536190774723677407) 88496029 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (699901434548273657) 326523716 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (403687913664601884) 1364016933 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1834383955294920987) 938587669 2147483647).mpr (by norm_num))
theorem SecondEncoder00N0_0Odd : (word 929381024 204510233 1729119558 1358551364 1349270855 2118073020 1481531023 754853407) + (word 1403778369 0 0 0 0 0 0 0) * (word 1596881510 298326675 2018019176 1573751255 2055264613 1246638552 930748903 425160250) = (word 1873800795 104769293 1412025817 1543694222 12335296 900211133 531216749 1207787950) := by
  exact scalar_horner_cells 1403778369 929381024 204510233 1729119558 1358551364 1349270855 2118073020 1481531023 754853407 1596881510 298326675 2018019176 1573751255 2055264613 1246638552 930748903 425160250 1873800795 104769293 1412025817 1543694222 12335296 900211133 531216749 1207787950
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2241667722523438214) 1873800795 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (418784533465203308) 104769293 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2832851669225123502) 1412025817 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2209197971314154459) 1543694222 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2885136007649827052) 12335296 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1750004235377154708) 900211133 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1306565178483410230) 531216749 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (596830763063485657) 1207787950 2147483647).mpr (by norm_num))
theorem SecondEncoder00N0_0Join : (word 1919880060 1249955161 1030323832 1362863607 88496029 326523716 1364016933 938587669) + (word 1492829992 0 0 0 0 0 0 0) * (word 1873800795 104769293 1412025817 1543694222 12335296 900211133 531216749 1207787950) = (word 45534200 388976976 996211071 609319471 1590644068 936657628 1433054058 1416526162) := by
  exact scalar_horner_cells 1492829992 1919880060 1249955161 1030323832 1362863607 88496029 326523716 1364016933 938587669 1873800795 104769293 1412025817 1543694222 12335296 900211133 531216749 1207787950 45534200 388976976 996211071 609319471 1590644068 936657628 1433054058 1416526162
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2797266027729323700) 45534200 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (156402744080990817) 388976976 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2107914490126227296) 996211071 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2304473034441569831) 609319471 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (18414499917493661) 1590644068 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1343862178801224652) 936657628 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (793016296523952941) 1433054058 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1803022076674784069) 1416526162 2147483647).mpr (by norm_num))
theorem SecondEncoder00N0_0 : naturalEval (fun j : Fin 64 => FinalMessageValues ⟨0+1*j.val,by omega⟩) (word 1403778369 0 0 0 0 0 0 0) = (word 45534200 388976976 996211071 609319471 1590644068 936657628 1433054058 1416526162) := by
  rw [natural_eval_four (n := 16),SecondEncoder00Double0,SecondEncoder00Twice0]
  have hl0 : laneCoefficients 16 0 (fun j : Fin 64 => FinalMessageValues ⟨0+1*j.val,by omega⟩) = (fun j : Fin 16 => FinalMessageValues ⟨0+4*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 0+1*(4*j.val+0) = 0+4*j.val
    omega
  rw [hl0]
  rw [SecondEncoder00N1_0]
  have hl1 : laneCoefficients 16 1 (fun j : Fin 64 => FinalMessageValues ⟨0+1*j.val,by omega⟩) = (fun j : Fin 16 => FinalMessageValues ⟨1+4*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 0+1*(4*j.val+1) = 1+4*j.val
    omega
  rw [hl1]
  rw [SecondEncoder00N1_1]
  have hl2 : laneCoefficients 16 2 (fun j : Fin 64 => FinalMessageValues ⟨0+1*j.val,by omega⟩) = (fun j : Fin 16 => FinalMessageValues ⟨2+4*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 0+1*(4*j.val+2) = 2+4*j.val
    omega
  rw [hl2]
  rw [SecondEncoder00N1_2]
  have hl3 : laneCoefficients 16 3 (fun j : Fin 64 => FinalMessageValues ⟨0+1*j.val,by omega⟩) = (fun j : Fin 16 => FinalMessageValues ⟨3+4*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 0+1*(4*j.val+3) = 3+4*j.val
    omega
  rw [hl3]
  rw [SecondEncoder00N1_3]
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1492829992 0 0 0 0 0 0 0)*b) SecondEncoder00N0_0Even SecondEncoder00N0_0Odd) SecondEncoder00N0_0Join
theorem SecondEncoder00Actual : ConcreteProjection.secondEncoder FinalMessageValues
    (parentIndex (pinnedQueries ⟨0,by omega⟩)) = Second00Value := by
  unfold ConcreteProjection.secondEncoder
  change naturalEval FinalMessageValues (algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (AspisV5FriReleasedLineGeometry.storedLine16X ⟨11053,by omega⟩)) = _
  rw [SecondEncoder00X]
  rw [show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (1403778369:ZMod AspisCircleGroupOrder.P) = (word 1403778369 0 0 0 0 0 0 0) from embedded_scalar_word 1403778369,Second00Value]
  simpa only [Nat.one_mul,Nat.zero_add] using SecondEncoder00N0_0
#print axioms SecondEncoder00X
#print axioms SecondEncoder00Actual
end AspisRefine.PinnedArithmetic
