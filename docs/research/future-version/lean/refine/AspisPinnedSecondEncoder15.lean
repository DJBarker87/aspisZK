import AspisPinnedSecondEncoder14
import AspisPinnedNaturalEvalCells
import AspisPinnedScalarHornerCells
import R1NaturalEmbedding
import AspisPinnedFinalCoordinates
import AspisPinnedSecondValue15
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AspisR1 AspisCircleTensorBinding AspisCircleGroupOrder
open AspisRefine.Pinned
attribute [local irreducible] naturalEval FinalMessageValues word
theorem CirclePower1374330880 : (g^(1374330880:Nat)).val = (727907728,673627074) := by
  exact circle_power_even 687165440 367815756 2111655399 727907728 673627074 CirclePower687165440 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-4323800093763997665) 727907728 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1553400253989333288) 673627074 2147483647).mpr (by norm_num))
theorem SecondEncoder15X : AspisV5FriReleasedLineGeometry.storedLine16X ⟨43973,by omega⟩ = (727907728:ZMod AspisCircleGroupOrder.P) := by
  unfold AspisV5FriReleasedLineGeometry.storedLine16X AspisV5FriReleasedLineGeometry.storedLine16Point AspisV5FriReleasedLineGeometry.line16Point
  change AspisCircleGroupOrder.X (g^(1374330880:Int)) = _
  exact circle_nat_coordinate 1374330880 727907728 673627074 CirclePower1374330880
theorem SecondEncoder15Double0 : doubledFactor ((word 727907728 0 0 0 0 0 0 0)) 1 = (word 406159317 0 0 0 0 0 0 0) := by
  have h : doubledFactor (727907728 : ZMod AspisCircleGroupOrder.P) 1 = 406159317 := doubled_cell _ _ (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1059699320964243967) 406159317 2147483647).mpr (by norm_num))
  have hm := congrArg (algebraMap (ZMod AspisCircleGroupOrder.P) WideExact) h
  rw [NaturalEmbedding.map_doubledFactor] at hm
  rw [show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (727907728:ZMod AspisCircleGroupOrder.P) = (word 727907728 0 0 0 0 0 0 0) from embedded_scalar_word 727907728,show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (406159317:ZMod AspisCircleGroupOrder.P) = (word 406159317 0 0 0 0 0 0 0) from embedded_scalar_word 406159317] at hm
  exact hm
theorem SecondEncoder15Double1 : doubledFactor ((word 406159317 0 0 0 0 0 0 0)) 1 = (word 1161190153 0 0 0 0 0 0 0) := by
  have h : doubledFactor (406159317 : ZMod AspisCircleGroupOrder.P) 1 = 1161190153 := doubled_cell _ _ (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (329930781571812977) 1161190153 2147483647).mpr (by norm_num))
  have hm := congrArg (algebraMap (ZMod AspisCircleGroupOrder.P) WideExact) h
  rw [NaturalEmbedding.map_doubledFactor] at hm
  rw [show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (406159317:ZMod AspisCircleGroupOrder.P) = (word 406159317 0 0 0 0 0 0 0) from embedded_scalar_word 406159317,show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (1161190153:ZMod AspisCircleGroupOrder.P) = (word 1161190153 0 0 0 0 0 0 0) from embedded_scalar_word 1161190153] at hm
  exact hm
theorem SecondEncoder15Double2 : doubledFactor ((word 1161190153 0 0 0 0 0 0 0)) 1 = (word 254816023 0 0 0 0 0 0 0) := by
  have h : doubledFactor (1161190153 : ZMod AspisCircleGroupOrder.P) 1 = 254816023 := doubled_cell _ _ (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2696725142848326817) 254816023 2147483647).mpr (by norm_num))
  have hm := congrArg (algebraMap (ZMod AspisCircleGroupOrder.P) WideExact) h
  rw [NaturalEmbedding.map_doubledFactor] at hm
  rw [show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (1161190153:ZMod AspisCircleGroupOrder.P) = (word 1161190153 0 0 0 0 0 0 0) from embedded_scalar_word 1161190153,show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (254816023:ZMod AspisCircleGroupOrder.P) = (word 254816023 0 0 0 0 0 0 0) from embedded_scalar_word 254816023] at hm
  exact hm
theorem SecondEncoder15Double3 : doubledFactor ((word 254816023 0 0 0 0 0 0 0)) 1 = (word 1244504698 0 0 0 0 0 0 0) := by
  have h : doubledFactor (254816023 : ZMod AspisCircleGroupOrder.P) 1 = 1244504698 := doubled_cell _ _ (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (129862411155073057) 1244504698 2147483647).mpr (by norm_num))
  have hm := congrArg (algebraMap (ZMod AspisCircleGroupOrder.P) WideExact) h
  rw [NaturalEmbedding.map_doubledFactor] at hm
  rw [show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (254816023:ZMod AspisCircleGroupOrder.P) = (word 254816023 0 0 0 0 0 0 0) from embedded_scalar_word 254816023,show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (1244504698:ZMod AspisCircleGroupOrder.P) = (word 1244504698 0 0 0 0 0 0 0) from embedded_scalar_word 1244504698] at hm
  exact hm
theorem SecondEncoder15Double4 : doubledFactor ((word 1244504698 0 0 0 0 0 0 0)) 1 = (word 1912532107 0 0 0 0 0 0 0) := by
  have h : doubledFactor (1244504698 : ZMod AspisCircleGroupOrder.P) 1 = 1912532107 := doubled_cell _ _ (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3097583886688142407) 1912532107 2147483647).mpr (by norm_num))
  have hm := congrArg (algebraMap (ZMod AspisCircleGroupOrder.P) WideExact) h
  rw [NaturalEmbedding.map_doubledFactor] at hm
  rw [show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (1244504698:ZMod AspisCircleGroupOrder.P) = (word 1244504698 0 0 0 0 0 0 0) from embedded_scalar_word 1244504698,show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (1912532107:ZMod AspisCircleGroupOrder.P) = (word 1912532107 0 0 0 0 0 0 0) from embedded_scalar_word 1912532107] at hm
  exact hm
theorem SecondEncoder15Double5 : doubledFactor ((word 1912532107 0 0 0 0 0 0 0)) 1 = (word 869618086 0 0 0 0 0 0 0) := by
  have h : doubledFactor (1912532107 : ZMod AspisCircleGroupOrder.P) 1 = 869618086 := doubled_cell _ _ (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (7315558120611718897) 869618086 2147483647).mpr (by norm_num))
  have hm := congrArg (algebraMap (ZMod AspisCircleGroupOrder.P) WideExact) h
  rw [NaturalEmbedding.map_doubledFactor] at hm
  rw [show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (1912532107:ZMod AspisCircleGroupOrder.P) = (word 1912532107 0 0 0 0 0 0 0) from embedded_scalar_word 1912532107,show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (869618086:ZMod AspisCircleGroupOrder.P) = (word 869618086 0 0 0 0 0 0 0) from embedded_scalar_word 869618086] at hm
  exact hm
theorem SecondEncoder15Twice0 : doubledFactor (word 727907728 0 0 0 0 0 0 0) 2 = (word 1161190153 0 0 0 0 0 0 0) := by
  rw [show (2:Nat) = 1+1 from rfl,AspisV5FriNaturalBasisRadix4.doubledFactor_add,SecondEncoder15Double0,SecondEncoder15Double1]
theorem SecondEncoder15Twice2 : doubledFactor (word 1161190153 0 0 0 0 0 0 0) 2 = (word 1244504698 0 0 0 0 0 0 0) := by
  rw [show (2:Nat) = 1+1 from rfl,AspisV5FriNaturalBasisRadix4.doubledFactor_add,SecondEncoder15Double2,SecondEncoder15Double3]
theorem SecondEncoder15Twice4 : doubledFactor (word 1244504698 0 0 0 0 0 0 0) 2 = (word 869618086 0 0 0 0 0 0 0) := by
  rw [show (2:Nat) = 1+1 from rfl,AspisV5FriNaturalBasisRadix4.doubledFactor_add,SecondEncoder15Double4,SecondEncoder15Double5]
theorem SecondEncoder15N2_0Even : (word 1213667367 813612957 1407149891 1066313972 1402109752 1212378485 230946242 1892204200) + (word 1244504698 0 0 0 0 0 0 0) * (word 751593879 808070751 1584866399 35810466 1361495387 1063123509 215986458 1841095909) = (word 1276386787 244155818 1327262044 2053872581 922123091 1701585111 1803073924 1937773011) := by
  exact scalar_horner_cells 1244504698 1213667367 813612957 1407149891 1066313972 1402109752 1212378485 230946242 1892204200 751593879 808070751 1584866399 35810466 1361495387 1063123509 215986458 1841095909 1276386787 244155818 1327262044 2053872581 922123091 1701585111 1803073924 1937773011
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (935362114617210909) 1276386787 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1005647846749501155) 244155818 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1972373680664992393) 1327262044 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (44566294240883240) 2053872581 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1694387406828937878) 922123091 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1323062202717123767) 1701585111 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (268796161916325926) 1803073924 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2291252510111284682) 1937773011 2147483647).mpr (by norm_num))
theorem SecondEncoder15N2_0Odd : (word 965491571 1577915901 90082722 1860944331 981936563 583530391 400888017 390354927) + (word 1244504698 0 0 0 0 0 0 0) * (word 1302875526 934732730 698845500 1146617063 597313715 1779758593 1722077052 1102277409) = (word 1180628447 323807566 1941807446 286962119 1848113271 974702160 1510230552 1970302481) := by
  exact scalar_horner_cells 1244504698 965491571 1577915901 90082722 1860944331 981936563 583530391 400888017 390354927 1302875526 934732730 698845500 1146617063 597313715 1779758593 1722077052 1102277409 1180628447 323807566 1941807446 286962119 1848113271 974702160 1510230552 1970302481
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1621434713981712719) 1180628447 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1163279275437281441) 323807566 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (869716508016241722) 1941807446 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1426970323571406305) 286962119 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (743359725479269633) 1848113271 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2214917930877900305) 974702160 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2143132981932878313) 1510230552 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1371789414390122409) 1970302481 2147483647).mpr (by norm_num))
theorem SecondEncoder15N2_0Join : (word 1276386787 244155818 1327262044 2053872581 922123091 1701585111 1803073924 1937773011) + (word 1912532107 0 0 0 0 0 0 0) * (word 1180628447 323807566 1941807446 286962119 1848113271 974702160 1510230552 1970302481) = (word 758852995 1794666820 1748383148 695941209 1323615276 248455649 739648723 2071504475) := by
  exact scalar_horner_cells 1912532107 1276386787 244155818 1327262044 2053872581 922123091 1701585111 1803073924 1937773011 1180628447 323807566 1941807446 286962119 1848113271 974702160 1510230552 1970302481 758852995 1794666820 1748383148 695941209 1323615276 248455649 739648723 2071504475
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2257989812601434616) 758852995 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (619292366708677380) 1794666820 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3713769087413930766) 1748383148 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (548824268134127314) 695941209 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3534575969082415088) 1323615276 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1864149177463836231) 248455649 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2888364421475406988) 739648723 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3768266757352030478) 2071504475 2147483647).mpr (by norm_num))
theorem SecondEncoder15N2_0 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨0+16*j.val,by omega⟩) (word 1244504698 0 0 0 0 0 0 0) = (word 758852995 1794666820 1748383148 695941209 1323615276 248455649 739648723 2071504475) := by
  rw [natural_eval_four (n := 1),SecondEncoder15Double4,SecondEncoder15Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1912532107 0 0 0 0 0 0 0)*b) SecondEncoder15N2_0Even SecondEncoder15N2_0Odd) SecondEncoder15N2_0Join
theorem SecondEncoder15N2_4Even : (word 826798254 1904578664 1291927052 1994897758 289426841 727445281 869799204 1927009626) + (word 1244504698 0 0 0 0 0 0 0) * (word 1427230089 1648723266 2446663 1517011596 2000549500 628428508 932028528 208088860) = (word 1815491849 2122846229 39023231 509710649 195596886 1659716419 12523924 250876916) := by
  exact scalar_horner_cells 1244504698 826798254 1904578664 1291927052 1994897758 289426841 727445281 869799204 1927009626 1427230089 1648723266 2446663 1517011596 2000549500 628428508 932028528 208088860 1815491849 2122846229 39023231 509710649 195596886 1659716419 12523924 250876916
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1776194551714256376) 1815491849 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2051843852143482332) 2122846229 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3044884889849826) 39023231 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1887928060137375766) 509710649 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2489693251620977841) 195596886 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (782082231290575865) 1659716419 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1159913882635823748) 12523924 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (258967565798473906) 250876916 2147483647).mpr (by norm_num))
theorem SecondEncoder15N2_4Odd : (word 97059888 1029978200 684868367 976842103 2067396965 1332387641 1084141282 1404862811) + (word 1244504698 0 0 0 0 0 0 0) * (word 1258828241 1939959230 1850357758 1336006516 73321534 1793716322 799233515 500617635) = (word 1315930294 2033012189 858777745 758871881 1662314469 540315355 1958658160 95904674) := by
  exact scalar_horner_cells 1244504698 97059888 1029978200 684868367 976842103 2067396965 1332387641 1084141282 1404862811 1258828241 1939959230 1850357758 1336006516 73321534 1793716322 799233515 500617635 1315930294 2033012189 858777745 758871881 1662314469 540315355 1958658160 95904674
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1566617659996636106) 1315930294 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2414288376693440740) 2033012189 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2302778923496615451) 858777745 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1662666386697454271) 758871881 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (91248995594963697) 1662314469 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2232288390940668397) 540315355 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (994649865300694752) 1958658160 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (623021000064012041) 95904674 2147483647).mpr (by norm_num))
theorem SecondEncoder15N2_4Join : (word 1815491849 2122846229 39023231 509710649 195596886 1659716419 12523924 250876916) + (word 1912532107 0 0 0 0 0 0 0) * (word 1315930294 2033012189 858777745 758871881 1662314469 540315355 1958658160 95904674) = (word 500663731 1209690024 1714463283 995702466 540893436 1478574617 80854668 456379737) := by
  exact scalar_horner_cells 1912532107 1815491849 2122846229 39023231 509710649 195596886 1659716419 12523924 250876916 1315930294 2033012189 858777745 758871881 1662314469 540315355 1958658160 95904674 500663731 1209690024 1714463283 995702466 540893436 1478574617 80854668 456379737
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2516758939664441307) 500663731 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3888201087507698452) 1209690024 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1642440010128581946) 1714463283 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1451366838021693916) 995702466 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3179229794088753069) 540893436 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1033370466002319404) 1478574617 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3745996617650067044) 80854668 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (183420768487245034) 456379737 2147483647).mpr (by norm_num))
theorem SecondEncoder15N2_4 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨4+16*j.val,by omega⟩) (word 1244504698 0 0 0 0 0 0 0) = (word 500663731 1209690024 1714463283 995702466 540893436 1478574617 80854668 456379737) := by
  rw [natural_eval_four (n := 1),SecondEncoder15Double4,SecondEncoder15Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1912532107 0 0 0 0 0 0 0)*b) SecondEncoder15N2_4Even SecondEncoder15N2_4Odd) SecondEncoder15N2_4Join
theorem SecondEncoder15N2_8Even : (word 40985726 2077261552 815186184 1221210842 1266598038 1679999064 600855812 1700107522) + (word 1244504698 0 0 0 0 0 0 0) * (word 2032020984 1186504707 368739285 347985122 1258351098 1129109443 119468654 1066674864) = (word 1588780443 747739534 2090076345 397921970 778549894 160588917 191883139 2059247707) := by
  exact scalar_horner_cells 1244504698 40985726 2077261552 815186184 1221210842 1266598038 1679999064 600855812 1700107522 2032020984 1186504707 368739285 347985122 1258351098 1129109443 119468654 1066674864 1588780443 747739534 2090076345 397921970 778549894 160588917 191883139 2059247707
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2528859661063568558) 1588780443 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1476610684137875038) 747739534 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (458897773334847114) 2090076345 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (433069120384313998) 397921970 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1566023854461056442) 778549894 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1405182008049662278) 160588917 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (148679301767592304) 191883139 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1327481881186618594) 2059247707 2147483647).mpr (by norm_num))
theorem SecondEncoder15N2_8Odd : (word 304505542 569595373 1126667917 1742760777 2052679802 970299213 2121408984 1852620772) + (word 1244504698 0 0 0 0 0 0 0) * (word 750890526 2056811945 1172644005 256225607 1486534926 1124832238 110081123 294948549) = (word 1473791650 1490105268 679735637 26907008 1677688576 1957120875 1716070953 1717738203) := by
  exact scalar_horner_cells 1244504698 304505542 569595373 1126667917 1742760777 2052679802 970299213 2121408984 1852620772 750890526 2056811945 1172644005 256225607 1486534926 1124832238 110081123 294948549 1473791650 1490105268 679735637 26907008 1677688576 1957120875 1716070953 1717738203
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (934486787595196690) 1473791650 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2559712129024612983) 1490105268 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1459360974430703407) 679735637 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (318873973402162463) 26907008 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1849999701200762150) 1677688576 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1399859005623153337) 1957120875 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (136996476856024838) 1716070953 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (367064856751403974) 1717738203 2147483647).mpr (by norm_num))
theorem SecondEncoder15N2_8Join : (word 1588780443 747739534 2090076345 397921970 778549894 160588917 191883139 2059247707) + (word 1912532107 0 0 0 0 0 0 0) * (word 1473791650 1490105268 679735637 26907008 1677688576 1957120875 1716070953 1717738203) = (word 1463185775 1367617332 975018400 1395946836 1581540720 285015984 1355670836 612536027) := by
  exact scalar_horner_cells 1912532107 1588780443 747739534 2090076345 397921970 778549894 160588917 191883139 2059247707 1473791650 1490105268 679735637 26907008 1677688576 1957120875 1716070953 1717738203 1463185775 1367617332 975018400 1395946836 1581540720 285015984 1355670836 612536027
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2818673851242286993) 1463185775 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2849874168607579210) 1367617332 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1300016232124673504) 975018400 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (51460517101227826) 1395946836 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3208633267925659526) 1581540720 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3743056510878022542) 285015984 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3282040795694471110) 1355670836 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3285229466717231428) 612536027 2147483647).mpr (by norm_num))
theorem SecondEncoder15N2_8 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨8+16*j.val,by omega⟩) (word 1244504698 0 0 0 0 0 0 0) = (word 1463185775 1367617332 975018400 1395946836 1581540720 285015984 1355670836 612536027) := by
  rw [natural_eval_four (n := 1),SecondEncoder15Double4,SecondEncoder15Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1912532107 0 0 0 0 0 0 0)*b) SecondEncoder15N2_8Even SecondEncoder15N2_8Odd) SecondEncoder15N2_8Join
theorem SecondEncoder15N2_12Even : (word 791729310 1099013888 1545474896 546014370 1055382302 600854957 2017071000 1058194325) + (word 1244504698 0 0 0 0 0 0 0) * (word 770888467 789102194 1194338439 133011904 1639320894 179525265 1889270345 1780791738) = (word 1903375716 1031559221 296946272 1315601053 2089909338 1639961460 822663900 961547582) := by
  exact scalar_horner_cells 1244504698 791729310 1099013888 1545474896 546014370 1055382302 600854957 2017071000 1058194325 770888467 789102194 1194338439 133011904 1639320894 179525265 1889270345 1780791738 1903375716 1031559221 296946272 1315601053 2089909338 1639961460 822663900 961547582
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (959374319607247276) 1903375716 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (982041388734121300) 1031559221 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1486359799882961318) 296946272 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (165533939963939362) 1315601053 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2040142555167942314) 2089909338 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (223420036303049927) 1639961460 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2351205822161651810) 822663900 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2216203685158779449) 961547582 2147483647).mpr (by norm_num))
theorem SecondEncoder15N2_12Odd : (word 878102572 1824698862 588449883 976673936 1935660151 432607327 1589278674 1719400223) + (word 1244504698 0 0 0 0 0 0 0) * (word 1048225283 566912653 422006833 857647012 404532783 1625677519 1380713545 1934286288) = (word 1217657345 2021317238 1371468753 2052881229 1501610561 1994304932 1009843783 417836839) := by
  exact scalar_horner_cells 1244504698 878102572 1824698862 588449883 976673936 1935660151 432607327 1589278674 1719400223 1048225283 566912653 422006833 857647012 404532783 1625677519 1380713545 1934286288 1217657345 2021317238 1371468753 2052881229 1501610561 1994304932 1009843783 417836839
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1304521290133982106) 1217657345 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (705525461838842656) 2021317238 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (525189486845051317) 1371468753 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1067345736636336312) 2052881229 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (503442950874174685) 1501610561 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2023163310261091589) 1994304932 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1718304494934013084) 1009843783 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2407228374412381247) 417836839 2147483647).mpr (by norm_num))
theorem SecondEncoder15N2_12Join : (word 1903375716 1031559221 296946272 1315601053 2089909338 1639961460 822663900 961547582) + (word 1912532107 0 0 0 0 0 0 0) * (word 1217657345 2021317238 1371468753 2052881229 1501610561 1994304932 1009843783 417836839) = (word 48631401 737551763 1884387862 1084997611 96652812 1263574616 1629061208 1786002897) := by
  exact scalar_horner_cells 1912532107 1903375716 1031559221 296946272 1315601053 2089909338 1639961460 822663900 961547582 1217657345 2021317238 1371468753 2052881229 1501610561 1994304932 1009843783 417836839 48631401 737551763 1884387862 1084997611 96652812 1263574616 1629061208 1786002897
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2328808769540251631) 48631401 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3865834117139119687) 737551763 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2622978024156698843) 1884387862 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3926201263635720556) 1084997611 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2871878412212691365) 96652812 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3814172215238413184) 1263574616 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1931358658864504681) 1629061208 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (799126371036437355) 1786002897 2147483647).mpr (by norm_num))
theorem SecondEncoder15N2_12 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨12+16*j.val,by omega⟩) (word 1244504698 0 0 0 0 0 0 0) = (word 48631401 737551763 1884387862 1084997611 96652812 1263574616 1629061208 1786002897) := by
  rw [natural_eval_four (n := 1),SecondEncoder15Double4,SecondEncoder15Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1912532107 0 0 0 0 0 0 0)*b) SecondEncoder15N2_12Even SecondEncoder15N2_12Odd) SecondEncoder15N2_12Join
theorem SecondEncoder15N1_0Even : (word 758852995 1794666820 1748383148 695941209 1323615276 248455649 739648723 2071504475) + (word 1161190153 0 0 0 0 0 0 0) * (word 500663731 1209690024 1714463283 995702466 540893436 1478574617 80854668 456379737) = (word 1496996870 590063737 1989650201 1830315656 891127843 1483125273 1448392800 918879074) := by
  exact scalar_horner_cells 1161190153 758852995 1794666820 1748383148 695941209 1323615276 248455649 739648723 2071504475 500663731 1209690024 1714463283 995702466 540893436 1478574617 80854668 456379737 1496996870 590063737 1989650201 1830315656 891127843 1483125273 1448392800 918879074
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (581365795160293838) 1496996870 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1404680145845800492) 590063737 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1990817883648035447) 1989650201 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1156199899532958507) 1830315656 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (628080133029150984) 891127843 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1716906285984602050) 1483125273 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (93887645045332927) 1448392800 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (529943658704634236) 918879074 2147483647).mpr (by norm_num))
theorem SecondEncoder15N1_0Odd : (word 1463185775 1367617332 975018400 1395946836 1581540720 285015984 1355670836 612536027) + (word 1161190153 0 0 0 0 0 0 0) * (word 48631401 737551763 1884387862 1084997611 96652812 1263574616 1629061208 1786002897) = (word 287540483 5119421 247485560 469813632 117529911 644172215 1248045901 1295508551) := by
  exact scalar_horner_cells 1161190153 1463185775 1367617332 975018400 1395946836 1581540720 285015984 1355670836 612536027 48631401 737551763 1884387862 1084997611 96652812 1263574616 1629061208 1786002897 287540483 5119421 247485560 469813632 117529911 644172215 1248045901 1295508551
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (56470305430980128) 287540483 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (856437845891007071) 5119421 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2188132630762141286) 247485560 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1259888543317671319) 469813632 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (112232295135700956) 117529911 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1467250401964972232) 644172215 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1891649834719555660) 1248045901 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2073888977838409268) 1295508551 2147483647).mpr (by norm_num))
theorem SecondEncoder15N1_0Join : (word 1496996870 590063737 1989650201 1830315656 891127843 1483125273 1448392800 918879074) + (word 254816023 0 0 0 0 0 0 0) * (word 287540483 5119421 247485560 469813632 117529911 644172215 1248045901 1295508551) = (word 141523330 673139800 2040618324 1635492670 1249824023 1944534345 2080370204 1764566241) := by
  exact scalar_horner_cells 254816023 1496996870 590063737 1989650201 1830315656 891127843 1483125273 1448392800 918879074 287540483 5119421 247485560 469813632 117529911 644172215 1248045901 1295508551 141523330 673139800 2040618324 1635492670 1249824023 1944534345 2080370204 1764566241
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (73269923826555979) 141523330 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1304511089346420) 673139800 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (63063288138778081) 2040618324 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (119716043087741192) 1635492670 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (29948505395691796) 1249824023 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (164145403436526218) 1944534345 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (318022094462664523) 2080370204 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (330116337647191747) 1764566241 2147483647).mpr (by norm_num))
theorem SecondEncoder15N1_0 : naturalEval (fun j : Fin 16 => FinalMessageValues ⟨0+4*j.val,by omega⟩) (word 1161190153 0 0 0 0 0 0 0) = (word 141523330 673139800 2040618324 1635492670 1249824023 1944534345 2080370204 1764566241) := by
  rw [natural_eval_four (n := 4),SecondEncoder15Double2,SecondEncoder15Twice2]
  have hl0 : laneCoefficients 4 0 (fun j : Fin 16 => FinalMessageValues ⟨0+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨0+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 0+4*(4*j.val+0) = 0+16*j.val
    omega
  rw [hl0]
  rw [SecondEncoder15N2_0]
  have hl1 : laneCoefficients 4 1 (fun j : Fin 16 => FinalMessageValues ⟨0+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨4+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 0+4*(4*j.val+1) = 4+16*j.val
    omega
  rw [hl1]
  rw [SecondEncoder15N2_4]
  have hl2 : laneCoefficients 4 2 (fun j : Fin 16 => FinalMessageValues ⟨0+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨8+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 0+4*(4*j.val+2) = 8+16*j.val
    omega
  rw [hl2]
  rw [SecondEncoder15N2_8]
  have hl3 : laneCoefficients 4 3 (fun j : Fin 16 => FinalMessageValues ⟨0+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨12+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 0+4*(4*j.val+3) = 12+16*j.val
    omega
  rw [hl3]
  rw [SecondEncoder15N2_12]
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 254816023 0 0 0 0 0 0 0)*b) SecondEncoder15N1_0Even SecondEncoder15N1_0Odd) SecondEncoder15N1_0Join
theorem SecondEncoder15N2_1Even : (word 2002895451 953660078 557004559 920382345 1892417994 1292801089 1711431510 1448758410) + (word 1244504698 0 0 0 0 0 0 0) * (word 1240286347 673037698 1145852876 1041509897 748559103 1277064078 817980808 343424958) = (word 1025173883 604620178 1426765888 1730828885 1340640548 1623474191 1234567866 1547811378) := by
  exact scalar_horner_cells 1244504698 2002895451 953660078 557004559 920382345 1892417994 1292801089 1711431510 1448758410 1240286347 673037698 1145852876 1041509897 748559103 1277064078 817980808 343424958 1025173883 604620178 1426765888 1730828885 1340640548 1623474191 1234567866 1547811378
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1543542187709653657) 1025173883 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (837598578045765282) 604620178 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1426019287955816007) 1426765888 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1296163960750378451) 1730828885 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (931585322306583888) 1340640548 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1589312246010839533) 1623474191 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1017980960141267494) 1234567866 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (427393975090211094) 1547811378 2147483647).mpr (by norm_num))
theorem SecondEncoder15N2_1Odd : (word 1472111981 135957766 700456534 1921974776 1274128909 1677442717 949319292 707987642) + (word 1244504698 0 0 0 0 0 0 0) * (word 586924800 1377695922 325141626 1964622932 1501305823 1360114342 938685863 1726292752) = (word 811964692 2091143270 1276975324 498360117 180926377 1268846626 523781021 956761546) := by
  exact scalar_horner_cells 1244504698 1472111981 135957766 700456534 1921974776 1274128909 1677442717 949319292 707987642 586924800 1377695922 325141626 1964622932 1501305823 1360114342 938685863 1726292752 811964692 2091143270 1276975324 498360117 180926377 1268846626 523781021 956761546
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (730430672444822381) 811964692 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1714549047480399322) 2091143270 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (404640281772815482) 1276975324 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2444982470594509312) 498360117 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1868382151132385363) 180926377 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1692668690113621433) 1268846626 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1168198967399003666) 523781021 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2148379440695336538) 956761546 2147483647).mpr (by norm_num))
theorem SecondEncoder15N2_1Join : (word 1025173883 604620178 1426765888 1730828885 1340640548 1623474191 1234567866 1547811378) + (word 1912532107 0 0 0 0 0 0 0) * (word 811964692 2091143270 1276975324 498360117 180926377 1268846626 523781021 956761546) = (word 240487303 93634645 97734157 1172917499 276610629 858663459 436948482 1738399055) := by
  exact scalar_horner_cells 1912532107 1025173883 604620178 1426765888 1730828885 1340640548 1623474191 1234567866 1547811378 811964692 2091143270 1276975324 498360117 180926377 1268846626 523781021 956761546 240487303 93634645 97734157 1172917499 276610629 858663459 436948482 1738399055
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1552908544225539927) 240487303 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3999378644816590068) 93634645 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2442256308423493556) 97734157 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (953129726341605404) 1172917499 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (346027506356326887) 276610629 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2426709912707095173) 858663459 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1001748020934309113) 436948482 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1829837177015768800) 1738399055 2147483647).mpr (by norm_num))
theorem SecondEncoder15N2_1 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨1+16*j.val,by omega⟩) (word 1244504698 0 0 0 0 0 0 0) = (word 240487303 93634645 97734157 1172917499 276610629 858663459 436948482 1738399055) := by
  rw [natural_eval_four (n := 1),SecondEncoder15Double4,SecondEncoder15Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1912532107 0 0 0 0 0 0 0)*b) SecondEncoder15N2_1Even SecondEncoder15N2_1Odd) SecondEncoder15N2_1Join
theorem SecondEncoder15N2_5Even : (word 701766016 1786921711 929497062 45896138 1452004862 952601227 536486153 158584055) + (word 1244504698 0 0 0 0 0 0 0) * (word 1365805159 507202732 734531367 1262848629 1131543424 67322234 1552721576 1738479331) = (word 188661128 487240820 932129575 934175126 2023399955 2055815878 1302473823 2008303062) := by
  exact scalar_horner_cells 1244504698 701766016 1786921711 929497062 45896138 1452004862 952601227 536486153 158584055 1365805159 507202732 734531367 1262848629 1131543424 67322234 1552721576 1738479331 188661128 487240820 932129575 934175126 2023399955 2055815878 1302473823 2008303062
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1699750937629902998) 188661128 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (631216184599356647) 487240820 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (914127737989359228) 932129575 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1571621051699255180) 934175126 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1408211108611010814) 2023399955 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (83782837445456559) 2055815878 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1932369296554450201) 1302473823 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2163545694963981093) 2008303062 2147483647).mpr (by norm_num))
theorem SecondEncoder15N2_5Odd : (word 1699573066 1829985965 1037842756 1048156995 495356252 1641777978 2106411162 827264285) + (word 1244504698 0 0 0 0 0 0 0) * (word 1580943388 847150595 933493053 1665921149 192178774 494935171 1063671361 2136126097) = (word 1287086279 719549318 397491380 1079877275 1376585033 1964219552 252856807 1258167332) := by
  exact scalar_horner_cells 1244504698 1699573066 1829985965 1037842756 1048156995 495356252 1641777978 2106411162 827264285 1580943388 847150595 933493053 1665921149 192178774 494935171 1063671361 2136126097 1287086279 719549318 397491380 1079877275 1376585033 1964219552 252856807 1258167332
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1967491475337609890) 1287086279 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1054282897220981275) 719549318 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1161736491046705750) 397491380 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2073246697476214997) 1079877275 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (239167387594236504) 1376585033 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (615949147156711336) 1964219552 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1323744007998965140) 252856807 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2658418964064167991) 1258167332 2147483647).mpr (by norm_num))
theorem SecondEncoder15N2_5Join : (word 188661128 487240820 932129575 934175126 2023399955 2055815878 1302473823 2008303062) + (word 1912532107 0 0 0 0 0 0 0) * (word 1287086279 719549318 397491380 1079877275 1376585033 1964219552 252856807 1258167332) = (word 1624009390 3157198 1014151159 2060925565 1192015065 261572915 810510895 69233937) := by
  exact scalar_horner_cells 1912532107 188661128 487240820 932129575 934175126 2023399955 2055815878 1302473823 2008303062 1287086279 719549318 397491380 1079877275 1376585033 1964219552 252856807 1258167332 1624009390 3157198 1014151159 2060925565 1192015065 261572915 810510895 69233937
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2461593833255320981) 1624009390 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1376161173732193846) 3157198 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (760215027437867235) 1014151159 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2065299960991343551) 2060925565 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2632763075651554486) 1192015065 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3756632960452971942) 261572915 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (483596763163476172) 810510895 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2406285420436831586) 69233937 2147483647).mpr (by norm_num))
theorem SecondEncoder15N2_5 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨5+16*j.val,by omega⟩) (word 1244504698 0 0 0 0 0 0 0) = (word 1624009390 3157198 1014151159 2060925565 1192015065 261572915 810510895 69233937) := by
  rw [natural_eval_four (n := 1),SecondEncoder15Double4,SecondEncoder15Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1912532107 0 0 0 0 0 0 0)*b) SecondEncoder15N2_5Even SecondEncoder15N2_5Odd) SecondEncoder15N2_5Join
theorem SecondEncoder15N2_9Even : (word 1738068416 1038636041 1981653355 1620136026 1954754734 1932749779 1253966448 1154563041) + (word 1244504698 0 0 0 0 0 0 0) * (word 919343220 499620580 1936402594 675935549 1080748348 573538804 1303715547 1571772747) = (word 862426072 1919053878 37919820 907208792 1273959800 1103587669 1478276853 2002585039) := by
  exact scalar_horner_cells 1244504698 1738068416 1038636041 1981653355 1620136026 1954754734 1932749779 1253966448 1154563041 919343220 499620580 1936402594 675935549 1080748348 573538804 1303715547 1571772747 862426072 1919053878 37919820 907208792 1273959800 1103587669 1478276853 2002585039
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1144126958102515976) 862426072 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (621780160066120881) 1919053878 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2409862127434039967) 37919820 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (841204967895845228) 907208792 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1344996398396493638) 1273959800 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (713771737996050971) 1103587669 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1622480124351106254) 1478276853 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1956078568984428447) 2002585039 2147483647).mpr (by norm_num))
theorem SecondEncoder15N2_9Odd : (word 3437992 831071894 2089413953 1804944823 557041174 557859801 1525194956 653704742) + (word 1244504698 0 0 0 0 0 0 0) * (word 1872533969 1705733611 332232435 260704632 1979911412 1286223411 2039816679 1787653285) = (word 2123847913 470063475 602618675 276107426 1612853434 1376721572 763332415 1977462416) := by
  exact scalar_horner_cells 1244504698 3437992 831071894 2089413953 1804944823 557041174 557859801 1525194956 653704742 1872533969 1705733611 332232435 260704632 1979911412 1286223411 2039816679 1787653285 2123847913 470063475 602618675 276107426 1612853434 1376721572 763332415 1977462416
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2330377321588524354) 2123847913 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2122793493257076372) 470063475 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (413464828274893583) 602618675 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (324448141119305959) 276107426 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2464009054414854750) 1612853434 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1600711078224944679) 1376721572 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2538561441599452898) 763332415 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2224742912231337672) 1977462416 2147483647).mpr (by norm_num))
theorem SecondEncoder15N2_9Join : (word 862426072 1919053878 37919820 907208792 1273959800 1103587669 1478276853 2002585039) + (word 1912532107 0 0 0 0 0 0 0) * (word 2123847913 470063475 602618675 276107426 1612853434 1376721572 763332415 1977462416) = (word 1987535134 40215047 1025898602 576481204 1268033275 1482085252 1158704309 2139094994) := by
  exact scalar_horner_cells 1912532107 862426072 1919053878 37919820 907208792 1273959800 1103587669 1478276853 2002585039 2123847913 470063475 602618675 276107426 1612853434 1376721572 763332415 1977462416 1987535134 40215047 1025898602 576481204 1268033275 1482085252 1158704309 2139094994
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (4061927324859868763) 1987535134 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (899011490184545703) 40215047 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1152527564253218045) 1025898602 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (528064318113335374) 576481204 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3084633977684165238) 1268033275 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2633024209953099873) 1482085252 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1459897753479625258) 1158704309 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3781960362988375551) 2139094994 2147483647).mpr (by norm_num))
theorem SecondEncoder15N2_9 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨9+16*j.val,by omega⟩) (word 1244504698 0 0 0 0 0 0 0) = (word 1987535134 40215047 1025898602 576481204 1268033275 1482085252 1158704309 2139094994) := by
  rw [natural_eval_four (n := 1),SecondEncoder15Double4,SecondEncoder15Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1912532107 0 0 0 0 0 0 0)*b) SecondEncoder15N2_9Even SecondEncoder15N2_9Odd) SecondEncoder15N2_9Join
theorem SecondEncoder15N2_13Even : (word 2040755468 716815140 1477303637 773613905 1592352310 281416948 631311106 1835926509) + (word 1244504698 0 0 0 0 0 0 0) * (word 1958184019 1834450816 1665574902 1894693592 1896311131 662530775 324417899 1624795963) = (word 1057996743 1308168040 969527943 461925262 27049618 1154786150 2115099661 669718798) := by
  exact scalar_horner_cells 1244504698 2040755468 716815140 1477303637 773613905 1592352310 281416948 631311106 1835926509 1958184019 1834450816 1665574902 1894693592 1896311131 662530775 324417899 1624795963 1057996743 1308168040 969527943 461925262 27049618 1154786150 2115099661 669718798
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2436969213234776730) 1057996743 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2282982659478748708) 1308168040 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2072815791887193233) 969527943 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2357955077288109121) 461925262 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2359968112991545748) 27049618 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (824522662338497898) 1154786150 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (403739600052100608) 2115099661 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2022066211080860683) 669718798 2147483647).mpr (by norm_num))
theorem SecondEncoder15N2_13Odd : (word 1897859934 1013484353 991383237 885856602 900455215 488174219 1228912004 1510512964) + (word 1244504698 0 0 0 0 0 0 0) * (word 379945446 565465623 1186479859 1113874840 2047470627 1185494922 238835888 1128623140) = (word 1455440130 266173402 2121125762 479690695 213174472 790086554 1095847923 1759316157) := by
  exact scalar_horner_cells 1244504698 1897859934 1013484353 991383237 885856602 900455215 488174219 1228912004 1510512964 379945446 565465623 1186479859 1113874840 2047470627 1185494922 238835888 1128623140 1455440130 266173402 2121125762 479690695 213174472 790086554 1095847923 1759316157
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (472843894428565242) 1455440130 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (703724625394481207) 266173402 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1476579759599260819) 2121125762 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1386222472249854922) 479690695 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2548086815218960861) 213174472 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1475354000372317775) 790086554 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (297232385895913828) 1095847923 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1404576801512024684) 1759316157 2147483647).mpr (by norm_num))
theorem SecondEncoder15N2_13Join : (word 1057996743 1308168040 969527943 461925262 27049618 1154786150 2115099661 669718798) + (word 1912532107 0 0 0 0 0 0 0) * (word 1455440130 266173402 2121125762 479690695 213174472 790086554 1095847923 1759316157) = (word 1151296275 1138058992 1347031770 58650849 446630564 1976210657 993142691 1374096843) := by
  exact scalar_horner_cells 1912532107 1057996743 1308168040 969527943 461925262 27049618 1154786150 2115099661 669718798 1455440130 266173402 2121125762 479690695 213174472 790086554 1095847923 1759316157 1151296275 1138058992 1347031770 58650849 446630564 1976210657 993142691 1374096843
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2783575979499250653) 1151296275 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (509065178662586054) 1138058992 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (4056721123779368477) 1347031770 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (917423856078569627) 58650849 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (407703022119822122) 446630564 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1511065902988775428) 1976210657 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2095844339241863422) 993142691 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3364748637296071597) 1374096843 2147483647).mpr (by norm_num))
theorem SecondEncoder15N2_13 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨13+16*j.val,by omega⟩) (word 1244504698 0 0 0 0 0 0 0) = (word 1151296275 1138058992 1347031770 58650849 446630564 1976210657 993142691 1374096843) := by
  rw [natural_eval_four (n := 1),SecondEncoder15Double4,SecondEncoder15Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1912532107 0 0 0 0 0 0 0)*b) SecondEncoder15N2_13Even SecondEncoder15N2_13Odd) SecondEncoder15N2_13Join
theorem SecondEncoder15N1_1Even : (word 240487303 93634645 97734157 1172917499 276610629 858663459 436948482 1738399055) + (word 1161190153 0 0 0 0 0 0 0) * (word 1624009390 3157198 1014151159 2060925565 1192015065 261572915 810510895 69233937) = (word 981234236 549558831 1862931786 1661925906 1567179335 1052052045 849220035 743962961) := by
  exact scalar_horner_cells 1161190153 240487303 93634645 97734157 1172917499 276610629 858663459 436948482 1738399055 1624009390 3157198 1014151159 2060925565 1192015065 261572915 810510895 69233937 981234236 549558831 1862931786 1661925906 1567179335 1052052045 849220035 743962961
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1885783712288023973) 981234236 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3666107322305939) 549558831 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1177622339582071484) 1862931786 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2393126473316878944) 1661925906 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1384156155982265574) 1567179335 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (303735894048169454) 1052052045 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (941157270610165417) 849220035 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (80393767636221416) 743962961 2147483647).mpr (by norm_num))
theorem SecondEncoder15N1_1Odd : (word 1987535134 40215047 1025898602 576481204 1268033275 1482085252 1158704309 2139094994) + (word 1161190153 0 0 0 0 0 0 0) * (word 1151296275 1138058992 1347031770 58650849 446630564 1976210657 993142691 1374096843) = (word 845589822 1271621690 1272587928 1473037440 1156668547 1267287020 424603409 1319238175) := by
  exact scalar_horner_cells 1161190153 1987535134 40215047 1025898602 576481204 1268033275 1482085252 1158704309 2139094994 1151296275 1138058992 1347031770 58650849 446630564 1976210657 993142691 1374096843 845589822 1271621690 1272587928 1473037440 1156668547 1267287020 424603409 1319238175
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1336873899703115209) 845589822 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1321502895083720823) 1271621690 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1564160028128059412) 1272587928 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (68104788900371101) 1473037440 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (518623014213669567) 1156668547 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2294756356644145773) 1267287020 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1153227514471826032) 424603409 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1595587725499081973) 1319238175 2147483647).mpr (by norm_num))
theorem SecondEncoder15N1_1Join : (word 981234236 549558831 1862931786 1661925906 1567179335 1052052045 849220035 743962961) + (word 254816023 0 0 0 0 0 0 0) * (word 845589822 1271621690 1272587928 1473037440 1156668547 1267287020 424603409 1319238175) = (word 1059022375 1107884997 2050593582 1089678768 1825758147 1421409722 1271558711 972404757) := by
  exact scalar_horner_cells 254816023 981234236 549558831 1862931786 1661925906 1567179335 1052052045 849220035 743962961 845589822 1271621690 1272587928 1473037440 1156668547 1267287020 424603409 1319238175 1059022375 1107884997 2050593582 1089678768 1825758147 1421409722 1271558711 972404757
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (215469836512552142) 1059022375 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (324029582355897701) 1107884997 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (324275796593702130) 2050593582 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (375353543852827026) 1089678768 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (294737680642907916) 1825758147 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (322925039487973505) 1421409722 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (108195752882842442) 1271558711 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (336163025887240986) 972404757 2147483647).mpr (by norm_num))
theorem SecondEncoder15N1_1 : naturalEval (fun j : Fin 16 => FinalMessageValues ⟨1+4*j.val,by omega⟩) (word 1161190153 0 0 0 0 0 0 0) = (word 1059022375 1107884997 2050593582 1089678768 1825758147 1421409722 1271558711 972404757) := by
  rw [natural_eval_four (n := 4),SecondEncoder15Double2,SecondEncoder15Twice2]
  have hl0 : laneCoefficients 4 0 (fun j : Fin 16 => FinalMessageValues ⟨1+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨1+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 1+4*(4*j.val+0) = 1+16*j.val
    omega
  rw [hl0]
  rw [SecondEncoder15N2_1]
  have hl1 : laneCoefficients 4 1 (fun j : Fin 16 => FinalMessageValues ⟨1+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨5+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 1+4*(4*j.val+1) = 5+16*j.val
    omega
  rw [hl1]
  rw [SecondEncoder15N2_5]
  have hl2 : laneCoefficients 4 2 (fun j : Fin 16 => FinalMessageValues ⟨1+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨9+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 1+4*(4*j.val+2) = 9+16*j.val
    omega
  rw [hl2]
  rw [SecondEncoder15N2_9]
  have hl3 : laneCoefficients 4 3 (fun j : Fin 16 => FinalMessageValues ⟨1+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨13+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 1+4*(4*j.val+3) = 13+16*j.val
    omega
  rw [hl3]
  rw [SecondEncoder15N2_13]
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 254816023 0 0 0 0 0 0 0)*b) SecondEncoder15N1_1Even SecondEncoder15N1_1Odd) SecondEncoder15N1_1Join
theorem SecondEncoder15N2_2Even : (word 1880912690 660280061 1186833777 297197628 922682951 1337023565 545965685 366803473) + (word 1244504698 0 0 0 0 0 0 0) * (word 1211672466 2007098220 1990770429 1774169198 175930457 1287461035 641631008 1061682432) = (word 128660287 331090613 356622432 449522678 414928808 2079523313 1276725769 1777449463) := by
  exact scalar_horner_cells 1244504698 1880912690 660280061 1186833777 297197628 922682951 1337023565 545965685 366803473 1211672466 2007098220 1990770429 1774169198 175930457 1287461035 641631008 1061682432 128660287 331090613 356622432 449522678 414928808 2079523313 1276725769 1777449463
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1507932078255157958) 128660287 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2497843164797717621) 331090613 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2477523152716809219) 356622432 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2207961902255089832) 449522678 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (218946281180469937) 414928808 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1602251307886465995) 2079523313 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (798512804384441269) 1276725769 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1321268774774869009) 1777449463 2147483647).mpr (by norm_num))
theorem SecondEncoder15N2_2Odd : (word 695333426 1459316988 1376598833 2061015321 1079705427 1111491005 1442601209 1057885874) + (word 1244504698 0 0 0 0 0 0 0) * (word 1729631629 1975984695 467054622 1860482885 712707596 907524256 642022818 1288910147) = (word 1343692590 695509629 590884895 2033605915 1721602649 1608269242 1774713206 1790334256) := by
  exact scalar_horner_cells 1244504698 695333426 1459316988 1376598833 2061015321 1079705427 1111491005 1442601209 1057885874 1729631629 1975984695 467054622 1860482885 712707596 907524256 642022818 1288910147 1343692590 695509629 590884895 2033605915 1721602649 1608269242 1774713206 1790334256
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2152534688795226468) 1343692590 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2459122237562914098) 695509629 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (581251672678212989) 590884895 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2315379692992109051) 2033605915 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (886967952601991435) 1721602649 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1129418201252445693) 1608269242 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (799000414666800173) 1774713206 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1604054734299256480) 1790334256 2147483647).mpr (by norm_num))
theorem SecondEncoder15N2_2Join : (word 128660287 331090613 356622432 449522678 414928808 2079523313 1276725769 1777449463) + (word 1912532107 0 0 0 0 0 0 0) * (word 1343692590 695509629 590884895 2033605915 1721602649 1608269242 1774713206 1790334256) = (word 1508865187 634193941 239080518 1088553906 1810189182 1062950559 217037733 103004482) := by
  exact scalar_horner_cells 1912532107 128660287 331090613 356622432 449522678 414928808 2079523313 1276725769 1777449463 1343692590 695509629 590884895 2033605915 1721602649 1608269242 1774713206 1790334256 1508865187 634193941 239080518 1088553906 1810189182 1062950559 217037733 103004482
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2569855220441647417) 1508865187 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1330184496521248916) 634193941 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1130086333585446197) 239080518 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3889336605872135583) 1088553906 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3292620342123680251) 1810189182 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3075866564105076207) 1062950559 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3394195988468630811) 217037733 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3424071748639406855) 103004482 2147483647).mpr (by norm_num))
theorem SecondEncoder15N2_2 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨2+16*j.val,by omega⟩) (word 1244504698 0 0 0 0 0 0 0) = (word 1508865187 634193941 239080518 1088553906 1810189182 1062950559 217037733 103004482) := by
  rw [natural_eval_four (n := 1),SecondEncoder15Double4,SecondEncoder15Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1912532107 0 0 0 0 0 0 0)*b) SecondEncoder15N2_2Even SecondEncoder15N2_2Odd) SecondEncoder15N2_2Join
theorem SecondEncoder15N2_6Even : (word 1734560868 546381972 1639882131 1252371562 893595628 1094481224 76206554 443509071) + (word 1244504698 0 0 0 0 0 0 0) * (word 1400394723 422684986 1748176610 103254916 107062810 1179612014 1103261431 804441243) = (word 1628913491 555625342 127624218 1905049521 1160611525 1228542878 1928518538 2057795503) := by
  exact scalar_horner_cells 1244504698 1734560868 546381972 1639882131 1252371562 893595628 1094481224 76206554 443509071 1400394723 422684986 1748176610 103254916 107062810 1179612014 1103261431 804441243 1628913491 555625342 127624218 1905049521 1160611525 1228542878 1928518538 2057795503
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1742797813562469522) 1628913491 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (526033451397446200) 555625342 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2175614005718595911) 127624218 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (128501229305966930) 1905049521 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (133240170919677008) 1160611525 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1468032694334722996) 1228542878 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1373014034077909392) 1928518538 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1001130906621968685) 2057795503 2147483647).mpr (by norm_num))
theorem SecondEncoder15N2_6Odd : (word 654256867 1416688936 190582695 1719892130 2022121743 182689139 1423723770 1484067363) + (word 1244504698 0 0 0 0 0 0 0) * (word 2026615258 1349724939 646327374 191484995 1347318141 1997866085 2125028805 1540710641) = (word 737195147 2048831972 996136578 61425401 624774082 1416837803 368163173 219340959) := by
  exact scalar_horner_cells 1244504698 654256867 1416688936 190582695 1719892130 2022121743 182689139 1423723770 1484067363 2026615258 1349724939 646327374 191484995 1347318141 1997866085 2125028805 1540710641 737195147 2048831972 996136578 61425401 624774082 1416837803 368163173 219340959
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2522132210273738951) 737195147 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1679739029009952358) 2048831972 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (804357453579585747) 996136578 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (238303977593898640) 61425401 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1676743758197248161) 624774082 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2486353728940056469) 1416837803 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2644608332631549660) 368163173 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1917421632467158781) 219340959 2147483647).mpr (by norm_num))
theorem SecondEncoder15N2_6Join : (word 1628913491 555625342 127624218 1905049521 1160611525 1228542878 1928518538 2057795503) + (word 1912532107 0 0 0 0 0 0 0) * (word 737195147 2048831972 996136578 61425401 624774082 1416837803 368163173 219340959) = (word 1195732233 1287733740 172068854 1395953721 1827850352 1505787131 1323088710 325105136) := by
  exact scalar_horner_cells 1912532107 1628913491 555625342 127624218 1905049521 1160611525 1228542878 1928518538 2057795503 737195147 2048831972 996136578 61425401 624774082 1416837803 368163173 219340959 1195732233 1287733740 172068854 1395953721 1827850352 1505787131 1323088710 325105136
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1409909389390998220) 1195732233 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3918456928853750346) 1287733740 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1905143188509734064) 172068854 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (117478053502899428) 1395953721 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1194900492607062299) 1827850352 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2709747789877383799) 1505787131 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (704123890906014049) 1323088710 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (419496628525466116) 325105136 2147483647).mpr (by norm_num))
theorem SecondEncoder15N2_6 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨6+16*j.val,by omega⟩) (word 1244504698 0 0 0 0 0 0 0) = (word 1195732233 1287733740 172068854 1395953721 1827850352 1505787131 1323088710 325105136) := by
  rw [natural_eval_four (n := 1),SecondEncoder15Double4,SecondEncoder15Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1912532107 0 0 0 0 0 0 0)*b) SecondEncoder15N2_6Even SecondEncoder15N2_6Odd) SecondEncoder15N2_6Join
theorem SecondEncoder15N2_10Even : (word 81466254 1563301421 217830750 1781109876 1736384049 144298571 839653157 1077327547) + (word 1244504698 0 0 0 0 0 0 0) * (word 1077550674 1865434086 1617690904 189370635 1377716938 1338708756 227398819 1443889058) = (word 358607391 285444390 842947533 209401790 1851482261 1647668104 1857316562 1492450455) := by
  exact scalar_horner_cells 1244504698 81466254 1563301421 217830750 1781109876 1736384049 144298571 839653157 1077327547 1077550674 1865434086 1617690904 189370635 1377716938 1338708756 227398819 1443889058 358607391 285444390 842947533 209401790 1851482261 1647668104 1857316562 1492450455
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1341016876207532706) 358607391 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2321541485399637449) 285444390 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2013223930157697742) 842947533 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (235672646701853106) 209401790 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1714575203591558773) 1851482261 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1666029336240034259) 1647668104 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (282998899404804819) 1857316562 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1796926717149122031) 1492450455 2147483647).mpr (by norm_num))
theorem SecondEncoder15N2_10Odd : (word 1327547215 1198723222 1626757231 1539824390 917129150 1477045477 1691691957 647484010) + (word 1244504698 0 0 0 0 0 0 0) * (word 922278865 1324991809 1249854805 904317839 2113865559 1300060568 100017089 2028993762) = (word 711737155 494911913 1486508117 1442119786 1579692298 1964566415 354665589 885863987) := by
  exact scalar_horner_cells 1244504698 1327547215 1198723222 1626757231 1539824390 917129150 1477045477 1691691957 647484010 922278865 1324991809 1249854805 904317839 2113865559 1300060568 100017089 2028993762 711737155 494911913 1486508117 1442119786 1579692298 1964566415 354665589 885863987
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1147780381686154985) 711737155 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1648958532310741904) 494911913 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1555450178267131121) 1486508117 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1125427800660532012) 1442119786 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2630715620033025332) 1579692298 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1617931486037593941) 1964566415 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (124471738832476079) 354665589 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2525092269669177886) 885863987 2147483647).mpr (by norm_num))
theorem SecondEncoder15N2_10Join : (word 358607391 285444390 842947533 209401790 1851482261 1647668104 1857316562 1492450455) + (word 1912532107 0 0 0 0 0 0 0) * (word 711737155 494911913 1486508117 1442119786 1579692298 1964566415 354665589 885863987) = (word 1706693772 886899944 408225492 345875632 19544593 861809771 103128020 720945389) := by
  exact scalar_horner_cells 1912532107 358607391 285444390 842947533 209401790 1851482261 1647668104 1857316562 1492450455 711737155 494911913 1486508117 1442119786 1579692298 1964566415 354665589 885863987 1706693772 886899944 408225492 345875632 19544593 861809771 103128020 720945389
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1361220161040942976) 1706693772 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (946534924034735081) 886899944 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2842994501921560052) 408225492 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2758100393074370892) 345875632 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3021212240957094147) 19544593 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3757296346669054509) 861809771 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (678309328067882585) 103128020 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1694243319064981064) 720945389 2147483647).mpr (by norm_num))
theorem SecondEncoder15N2_10 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨10+16*j.val,by omega⟩) (word 1244504698 0 0 0 0 0 0 0) = (word 1706693772 886899944 408225492 345875632 19544593 861809771 103128020 720945389) := by
  rw [natural_eval_four (n := 1),SecondEncoder15Double4,SecondEncoder15Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1912532107 0 0 0 0 0 0 0)*b) SecondEncoder15N2_10Even SecondEncoder15N2_10Odd) SecondEncoder15N2_10Join
theorem SecondEncoder15N2_14Even : (word 957752921 125264841 891846573 610486465 2109076135 49218582 372688874 8561597) + (word 1244504698 0 0 0 0 0 0 0) * (word 1004505928 1022597149 1565631316 1432639353 1457205385 158525068 1613242693 976766208) = (word 639413190 2084293261 189003082 1632698024 1800172880 1034634874 1363068978 498782032) := by
  exact scalar_horner_cells 1244504698 957752921 125264841 891846573 610486465 2109076135 49218582 372688874 8561597 1004505928 1022597149 1565631316 1432639353 1457205385 158525068 1613242693 976766208 639413190 2084293261 189003082 1632698024 1800172880 1034634874 1363068978 498782032
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1250112347522602665) 639413190 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1272626956217170843) 2084293261 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1948435528989769141) 189003082 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1782926405958666859) 1632698024 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1813498949692474865) 1800172880 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (197285191925988046) 1034634874 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2007688110825360588) 1363068978 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1215590134712206781) 498782032 2147483647).mpr (by norm_num))
theorem SecondEncoder15N2_14Odd : (word 1592261697 61738824 1565083106 77946543 938268265 953093326 1649156379 497586824) + (word 1244504698 0 0 0 0 0 0 0) * (word 854945702 941065007 1023041188 1402387984 1060180522 960615987 1540585618 1851075825) = (word 842812642 1705699580 178824238 2013463881 1557067876 836821189 306248012 1761481564) := by
  exact scalar_horner_cells 1244504698 1592261697 61738824 1565083106 77946543 938268265 953093326 1649156379 497586824 854945702 941065007 1023041188 1402387984 1060180522 960615987 1540585618 1851075825 842812642 1705699580 178824238 2013463881 1557067876 836821189 306248012 1761481564
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1063983944266169693) 842812642 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1171159822396641710) 1705699580 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1273179566278584330) 178824238 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1745278434584695375) 2013463881 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1319399641295360621) 1557067876 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1195491109748500252) 836821189 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1917266040921389743) 306248012 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2303672561064312674) 1761481564 2147483647).mpr (by norm_num))
theorem SecondEncoder15N2_14Join : (word 639413190 2084293261 189003082 1632698024 1800172880 1034634874 1363068978 498782032) + (word 1912532107 0 0 0 0 0 0 0) * (word 842812642 1705699580 178824238 2013463881 1557067876 836821189 306248012 1761481564) = (word 984877786 2137258008 156343693 908318653 109646109 1188874826 369224502 139561361) := by
  exact scalar_horner_cells 1912532107 639413190 2084293261 189003082 1632698024 1800172880 1034634874 1363068978 498782032 842812642 1705699580 178824238 2013463881 1557067876 836821189 306248012 1761481564 984877786 2137258008 156343693 908318653 109646109 1188874826 369224502 139561361
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1611906238649909884) 984877786 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3262205213730708321) 2137258008 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (342007096873812548) 156343693 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3850814320330025291) 908318653 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2977942307428467612) 109646109 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1600447392815050097) 1188874826 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (585709157017990262) 369224502 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3368890047537357380) 139561361 2147483647).mpr (by norm_num))
theorem SecondEncoder15N2_14 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨14+16*j.val,by omega⟩) (word 1244504698 0 0 0 0 0 0 0) = (word 984877786 2137258008 156343693 908318653 109646109 1188874826 369224502 139561361) := by
  rw [natural_eval_four (n := 1),SecondEncoder15Double4,SecondEncoder15Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1912532107 0 0 0 0 0 0 0)*b) SecondEncoder15N2_14Even SecondEncoder15N2_14Odd) SecondEncoder15N2_14Join
theorem SecondEncoder15N1_2Even : (word 1508865187 634193941 239080518 1088553906 1810189182 1062950559 217037733 103004482) + (word 1161190153 0 0 0 0 0 0 0) * (word 1195732233 1287733740 172068854 1395953721 1827850352 1505787131 1323088710 325105136) = (word 479342006 944767753 1781155962 1392706508 1077365604 134665436 1387048260 810601306) := by
  exact scalar_horner_cells 1161190153 1508865187 634193941 239080518 1088553906 1810189182 1062950559 217037733 103004482 1195732233 1287733740 172068854 1395953721 1827850352 1505787131 1323088710 325105136 479342006 944767753 1781155962 1392706508 1077365604 134665436 1387048260 810601306
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1388472496093166836) 479342006 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1495303739208056161) 944767753 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (199804659141875180) 1781155962 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1620967715957463219) 1392706508 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2122481831710173038) 1077365604 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1748505190094271602) 134665436 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1536357581814510363) 1387048260 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (377508882715930290) 810601306 2147483647).mpr (by norm_num))
theorem SecondEncoder15N1_2Odd : (word 1706693772 886899944 408225492 345875632 19544593 861809771 103128020 720945389) + (word 1161190153 0 0 0 0 0 0 0) * (word 984877786 2137258008 156343693 908318653 109646109 1188874826 369224502 139561361) = (word 564391877 1250116164 821863366 1236580673 1706544328 1895216028 840791035 265461375) := by
  exact scalar_horner_cells 1161190153 1706693772 886899944 408225492 345875632 19544593 861809771 103128020 720945389 984877786 2137258008 156343693 908318653 109646109 1188874826 369224502 139561361 564391877 1250116164 821863366 1236580673 1706544328 1895216028 840791035 265461375
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1143630388718335030) 564391877 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2481762954196895168) 1250116164 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (181544757203480521) 821863366 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1054730675995699541) 1236580673 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (127319982105109270) 1706544328 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1380509741962598149) 1895216028 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (428739856071856826) 840791035 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (162057278853423622) 265461375 2147483647).mpr (by norm_num))
theorem SecondEncoder15N1_2Join : (word 479342006 944767753 1781155962 1392706508 1077365604 134665436 1387048260 810601306) + (word 254816023 0 0 0 0 0 0 0) * (word 564391877 1250116164 821863366 1236580673 1706544328 1895216028 840791035 265461375) = (word 1061143388 1960632715 132015417 875660348 1273314740 1473383166 899645156 1913060643) := by
  exact scalar_horner_cells 254816023 479342006 944767753 1781155962 1392706508 1077365604 134665436 1387048260 810601306 564391877 1250116164 821863366 1236580673 1706544328 1895216028 840791035 265461375 1061143388 1960632715 132015417 875660348 1273314740 1473383166 899645156 1913060643
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (143816093989987177) 1061143388 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (318549630143263525) 1960632715 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (209423956154669380) 132015417 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (315100570605229987) 875660348 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (434854839811533148) 1273314740 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (482931411115482080) 1473383166 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (214247029099802065) 899645156 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (67643812648212931) 1913060643 2147483647).mpr (by norm_num))
theorem SecondEncoder15N1_2 : naturalEval (fun j : Fin 16 => FinalMessageValues ⟨2+4*j.val,by omega⟩) (word 1161190153 0 0 0 0 0 0 0) = (word 1061143388 1960632715 132015417 875660348 1273314740 1473383166 899645156 1913060643) := by
  rw [natural_eval_four (n := 4),SecondEncoder15Double2,SecondEncoder15Twice2]
  have hl0 : laneCoefficients 4 0 (fun j : Fin 16 => FinalMessageValues ⟨2+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨2+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 2+4*(4*j.val+0) = 2+16*j.val
    omega
  rw [hl0]
  rw [SecondEncoder15N2_2]
  have hl1 : laneCoefficients 4 1 (fun j : Fin 16 => FinalMessageValues ⟨2+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨6+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 2+4*(4*j.val+1) = 6+16*j.val
    omega
  rw [hl1]
  rw [SecondEncoder15N2_6]
  have hl2 : laneCoefficients 4 2 (fun j : Fin 16 => FinalMessageValues ⟨2+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨10+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 2+4*(4*j.val+2) = 10+16*j.val
    omega
  rw [hl2]
  rw [SecondEncoder15N2_10]
  have hl3 : laneCoefficients 4 3 (fun j : Fin 16 => FinalMessageValues ⟨2+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨14+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 2+4*(4*j.val+3) = 14+16*j.val
    omega
  rw [hl3]
  rw [SecondEncoder15N2_14]
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 254816023 0 0 0 0 0 0 0)*b) SecondEncoder15N1_2Even SecondEncoder15N1_2Odd) SecondEncoder15N1_2Join
theorem SecondEncoder15N2_3Even : (word 1362666293 911857269 1552563394 149296628 952313246 2120128743 646266367 770823197) + (word 1244504698 0 0 0 0 0 0 0) * (word 756028143 1888813554 1972575303 2070576874 666077865 1433541773 1072857355 967758545) = (word 2063418087 895496244 1059625960 2023634672 315170774 1696521519 398307909 1725247558) := by
  exact scalar_horner_cells 1244504698 1362666293 911857269 1552563394 149296628 952313246 2120128743 646266367 770823197 756028143 1888813554 1972575303 2070576874 666077865 1433541773 1072857355 967758545 2063418087 895496244 1059625960 2023634672 315170774 1696521519 398307909 1725247558
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (940880577146382107) 2063418087 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2350637342510933961) 895496244 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2454879233294836888) 1059625960 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2576842647412450680) 2023634672 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (828937033178623016) 315170774 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1784049473397878297) 1696521519 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1335176019227620157) 398307909 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1204380056552967607) 1725247558 2147483647).mpr (by norm_num))
theorem SecondEncoder15N2_3Odd : (word 773225407 536336896 1832688748 694768904 178865529 179821784 1259195074 2106577592) + (word 1244504698 0 0 0 0 0 0 0) * (word 1233431217 770320347 296381319 130711738 1626102696 179322177 1006726690 1818054735) = (word 17546942 417475587 662117187 1855339308 838891174 1041687234 506331982 1636412200) := by
  exact scalar_horner_cells 1244504698 773225407 536336896 1832688748 694768904 178865529 179821784 1259195074 2106577592 1233431217 770320347 296381319 130711738 1626102696 179322177 1006726690 1818054735 17546942 417475587 662117187 1855339308 838891174 1041687234 506331982 1636412200
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1535010944989582873) 17546942 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (958667291342827102) 417475587 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (368847945727625410) 662117187 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (162671372719514028) 1855339308 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2023692444781331337) 838891174 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (223167291911909330) 1041687234 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1252876096566184694) 506331982 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2262577661035222622) 1636412200 2147483647).mpr (by norm_num))
theorem SecondEncoder15N2_3Join : (word 2063418087 895496244 1059625960 2023634672 315170774 1696521519 398307909 1725247558) + (word 1912532107 0 0 0 0 0 0 0) * (word 17546942 417475587 662117187 1855339308 838891174 1041687234 506331982 1636412200) = (word 2141679538 1290015611 1016458403 115459725 1369870857 173977821 906633118 384551304) := by
  exact scalar_horner_cells 1912532107 2063418087 895496244 1059625960 2023634672 315170774 1696521519 398307909 1725247558 17546942 417475587 662117187 1855339308 838891174 1041687234 506331982 1636412200 2141679538 1290015611 1016458403 115459725 1369870857 173977821 906633118 384551304
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (33559092018084881) 2141679538 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (798435464921668053) 1290015611 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1266320379793648969) 1016458403 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3548395997952796628) 115459725 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1604406304869094392) 1369870857 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1992260282173543557) 173977821 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (968376172774253983) 906633118 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3129690874511752958) 384551304 2147483647).mpr (by norm_num))
theorem SecondEncoder15N2_3 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨3+16*j.val,by omega⟩) (word 1244504698 0 0 0 0 0 0 0) = (word 2141679538 1290015611 1016458403 115459725 1369870857 173977821 906633118 384551304) := by
  rw [natural_eval_four (n := 1),SecondEncoder15Double4,SecondEncoder15Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1912532107 0 0 0 0 0 0 0)*b) SecondEncoder15N2_3Even SecondEncoder15N2_3Odd) SecondEncoder15N2_3Join
theorem SecondEncoder15N2_7Even : (word 569767527 1427717573 1504072235 766459532 1136083084 527494939 376967863 1273957856) + (word 1244504698 0 0 0 0 0 0 0) * (word 1353093512 731853579 67160740 1619860889 236269217 1263539210 832904608 769335086) = (word 219442761 494607837 1265143510 595799230 633839502 1169159477 1305254184 834669841) := by
  exact scalar_horner_cells 1244504698 569767527 1427717573 1504072235 766459532 1136083084 527494939 376967863 1273957856 1353093512 731853579 67160740 1619860889 236269217 1263539210 832904608 769335086 219442761 494607837 1265143510 595799230 633839502 1169159477 1305254184 834669841
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1683931233087086903) 219442761 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (910795218741331715) 494607837 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (83581857955228755) 1265143510 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2015924487233416054) 595799230 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (294038151685364550) 633839502 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1572480483479703519) 1169159477 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1036553698018816247) 1305254184 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (957441130137191884) 834669841 2147483647).mpr (by norm_num))
theorem SecondEncoder15N2_7Odd : (word 588560971 1983147768 828165522 132028568 1093531756 2016444521 874627610 1900437752) + (word 1244504698 0 0 0 0 0 0 0) * (word 903084279 1434180133 2016368744 570529293 939267574 739215321 923820497 911424067) = (word 910322377 1330700997 1305278322 1938972482 233164299 3948481 192723945 990971597) := by
  exact scalar_horner_cells 1244504698 588560971 1983147768 828165522 132028568 1093531756 2016444521 874627610 1900437752 903084279 1434180133 2016368744 570529293 939267574 739215321 923820497 911424067 910322377 1330700997 1305278322 1938972482 233164299 3948481 192723945 990971597
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1123892628494003713) 910322377 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1784843915279912602) 1330700997 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2509380375636524834) 1305278322 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (710026385617147082) 1938972482 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1168922909615594408) 233164299 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (919956941834522579) 3948481 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1149698949499822516) 192723945 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1134271535152204518) 990971597 2147483647).mpr (by norm_num))
theorem SecondEncoder15N2_7Join : (word 219442761 494607837 1265143510 595799230 633839502 1169159477 1305254184 834669841) + (word 1912532107 0 0 0 0 0 0 0) * (word 910322377 1330700997 1305278322 1938972482 233164299 3948481 192723945 990971597) = (word 441870275 2056075803 406185649 1614225845 1640706336 1675634502 1546283854 1732535634) := by
  exact scalar_horner_cells 1912532107 219442761 494607837 1265143510 595799230 633839502 1169159477 1305254184 834669841 910322377 1330700997 1305278322 1938972482 233164299 3948481 192723945 990971597 441870275 2056075803 406185649 1614225845 1640706336 1675634502 1546283854 1732535634
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1741020773952501100) 441870275 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2545008382074018516) 2056075803 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2496386700661227964) 406185649 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3708347127010278804) 1614225845 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (445934208677487495) 1640706336 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (7551597855538944) 1675634502 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (368590733905456299) 1546283854 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1895264997222234720) 1732535634 2147483647).mpr (by norm_num))
theorem SecondEncoder15N2_7 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨7+16*j.val,by omega⟩) (word 1244504698 0 0 0 0 0 0 0) = (word 441870275 2056075803 406185649 1614225845 1640706336 1675634502 1546283854 1732535634) := by
  rw [natural_eval_four (n := 1),SecondEncoder15Double4,SecondEncoder15Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1912532107 0 0 0 0 0 0 0)*b) SecondEncoder15N2_7Even SecondEncoder15N2_7Odd) SecondEncoder15N2_7Join
theorem SecondEncoder15N2_11Even : (word 1706684148 921988922 1154085551 662839737 1908473997 360723301 765506805 1449232563) + (word 1244504698 0 0 0 0 0 0 0) * (word 1339962493 1073833835 520806336 1910940601 598849932 1244099351 2020040453 2037057138) = (word 488111199 1542983615 1481469636 1720593460 371818069 1864751331 1689048947 1239279745) := by
  exact scalar_horner_cells 1244504698 1706684148 921988922 1154085551 662839737 1908473997 360723301 765506805 1449232563 1339962493 1073833835 520806336 1910940601 598849932 1244099351 2020040453 2037057138 488111199 1542983615 1481469636 1720593460 371818069 1864751331 1689048947 1239279745
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1667589619388976262) 488111199 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1336391253450845752) 1542983615 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (648145933054252079) 1481469636 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2378174556206283235) 1720593460 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (745271555679454533) 371818069 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1548287487458974299) 1864751331 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2513949834674054999) 1689048947 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2535127179784666887) 1239279745 2147483647).mpr (by norm_num))
theorem SecondEncoder15N2_11Odd : (word 181495091 1917637105 1800899294 432504816 181186600 268396836 1557560603 1348734091) + (word 1244504698 0 0 0 0 0 0 0) * (word 1392561343 462937713 362938346 1686835687 79801046 1812202781 437866733 131412183) = (word 2121327675 122353872 1797845695 725710052 1133719303 467142769 484833502 893021218) := by
  exact scalar_horner_cells 1244504698 181495091 1917637105 1800899294 432504816 181186600 268396836 1557560603 1348734091 1392561343 462937713 362938346 1686835687 79801046 1812202781 437866733 131412183 2121327675 122353872 1797845695 725710052 1133719303 467142769 484833502 893021218
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1733049133798184505) 2121327675 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (576128160627512779) 122353872 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (451678478482248802) 1797845695 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2099274937658062342) 725710052 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (99312776833500708) 1133719303 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2255294874951561974) 467142769 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (544927207873972237) 484833502 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (163543080466669825) 893021218 2147483647).mpr (by norm_num))
theorem SecondEncoder15N2_11Join : (word 488111199 1542983615 1481469636 1720593460 371818069 1864751331 1689048947 1239279745) + (word 1912532107 0 0 0 0 0 0 0) * (word 2121327675 122353872 1797845695 725710052 1133719303 467142769 484833502 893021218) = (word 1156564883 602644119 1329783312 2140717829 1921974168 254068184 452473715 124357818) := by
  exact scalar_horner_cells 1912532107 488111199 1542983615 1481469636 1720593460 371818069 1864751331 1689048947 1239279745 2121327675 122353872 1797845695 725710052 1133719303 467142769 484833502 893021218 1156564883 602644119 1329783312 2140717829 1921974168 254068184 452473715 124357818
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (4057107288393272424) 1156564883 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (234005710158751919) 602644119 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3438437616600699001) 1329783312 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1387943776543233024) 2140717829 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2168274567684979490) 1921974168 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (893425546130135614) 254068184 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (927259640813297661) 452473715 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1707931752896526071) 124357818 2147483647).mpr (by norm_num))
theorem SecondEncoder15N2_11 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨11+16*j.val,by omega⟩) (word 1244504698 0 0 0 0 0 0 0) = (word 1156564883 602644119 1329783312 2140717829 1921974168 254068184 452473715 124357818) := by
  rw [natural_eval_four (n := 1),SecondEncoder15Double4,SecondEncoder15Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1912532107 0 0 0 0 0 0 0)*b) SecondEncoder15N2_11Even SecondEncoder15N2_11Odd) SecondEncoder15N2_11Join
theorem SecondEncoder15N2_15Even : (word 1739234899 1697759587 959978287 1273913376 1086921205 2138272825 1925879882 1533915518) + (word 1244504698 0 0 0 0 0 0 0) * (word 1773492390 1851153202 1624910221 909678176 2081799927 1049870639 1464528567 94345376) = (word 1486909599 1539972699 929352202 1079694728 1699887417 27524528 106011305 527692602) := by
  exact scalar_horner_cells 1244504698 1739234899 1697759587 959978287 1273913376 1086921205 2138272825 1925879882 1533915518 1773492390 1851153202 1624910221 909678176 2081799927 1049870639 1464528567 94345376 1486909599 1539972699 929352202 1079694728 1699887417 27524528 106011305 527692602
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2207119612961483119) 1486909599 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2303768858304502583) 1539972699 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2022208404822696545) 929352202 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1132098764973984224) 1079694728 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2590809790534478251) 1699887417 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1306568944666034847) 27524528 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1822612683912587648) 106011305 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (117413265200491966) 527692602 2147483647).mpr (by norm_num))
theorem SecondEncoder15N2_15Odd : (word 1640131817 189315871 550290793 1859592344 626169717 439822314 1890981756 859698715) + (word 1244504698 0 0 0 0 0 0 0) * (word 32228253 2052381846 1573135816 1915509097 317914350 219372887 1175271043 1147703641) = (word 1134361637 1955820351 447621772 1009616600 1040119957 744590526 1260426495 1733780517) := by
  exact scalar_horner_cells 1244504698 1640131817 189315871 550290793 1859592344 626169717 439822314 1890981756 859698715 32228253 2052381846 1573135816 1915509097 317914350 219372887 1175271043 1147703641 1134361637 1955820351 447621772 1009616600 1040119957 744590526 1260426495 1733780517
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (40108213906964411) 1134361637 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2554198849626228379) 1955820351 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1957774914154354361) 447621772 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2383860072137830050) 1009616600 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (395645902762786017) 1040119957 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (273010588925145440) 744590526 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1462630336327841770) 1260426495 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1428322573995904133) 1733780517 2147483647).mpr (by norm_num))
theorem SecondEncoder15N2_15Join : (word 1486909599 1539972699 929352202 1079694728 1699887417 27524528 106011305 527692602) + (word 1912532107 0 0 0 0 0 0 0) * (word 1134361637 1955820351 447621772 1009616600 1040119957 744590526 1260426495 1733780517) = (word 87864263 627842390 1574557832 1028274024 1006181915 845484721 21493797 1509451294) := by
  exact scalar_horner_cells 1912532107 1486909599 1539972699 929352202 1079694728 1699887417 27524528 106011305 527692602 1134361637 1955820351 447621772 1009616600 1040119957 744590526 1260426495 1733780517 87864263 627842390 1574557832 1028274024 1006181915 845484721 21493797 1509451294
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2169503053198488758) 87864263 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3740569218351482256) 627842390 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (856091011671585806) 1574557832 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1930924164339870928) 1028274024 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1989262814593846816) 1006181915 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1424053287570542810) 845484721 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2410606140306986270) 21493797 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3315910905781251921) 1509451294 2147483647).mpr (by norm_num))
theorem SecondEncoder15N2_15 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨15+16*j.val,by omega⟩) (word 1244504698 0 0 0 0 0 0 0) = (word 87864263 627842390 1574557832 1028274024 1006181915 845484721 21493797 1509451294) := by
  rw [natural_eval_four (n := 1),SecondEncoder15Double4,SecondEncoder15Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1912532107 0 0 0 0 0 0 0)*b) SecondEncoder15N2_15Even SecondEncoder15N2_15Odd) SecondEncoder15N2_15Join
theorem SecondEncoder15N1_3Even : (word 2141679538 1290015611 1016458403 115459725 1369870857 173977821 906633118 384551304) + (word 1161190153 0 0 0 0 0 0 0) * (word 441870275 2056075803 406185649 1614225845 1640706336 1675634502 1546283854 1732535634) = (word 603138476 444130175 719931949 453107910 769833963 402338584 1643552934 964311125) := by
  exact scalar_horner_cells 1161190153 2141679538 1290015611 1016458403 115459725 1369870857 173977821 906633118 384551304 441870275 2056075803 406185649 1614225845 1640706336 1675634502 1546283854 1732535634 603138476 444130175 719931949 453107910 769833963 402338584 1643552934 964311125
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (513095414375081613) 603138476 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2387494977555183470) 444130175 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (471658776925172700) 719931949 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1874423156047564010) 453107910 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1905172042697780265) 769833963 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1945730283923436627) 402338584 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1795529585914322780) 1643552934 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2011803318306963306) 964311125 2147483647).mpr (by norm_num))
theorem SecondEncoder15N1_3Odd : (word 1156564883 602644119 1329783312 2140717829 1921974168 254068184 452473715 124357818) + (word 1161190153 0 0 0 0 0 0 0) * (word 87864263 627842390 1574557832 1028274024 1006181915 845484721 21493797 1509451294) = (word 432589009 1434870951 324214841 1643820658 1562667398 65878944 221539018 1315695004) := by
  exact scalar_horner_cells 1161190153 1156564883 602644119 1329783312 2140717829 1921974168 254068184 452473715 124357818 87864263 627842390 1574557832 1028274024 1006181915 845484721 21493797 1509451294 432589009 1434870951 324214841 1643820658 1562667398 65878944 221539018 1315695004
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (102027118152767122) 432589009 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (729044401506629789) 1434870951 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1828361051177211608) 324214841 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1194021673395203501) 1643820658 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1168368533746657163) 1562667398 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (981768532791220497) 65878944 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (24958385879454656) 221539018 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1752759979150265800) 1315695004 2147483647).mpr (by norm_num))
theorem SecondEncoder15N1_3Join : (word 603138476 444130175 719931949 453107910 769833963 402338584 1643552934 964311125) + (word 254816023 0 0 0 0 0 0 0) * (word 432589009 1434870951 324214841 1643820658 1562667398 65878944 221539018 1315695004) = (word 991612867 679250216 239512155 1594324597 1773479230 246756829 246967252 262013963) := by
  exact scalar_horner_cells 254816023 603138476 444130175 719931949 453107910 769833963 402338584 1643552934 964311125 432589009 1434870951 324214841 1643820658 1562667398 65878944 221539018 1315695004 991612867 679250216 239512155 1594324597 1773479230 246756829 246967252 262013963
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (110230611470029683) 991612867 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (365628109696178048) 679250216 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (82615137101129292) 239512155 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (418871843049911044) 1594324597 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (398192692399952117) 1773479230 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (16787010911858296) 246756829 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (56451693149638348) 246967252 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (335260169364560217) 262013963 2147483647).mpr (by norm_num))
theorem SecondEncoder15N1_3 : naturalEval (fun j : Fin 16 => FinalMessageValues ⟨3+4*j.val,by omega⟩) (word 1161190153 0 0 0 0 0 0 0) = (word 991612867 679250216 239512155 1594324597 1773479230 246756829 246967252 262013963) := by
  rw [natural_eval_four (n := 4),SecondEncoder15Double2,SecondEncoder15Twice2]
  have hl0 : laneCoefficients 4 0 (fun j : Fin 16 => FinalMessageValues ⟨3+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨3+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 3+4*(4*j.val+0) = 3+16*j.val
    omega
  rw [hl0]
  rw [SecondEncoder15N2_3]
  have hl1 : laneCoefficients 4 1 (fun j : Fin 16 => FinalMessageValues ⟨3+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨7+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 3+4*(4*j.val+1) = 7+16*j.val
    omega
  rw [hl1]
  rw [SecondEncoder15N2_7]
  have hl2 : laneCoefficients 4 2 (fun j : Fin 16 => FinalMessageValues ⟨3+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨11+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 3+4*(4*j.val+2) = 11+16*j.val
    omega
  rw [hl2]
  rw [SecondEncoder15N2_11]
  have hl3 : laneCoefficients 4 3 (fun j : Fin 16 => FinalMessageValues ⟨3+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨15+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 3+4*(4*j.val+3) = 15+16*j.val
    omega
  rw [hl3]
  rw [SecondEncoder15N2_15]
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 254816023 0 0 0 0 0 0 0)*b) SecondEncoder15N1_3Even SecondEncoder15N1_3Odd) SecondEncoder15N1_3Join
theorem SecondEncoder15N0_0Even : (word 141523330 673139800 2040618324 1635492670 1249824023 1944534345 2080370204 1764566241) + (word 727907728 0 0 0 0 0 0 0) * (word 1059022375 1107884997 2050593582 1089678768 1825758147 1421409722 1271558711 972404757) = (word 1331746776 1019916909 1535277786 1641034352 1792221342 1789031069 1082075022 1828769914) := by
  exact scalar_horner_cells 727907728 141523330 673139800 2040618324 1635492670 1249824023 1944534345 2080370204 1764566241 1059022375 1107884997 2050593582 1089678768 1825758147 1421409722 1271558711 972404757 1331746776 1019916909 1535277786 1641034352 1792221342 1789031069 1082075022 1828769914
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (770870571028937330) 1331746776 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (806438051724696616) 1019916909 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1492642917365620020) 1535277786 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (793185597900211774) 1641034352 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1328983465910084039) 1792221342 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1034655123242665961) 1789031069 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (925577414422988812) 1082075022 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (707820939128828337) 1828769914 2147483647).mpr (by norm_num))
theorem SecondEncoder15N0_0Odd : (word 1061143388 1960632715 132015417 875660348 1273314740 1473383166 899645156 1913060643) + (word 727907728 0 0 0 0 0 0 0) * (word 991612867 679250216 239512155 1594324597 1773479230 246756829 246967252 262013963) = (word 1532432244 360691116 1789325061 678807246 388567343 1989279814 672268473 1332300698) := by
  exact scalar_horner_cells 727907728 1061143388 1960632715 132015417 875660348 1273314740 1473383166 899645156 1913060643 991612867 679250216 239512155 1594324597 1773479230 246756829 246967252 262013963 1532432244 360691116 1789325061 678807246 388567343 1989279814 672268473 1332300698
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (721802670134679564) 1532432244 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (494431483432701963) 360691116 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (174342748706449257) 1789325061 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1160521195972445964) 678807246 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1290929238237804180) 388567343 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (179616204239257678) 1989279814 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (179769372193368612) 672268473 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (190721990424666707) 1332300698 2147483647).mpr (by norm_num))
theorem SecondEncoder15N0_0Join : (word 1331746776 1019916909 1535277786 1641034352 1792221342 1789031069 1082075022 1828769914) + (word 406159317 0 0 0 0 0 0 0) * (word 1532432244 360691116 1789325061 678807246 388567343 1989279814 672268473 1332300698) = (word 600162183 1004150003 1898952054 2042350665 178331413 891966919 196519959 1644498097) := by
  exact scalar_horner_cells 406159317 1331746776 1019916909 1535277786 1641034352 1792221342 1789031069 1082075022 1828769914 1532432244 360691116 1789325061 678807246 388567343 1989279814 672268473 1332300698 600162183 1004150003 1898952054 2042350665 178331413 891966919 196519959 1644498097
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (622411634903564124) 600162183 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (146498058342444681) 1004150003 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (726751046202021123) 1898952054 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (275703889051045334) 2042350665 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (157820248433606073) 178331413 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (807964532365158107) 891966919 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (273048104916387963) 196519959 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (541126343367073180) 1644498097 2147483647).mpr (by norm_num))
theorem SecondEncoder15N0_0 : naturalEval (fun j : Fin 64 => FinalMessageValues ⟨0+1*j.val,by omega⟩) (word 727907728 0 0 0 0 0 0 0) = (word 600162183 1004150003 1898952054 2042350665 178331413 891966919 196519959 1644498097) := by
  rw [natural_eval_four (n := 16),SecondEncoder15Double0,SecondEncoder15Twice0]
  have hl0 : laneCoefficients 16 0 (fun j : Fin 64 => FinalMessageValues ⟨0+1*j.val,by omega⟩) = (fun j : Fin 16 => FinalMessageValues ⟨0+4*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 0+1*(4*j.val+0) = 0+4*j.val
    omega
  rw [hl0]
  rw [SecondEncoder15N1_0]
  have hl1 : laneCoefficients 16 1 (fun j : Fin 64 => FinalMessageValues ⟨0+1*j.val,by omega⟩) = (fun j : Fin 16 => FinalMessageValues ⟨1+4*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 0+1*(4*j.val+1) = 1+4*j.val
    omega
  rw [hl1]
  rw [SecondEncoder15N1_1]
  have hl2 : laneCoefficients 16 2 (fun j : Fin 64 => FinalMessageValues ⟨0+1*j.val,by omega⟩) = (fun j : Fin 16 => FinalMessageValues ⟨2+4*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 0+1*(4*j.val+2) = 2+4*j.val
    omega
  rw [hl2]
  rw [SecondEncoder15N1_2]
  have hl3 : laneCoefficients 16 3 (fun j : Fin 64 => FinalMessageValues ⟨0+1*j.val,by omega⟩) = (fun j : Fin 16 => FinalMessageValues ⟨3+4*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 0+1*(4*j.val+3) = 3+4*j.val
    omega
  rw [hl3]
  rw [SecondEncoder15N1_3]
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 406159317 0 0 0 0 0 0 0)*b) SecondEncoder15N0_0Even SecondEncoder15N0_0Odd) SecondEncoder15N0_0Join
theorem SecondEncoder15Actual : ConcreteProjection.secondEncoder FinalMessageValues
    (parentIndex (pinnedQueries ⟨15,by omega⟩)) = Second15Value := by
  unfold ConcreteProjection.secondEncoder
  change naturalEval FinalMessageValues (algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (AspisV5FriReleasedLineGeometry.storedLine16X ⟨43973,by omega⟩)) = _
  rw [SecondEncoder15X]
  rw [show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (727907728:ZMod AspisCircleGroupOrder.P) = (word 727907728 0 0 0 0 0 0 0) from embedded_scalar_word 727907728,Second15Value]
  simpa only [Nat.one_mul,Nat.zero_add] using SecondEncoder15N0_0
#print axioms SecondEncoder15X
#print axioms SecondEncoder15Actual
end AspisRefine.PinnedArithmetic
