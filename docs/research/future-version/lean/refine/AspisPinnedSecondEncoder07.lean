import AspisPinnedSecondEncoder06
import AspisPinnedNaturalEvalCells
import AspisPinnedScalarHornerCells
import R1NaturalEmbedding
import AspisPinnedFinalCoordinates
import AspisPinnedSecondValue07
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AspisR1 AspisCircleTensorBinding AspisCircleGroupOrder
open AspisRefine.Pinned
attribute [local irreducible] naturalEval FinalMessageValues word
theorem CirclePower1479647232 : (g^(1479647232:Nat)).val = (2113679202,684659786) := by
  exact circle_power_even 739823616 1116619393 967022059 2113679202 684659786 CirclePower739823616 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (311707206231088968) 2113679202 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2159591169076380374) 684659786 2147483647).mpr (by norm_num))
theorem SecondEncoder07X : AspisV5FriReleasedLineGeometry.storedLine16X ⟨50701,by omega⟩ = (2113679202:ZMod AspisCircleGroupOrder.P) := by
  unfold AspisV5FriReleasedLineGeometry.storedLine16X AspisV5FriReleasedLineGeometry.storedLine16Point AspisV5FriReleasedLineGeometry.line16Point
  change AspisCircleGroupOrder.X (g^(1479647232:Int)) = _
  exact circle_nat_coordinate 1479647232 2113679202 684659786 CirclePower1479647232
theorem SecondEncoder07Double0 : doubledFactor ((word 2113679202 0 0 0 0 0 0 0)) 1 = (word 57359829 0 0 0 0 0 0 0) := by
  have h : doubledFactor (2113679202 : ZMod AspisCircleGroupOrder.P) 1 = 57359829 := doubled_cell _ _ (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (8935279537934713607) 57359829 2147483647).mpr (by norm_num))
  have hm := congrArg (algebraMap (ZMod AspisCircleGroupOrder.P) WideExact) h
  rw [NaturalEmbedding.map_doubledFactor] at hm
  rw [show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (2113679202:ZMod AspisCircleGroupOrder.P) = (word 2113679202 0 0 0 0 0 0 0) from embedded_scalar_word 2113679202,show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (57359829:ZMod AspisCircleGroupOrder.P) = (word 57359829 0 0 0 0 0 0 0) from embedded_scalar_word 57359829] at hm
  exact hm
theorem SecondEncoder07Double1 : doubledFactor ((word 57359829 0 0 0 0 0 0 0)) 1 = (word 2049517551 0 0 0 0 0 0 0) := by
  have h : doubledFactor (57359829 : ZMod AspisCircleGroupOrder.P) 1 = 2049517551 := doubled_cell _ _ (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (6580299965818481) 2049517551 2147483647).mpr (by norm_num))
  have hm := congrArg (algebraMap (ZMod AspisCircleGroupOrder.P) WideExact) h
  rw [NaturalEmbedding.map_doubledFactor] at hm
  rw [show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (57359829:ZMod AspisCircleGroupOrder.P) = (word 57359829 0 0 0 0 0 0 0) from embedded_scalar_word 57359829,show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (2049517551:ZMod AspisCircleGroupOrder.P) = (word 2049517551 0 0 0 0 0 0 0) from embedded_scalar_word 2049517551] at hm
  exact hm
theorem SecondEncoder07Double2 : doubledFactor ((word 2049517551 0 0 0 0 0 0 0)) 1 = (word 582903033 0 0 0 0 0 0 0) := by
  have h : doubledFactor (2049517551 : ZMod AspisCircleGroupOrder.P) 1 = 582903033 := doubled_cell _ _ (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (8401044383714075201) 582903033 2147483647).mpr (by norm_num))
  have hm := congrArg (algebraMap (ZMod AspisCircleGroupOrder.P) WideExact) h
  rw [NaturalEmbedding.map_doubledFactor] at hm
  rw [show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (2049517551:ZMod AspisCircleGroupOrder.P) = (word 2049517551 0 0 0 0 0 0 0) from embedded_scalar_word 2049517551,show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (582903033:ZMod AspisCircleGroupOrder.P) = (word 582903033 0 0 0 0 0 0 0) from embedded_scalar_word 582903033] at hm
  exact hm
theorem SecondEncoder07Double3 : doubledFactor ((word 582903033 0 0 0 0 0 0 0)) 1 = (word 1841002001 0 0 0 0 0 0 0) := by
  have h : doubledFactor (582903033 : ZMod AspisCircleGroupOrder.P) 1 = 1841002001 := doubled_cell _ _ (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (679551891761198177) 1841002001 2147483647).mpr (by norm_num))
  have hm := congrArg (algebraMap (ZMod AspisCircleGroupOrder.P) WideExact) h
  rw [NaturalEmbedding.map_doubledFactor] at hm
  rw [show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (582903033:ZMod AspisCircleGroupOrder.P) = (word 582903033 0 0 0 0 0 0 0) from embedded_scalar_word 582903033,show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (1841002001:ZMod AspisCircleGroupOrder.P) = (word 1841002001 0 0 0 0 0 0 0) from embedded_scalar_word 1841002001] at hm
  exact hm
theorem SecondEncoder07Double4 : doubledFactor ((word 1841002001 0 0 0 0 0 0 0)) 1 = (word 381159811 0 0 0 0 0 0 0) := by
  have h : doubledFactor (1841002001 : ZMod AspisCircleGroupOrder.P) 1 = 381159811 := doubled_cell _ _ (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (6778576735372008001) 381159811 2147483647).mpr (by norm_num))
  have hm := congrArg (algebraMap (ZMod AspisCircleGroupOrder.P) WideExact) h
  rw [NaturalEmbedding.map_doubledFactor] at hm
  rw [show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (1841002001:ZMod AspisCircleGroupOrder.P) = (word 1841002001 0 0 0 0 0 0 0) from embedded_scalar_word 1841002001,show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (381159811:ZMod AspisCircleGroupOrder.P) = (word 381159811 0 0 0 0 0 0 0) from embedded_scalar_word 381159811] at hm
  exact hm
theorem SecondEncoder07Double5 : doubledFactor ((word 381159811 0 0 0 0 0 0 0)) 1 = (word 1768262097 0 0 0 0 0 0 0) := by
  have h : doubledFactor (381159811 : ZMod AspisCircleGroupOrder.P) 1 = 1768262097 := doubled_cell _ _ (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (290565603043111441) 1768262097 2147483647).mpr (by norm_num))
  have hm := congrArg (algebraMap (ZMod AspisCircleGroupOrder.P) WideExact) h
  rw [NaturalEmbedding.map_doubledFactor] at hm
  rw [show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (381159811:ZMod AspisCircleGroupOrder.P) = (word 381159811 0 0 0 0 0 0 0) from embedded_scalar_word 381159811,show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (1768262097:ZMod AspisCircleGroupOrder.P) = (word 1768262097 0 0 0 0 0 0 0) from embedded_scalar_word 1768262097] at hm
  exact hm
theorem SecondEncoder07Twice0 : doubledFactor (word 2113679202 0 0 0 0 0 0 0) 2 = (word 2049517551 0 0 0 0 0 0 0) := by
  rw [show (2:Nat) = 1+1 from rfl,AspisV5FriNaturalBasisRadix4.doubledFactor_add,SecondEncoder07Double0,SecondEncoder07Double1]
theorem SecondEncoder07Twice2 : doubledFactor (word 2049517551 0 0 0 0 0 0 0) 2 = (word 1841002001 0 0 0 0 0 0 0) := by
  rw [show (2:Nat) = 1+1 from rfl,AspisV5FriNaturalBasisRadix4.doubledFactor_add,SecondEncoder07Double2,SecondEncoder07Double3]
theorem SecondEncoder07Twice4 : doubledFactor (word 1841002001 0 0 0 0 0 0 0) 2 = (word 1768262097 0 0 0 0 0 0 0) := by
  rw [show (2:Nat) = 1+1 from rfl,AspisV5FriNaturalBasisRadix4.doubledFactor_add,SecondEncoder07Double4,SecondEncoder07Double5]
theorem SecondEncoder07N2_0Even : (word 1213667367 813612957 1407149891 1066313972 1402109752 1212378485 230946242 1892204200) + (word 1841002001 0 0 0 0 0 0 0) * (word 751593879 808070751 1584866399 35810466 1361495387 1063123509 215986458 1841095909) = (word 222978830 1348146038 1508731325 404028539 1143499218 1524583882 2135428088 1580208632) := by
  exact scalar_horner_cells 1841002001 1213667367 813612957 1407149891 1066313972 1402109752 1212378485 230946242 1892204200 751593879 808070751 1584866399 35810466 1361495387 1063123509 215986458 1841095909 222978830 1348146038 1508731325 404028539 1143499218 1524583882 2135428088 1580208632
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1383685836392019246) 222978830 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1487659870354185708) 1348146038 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2917742213283814290) 1508731325 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (65927140629056438) 404028539 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2506515733221379139) 1143499218 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1957212508591519994) 1524583882 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (397631501597848700) 2135428088 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3389461254394118109) 1580208632 2147483647).mpr (by norm_num))
theorem SecondEncoder07N2_0Odd : (word 965491571 1577915901 90082722 1860944331 981936563 583530391 400888017 390354927) + (word 1841002001 0 0 0 0 0 0 0) * (word 1302875526 934732730 698845500 1146617063 597313715 1779758593 1722077052 1102277409) = (word 1726624480 415975385 1900674729 1504316437 630130108 1379727774 336374834 771599635) := by
  exact scalar_horner_cells 1841002001 965491571 1577915901 90082722 1860944331 981936563 583530391 400888017 390354927 1302875526 934732730 698845500 1146617063 597313715 1779758593 1722077052 1102277409 1726624480 415975385 1900674729 1504316437 630130108 1379727774 336374834 771599635
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2398596451385419097) 1726624480 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1720844827908108631) 415975385 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1286575963979928222) 1900674729 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2110924309224687394) 1504316437 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1099655745521680278) 630130108 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3276539131593474984) 1379727774 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3170347299009069069) 336374834 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2029294916016450336) 771599635 2147483647).mpr (by norm_num))
theorem SecondEncoder07N2_0Join : (word 222978830 1348146038 1508731325 404028539 1143499218 1524583882 2135428088 1580208632) + (word 381159811 0 0 0 0 0 0 0) * (word 1726624480 415975385 1900674729 1504316437 630130108 1379727774 336374834 771599635) = (word 1446020283 1950748393 273827271 25693545 1364626021 553799759 1196485852 1642530692) := by
  exact scalar_horner_cells 381159811 222978830 1348146038 1508731325 404028539 1143499218 1524583882 2135428088 1580208632 1726624480 415975385 1900674729 1504316437 630130108 1379727774 336374834 771599635 1446020283 1950748393 273827271 25693545 1364626021 553799759 1196485852 1642530692
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (658119860687752110) 1446020283 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (158553100475398273) 1950748393 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (724460821986847544) 273827271 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (573384969215141946) 25693545 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (240180274014188806) 1364626021 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (525896779093874596) 553799759 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (128212570288024462) 1196485852 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (294102772624477617) 1642530692 2147483647).mpr (by norm_num))
theorem SecondEncoder07N2_0 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨0+16*j.val,by omega⟩) (word 1841002001 0 0 0 0 0 0 0) = (word 1446020283 1950748393 273827271 25693545 1364626021 553799759 1196485852 1642530692) := by
  rw [natural_eval_four (n := 1),SecondEncoder07Double4,SecondEncoder07Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 381159811 0 0 0 0 0 0 0)*b) SecondEncoder07N2_0Even SecondEncoder07N2_0Odd) SecondEncoder07N2_0Join
theorem SecondEncoder07N2_4Even : (word 826798254 1904578664 1291927052 1994897758 289426841 727445281 869799204 1927009626) + (word 1841002001 0 0 0 0 0 0 0) * (word 1427230089 1648723266 2446663 1517011596 2000549500 628428508 932028528 208088860) = (word 1295285320 1225061755 180855567 696540460 1254636094 1137434101 1034113882 897771140) := by
  exact scalar_horner_cells 1841002001 826798254 1904578664 1291927052 1994897758 289426841 727445281 869799204 1927009626 1427230089 1648723266 2446663 1517011596 2000549500 628428508 932028528 208088860 1295285320 1225061755 180855567 696540460 1254636094 1137434101 1034113882 897771140
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2627533450563206343) 1295285320 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3035302833705833930) 1225061755 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (4504312770699715) 180855567 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2792821385771101354) 696540460 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3683015632888976341) 1254636094 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1156938141440889789) 1137434101 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1715866385906883732) 1034113882 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (383092009572818486) 897771140 2147483647).mpr (by norm_num))
theorem SecondEncoder07N2_4Odd : (word 97059888 1029978200 684868367 976842103 2067396965 1332387641 1084141282 1404862811) + (word 1841002001 0 0 0 0 0 0 0) * (word 1258828241 1939959230 1850357758 1336006516 73321534 1793716322 799233515 500617635) = (word 1766360747 1184687593 480626885 659072393 313736695 1795067090 781291832 1984377103) := by
  exact scalar_horner_cells 1841002001 97059888 1029978200 684868367 976842103 2067396965 1332387641 1084141282 1404862811 1258828241 1939959230 1850357758 1336006516 73321534 1793716322 799233515 500617635 1766360747 1184687593 480626885 659072393 313736695 1795067090 781291832 1984377103
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2317505310693370129) 1766360747 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3571468825318397430) 1184687593 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3406512335728742125) 480626885 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2459590670281880619) 659072393 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (134985092877786499) 313736695 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3302235339360747963) 1795067090 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1471390501465404797) 781291832 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (921638069175750446) 1984377103 2147483647).mpr (by norm_num))
theorem SecondEncoder07N2_4Join : (word 1295285320 1225061755 180855567 696540460 1254636094 1137434101 1034113882 897771140) + (word 381159811 0 0 0 0 0 0 0) * (word 1766360747 1184687593 480626885 659072393 313736695 1795067090 781291832 1984377103) = (word 1235566595 1097091844 1213856721 418634516 1887981654 1290724733 1757385902 1584452544) := by
  exact scalar_horner_cells 381159811 1295285320 1225061755 180855567 696540460 1254636094 1137434101 1034113882 897771140 1766360747 1184687593 480626885 659072393 313736695 1795067090 781291832 1984377103 1235566595 1097091844 1213856721 418634516 1887981654 1290724733 1757385902 1584452544
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (673265729779624137) 1235566595 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (451555300266986678) 1097091844 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (183195652828974302) 1213856721 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (251211909447738183) 418634516 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (119583820624600739) 1887981654 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (684207433894154091) 1290724733 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (297797048055077634) 1757385902 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (756364802429978673) 1584452544 2147483647).mpr (by norm_num))
theorem SecondEncoder07N2_4 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨4+16*j.val,by omega⟩) (word 1841002001 0 0 0 0 0 0 0) = (word 1235566595 1097091844 1213856721 418634516 1887981654 1290724733 1757385902 1584452544) := by
  rw [natural_eval_four (n := 1),SecondEncoder07Double4,SecondEncoder07Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 381159811 0 0 0 0 0 0 0)*b) SecondEncoder07N2_4Even SecondEncoder07N2_4Odd) SecondEncoder07N2_4Join
theorem SecondEncoder07N2_8Even : (word 40985726 2077261552 815186184 1221210842 1266598038 1679999064 600855812 1700107522) + (word 1841002001 0 0 0 0 0 0 0) * (word 2032020984 1186504707 368739285 347985122 1258351098 1129109443 119468654 1066674864) = (word 178247403 765873244 795620531 1986234779 1314006516 601093727 1393683083 1055577128) := by
  exact scalar_horner_cells 1841002001 40985726 2077261552 815186184 1221210842 1266598038 1679999064 600855812 1700107522 2032020984 1186504707 368739285 347985122 1258351098 1129109443 119468654 1066674864 178247403 765873244 795620531 1986234779 1314006516 601093727 1393683083 1055577128
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3740954697658974710) 178247403 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2184357541860180259) 765873244 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (678849762347495469) 795620531 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (640641307141439964) 1986234779 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2316626890645145136) 1314006516 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2078692745590994507) 601093727 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (219942031671632466) 1393683083 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1963750560740510386) 1055577128 2147483647).mpr (by norm_num))
theorem SecondEncoder07N2_8Odd : (word 304505542 569595373 1126667917 1742760777 2052679802 970299213 2121408984 1852620772) + (word 1841002001 0 0 0 0 0 0 0) * (word 750890526 2056811945 1172644005 256225607 1486534926 1124832238 110081123 294948549) = (word 1837973830 1557883945 1507674757 1378656734 488352708 572402390 471054855 1293044173) := by
  exact scalar_horner_cells 1841002001 304505542 569595373 1126667917 1742760777 2052679802 970299213 2121408984 1852620772 750890526 2056811945 1172644005 256225607 1486534926 1124832238 110081123 294948549 1837973830 1557883945 1507674757 1378656734 488352708 572402390 471054855 1293044173
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1382390961202448068) 1837973830 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3786594906995297318) 1557883945 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2158839960792321922) 1507674757 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (471711856937200384) 1378656734 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2736713775375066728) 488352708 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2070818401917607451) 572402390 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (202659569836736107) 471054855 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (543000870753667321) 1293044173 2147483647).mpr (by norm_num))
theorem SecondEncoder07N2_8Join : (word 178247403 765873244 795620531 1986234779 1314006516 601093727 1393683083 1055577128) + (word 381159811 0 0 0 0 0 0 0) * (word 1837973830 1557883945 1507674757 1378656734 488352708 572402390 471054855 1293044173) = (word 318078503 1018122048 13844826 252771916 2123336374 1554228516 918035851 182763971) := by
  exact scalar_horner_cells 381159811 178247403 765873244 795620531 1986234779 1314006516 601093727 1393683083 1055577128 1837973830 1557883945 1507674757 1378656734 488352708 572402390 471054855 1293044173 318078503 1018122048 13844826 252771916 2123336374 1554228516 918035851 182763971
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (700561757843993533) 318078503 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (593802750802007639) 1018122048 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (574665026223211458) 13844826 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (525488542151552053) 252771916 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (186140427196624704) 2123336374 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (218176787389442017) 1554228516 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (179547180896115488) 918035851 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (492856473650908431) 182763971 2147483647).mpr (by norm_num))
theorem SecondEncoder07N2_8 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨8+16*j.val,by omega⟩) (word 1841002001 0 0 0 0 0 0 0) = (word 318078503 1018122048 13844826 252771916 2123336374 1554228516 918035851 182763971) := by
  rw [natural_eval_four (n := 1),SecondEncoder07Double4,SecondEncoder07Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 381159811 0 0 0 0 0 0 0)*b) SecondEncoder07N2_8Even SecondEncoder07N2_8Odd) SecondEncoder07N2_8Join
theorem SecondEncoder07N2_12Even : (word 791729310 1099013888 1545474896 546014370 1055382302 600854957 2017071000 1058194325) + (word 1841002001 0 0 0 0 0 0 0) * (word 770888467 789102194 1194338439 133011904 1639320894 179525265 1889270345 1780791738) = (word 383823298 947332328 463684304 1111305150 203911580 95898341 550507347 1895534247) := by
  exact scalar_horner_cells 1841002001 791729310 1099013888 1545474896 546014370 1055382302 600854957 2017071000 1058194325 770888467 789102194 1194338439 133011904 1639320894 179525265 1889270345 1780791738 383823298 947332328 463684304 1111305150 203911580 95898341 550507347 1895534247
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1419207211086551777) 383823298 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1452738719246504082) 947332328 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2198779457615691335) 463684304 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (244875181966834274) 1111305150 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3017993047190491196) 203911580 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (330506372695910222) 95898341 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3478150487592031345) 550507347 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3278441154080462063) 1895534247 2147483647).mpr (by norm_num))
theorem SecondEncoder07N2_12Odd : (word 878102572 1824698862 588449883 976673936 1935660151 432607327 1589278674 1719400223) + (word 1841002001 0 0 0 0 0 0 0) * (word 1048225283 566912653 422006833 857647012 404532783 1625677519 1380713545 1934286288) = (word 599925390 91182973 1946239624 891588390 428985359 889646863 1554032969 175713420) := by
  exact scalar_horner_cells 1841002001 878102572 1824698862 588449883 976673936 1935660151 432607327 1589278674 1719400223 1048225283 566912653 422006833 857647012 404532783 1625677519 1380713545 1934286288 599925390 91182973 1946239624 891588390 428985359 889646863 1554032969 175713420
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1929784844379893855) 599925390 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1043687330389917515) 91182973 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (776915424577122716) 1946239624 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1578929866220344948) 891588390 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (744745664908758934) 428985359 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2992875565892322846) 889646863 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2541896400742082219) 1554032969 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3561024928434262511) 175713420 2147483647).mpr (by norm_num))
theorem SecondEncoder07N2_12Join : (word 383823298 947332328 463684304 1111305150 203911580 95898341 550507347 1895534247) + (word 381159811 0 0 0 0 0 0 0) * (word 599925390 91182973 1946239624 891588390 428985359 889646863 1554032969 175713420) = (word 1188569622 190005854 435558470 1840870219 994129623 215782801 803409820 503982315) := by
  exact scalar_horner_cells 381159811 383823298 947332328 463684304 1111305150 203911580 95898341 550507347 1895534247 599925390 91182973 1946239624 891588390 428985359 889646863 1554032969 175713420 1188569622 190005854 435558470 1840870219 994129623 215782801 803409820 503982315
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (228667448650324588) 1188569622 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (34755285702430431) 190005854 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (741828327708235368) 435558470 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (339837663333499440) 1840870219 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (163511978562118729) 994129623 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (339097630253721234) 215782801 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (592334913302316206) 803409820 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (66974895852897867) 503982315 2147483647).mpr (by norm_num))
theorem SecondEncoder07N2_12 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨12+16*j.val,by omega⟩) (word 1841002001 0 0 0 0 0 0 0) = (word 1188569622 190005854 435558470 1840870219 994129623 215782801 803409820 503982315) := by
  rw [natural_eval_four (n := 1),SecondEncoder07Double4,SecondEncoder07Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 381159811 0 0 0 0 0 0 0)*b) SecondEncoder07N2_12Even SecondEncoder07N2_12Odd) SecondEncoder07N2_12Join
theorem SecondEncoder07N1_0Even : (word 1446020283 1950748393 273827271 25693545 1364626021 553799759 1196485852 1642530692) + (word 2049517551 0 0 0 0 0 0 0) * (word 1235566595 1097091844 1213856721 418634516 1887981654 1290724733 1757385902 1584452544) = (word 956033908 1919046060 87505999 697701321 1778565127 1970408003 1638499600 23125811) := by
  exact scalar_horner_cells 2049517551 1446020283 1950748393 273827271 25693545 1364626021 553799759 1196485852 1642530692 1235566595 1097091844 1213856721 418634516 1887981654 1290724733 1757385902 1584452544 956033908 1919046060 87505999 697701321 1778565127 1970408003 1638499600 23125811
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2532315423327829128) 956033908 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2248508991287702437) 1919046060 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2487820654362637542) 87505999 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (857998788022083861) 697701321 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3869451537203635375) 1778565127 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2645362994347088642) 1970408003 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3601793251225451854) 1638499600 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3247363299297130436) 23125811 2147483647).mpr (by norm_num))
theorem SecondEncoder07N1_0Odd : (word 318078503 1018122048 13844826 252771916 2123336374 1554228516 918035851 182763971) + (word 2049517551 0 0 0 0 0 0 0) * (word 1188569622 190005854 435558470 1840870219 994129623 215782801 803409820 503982315) = (word 1494315651 1986238071 323189956 1568610263 919122965 333168573 147080380 1256921544) := by
  exact scalar_horner_cells 2049517551 318078503 1018122048 13844826 252771916 2123336374 1554228516 918035851 182763971 1188569622 190005854 435558470 1840870219 994129623 215782801 803409820 503982315 1494315651 1986238071 323189956 1568610263 919122965 333168573 147080380 1256921544
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2435994301192514225) 1494315651 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (389420333583865602) 1986238071 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (892684728765551796) 323189956 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3772895823206485585) 1568610263 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2037486112430849647) 919122965 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (442250639407668867) 333168573 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1646602527653786671) 147080380 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1032920600168874536) 1256921544 2147483647).mpr (by norm_num))
theorem SecondEncoder07N1_0Join : (word 956033908 1919046060 87505999 697701321 1778565127 1970408003 1638499600 23125811) + (word 582903033 0 0 0 0 0 0 0) * (word 1494315651 1986238071 323189956 1568610263 919122965 333168573 147080380 1256921544) = (word 655791987 444249243 1162525558 410457254 436660589 180307426 290651247 2095379879) := by
  exact scalar_horner_cells 582903033 956033908 1919046060 87505999 697701321 1778565127 1970408003 1638499600 23125811 1494315651 1986238071 323189956 1568610263 919122965 333168573 147080380 1256921544 655791987 444249243 1162525558 410457254 436660589 180307426 290651247 2095379879
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (871041126183303391) 655791987 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1157784197765015403) 444249243 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (188388405675042547) 1162525558 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (914347680595329000) 410457254 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (535759565777017972) 436660589 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (194204973672389912) 180307426 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (85733601235292140) 290651247 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (732663380263768763) 2095379879 2147483647).mpr (by norm_num))
theorem SecondEncoder07N1_0 : naturalEval (fun j : Fin 16 => FinalMessageValues ⟨0+4*j.val,by omega⟩) (word 2049517551 0 0 0 0 0 0 0) = (word 655791987 444249243 1162525558 410457254 436660589 180307426 290651247 2095379879) := by
  rw [natural_eval_four (n := 4),SecondEncoder07Double2,SecondEncoder07Twice2]
  have hl0 : laneCoefficients 4 0 (fun j : Fin 16 => FinalMessageValues ⟨0+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨0+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 0+4*(4*j.val+0) = 0+16*j.val
    omega
  rw [hl0]
  rw [SecondEncoder07N2_0]
  have hl1 : laneCoefficients 4 1 (fun j : Fin 16 => FinalMessageValues ⟨0+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨4+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 0+4*(4*j.val+1) = 4+16*j.val
    omega
  rw [hl1]
  rw [SecondEncoder07N2_4]
  have hl2 : laneCoefficients 4 2 (fun j : Fin 16 => FinalMessageValues ⟨0+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨8+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 0+4*(4*j.val+2) = 8+16*j.val
    omega
  rw [hl2]
  rw [SecondEncoder07N2_8]
  have hl3 : laneCoefficients 4 3 (fun j : Fin 16 => FinalMessageValues ⟨0+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨12+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 0+4*(4*j.val+3) = 12+16*j.val
    omega
  rw [hl3]
  rw [SecondEncoder07N2_12]
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 582903033 0 0 0 0 0 0 0)*b) SecondEncoder07N1_0Even SecondEncoder07N1_0Odd) SecondEncoder07N1_0Join
theorem SecondEncoder07N2_1Even : (word 2002895451 953660078 557004559 920382345 1892417994 1292801089 1711431510 1448758410) + (word 1841002001 0 0 0 0 0 0 0) * (word 1240286347 673037698 1145852876 1041509897 748559103 1277064078 817980808 343424958) = (word 1034203848 42289189 628479353 1312176660 960647642 72555978 63628632 655260927) := by
  exact scalar_horner_cells 1841002001 2002895451 953660078 557004559 920382345 1892417994 1292801089 1711431510 1448758410 1240286347 673037698 1145852876 1041509897 748559103 1277064078 817980808 343424958 1034203848 42289189 628479353 1312176660 960647642 72555978 63628632 655260927
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2283369648642875798) 1034203848 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1239063749720093776) 42289189 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2109517438124609435) 628479353 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1917421805358686242) 1312176660 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1378098808382183097) 960647642 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2351077524296021167) 72555978 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1505904306019028318) 63628632 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (632246036320099368) 655260927 2147483647).mpr (by norm_num))
theorem SecondEncoder07N2_1Odd : (word 1472111981 135957766 700456534 1921974776 1274128909 1677442717 949319292 707987642) + (word 1841002001 0 0 0 0 0 0 0) * (word 586924800 1377695922 325141626 1964622932 1501305823 1360114342 938685863 1726292752) = (word 1163278479 119924264 1350638778 730018917 228854644 1631775847 107679024 1652133456) := by
  exact scalar_horner_cells 1841002001 1472111981 135957766 700456534 1921974776 1274128909 1677442717 949319292 707987642 586924800 1377695922 325141626 1964622932 1501305823 1360114342 938685863 1726292752 1163278479 119924264 1350638778 730018917 228854644 1631775847 107679024 1652133456
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1080529732708636781) 1163278479 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2536340949307497688) 119924264 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (598586384774850160) 1350638778 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3616874750944461708) 730018917 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2763907025530080732) 228854644 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2503973226888241059) 1631775847 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1728122553042731155) 107679024 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3178108411451784394) 1652133456 2147483647).mpr (by norm_num))
theorem SecondEncoder07N2_1Join : (word 1034203848 42289189 628479353 1312176660 960647642 72555978 63628632 655260927) + (word 381159811 0 0 0 0 0 0 0) * (word 1163278479 119924264 1350638778 730018917 228854644 1631775847 107679024 1652133456) = (word 1037512134 1577468206 293864236 226669468 778506498 2032995726 732755337 205363827) := by
  exact scalar_horner_cells 381159811 1034203848 42289189 628479353 1312176660 960647642 72555978 63628632 655260927 1163278479 119924264 1350638778 730018917 228854644 1631775847 107679024 1652133456 1037512134 1577468206 293864236 226669468 778506498 2032995726 732755337 205363827
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (443395006230211317) 1037512134 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (45710309842843293) 1577468206 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (514809221980230311) 293864236 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (278253873742321347) 226669468 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (87230193814159926) 778506498 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (621967373509440895) 2032995726 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (41042916500133096) 732755337 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (629726876490997743) 205363827 2147483647).mpr (by norm_num))
theorem SecondEncoder07N2_1 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨1+16*j.val,by omega⟩) (word 1841002001 0 0 0 0 0 0 0) = (word 1037512134 1577468206 293864236 226669468 778506498 2032995726 732755337 205363827) := by
  rw [natural_eval_four (n := 1),SecondEncoder07Double4,SecondEncoder07Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 381159811 0 0 0 0 0 0 0)*b) SecondEncoder07N2_1Even SecondEncoder07N2_1Odd) SecondEncoder07N2_1Join
theorem SecondEncoder07N2_5Even : (word 701766016 1786921711 929497062 45896138 1452004862 952601227 536486153 158584055) + (word 1841002001 0 0 0 0 0 0 0) * (word 1365805159 507202732 734531367 1262848629 1131543424 67322234 1552721576 1738479331) = (word 78372942 425224235 682718989 1160439421 1264345189 1186711004 775025398 2000105351) := by
  exact scalar_horner_cells 1841002001 701766016 1786921711 929497062 45896138 1452004862 952601227 536486153 158584055 1365805159 507202732 734531367 1262848629 1131543424 67322234 1552721576 1738479331 78372942 425224235 682718989 1160439421 1264345189 1186711004 775025398 2000105351
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2514450031396889175) 78372942 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (933761246311588443) 425224235 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1352273717373762429) 682718989 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2324906852995002767) 1160439421 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2083173709254396286) 1264345189 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (123940368458391461) 1186711004 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2858563528948359729) 775025398 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3200543927226725386) 2000105351 2147483647).mpr (by norm_num))
theorem SecondEncoder07N2_5Odd : (word 1699573066 1829985965 1037842756 1048156995 495356252 1641777978 2106411162 827264285) + (word 1841002001 0 0 0 0 0 0 0) * (word 1580943388 847150595 933493053 1665921149 192178774 494935171 1063671361 2136126097) = (word 1672911893 336185743 1021576048 281888996 1575560771 410853013 1139800156 1580049168) := by
  exact scalar_horner_cells 1841002001 1699573066 1829985965 1037842756 1048156995 495356252 1641777978 2106411162 827264285 1580943388 847150595 933493053 1665921149 192178774 494935171 1063671361 2136126097 1672911893 336185743 1021576048 281888996 1575560771 410853013 1139800156 1580049168
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2910519942475292454) 1672911893 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1559605942373326560) 336185743 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1718562579530441809) 1021576048 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3066964169865376144) 281888996 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (353801507979083026) 1575560771 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (911176641818055149) 410853013 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1958221106113804523) 1139800156 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3932612419792584382) 1580049168 2147483647).mpr (by norm_num))
theorem SecondEncoder07N2_5Join : (word 78372942 425224235 682718989 1160439421 1264345189 1186711004 775025398 2000105351) + (word 381159811 0 0 0 0 0 0 0) * (word 1672911893 336185743 1021576048 281888996 1575560771 410853013 1139800156 1580049168) = (word 90520778 1590104459 2026694207 346204169 1591109731 38166539 1474835131 1736733016) := by
  exact scalar_horner_cells 381159811 78372942 425224235 682718989 1160439421 1264345189 1186711004 775025398 2000105351 1672911893 336185743 1021576048 281888996 1575560771 410853013 1139800156 1580049168 90520778 1590104459 2026694207 346204169 1591109731 38166539 1474835131 1736733016
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (637646781033905165) 90520778 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (128140494687998808) 1590104459 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (389383734060525917) 2026694207 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (107444757598779177) 346204169 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (600540446957719470) 1591109731 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (156600657970571547) 38166539 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (434446012813755914) 1474835131 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (602251244245692599) 1736733016 2147483647).mpr (by norm_num))
theorem SecondEncoder07N2_5 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨5+16*j.val,by omega⟩) (word 1841002001 0 0 0 0 0 0 0) = (word 90520778 1590104459 2026694207 346204169 1591109731 38166539 1474835131 1736733016) := by
  rw [natural_eval_four (n := 1),SecondEncoder07Double4,SecondEncoder07Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 381159811 0 0 0 0 0 0 0)*b) SecondEncoder07N2_5Even SecondEncoder07N2_5Odd) SecondEncoder07N2_5Join
theorem SecondEncoder07N2_9Even : (word 1738068416 1038636041 1981653355 1620136026 1954754734 1932749779 1253966448 1154563041) + (word 1841002001 0 0 0 0 0 0 0) * (word 919343220 499620580 1936402594 675935549 1080748348 573538804 1303715547 1571772747) = (word 846293027 195185704 272517580 1671279475 623622116 214698658 2073365386 1236812413) := by
  exact scalar_horner_cells 1841002001 1738068416 1038636041 1981653355 1620136026 1954754734 1932749779 1253966448 1154563041 919343220 499620580 1936402594 675935549 1080748348 573538804 1303715547 1571772747 846293027 195185704 272517580 1671279475 623622116 214698658 2073365386 1236812413
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1692512709363851636) 846293027 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (919802488559416621) 195185704 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3564921052277243949) 272517580 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1244398699876169575) 1671279475 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1989659873200199082) 623622116 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1055886087747896583) 214698658 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2400142932015775995) 2073365386 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2893636773498829788) 1236812413 2147483647).mpr (by norm_num))
theorem SecondEncoder07N2_9Odd : (word 3437992 831071894 2089413953 1804944823 557041174 557859801 1525194956 653704742) + (word 1841002001 0 0 0 0 0 0 0) * (word 1872533969 1705733611 332232435 260704632 1979911412 1286223411 2039816679 1787653285) = (word 1356518209 661104390 1836961055 605521087 516393122 1032034502 845703688 1666088581) := by
  exact scalar_horner_cells 1841002001 3437992 831071894 2089413953 1804944823 557041174 557859801 1525194956 653704742 1872533969 1705733611 332232435 260704632 1979911412 1286223411 2039816679 1787653285 1356518209 661104390 1836961055 605521087 516393122 1032034502 845703688 1666088581
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3447338783872909961) 1356518209 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3140258991855027505) 661104390 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (611640579721516388) 1836961055 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (479957750986913455) 605521087 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3645020871851776586) 516393122 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2367939873941905212) 1032034502 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3755306589237369635) 845703688 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3291073275432928027) 1666088581 2147483647).mpr (by norm_num))
theorem SecondEncoder07N2_9Join : (word 846293027 195185704 272517580 1671279475 623622116 214698658 2073365386 1236812413) + (word 381159811 0 0 0 0 0 0 0) * (word 1356518209 661104390 1836961055 605521087 516393122 1032034502 845703688 1666088581) = (word 1055565895 1910141660 797664228 151078783 251322724 79511028 1634730419 1284371330) := by
  exact scalar_horner_cells 381159811 846293027 195185704 272517580 1671279475 623622116 214698658 2073365386 1236812413 1356518209 661104390 1836961055 605521087 516393122 1032034502 845703688 1666088581 1055565895 1910141660 797664228 151078783 251322724 79511028 1634730419 1284371330
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (517050225006791526) 1055565895 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (251986424538855994) 1910141660 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (700175728810678185) 797664228 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (230800304748714032) 151078783 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (196828305406842058) 251322724 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (393370075942497780) 79511028 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (322348259953448354) 1634730419 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (635046009880030604) 1284371330 2147483647).mpr (by norm_num))
theorem SecondEncoder07N2_9 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨9+16*j.val,by omega⟩) (word 1841002001 0 0 0 0 0 0 0) = (word 1055565895 1910141660 797664228 151078783 251322724 79511028 1634730419 1284371330) := by
  rw [natural_eval_four (n := 1),SecondEncoder07Double4,SecondEncoder07Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 381159811 0 0 0 0 0 0 0)*b) SecondEncoder07N2_9Even SecondEncoder07N2_9Odd) SecondEncoder07N2_9Join
theorem SecondEncoder07N2_13Even : (word 2040755468 716815140 1477303637 773613905 1592352310 281416948 631311106 1835926509) + (word 1841002001 0 0 0 0 0 0 0) * (word 1958184019 1834450816 1665574902 1894693592 1896311131 662530775 324417899 1624795963) = (word 880916227 1116395495 1157101695 212799926 1616259087 927001053 1032776656 1666807210) := by
  exact scalar_horner_cells 1841002001 2040755468 716815140 1477303637 773613905 1592352310 281416948 631311106 1835926509 1958184019 1834450816 1665574902 1894693592 1896311131 662530775 324417899 1624795963 880916227 1116395495 1157101695 212799926 1616259087 927001053 1032776656 1666807210
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3605020699345977487) 880916227 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3377227623708897956) 1116395495 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3066326728874682539) 1157101695 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3488134694927491497) 212799926 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3491112588281925441) 1616259087 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1219720482780497723) 927001053 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (597254001850527005) 1032776656 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2991252620935648472) 1666807210 2147483647).mpr (by norm_num))
theorem SecondEncoder07N2_13Odd : (word 1897859934 1013484353 991383237 885856602 900455215 488174219 1228912004 1510512964) + (word 1841002001 0 0 0 0 0 0 0) * (word 379945446 565465623 1186479859 1113874840 2047470627 1185494922 238835888 1128623140) = (word 543738610 1978303286 158922475 493247346 811391401 1582355557 1357313541 1567949624) := by
  exact scalar_horner_cells 1841002001 1897859934 1013484353 991383237 885856602 900455215 488174219 1228912004 1510512964 379945446 565465623 1186479859 1113874840 2047470627 1185494922 238835888 1128623140 543738610 1978303286 158922475 493247346 811391401 1582355557 1357313541 1567949624
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (699480328254697380) 543738610 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1041023344453195976) 1978303286 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2184311795556581096) 158922475 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2050645810189411442) 493247346 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3769397522196179842) 811391401 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2182498524065513141) 1582355557 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (439697348947523892) 1357313541 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2077797460625416104) 1567949624 2147483647).mpr (by norm_num))
theorem SecondEncoder07N2_13Join : (word 880916227 1116395495 1157101695 212799926 1616259087 927001053 1032776656 1666807210) + (word 381159811 0 0 0 0 0 0 0) * (word 543738610 1978303286 158922475 493247346 811391401 1582355557 1357313541 1567949624) = (word 687124167 1608956662 186842824 1013890070 1670248708 963290689 307823021 70094599) := by
  exact scalar_horner_cells 381159811 880916227 1116395495 1157101695 212799926 1616259087 927001053 1032776656 1666807210 543738610 1978303286 158922475 493247346 811391401 1582355557 1357313541 1567949624 687124167 1608956662 186842824 1013890070 1670248708 963290689 307823021 70094599
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (207251306701918937) 687124167 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (754049707708834441) 1608956662 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (60574861691753920) 186842824 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (188006065390411532) 1013890070 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (309269794668444298) 1670248708 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (603130345967920780) 963290689 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (517353373788077407) 307823021 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (597639384008168274) 70094599 2147483647).mpr (by norm_num))
theorem SecondEncoder07N2_13 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨13+16*j.val,by omega⟩) (word 1841002001 0 0 0 0 0 0 0) = (word 687124167 1608956662 186842824 1013890070 1670248708 963290689 307823021 70094599) := by
  rw [natural_eval_four (n := 1),SecondEncoder07Double4,SecondEncoder07Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 381159811 0 0 0 0 0 0 0)*b) SecondEncoder07N2_13Even SecondEncoder07N2_13Odd) SecondEncoder07N2_13Join
theorem SecondEncoder07N1_1Even : (word 1037512134 1577468206 293864236 226669468 778506498 2032995726 732755337 205363827) + (word 2049517551 0 0 0 0 0 0 0) * (word 90520778 1590104459 2026694207 346204169 1591109731 38166539 1474835131 1736733016) = (word 958262889 356713730 1766044611 1612291509 584545330 1936798622 789013318 1477138523) := by
  exact scalar_horner_cells 2049517551 1037512134 1577468206 293864236 226669468 778506498 2032995726 732755337 205363827 90520778 1590104459 2026694207 346204169 1591109731 38166539 1474835131 1736733016 958262889 356713730 1766044611 1612291509 584545330 1936798622 789013318 1477138523
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (185523924278686812) 958262889 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3258946998221328115) 356713730 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (4153745348050391293) 1766044611 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (709551520821539587) 1612291509 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3261007320029895279) 584545330 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (78222993574421715) 1936798622 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3022700486548639518) 789013318 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3559464797898527643) 1477138523 2147483647).mpr (by norm_num))
theorem SecondEncoder07N1_1Odd : (word 1055565895 1910141660 797664228 151078783 251322724 79511028 1634730419 1284371330) + (word 2049517551 0 0 0 0 0 0 0) * (word 687124167 1608956662 186842824 1013890070 1670248708 963290689 307823021 70094599) = (word 1022330573 699086989 313567266 675099553 1243433985 802650156 1510058251 1711034435) := by
  exact scalar_horner_cells 2049517551 1055565895 1910141660 797664228 151078783 251322724 79511028 1634730419 1284371330 687124167 1608956662 186842824 1013890070 1670248708 963290689 307823021 70094599 1022330573 699086989 313567266 675099553 1243433985 802650156 1510058251 1711034435
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1408273041038320912) 1022330573 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3297584919477516422) 699086989 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (382937647864068252) 313567266 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2077985493400697353) 675099553 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3423204041832396832) 1243433985 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1974281173899893667) 802650156 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (630888685776071990) 1510058251 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (143660112165178379) 1711034435 2147483647).mpr (by norm_num))
theorem SecondEncoder07N1_1Join : (word 958262889 356713730 1766044611 1612291509 584545330 1936798622 789013318 1477138523) + (word 582903033 0 0 0 0 0 0 0) * (word 1022330573 699086989 313567266 675099553 1243433985 802650156 1510058251 1711034435) = (word 1701864250 1020891187 1796423286 708171164 1239599951 1016769514 1699048791 758664659) := by
  exact scalar_horner_cells 582903033 958262889 356713730 1766044611 1612291509 584545330 1936798622 789013318 1477138523 1022330573 699086989 313567266 675099553 1243433985 802650156 1510058251 1711034435 1701864250 1020891187 1796423286 708171164 1239599951 1016769514 1699048791 758664659
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (595919592688590798) 1701864250 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (407499926575651367) 1020891187 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (182779312166962389) 1796423286 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (393517578632935758) 708171164 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (724801441776321835) 1239599951 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (467867212307121770) 1016769514 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (880217535303588601) 1699048791 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (997367163206079878) 758664659 2147483647).mpr (by norm_num))
theorem SecondEncoder07N1_1 : naturalEval (fun j : Fin 16 => FinalMessageValues ⟨1+4*j.val,by omega⟩) (word 2049517551 0 0 0 0 0 0 0) = (word 1701864250 1020891187 1796423286 708171164 1239599951 1016769514 1699048791 758664659) := by
  rw [natural_eval_four (n := 4),SecondEncoder07Double2,SecondEncoder07Twice2]
  have hl0 : laneCoefficients 4 0 (fun j : Fin 16 => FinalMessageValues ⟨1+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨1+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 1+4*(4*j.val+0) = 1+16*j.val
    omega
  rw [hl0]
  rw [SecondEncoder07N2_1]
  have hl1 : laneCoefficients 4 1 (fun j : Fin 16 => FinalMessageValues ⟨1+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨5+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 1+4*(4*j.val+1) = 5+16*j.val
    omega
  rw [hl1]
  rw [SecondEncoder07N2_5]
  have hl2 : laneCoefficients 4 2 (fun j : Fin 16 => FinalMessageValues ⟨1+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨9+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 1+4*(4*j.val+2) = 9+16*j.val
    omega
  rw [hl2]
  rw [SecondEncoder07N2_9]
  have hl3 : laneCoefficients 4 3 (fun j : Fin 16 => FinalMessageValues ⟨1+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨13+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 1+4*(4*j.val+3) = 13+16*j.val
    omega
  rw [hl3]
  rw [SecondEncoder07N2_13]
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 582903033 0 0 0 0 0 0 0)*b) SecondEncoder07N1_1Even SecondEncoder07N1_1Odd) SecondEncoder07N1_1Join
theorem SecondEncoder07N2_2Even : (word 1880912690 660280061 1186833777 297197628 922682951 1337023565 545965685 366803473) + (word 1841002001 0 0 0 0 0 0 0) * (word 1211672466 2007098220 1990770429 1774169198 175930457 1287461035 641631008 1061682432) = (word 682419194 979502511 293825757 367927281 227847070 659635125 72055257 2105721357) := by
  exact scalar_horner_cells 1841002001 1880912690 660280061 1186833777 297197628 922682951 1337023565 545965685 366803473 1211672466 2007098220 1990770429 1774169198 175930457 1287461035 641631008 1061682432 682419194 979502511 293825757 367927281 227847070 659635125 72055257 2105721357
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2230691436343517156) 682419194 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3695071839883818281) 979502511 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3665012344507462206) 293825757 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3266249043927762826) 367927281 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (323888324296527408) 227847070 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2370218342981554600) 659635125 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1181243970177612693) 72055257 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1954559482105349905) 2105721357 2147483647).mpr (by norm_num))
theorem SecondEncoder07N2_2Odd : (word 695333426 1459316988 1376598833 2061015321 1079705427 1111491005 1442601209 1057885874) + (word 1841002001 0 0 0 0 0 0 0) * (word 1729631629 1975984695 467054622 1860482885 712707596 907524256 642022818 1288910147) = (word 995810609 1092557142 608458876 1677377325 1311733515 1949069346 1385544467 1684986093) := by
  exact scalar_horner_cells 1841002001 695333426 1459316988 1376598833 2061015321 1079705427 1111491005 1442601209 1057885874 1729631629 1975984695 467054622 1860482885 712707596 907524256 642022818 1288910147 995810609 1092557142 608458876 1677377325 1311733515 1949069346 1385544467 1684986093
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3184255290677223055) 995810609 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3637791778899691683) 1092557142 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (859848495054897455) 608458876 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3425152716172268206) 1677377325 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1312096111443605023) 1311733515 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1670753972363527261) 1949069346 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1181965294068260027) 1385544467 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2372886160794090021) 1684986093 2147483647).mpr (by norm_num))
theorem SecondEncoder07N2_2Join : (word 682419194 979502511 293825757 367927281 227847070 659635125 72055257 2105721357) + (word 381159811 0 0 0 0 0 0 0) * (word 995810609 1092557142 608458876 1677377325 1311733515 1949069346 1385544467 1684986093) = (word 1974714904 1250884759 1328084087 1745707444 1255574463 1125022436 818829593 570920044) := by
  exact scalar_horner_cells 381159811 682419194 979502511 293825757 367927281 227847070 659635125 72055257 2105721357 995810609 1092557142 608458876 1677377325 1311733515 1949069346 1385544467 1684986093 1974714904 1250884759 1328084087 1745707444 1255574463 1125022436 818829593 570920044
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (379562984200654093) 1974714904 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (416438874730922673) 1250884759 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (231920070471258193) 1328084087 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (639348824540612856) 1745707444 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (499980098887612735) 1255574463 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (742906904206888731) 1125022436 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (528113867245870994) 818829593 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (642248982851229780) 570920044 2147483647).mpr (by norm_num))
theorem SecondEncoder07N2_2 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨2+16*j.val,by omega⟩) (word 1841002001 0 0 0 0 0 0 0) = (word 1974714904 1250884759 1328084087 1745707444 1255574463 1125022436 818829593 570920044) := by
  rw [natural_eval_four (n := 1),SecondEncoder07Double4,SecondEncoder07Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 381159811 0 0 0 0 0 0 0)*b) SecondEncoder07N2_2Even SecondEncoder07N2_2Odd) SecondEncoder07N2_2Join
theorem SecondEncoder07N2_6Even : (word 1734560868 546381972 1639882131 1252371562 893595628 1094481224 76206554 443509071) + (word 1841002001 0 0 0 0 0 0 0) * (word 1400394723 422684986 1748176610 103254916 107062810 1179612014 1103261431 804441243) = (word 510342832 366299476 1214831607 273119344 281392036 1868068047 1936124789 1362259143) := by
  exact scalar_horner_cells 1841002001 1734560868 546381972 1639882131 1252371562 893595628 1094481224 76206554 443509071 1400394723 422684986 1748176610 103254916 107062810 1179612014 1103261431 804441243 510342832 366299476 1214831607 273119344 281392036 1868068047 1936124789 1362259143
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2578129488967401591) 510342832 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (778163905565038958) 366299476 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3218396638751278741) 1214831607 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (190092508221458478) 273119344 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (197102848336278438) 281392036 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2171668079272121238) 1868068047 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2031106502173329985) 1936124789 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1480977938493436314) 1362259143 2147483647).mpr (by norm_num))
theorem SecondEncoder07N2_6Odd : (word 654256867 1416688936 190582695 1719892130 2022121743 182689139 1423723770 1484067363) + (word 1841002001 0 0 0 0 0 0 0) * (word 2026615258 1349724939 646327374 191484995 1347318141 1997866085 2125028805 1540710641) = (word 877450451 653182977 649175581 236669178 1513337262 1076675186 466685742 135580451) := by
  exact scalar_horner_cells 1841002001 654256867 1416688936 190582695 1719892130 2022121743 182689139 1423723770 1484067363 2026615258 1349724939 646327374 191484995 1347318141 1997866085 2125028805 1540710641 877450451 653182977 649175581 236669178 1513337262 1076675186 466685742 135580451
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3731002745889388125) 877450451 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2484846314915291875) 653182977 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1189889989025658069) 649175581 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (352524260676367125) 236669178 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2480415395586721884) 1513337262 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3678075460397725224) 1076675186 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3912182283611362575) 466685742 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2836451374527060004) 135580451 2147483647).mpr (by norm_num))
theorem SecondEncoder07N2_6Join : (word 510342832 366299476 1214831607 273119344 281392036 1868068047 1936124789 1362259143) + (word 381159811 0 0 0 0 0 0 0) * (word 877450451 653182977 649175581 236669178 1513337262 1076675186 466685742 135580451) = (word 942141586 1152298843 1572339684 805278510 1133203771 1919544749 1793735474 865192984) := by
  exact scalar_horner_cells 381159811 510342832 366299476 1214831607 273119344 281392036 1868068047 1936124789 1362259143 877450451 653182977 649175581 236669178 1513337262 1076675186 466685742 135580451 942141586 1152298843 1572339684 805278510 1133203771 1919544749 1793735474 865192984
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (334448848575367593) 942141586 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (248967100428036823) 1152298843 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (247439642974606798) 1572339684 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (90208779429124702) 805278510 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (576823345044569518) 1133203771 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (410385312272217893) 1919544749 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (177881851153239551) 1793735474 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (51677820440713904) 865192984 2147483647).mpr (by norm_num))
theorem SecondEncoder07N2_6 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨6+16*j.val,by omega⟩) (word 1841002001 0 0 0 0 0 0 0) = (word 942141586 1152298843 1572339684 805278510 1133203771 1919544749 1793735474 865192984) := by
  rw [natural_eval_four (n := 1),SecondEncoder07Double4,SecondEncoder07Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 381159811 0 0 0 0 0 0 0)*b) SecondEncoder07N2_6Even SecondEncoder07N2_6Odd) SecondEncoder07N2_6Join
theorem SecondEncoder07N2_10Even : (word 81466254 1563301421 217830750 1781109876 1736384049 144298571 839653157 1077327547) + (word 1841002001 0 0 0 0 0 0 0) * (word 1077550674 1865434086 1617690904 189370635 1377716938 1338708756 227398819 1443889058) = (word 1504080120 1694666072 333064095 1050506646 1005535564 669325606 1042938048 1446577903) := by
  exact scalar_horner_cells 1841002001 81466254 1563301421 217830750 1781109876 1736384049 144298571 839653157 1077327547 1077550674 1865434086 1617690904 189370635 1377716938 1338708756 227398819 1443889058 1504080120 1694666072 333064095 1050506646 1005535564 669325606 1042938048 1446577903
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1983772947094364928) 1504080120 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3434267886622907507) 1694666072 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2978172191481329654) 333064095 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (348631719746750511) 1050506646 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2536379641405976987) 1005535564 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2464565498696519327) 669325606 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (418641681643689976) 1042938048 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2658202646077332605) 1446577903 2147483647).mpr (by norm_num))
theorem SecondEncoder07N2_10Odd : (word 1327547215 1198723222 1626757231 1539824390 917129150 1477045477 1691691957 647484010) + (word 1841002001 0 0 0 0 0 0 0) * (word 922278865 1324991809 1249854805 904317839 2113865559 1300060568 100017089 2028993762) = (word 1757749158 774142880 324246726 345621443 1972146578 824126180 247453457 668681454) := by
  exact scalar_horner_cells 1841002001 1327547215 1198723222 1626757231 1539824390 917129150 1477045477 1691691957 647484010 922278865 1324991809 1249854805 904317839 2113865559 1300060568 100017089 2028993762 1757749158 774142880 324246726 345621443 1972146578 824126180 247453457 668681454
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1697917237272556080) 1757749158 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2439312572876333031) 774142880 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2300985198591222036) 324246726 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1664850952678820229) 345621443 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3891630724881112709) 1972146578 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2393414108586242045) 824126180 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (184131662674887046) 247453457 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3735381576506001772) 668681454 2147483647).mpr (by norm_num))
theorem SecondEncoder07N2_10Join : (word 1504080120 1694666072 333064095 1050506646 1005535564 669325606 1042938048 1446577903) + (word 381159811 0 0 0 0 0 0 0) * (word 1757749158 774142880 324246726 345621443 1972146578 824126180 247453457 668681454) = (word 2055929217 1832324439 501514116 721324438 365497557 1475480485 364563784 1996269755) := by
  exact scalar_horner_cells 381159811 1504080120 1694666072 333064095 1050506646 1005535564 669325606 1042938048 1446577903 1757749158 774142880 324246726 345621443 1972146578 824126180 247453457 668681454 2055929217 1832324439 501514116 721324438 365497557 1475480485 364563784 1996269755
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (669983338352769258) 2055929217 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (295072155522461752) 1832324439 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (123589821132592881) 501514116 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (131737004941933919) 721324438 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (751703017940312322) 365497557 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (314123779678277586) 1475480485 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (94319313944354675) 364563784 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (254874498072423097) 1996269755 2147483647).mpr (by norm_num))
theorem SecondEncoder07N2_10 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨10+16*j.val,by omega⟩) (word 1841002001 0 0 0 0 0 0 0) = (word 2055929217 1832324439 501514116 721324438 365497557 1475480485 364563784 1996269755) := by
  rw [natural_eval_four (n := 1),SecondEncoder07Double4,SecondEncoder07Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 381159811 0 0 0 0 0 0 0)*b) SecondEncoder07N2_10Even SecondEncoder07N2_10Odd) SecondEncoder07N2_10Join
theorem SecondEncoder07N2_14Even : (word 957752921 125264841 891846573 610486465 2109076135 49218582 372688874 8561597) + (word 1841002001 0 0 0 0 0 0 0) * (word 1004505928 1022597149 1565631316 1432639353 1457205385 158525068 1613242693 976766208) = (word 1443734156 103911256 1798914223 1140219811 1579953516 640846409 2030881574 1727424359) := by
  exact scalar_horner_cells 1841002001 957752921 125264841 891846573 610486465 2109076135 49218582 372688874 8561597 1004505928 1022597149 1565631316 1432639353 1457205385 158525068 1613242693 976766208 1443734156 103911256 1798914223 1140219811 1579953516 640846409 2030881574 1727424359
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1849297424422114849) 1443734156 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1882603397651159990) 103911256 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2882330386476109889) 1798914223 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2637491916194831818) 1140219811 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2682718031762051520) 1579953516 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (291844967445879650) 640846409 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2969983026284317567) 2030881574 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1798228543445743805) 1727424359 2147483647).mpr (by norm_num))
theorem SecondEncoder07N2_14Odd : (word 1592261697 61738824 1565083106 77946543 938268265 953093326 1649156379 497586824) + (word 1841002001 0 0 0 0 0 0 0) * (word 854945702 941065007 1023041188 1402387984 1060180522 960615987 1540585618 1851075825) = (word 1251773677 438344500 2073799011 2057053932 1701362853 1044427672 4783904 61391620) := by
  exact scalar_horner_cells 1841002001 1592261697 61738824 1565083106 77946543 938268265 953093326 1649156379 497586824 854945702 941065007 1023041188 1402387984 1060180522 960615987 1540585618 1851075825 1251773677 438344500 2073799011 2057053932 1701362853 1044427672 4783904 61391620
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1573956749720611399) 1251773677 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1732502561019817831) 438344500 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1883420875778500294) 2073799011 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2581799084800302527) 2057053932 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1951794463361492787) 1701362853 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1768495955212683313) 1044427672 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2836221207098977997) 4783904 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3407834298325312649) 61391620 2147483647).mpr (by norm_num))
theorem SecondEncoder07N2_14Join : (word 1443734156 103911256 1798914223 1140219811 1579953516 640846409 2030881574 1727424359) + (word 381159811 0 0 0 0 0 0 0) * (word 1251773677 438344500 2073799011 2057053932 1701362853 1044427672 4783904 61391620) = (word 984892322 341375601 2079187816 1453307564 1207849312 2011916689 1315728724 951294678) := by
  exact scalar_horner_cells 381159811 1443734156 103911256 1798914223 1140219811 1579953516 640846409 2030881574 1727424359 1251773677 438344500 2073799011 2057053932 1701362853 1044427672 4783904 61391620 984892322 341375601 2079187816 1453307564 1207849312 2011916689 1315728724 951294678
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (477125819583829203) 984892322 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (167079306876800756) 341375601 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (790448840883661144) 2079187816 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (784066289078146663) 1453307564 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (648491145071854299) 1207849312 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (398093854703536401) 2011916689 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1823433975363718) 1315728724 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (23400020003608179) 951294678 2147483647).mpr (by norm_num))
theorem SecondEncoder07N2_14 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨14+16*j.val,by omega⟩) (word 1841002001 0 0 0 0 0 0 0) = (word 984892322 341375601 2079187816 1453307564 1207849312 2011916689 1315728724 951294678) := by
  rw [natural_eval_four (n := 1),SecondEncoder07Double4,SecondEncoder07Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 381159811 0 0 0 0 0 0 0)*b) SecondEncoder07N2_14Even SecondEncoder07N2_14Odd) SecondEncoder07N2_14Join
theorem SecondEncoder07N1_2Even : (word 1974714904 1250884759 1328084087 1745707444 1255574463 1125022436 818829593 570920044) + (word 2049517551 0 0 0 0 0 0 0) * (word 942141586 1152298843 1572339684 805278510 1133203771 1919544749 1793735474 865192984) = (word 1235073026 997925905 1390549094 1396757189 1949360115 655325841 1703664533 1313622565) := by
  exact scalar_horner_cells 2049517551 1974714904 1250884759 1328084087 1745707444 1255574463 1125022436 818829593 570920044 942141586 1152298843 1572339684 805278510 1133203771 1919544749 1793735474 865192984 1235073026 997925905 1390549094 1396757189 1949360115 655325841 1703664533 1313622565
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1930935718008690790) 1235073026 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2361656703976378252) 997925905 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3222537779819877971) 1390549094 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1650432441433836454) 1396757189 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2322521018779459284) 1949360115 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3934140654130412135) 655325841 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3676292336633133767) 1703664533 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1773228206280982228) 1313622565 2147483647).mpr (by norm_num))
theorem SecondEncoder07N1_2Odd : (word 2055929217 1832324439 501514116 721324438 365497557 1475480485 364563784 1996269755) + (word 2049517551 0 0 0 0 0 0 0) * (word 984892322 341375601 2079187816 1453307564 1207849312 2011916689 1315728724 951294678) = (word 1867845 66350436 9386809 1797676149 397553905 511352949 652818971 1101282130) := by
  exact scalar_horner_cells 2049517551 2055929217 1832324439 501514116 721324438 365497557 1475480485 364563784 1996269755 984892322 341375601 2079187816 1453307564 1207849312 2011916689 1315728724 951294678 1867845 66350436 9386809 1797676149 397553905 511352949 652818971 1101282130
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2018554101840072639) 1867845 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (699655287564997590) 66350436 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (4261331921218872732) 9386809 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2978579360140380202) 1797676149 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2475508364272772469) 397553905 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (4123458566730789124) 511352949 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2696609112557398708) 652818971 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1949695140730163333) 1101282130 2147483647).mpr (by norm_num))
theorem SecondEncoder07N1_2Join : (word 1235073026 997925905 1390549094 1396757189 1949360115 655325841 1703664533 1313622565) + (word 582903033 0 0 0 0 0 0 0) * (word 1867845 66350436 9386809 1797676149 397553905 511352949 652818971 1101282130) = (word 1689201558 138373461 1472845727 1301939865 1995256462 1545545998 431079468 1256409145) := by
  exact scalar_horner_cells 582903033 1235073026 997925905 1390549094 1396757189 1949360115 655325841 1703664533 1313622565 1867845 66350436 9386809 1797676149 397553905 511352949 652818971 1101282130 1689201558 138373461 1472845727 1301939865 1995256462 1545545998 431079468 1256409145
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1088773750746911) 1689201558 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (38675871383198293) 138373461 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (5471600826840791) 1472845727 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1047870881000617106) 1301939865 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (231735378954853980) 1995256462 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (298069185560920158) 1545545998 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (380530159899503576) 431079468 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (641940695079322855) 1256409145 2147483647).mpr (by norm_num))
theorem SecondEncoder07N1_2 : naturalEval (fun j : Fin 16 => FinalMessageValues ⟨2+4*j.val,by omega⟩) (word 2049517551 0 0 0 0 0 0 0) = (word 1689201558 138373461 1472845727 1301939865 1995256462 1545545998 431079468 1256409145) := by
  rw [natural_eval_four (n := 4),SecondEncoder07Double2,SecondEncoder07Twice2]
  have hl0 : laneCoefficients 4 0 (fun j : Fin 16 => FinalMessageValues ⟨2+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨2+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 2+4*(4*j.val+0) = 2+16*j.val
    omega
  rw [hl0]
  rw [SecondEncoder07N2_2]
  have hl1 : laneCoefficients 4 1 (fun j : Fin 16 => FinalMessageValues ⟨2+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨6+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 2+4*(4*j.val+1) = 6+16*j.val
    omega
  rw [hl1]
  rw [SecondEncoder07N2_6]
  have hl2 : laneCoefficients 4 2 (fun j : Fin 16 => FinalMessageValues ⟨2+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨10+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 2+4*(4*j.val+2) = 10+16*j.val
    omega
  rw [hl2]
  rw [SecondEncoder07N2_10]
  have hl3 : laneCoefficients 4 3 (fun j : Fin 16 => FinalMessageValues ⟨2+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨14+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 2+4*(4*j.val+3) = 14+16*j.val
    omega
  rw [hl3]
  rw [SecondEncoder07N2_14]
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 582903033 0 0 0 0 0 0 0)*b) SecondEncoder07N1_2Even SecondEncoder07N1_2Odd) SecondEncoder07N1_2Join
theorem SecondEncoder07N2_3Even : (word 1362666293 911857269 1552563394 149296628 952313246 2120128743 646266367 770823197) + (word 1841002001 0 0 0 0 0 0 0) * (word 756028143 1888813554 1972575303 2070576874 666077865 1433541773 1072857355 967758545) = (word 1983561280 896420025 1107316461 305385214 2115324374 1901775899 1442188002 1155040289) := by
  exact scalar_horner_cells 1841002001 1362666293 911857269 1552563394 149296628 952313246 2120128743 646266367 770823197 756028143 1888813554 1972575303 2070576874 666077865 1433541773 1072857355 967758545 1983561280 896420025 1107316461 305385214 2115324374 1901775899 1442188002 1155040289
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1391849325437980436) 1983561280 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3477309533341778823) 896420025 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3631515081498744697) 1107316461 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3811936168407621502) 305385214 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1226250683239121111) 2115324374 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2639153274730216516) 1901775899 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1975132537988833722) 1442188002 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1781645418600671742) 1155040289 2147483647).mpr (by norm_num))
theorem SecondEncoder07N2_3Odd : (word 773225407 536336896 1832688748 694768904 178865529 179821784 1259195074 2106577592) + (word 1841002001 0 0 0 0 0 0 0) * (word 1233431217 770320347 296381319 130711738 1626102696 179322177 1006726690 1818054735) = (word 31788157 507057644 1021311289 1170044936 996803683 1900847015 271638590 1549909155) := by
  exact scalar_horner_cells 1841002001 773225407 536336896 1832688748 694768904 178865529 179821784 1259195074 2106577592 1233431217 770320347 296381319 130711738 1626102696 179322177 1006726690 1818054735 31788157 507057644 1021311289 1170044936 996803683 1900847015 271638590 1549909155
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2270749339366090624) 31788157 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1418161300774351243) 507057644 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (545638603170708067) 1021311289 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (240640571906956642) 1170044936 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2993658317346360225) 996803683 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (330132486860497961) 1900847015 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1853385852009301764) 271638590 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3347042407169102327) 1549909155 2147483647).mpr (by norm_num))
theorem SecondEncoder07N2_3Join : (word 1983561280 896420025 1107316461 305385214 2115324374 1901775899 1442188002 1155040289) + (word 381159811 0 0 0 0 0 0 0) * (word 31788157 507057644 1021311289 1170044936 996803683 1900847015 271638590 1549909155) = (word 873373379 1030164624 1512430954 1837193538 1395697937 1263628178 1514841757 571172435) := by
  exact scalar_horner_cells 381159811 1983561280 896420025 1107316461 305385214 2115324374 1901775899 1442188002 1155040289 31788157 507057644 1021311289 1170044936 996803683 1900847015 271638590 1549909155 873373379 1030164624 1512430954 1837193538 1395697937 1263628178 1514841757 571172435
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (12116369897719607) 873373379 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (193269996649565309) 1030164624 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (389282818994722840) 1512430954 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (445974106972652310) 1837193538 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (379941505531708287) 1395697937 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (724526490879090064) 1263628178 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (103537715066894492) 1514841757 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (590763081742009994) 571172435 2147483647).mpr (by norm_num))
theorem SecondEncoder07N2_3 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨3+16*j.val,by omega⟩) (word 1841002001 0 0 0 0 0 0 0) = (word 873373379 1030164624 1512430954 1837193538 1395697937 1263628178 1514841757 571172435) := by
  rw [natural_eval_four (n := 1),SecondEncoder07Double4,SecondEncoder07Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 381159811 0 0 0 0 0 0 0)*b) SecondEncoder07N2_3Even SecondEncoder07N2_3Odd) SecondEncoder07N2_3Join
theorem SecondEncoder07N2_7Even : (word 569767527 1427717573 1504072235 766459532 1136083084 527494939 376967863 1273957856) + (word 1841002001 0 0 0 0 0 0 0) * (word 1353093512 731853579 67160740 1619860889 236269217 1263539210 832904608 769335086) = (word 1066812954 966862793 1482025080 960187938 525023458 786259275 1820727957 1539642599) := by
  exact scalar_horner_cells 1841002001 569767527 1427717573 1504072235 766459532 1136083084 527494939 376967863 1273957856 1353093512 731853579 67160740 1619860889 236269217 1263539210 832904608 769335086 1066812954 966862793 1482025080 960187938 525023458 786259275 1820727957 1539642599
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2491047863701885039) 1066812954 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1347343904805729152) 966862793 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (123643058232712975) 1482025080 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2982167138757098421) 960187938 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (434972102407786301) 525023458 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2326178214479454149) 786259275 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1533379050347088471) 1820727957 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1416347434039464942) 1539642599 2147483647).mpr (by norm_num))
theorem SecondEncoder07N2_7Odd : (word 588560971 1983147768 828165522 132028568 1093531756 2016444521 874627610 1900437752) + (word 1841002001 0 0 0 0 0 0 0) * (word 903084279 1434180133 2016368744 570529293 939267574 739215321 923820497 911424067) = (word 545027081 491430652 1111617994 1187624171 599489122 1411337430 154021633 774607036) := by
  exact scalar_horner_cells 1841002001 588560971 1983147768 828165522 132028568 1093531756 2016444521 874627610 1900437752 903084279 1434180133 2016368744 570529293 939267574 739215321 923820497 911424067 545027081 491430652 1111617994 1187624171 599489122 1411337430 154021633 774607036
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1662579965299203250) 545027081 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2640328496630593901) 491430652 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3712138893286022266) 1111617994 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1050345570174143861) 1187624171 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1729193484301947330) 599489122 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1360896887147301842) 1411337430 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1700755384416442107) 154021633 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1677933533006995819) 774607036 2147483647).mpr (by norm_num))
theorem SecondEncoder07N2_7Join : (word 1066812954 966862793 1482025080 960187938 525023458 786259275 1820727957 1539642599) + (word 381159811 0 0 0 0 0 0 0) * (word 545027081 491430652 1111617994 1187624171 599489122 1411337430 154021633 774607036) = (word 1905660151 685792312 1116165661 1363646386 1750066232 22251841 522736703 997761034) := by
  exact scalar_horner_cells 381159811 1066812954 966862793 1482025080 960187938 525023458 786259275 1820727957 1539642599 545027081 491430652 1111617994 1187624171 599489122 1411337430 154021633 774607036 1905660151 685792312 1116165661 1363646386 1750066232 22251841 522736703 997761034
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (207742420250654645) 1905660151 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (187313615402789565) 685792312 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (423704105979264214) 1116165661 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (452674605517579619) 1363646386 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (228501160963099400) 1750066232 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (537945108862285005) 22251841 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (58706858344919320) 522736703 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (295249072980672795) 997761034 2147483647).mpr (by norm_num))
theorem SecondEncoder07N2_7 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨7+16*j.val,by omega⟩) (word 1841002001 0 0 0 0 0 0 0) = (word 1905660151 685792312 1116165661 1363646386 1750066232 22251841 522736703 997761034) := by
  rw [natural_eval_four (n := 1),SecondEncoder07Double4,SecondEncoder07Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 381159811 0 0 0 0 0 0 0)*b) SecondEncoder07N2_7Even SecondEncoder07N2_7Odd) SecondEncoder07N2_7Join
theorem SecondEncoder07N2_11Even : (word 1706684148 921988922 1154085551 662839737 1908473997 360723301 765506805 1449232563) + (word 1841002001 0 0 0 0 0 0 0) * (word 1339962493 1073833835 520806336 1910940601 598849932 1244099351 2020040453 2037057138) = (word 1953774144 1841270397 595724158 1175617137 2146597228 1300931574 1126805321 1657960477) := by
  exact scalar_horner_cells 1841002001 1706684148 921988922 1154085551 662839737 1908473997 360723301 765506805 1449232563 1339962493 1073833835 520806336 1910940601 598849932 1244099351 2020040453 2037057138 1953774144 1841270397 595724158 1175617137 2146597228 1300931574 1126805321 1657960477
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2466873632584632641) 1953774144 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1976930239898492757) 1841270397 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (958805507863563887) 595724158 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3518045470895982338) 1175617137 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1102483925019187929) 2146597228 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2290389394994524652) 1300931574 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3718898516839453258) 1126805321 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3750226268658565701) 1657960477 2147483647).mpr (by norm_num))
theorem SecondEncoder07N2_11Odd : (word 181495091 1917637105 1800899294 432504816 181186600 268396836 1557560603 1348734091) + (word 1841002001 0 0 0 0 0 0 0) * (word 1392561343 462937713 362938346 1686835687 79801046 1812202781 437866733 131412183) = (word 367805944 2031970865 730400758 640866160 214798123 141016046 1615913681 1490250008) := by
  exact scalar_horner_cells 1841002001 181495091 1917637105 1800899294 432504816 181186600 268396836 1557560603 1348734091 1392561343 462937713 362938346 1686835687 79801046 1812202781 437866733 131412183 367805944 2031970865 730400758 640866160 214798123 141016046 1615913681 1490250008
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2563708219159742434) 367805944 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (852269257889000818) 2031970865 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (668170223026529640) 730400758 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3105467875557714503) 640866160 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (146913885549079646) 214798123 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3336268946307161617) 141016046 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (806113533181893336) 1615913681 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (241930093207512274) 1490250008 2147483647).mpr (by norm_num))
theorem SecondEncoder07N2_11Join : (word 1953774144 1841270397 595724158 1175617137 2146597228 1300931574 1126805321 1657960477) + (word 381159811 0 0 0 0 0 0 0) * (word 367805944 2031970865 730400758 640866160 214798123 141016046 1615913681 1490250008) = (word 418767221 255840282 544400886 452023733 1649998970 1221138123 1909947302 1857496054) := by
  exact scalar_horner_cells 381159811 1953774144 1841270397 595724158 1175617137 2146597228 1300931574 1126805321 1657960477 367805944 2031970865 730400758 640866160 214798123 141016046 1615913681 1490250008 418767221 255840282 544400886 452023733 1649998970 1221138123 1909947302 1857496054
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (140192846053490728) 418767221 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (774505632702176912) 255840282 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (278399415469260896) 544400886 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (244272425597512897) 452023733 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (81872414112431981) 1649998970 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (53749650742258880) 1221138123 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (615921354369079612) 1909947302 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (568023413049988965) 1857496054 2147483647).mpr (by norm_num))
theorem SecondEncoder07N2_11 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨11+16*j.val,by omega⟩) (word 1841002001 0 0 0 0 0 0 0) = (word 418767221 255840282 544400886 452023733 1649998970 1221138123 1909947302 1857496054) := by
  rw [natural_eval_four (n := 1),SecondEncoder07Double4,SecondEncoder07Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 381159811 0 0 0 0 0 0 0)*b) SecondEncoder07N2_11Even SecondEncoder07N2_11Odd) SecondEncoder07N2_11Join
theorem SecondEncoder07N2_15Even : (word 1739234899 1697759587 959978287 1273913376 1086921205 2138272825 1925879882 1533915518) + (word 1841002001 0 0 0 0 0 0 0) * (word 1773492390 1851153202 1624910221 909678176 2081799927 1049870639 1464528567 94345376) = (word 1299399496 1293155662 1826781949 1637627197 403562805 407464560 1582265271 1829943407) := by
  exact scalar_horner_cells 1841002001 1739234899 1697759587 959978287 1273913376 1086921205 2138272825 1925879882 1533915518 1773492390 1851153202 1624910221 909678176 2081799927 1049870639 1464528567 94345376 1299399496 1293155662 1826781949 1637627197 403562805 407464560 1582265271 1829943407
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3265003040487507289) 1299399496 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3407976750737316789) 1293155662 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2991462969266330508) 1826781949 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1674719343555943552) 1637627197 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3832597832375575132) 403562805 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1932813949328421464) 407464560 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2696200024294542449) 1582265271 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (173690027535012894) 1829943407 2147483647).mpr (by norm_num))
theorem SecondEncoder07N2_15Odd : (word 1640131817 189315871 550290793 1859592344 626169717 439822314 1890981756 859698715) + (word 1841002001 0 0 0 0 0 0 0) * (word 32228253 2052381846 1573135816 1915509097 317914350 219372887 1175271043 1147703641) = (word 1827233055 822735294 1438110442 1536389328 270779166 709433479 58060935 1020714664) := by
  exact scalar_horner_cells 1841002001 1640131817 189315871 550290793 1859592344 626169717 439822314 1890981756 859698715 32228253 2052381846 1573135816 1915509097 317914350 219372887 1175271043 1147703641 1827233055 822735294 1438110442 1536389328 270779166 709433479 58060935 1020714664
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (59332279901866070) 1827233055 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3778439085491389717) 822735294 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2896146185651058609) 1438110442 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3526456082370295441) 1536389328 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (585280955122784067) 270779166 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (403865924371969201) 709433479 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2163676343771338799) 58060935 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2112924700495684356) 1020714664 2147483647).mpr (by norm_num))
theorem SecondEncoder07N2_15Join : (word 1299399496 1293155662 1826781949 1637627197 403562805 407464560 1582265271 1829943407) + (word 381159811 0 0 0 0 0 0 0) * (word 1827233055 822735294 1438110442 1536389328 270779166 709433479 58060935 1020714664) = (word 1757459636 1542362885 63207834 1925661137 1889804723 269947636 1153664751 543619090) := by
  exact scalar_horner_cells 381159811 1299399496 1293155662 1826781949 1637627197 403562805 407464560 1582265271 1829943407 1827233055 822735294 1438110442 1536389328 270779166 709433479 58060935 1020714664 1757459636 1542362885 63207834 1925661137 1889804723 269947636 1153664751 543619090
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (696467807196152101) 1757459636 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (313593630457225096) 1542362885 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (548149906096628411) 63207834 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (585609867520524205) 1925661137 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (103210136138860431) 1889804723 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (270407531180177029) 269947636 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (22130496593348556) 1153664751 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (389055410245111911) 543619090 2147483647).mpr (by norm_num))
theorem SecondEncoder07N2_15 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨15+16*j.val,by omega⟩) (word 1841002001 0 0 0 0 0 0 0) = (word 1757459636 1542362885 63207834 1925661137 1889804723 269947636 1153664751 543619090) := by
  rw [natural_eval_four (n := 1),SecondEncoder07Double4,SecondEncoder07Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 381159811 0 0 0 0 0 0 0)*b) SecondEncoder07N2_15Even SecondEncoder07N2_15Odd) SecondEncoder07N2_15Join
theorem SecondEncoder07N1_3Even : (word 873373379 1030164624 1512430954 1837193538 1395697937 1263628178 1514841757 571172435) + (word 2049517551 0 0 0 0 0 0 0) * (word 1905660151 685792312 1116165661 1363646386 1750066232 22251841 522736703 997761034) = (word 1974772745 820292956 1891700652 612922705 34664706 954500671 932862814 644246884) := by
  exact scalar_horner_cells 2049517551 873373379 1030164624 1512430954 1837193538 1395697937 1263628178 1514841757 571172435 1905660151 685792312 1116165661 1363646386 1750066232 22251841 522736703 997761034 1974772745 820292956 1891700652 612922705 34664706 954500671 932862814 644246884
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3905683926589183580) 1974772745 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1405543380815032536) 820292956 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2287601113555447165) 1891700652 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2794817203301914224) 612922705 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3586791459292135769) 34664706 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (45605539935189569) 954500671 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1071358048865216110) 932862814 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2044928751458080169) 644246884 2147483647).mpr (by norm_num))
theorem SecondEncoder07N1_3Odd : (word 418767221 255840282 544400886 452023733 1649998970 1221138123 1909947302 1857496054) + (word 2049517551 0 0 0 0 0 0 0) * (word 1757459636 1542362885 63207834 1925661137 1889804723 269947636 1153664751 543619090) = (word 1563647013 629835729 1957256382 805466418 736255854 849747729 836261497 1282542157) := by
  exact scalar_horner_cells 2049517551 418767221 255840282 544400886 452023733 1649998970 1221138123 1909947302 1857496054 1757459636 1542362885 63207834 1925661137 1889804723 269947636 1153664751 543619090 1563647013 629835729 1957256382 805466418 736255854 849747729 836261497 1282542157
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3601944369574838657) 1563647013 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3161099803074334917) 629835729 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (129545565688095420) 1957256382 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3946676298012139220) 805466418 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3873187949401192343) 736255854 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (553262419054097559) 849747729 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2364456157054492103) 836261497 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1114156867871144644) 1282542157 2147483647).mpr (by norm_num))
theorem SecondEncoder07N1_3Join : (word 1974772745 820292956 1891700652 612922705 34664706 954500671 932862814 644246884) + (word 582903033 0 0 0 0 0 0 0) * (word 1563647013 629835729 1957256382 805466418 736255854 849747729 836261497 1282542157) = (word 325713475 1795100407 1113915530 2135172739 437527293 1056495763 35870330 20874907) := by
  exact scalar_horner_cells 582903033 1974772745 820292956 1891700652 612922705 34664706 954500671 932862814 644246884 1563647013 629835729 1957256382 805466418 736255854 849747729 836261497 1282542157 325713475 1795100407 1113915530 2135172739 437527293 1056495763 35870330 20874907
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (911454588393863174) 325713475 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (367133157546159013) 1795100407 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1140890683318107258) 1113915530 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (469508818644768499) 2135172739 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (429165770395269888) 437527293 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (495320529473462728) 1056495763 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (487459363915283215) 35870330 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (747597713909909065) 20874907 2147483647).mpr (by norm_num))
theorem SecondEncoder07N1_3 : naturalEval (fun j : Fin 16 => FinalMessageValues ⟨3+4*j.val,by omega⟩) (word 2049517551 0 0 0 0 0 0 0) = (word 325713475 1795100407 1113915530 2135172739 437527293 1056495763 35870330 20874907) := by
  rw [natural_eval_four (n := 4),SecondEncoder07Double2,SecondEncoder07Twice2]
  have hl0 : laneCoefficients 4 0 (fun j : Fin 16 => FinalMessageValues ⟨3+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨3+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 3+4*(4*j.val+0) = 3+16*j.val
    omega
  rw [hl0]
  rw [SecondEncoder07N2_3]
  have hl1 : laneCoefficients 4 1 (fun j : Fin 16 => FinalMessageValues ⟨3+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨7+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 3+4*(4*j.val+1) = 7+16*j.val
    omega
  rw [hl1]
  rw [SecondEncoder07N2_7]
  have hl2 : laneCoefficients 4 2 (fun j : Fin 16 => FinalMessageValues ⟨3+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨11+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 3+4*(4*j.val+2) = 11+16*j.val
    omega
  rw [hl2]
  rw [SecondEncoder07N2_11]
  have hl3 : laneCoefficients 4 3 (fun j : Fin 16 => FinalMessageValues ⟨3+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨15+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 3+4*(4*j.val+3) = 15+16*j.val
    omega
  rw [hl3]
  rw [SecondEncoder07N2_15]
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 582903033 0 0 0 0 0 0 0)*b) SecondEncoder07N1_3Even SecondEncoder07N1_3Odd) SecondEncoder07N1_3Join
theorem SecondEncoder07N0_0Even : (word 655791987 444249243 1162525558 410457254 436660589 180307426 290651247 2095379879) + (word 2113679202 0 0 0 0 0 0 0) * (word 1701864250 1020891187 1796423286 708171164 1239599951 1016769514 1699048791 758664659) = (word 21222751 1817550541 1319898920 1046887061 61426449 1535344202 357245873 1911722244) := by
  exact scalar_horner_cells 2113679202 655791987 444249243 1162525558 410457254 436660589 180307426 290651247 2095379879 1701864250 1020891187 1796423286 708171164 1239599951 1016769514 1699048791 758664659 21222751 1817550541 1319898920 1046887061 61426449 1535344202 357245873 1911722244
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3597195070508120487) 21222751 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2157836469911242017) 1817550541 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3797062538769223330) 1319898920 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1496846661213388382) 1046887061 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2620116635665579691) 61426449 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2149124575149755254) 1535344202 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3591244093010596029) 357245873 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1603573713116101997) 1911722244 2147483647).mpr (by norm_num))
theorem SecondEncoder07N0_0Odd : (word 1689201558 138373461 1472845727 1301939865 1995256462 1545545998 431079468 1256409145) + (word 2113679202 0 0 0 0 0 0 0) * (word 325713475 1795100407 1113915530 2135172739 437527293 1056495763 35870330 20874907) = (word 1560318054 286678850 2025772135 1710890148 952505824 1557406478 474741168 1884735377) := by
  exact scalar_horner_cells 2113679202 1689201558 138373461 1472845727 1301939865 1995256462 1545545998 431079468 1256409145 325713475 1795100407 1113915530 2135172739 437527293 1056495763 35870330 20874907 1560318054 286678850 2025772135 1710890148 952505824 1557406478 474741168 1884735377
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (688453799607848508) 1560318054 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3794266395916008675) 286678850 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2354460090018652787) 2025772135 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (4513070212403614143) 1710890148 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (924792341516716648) 952505824 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2233093122799767124) 1557406478 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (75818370920956128) 474741168 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (44122858025993359) 1884735377 2147483647).mpr (by norm_num))
theorem SecondEncoder07N0_0Join : (word 21222751 1817550541 1319898920 1046887061 61426449 1535344202 357245873 1911722244) + (word 57359829 0 0 0 0 0 0 0) * (word 1560318054 286678850 2025772135 1710890148 952505824 1557406478 474741168 1884735377) = (word 339883781 263221736 1029043887 395866124 970200055 2008268271 676483113 927944998) := by
  exact scalar_horner_cells 57359829 21222751 1817550541 1319898920 1046887061 61426449 1535344202 357245873 1911722244 1560318054 286678850 2025772135 1710890148 952505824 1557406478 474741168 1884735377 339883781 263221736 1029043887 395866124 970200055 2008268271 676483113 927944998
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (89499576784275517) 339883781 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (16443851631467191) 263221736 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (116197944576463835) 1029043887 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (98136367373951753) 395866124 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (54635571247570545) 970200055 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (89332570796916464) 2008268271 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (27231072572986145) 676483113 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (108108100846692777) 927944998 2147483647).mpr (by norm_num))
theorem SecondEncoder07N0_0 : naturalEval (fun j : Fin 64 => FinalMessageValues ⟨0+1*j.val,by omega⟩) (word 2113679202 0 0 0 0 0 0 0) = (word 339883781 263221736 1029043887 395866124 970200055 2008268271 676483113 927944998) := by
  rw [natural_eval_four (n := 16),SecondEncoder07Double0,SecondEncoder07Twice0]
  have hl0 : laneCoefficients 16 0 (fun j : Fin 64 => FinalMessageValues ⟨0+1*j.val,by omega⟩) = (fun j : Fin 16 => FinalMessageValues ⟨0+4*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 0+1*(4*j.val+0) = 0+4*j.val
    omega
  rw [hl0]
  rw [SecondEncoder07N1_0]
  have hl1 : laneCoefficients 16 1 (fun j : Fin 64 => FinalMessageValues ⟨0+1*j.val,by omega⟩) = (fun j : Fin 16 => FinalMessageValues ⟨1+4*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 0+1*(4*j.val+1) = 1+4*j.val
    omega
  rw [hl1]
  rw [SecondEncoder07N1_1]
  have hl2 : laneCoefficients 16 2 (fun j : Fin 64 => FinalMessageValues ⟨0+1*j.val,by omega⟩) = (fun j : Fin 16 => FinalMessageValues ⟨2+4*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 0+1*(4*j.val+2) = 2+4*j.val
    omega
  rw [hl2]
  rw [SecondEncoder07N1_2]
  have hl3 : laneCoefficients 16 3 (fun j : Fin 64 => FinalMessageValues ⟨0+1*j.val,by omega⟩) = (fun j : Fin 16 => FinalMessageValues ⟨3+4*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 0+1*(4*j.val+3) = 3+4*j.val
    omega
  rw [hl3]
  rw [SecondEncoder07N1_3]
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 57359829 0 0 0 0 0 0 0)*b) SecondEncoder07N0_0Even SecondEncoder07N0_0Odd) SecondEncoder07N0_0Join
theorem SecondEncoder07Actual : ConcreteProjection.secondEncoder FinalMessageValues
    (parentIndex (pinnedQueries ⟨7,by omega⟩)) = Second07Value := by
  unfold ConcreteProjection.secondEncoder
  change naturalEval FinalMessageValues (algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (AspisV5FriReleasedLineGeometry.storedLine16X ⟨50701,by omega⟩)) = _
  rw [SecondEncoder07X]
  rw [show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (2113679202:ZMod AspisCircleGroupOrder.P) = (word 2113679202 0 0 0 0 0 0 0) from embedded_scalar_word 2113679202,Second07Value]
  simpa only [Nat.one_mul,Nat.zero_add] using SecondEncoder07N0_0
#print axioms SecondEncoder07X
#print axioms SecondEncoder07Actual
end AspisRefine.PinnedArithmetic
