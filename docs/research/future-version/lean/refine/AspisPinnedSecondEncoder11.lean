import AspisPinnedSecondEncoder10
import AspisPinnedNaturalEvalCells
import AspisPinnedScalarHornerCells
import R1NaturalEmbedding
import AspisPinnedFinalCoordinates
import AspisPinnedSecondValue11
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AspisR1 AspisCircleTensorBinding AspisCircleGroupOrder
open AspisRefine.Pinned
attribute [local irreducible] naturalEval FinalMessageValues word
theorem CirclePower1047470080 : (g^(1047470080:Nat)).val = (1886063737,1825229385) := by
  exact circle_power_even 523735040 411529672 642148254 1886063737 1825229385 CirclePower523735040 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-242997709178820932) 1886063737 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (528526120687985376) 1825229385 2147483647).mpr (by norm_num))
theorem SecondEncoder11X : AspisV5FriReleasedLineGeometry.storedLine16X ⟨31550,by omega⟩ = (1886063737:ZMod AspisCircleGroupOrder.P) := by
  unfold AspisV5FriReleasedLineGeometry.storedLine16X AspisV5FriReleasedLineGeometry.storedLine16Point AspisV5FriReleasedLineGeometry.line16Point
  change AspisCircleGroupOrder.X (g^(1047470080:Int)) = _
  exact circle_nat_coordinate 1047470080 1886063737 1825229385 CirclePower1047470080
theorem SecondEncoder11Double0 : doubledFactor ((word 1886063737 0 0 0 0 0 0 0)) 1 = (word 1627029783 0 0 0 0 0 0 0) := by
  have h : doubledFactor (1886063737 : ZMod AspisCircleGroupOrder.P) 1 = 1627029783 := doubled_cell _ _ (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (7114472840052810337) 1627029783 2147483647).mpr (by norm_num))
  have hm := congrArg (algebraMap (ZMod AspisCircleGroupOrder.P) WideExact) h
  rw [NaturalEmbedding.map_doubledFactor] at hm
  rw [show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (1886063737:ZMod AspisCircleGroupOrder.P) = (word 1886063737 0 0 0 0 0 0 0) from embedded_scalar_word 1886063737,show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (1627029783:ZMod AspisCircleGroupOrder.P) = (word 1627029783 0 0 0 0 0 0 0) from embedded_scalar_word 1627029783] at hm
  exact hm
theorem SecondEncoder11Double1 : doubledFactor ((word 1627029783 0 0 0 0 0 0 0)) 1 = (word 1459337192 0 0 0 0 0 0 0) := by
  have h : doubledFactor (1627029783 : ZMod AspisCircleGroupOrder.P) 1 = 1459337192 := doubled_cell _ _ (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (5294451829538054177) 1459337192 2147483647).mpr (by norm_num))
  have hm := congrArg (algebraMap (ZMod AspisCircleGroupOrder.P) WideExact) h
  rw [NaturalEmbedding.map_doubledFactor] at hm
  rw [show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (1627029783:ZMod AspisCircleGroupOrder.P) = (word 1627029783 0 0 0 0 0 0 0) from embedded_scalar_word 1627029783,show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (1459337192:ZMod AspisCircleGroupOrder.P) = (word 1459337192 0 0 0 0 0 0 0) from embedded_scalar_word 1459337192] at hm
  exact hm
theorem SecondEncoder11Double2 : doubledFactor ((word 1459337192 0 0 0 0 0 0 0)) 1 = (word 5464264 0 0 0 0 0 0 0) := by
  have h : doubledFactor (1459337192 : ZMod AspisCircleGroupOrder.P) 1 = 5464264 := doubled_cell _ _ (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (4259330079908889727) 5464264 2147483647).mpr (by norm_num))
  have hm := congrArg (algebraMap (ZMod AspisCircleGroupOrder.P) WideExact) h
  rw [NaturalEmbedding.map_doubledFactor] at hm
  rw [show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (1459337192:ZMod AspisCircleGroupOrder.P) = (word 1459337192 0 0 0 0 0 0 0) from embedded_scalar_word 1459337192,show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (5464264:ZMod AspisCircleGroupOrder.P) = (word 5464264 0 0 0 0 0 0 0) from embedded_scalar_word 5464264] at hm
  exact hm
theorem SecondEncoder11Double3 : doubledFactor ((word 5464264 0 0 0 0 0 0 0)) 1 = (word 1284351262 0 0 0 0 0 0 0) := by
  have h : doubledFactor (5464264 : ZMod AspisCircleGroupOrder.P) 1 = 1284351262 := doubled_cell _ _ (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (59716362123391) 1284351262 2147483647).mpr (by norm_num))
  have hm := congrArg (algebraMap (ZMod AspisCircleGroupOrder.P) WideExact) h
  rw [NaturalEmbedding.map_doubledFactor] at hm
  rw [show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (5464264:ZMod AspisCircleGroupOrder.P) = (word 5464264 0 0 0 0 0 0 0) from embedded_scalar_word 5464264,show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (1284351262:ZMod AspisCircleGroupOrder.P) = (word 1284351262 0 0 0 0 0 0 0) from embedded_scalar_word 1284351262] at hm
  exact hm
theorem SecondEncoder11Double4 : doubledFactor ((word 1284351262 0 0 0 0 0 0 0)) 1 = (word 380174508 0 0 0 0 0 0 0) := by
  have h : doubledFactor (1284351262 : ZMod AspisCircleGroupOrder.P) 1 = 380174508 := doubled_cell _ _ (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3299116328401985287) 380174508 2147483647).mpr (by norm_num))
  have hm := congrArg (algebraMap (ZMod AspisCircleGroupOrder.P) WideExact) h
  rw [NaturalEmbedding.map_doubledFactor] at hm
  rw [show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (1284351262:ZMod AspisCircleGroupOrder.P) = (word 1284351262 0 0 0 0 0 0 0) from embedded_scalar_word 1284351262,show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (380174508:ZMod AspisCircleGroupOrder.P) = (word 380174508 0 0 0 0 0 0 0) from embedded_scalar_word 380174508] at hm
  exact hm
theorem SecondEncoder11Double5 : doubledFactor ((word 380174508 0 0 0 0 0 0 0)) 1 = (word 1849087452 0 0 0 0 0 0 0) := by
  have h : doubledFactor (380174508 : ZMod AspisCircleGroupOrder.P) 1 = 1849087452 := doubled_cell _ _ (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (289065313066084127) 1849087452 2147483647).mpr (by norm_num))
  have hm := congrArg (algebraMap (ZMod AspisCircleGroupOrder.P) WideExact) h
  rw [NaturalEmbedding.map_doubledFactor] at hm
  rw [show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (380174508:ZMod AspisCircleGroupOrder.P) = (word 380174508 0 0 0 0 0 0 0) from embedded_scalar_word 380174508,show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (1849087452:ZMod AspisCircleGroupOrder.P) = (word 1849087452 0 0 0 0 0 0 0) from embedded_scalar_word 1849087452] at hm
  exact hm
theorem SecondEncoder11Twice0 : doubledFactor (word 1886063737 0 0 0 0 0 0 0) 2 = (word 1459337192 0 0 0 0 0 0 0) := by
  rw [show (2:Nat) = 1+1 from rfl,AspisV5FriNaturalBasisRadix4.doubledFactor_add,SecondEncoder11Double0,SecondEncoder11Double1]
theorem SecondEncoder11Twice2 : doubledFactor (word 1459337192 0 0 0 0 0 0 0) 2 = (word 1284351262 0 0 0 0 0 0 0) := by
  rw [show (2:Nat) = 1+1 from rfl,AspisV5FriNaturalBasisRadix4.doubledFactor_add,SecondEncoder11Double2,SecondEncoder11Double3]
theorem SecondEncoder11Twice4 : doubledFactor (word 1284351262 0 0 0 0 0 0 0) 2 = (word 1849087452 0 0 0 0 0 0 0) := by
  rw [show (2:Nat) = 1+1 from rfl,AspisV5FriNaturalBasisRadix4.doubledFactor_add,SecondEncoder11Double4,SecondEncoder11Double5]
theorem SecondEncoder11N2_0Even : (word 1213667367 813612957 1407149891 1066313972 1402109752 1212378485 230946242 1892204200) + (word 1284351262 0 0 0 0 0 0 0) * (word 751593879 808070751 1584866399 35810466 1361495387 1063123509 215986458 1841095909) = (word 1599061121 1618264544 622406680 505191197 989403509 2023871614 136677626 1547026954) := by
  exact scalar_horner_cells 1284351262 1213667367 813612957 1407149891 1066313972 1402109752 1212378485 230946242 1892204200 751593879 808070751 1584866399 35810466 1361495387 1063123509 215986458 1841095909 1599061121 1618264544 622406680 505191197 989403509 2023871614 136677626 1547026954
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (965310548218792665) 1599061121 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1037846689645750719) 1618264544 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2035525161064195429) 622406680 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (45993218266222064) 505191197 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1748638319902738146) 989403509 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1365424021658396843) 2023871614 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (277402480138156238) 136677626 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2364613856079391358) 1547026954 2147483647).mpr (by norm_num))
theorem SecondEncoder11N2_0Odd : (word 965491571 1577915901 90082722 1860944331 981936563 583530391 400888017 390354927) + (word 1284351262 0 0 0 0 0 0 0) * (word 1302875526 934732730 698845500 1146617063 597313715 1779758593 1722077052 1102277409) = (word 1987873985 218555990 1634328686 794240797 458821305 499795637 765443712 1657759437) := by
  exact scalar_horner_cells 1284351262 965491571 1577915901 90082722 1860944331 981936563 583530391 400888017 390354927 1302875526 934732730 698845500 1146617063 597313715 1779758593 1722077052 1102277409 1987873985 218555990 1634328686 794240797 458821305 499795637 765443712 1657759437
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1673349827012505383) 1987873985 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1200525162986121161) 218555990 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (897563099958103722) 1634328686 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1472659073755727837) 794240797 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (767160624652094893) 458821305 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2285835195558424757) 499795637 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2211751835398327641) 765443712 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1415711381713595085) 1657759437 2147483647).mpr (by norm_num))
theorem SecondEncoder11N2_0Join : (word 1599061121 1618264544 622406680 505191197 989403509 2023871614 136677626 1547026954) + (word 380174508 0 0 0 0 0 0 0) * (word 1987873985 218555990 1634328686 794240797 458821305 499795637 765443712 1657759437) = (word 291579760 371975789 1176028896 1160863395 1036478467 1028419451 2047686878 1281486796) := by
  exact scalar_horner_cells 380174508 1599061121 1618264544 622406680 505191197 989403509 2023871614 136677626 1547026954 1987873985 218555990 1634328686 794240797 458821305 499795637 765443712 1657759437 291579760 371975789 1176028896 1160863395 1036478467 1028419451 2047686878 1281486796
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (755739015812435501) 291579760 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (83089417586967464) 371975789 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (621330104732743168) 1176028896 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (301950104738194073) 1160863395 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (174432164877696449) 1036478467 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (190009562420893210) 1028419451 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (291002186747971322) 2047686878 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (630237879890858950) 1281486796 2147483647).mpr (by norm_num))
theorem SecondEncoder11N2_0 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨0+16*j.val,by omega⟩) (word 1284351262 0 0 0 0 0 0 0) = (word 291579760 371975789 1176028896 1160863395 1036478467 1028419451 2047686878 1281486796) := by
  rw [natural_eval_four (n := 1),SecondEncoder11Double4,SecondEncoder11Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 380174508 0 0 0 0 0 0 0)*b) SecondEncoder11N2_0Even SecondEncoder11N2_0Odd) SecondEncoder11N2_0Join
theorem SecondEncoder11N2_4Even : (word 826798254 1904578664 1291927052 1994897758 289426841 727445281 869799204 1927009626) + (word 1284351262 0 0 0 0 0 0 0) * (word 1427230089 1648723266 2446663 1517011596 2000549500 628428508 932028528 208088860) = (word 908921119 2091826845 1837716304 1897712802 1409145486 389704960 1036165939 841442373) := by
  exact scalar_horner_cells 1284351262 826798254 1904578664 1291927052 1994897758 289426841 727445281 869799204 1927009626 1427230089 1648723266 2446663 1517011596 2000549500 628428508 932028528 208088860 908921119 2091826845 1837716304 1897712802 1409145486 389704960 1036165939 841442373
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1833064766798320572) 908921119 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2117539809280440356) 2091826845 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3142376003665758) 1837716304 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1948375759786131910) 1897712802 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2569408275307895841) 1409145486 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (807122948054022377) 389704960 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1197052017026601540) 1036165939 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (267259191876150946) 841442373 2147483647).mpr (by norm_num))
theorem SecondEncoder11N2_4Odd : (word 97059888 1029978200 684868367 976842103 2067396965 1332387641 1084141282 1404862811) + (word 1284351262 0 0 0 0 0 0 0) * (word 1258828241 1939959230 1850357758 1336006516 73321534 1793716322 799233515 500617635) = (word 1104639251 1960335553 1819780633 697477117 12385791 1554983693 1326442960 883340047) := by
  exact scalar_horner_cells 1284351262 97059888 1029978200 684868367 976842103 2067396965 1332387641 1084141282 1404862811 1258828241 1939959230 1850357758 1336006516 73321534 1793716322 799233515 500617635 1104639251 1960335553 1819780633 697477117 12385791 1554983693 1326442960 883340047
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1616777640066650030) 1104639251 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2491589086309026460) 1960335553 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2376509322323658963) 1819780633 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1715901655841665295) 697477117 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (94170606792072873) 12385791 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2303761823163086005) 1554983693 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1026496574707087212) 1326442960 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (642968892696568181) 883340047 2147483647).mpr (by norm_num))
theorem SecondEncoder11N2_4Join : (word 908921119 2091826845 1837716304 1897712802 1409145486 389704960 1036165939 841442373) + (word 380174508 0 0 0 0 0 0 0) * (word 1104639251 1960335553 1819780633 697477117 12385791 1554983693 1326442960 883340047) = (word 1780656339 1076024781 765571892 184992600 1785788178 1994970341 616749712 442555775) := by
  exact scalar_horner_cells 380174508 908921119 2091826845 1837716304 1897712802 1409145486 389704960 1036165939 841442373 1104639251 1960335553 1819780633 697477117 12385791 1554983693 1326442960 883340047 1780656339 1076024781 765571892 184992600 1785788178 1994970341 616749712 442555775
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (419955684675334627) 1780656339 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (745269606468509769) 1076024781 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (691834208656419868) 765571892 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (265163021694446238) 184992600 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (4708763408761314) 1785788178 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (591165160824003004) 1994970341 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (504279800744229619) 616749712 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (335823368606364249) 442555775 2147483647).mpr (by norm_num))
theorem SecondEncoder11N2_4 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨4+16*j.val,by omega⟩) (word 1284351262 0 0 0 0 0 0 0) = (word 1780656339 1076024781 765571892 184992600 1785788178 1994970341 616749712 442555775) := by
  rw [natural_eval_four (n := 1),SecondEncoder11Double4,SecondEncoder11Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 380174508 0 0 0 0 0 0 0)*b) SecondEncoder11N2_4Even SecondEncoder11N2_4Odd) SecondEncoder11N2_4Join
theorem SecondEncoder11N2_8Even : (word 40985726 2077261552 815186184 1221210842 1266598038 1679999064 600855812 1700107522) + (word 1284351262 0 0 0 0 0 0 0) * (word 2032020984 1186504707 368739285 347985122 1258351098 1129109443 119468654 1066674864) = (word 1638109781 1955074023 543198612 1981839770 1878382737 819712453 512353568 1093425718) := by
  exact scalar_horner_cells 1284351262 40985726 2077261552 815186184 1221210842 1266598038 1679999064 600855812 1700107522 2032020984 1186504707 368739285 347985122 1258351098 1129109443 119468654 1066674864 1638109781 1955074023 543198612 1981839770 1878382737 819712453 512353568 1093425718
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2609828715251867534) 1638109781 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1523888819881651786) 1955074023 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (473590766853913854) 543198612 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (446935131819134806) 1981839770 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1616164822021983714) 1878382737 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1450173139733166130) 819712453 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (153439717135197160) 512353568 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1369985209422185890) 1093425718 2147483647).mpr (by norm_num))
theorem SecondEncoder11N2_8Odd : (word 304505542 569595373 1126667917 1742760777 2052679802 970299213 2121408984 1852620772) + (word 1284351262 0 0 0 0 0 0 0) * (word 750890526 2056811945 1172644005 256225607 1486534926 1124832238 110081123 294948549) = (word 257730242 118373551 1119495893 1586183254 1601505467 1438147652 620800593 1725898002) := by
  exact scalar_horner_cells 1284351262 304505542 569595373 1126667917 1742760777 2052679802 970299213 2121408984 1852620772 750890526 2056811945 1172644005 256225607 1486534926 1124832238 110081123 294948549 257730242 118373551 1119495893 1586183254 1601505467 1438147652 620800593 1725898002
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (964407194996449354) 257730242 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2641669017827019963) 118373551 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1506086808825152227) 1119495893 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (329083683449926811) 1586183254 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1909233010267856414) 1601505467 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1444679705383883569) 1438147652 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (141382831368836210) 620800593 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (378817542985839610) 1725898002 2147483647).mpr (by norm_num))
theorem SecondEncoder11N2_8Join : (word 1638109781 1955074023 543198612 1981839770 1878382737 819712453 512353568 1093425718) + (word 380174508 0 0 0 0 0 0 0) * (word 257730242 118373551 1119495893 1586183254 1601505467 1438147652 620800593 1725898002) = (word 2024657343 1289722047 1910488445 1160758806 2029051067 1624247960 1728203748 774639212) := by
  exact scalar_horner_cells 380174508 1638109781 1955074023 543198612 1981839770 1878382737 819712453 512353568 1093425718 257730242 118373551 1119495893 1586183254 1601505467 1438147652 620800593 1725898002 2024657343 1289722047 1910488445 1160758806 2029051067 1624247960 1728203748 774639212
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (97982469587180717) 2024657343 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (45002608466711931) 1289722047 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (425603800872494256) 1910488445 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (603026440169128802) 1160758806 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (608851554854417973) 2029051067 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (546747076850167669) 1624247960 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (236012560522236812) 1728203748 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (656142424861958734) 774639212 2147483647).mpr (by norm_num))
theorem SecondEncoder11N2_8 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨8+16*j.val,by omega⟩) (word 1284351262 0 0 0 0 0 0 0) = (word 2024657343 1289722047 1910488445 1160758806 2029051067 1624247960 1728203748 774639212) := by
  rw [natural_eval_four (n := 1),SecondEncoder11Double4,SecondEncoder11Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 380174508 0 0 0 0 0 0 0)*b) SecondEncoder11N2_8Even SecondEncoder11N2_8Odd) SecondEncoder11N2_8Join
theorem SecondEncoder11N2_12Even : (word 791729310 1099013888 1545474896 546014370 1055382302 600854957 2017071000 1058194325) + (word 1284351262 0 0 0 0 0 0 0) * (word 770888467 789102194 1194338439 133011904 1639320894 179525265 1889270345 1780791738) = (word 346215918 1077061566 1322267924 1710891617 1985779413 1004748396 2086709975 503491849) := by
  exact scalar_horner_cells 1284351262 791729310 1099013888 1545474896 546014370 1055382302 600854957 2017071000 1058194325 770888467 789102194 1194338439 133011904 1639320894 179525265 1889270345 1780791738 346215918 1077061566 1322267924 1710891617 1985779413 1004748396 2086709975 503491849
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (990091576244424664) 346215918 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1013484399809882716) 1077061566 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1533950082930234914) 1322267924 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (170834007309437218) 1710891617 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2105463860087250530) 1985779413 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (230573501264489387) 1004748396 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2426486753876996390) 2086709975 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2287162117117667681) 503491849 2147483647).mpr (by norm_num))
theorem SecondEncoder11N2_12Odd : (word 878102572 1824698862 588449883 976673936 1935660151 432607327 1589278674 1719400223) + (word 1284351262 0 0 0 0 0 0 0) * (word 1048225283 566912653 422006833 857647012 404532783 1625677519 1380713545 1934286288) = (word 213590476 1114777828 845557879 499251976 894385944 55266851 1003698642 1522339429) := by
  exact scalar_horner_cells 1284351262 878102572 1824698862 588449883 976673936 1935660151 432607327 1589278674 1719400223 1048225283 566912653 422006833 857647012 404532783 1625677519 1380713545 1934286288 213590476 1114777828 845557879 499251976 894385944 55266851 1003698642 1522339429
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1346289465959459718) 213590476 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (728114983149016948) 1114777828 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (542005009124623129) 845557879 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1101520023189403080) 499251976 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (519562192302082297) 894385944 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2087940973565286305) 55266851 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1773321185570522464) 1003698642 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2484303036781495679) 1522339429 2147483647).mpr (by norm_num))
theorem SecondEncoder11N2_12Join : (word 346215918 1077061566 1322267924 1710891617 1985779413 1004748396 2086709975 503491849) + (word 380174508 0 0 0 0 0 0 0) * (word 213590476 1114777828 845557879 499251976 894385944 55266851 1003698642 1522339429) = (word 2085258224 120421129 1827922060 1373334828 132316343 170658000 1887751954 1405461877) := by
  exact scalar_horner_cells 380174508 346215918 1077061566 1322267924 1710891617 1985779413 1004748396 2086709975 503491849 213590476 1114777828 845557879 499251976 894385944 55266851 1003698642 1522339429 2085258224 120421129 1827922060 1373334828 132316343 170658000 1887751954 1405461877
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (81201654473001726) 2085258224 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (423810113366270190) 120421129 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (321459551956616456) 1827922060 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (189802876054719425) 1373334828 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (340022738208094965) 132316343 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (21011048892382704) 170658000 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (381580639489328111) 1887751954 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (578754643932567781) 1405461877 2147483647).mpr (by norm_num))
theorem SecondEncoder11N2_12 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨12+16*j.val,by omega⟩) (word 1284351262 0 0 0 0 0 0 0) = (word 2085258224 120421129 1827922060 1373334828 132316343 170658000 1887751954 1405461877) := by
  rw [natural_eval_four (n := 1),SecondEncoder11Double4,SecondEncoder11Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 380174508 0 0 0 0 0 0 0)*b) SecondEncoder11N2_12Even SecondEncoder11N2_12Odd) SecondEncoder11N2_12Join
theorem SecondEncoder11N1_0Even : (word 291579760 371975789 1176028896 1160863395 1036478467 1028419451 2047686878 1281486796) + (word 1459337192 0 0 0 0 0 0 0) * (word 1780656339 1076024781 765571892 184992600 1785788178 1994970341 616749712 442555775) = (word 947518859 1177008976 45857549 935102653 130049735 1808947319 1493922081 1509058702) := by
  exact scalar_horner_cells 1459337192 291579760 371975789 1176028896 1160863395 1036478467 1028419451 2047686878 1281486796 1780656339 1076024781 765571892 184992600 1785788178 1994970341 616749712 442555775 947518859 1177008976 45857549 935102653 130049735 1808947319 1493922081 1509058702
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2598578021964839848) 947518859 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1570282982798930741) 1177008976 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1117227536321436160) 45857549 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (269966582585642595) 935102653 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2606067106225794643) 130049735 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2911334416586641923) 1808947319 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (900045794924575582) 1493922081 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (645838103273370596) 1509058702 2147483647).mpr (by norm_num))
theorem SecondEncoder11N1_0Odd : (word 2024657343 1289722047 1910488445 1160758806 2029051067 1624247960 1728203748 774639212) + (word 1459337192 0 0 0 0 0 0 0) * (word 2085258224 120421129 1827922060 1373334828 132316343 170658000 1887751954 1405461877) = (word 827093144 2109617168 2142596608 1490653492 672511951 501109243 780161901 590687374) := by
  exact scalar_horner_cells 1459337192 2024657343 1289722047 1910488445 1160758806 2029051067 1624247960 1728203748 774639212 2085258224 120421129 1827922060 1373334828 132316343 170658000 1887751954 1405461877 827093144 2109617168 2142596608 1490653492 672511951 501109243 780161901 590687374
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3043094883231724351) 827093144 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (175735033542051815) 2109617168 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2667554648145743965) 2142596608 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2004158592730081782) 1490653492 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (193094162478379923) 672511951 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (249047568136583960) 501109243 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2754866637471076916) 780161901 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2051042789818868596) 590687374 2147483647).mpr (by norm_num))
theorem SecondEncoder11N1_0Join : (word 947518859 1177008976 45857549 935102653 130049735 1808947319 1493922081 1509058702) + (word 5464264 0 0 0 0 0 0 0) * (word 827093144 2109617168 2142596608 1490653492 672511951 501109243 780161901 590687374) = (word 1741885730 935874617 2081217345 1279220127 366787811 884275534 1493878952 1045653144) := by
  exact scalar_horner_cells 5464264 947518859 1177008976 45857549 935102653 130049735 1808947319 1493922081 1509058702 827093144 2109617168 2142596608 1490653492 672511951 501109243 780161901 590687374 1741885730 935874617 2081217345 1279220127 366787811 884275534 1493878952 1045653144
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (4519456238924875) 1741885730 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (11527506321893328) 935874617 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (11707713557474061) 2081217345 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (8145325147912541) 1279220127 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3674782973468799) 366787811 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2738195005539471) 884275534 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (4263012083727945) 1493878952 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3227673262061438) 1045653144 2147483647).mpr (by norm_num))
theorem SecondEncoder11N1_0 : naturalEval (fun j : Fin 16 => FinalMessageValues ⟨0+4*j.val,by omega⟩) (word 1459337192 0 0 0 0 0 0 0) = (word 1741885730 935874617 2081217345 1279220127 366787811 884275534 1493878952 1045653144) := by
  rw [natural_eval_four (n := 4),SecondEncoder11Double2,SecondEncoder11Twice2]
  have hl0 : laneCoefficients 4 0 (fun j : Fin 16 => FinalMessageValues ⟨0+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨0+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 0+4*(4*j.val+0) = 0+16*j.val
    omega
  rw [hl0]
  rw [SecondEncoder11N2_0]
  have hl1 : laneCoefficients 4 1 (fun j : Fin 16 => FinalMessageValues ⟨0+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨4+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 0+4*(4*j.val+1) = 4+16*j.val
    omega
  rw [hl1]
  rw [SecondEncoder11N2_4]
  have hl2 : laneCoefficients 4 2 (fun j : Fin 16 => FinalMessageValues ⟨0+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨8+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 0+4*(4*j.val+2) = 8+16*j.val
    omega
  rw [hl2]
  rw [SecondEncoder11N2_8]
  have hl3 : laneCoefficients 4 3 (fun j : Fin 16 => FinalMessageValues ⟨0+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨12+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 0+4*(4*j.val+3) = 12+16*j.val
    omega
  rw [hl3]
  rw [SecondEncoder11N2_12]
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 5464264 0 0 0 0 0 0 0)*b) SecondEncoder11N1_0Even SecondEncoder11N1_0Odd) SecondEncoder11N1_0Join
theorem SecondEncoder11N2_1Even : (word 2002895451 953660078 557004559 920382345 1892417994 1292801089 1711431510 1448758410) + (word 1284351262 0 0 0 0 0 0 0) * (word 1240286347 673037698 1145852876 1041509897 748559103 1277064078 817980808 343424958) = (word 1059262739 672186098 878471911 721079100 1071367788 1406596414 741193086 1298876293) := by
  exact scalar_horner_cells 1284351262 2002895451 953660078 557004559 920382345 1892417994 1292801089 1711431510 1448758410 1240286347 673037698 1145852876 1041509897 748559103 1277064078 817980808 343424958 1059262739 672186098 878471911 721079100 1071367788 1406596414 741193086 1298876293
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1592963337013715365) 1059262739 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (864416817753534954) 672186098 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1471677587913934071) 878471911 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1337664551517822359) 721079100 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (961412830512055980) 1071367788 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1640198861526967525) 1406596414 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1050574684758011206) 741193086 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (441078279658355406) 1298876293 2147483647).mpr (by norm_num))
theorem SecondEncoder11N2_1Odd : (word 1472111981 135957766 700456534 1921974776 1274128909 1677442717 949319292 707987642) + (word 1284351262 0 0 0 0 0 0 0) * (word 586924800 1377695922 325141626 1964622932 1501305823 1360114342 938685863 1726292752) = (word 836415915 2081363581 454162800 527108564 164323298 706602039 1260107007 905993872) := by
  exact scalar_horner_cells 1284351262 1472111981 135957766 700456534 1921974776 1274128909 1677442717 949319292 707987642 586924800 1377695922 325141626 1964622932 1501305823 1360114342 938685863 1726292752 836415915 2081363581 454162800 527108564 164323298 706602039 1260107007 905993872
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (753817609051209581) 836415915 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1769445496208911330) 2081363581 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (417596058382288546) 454162800 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2523265943990314960) 527108564 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1928204029692127535) 164323298 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1746864573289442321) 706602039 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1205602373714928398) 1260107007 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2217166275320640666) 905993872 2147483647).mpr (by norm_num))
theorem SecondEncoder11N2_1Join : (word 1059262739 672186098 878471911 721079100 1071367788 1406596414 741193086 1298876293) + (word 380174508 0 0 0 0 0 0 0) * (word 836415915 2081363581 454162800 527108564 164323298 706602039 1260107007 905993872) = (word 1120459138 783236958 875222758 23676634 242095441 162531612 376323816 1816800587) := by
  exact scalar_horner_cells 380174508 1059262739 672186098 878471911 721079100 1071367788 1406596414 741193086 1298876293 836415915 2081363581 454162800 527108564 164323298 706602039 1260107007 905993872 1120459138 783236958 875222758 23676634 242095441 162531612 376323816 1816800587
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (317984010027757559) 1120459138 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (791281376047979246) 783236958 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (172661119920374311) 875222758 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (200393239702365612) 23676634 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (62471530041455172) 242095441 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (268632083935218226) 162531612 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (479060562154770642) 376323816 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (344435775837491269) 1816800587 2147483647).mpr (by norm_num))
theorem SecondEncoder11N2_1 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨1+16*j.val,by omega⟩) (word 1284351262 0 0 0 0 0 0 0) = (word 1120459138 783236958 875222758 23676634 242095441 162531612 376323816 1816800587) := by
  rw [natural_eval_four (n := 1),SecondEncoder11Double4,SecondEncoder11Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 380174508 0 0 0 0 0 0 0)*b) SecondEncoder11N2_1Even SecondEncoder11N2_1Odd) SecondEncoder11N2_1Join
theorem SecondEncoder11N2_5Even : (word 701766016 1786921711 929497062 45896138 1452004862 952601227 536486153 158584055) + (word 1284351262 0 0 0 0 0 0 0) * (word 1365805159 507202732 734531367 1262848629 1131543424 67322234 1552721576 1738479331) = (word 2036965305 179356912 1363617106 1385532009 1658265314 351615099 29482496 1960373010) := by
  exact scalar_horner_cells 1284351262 701766016 1786921711 929497062 45896138 1452004862 952601227 536486153 158584055 1365805159 507202732 734531367 1262848629 1131543424 67322234 1552721576 1738479331 2036965305 179356912 1363617106 1385532009 1658265314 351615099 29482496 1960373010
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1754173580309526674) 2036965305 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (651426470720969495) 179356912 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (943396289114532216) 1363617106 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1621941230417015936) 1385532009 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1453299226074205950) 1658265314 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (86465397151160535) 351615099 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1994239916206715065) 29482496 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2232818122889349777) 1960373010 2147483647).mpr (by norm_num))
theorem SecondEncoder11N2_5Odd : (word 1699573066 1829985965 1037842756 1048156995 495356252 1641777978 2106411162 827264285) + (word 1284351262 0 0 0 0 0 0 0) * (word 1580943388 847150595 933493053 1665921149 192178774 494935171 1063671361 2136126097) = (word 1702979135 1224215891 1989651917 530338674 502020503 319489968 1423652083 471494265) := by
  exact scalar_horner_cells 1284351262 1699573066 1829985965 1037842756 1048156995 495356252 1641777978 2106411162 827264285 1580943388 847150595 933493053 1665921149 192178774 494935171 1063671361 2136126097 1702979135 1224215891 1989651917 530338674 502020503 319489968 1423652083 471494265
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2030486637227928722) 1702979135 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1088038937622286855) 1224215891 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1198932981726625642) 1989651917 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2139627931158797033) 530338674 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (246825051411869040) 502020503 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (635670613123813780) 319489968 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1366127656960018744) 1423652083 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2743536249300348699) 471494265 2147483647).mpr (by norm_num))
theorem SecondEncoder11N2_5Join : (word 2036965305 179356912 1363617106 1385532009 1658265314 351615099 29482496 1960373010) + (word 380174508 0 0 0 0 0 0 0) * (word 1702979135 1224215891 1989651917 530338674 502020503 319489968 1423652083 471494265) = (word 669619458 202355426 1854116304 2004366825 25750601 384658615 1786390587 796248679) := by
  exact scalar_horner_cells 380174508 2036965305 179356912 1363617106 1385532009 1658265314 351615099 29482496 1960373010 1702979135 1224215891 1989651917 530338674 502020503 319489968 1423652083 471494265 669619458 202355426 1854116304 2004366825 25750601 384658615 1786390587 796248679
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (647429256819855885) 669619458 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (465415674226063540) 202355426 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (756414940000348942) 1854116304 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (201621245846854401) 2004366825 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (190855399392202838) 25750601 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (121461941746950843) 384658615 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (541236230247182660) 1786390587 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (179250102181569630) 796248679 2147483647).mpr (by norm_num))
theorem SecondEncoder11N2_5 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨5+16*j.val,by omega⟩) (word 1284351262 0 0 0 0 0 0 0) = (word 669619458 202355426 1854116304 2004366825 25750601 384658615 1786390587 796248679) := by
  rw [natural_eval_four (n := 1),SecondEncoder11Double4,SecondEncoder11Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 380174508 0 0 0 0 0 0 0)*b) SecondEncoder11N2_5Even SecondEncoder11N2_5Odd) SecondEncoder11N2_5Join
theorem SecondEncoder11N2_9Even : (word 1738068416 1038636041 1981653355 1620136026 1954754734 1932749779 1253966448 1154563041) + (word 1284351262 0 0 0 0 0 0 0) * (word 919343220 499620580 1936402594 675935549 1080748348 573538804 1303715547 1571772747) = (word 2059882647 1938089731 1277044598 184409486 1441854736 727512067 1408454446 1849807538) := by
  exact scalar_horner_cells 1284351262 1738068416 1038636041 1981653355 1620136026 1954754734 1932749779 1253966448 1154563041 919343220 499620580 1936402594 675935549 1080748348 573538804 1303715547 1571772747 2059882647 1938089731 1277044598 184409486 1441854736 727512067 1408454446 1849807538
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1180759626556212056) 2059882647 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (641688323482808001) 1938089731 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2487021117325626983) 1277044598 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (868138677008948864) 184409486 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1388060506612969910) 1441854736 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (736625288656120427) 727512067 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1674428709332436762) 1408454446 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2018708312341219755) 1849807538 2147483647).mpr (by norm_num))
theorem SecondEncoder11N2_9Odd : (word 3437992 831071894 2089413953 1804944823 557041174 557859801 1525194956 653704742) + (word 1284351262 0 0 0 0 0 0 0) * (word 1872533969 1705733611 332232435 260704632 1979911412 1286223411 2039816679 1787653285) = (word 177188598 615893602 1878484284 373285249 1172370935 2115134310 1110348830 1563079739) := by
  exact scalar_horner_cells 1284351262 3437992 831071894 2089413953 1804944823 557041174 557859801 1525194956 653704742 1872533969 1705733611 332232435 260704632 1979911412 1286223411 2039816679 1787653285 177188598 615893602 1878484284 373285249 1172370935 2115134310 1110348830 1563079739
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2404991366226456870) 177188598 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2190761116754738976) 615893602 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (426703149258996923) 1878484284 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (334836324923390407) 373285249 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2542901721207443118) 1172370935 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1651962661689654483) 2115134310 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2619841127447493854) 1110348830 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2295974753261900412) 1563079739 2147483647).mpr (by norm_num))
theorem SecondEncoder11N2_9Join : (word 2059882647 1938089731 1277044598 184409486 1441854736 727512067 1408454446 1849807538) + (word 380174508 0 0 0 0 0 0 0) * (word 177188598 615893602 1878484284 373285249 1172370935 2115134310 1110348830 1563079739) = (word 966099381 718968795 381978215 1979890545 1870931117 1482644113 851719844 610550832) := by
  exact scalar_horner_cells 380174508 2059882647 1938089731 1277044598 184409486 1441854736 727512067 1408454446 1849807538 177188598 615893602 1878484284 373285249 1172370935 2115134310 1110348830 1563079739 966099381 718968795 381978215 1979890545 1870931117 1482644113 851719844 610550832
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (67362590127742431) 966099381 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (234147049058787547) 718968795 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (714151839732476870) 381978215 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (141913536066641978) 1979890545 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (445705544848979716) 1870931117 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (804120146385681547) 1482644113 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (422126321562080086) 851719844 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (594243072588900950) 610550832 2147483647).mpr (by norm_num))
theorem SecondEncoder11N2_9 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨9+16*j.val,by omega⟩) (word 1284351262 0 0 0 0 0 0 0) = (word 966099381 718968795 381978215 1979890545 1870931117 1482644113 851719844 610550832) := by
  rw [natural_eval_four (n := 1),SecondEncoder11Double4,SecondEncoder11Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 380174508 0 0 0 0 0 0 0)*b) SecondEncoder11N2_9Even SecondEncoder11N2_9Odd) SecondEncoder11N2_9Join
theorem SecondEncoder11N2_13Even : (word 2040755468 716815140 1477303637 773613905 1592352310 281416948 631311106 1835926509) + (word 1284351262 0 0 0 0 0 0 0) * (word 1958184019 1834450816 1665574902 1894693592 1896311131 662530775 324417899 1624795963) = (word 989041936 1527586631 1249176009 352730682 862443623 1264474030 1815958672 290604759) := by
  exact scalar_horner_cells 1284351262 2040755468 716815140 1477303637 773613905 1592352310 281416948 631311106 1835926509 1958184019 1834450816 1665574902 1894693592 1896311131 662530775 324417899 1624795963 989041936 1527586631 1249176009 352730682 862443623 1264474030 1815958672 290604759
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2514996118071637446) 989041936 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2356079221323344932) 1527586631 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2139183228816529961) 1249176009 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2433452106762127009) 352730682 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2435529595836849632) 862443623 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (850922237266504998) 1264474030 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (416666538627349644) 1815958672 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2086808747407481815) 290604759 2147483647).mpr (by norm_num))
theorem SecondEncoder11N2_13Odd : (word 1897859934 1013484353 991383237 885856602 900455215 488174219 1228912004 1510512964) + (word 1284351262 0 0 0 0 0 0 0) * (word 379945446 565465623 1186479859 1113874840 2047470627 1185494922 238835888 1128623140) = (word 645322491 122051022 1063515599 937726805 608962266 788402495 2062491555 1659773682) := by
  exact scalar_horner_cells 1284351262 1897859934 1013484353 991383237 885856602 900455215 488174219 1228912004 1510512964 379945446 565465623 1186479859 1113874840 2047470627 1185494922 238835888 1128623140 645322491 122051022 1063515599 937726805 608962266 788402495 2062491555 1659773682
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (487983414959112786) 645322491 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (726256487531150579) 122051022 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1523856905235615295) 1063515599 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1430606557349904682) 937726805 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2629671484595836489) 608962266 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1522591899653465783) 788402495 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (306749175392602660) 2062491555 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1449548555691915644) 1659773682 2147483647).mpr (by norm_num))
theorem SecondEncoder11N2_13Join : (word 989041936 1527586631 1249176009 352730682 862443623 1264474030 1815958672 290604759) + (word 380174508 0 0 0 0 0 0 0) * (word 645322491 122051022 1063515599 937726805 608962266 788402495 2062491555 1659773682) = (word 391003075 1016670219 2088628588 1033588926 1590915230 855286955 2135228385 2023181919) := by
  exact scalar_horner_cells 380174508 989041936 1527586631 1249176009 352730682 862443623 1264474030 1815958672 290604759 645322491 122051022 1063515599 937726805 608962266 788402495 2062491555 1659773682 391003075 1016670219 2088628588 1033588926 1590915230 855286955 2135228385 2023181919
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (245335161506301364) 391003075 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (46400688767333807) 1016670219 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (404321520849326301) 2088628588 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (356499827082017622) 1033588926 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (231511930729558751) 1590915230 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (299730531907071490) 855286955 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (784106713992238612) 2135228385 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (631003643236303215) 2023181919 2147483647).mpr (by norm_num))
theorem SecondEncoder11N2_13 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨13+16*j.val,by omega⟩) (word 1284351262 0 0 0 0 0 0 0) = (word 391003075 1016670219 2088628588 1033588926 1590915230 855286955 2135228385 2023181919) := by
  rw [natural_eval_four (n := 1),SecondEncoder11Double4,SecondEncoder11Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 380174508 0 0 0 0 0 0 0)*b) SecondEncoder11N2_13Even SecondEncoder11N2_13Odd) SecondEncoder11N2_13Join
theorem SecondEncoder11N1_1Even : (word 1120459138 783236958 875222758 23676634 242095441 162531612 376323816 1816800587) + (word 1459337192 0 0 0 0 0 0 0) * (word 669619458 202355426 1854116304 2004366825 25750601 384658615 1786390587 796248679) = (word 1209122514 764489339 179070503 663119515 101345774 714275715 1947818222 1341568204) := by
  exact scalar_horner_cells 1459337192 1120459138 783236958 875222758 23676634 242095441 162531612 376323816 1816800587 669619458 202355426 1854116304 2004366825 25750601 384658615 1786390587 796248679 1209122514 764489339 179070503 663119515 101345774 714275715 1947818222 1341568204
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (977200580666741074) 1209122514 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (295304799948040750) 764489339 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2705780881596001126) 179070503 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2925047054157132034) 663119515 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (37578809997747833) 101345774 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (561346623255240692) 714275715 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2606946223424135520) 1947818222 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1161995313162369955) 1341568204 2147483647).mpr (by norm_num))
theorem SecondEncoder11N1_1Odd : (word 966099381 718968795 381978215 1979890545 1870931117 1482644113 851719844 610550832) + (word 1459337192 0 0 0 0 0 0 0) * (word 391003075 1016670219 2088628588 1033588926 1590915230 855286955 2135228385 2023181919) = (word 1866167417 792580384 1106834513 2040740597 1140699237 1065908714 709727649 698417639) := by
  exact scalar_horner_cells 1459337192 966099381 718968795 381978215 1979890545 1870931117 1482644113 851719844 610550832 391003075 1016670219 2088628588 1033588926 1590915230 855286955 2135228385 2023181919 1866167417 792580384 1106834513 2040740597 1140699237 1065908714 709727649 698417639
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (570605330499964781) 1866167417 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1483664663304453843) 792580384 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3048013379124823111) 1106834513 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1508354762931026337) 2040740597 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2321681766329165277) 1140699237 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1248152064746574473) 1065908714 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3116018196496314764) 709727649 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2952504621189182280) 698417639 2147483647).mpr (by norm_num))
theorem SecondEncoder11N1_1Join : (word 1209122514 764489339 179070503 663119515 101345774 714275715 1947818222 1341568204) + (word 5464264 0 0 0 0 0 0 0) * (word 1866167417 792580384 1106834513 2040740597 1140699237 1065908714 709727649 698417639) = (word 1035309570 298276169 657956543 48665044 2001560254 32595164 471936258 1417080613) := by
  exact scalar_horner_cells 5464264 1209122514 764489339 179070503 663119515 101345774 714275715 1947818222 1341568204 1866167417 792580384 1106834513 2040740597 1140699237 1065908714 709727649 698417639 1035309570 298276169 657956543 48665044 2001560254 32595164 471936258 1417080613
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (10197232643808602) 1035309570 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (4330869223886715) 298276169 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (6048036162413935) 657956543 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (11151146040645123) 48665044 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (6233081876912342) 2001560254 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (5824407327472211) 32595164 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3878141190053558) 471936258 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3816339703320900) 1417080613 2147483647).mpr (by norm_num))
theorem SecondEncoder11N1_1 : naturalEval (fun j : Fin 16 => FinalMessageValues ⟨1+4*j.val,by omega⟩) (word 1459337192 0 0 0 0 0 0 0) = (word 1035309570 298276169 657956543 48665044 2001560254 32595164 471936258 1417080613) := by
  rw [natural_eval_four (n := 4),SecondEncoder11Double2,SecondEncoder11Twice2]
  have hl0 : laneCoefficients 4 0 (fun j : Fin 16 => FinalMessageValues ⟨1+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨1+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 1+4*(4*j.val+0) = 1+16*j.val
    omega
  rw [hl0]
  rw [SecondEncoder11N2_1]
  have hl1 : laneCoefficients 4 1 (fun j : Fin 16 => FinalMessageValues ⟨1+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨5+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 1+4*(4*j.val+1) = 5+16*j.val
    omega
  rw [hl1]
  rw [SecondEncoder11N2_5]
  have hl2 : laneCoefficients 4 2 (fun j : Fin 16 => FinalMessageValues ⟨1+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨9+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 1+4*(4*j.val+2) = 9+16*j.val
    omega
  rw [hl2]
  rw [SecondEncoder11N2_9]
  have hl3 : laneCoefficients 4 3 (fun j : Fin 16 => FinalMessageValues ⟨1+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨13+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 1+4*(4*j.val+3) = 13+16*j.val
    omega
  rw [hl3]
  rw [SecondEncoder11N2_13]
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 5464264 0 0 0 0 0 0 0)*b) SecondEncoder11N1_1Even SecondEncoder11N1_1Odd) SecondEncoder11N1_1Join
theorem SecondEncoder11N2_2Even : (word 1880912690 660280061 1186833777 297197628 922682951 1337023565 545965685 366803473) + (word 1284351262 0 0 0 0 0 0 0) * (word 1211672466 2007098220 1990770429 1774169198 175930457 1287461035 641631008 1061682432) = (word 962379616 502323029 99457138 1613025039 486898226 919906632 903951426 1698063671) := by
  exact scalar_horner_cells 1284351262 1880912690 660280061 1186833777 297197628 922682951 1337023565 545965685 366803473 1211672466 2007098220 1990770429 1774169198 175930457 1287461035 641631008 1061682432 962379616 502323029 99457138 1613025039 486898226 919906632 903951426 1698063671
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1556213062718664782) 962379616 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2577819132475233701) 502323029 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2556848514025265175) 99457138 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2278656448750025504) 1613025039 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (225956505394869685) 486898226 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1653552206415099735) 919906632 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (824079595409097781) 903951426 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1363573171749232657) 1698063671 2147483647).mpr (by norm_num))
theorem SecondEncoder11N2_2Odd : (word 695333426 1459316988 1376598833 2061015321 1079705427 1111491005 1442601209 1057885874) + (word 1284351262 0 0 0 0 0 0 0) * (word 1729631629 1975984695 467054622 1860482885 712707596 907524256 642022818 1288910147) = (word 1014610953 1880780809 1843755950 320409600 1893233516 864073221 1478066013 1224468207) := by
  exact scalar_horner_cells 1284351262 695333426 1459316988 1376598833 2061015321 1079705427 1111491005 1442601209 1057885874 1729631629 1975984695 467054622 1860482885 712707596 907524256 642022818 1288910147 1014610953 1880780809 1843755950 320409600 1893233516 864073221 1478066013 1224468207
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2221454566196599224) 1014610953 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2537858438175252078) 1880780809 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (599862194565231797) 1843755950 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2389513543340166191) 320409600 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (915366901439291579) 1893233516 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1165579924600702077) 864073221 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (824582817973697525) 1478066013 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1655413374961941388) 1224468207 2147483647).mpr (by norm_num))
theorem SecondEncoder11N2_2Join : (word 962379616 502323029 99457138 1613025039 486898226 919906632 903951426 1698063671) + (word 380174508 0 0 0 0 0 0 0) * (word 1014610953 1880780809 1843755950 320409600 1893233516 864073221 1478066013 1224468207) = (word 1305270985 1065200673 158284845 1214059776 2092513528 1908020258 151026371 2032678517) := by
  exact scalar_horner_cells 380174508 962379616 502323029 99457138 1613025039 486898226 919906632 903951426 1698063671 1014610953 1880780809 1843755950 320409600 1893233516 864073221 1478066013 1224468207 1305270985 1065200673 158284845 1214059776 2092513528 1908020258 151026371 2032678517
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (385729220830565740) 1305270985 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (715024919219740001) 1065200673 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (700949011262779738) 158284845 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (121811563651501839) 1214059776 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (719759120961308354) 2092513528 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (328498612589556900) 1908020258 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (561923020187748030) 151026371 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (465511599855930827) 2032678517 2147483647).mpr (by norm_num))
theorem SecondEncoder11N2_2 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨2+16*j.val,by omega⟩) (word 1284351262 0 0 0 0 0 0 0) = (word 1305270985 1065200673 158284845 1214059776 2092513528 1908020258 151026371 2032678517) := by
  rw [natural_eval_four (n := 1),SecondEncoder11Double4,SecondEncoder11Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 380174508 0 0 0 0 0 0 0)*b) SecondEncoder11N2_2Even SecondEncoder11N2_2Odd) SecondEncoder11N2_2Join
theorem SecondEncoder11N2_6Even : (word 1734560868 546381972 1639882131 1252371562 893595628 1094481224 76206554 443509071) + (word 1284351262 0 0 0 0 0 0 0) * (word 1400394723 422684986 1748176610 103254916 107062810 1179612014 1103261431 804441243) = (word 125911047 309900559 152937871 194405433 484864868 429186286 607665329 147817285) := by
  exact scalar_horner_cells 1284351262 1734560868 546381972 1639882131 1252371562 893595628 1094481224 76206554 443509071 1400394723 422684986 1748176610 103254916 107062810 1179612014 1103261431 804441243 125911047 309900559 152937871 194405433 484864868 429186286 607665329 147817285
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1798598731517751294) 125911047 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (542875995743934304) 309900559 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2245272836892263951) 152937871 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (132615582924675554) 194405433 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (137506256030361848) 484864868 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1515036179945742892) 429186286 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1416975211296982476) 607665329 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1033185126095407737) 147817285 2147483647).mpr (by norm_num))
theorem SecondEncoder11N2_6Odd : (word 654256867 1416688936 190582695 1719892130 2022121743 182689139 1423723770 1484067363) + (word 1284351262 0 0 0 0 0 0 0) * (word 2026615258 1349724939 646327374 191484995 1347318141 1997866085 2125028805 1540710641) = (word 231744062 635076518 799265432 1182006993 1052667929 973634473 1130822835 1251677300) := by
  exact scalar_horner_cells 1284351262 654256867 1416688936 190582695 1719892130 2022121743 182689139 1423723770 1484067363 2026615258 1349724939 646327374 191484995 1347318141 1997866085 2125028805 1540710641 231744062 635076518 799265432 1182006993 1052667929 973634473 1130822835 1251677300
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2602885864855012463) 231744062 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1733520930174211954) 635076518 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (830111378652628683) 799265432 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (245933996702205820) 1182006993 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1730429756730965685) 1052667929 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2565961827759438409) 973634473 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2729283428911825680) 1130822835 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1978813657629246305) 1251677300 2147483647).mpr (by norm_num))
theorem SecondEncoder11N2_6Join : (word 125911047 309900559 152937871 194405433 484864868 429186286 607665329 147817285) + (word 380174508 0 0 0 0 0 0 0) * (word 231744062 635076518 799265432 1182006993 1052667929 973634473 1130822835 1251677300) = (word 1085817969 277872951 704000621 469208566 1987467064 1243547452 763606712 785017310) := by
  exact scalar_horner_cells 380174508 125911047 309900559 152937871 194405433 484864868 429186286 607665329 147817285 231744062 635076518 799265432 1182006993 1052667929 973634473 1130822835 1251677300 1085817969 277872951 704000621 469208566 1987467064 1243547452 763606712 785017310
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (88103184878682543) 1085817969 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (241439903082903703) 277872951 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (303860342524945327) 704000621 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (449368927210739877) 469208566 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (400197512479818800) 1987467064 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (370151007173800570) 1243547452 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (429910015538955509) 763606712 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (475855801850085685) 785017310 2147483647).mpr (by norm_num))
theorem SecondEncoder11N2_6 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨6+16*j.val,by omega⟩) (word 1284351262 0 0 0 0 0 0 0) = (word 1085817969 277872951 704000621 469208566 1987467064 1243547452 763606712 785017310) := by
  rw [natural_eval_four (n := 1),SecondEncoder11Double4,SecondEncoder11Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 380174508 0 0 0 0 0 0 0)*b) SecondEncoder11N2_6Even SecondEncoder11N2_6Odd) SecondEncoder11N2_6Join
theorem SecondEncoder11N2_10Even : (word 81466254 1563301421 217830750 1781109876 1736384049 144298571 839653157 1077327547) + (word 1284351262 0 0 0 0 0 0 0) * (word 1077550674 1865434086 1617690904 189370635 1377716938 1338708756 227398819 1443889058) = (word 852037642 1892088843 1782268463 1427363446 1738469266 1735316120 1016743736 1032639012) := by
  exact scalar_horner_cells 1284351262 81466254 1563301421 217830750 1781109876 1736384049 144298571 839653157 1077327547 1077550674 1865434086 1617690904 189370635 1377716938 1338708756 227398819 1443889058 852037642 1892088843 1782268463 1427363446 1738469266 1735316120 1016743736 1032639012
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1383953568102316842) 852037642 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2395872624095217953) 1892088843 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2077683354296151598) 1782268463 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (243218415829101246) 1427363446 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1769472489735459805) 1738469266 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1719372280363348643) 1735316120 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (292059960999612735) 1016743736 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1854460734907618743) 1032639012 2147483647).mpr (by norm_num))
theorem SecondEncoder11N2_10Odd : (word 1327547215 1198723222 1626757231 1539824390 917129150 1477045477 1691691957 647484010) + (word 1284351262 0 0 0 0 0 0 0) * (word 922278865 1324991809 1249854805 904317839 2113865559 1300060568 100017089 2028993762) = (word 1693831773 618906967 1005535964 537300842 76419267 1586074098 1033273186 696480107) := by
  exact scalar_horner_cells 1284351262 1327547215 1198723222 1626757231 1539824390 917129150 1477045477 1691691957 647484010 922278865 1324991809 1249854805 904317839 2113865559 1300060568 100017089 2028993762 1693831773 618906967 1005535964 537300842 76419267 1586074098 1033273186 696480107
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1184530025506224845) 1693831773 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1701754903227536180) 618906967 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1605252597745271141) 1005535964 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1161461759308587208) 537300842 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2714945899317114608) 76419267 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1669734432664282293) 1586074098 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (128457076170408275) 1033273186 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2605940699462311654) 696480107 2147483647).mpr (by norm_num))
theorem SecondEncoder11N2_10Join : (word 852037642 1892088843 1782268463 1427363446 1738469266 1735316120 1016743736 1032639012) + (word 380174508 0 0 0 0 0 0 0) * (word 1693831773 618906967 1005535964 537300842 76419267 1586074098 1033273186 696480107) = (word 2000090053 13004119 1154772916 673291049 1251713296 559634536 743508988 987327818) := by
  exact scalar_horner_cells 380174508 852037642 1892088843 1782268463 1427363446 1738469266 1735316120 1016743736 1032639012 1693831773 618906967 1005535964 537300842 76419267 1586074098 1033273186 696480107 2000090053 13004119 1154772916 673291049 1251713296 559634536 743508988 987327818
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (643951661787080326) 2000090053 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (235292653569086079) 13004119 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (382279142172274175) 1154772916 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (204268084682699182) 673291049 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (29052658971914902) 1251713296 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (602984941594009904) 559634536 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (392824126133886224) 743508988 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (264783983043151368) 987327818 2147483647).mpr (by norm_num))
theorem SecondEncoder11N2_10 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨10+16*j.val,by omega⟩) (word 1284351262 0 0 0 0 0 0 0) = (word 2000090053 13004119 1154772916 673291049 1251713296 559634536 743508988 987327818) := by
  rw [natural_eval_four (n := 1),SecondEncoder11Double4,SecondEncoder11Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 380174508 0 0 0 0 0 0 0)*b) SecondEncoder11N2_10Even SecondEncoder11N2_10Odd) SecondEncoder11N2_10Join
theorem SecondEncoder11N2_14Even : (word 957752921 125264841 891846573 610486465 2109076135 49218582 372688874 8561597) + (word 1284351262 0 0 0 0 0 0 0) * (word 1004505928 1022597149 1565631316 1432639353 1457205385 158525068 1613242693 976766208) = (word 210033912 897252726 1611826382 524130447 219492870 1036055075 1088381696 996511691) := by
  exact scalar_horner_cells 1284351262 957752921 125264841 891846573 610486465 2109076135 49218582 372688874 8561597 1004505928 1022597149 1565631316 1432639353 1457205385 158525068 1613242693 976766208 210033912 897252726 1611826382 524130447 219492870 1036055075 1088381696 996511691
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1290138457271034057) 210033912 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1313373938961016879) 897252726 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2010820557423167365) 1611826382 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1840012161626899951) 524130447 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1871563577327022005) 219492870 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (203601871193654398) 1036055075 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2071970289039517440) 1088381696 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1254510911932316093) 996511691 2147483647).mpr (by norm_num))
theorem SecondEncoder11N2_14Odd : (word 1592261697 61738824 1565083106 77946543 938268265 953093326 1649156379 497586824) + (word 1284351262 0 0 0 0 0 0 0) * (word 854945702 941065007 1023041188 1402387984 1060180522 960615987 1540585618 1851075825) = (word 1837706777 342606320 1449931713 429782346 1599019440 501905753 1763674421 5559965) := by
  exact scalar_horner_cells 1284351262 1592261697 61738824 1565083106 77946543 938268265 953093326 1649156379 497586824 854945702 941065007 1023041188 1402387984 1060180522 960615987 1540585618 1851075825 1837706777 342606320 1449931713 429782346 1599019440 501905753 1763674421 5559965
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1098050592897437621) 1837706777 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1208658029426227658) 342606320 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1313944242450862362) 1449931713 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1801158777141982351) 429782346 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1361644192316787029) 1599019440 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1233768356153918920) 501905753 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1978653084346506295) 1763674421 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2377431572394027974) 5559965 2147483647).mpr (by norm_num))
theorem SecondEncoder11N2_14Join : (word 210033912 897252726 1611826382 524130447 219492870 1036055075 1088381696 996511691) + (word 380174508 0 0 0 0 0 0 0) * (word 1837706777 342606320 1449931713 429782346 1599019440 501905753 1763674421 5559965) = (word 1284835682 418301549 1081802416 599875360 1011475360 509036167 380160610 538560046) := by
  exact scalar_horner_cells 380174508 210033912 897252726 1611826382 524130447 219492870 1036055075 1088381696 996511691 1837706777 342606320 1449931713 429782346 1599019440 501905753 1763674421 5559965 1284835682 418301549 1081802416 599875360 1011475360 509036167 380160610 538560046
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (698649270004274628) 1284835682 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (130250190040943286) 418301549 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (551227077235198586) 1081802416 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (163392292461766215) 599875360 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (607906429103928390) 1011475360 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (190811773745199599) 509036167 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (670504056364241564) 380160610 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2113757954883911) 538560046 2147483647).mpr (by norm_num))
theorem SecondEncoder11N2_14 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨14+16*j.val,by omega⟩) (word 1284351262 0 0 0 0 0 0 0) = (word 1284835682 418301549 1081802416 599875360 1011475360 509036167 380160610 538560046) := by
  rw [natural_eval_four (n := 1),SecondEncoder11Double4,SecondEncoder11Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 380174508 0 0 0 0 0 0 0)*b) SecondEncoder11N2_14Even SecondEncoder11N2_14Odd) SecondEncoder11N2_14Join
theorem SecondEncoder11N1_2Even : (word 1305270985 1065200673 158284845 1214059776 2092513528 1908020258 151026371 2032678517) + (word 1459337192 0 0 0 0 0 0 0) * (word 1085817969 277872951 704000621 469208566 1987467064 1243547452 763606712 785017310) = (word 1786625152 1762355704 972802279 2120476912 347718806 1043800758 89233908 314301677) := by
  exact scalar_horner_cells 1459337192 1305270985 1065200673 158284845 1214059776 2092513528 1908020258 151026371 2032678517 1085817969 277872951 704000621 469208566 1987467064 1243547452 763606712 785017310 1786625152 1762355704 972802279 2120476912 347718806 1043800758 89233908 314301677
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1584574547208874033) 1786625152 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (405510333110294265) 1762355704 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1027374289574681077) 972802279 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (684733512382846448) 2120476912 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2900384606462757816) 347718806 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1814755048628455042) 1043800758 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1114359675033459075) 89233908 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1145604958879472037) 314301677 2147483647).mpr (by norm_num))
theorem SecondEncoder11N1_2Odd : (word 2000090053 13004119 1154772916 673291049 1251713296 559634536 743508988 987327818) + (word 1459337192 0 0 0 0 0 0 0) * (word 1284835682 418301549 1081802416 599875360 1011475360 509036167 380160610 538560046) = (word 991772460 80912508 582778919 1728834722 1445035651 416879071 1198553681 399137483) := by
  exact scalar_horner_cells 1459337192 2000090053 13004119 1154772916 673291049 1251713296 559634536 743508988 987327818 1284835682 418301549 1081802416 599875360 1011475360 509036167 380160610 538560046 991772460 80912508 582778919 1728834722 1445035651 416879071 1198553681 399137483
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1875008498351374997) 991772460 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (610443007939914527) 80912508 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1578714501219028788) 582778919 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (875420424085680169) 1728834722 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1476083612891302416) 1445035651 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (742855411135857600) 416879071 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (554782517849916108) 1198553681 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (785940706240358650) 399137483 2147483647).mpr (by norm_num))
theorem SecondEncoder11N1_2Join : (word 1786625152 1762355704 972802279 2120476912 347718806 1043800758 89233908 314301677) + (word 5464264 0 0 0 0 0 0 0) * (word 991772460 80912508 582778919 1728834722 1445035651 416879071 1198553681 399137483) = (word 208803978 838758162 436873182 825927462 1929827781 1507715193 729879087 2059365048) := by
  exact scalar_horner_cells 5464264 1786625152 1762355704 972802279 2120476912 347718806 1043800758 89233908 314301677 991772460 80912508 582778919 1728834722 1445035651 416879071 1198553681 399137483 208803978 838758162 436873182 825927462 1929827781 1507715193 729879087 2059365048
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (5419308335994592) 208803978 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (442129066969816) 838758162 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3184458839852895) 436873182 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (9446811453851520) 825927462 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (7896056634194670) 1929827781 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2277938343819502) 1507715193 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (6549213820389692) 729879087 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2180992893709189) 2059365048 2147483647).mpr (by norm_num))
theorem SecondEncoder11N1_2 : naturalEval (fun j : Fin 16 => FinalMessageValues ⟨2+4*j.val,by omega⟩) (word 1459337192 0 0 0 0 0 0 0) = (word 208803978 838758162 436873182 825927462 1929827781 1507715193 729879087 2059365048) := by
  rw [natural_eval_four (n := 4),SecondEncoder11Double2,SecondEncoder11Twice2]
  have hl0 : laneCoefficients 4 0 (fun j : Fin 16 => FinalMessageValues ⟨2+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨2+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 2+4*(4*j.val+0) = 2+16*j.val
    omega
  rw [hl0]
  rw [SecondEncoder11N2_2]
  have hl1 : laneCoefficients 4 1 (fun j : Fin 16 => FinalMessageValues ⟨2+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨6+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 2+4*(4*j.val+1) = 6+16*j.val
    omega
  rw [hl1]
  rw [SecondEncoder11N2_6]
  have hl2 : laneCoefficients 4 2 (fun j : Fin 16 => FinalMessageValues ⟨2+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨10+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 2+4*(4*j.val+2) = 10+16*j.val
    omega
  rw [hl2]
  rw [SecondEncoder11N2_10]
  have hl3 : laneCoefficients 4 3 (fun j : Fin 16 => FinalMessageValues ⟨2+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨14+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 2+4*(4*j.val+3) = 14+16*j.val
    omega
  rw [hl3]
  rw [SecondEncoder11N2_14]
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 5464264 0 0 0 0 0 0 0)*b) SecondEncoder11N1_2Even SecondEncoder11N1_2Odd) SecondEncoder11N1_2Join
theorem SecondEncoder11N2_3Even : (word 1362666293 911857269 1552563394 149296628 952313246 2120128743 646266367 770823197) + (word 1284351262 0 0 0 0 0 0 0) * (word 756028143 1888813554 1972575303 2070576874 666077865 1433541773 1072857355 967758545) = (word 1910853451 531634520 1651360919 1272943935 989846462 1458053454 1869231239 1777065924) := by
  exact scalar_horner_cells 1284351262 1362666293 911857269 1552563394 149296628 952313246 2120128743 646266367 770823197 756028143 1888813554 1972575303 2070576874 666077865 1433541773 1072857355 967758545 1910853451 531634520 1651360919 1272943935 989846462 1458053454 1869231239 1777065924
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (971005700932232759) 1910853451 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2425900072674462417) 531634520 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2533479581350645780) 1651360919 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2659348021339211616) 1272943935 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (855477947455328876) 989846462 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1841171187402396269) 1458053454 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1377925698486498377) 1869231239 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1242941909352856987) 1777065924 2147483647).mpr (by norm_num))
theorem SecondEncoder11N2_3Odd : (word 773225407 536336896 1832688748 694768904 178865529 179821784 1259195074 2106577592) + (word 1284351262 0 0 0 0 0 0 0) * (word 1233431217 770320347 296381319 130711738 1626102696 179322177 1006726690 1818054735) = (word 152809937 2982783 779023771 993470561 1391387385 1913350081 600956190 1167358270) := by
  exact scalar_horner_cells 1284351262 773225407 536336896 1832688748 694768904 178865529 179821784 1259195074 2106577592 1233431217 770320347 296381319 130711738 1626102696 179322177 1006726690 1818054735 152809937 2982783 779023771 993470561 1391387385 1913350081 600956190 1167358270
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1584158940917371261) 152809937 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (989361910350064810) 2982783 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (380657722923563326) 779023771 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (167879786353282260) 993470561 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2088487049928067881) 1391387385 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (230312664514359158) 1913350081 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1292990696049777854) 600956190 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2335020895388903162) 1167358270 2147483647).mpr (by norm_num))
theorem SecondEncoder11N2_3Join : (word 1910853451 531634520 1651360919 1272943935 989846462 1458053454 1869231239 1777065924) + (word 380174508 0 0 0 0 0 0 0) * (word 152809937 2982783 779023771 993470561 1391387385 1913350081 600956190 1167358270) = (word 1796640996 1998815581 310782385 494100607 1049618916 522936440 328212983 334280873) := by
  exact scalar_horner_cells 380174508 1910853451 531634520 1651360919 1272943935 989846462 1458053454 1869231239 1777065924 152809937 2982783 779023771 993470561 1391387385 1913350081 600956190 1167358270 1796640996 1998815581 310782385 494100607 1049618916 522936440 328212983 334280873
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (58094444527339447) 1796640996 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1133978591130284) 1998815581 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (296164980511590587) 310782385 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (377692183013602923) 494100607 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (528970015519628042) 1049618916 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (727406927133988602) 522936440 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (228468225732035759) 328212983 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (443799857734047084) 334280873 2147483647).mpr (by norm_num))
theorem SecondEncoder11N2_3 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨3+16*j.val,by omega⟩) (word 1284351262 0 0 0 0 0 0 0) = (word 1796640996 1998815581 310782385 494100607 1049618916 522936440 328212983 334280873) := by
  rw [natural_eval_four (n := 1),SecondEncoder11Double4,SecondEncoder11Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 380174508 0 0 0 0 0 0 0)*b) SecondEncoder11N2_3Even SecondEncoder11N2_3Odd) SecondEncoder11N2_3Join
theorem SecondEncoder11N2_7Even : (word 569767527 1427717573 1504072235 766459532 1136083084 527494939 376967863 1273957856) + (word 1284351262 0 0 0 0 0 0 0) * (word 1353093512 731853579 67160740 1619860889 236269217 1263539210 832904608 769335086) = (word 694932038 147659778 588426174 1699738892 341419418 1045077386 1119528187 1450718287) := by
  exact scalar_horner_cells 1284351262 569767527 1427717573 1504072235 766459532 1136083084 527494939 376967863 1273957856 1353093512 731853579 67160740 1619860889 236269217 1263539210 832904608 769335086 694932038 147659778 588426174 1699738892 341419418 1045077386 1119528187 1450718287
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1737847360310979671) 694932038 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (939957069215584271) 147659778 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (86257982679926115) 588426174 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2080470377818051450) 1699738892 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (303452668161784938) 341419418 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1622828179477477959) 1045077386 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1069742084787383159) 1119528187 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (988096489878936388) 1450718287 2147483647).mpr (by norm_num))
theorem SecondEncoder11N2_7Odd : (word 588560971 1983147768 828165522 132028568 1093531756 2016444521 874627610 1900437752) + (word 1284351262 0 0 0 0 0 0 0) * (word 903084279 1434180133 2016368744 570529293 939267574 739215321 923820497 911424067) = (word 631211776 601029257 604851569 524558803 215595571 2104509298 1143248576 251194413) := by
  exact scalar_horner_cells 1284351262 588560971 1983147768 828165522 132028568 1093531756 2016444521 874627610 1900437752 903084279 1434180133 2016368744 570529293 939267574 739215321 923820497 911424067 631211776 601029257 604851569 524558803 215595571 2104509298 1143248576 251194413
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1159877434014571069) 631211776 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1841991065737025614) 601029257 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2589725741841920450) 604851569 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (732760017604546334) 524558803 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1206349495116110144) 215595571 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (949412132432529623) 2104509298 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1186510022058044824) 1143248576 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1170588652569060306) 251194413 2147483647).mpr (by norm_num))
theorem SecondEncoder11N2_7Join : (word 694932038 147659778 588426174 1699738892 341419418 1045077386 1119528187 1450718287) + (word 380174508 0 0 0 0 0 0 0) * (word 631211776 601029257 604851569 524558803 215595571 2104509298 1143248576 251194413) = (word 373530189 1263927260 939366074 1659546815 110371688 1848563867 471871631 806514655) := by
  exact scalar_horner_cells 380174508 694932038 147659778 588426174 1699738892 341419418 1045077386 1119528187 1450718287 631211776 601029257 604851569 524558803 215595571 2104509298 1143248576 251194413 373530189 1263927260 939366074 1659546815 110371688 1848563867 471871631 806514655
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (239970627079538246) 373530189 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (228496002221240334) 1263927260 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (229949148246029226) 939366074 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (199423886547332816) 1659546815 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (81963940473323486) 110371688 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (800080787993652770) 1848563867 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (434633966022028795) 471871631 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (95497713825342091) 806514655 2147483647).mpr (by norm_num))
theorem SecondEncoder11N2_7 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨7+16*j.val,by omega⟩) (word 1284351262 0 0 0 0 0 0 0) = (word 373530189 1263927260 939366074 1659546815 110371688 1848563867 471871631 806514655) := by
  rw [natural_eval_four (n := 1),SecondEncoder11Double4,SecondEncoder11Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 380174508 0 0 0 0 0 0 0)*b) SecondEncoder11N2_7Even SecondEncoder11N2_7Odd) SecondEncoder11N2_7Join
theorem SecondEncoder11N2_11Even : (word 1706684148 921988922 1154085551 662839737 1908473997 360723301 765506805 1449232563) + (word 1284351262 0 0 0 0 0 0 0) * (word 1339962493 1073833835 520806336 1910940601 598849932 1244099351 2020040453 2037057138) = (word 775288722 2130521672 966244879 85166748 77660403 391249546 62893607 964406377) := by
  exact scalar_horner_cells 1284351262 1706684148 921988922 1154085551 662839737 1908473997 360723301 765506805 1449232563 1339962493 1073833835 520806336 1910940601 598849932 1244099351 2020040453 2037057138 775288722 2130521672 966244879 85166748 77660403 391249546 62893607 964406377
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1720982520623900314) 775288722 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1379179842082538692) 2130521672 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (668898276053281583) 966244879 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2454318973164228199) 85166748 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (769133667821288181) 77660403 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1597860571870954263) 391249546 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2594441505867108491) 62893607 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2616296907405640719) 964406377 2147483647).mpr (by norm_num))
theorem SecondEncoder11N2_11Odd : (word 181495091 1917637105 1800899294 432504816 181186600 268396836 1557560603 1348734091) + (word 1284351262 0 0 0 0 0 0 0) * (word 1392561343 462937713 362938346 1686835687 79801046 1812202781 437866733 131412183) = (word 1941426714 825584934 1461156505 821711240 256959524 2102828631 991667068 1660197039) := by
  exact scalar_horner_cells 1284351262 181495091 1917637105 1800899294 432504816 181186600 268396836 1557560603 1348734091 1392561343 462937713 362938346 1686835687 79801046 1812202781 437866733 131412183 1941426714 825584934 1461156505 821711240 256959524 2102828631 991667068 1660197039
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1788537918475959957) 1941426714 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (594574637836580911) 825584934 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (466140324514191946) 1461156505 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2166489543817591810) 821711240 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (102492574320206652) 256959524 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2327504929045656458) 2102828631 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (562374692673927649) 991667068 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (168779404426959037) 1660197039 2147483647).mpr (by norm_num))
theorem SecondEncoder11N2_11Join : (word 775288722 2130521672 966244879 85166748 77660403 391249546 62893607 964406377) + (word 380174508 0 0 0 0 0 0 0) * (word 1941426714 825584934 1461156505 821711240 256959524 2102828631 991667068 1660197039) = (word 1901953653 1773054815 1640636258 2025194176 91515195 1696842042 1503940701 484307890) := by
  exact scalar_horner_cells 380174508 775288722 2130521672 966244879 85166748 77660403 391249546 62893607 964406377 1941426714 825584934 1461156505 821711240 256959524 2102828631 991667068 1660197039 1901953653 1773054815 1640636258 2025194176 91515195 1696842042 1503940701 484307890
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (738080946588295434) 1901953653 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (313866348226184144) 1773054815 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (555494456365619419) 1640636258 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (312393666470236668) 2025194176 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (97689460690274595) 91515195 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (799441840589988094) 1696842042 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (377006539739596151) 1503940701 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (631164593449288189) 484307890 2147483647).mpr (by norm_num))
theorem SecondEncoder11N2_11 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨11+16*j.val,by omega⟩) (word 1284351262 0 0 0 0 0 0 0) = (word 1901953653 1773054815 1640636258 2025194176 91515195 1696842042 1503940701 484307890) := by
  rw [natural_eval_four (n := 1),SecondEncoder11Double4,SecondEncoder11Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 380174508 0 0 0 0 0 0 0)*b) SecondEncoder11N2_11Even SecondEncoder11N2_11Odd) SecondEncoder11N2_11Join
theorem SecondEncoder11N2_15Even : (word 1739234899 1697759587 959978287 1273913376 1086921205 2138272825 1925879882 1533915518) + (word 1284351262 0 0 0 0 0 0 0) * (word 1773492390 1851153202 1624910221 909678176 2081799927 1049870639 1464528567 94345376) = (word 129279627 1352600283 673616035 315193585 464250704 278355180 2087623583 1962782700) := by
  exact scalar_horner_cells 1284351262 1739234899 1697759587 959978287 1273913376 1086921205 2138272825 1925879882 1533915518 1773492390 1851153202 1624910221 909678176 2081799927 1049870639 1464528567 94345376 129279627 1352600283 673616035 315193585 464250704 278355180 2087623583 1962782700
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2277787190983131079) 129279627 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2377530952841800511) 1352600283 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2086955493938027189) 673616035 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1168346314633371488) 315193585 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2673762364560879079) 464250704 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1348402682274669243) 278355180 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1880969115187381436) 2087623583 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (121172604263380030) 1962782700 2147483647).mpr (by norm_num))
theorem SecondEncoder11N2_15Odd : (word 1640131817 189315871 550290793 1859592344 626169717 439822314 1890981756 859698715) + (word 1284351262 0 0 0 0 0 0 0) * (word 32228253 2052381846 1573135816 1915509097 317914350 219372887 1175271043 1147703641) = (word 1796646564 1664025845 1902072910 348648736 2101141410 1650598586 1047611168 1075586373) := by
  exact scalar_horner_cells 1284351262 1640131817 189315871 550290793 1859592344 626169717 439822314 1890981756 859698715 32228253 2052381846 1573135816 1915509097 317914350 219372887 1175271043 1147703641 1796646564 1664025845 1902072910 348648736 2101141410 1650598586 1047611168 1075586373
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (41392399052737103) 1796646564 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2635979214205305523) 1664025845 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2020458971127290585) 1902072910 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2460186527964022758) 348648736 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (408313697256579417) 2101141410 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (281751844706855708) 1650598586 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1509460849160088022) 1047611168 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1474054620580043657) 1075586373 2147483647).mpr (by norm_num))
theorem SecondEncoder11N2_15Join : (word 129279627 1352600283 673616035 315193585 464250704 278355180 2087623583 1962782700) + (word 380174508 0 0 0 0 0 0 0) * (word 1796646564 1664025845 1902072910 348648736 2101141410 1650598586 1047611168 1075586373) = (word 673572311 1501718763 1136871422 519043248 1689254303 616265202 800608061 466433584) := by
  exact scalar_horner_cells 380174508 129279627 1352600283 673616035 315193585 464250704 278355180 2087623583 1962782700 1796646564 1664025845 1902072910 348648736 2101141410 1650598586 1047611168 1075586373 673572311 1501718763 1136871422 519043248 1689254303 616265202 800608061 466433584
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (683039223647870139) 673572311 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (632620208274759543) 1501718763 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (723119633412994315) 1136871422 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (132547361988815473) 519043248 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (798800402249426984) 1689254303 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (627515505616400868) 616265202 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (398275062457328927) 800608061 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (408910522129562184) 466433584 2147483647).mpr (by norm_num))
theorem SecondEncoder11N2_15 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨15+16*j.val,by omega⟩) (word 1284351262 0 0 0 0 0 0 0) = (word 673572311 1501718763 1136871422 519043248 1689254303 616265202 800608061 466433584) := by
  rw [natural_eval_four (n := 1),SecondEncoder11Double4,SecondEncoder11Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 380174508 0 0 0 0 0 0 0)*b) SecondEncoder11N2_15Even SecondEncoder11N2_15Odd) SecondEncoder11N2_15Join
theorem SecondEncoder11N1_3Even : (word 1796640996 1998815581 310782385 494100607 1049618916 522936440 328212983 334280873) + (word 1459337192 0 0 0 0 0 0 0) * (word 373530189 1263927260 939366074 1659546815 110371688 1848563867 471871631 806514655) = (word 287787166 786404231 25179454 1343858933 1167052767 860856740 1287933111 216690724) := by
  exact scalar_horner_cells 1459337192 1796640996 1998815581 310782385 494100607 1049618916 522936440 328212983 334280873 373530189 1263927260 939366074 1659546815 110371688 1848563867 471871631 806514655 287787166 786404231 25179454 1343858933 1167052767 860856740 1287933111 216690724
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (545106498939130284) 287787166 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1844496060499469501) 786404231 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1370851849002006593) 25179454 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2421838389488744087) 1343858933 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (161069510291839012) 1167052767 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2697678003423377904) 860856740 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (688619821296213135) 1287933111 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1176976832268829633) 216690724 2147483647).mpr (by norm_num))
theorem SecondEncoder11N1_3Odd : (word 1901953653 1773054815 1640636258 2025194176 91515195 1696842042 1503940701 484307890) + (word 1459337192 0 0 0 0 0 0 0) * (word 673572311 1501718763 1136871422 519043248 1689254303 616265202 800608061 466433584) = (word 437774522 1310351914 2068866620 378225756 2108721095 965923369 680355806 1418193908) := by
  exact scalar_horner_cells 1459337192 1901953653 1773054815 1640636258 2025194176 91515195 1696842042 1503940701 484307890 673572311 1501718763 1136871422 519043248 1689254303 616265202 800608061 466433584 437774522 1310351914 2068866620 378225756 2108721095 965923369 680355806 1418193908
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (982969126845644365) 437774522 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2191514044543188311) 1310351914 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1659078750287163282) 2068866620 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (757459118088073792) 378225756 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2465191631205452371) 2108721095 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (899338731110834826) 965923369 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1168357121136245413) 680355806 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (680683877213364018) 1418193908 2147483647).mpr (by norm_num))
theorem SecondEncoder11N1_3Join : (word 287787166 786404231 25179454 1343858933 1167052767 860856740 1287933111 216690724) + (word 5464264 0 0 0 0 0 0 0) * (word 437774522 1310351914 2068866620 378225756 2108721095 965923369 680355806 1418193908) = (word 1601820969 1813832832 610985853 1349271599 809198296 1615049320 793058434 266950353) := by
  exact scalar_horner_cells 5464264 287787166 786404231 25179454 1343858933 1167052767 860856740 1287933111 216690724 437774522 1310351914 2068866620 378225756 2108721095 965923369 680355806 1418193908 1601820969 1813832832 610985853 1349271599 809198296 1615049320 793058434 266950353
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2392115848468974) 1601820969 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (7160109577405527) 1813832832 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (11304833417647134) 610985853 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2066726726242517) 1349271599 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (11522609932501847) 809198296 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (5278061152842156) 1615049320 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3717645025849895) 793058434 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (7749386133194436) 266950353 2147483647).mpr (by norm_num))
theorem SecondEncoder11N1_3 : naturalEval (fun j : Fin 16 => FinalMessageValues ⟨3+4*j.val,by omega⟩) (word 1459337192 0 0 0 0 0 0 0) = (word 1601820969 1813832832 610985853 1349271599 809198296 1615049320 793058434 266950353) := by
  rw [natural_eval_four (n := 4),SecondEncoder11Double2,SecondEncoder11Twice2]
  have hl0 : laneCoefficients 4 0 (fun j : Fin 16 => FinalMessageValues ⟨3+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨3+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 3+4*(4*j.val+0) = 3+16*j.val
    omega
  rw [hl0]
  rw [SecondEncoder11N2_3]
  have hl1 : laneCoefficients 4 1 (fun j : Fin 16 => FinalMessageValues ⟨3+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨7+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 3+4*(4*j.val+1) = 7+16*j.val
    omega
  rw [hl1]
  rw [SecondEncoder11N2_7]
  have hl2 : laneCoefficients 4 2 (fun j : Fin 16 => FinalMessageValues ⟨3+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨11+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 3+4*(4*j.val+2) = 11+16*j.val
    omega
  rw [hl2]
  rw [SecondEncoder11N2_11]
  have hl3 : laneCoefficients 4 3 (fun j : Fin 16 => FinalMessageValues ⟨3+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨15+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 3+4*(4*j.val+3) = 15+16*j.val
    omega
  rw [hl3]
  rw [SecondEncoder11N2_15]
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 5464264 0 0 0 0 0 0 0)*b) SecondEncoder11N1_3Even SecondEncoder11N1_3Odd) SecondEncoder11N1_3Join
theorem SecondEncoder11N0_0Even : (word 1741885730 935874617 2081217345 1279220127 366787811 884275534 1493878952 1045653144) + (word 1886063737 0 0 0 0 0 0 0) * (word 1035309570 298276169 657956543 48665044 2001560254 32595164 471936258 1417080613) = (word 847620002 471815351 755912385 809001843 1749208424 30211711 2069869685 744873981) := by
  exact scalar_horner_cells 1886063737 1741885730 935874617 2081217345 1279220127 366787811 884275534 1493878952 1045653144 1035309570 298276169 657956543 48665044 2001560254 32595164 471936258 1417080613 847620002 471815351 755912385 809001843 1749208424 30211711 2069869685 744873981
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1952659838287948820) 847620002 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (562567866898058170) 471815351 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1240947978355398536) 755912385 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (91785376027129555) 809001843 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3775070212856697009) 1749208424 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (61476557706243402) 30211711 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (890101863883155098) 2069869685 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2672704357630683925) 744873981 2147483647).mpr (by norm_num))
theorem SecondEncoder11N0_0Odd : (word 208803978 838758162 436873182 825927462 1929827781 1507715193 729879087 2059365048) + (word 1886063737 0 0 0 0 0 0 0) * (word 1601820969 1813832832 610985853 1349271599 809198296 1615049320 793058434 266950353) = (word 1798643736 114303539 1688628586 1907239898 39778995 1815992757 878421236 930069012) := by
  exact scalar_horner_cells 1886063737 208803978 838758162 436873182 825927462 1929827781 1507715193 729879087 2059365048 1601820969 1813832832 610985853 1349271599 809198296 1615049320 793058434 266950353 1798643736 114303539 1688628586 1907239898 39778995 1815992757 878421236 930069012
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3021136443005905131) 1798643736 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3421004330253971346) 114303539 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1152358261600185843) 1688628586 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2544812235063832925) 1907239898 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1526199564057619933) 39778995 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3046085957426224033) 1815992757 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1495758754419286945) 878421236 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (503485382432014209) 930069012 2147483647).mpr (by norm_num))
theorem SecondEncoder11N0_0Join : (word 847620002 471815351 755912385 809001843 1749208424 30211711 2069869685 744873981) + (word 1627029783 0 0 0 0 0 0 0) * (word 1798643736 114303539 1688628586 1907239898 39778995 1815992757 878421236 930069012) = (word 1109477822 621119828 2062178790 335301057 1874421353 852753409 464367077 1438381432) := by
  exact scalar_horner_cells 1627029783 847620002 471815351 755912385 809001843 1749208424 30211711 2069869685 744873981 1798643736 114303539 1688628586 1907239898 39778995 1815992757 878421236 930069012 1109477822 621119828 2062178790 335301057 1874421353 852753409 464367077 1438381432
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2926446928326009290) 1109477822 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (185975262727117388) 621119828 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2747449002603089223) 2062178790 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3103136118180883977) 335301057 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (64721611352016509) 1874421353 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2954674301381493442) 852753409 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1429217515061541473) 464367077 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1513249983514258377) 1438381432 2147483647).mpr (by norm_num))
theorem SecondEncoder11N0_0 : naturalEval (fun j : Fin 64 => FinalMessageValues ⟨0+1*j.val,by omega⟩) (word 1886063737 0 0 0 0 0 0 0) = (word 1109477822 621119828 2062178790 335301057 1874421353 852753409 464367077 1438381432) := by
  rw [natural_eval_four (n := 16),SecondEncoder11Double0,SecondEncoder11Twice0]
  have hl0 : laneCoefficients 16 0 (fun j : Fin 64 => FinalMessageValues ⟨0+1*j.val,by omega⟩) = (fun j : Fin 16 => FinalMessageValues ⟨0+4*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 0+1*(4*j.val+0) = 0+4*j.val
    omega
  rw [hl0]
  rw [SecondEncoder11N1_0]
  have hl1 : laneCoefficients 16 1 (fun j : Fin 64 => FinalMessageValues ⟨0+1*j.val,by omega⟩) = (fun j : Fin 16 => FinalMessageValues ⟨1+4*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 0+1*(4*j.val+1) = 1+4*j.val
    omega
  rw [hl1]
  rw [SecondEncoder11N1_1]
  have hl2 : laneCoefficients 16 2 (fun j : Fin 64 => FinalMessageValues ⟨0+1*j.val,by omega⟩) = (fun j : Fin 16 => FinalMessageValues ⟨2+4*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 0+1*(4*j.val+2) = 2+4*j.val
    omega
  rw [hl2]
  rw [SecondEncoder11N1_2]
  have hl3 : laneCoefficients 16 3 (fun j : Fin 64 => FinalMessageValues ⟨0+1*j.val,by omega⟩) = (fun j : Fin 16 => FinalMessageValues ⟨3+4*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 0+1*(4*j.val+3) = 3+4*j.val
    omega
  rw [hl3]
  rw [SecondEncoder11N1_3]
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1627029783 0 0 0 0 0 0 0)*b) SecondEncoder11N0_0Even SecondEncoder11N0_0Odd) SecondEncoder11N0_0Join
theorem SecondEncoder11Actual : ConcreteProjection.secondEncoder FinalMessageValues
    (parentIndex (pinnedQueries ⟨11,by omega⟩)) = Second11Value := by
  unfold ConcreteProjection.secondEncoder
  change naturalEval FinalMessageValues (algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (AspisV5FriReleasedLineGeometry.storedLine16X ⟨31550,by omega⟩)) = _
  rw [SecondEncoder11X]
  rw [show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (1886063737:ZMod AspisCircleGroupOrder.P) = (word 1886063737 0 0 0 0 0 0 0) from embedded_scalar_word 1886063737,Second11Value]
  simpa only [Nat.one_mul,Nat.zero_add] using SecondEncoder11N0_0
#print axioms SecondEncoder11X
#print axioms SecondEncoder11Actual
end AspisRefine.PinnedArithmetic
