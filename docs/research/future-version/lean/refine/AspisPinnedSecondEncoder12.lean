import AspisPinnedSecondEncoder11
import AspisPinnedNaturalEvalCells
import AspisPinnedScalarHornerCells
import R1NaturalEmbedding
import AspisPinnedFinalCoordinates
import AspisPinnedSecondValue12
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AspisR1 AspisCircleTensorBinding AspisCircleGroupOrder
open AspisRefine.Pinned
attribute [local irreducible] naturalEval FinalMessageValues word
theorem CirclePower95789056 : (g^(95789056:Nat)).val = (551477562,1319865135) := by
  exact circle_power_even 47894528 1704229874 2002956191 551477562 1319865135 CirclePower47894528 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1107434039631172605) 551477562 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (6826995554030899868) 1319865135 2147483647).mpr (by norm_num))
theorem SecondEncoder12X : AspisV5FriReleasedLineGeometry.storedLine16X ⟨54992,by omega⟩ = (551477562:ZMod AspisCircleGroupOrder.P) := by
  unfold AspisV5FriReleasedLineGeometry.storedLine16X AspisV5FriReleasedLineGeometry.storedLine16Point AspisV5FriReleasedLineGeometry.line16Point
  change AspisCircleGroupOrder.X (g^(95789056:Int)) = _
  exact circle_nat_coordinate 95789056 551477562 1319865135 CirclePower95789056
theorem SecondEncoder12Double0 : doubledFactor ((word 551477562 0 0 0 0 0 0 0)) 1 = (word 1583344558 0 0 0 0 0 0 0) := by
  have h : doubledFactor (551477562 : ZMod AspisCircleGroupOrder.P) 1 = 1583344558 := doubled_cell _ _ (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (608255002778927687) 1583344558 2147483647).mpr (by norm_num))
  have hm := congrArg (algebraMap (ZMod AspisCircleGroupOrder.P) WideExact) h
  rw [NaturalEmbedding.map_doubledFactor] at hm
  rw [show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (551477562:ZMod AspisCircleGroupOrder.P) = (word 551477562 0 0 0 0 0 0 0) from embedded_scalar_word 551477562,show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (1583344558:ZMod AspisCircleGroupOrder.P) = (word 1583344558 0 0 0 0 0 0 0) from embedded_scalar_word 1583344558] at hm
  exact hm
theorem SecondEncoder12Double1 : doubledFactor ((word 1583344558 0 0 0 0 0 0 0)) 1 = (word 593766554 0 0 0 0 0 0 0) := by
  have h : doubledFactor (1583344558 : ZMod AspisCircleGroupOrder.P) 1 = 593766554 := doubled_cell _ _ (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (5013959978696430727) 593766554 2147483647).mpr (by norm_num))
  have hm := congrArg (algebraMap (ZMod AspisCircleGroupOrder.P) WideExact) h
  rw [NaturalEmbedding.map_doubledFactor] at hm
  rw [show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (1583344558:ZMod AspisCircleGroupOrder.P) = (word 1583344558 0 0 0 0 0 0 0) from embedded_scalar_word 1583344558,show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (593766554:ZMod AspisCircleGroupOrder.P) = (word 593766554 0 0 0 0 0 0 0) from embedded_scalar_word 593766554] at hm
  exact hm
theorem SecondEncoder12Double2 : doubledFactor ((word 593766554 0 0 0 0 0 0 0)) 1 = (word 1225990766 0 0 0 0 0 0 0) := by
  have h : doubledFactor (593766554 : ZMod AspisCircleGroupOrder.P) 1 = 1225990766 := doubled_cell _ _ (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (705117441298069831) 1225990766 2147483647).mpr (by norm_num))
  have hm := congrArg (algebraMap (ZMod AspisCircleGroupOrder.P) WideExact) h
  rw [NaturalEmbedding.map_doubledFactor] at hm
  rw [show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (593766554:ZMod AspisCircleGroupOrder.P) = (word 593766554 0 0 0 0 0 0 0) from embedded_scalar_word 593766554,show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (1225990766:ZMod AspisCircleGroupOrder.P) = (word 1225990766 0 0 0 0 0 0 0) from embedded_scalar_word 1225990766] at hm
  exact hm
theorem SecondEncoder12Double3 : doubledFactor ((word 1225990766 0 0 0 0 0 0 0)) 1 = (word 224033483 0 0 0 0 0 0 0) := by
  have h : doubledFactor (1225990766 : ZMod AspisCircleGroupOrder.P) 1 = 224033483 := doubled_cell _ _ (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3006106716634533511) 224033483 2147483647).mpr (by norm_num))
  have hm := congrArg (algebraMap (ZMod AspisCircleGroupOrder.P) WideExact) h
  rw [NaturalEmbedding.map_doubledFactor] at hm
  rw [show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (1225990766:ZMod AspisCircleGroupOrder.P) = (word 1225990766 0 0 0 0 0 0 0) from embedded_scalar_word 1225990766,show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (224033483:ZMod AspisCircleGroupOrder.P) = (word 224033483 0 0 0 0 0 0 0) from embedded_scalar_word 224033483] at hm
  exact hm
theorem SecondEncoder12Double4 : doubledFactor ((word 224033483 0 0 0 0 0 0 0)) 1 = (word 1645050813 0 0 0 0 0 0 0) := by
  have h : doubledFactor (224033483 : ZMod AspisCircleGroupOrder.P) 1 = 1645050813 := doubled_cell _ _ (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (100382003010222577) 1645050813 2147483647).mpr (by norm_num))
  have hm := congrArg (algebraMap (ZMod AspisCircleGroupOrder.P) WideExact) h
  rw [NaturalEmbedding.map_doubledFactor] at hm
  rw [show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (224033483:ZMod AspisCircleGroupOrder.P) = (word 224033483 0 0 0 0 0 0 0) from embedded_scalar_word 224033483,show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (1645050813:ZMod AspisCircleGroupOrder.P) = (word 1645050813 0 0 0 0 0 0 0) from embedded_scalar_word 1645050813] at hm
  exact hm
theorem SecondEncoder12Double5 : doubledFactor ((word 1645050813 0 0 0 0 0 0 0)) 1 = (word 406560988 0 0 0 0 0 0 0) := by
  have h : doubledFactor (1645050813 : ZMod AspisCircleGroupOrder.P) 1 = 406560988 := doubled_cell _ _ (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (5412384354703921937) 406560988 2147483647).mpr (by norm_num))
  have hm := congrArg (algebraMap (ZMod AspisCircleGroupOrder.P) WideExact) h
  rw [NaturalEmbedding.map_doubledFactor] at hm
  rw [show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (1645050813:ZMod AspisCircleGroupOrder.P) = (word 1645050813 0 0 0 0 0 0 0) from embedded_scalar_word 1645050813,show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (406560988:ZMod AspisCircleGroupOrder.P) = (word 406560988 0 0 0 0 0 0 0) from embedded_scalar_word 406560988] at hm
  exact hm
theorem SecondEncoder12Twice0 : doubledFactor (word 551477562 0 0 0 0 0 0 0) 2 = (word 593766554 0 0 0 0 0 0 0) := by
  rw [show (2:Nat) = 1+1 from rfl,AspisV5FriNaturalBasisRadix4.doubledFactor_add,SecondEncoder12Double0,SecondEncoder12Double1]
theorem SecondEncoder12Twice2 : doubledFactor (word 593766554 0 0 0 0 0 0 0) 2 = (word 224033483 0 0 0 0 0 0 0) := by
  rw [show (2:Nat) = 1+1 from rfl,AspisV5FriNaturalBasisRadix4.doubledFactor_add,SecondEncoder12Double2,SecondEncoder12Double3]
theorem SecondEncoder12Twice4 : doubledFactor (word 224033483 0 0 0 0 0 0 0) 2 = (word 406560988 0 0 0 0 0 0 0) := by
  rw [show (2:Nat) = 1+1 from rfl,AspisV5FriNaturalBasisRadix4.doubledFactor_add,SecondEncoder12Double4,SecondEncoder12Double5]
theorem SecondEncoder12N2_0Even : (word 1213667367 813612957 1407149891 1066313972 1402109752 1212378485 230946242 1892204200) + (word 224033483 0 0 0 0 0 0 0) * (word 751593879 808070751 1584866399 35810466 1361495387 1063123509 215986458 1841095909) = (word 126039634 561454981 703554735 1137509043 819177865 2135190979 1946655486 530326422) := by
  exact scalar_horner_cells 224033483 1213667367 813612957 1407149891 1066313972 1402109752 1212378485 230946242 1892204200 751593879 808070751 1584866399 35810466 1361495387 1063123509 215986458 1841095909 126039634 561454981 703554735 1137509043 819177865 2135190979 1946655486 530326422
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (168382195727517924) 126039634 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (181034905670568690) 561454981 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (355063140864787608) 703554735 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (8022744492147050) 1137509043 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (305020555040152673) 819177865 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (238175263792830332) 2135190979 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (48388198697519456) 1946655486 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (412467130922525247) 530326422 2147483647).mpr (by norm_num))
theorem SecondEncoder12N2_0Odd : (word 965491571 1577915901 90082722 1860944331 981936563 583530391 400888017 390354927) + (word 224033483 0 0 0 0 0 0 0) * (word 1302875526 934732730 698845500 1146617063 597313715 1779758593 1722077052 1102277409) = (word 438930795 1003373479 873426408 982426134 640218025 1393467871 1338243985 252489514) := by
  exact scalar_horner_cells 224033483 965491571 1577915901 90082722 1860944331 981936563 583530391 400888017 390354927 1302875526 934732730 698845500 1146617063 597313715 1779758593 1722077052 1102277409 438930795 1003373479 873426408 982426134 640218025 1393467871 1338243985 252489514
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (291887742970728629) 438930795 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (209411430753914491) 1003373479 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (156564791533959222) 873426408 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (256880616152064760) 982426134 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (133818272997055908) 640218025 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (398725517072499810) 1393467871 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (385802920354820133) 1338243985 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (246947047560840474) 252489514 2147483647).mpr (by norm_num))
theorem SecondEncoder12N2_0Join : (word 126039634 561454981 703554735 1137509043 819177865 2135190979 1946655486 530326422) + (word 1645050813 0 0 0 0 0 0 0) * (word 438930795 1003373479 873426408 982426134 640218025 1393467871 1338243985 252489514) = (word 127703322 1854637919 264981762 1525980706 955391976 785057821 118387627 1489760138) := by
  exact scalar_horner_cells 1645050813 126039634 561454981 703554735 1137509043 819177865 2135190979 1946655486 530326422 438930795 1003373479 873426408 982426134 640218025 1393467871 1338243985 252489514 127703322 1854637919 264981762 1525980706 955391976 785057821 118387627 1489760138
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (722063461291525969) 127703322 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1650600357933043408) 1854637919 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1436830823279624439) 264981762 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1616140911586655985) 1525980706 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1053191183342682190) 955391976 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2292325456213120102) 785057821 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2201479357463265291) 118387627 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (415358080810001304) 1489760138 2147483647).mpr (by norm_num))
theorem SecondEncoder12N2_0 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨0+16*j.val,by omega⟩) (word 224033483 0 0 0 0 0 0 0) = (word 127703322 1854637919 264981762 1525980706 955391976 785057821 118387627 1489760138) := by
  rw [natural_eval_four (n := 1),SecondEncoder12Double4,SecondEncoder12Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1645050813 0 0 0 0 0 0 0)*b) SecondEncoder12N2_0Even SecondEncoder12N2_0Odd) SecondEncoder12N2_0Join
theorem SecondEncoder12N2_4Even : (word 826798254 1904578664 1291927052 1994897758 289426841 727445281 869799204 1927009626) + (word 224033483 0 0 0 0 0 0 0) * (word 1427230089 1648723266 2446663 1517011596 2000549500 628428508 932028528 208088860) = (word 1650665297 1033647727 1262065766 263754408 652373739 293858645 1556567327 1917110218) := by
  exact scalar_horner_cells 224033483 826798254 1904578664 1291927052 1994897758 289426841 727445281 869799204 1927009626 1427230089 1648723266 2446663 1517011596 2000549500 628428508 932028528 208088860 1650665297 1033647727 1262065766 263754408 652373739 293858645 1556567327 1917110218
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (319747328707868241) 1650665297 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (369369217689694142) 1033647727 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (548135725544281) 1262065766 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (339861393598166626) 263754408 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (448190072688335341) 652373739 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (140789028191178645) 293858645 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (208805598253002228) 1556567327 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (46618874006309006) 1917110218 2147483647).mpr (by norm_num))
theorem SecondEncoder12N2_4Odd : (word 97059888 1029978200 684868367 976842103 2067396965 1332387641 1084141282 1404862811) + (word 224033483 0 0 0 0 0 0 0) * (word 1258828241 1939959230 1850357758 1336006516 73321534 1793716322 799233515 500617635) = (word 357825976 596568982 489239846 726878341 335295015 454444647 111939969 1516721298) := by
  exact scalar_horner_cells 224033483 97059888 1029978200 684868367 976842103 2067396965 1332387641 1084141282 1404862811 1258828241 1939959230 1850357758 1336006516 73321534 1793716322 799233515 500617635 357825976 596568982 489239846 726878341 335295015 454444647 111939969 1516721298
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (282019675427053291) 357825976 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (434615824204876290) 596568982 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (414542094005679481) 489239846 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (299310194067017331) 726878341 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (16426480708319887) 335295015 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (401852516463997167) 454444647 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (179055069179924027) 111939969 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (112155113825135516) 1516721298 2147483647).mpr (by norm_num))
theorem SecondEncoder12N2_4Join : (word 1650665297 1033647727 1262065766 263754408 652373739 293858645 1556567327 1917110218) + (word 1645050813 0 0 0 0 0 0 0) * (word 357825976 596568982 489239846 726878341 335295015 454444647 111939969 1516721298) = (word 1593535888 657219952 1953740421 1241405366 494298123 1522814137 1088597424 1255866424) := by
  exact scalar_horner_cells 1645050813 1650665297 1033647727 1262065766 263754408 652373739 293858645 1556567327 1917110218 357825976 596568982 489239846 726878341 335295015 454444647 111939969 1516721298 1593535888 657219952 1953740421 1241405366 494298123 1522814137 1088597424 1255866424
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (588641914381983785) 1593535888 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (981386289883330093) 657219952 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (804824407676360564) 1953740421 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1195751806077895641) 1241405366 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (551577337672970934) 494298123 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (747584536304706656) 1522814137 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (184146938567212124) 1088597424 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2495083606286425492) 1255866424 2147483647).mpr (by norm_num))
theorem SecondEncoder12N2_4 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨4+16*j.val,by omega⟩) (word 224033483 0 0 0 0 0 0 0) = (word 1593535888 657219952 1953740421 1241405366 494298123 1522814137 1088597424 1255866424) := by
  rw [natural_eval_four (n := 1),SecondEncoder12Double4,SecondEncoder12Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1645050813 0 0 0 0 0 0 0)*b) SecondEncoder12N2_4Even SecondEncoder12N2_4Odd) SecondEncoder12N2_4Join
theorem SecondEncoder12N2_8Even : (word 40985726 2077261552 815186184 1221210842 1266598038 1679999064 600855812 1700107522) + (word 224033483 0 0 0 0 0 0 0) * (word 2032020984 1186504707 368739285 347985122 1258351098 1129109443 119468654 1066674864) = (word 1025160762 2078772538 759023501 107194127 812681776 695740027 1515006836 1689078804) := by
  exact scalar_horner_cells 224033483 40985726 2077261552 815186184 1221210842 1266598038 1679999064 600855812 1700107522 2032020984 1186504707 368739285 347985122 1258351098 1129109443 119468654 1066674864 1025160762 2078772538 759023501 107194127 812681776 695740027 1515006836 1689078804
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (455240738615592998) 1025160762 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (265816784182366033) 2078772538 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (82609947152665839) 759023501 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (77960320135050768) 107194127 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (281912780588412372) 812681776 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (252958322883479033) 695740027 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (26764979265797694) 1515006836 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (238970886710578834) 1689078804 2147483647).mpr (by norm_num))
theorem SecondEncoder12N2_8Odd : (word 304505542 569595373 1126667917 1742760777 2052679802 970299213 2121408984 1852620772) + (word 224033483 0 0 0 0 0 0 0) * (word 750890526 2056811945 1172644005 256225607 1486534926 1124832238 110081123 294948549) = (word 502075229 2052530 1135855837 707638335 1197812522 120447619 551196162 1599822829) := by
  exact scalar_horner_cells 224033483 304505542 569595373 1126667917 1742760777 2052679802 970299213 2121408984 1852620772 750890526 2056811945 1172644005 256225607 1486534926 1124832238 110081123 294948549 502075229 2052530 1135855837 707638335 1197812522 120447619 551196162 1599822829
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (168224620195987600) 502075229 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (460794744483949808) 2052530 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (262711521885887332) 1135855837 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (57403116912759958) 707638335 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (333033599125607060) 1197812522 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (252000085040124167) 120447619 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (24661859519650393) 551196162 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (66078352590886939) 1599822829 2147483647).mpr (by norm_num))
theorem SecondEncoder12N2_8Join : (word 1025160762 2078772538 759023501 107194127 812681776 695740027 1515006836 1689078804) + (word 1645050813 0 0 0 0 0 0 0) * (word 502075229 2052530 1135855837 707638335 1197812522 120447619 551196162 1599822829) = (word 874931112 1768513917 194054453 87977469 2108788873 777270584 486912446 1583351525) := by
  exact scalar_horner_cells 1645050813 1025160762 2078772538 759023501 107194127 812681776 695740027 1515006836 1689078804 502075229 2052530 1135855837 707638335 1197812522 120447619 551196162 1599822829 874931112 1768513917 194054453 87977469 2108788873 777270584 486912446 1583351525
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (825939264678771939) 874931112 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3376518223979428) 1768513917 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1868540568866668982) 194054453 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1164101018408910482) 87977469 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1970462463950362162) 2108788873 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (198142454255604274) 777270584 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (906745695935586542) 486912446 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2631789847191488781) 1583351525 2147483647).mpr (by norm_num))
theorem SecondEncoder12N2_8 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨8+16*j.val,by omega⟩) (word 224033483 0 0 0 0 0 0 0) = (word 874931112 1768513917 194054453 87977469 2108788873 777270584 486912446 1583351525) := by
  rw [natural_eval_four (n := 1),SecondEncoder12Double4,SecondEncoder12Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1645050813 0 0 0 0 0 0 0)*b) SecondEncoder12N2_8Even SecondEncoder12N2_8Odd) SecondEncoder12N2_8Join
theorem SecondEncoder12N2_12Even : (word 791729310 1099013888 1545474896 546014370 1055382302 600854957 2017071000 1058194325) + (word 224033483 0 0 0 0 0 0 0) * (word 770888467 789102194 1194338439 133011904 1639320894 179525265 1889270345 1780791738) = (word 130967280 2066684418 1686225570 1938664490 1418819166 1683937231 1469694618 858484886) := by
  exact scalar_horner_cells 224033483 791729310 1099013888 1545474896 546014370 1055382302 600854957 2017071000 1058194325 770888467 789102194 1194338439 133011904 1639320894 179525265 1889270345 1780791738 130967280 2066684418 1686225570 1938664490 1418819166 1683937231 1469694618 858484886
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (172704829058269871) 130967280 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (176785314063775590) 2066684418 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (267571801915427933) 1686225570 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (29799120679596002) 1938664490 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (367262770692876104) 1418819166 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (40219671005302952) 1683937231 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (423259817736032635) 1469694618 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (398956976619957779) 858484886 2147483647).mpr (by norm_num))
theorem SecondEncoder12N2_12Odd : (word 878102572 1824698862 588449883 976673936 1935660151 432607327 1589278674 1719400223) + (word 224033483 0 0 0 0 0 0 0) * (word 1048225283 566912653 422006833 857647012 404532783 1625677519 1380713545 1934286288) = (word 1028159894 1731831522 38846241 677851963 1596608185 1579236282 441224331 397808853) := by
  exact scalar_horner_cells 224033483 878102572 1824698862 588449883 976673936 1935660151 432607327 1589278674 1719400223 1048225283 566912653 422006833 857647012 404532783 1625677519 1380713545 1934286288 1028159894 1731831522 38846241 677851963 1596608185 1579236282 441224331 397808853
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (234837561997253261) 1028159894 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (127007418033059261) 1731831522 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (94543661235239222) 38846241 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (192141648259576732) 677851963 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (90628890298833340) 1596608185 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (364206197248976004) 1579236282 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (309326066100905909) 441224331 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (433344895939181327) 397808853 2147483647).mpr (by norm_num))
theorem SecondEncoder12N2_12Join : (word 130967280 2066684418 1686225570 1938664490 1418819166 1683937231 1469694618 858484886) + (word 1645050813 0 0 0 0 0 0 0) * (word 1028159894 1731831522 38846241 677851963 1596608185 1579236282 441224331 397808853) = (word 1615539807 813361223 1046923717 743316605 82567813 1596435003 1993912070 1536561204) := by
  exact scalar_horner_cells 1645050813 130967280 2066684418 1686225570 1938664490 1418819166 1683937231 1469694618 858484886 1028159894 1731831522 38846241 677851963 1596608185 1579236282 441224331 397808853 1615539807 813361223 1046923717 743316605 82567813 1596435003 1993912070 1536561204
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1691375269649661102) 1615539807 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2848950855311811804) 813361223 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (63904042025269503) 1046923717 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1115100924765460409) 743316605 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2626501594195523571) 82567813 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2597923931307134497) 1596435003 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (725836445896625721) 1993912070 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (654415777904732375) 1536561204 2147483647).mpr (by norm_num))
theorem SecondEncoder12N2_12 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨12+16*j.val,by omega⟩) (word 224033483 0 0 0 0 0 0 0) = (word 1615539807 813361223 1046923717 743316605 82567813 1596435003 1993912070 1536561204) := by
  rw [natural_eval_four (n := 1),SecondEncoder12Double4,SecondEncoder12Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1645050813 0 0 0 0 0 0 0)*b) SecondEncoder12N2_12Even SecondEncoder12N2_12Odd) SecondEncoder12N2_12Join
theorem SecondEncoder12N1_0Even : (word 127703322 1854637919 264981762 1525980706 955391976 785057821 118387627 1489760138) + (word 593766554 0 0 0 0 0 0 0) * (word 1593535888 657219952 1953740421 1241405366 494298123 1522814137 1088597424 1255866424) = (word 176034878 1493986941 1293067331 1429685191 255685560 1362807432 1967075509 1797604896) := by
  exact scalar_horner_cells 593766554 127703322 1854637919 264981762 1525980706 955391976 785057821 118387627 1489760138 1593535888 657219952 1953740421 1241405366 494298123 1522814137 1088597424 1255866424 176034878 1493986941 1293067331 1429685191 255685560 1362807432 1967075509 1797604896
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (946188313020793274) 176034878 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (390235227973723327) 1493986941 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1160065717452660996) 1293067331 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (737104987812909470) 1429685191 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (293497694097770118) 255685560 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (904196103294031719) 1362807432 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (646372741260144523) 1967075509 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (745691480352543034) 1797604896 2147483647).mpr (by norm_num))
theorem SecondEncoder12N1_0Odd : (word 874931112 1768513917 194054453 87977469 2108788873 777270584 486912446 1583351525) + (word 593766554 0 0 0 0 0 0 0) * (word 1615539807 813361223 1046923717 743316605 82567813 1596435003 1993912070 1536561204) = (word 358287556 1170718493 1981948155 616767501 2068641364 1227170414 1206659633 1926273253) := by
  exact scalar_horner_cells 593766554 874931112 1768513917 194054453 87977469 2108788873 777270584 486912446 1583351525 1615539807 813361223 1046923717 743316605 82567813 1596435003 1993912070 1536561204 358287556 1170718493 1981948155 616767501 2068641364 1227170414 1206659633 1926273253
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (959253504927146190) 358287556 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (482946692306449459) 1170718493 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (621628287938015671) 1981948155 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (441356539169806639) 616767501 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (49026007905115275) 2068641364 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (947909711193560246) 1227170414 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1183918299269819226) 1206659633 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (912358652692522541) 1926273253 2147483647).mpr (by norm_num))
theorem SecondEncoder12N1_0Join : (word 176034878 1493986941 1293067331 1429685191 255685560 1362807432 1967075509 1797604896) + (word 1225990766 0 0 0 0 0 0 0) * (word 358287556 1170718493 1981948155 616767501 2068641364 1227170414 1206659633 1926273253) = (word 1703083191 2017443933 1630553540 910461567 1168557795 1135496863 2114339898 1554023314) := by
  exact scalar_horner_cells 1225990766 176034878 1493986941 1293067331 1429685191 255685560 1362807432 1967075509 1797604896 358287556 1170718493 1981948155 616767501 2068641364 1227170414 1206659633 1926273253 1703083191 2017443933 1630553540 910461567 1168557795 1135496863 2114339898 1554023314
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (439257235404742774) 1703083191 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1435290063497422579) 2017443933 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2429850138013804061) 1630553540 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (756151262424580957) 910461567 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2536135210685330384) 1168557795 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1504499597235204556) 1135496863 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1479353569730024387) 2114339898 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2361593222768386694) 1554023314 2147483647).mpr (by norm_num))
theorem SecondEncoder12N1_0 : naturalEval (fun j : Fin 16 => FinalMessageValues ⟨0+4*j.val,by omega⟩) (word 593766554 0 0 0 0 0 0 0) = (word 1703083191 2017443933 1630553540 910461567 1168557795 1135496863 2114339898 1554023314) := by
  rw [natural_eval_four (n := 4),SecondEncoder12Double2,SecondEncoder12Twice2]
  have hl0 : laneCoefficients 4 0 (fun j : Fin 16 => FinalMessageValues ⟨0+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨0+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 0+4*(4*j.val+0) = 0+16*j.val
    omega
  rw [hl0]
  rw [SecondEncoder12N2_0]
  have hl1 : laneCoefficients 4 1 (fun j : Fin 16 => FinalMessageValues ⟨0+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨4+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 0+4*(4*j.val+1) = 4+16*j.val
    omega
  rw [hl1]
  rw [SecondEncoder12N2_4]
  have hl2 : laneCoefficients 4 2 (fun j : Fin 16 => FinalMessageValues ⟨0+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨8+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 0+4*(4*j.val+2) = 8+16*j.val
    omega
  rw [hl2]
  rw [SecondEncoder12N2_8]
  have hl3 : laneCoefficients 4 3 (fun j : Fin 16 => FinalMessageValues ⟨0+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨12+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 0+4*(4*j.val+3) = 12+16*j.val
    omega
  rw [hl3]
  rw [SecondEncoder12N2_12]
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1225990766 0 0 0 0 0 0 0)*b) SecondEncoder12N1_0Even SecondEncoder12N1_0Odd) SecondEncoder12N1_0Join
theorem SecondEncoder12N2_1Even : (word 2002895451 953660078 557004559 920382345 1892417994 1292801089 1711431510 1448758410) + (word 224033483 0 0 0 0 0 0 0) * (word 1240286347 673037698 1145852876 1041509897 748559103 1277064078 817980808 343424958) = (word 1489352010 1923108200 42002822 963683607 542542006 170051591 1487326527 1896092381) := by
  exact scalar_horner_cells 224033483 2002895451 953660078 557004559 920382345 1892417994 1292801089 1711431510 1448758410 1240286347 673037698 1145852876 1041509897 748559103 1277064078 817980808 343424958 1489352010 1923108200 42002822 963683607 542542006 170051591 1487326527 1896092381
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (277865672238652052) 1489352010 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (150782980626902212) 1923108200 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (256709411372851667) 42002822 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (233333090724263596) 963683607 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (167702304968863743) 542542006 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (286105114701324763) 170051591 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (183255091154825774) 1487326527 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (76938690938627124) 1896092381 2147483647).mpr (by norm_num))
theorem SecondEncoder12N2_1Odd : (word 1472111981 135957766 700456534 1921974776 1274128909 1677442717 949319292 707987642) + (word 224033483 0 0 0 0 0 0 0) * (word 586924800 1377695922 325141626 1964622932 1501305823 1360114342 938685863 1726292752) = (word 569807568 1871228231 695018244 1800215801 257942995 1626906267 1536088074 586643404) := by
  exact scalar_horner_cells 224033483 1472111981 135957766 700456534 1921974776 1274128909 1677442717 949319292 707987642 586924800 1377695922 325141626 1964622932 1501305823 1360114342 938685863 1726292752 569807568 1871228231 695018244 1800215801 257942995 1626906267 1536088074 586643404
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (131490808675190381) 569807568 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (308650016056514092) 1871228231 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (72842611641519892) 695018244 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (440141320159606932) 1800215801 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (336342773849000418) 257942995 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (304711154993955903) 1626906267 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (210297064280070121) 1536088074 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (386747378616202858) 586643404 2147483647).mpr (by norm_num))
theorem SecondEncoder12N2_1Join : (word 1489352010 1923108200 42002822 963683607 542542006 170051591 1487326527 1896092381) + (word 1645050813 0 0 0 0 0 0 0) * (word 569807568 1871228231 695018244 1800215801 257942995 1626906267 1536088074 586643404) = (word 317613346 1171569714 1993775978 455213995 185442573 1141631459 630070542 1886105377) := by
  exact scalar_horner_cells 1645050813 1489352010 1923108200 42002822 963683607 542542006 170051591 1487326527 1896092381 569807568 1871228231 695018244 1800215801 257942995 1626906267 1536088074 586643404 317613346 1171569714 1993775978 455213995 185442573 1141631459 630070542 1886105377
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (937362404481304794) 317613346 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3078265524638210003) 1171569714 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1143340327384035194) 1993775978 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2961446467974179820) 455213995 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (424329334174946941) 185442573 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2676343477373196662) 1141631459 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2526942936460630689) 630070542 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (965058210587379833) 1886105377 2147483647).mpr (by norm_num))
theorem SecondEncoder12N2_1 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨1+16*j.val,by omega⟩) (word 224033483 0 0 0 0 0 0 0) = (word 317613346 1171569714 1993775978 455213995 185442573 1141631459 630070542 1886105377) := by
  rw [natural_eval_four (n := 1),SecondEncoder12Double4,SecondEncoder12Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1645050813 0 0 0 0 0 0 0)*b) SecondEncoder12N2_1Even SecondEncoder12N2_1Odd) SecondEncoder12N2_1Join
theorem SecondEncoder12N2_5Even : (word 701766016 1786921711 929497062 45896138 1452004862 952601227 536486153 158584055) + (word 224033483 0 0 0 0 0 0 0) * (word 1365805159 507202732 734531367 1262848629 1131543424 67322234 1552721576 1738479331) = (word 1080918688 1504799695 428531208 2094605243 366118114 736085267 866520284 589334671) := by
  exact scalar_horner_cells 224033483 701766016 1786921711 929497062 45896138 1452004862 952601227 536486153 158584055 1365805159 507202732 734531367 1262848629 1131543424 67322234 1552721576 1738479331 1080918688 1504799695 428531208 2094605243 366118114 736085267 866520284 589334671
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (305986087571904813) 1080918688 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (113630396423997267) 1504799695 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (164559621451258323) 428531208 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (282920376902540945) 2094605243 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (253503615896470654) 366118114 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (15082435518962249) 736085267 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (347861623337015361) 866520284 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (389477579806023928) 589334671 2147483647).mpr (by norm_num))
theorem SecondEncoder12N2_5Odd : (word 1699573066 1829985965 1037842756 1048156995 495356252 1641777978 2106411162 827264285) + (word 224033483 0 0 0 0 0 0 0) * (word 1580943388 847150595 933493053 1665921149 192178774 494935171 1063671361 2136126097) = (word 777622758 952189756 1072294559 463128438 1861337906 69890658 793107887 1111369349) := by
  exact scalar_horner_cells 224033483 1699573066 1829985965 1037842756 1048156995 495356252 1641777978 2106411162 827264285 1580943388 847150595 933493053 1665921149 192178774 494935171 1063671361 2136126097 777622758 952189756 1072294559 463128438 1861337906 69890658 793107887 1111369349
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (354184255339033470) 777622758 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (189790100253358350) 952189756 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (209133701057736355) 1072294559 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (373222118461988962) 463128438 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (43054480593246094) 1861337906 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (110882051860108571) 69890658 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (238298001878591525) 793107887 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (478563770465370136) 1111369349 2147483647).mpr (by norm_num))
theorem SecondEncoder12N2_5Join : (word 1080918688 1504799695 428531208 2094605243 366118114 736085267 866520284 589334671) + (word 1645050813 0 0 0 0 0 0 0) * (word 777622758 952189756 1072294559 463128438 1861337906 69890658 793107887 1111369349) = (word 1112173142 691262740 637554072 504856824 161443853 2052472150 265766037 2030333847) := by
  exact scalar_horner_cells 1645050813 1080918688 1504799695 428531208 2094605243 366118114 736085267 866520284 589334671 777622758 952189756 1072294559 463128438 1861337906 69890658 793107887 1111369349 1112173142 691262740 637554072 504856824 161443853 2052472150 265766037 2030333847
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1279228951336120942) 1112173142 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1566400533742871323) 691262740 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1763979036486957675) 637554072 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (761869815549925337) 504856824 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3061995435899135692) 161443853 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (114973684500090221) 2052472150 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1304702775172582415) 265766037 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1828259051705065408) 2030333847 2147483647).mpr (by norm_num))
theorem SecondEncoder12N2_5 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨5+16*j.val,by omega⟩) (word 224033483 0 0 0 0 0 0 0) = (word 1112173142 691262740 637554072 504856824 161443853 2052472150 265766037 2030333847) := by
  rw [natural_eval_four (n := 1),SecondEncoder12Double4,SecondEncoder12Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1645050813 0 0 0 0 0 0 0)*b) SecondEncoder12N2_5Even SecondEncoder12N2_5Odd) SecondEncoder12N2_5Join
theorem SecondEncoder12N2_9Even : (word 1738068416 1038636041 1981653355 1620136026 1954754734 1932749779 1253966448 1154563041) + (word 224033483 0 0 0 0 0 0 0) * (word 919343220 499620580 1936402594 675935549 1080748348 573538804 1303715547 1571772747) = (word 1304468341 105128315 477267476 1723586376 239149035 1244052917 975907617 1552863382) := by
  exact scalar_horner_cells 224033483 1738068416 1038636041 1981653355 1620136026 1954754734 1932749779 1253966448 1154563041 919343220 499620580 1936402594 675935549 1080748348 573538804 1303715547 1571772747 1304468341 105128315 477267476 1723586376 239149035 1244052917 975907617 1552863382
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (205963665387103676) 1304468341 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (111931739754516181) 105128315 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (433819019605708257) 477267476 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (151432196946123193) 1723586376 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (242123818603690818) 239149035 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (128491897828524111) 1244052917 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (292075936089626649) 975907617 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (352129724149450842) 1552863382 2147483647).mpr (by norm_num))
theorem SecondEncoder12N2_9Odd : (word 3437992 831071894 2089413953 1804944823 557041174 557859801 1525194956 653704742) + (word 224033483 0 0 0 0 0 0 0) * (word 1872533969 1705733611 332232435 260704632 1979911412 1286223411 2039816679 1787653285) = (word 1590613296 554997035 1168501630 1952250060 669191742 922420997 154644458 688010670) := by
  exact scalar_horner_cells 224033483 3437992 831071894 2089413953 1804944823 557041174 557859801 1525194956 653704742 1872533969 1705733611 332232435 260704632 1979911412 1286223411 2039816679 1787653285 1590613296 554997035 1168501630 1952250060 669191742 922420997 154644458 688010670
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (419510307114322019) 1590613296 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (382141442773569007) 554997035 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (74431191668035058) 1168501630 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (58406568546138079) 1952250060 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (443566450218849170) 669191742 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (288157111240330314) 922420997 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (456987236803057913) 154644458 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (400494192488646397) 688010670 2147483647).mpr (by norm_num))
theorem SecondEncoder12N2_9Join : (word 1304468341 105128315 477267476 1723586376 239149035 1244052917 975907617 1552863382) + (word 1645050813 0 0 0 0 0 0 0) * (word 1590613296 554997035 1168501630 1952250060 669191742 922420997 154644458 688010670) = (word 686974919 2024286592 651643541 241760848 745437239 1832472427 1405031459 674959108) := by
  exact scalar_horner_cells 1645050813 1304468341 105128315 477267476 1723586376 239149035 1244052917 975907617 1552863382 1590613296 554997035 1168501630 1952250060 669191742 922420997 154644458 688010670 686974919 2024286592 651643541 241760848 745437239 1832472427 1405031459 674959108
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2616639697057877989) 686974919 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (912998323744467770) 2024286592 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1922244556900592666) 651643541 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3211550550105885156) 241760848 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1100854419469135281) 745437239 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1517429412287173478) 1832472427 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (254397992334751971) 1405031459 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1131812513589038092) 674959108 2147483647).mpr (by norm_num))
theorem SecondEncoder12N2_9 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨9+16*j.val,by omega⟩) (word 224033483 0 0 0 0 0 0 0) = (word 686974919 2024286592 651643541 241760848 745437239 1832472427 1405031459 674959108) := by
  rw [natural_eval_four (n := 1),SecondEncoder12Double4,SecondEncoder12Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1645050813 0 0 0 0 0 0 0)*b) SecondEncoder12N2_9Even SecondEncoder12N2_9Odd) SecondEncoder12N2_9Join
theorem SecondEncoder12N2_13Even : (word 2040755468 716815140 1477303637 773613905 1592352310 281416948 631311106 1835926509) + (word 224033483 0 0 0 0 0 0 0) * (word 1958184019 1834450816 1665574902 1894693592 1896311131 662530775 324417899 1624795963) = (word 1150555471 1883702017 1375183713 875402693 1019735479 618195548 855637469 402495918) := by
  exact scalar_horner_cells 224033483 2040755468 716815140 1477303637 773613905 1592352310 281416948 631311106 1835926509 1958184019 1834450816 1665574902 1894693592 1896311131 662530775 324417899 1624795963 1150555471 1883702017 1375183713 875402693 1019735479 618195548 855637469 402495918
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (438698788172263645) 1150555471 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (410978406417487268) 1883702017 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (373144547969747303) 1375183713 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (424474805407154841) 875402693 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (424837189121951583) 1019735479 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (148429077399356273) 618195548 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (72680472491823323) 855637469 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (364008700591155638) 402495918 2147483647).mpr (by norm_num))
theorem SecondEncoder12N2_13Odd : (word 1897859934 1013484353 991383237 885856602 900455215 488174219 1228912004 1510512964) + (word 224033483 0 0 0 0 0 0 0) * (word 379945446 565465623 1186479859 1113874840 2047470627 1185494922 238835888 1128623140) = (word 561871371 1881062643 486521663 1061555473 236719865 1503847265 1958353452 659233829) := by
  exact scalar_horner_cells 224033483 1897859934 1013484353 991383237 885856602 900455215 488174219 1228912004 1510512964 379945446 565465623 1186479859 1113874840 2047470627 1185494922 238835888 1128623140 561871371 1881062643 486521663 1061555473 236719865 1503847265 1958353452 659233829
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (85120503515228352) 561871371 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (126683234050939262) 1881062643 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (265811216312502134) 486521663 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (249545260917124322) 1061555473 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (458701976807459056) 236719865 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (265590556942647545) 1503847265 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (53507237082949908) 1958353452 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (252849374559109584) 659233829 2147483647).mpr (by norm_num))
theorem SecondEncoder12N2_13Join : (word 1150555471 1883702017 1375183713 875402693 1019735479 618195548 855637469 402495918) + (word 1645050813 0 0 0 0 0 0 0) * (word 561871371 1881062643 486521663 1061555473 236719865 1503847265 1958353452 659233829) = (word 1242632445 1878760341 1344667458 1870770843 1109694080 133270338 1352612897 1727122728) := by
  exact scalar_horner_cells 1645050813 1150555471 1883702017 1375183713 875402693 1019735479 618195548 855637469 402495918 561871371 1881062643 486521663 1061555473 236719865 1503847265 1958353452 659233829 1242632445 1878760341 1344667458 1870770843 1109694080 133270338 1352612897 1727122728
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (924306956815530094) 1242632445 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3094443632054780776) 1878760341 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (800352858635445732) 1344667458 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1746312694778652242) 1870770843 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (389416207391235724) 1109694080 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2473905166534271993) 133270338 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3221590939209593945) 1352612897 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1084473146756048895) 1727122728 2147483647).mpr (by norm_num))
theorem SecondEncoder12N2_13 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨13+16*j.val,by omega⟩) (word 224033483 0 0 0 0 0 0 0) = (word 1242632445 1878760341 1344667458 1870770843 1109694080 133270338 1352612897 1727122728) := by
  rw [natural_eval_four (n := 1),SecondEncoder12Double4,SecondEncoder12Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1645050813 0 0 0 0 0 0 0)*b) SecondEncoder12N2_13Even SecondEncoder12N2_13Odd) SecondEncoder12N2_13Join
theorem SecondEncoder12N1_1Even : (word 317613346 1171569714 1993775978 455213995 185442573 1141631459 630070542 1886105377) + (word 593766554 0 0 0 0 0 0 0) * (word 1112173142 691262740 637554072 504856824 161443853 2052472150 265766037 2030333847) = (word 1916536091 729969678 17226333 849236487 1295397151 787320467 2103044260 1274564693) := by
  exact scalar_horner_cells 593766554 317613346 1171569714 1993775978 455213995 185442573 1141631459 630070542 1886105377 1112173142 691262740 637554072 504856824 161443853 2052472150 265766037 2030333847 1916536091 729969678 17226333 849236487 1295397151 787320467 2103044260 1274564693
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (660371214294306014) 1916536091 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (410448696209967674) 729969678 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (378558286313883866) 17226333 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (299767097105078491) 849236487 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (95859960445735135) 1295397151 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1218689316828102559) 787320467 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (157802984589797040) 2103044260 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1205544333688858615) 1274564693 2147483647).mpr (by norm_num))
theorem SecondEncoder12N1_1Odd : (word 686974919 2024286592 651643541 241760848 745437239 1832472427 1405031459 674959108) + (word 593766554 0 0 0 0 0 0 0) * (word 1242632445 1878760341 1344667458 1870770843 1109694080 133270338 1352612897 1727122728) = (word 808241010 1786607044 528892721 2058836758 171885551 1615046765 1260193896 366306493) := by
  exact scalar_horner_cells 593766554 686974919 2024286592 651643541 241760848 745437239 1832472427 1405031459 674959108 1242632445 1878760341 1344667458 1870770843 1109694080 133270338 1352612897 1727122728 808241010 1786607044 528892721 2058836758 171885551 1615046765 1260193896 366306493
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (737833585443219449) 808241010 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1115545055491721506) 1786607044 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (798418563464243273) 528892721 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1110801157013545870) 2058836758 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (658899230621237559) 171885551 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (79131471177147679) 1615046765 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (803136300152678397) 1260193896 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1025507711214598420) 366306493 2147483647).mpr (by norm_num))
theorem SecondEncoder12N1_1Join : (word 1916536091 729969678 17226333 849236487 1295397151 787320467 2103044260 1274564693) + (word 1225990766 0 0 0 0 0 0 0) * (word 808241010 1786607044 528892721 2058836758 171885551 1615046765 1260193896 366306493) = (word 49125746 1969655476 1766229029 372329384 1103786914 1416257895 294330020 1888004747) := by
  exact scalar_horner_cells 1225990766 1916536091 729969678 17226333 849236487 1295397151 787320467 2103044260 1274564693 808241010 1786607044 528892721 2058836758 171885551 1615046765 1260193896 366306493 49125746 1969655476 1766229029 372329384 1103786914 1416257895 294330020 1888004747
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (990896016879049751) 49125746 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2190363739144525382) 1969655476 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (648417592167840619) 1766229029 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2524114854858613115) 372329384 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (210730099630219217) 1103786914 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1980032421335492457) 1416257895 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1544986081968608596) 294330020 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (449088379218408331) 1888004747 2147483647).mpr (by norm_num))
theorem SecondEncoder12N1_1 : naturalEval (fun j : Fin 16 => FinalMessageValues ⟨1+4*j.val,by omega⟩) (word 593766554 0 0 0 0 0 0 0) = (word 49125746 1969655476 1766229029 372329384 1103786914 1416257895 294330020 1888004747) := by
  rw [natural_eval_four (n := 4),SecondEncoder12Double2,SecondEncoder12Twice2]
  have hl0 : laneCoefficients 4 0 (fun j : Fin 16 => FinalMessageValues ⟨1+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨1+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 1+4*(4*j.val+0) = 1+16*j.val
    omega
  rw [hl0]
  rw [SecondEncoder12N2_1]
  have hl1 : laneCoefficients 4 1 (fun j : Fin 16 => FinalMessageValues ⟨1+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨5+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 1+4*(4*j.val+1) = 5+16*j.val
    omega
  rw [hl1]
  rw [SecondEncoder12N2_5]
  have hl2 : laneCoefficients 4 2 (fun j : Fin 16 => FinalMessageValues ⟨1+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨9+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 1+4*(4*j.val+2) = 9+16*j.val
    omega
  rw [hl2]
  rw [SecondEncoder12N2_9]
  have hl3 : laneCoefficients 4 3 (fun j : Fin 16 => FinalMessageValues ⟨1+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨13+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 1+4*(4*j.val+3) = 13+16*j.val
    omega
  rw [hl3]
  rw [SecondEncoder12N2_13]
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1225990766 0 0 0 0 0 0 0)*b) SecondEncoder12N1_1Even SecondEncoder12N1_1Odd) SecondEncoder12N1_1Join
theorem SecondEncoder12N2_2Even : (word 1880912690 660280061 1186833777 297197628 922682951 1337023565 545965685 366803473) + (word 224033483 0 0 0 0 0 0 0) * (word 1211672466 2007098220 1990770429 1774169198 175930457 1287461035 641631008 1061682432) = (word 264353308 663675730 1407495665 76889905 408557842 713350395 2077713098 186557462) := by
  exact scalar_horner_cells 224033483 1880912690 660280061 1186833777 297197628 922682951 1337023565 545965685 366803473 1211672466 2007098220 1990770429 1774169198 175930457 1287461035 641631008 1061682432 264353308 663675730 1407495665 76889905 408557842 713350395 2077713098 186557462
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (271455204694091768) 264353308 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (449657205609980321) 663675730 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (445999234249107984) 1407495665 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (397473305156454262) 76889905 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (39414313970174682) 408557842 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (288434381234858470) 713350395 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (143746830069006549) 2077713098 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (237852413447674129) 186557462 2147483647).mpr (by norm_num))
theorem SecondEncoder12N2_2Odd : (word 695333426 1459316988 1376598833 2061015321 1079705427 1111491005 1442601209 1057885874) + (word 224033483 0 0 0 0 0 0 0) * (word 1729631629 1975984695 467054622 1860482885 712707596 907524256 642022818 1288910147) = (word 723750151 13712148 682404487 1684040864 625435019 49303024 991768080 2055010928) := by
  exact scalar_horner_cells 224033483 695333426 1459316988 1376598833 2061015321 1079705427 1111491005 1442601209 1057885874 1729631629 1975984695 467054622 1860482885 712707596 907524256 642022818 1288910147 723750151 13712148 682404487 1684040864 625435019 49303024 991768080 2055010928
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (387495398847167233) 723750151 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (442686735034859673) 13712148 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (104635875094507259) 682404487 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (416810462849453776) 1684040864 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (159670366172142295) 625435019 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (203315821090154653) 49303024 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (143834609524616303) 991768080 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (288759030564337875) 2055010928 2147483647).mpr (by norm_num))
theorem SecondEncoder12N2_2Join : (word 264353308 663675730 1407495665 76889905 408557842 713350395 2077713098 186557462) + (word 1645050813 0 0 0 0 0 0 0) * (word 723750151 13712148 682404487 1684040864 625435019 49303024 991768080 2055010928) = (word 1982461072 1913545819 1196485639 83539792 814250409 584122902 1235002875 2067525534) := by
  exact scalar_horner_cells 1645050813 264353308 663675730 1407495665 76889905 408557842 713350395 2077713098 186557462 723750151 13712148 682404487 1684040864 625435019 49303024 991768080 2055010928 1982461072 1913545819 1196485639 83539792 814250409 584122902 1235002875 2067525534
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1190605774575776071) 1982461072 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (22557180879052054) 1913545819 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1122590057541693596) 1196485639 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2770332792525312337) 83539792 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1028872386893178289) 814250409 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (81105980427908907) 584122902 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1631508888389162138) 1235002875 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3380597398016841926) 2067525534 2147483647).mpr (by norm_num))
theorem SecondEncoder12N2_2 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨2+16*j.val,by omega⟩) (word 224033483 0 0 0 0 0 0 0) = (word 1982461072 1913545819 1196485639 83539792 814250409 584122902 1235002875 2067525534) := by
  rw [natural_eval_four (n := 1),SecondEncoder12Double4,SecondEncoder12Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1645050813 0 0 0 0 0 0 0)*b) SecondEncoder12N2_2Even SecondEncoder12N2_2Odd) SecondEncoder12N2_2Join
theorem SecondEncoder12N2_6Even : (word 1734560868 546381972 1639882131 1252371562 893595628 1094481224 76206554 443509071) + (word 224033483 0 0 0 0 0 0 0) * (word 1400394723 422684986 1748176610 103254916 107062810 1179612014 1103261431 804441243) = (word 2102081688 949800920 396752425 1166709751 94943281 289484428 1733083335 670569399) := by
  exact scalar_horner_cells 224033483 1734560868 546381972 1639882131 1252371562 893595628 1094481224 76206554 443509071 1400394723 422684986 1748176610 103254916 107062810 1179612014 1103261431 804441243 2102081688 949800920 396752425 1166709751 94943281 289484428 1733083335 670569399
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (313735309103071077) 2102081688 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (94695590171768210) 949800920 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (391650096477314761) 396752425 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (23132559720723990) 1166709751 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (23985655117662858) 94943281 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (264272589179545986) 289484428 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (247167501122700727) 1733083335 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (180221773981648440) 670569399 2147483647).mpr (by norm_num))
theorem SecondEncoder12N2_6Odd : (word 654256867 1416688936 190582695 1719892130 2022121743 182689139 1423723770 1484067363) + (word 224033483 0 0 0 0 0 0 0) * (word 2026615258 1349724939 646327374 191484995 1347318141 1997866085 2125028805 1540710641) = (word 679815660 998892904 374290765 1783990446 1344498919 898927360 22169168 908747064) := by
  exact scalar_horner_cells 224033483 654256867 1416688936 190582695 1719892130 2022121743 182689139 1423723770 1484067363 2026615258 1349724939 646327374 191484995 1347318141 1997866085 2125028805 1540710641 679815660 998892904 374290765 1783990446 1344498919 898927360 22169168 908747064
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (454029675604940481) 679815660 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (302383580592821473) 998892904 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (144798972946046337) 374290765 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (42899052091979715) 1783990446 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (301844377859436846) 1344498919 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (447588897772813194) 898927360 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (476077606083201585) 22169168 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (345170772682459966) 908747064 2147483647).mpr (by norm_num))
theorem SecondEncoder12N2_6Join : (word 2102081688 949800920 396752425 1166709751 94943281 289484428 1733083335 670569399) + (word 1645050813 0 0 0 0 0 0 0) * (word 679815660 998892904 374290765 1783990446 1344498919 898927360 22169168 908747064) = (word 2059782303 310902484 346768510 1034339982 1749134382 918564058 468073295 189655337) := by
  exact scalar_horner_cells 1645050813 2102081688 949800920 396752425 1166709751 94943281 289484428 1733083335 670569399 679815660 998892904 374290765 1783990446 1344498919 898927360 22169168 908747064 2059782303 310902484 346768510 1034339982 1749134382 918564058 468073295 189655337
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1118331306275213268) 2059782303 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1643229584774931872) 310902484 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (615727327658394370) 346768510 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2934754934743242349) 1034339982 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2211769039873514428) 1749134382 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1478781184685428108) 918564058 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (36469409575016919) 468073295 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1494935097115132431) 189655337 2147483647).mpr (by norm_num))
theorem SecondEncoder12N2_6 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨6+16*j.val,by omega⟩) (word 224033483 0 0 0 0 0 0 0) = (word 2059782303 310902484 346768510 1034339982 1749134382 918564058 468073295 189655337) := by
  rw [natural_eval_four (n := 1),SecondEncoder12Double4,SecondEncoder12Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1645050813 0 0 0 0 0 0 0)*b) SecondEncoder12N2_6Even SecondEncoder12N2_6Odd) SecondEncoder12N2_6Join
theorem SecondEncoder12N2_10Even : (word 81466254 1563301421 217830750 1781109876 1736384049 144298571 839653157 1077327547) + (word 224033483 0 0 0 0 0 0 0) * (word 1077550674 1865434086 1617690904 189370635 1377716938 1338708756 227398819 1443889058) = (word 2129362978 558172431 530924531 2057980278 180211724 1460961900 311516857 1084757495) := by
  exact scalar_horner_cells 224033483 81466254 1563301421 217830750 1781109876 1736384049 144298571 839653157 1077327547 1077550674 1865434086 1617690904 189370635 1377716938 1338708756 227398819 1443889058 2129362978 558172431 530924531 2057980278 180211724 1460961900 311516857 1084757495
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (241407430686683796) 2129362978 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (417919697156802959) 558172431 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (362416927858369382) 530924531 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (42425364718081581) 2057980278 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (308654725944619103) 180211724 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (299915585473575719) 1460961900 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (50944950290309734) 311516857 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (323479495806656561) 1084757495 2147483647).mpr (by norm_num))
theorem SecondEncoder12N2_10Odd : (word 1327547215 1198723222 1626757231 1539824390 917129150 1477045477 1691691957 647484010) + (word 224033483 0 0 0 0 0 0 0) * (word 922278865 1324991809 1249854805 904317839 2113865559 1300060568 100017089 2028993762) = (word 1768869396 496674444 1402235605 1873999380 908035754 1185409536 1267119659 1501227537) := by
  exact scalar_horner_cells 224033483 1327547215 1198723222 1626757231 1539824390 917129150 1477045477 1691691957 647484010 922278865 1324991809 1249854805 904317839 2113865559 1300060568 100017089 2028993762 1768869396 496674444 1402235605 1873999380 908035754 1185409536 1267119659 1501227537
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (206621347750784010) 1768869396 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (296842531115463969) 496674444 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (280009326835193046) 1402235605 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (202597476750027627) 1873999380 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (473576664693641147) 908035754 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (291257098637043821) 1185409536 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (22407178499882944) 1267119659 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (454562540133617056) 1501227537 2147483647).mpr (by norm_num))
theorem SecondEncoder12N2_10Join : (word 2129362978 558172431 530924531 2057980278 180211724 1460961900 311516857 1084757495) + (word 1645050813 0 0 0 0 0 0 0) * (word 1768869396 496674444 1402235605 1873999380 908035754 1185409536 1267119659 1501227537) = (word 42283484 1849739329 1516497374 1788500682 969916462 1184515312 2123799970 138778550) := by
  exact scalar_horner_cells 1645050813 2129362978 558172431 530924531 2057980278 180211724 1460961900 311516857 1084757495 1768869396 496674444 1402235605 1873999380 908035754 1185409536 1267119659 1501227537 42283484 1849739329 1516497374 1788500682 969916462 1184515312 2123799970 138778550
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2909880040109981926) 42283484 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (817054698456695403) 1849739329 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2306748822553721396) 1516497374 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3082824205688476218) 1788500682 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1493764955530979726) 969916462 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1950058922395714668) 1184515312 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2084476225517749624) 2123799970 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2469595581324595076) 138778550 2147483647).mpr (by norm_num))
theorem SecondEncoder12N2_10 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨10+16*j.val,by omega⟩) (word 224033483 0 0 0 0 0 0 0) = (word 42283484 1849739329 1516497374 1788500682 969916462 1184515312 2123799970 138778550) := by
  rw [natural_eval_four (n := 1),SecondEncoder12Double4,SecondEncoder12Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1645050813 0 0 0 0 0 0 0)*b) SecondEncoder12N2_10Even SecondEncoder12N2_10Odd) SecondEncoder12N2_10Join
theorem SecondEncoder12N2_14Even : (word 957752921 125264841 891846573 610486465 2109076135 49218582 372688874 8561597) + (word 224033483 0 0 0 0 0 0 0) * (word 1004505928 1022597149 1565631316 1432639353 1457205385 158525068 1613242693 976766208) = (word 1632169780 1823254522 1442794700 454483215 1625317801 1830741598 858658680 1142307113) := by
  exact scalar_horner_cells 224033483 957752921 125264841 891846573 610486465 2109076135 49218582 372688874 8561597 1004505928 1022597149 1565631316 1432639353 1457205385 158525068 1613242693 976766208 1632169780 1823254522 1442794700 454483215 1625317801 1830741598 858658680 1142307113
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (225042962701740145) 1632169780 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (229096001121604808) 1823254522 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (350753837709200201) 1442794700 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (320959184745942964) 454483215 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (326462799956982090) 1625317801 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (35514923176070426) 1830741598 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (361420379809778593) 858658680 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (218828335663504061) 1142307113 2147483647).mpr (by norm_num))
theorem SecondEncoder12N2_14Odd : (word 1592261697 61738824 1565083106 77946543 938268265 953093326 1649156379 497586824) + (word 224033483 0 0 0 0 0 0 0) * (word 854945702 941065007 1023041188 1402387984 1060180522 960615987 1540585618 1851075825) = (word 1919521711 976717111 686883349 1310333658 1104799919 1795120696 1364898792 1205515247) := by
  exact scalar_horner_cells 224033483 1592261697 61738824 1565083106 77946543 938268265 953093326 1649156379 497586824 854945702 941065007 1023041188 1402387984 1060180522 960615987 1540585618 1851075825 1919521711 976717111 686883349 1310333658 1104799919 1795120696 1364898792 1205515247
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (191536464987201763) 1919521711 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (210830071309368205) 976717111 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (229195482165180910) 686883349 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (314181864650814815) 1310333658 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (237515935890686391) 1104799919 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (215210146346186047) 1795120696 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (345142763509403873) 1364898792 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (414702964869435299) 1205515247 2147483647).mpr (by norm_num))
theorem SecondEncoder12N2_14Join : (word 1632169780 1823254522 1442794700 454483215 1625317801 1830741598 858658680 1142307113) + (word 1645050813 0 0 0 0 0 0 0) * (word 1919521711 976717111 686883349 1310333658 1104799919 1795120696 1364898792 1205515247) = (word 1756884685 319754879 542884596 1546233015 853673421 683353913 145712474 1026484492) := by
  exact scalar_horner_cells 1645050813 1632169780 1823254522 1442794700 454483215 1625317801 1830741598 858658680 1142307113 1919521711 976717111 686883349 1310333658 1104799919 1795120696 1364898792 1205515247 1756884685 319754879 542884596 1546233015 853673421 683353913 145712474 1026484492
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3157710752883870823) 1756884685 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1606749279344815765) 319754879 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1129958013151407437) 542884596 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2155565449848647169) 1546233015 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1817452006578601948) 853673421 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2953064762218667446) 683353913 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2245327868300976576) 145712474 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1983133838303552924) 1026484492 2147483647).mpr (by norm_num))
theorem SecondEncoder12N2_14 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨14+16*j.val,by omega⟩) (word 224033483 0 0 0 0 0 0 0) = (word 1756884685 319754879 542884596 1546233015 853673421 683353913 145712474 1026484492) := by
  rw [natural_eval_four (n := 1),SecondEncoder12Double4,SecondEncoder12Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1645050813 0 0 0 0 0 0 0)*b) SecondEncoder12N2_14Even SecondEncoder12N2_14Odd) SecondEncoder12N2_14Join
theorem SecondEncoder12N1_2Even : (word 1982461072 1913545819 1196485639 83539792 814250409 584122902 1235002875 2067525534) + (word 593766554 0 0 0 0 0 0 0) * (word 2059782303 310902484 346768510 1034339982 1749134382 918564058 468073295 189655337) = (word 1972085384 1671331761 2046480617 886583520 1404880586 2075750654 183727217 648855678) := by
  exact scalar_horner_cells 593766554 1982461072 1913545819 1196485639 83539792 814250409 584122902 1235002875 2067525534 2059782303 310902484 346768510 1034339982 1749134382 918564058 468073295 189655337 1972085384 1671331761 2046480617 886583520 1404880586 2075750654 183727217 648855678
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1223029842024954934) 1972085384 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (184603498468265955) 1671331761 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (205899544414900179) 2046480617 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (614156486860101820) 886583520 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1038577495297310037) 1404880586 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (545412615931039034) 2075750654 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (277926268626578305) 183727217 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (112610997965724232) 648855678 2147483647).mpr (by norm_num))
theorem SecondEncoder12N1_2Odd : (word 42283484 1849739329 1516497374 1788500682 969916462 1184515312 2123799970 138778550) + (word 593766554 0 0 0 0 0 0 0) * (word 1756884685 319754879 542884596 1546233015 853673421 683353913 145712474 1026484492) = (word 713235812 1544997256 877640169 1398507951 2144658382 769118486 125724486 1753373877) := by
  exact scalar_horner_cells 593766554 42283484 1849739329 1516497374 1788500682 969916462 1184515312 2123799970 138778550 1756884685 319754879 542884596 1546233015 853673421 683353913 145712474 1026484492 713235812 1544997256 877640169 1398507951 2144658382 769118486 125724486 1753373877
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1043179365230108974) 713235812 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (189859754478256295) 1544997256 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (322346717303099558) 877640169 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (918101450786080992) 1398507951 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (506882726398477696) 2144658382 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (405752699268941114) 769118486 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (86519195685594566) 125724486 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (609492159688059118) 1753373877 2147483647).mpr (by norm_num))
theorem SecondEncoder12N1_2Join : (word 1972085384 1671331761 2046480617 886583520 1404880586 2075750654 183727217 648855678) + (word 1225990766 0 0 0 0 0 0 0) * (word 713235812 1544997256 877640169 1398507951 2144658382 769118486 125724486 1753373877) = (word 1853533481 1842867000 1712713462 2097824410 1992067894 1023943695 829707826 421107866) := by
  exact scalar_horner_cells 1225990766 1972085384 1671331761 2046480617 886583520 1404880586 2075750654 183727217 648855678 713235812 1544997256 877640169 1398507951 2144658382 769118486 125724486 1753373877 1853533481 1842867000 1712713462 2097824410 1992067894 1023943695 829707826 421107866
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (874420521464597376) 1853533481 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1894152371022669857) 1842867000 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1075978745111160071) 1712713462 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1714557834990163986) 2097824410 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2629331373961381198) 1992067894 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (942932163871650930) 1023943695 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (154137059079823493) 829707826 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2149620183196475460) 421107866 2147483647).mpr (by norm_num))
theorem SecondEncoder12N1_2 : naturalEval (fun j : Fin 16 => FinalMessageValues ⟨2+4*j.val,by omega⟩) (word 593766554 0 0 0 0 0 0 0) = (word 1853533481 1842867000 1712713462 2097824410 1992067894 1023943695 829707826 421107866) := by
  rw [natural_eval_four (n := 4),SecondEncoder12Double2,SecondEncoder12Twice2]
  have hl0 : laneCoefficients 4 0 (fun j : Fin 16 => FinalMessageValues ⟨2+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨2+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 2+4*(4*j.val+0) = 2+16*j.val
    omega
  rw [hl0]
  rw [SecondEncoder12N2_2]
  have hl1 : laneCoefficients 4 1 (fun j : Fin 16 => FinalMessageValues ⟨2+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨6+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 2+4*(4*j.val+1) = 6+16*j.val
    omega
  rw [hl1]
  rw [SecondEncoder12N2_6]
  have hl2 : laneCoefficients 4 2 (fun j : Fin 16 => FinalMessageValues ⟨2+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨10+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 2+4*(4*j.val+2) = 10+16*j.val
    omega
  rw [hl2]
  rw [SecondEncoder12N2_10]
  have hl3 : laneCoefficients 4 3 (fun j : Fin 16 => FinalMessageValues ⟨2+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨14+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 2+4*(4*j.val+3) = 14+16*j.val
    omega
  rw [hl3]
  rw [SecondEncoder12N2_14]
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1225990766 0 0 0 0 0 0 0)*b) SecondEncoder12N1_2Even SecondEncoder12N1_2Odd) SecondEncoder12N1_2Join
theorem SecondEncoder12N2_3Even : (word 1362666293 911857269 1552563394 149296628 952313246 2120128743 646266367 770823197) + (word 224033483 0 0 0 0 0 0 0) * (word 756028143 1888813554 1972575303 2070576874 666077865 1433541773 1072857355 967758545) = (word 95881519 71461972 1273334825 871910316 482668554 1559391185 1624941742 2089361795) := by
  exact scalar_horner_cells 224033483 1362666293 911857269 1552563394 149296628 952313246 2120128743 646266367 770823197 756028143 1888813554 1972575303 2070576874 666077865 1433541773 1072857355 967758545 95881519 71461972 1273334825 871910316 482668554 1559391185 1624941742 2089361795
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (169375619484978362) 95881519 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (423157480152085851) 71461972 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (441922917163433743) 1273334825 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (463878549050768770) 871910316 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (149223744997467041) 482668554 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (321161358551314102) 1559391185 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (240355970649083832) 1624941742 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (216810318310185432) 2089361795 2147483647).mpr (by norm_num))
theorem SecondEncoder12N2_3Odd : (word 773225407 536336896 1832688748 694768904 178865529 179821784 1259195074 2106577592) + (word 224033483 0 0 0 0 0 0 0) * (word 1233431217 770320347 296381319 130711738 1626102696 179322177 1006726690 1818054735) = (word 981967167 1181486949 1357644331 210378613 1425049643 1486937543 115532666 770194199) := by
  exact scalar_horner_cells 224033483 773225407 536336896 1832688748 694768904 178865529 179821784 1259195074 2106577592 1233431217 770320347 296381319 130711738 1626102696 179322177 1006726690 1818054735 981967167 1181486949 1357644331 210378613 1425049643 1486937543 115532666 770194199
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (276329892358664218) 981967167 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (172577550900515497) 1181486949 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (66399341024392825) 1357644331 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (29283806627892358) 210378613 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (364301450879435697) 1425049643 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (40174172072274275) 1486937543 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (225540488048956344) 115532666 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (407305136673269597) 770194199 2147483647).mpr (by norm_num))
theorem SecondEncoder12N2_3Join : (word 95881519 71461972 1273334825 871910316 482668554 1559391185 1624941742 2089361795) + (word 1645050813 0 0 0 0 0 0 0) * (word 981967167 1181486949 1357644331 210378613 1425049643 1486937543 115532666 770194199) = (word 1633377153 360871868 1062864580 1067109961 84294549 1262765197 1075880861 1723232691) := by
  exact scalar_horner_cells 1645050813 95881519 71461972 1273334825 871910316 482668554 1559391185 1624941742 2089361795 981967167 1181486949 1357644331 210378613 1425049643 1486937543 115532666 770194199 1633377153 360871868 1062864580 1067109961 84294549 1262765197 1075880861 1723232691
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1615385886508538290) 1633377153 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1943606066072801509) 360871868 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2233393911749725928) 1062864580 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (346083509225372685) 1067109961 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2344279074265178313) 84294549 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2446087815551763644) 1262765197 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (190057107756299200) 1075880861 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1267008595322195582) 1723232691 2147483647).mpr (by norm_num))
theorem SecondEncoder12N2_3 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨3+16*j.val,by omega⟩) (word 224033483 0 0 0 0 0 0 0) = (word 1633377153 360871868 1062864580 1067109961 84294549 1262765197 1075880861 1723232691) := by
  rw [natural_eval_four (n := 1),SecondEncoder12Double4,SecondEncoder12Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1645050813 0 0 0 0 0 0 0)*b) SecondEncoder12N2_3Even SecondEncoder12N2_3Odd) SecondEncoder12N2_3Join
theorem SecondEncoder12N2_7Even : (word 569767527 1427717573 1504072235 766459532 1136083084 527494939 376967863 1273957856) + (word 224033483 0 0 0 0 0 0 0) * (word 1353093512 731853579 67160740 1619860889 236269217 1263539210 832904608 769335086) = (word 295705220 1343551094 2028737329 881669561 432934747 383579552 871542098 1719754388) := by
  exact scalar_horner_cells 224033483 569767527 1427717573 1504072235 766459532 1136083084 527494939 376967863 1273957856 1353093512 731853579 67160740 1619860889 236269217 1263539210 832904608 769335086 295705220 1343551094 2028737329 881669561 432934747 383579552 871542098 1719754388
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (303138252887829823) 295705220 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (163959707777103230) 1343551094 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (15046256007129655) 2028737329 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (362903077704605919) 881669561 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (52932216746275895) 432934747 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (283075090650863369) 383579552 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (186598520713957527) 871542098 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (172356820184642394) 1719754388 2147483647).mpr (by norm_num))
theorem SecondEncoder12N2_7Odd : (word 588560971 1983147768 828165522 132028568 1093531756 2016444521 874627610 1900437752) + (word 224033483 0 0 0 0 0 0 0) * (word 903084279 1434180133 2016368744 570529293 939267574 739215321 923820497 911424067) = (word 1849978911 1615662478 2015574938 767621601 81644462 455171193 854950684 390225063) := by
  exact scalar_horner_cells 224033483 588560971 1983147768 828165522 132028568 1093531756 2016444521 874627610 1900437752 903084279 1434180133 2016368744 570529293 939267574 739215321 923820497 911424067 1849978911 1615662478 2015574938 767621601 81644462 455171193 854950684 390225063
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (202321117055474728) 1849978911 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (321304372428541007) 1615662478 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (451734113558820874) 2015574938 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (127817664796346087) 767621601 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (210427387165711998) 81644462 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (165608985067037564) 455171193 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (206966724484328661) 854950684 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (204189510120473113) 390225063 2147483647).mpr (by norm_num))
theorem SecondEncoder12N2_7Join : (word 295705220 1343551094 2028737329 881669561 432934747 383579552 871542098 1719754388) + (word 1645050813 0 0 0 0 0 0 0) * (word 1849978911 1615662478 2015574938 767621601 81644462 455171193 854950684 390225063) = (word 1074842059 1148605849 1869329213 697195771 972708861 1054458975 1353204626 693126409) := by
  exact scalar_horner_cells 1645050813 295705220 1343551094 2028737329 881669561 432934747 383579552 871542098 1719754388 1849978911 1615662478 2015574938 767621601 81644462 455171193 854950684 390225063 1074842059 1148605849 1869329213 697195771 972708861 1054458975 1353204626 693126409
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3043309311869109863) 1074842059 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2657846874311045708) 1148605849 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3315723192448061923) 1869329213 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1262776539683081174) 697195771 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (134309289022982353) 972708861 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (748779741482409461) 1054458975 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1406437318660648190) 1353204626 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (641940058860880607) 693126409 2147483647).mpr (by norm_num))
theorem SecondEncoder12N2_7 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨7+16*j.val,by omega⟩) (word 224033483 0 0 0 0 0 0 0) = (word 1074842059 1148605849 1869329213 697195771 972708861 1054458975 1353204626 693126409) := by
  rw [natural_eval_four (n := 1),SecondEncoder12Double4,SecondEncoder12Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1645050813 0 0 0 0 0 0 0)*b) SecondEncoder12N2_7Even SecondEncoder12N2_7Odd) SecondEncoder12N2_7Join
theorem SecondEncoder12N2_11Even : (word 1706684148 921988922 1154085551 662839737 1908473997 360723301 765506805 1449232563) + (word 224033483 0 0 0 0 0 0 0) * (word 1339962493 1073833835 520806336 1910940601 598849932 1244099351 2020040453 2037057138) = (word 1966614083 1957024247 2110254101 1666715516 1292706462 1483987250 540216259 974171004) := by
  exact scalar_horner_cells 224033483 1706684148 921988922 1154085551 662839737 1908473997 360723301 765506805 1449232563 1339962493 1073833835 520806336 1910940601 598849932 1244099351 2020040453 2037057138 1966614083 1957024247 2110254101 1666715516 1292706462 1483987250 540216259 974171004
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (300196466102837267) 1966614083 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (240574735140286227) 1957024247 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (116678058576633839) 2110254101 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (428114679310983020) 1666715516 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (134162437968747153) 1292706462 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (278719911163292834) 1483987250 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (452556699251994604) 540216259 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (456369007145384217) 974171004 2147483647).mpr (by norm_num))
theorem SecondEncoder12N2_11Odd : (word 181495091 1917637105 1800899294 432504816 181186600 268396836 1557560603 1348734091) + (word 224033483 0 0 0 0 0 0 0) * (word 1392561343 462937713 362938346 1686835687 79801046 1812202781 437866733 131412183) = (word 1960150947 660012389 591969299 726268459 159656944 1914047514 512073753 924806504) := by
  exact scalar_horner_cells 224033483 181495091 1917637105 1800899294 432504816 181186600 268396836 1557560603 1348734091 1392561343 462937713 362938346 1686835687 79801046 1812202781 437866733 131412183 1960150947 660012389 591969299 726268459 159656944 1914047514 512073753 924806504
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (311980368144942760) 1960150947 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (103713550173081484) 660012389 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (81310343569538412) 591969299 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (377907674639812637) 726268459 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (17878106463609818) 159656944 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (405994101198113059) 1914047514 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (98096810841381642) 512073753 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (29440730414857480) 924806504 2147483647).mpr (by norm_num))
theorem SecondEncoder12N2_11Join : (word 1966614083 1957024247 2110254101 1666715516 1292706462 1483987250 540216259 974171004) + (word 1645050813 0 0 0 0 0 0 0) * (word 1960150947 660012389 591969299 726268459 159656944 1914047514 512073753 924806504) = (word 1909417237 1910647655 1792429722 796957985 2000164113 323103792 661440223 240600963) := by
  exact scalar_horner_cells 1645050813 1966614083 1957024247 2110254101 1666715516 1292706462 1483987250 540216259 974171004 1960150947 660012389 591969299 726268459 159656944 1914047514 512073753 924806504 1909417237 1910647655 1792429722 796957985 2000164113 323103792 661440223 240600963
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3224547910931683994) 1909417237 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1085753919071546504) 1910647655 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (973819578701244188) 1792429722 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1194748520600922683) 796957985 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (262643786821001934) 2000164113 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3148705420510316132) 323103792 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (842387344228827448) 661440223 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1521353692247058756) 240600963 2147483647).mpr (by norm_num))
theorem SecondEncoder12N2_11 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨11+16*j.val,by omega⟩) (word 224033483 0 0 0 0 0 0 0) = (word 1909417237 1910647655 1792429722 796957985 2000164113 323103792 661440223 240600963) := by
  rw [natural_eval_four (n := 1),SecondEncoder12Double4,SecondEncoder12Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1645050813 0 0 0 0 0 0 0)*b) SecondEncoder12N2_11Even SecondEncoder12N2_11Odd) SecondEncoder12N2_11Join
theorem SecondEncoder12N2_15Even : (word 1739234899 1697759587 959978287 1273913376 1086921205 2138272825 1925879882 1533915518) + (word 224033483 0 0 0 0 0 0 0) * (word 1773492390 1851153202 1624910221 909678176 2081799927 1049870639 1464528567 94345376) = (word 1243228641 809019870 1286659717 98529620 1037117835 1555777545 560622100 680404859) := by
  exact scalar_horner_cells 224033483 1739234899 1697759587 959978287 1273913376 1086921205 2138272825 1925879882 1533915518 1773492390 1851153202 1624910221 909678176 2081799927 1049870639 1464528567 94345376 1243228641 809019870 1286659717 98529620 1037117835 1555777545 560622100 680404859
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (397321678944929269) 1243228641 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (414720301108422153) 809019870 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (364034297332908030) 1286659717 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (203798371452280384) 98529620 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (466392889641876946) 1037117835 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (235206178092878462) 1555777545 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (328103437743888743) 560622100 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (21136524724140126) 680404859 2147483647).mpr (by norm_num))
theorem SecondEncoder12N2_15Odd : (word 1640131817 189315871 550290793 1859592344 626169717 439822314 1890981756 859698715) + (word 224033483 0 0 0 0 0 0 0) * (word 32228253 2052381846 1573135816 1915509097 317914350 219372887 1175271043 1147703641) = (word 22325732 892483966 1869627061 1785808550 2083563238 1879103370 562535269 1826266007) := by
  exact scalar_horner_cells 224033483 1640131817 189315871 550290793 1859592344 626169717 439822314 1890981756 859698715 32228253 2052381846 1573135816 1915509097 317914350 219372887 1175271043 1147703641 22325732 892483966 1869627061 1785808550 2083563238 1879103370 562535269 1826266007
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (7220209410727016) 22325732 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (459802253594665489) 892483966 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (352435096640817921) 1869627061 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (429138176578687195) 1785808550 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (71223459752350767) 2083563238 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (49146872390197735) 1879103370 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (263300067123314525) 562535269 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (257124045004710318) 1826266007 2147483647).mpr (by norm_num))
theorem SecondEncoder12N2_15Join : (word 1243228641 809019870 1286659717 98529620 1037117835 1555777545 560622100 680404859) + (word 1645050813 0 0 0 0 0 0 0) * (word 22325732 892483966 1869627061 1785808550 2083563238 1879103370 562535269 1826266007) = (word 1557469482 1746056303 1329516106 2087341152 851261473 280504398 838993358 381839749) := by
  exact scalar_horner_cells 1645050813 1243228641 809019870 1286659717 98529620 1037117835 1555777545 560622100 680404859 22325732 892483966 1869627061 1785808550 2083563238 1879103370 562535269 1826266007 1557469482 1746056303 1329516106 2087341152 851261473 280504398 838993358 381839749
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (36726964820648757) 1557469482 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1468181474666784228) 1746056303 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3075631517991510310) 1329516106 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2937745807138380770) 2087341152 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3427567399645930329) 851261473 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3091220528085317355) 280504398 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (925399102170245797) 838993358 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3004300380250018550) 381839749 2147483647).mpr (by norm_num))
theorem SecondEncoder12N2_15 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨15+16*j.val,by omega⟩) (word 224033483 0 0 0 0 0 0 0) = (word 1557469482 1746056303 1329516106 2087341152 851261473 280504398 838993358 381839749) := by
  rw [natural_eval_four (n := 1),SecondEncoder12Double4,SecondEncoder12Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1645050813 0 0 0 0 0 0 0)*b) SecondEncoder12N2_15Even SecondEncoder12N2_15Odd) SecondEncoder12N2_15Join
theorem SecondEncoder12N1_3Even : (word 1633377153 360871868 1062864580 1067109961 84294549 1262765197 1075880861 1723232691) + (word 593766554 0 0 0 0 0 0 0) * (word 1074842059 1148605849 1869329213 697195771 972708861 1054458975 1353204626 693126409) = (word 822030397 801360728 331875317 743401243 433908970 1685059446 20789494 163162063) := by
  exact scalar_horner_cells 593766554 1633377153 360871868 1062864580 1067109961 84294549 1262765197 1075880861 1723232691 1074842059 1148605849 1869329213 697195771 972708861 1054458975 1353204626 693126409 822030397 801360728 331875317 743401243 433908970 1685059446 20789494 163162063
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (638205267100071839) 822030397 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (682003737225846214) 801360728 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1109945166157406582) 331875317 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (413971531477153095) 743401243 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (577561988525529543) 433908970 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (626102473182887347) 1685059446 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (803487648712759665) 20789494 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (411555281081557277) 163162063 2147483647).mpr (by norm_num))
theorem SecondEncoder12N1_3Odd : (word 1909417237 1910647655 1792429722 796957985 2000164113 323103792 661440223 240600963) + (word 593766554 0 0 0 0 0 0 0) * (word 1557469482 1746056303 1329516106 2087341152 851261473 280504398 838993358 381839749) = (word 1107427625 1047960356 799745467 994572870 196899377 1433275214 165159891 218530170) := by
  exact scalar_horner_cells 593766554 1909417237 1910647655 1792429722 796957985 2000164113 323103792 661440223 240600963 1557469482 1746056303 1329516106 2087341152 851261473 280504398 838993358 381839749 1107427625 1047960356 799745467 994572870 196899377 1433275214 165159891 218530170
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (924773289196722265) 1107427625 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1036749836032937517) 1047960356 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (789422198539548446) 799745467 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1239393363642388193) 994572870 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (505450593376338155) 196899377 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (166554130105408284) 1433275214 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (498166195669988555) 165159891 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (226723672184555909) 218530170 2147483647).mpr (by norm_num))
theorem SecondEncoder12N1_3Join : (word 822030397 801360728 331875317 743401243 433908970 1685059446 20789494 163162063) + (word 1225990766 0 0 0 0 0 0 0) * (word 1107427625 1047960356 799745467 994572870 196899377 1433275214 165159891 218530170) = (word 1052583058 850016179 91016206 1602496140 626440761 2093528765 1244029129 1832199818) := by
  exact scalar_horner_cells 1225990766 822030397 801360728 331875317 743401243 433908970 1685059446 20789494 163162063 1107427625 1047960356 799745467 994572870 196899377 1433275214 165159891 218530170 1052583058 850016179 91016206 1602496140 626440761 2093528765 1244029129 1832199818
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1357696043085341147) 1052583058 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1284789720391433424) 850016179 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (980480558024233039) 91016206 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1219337155477519663) 1602496140 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (241396818467061752) 626440761 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1757182179185733370) 2093528765 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (202484501300356000) 1244029129 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (267915970675572283) 1832199818 2147483647).mpr (by norm_num))
theorem SecondEncoder12N1_3 : naturalEval (fun j : Fin 16 => FinalMessageValues ⟨3+4*j.val,by omega⟩) (word 593766554 0 0 0 0 0 0 0) = (word 1052583058 850016179 91016206 1602496140 626440761 2093528765 1244029129 1832199818) := by
  rw [natural_eval_four (n := 4),SecondEncoder12Double2,SecondEncoder12Twice2]
  have hl0 : laneCoefficients 4 0 (fun j : Fin 16 => FinalMessageValues ⟨3+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨3+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 3+4*(4*j.val+0) = 3+16*j.val
    omega
  rw [hl0]
  rw [SecondEncoder12N2_3]
  have hl1 : laneCoefficients 4 1 (fun j : Fin 16 => FinalMessageValues ⟨3+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨7+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 3+4*(4*j.val+1) = 7+16*j.val
    omega
  rw [hl1]
  rw [SecondEncoder12N2_7]
  have hl2 : laneCoefficients 4 2 (fun j : Fin 16 => FinalMessageValues ⟨3+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨11+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 3+4*(4*j.val+2) = 11+16*j.val
    omega
  rw [hl2]
  rw [SecondEncoder12N2_11]
  have hl3 : laneCoefficients 4 3 (fun j : Fin 16 => FinalMessageValues ⟨3+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨15+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 3+4*(4*j.val+3) = 15+16*j.val
    omega
  rw [hl3]
  rw [SecondEncoder12N2_15]
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1225990766 0 0 0 0 0 0 0)*b) SecondEncoder12N1_3Even SecondEncoder12N1_3Odd) SecondEncoder12N1_3Join
theorem SecondEncoder12N0_0Even : (word 1703083191 2017443933 1630553540 910461567 1168557795 1135496863 2114339898 1554023314) + (word 551477562 0 0 0 0 0 0 0) * (word 49125746 1969655476 1766229029 372329384 1103786914 1416257895 294330020 1888004747) = (word 886141477 321280326 141405115 844189189 881297252 1348697177 1412607283 1525379006) := by
  exact scalar_horner_cells 551477562 1703083191 2017443933 1630553540 910461567 1168557795 1135496863 2114339898 1554023314 49125746 1969655476 1766229029 372329384 1103786914 1416257895 294330020 1888004747 886141477 321280326 141405115 844189189 881297252 1348697177 1412607283 1525379006
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (27091748338594443) 886141477 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1086220801901873445) 321280326 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (974035680477100838) 141405115 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (205331301859743375) 844189189 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (608713717468781463) 881297252 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (781034452233348853) 1348697177 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (162316403967351138) 1412607283 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1041192256474010128) 1525379006 2147483647).mpr (by norm_num))
theorem SecondEncoder12N0_0Odd : (word 1853533481 1842867000 1712713462 2097824410 1992067894 1023943695 829707826 421107866) + (word 551477562 0 0 0 0 0 0 0) * (word 1052583058 850016179 91016206 1602496140 626440761 2093528765 1244029129 1832199818) = (word 1764872146 1033478930 1973230947 1288398138 1293125581 588193087 1519362551 1438322648) := by
  exact scalar_horner_cells 551477562 1853533481 1842867000 1712713462 2097824410 1992067894 1023943695 829707826 421107866 1052583058 850016179 91016206 1602496140 626440761 2093528765 1244029129 1832199818 1764872146 1033478930 1973230947 1288398138 1293125581 588193087 1519362551 1438322648
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (580475940481878077) 1764872146 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (468764851898342598) 1033478930 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (50193397100083234) 1973230947 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (883740666499435090) 1288398138 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (345468025605772576) 1293125581 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1154534140323014625) 588193087 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (686054151947611324) 1519362551 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1010417089148591582) 1438322648 2147483647).mpr (by norm_num))
theorem SecondEncoder12N0_0Join : (word 886141477 321280326 141405115 844189189 881297252 1348697177 1412607283 1525379006) + (word 1583344558 0 0 0 0 0 0 0) * (word 1764872146 1033478930 1973230947 1288398138 1293125581 588193087 1519362551 1438322648) = (word 1995432488 1197322934 1269172932 799097891 1767775710 448565611 1257166944 1207507681) := by
  exact scalar_horner_cells 1583344558 886141477 321280326 141405115 844189189 881297252 1348697177 1412607283 1525379006 1764872146 1033478930 1973230947 1288398138 1293125581 588193087 1519362551 1438322648 1995432488 1197322934 1269172932 799097891 1767775710 448565611 1257166944 1207507681
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2794400708821022945) 1995432488 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1636353239944443266) 1197322934 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3124304481751041541) 1269172932 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2039978181183822193) 799097891 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2047463352368235450) 1767775710 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (931312324703367723) 448565611 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2405674428167454741) 1257166944 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2277360338884328590) 1207507681 2147483647).mpr (by norm_num))
theorem SecondEncoder12N0_0 : naturalEval (fun j : Fin 64 => FinalMessageValues ⟨0+1*j.val,by omega⟩) (word 551477562 0 0 0 0 0 0 0) = (word 1995432488 1197322934 1269172932 799097891 1767775710 448565611 1257166944 1207507681) := by
  rw [natural_eval_four (n := 16),SecondEncoder12Double0,SecondEncoder12Twice0]
  have hl0 : laneCoefficients 16 0 (fun j : Fin 64 => FinalMessageValues ⟨0+1*j.val,by omega⟩) = (fun j : Fin 16 => FinalMessageValues ⟨0+4*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 0+1*(4*j.val+0) = 0+4*j.val
    omega
  rw [hl0]
  rw [SecondEncoder12N1_0]
  have hl1 : laneCoefficients 16 1 (fun j : Fin 64 => FinalMessageValues ⟨0+1*j.val,by omega⟩) = (fun j : Fin 16 => FinalMessageValues ⟨1+4*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 0+1*(4*j.val+1) = 1+4*j.val
    omega
  rw [hl1]
  rw [SecondEncoder12N1_1]
  have hl2 : laneCoefficients 16 2 (fun j : Fin 64 => FinalMessageValues ⟨0+1*j.val,by omega⟩) = (fun j : Fin 16 => FinalMessageValues ⟨2+4*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 0+1*(4*j.val+2) = 2+4*j.val
    omega
  rw [hl2]
  rw [SecondEncoder12N1_2]
  have hl3 : laneCoefficients 16 3 (fun j : Fin 64 => FinalMessageValues ⟨0+1*j.val,by omega⟩) = (fun j : Fin 16 => FinalMessageValues ⟨3+4*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 0+1*(4*j.val+3) = 3+4*j.val
    omega
  rw [hl3]
  rw [SecondEncoder12N1_3]
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1583344558 0 0 0 0 0 0 0)*b) SecondEncoder12N0_0Even SecondEncoder12N0_0Odd) SecondEncoder12N0_0Join
theorem SecondEncoder12Actual : ConcreteProjection.secondEncoder FinalMessageValues
    (parentIndex (pinnedQueries ⟨12,by omega⟩)) = Second12Value := by
  unfold ConcreteProjection.secondEncoder
  change naturalEval FinalMessageValues (algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (AspisV5FriReleasedLineGeometry.storedLine16X ⟨54992,by omega⟩)) = _
  rw [SecondEncoder12X]
  rw [show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (551477562:ZMod AspisCircleGroupOrder.P) = (word 551477562 0 0 0 0 0 0 0) from embedded_scalar_word 551477562,Second12Value]
  simpa only [Nat.one_mul,Nat.zero_add] using SecondEncoder12N0_0
#print axioms SecondEncoder12X
#print axioms SecondEncoder12Actual
end AspisRefine.PinnedArithmetic
