import AspisPinnedSecondEncoder04
import AspisPinnedNaturalEvalCells
import AspisPinnedScalarHornerCells
import R1NaturalEmbedding
import AspisPinnedFinalCoordinates
import AspisPinnedSecondValue05
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AspisR1 AspisCircleTensorBinding AspisCircleGroupOrder
open AspisRefine.Pinned
attribute [local irreducible] naturalEval FinalMessageValues word
theorem CirclePower702095360 : (g^(702095360:Nat)).val = (320696228,114856092) := by
  exact circle_power_even 351047680 1084303324 1698805990 320696228 114856092 CirclePower351047680 (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (-1710228093222431124) 320696228 2147483647).mpr (by norm_num)) (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3684041963576221520) 114856092 2147483647).mpr (by norm_num))
theorem SecondEncoder05X : AspisV5FriReleasedLineGeometry.storedLine16X ⟨19914,by omega⟩ = (320696228:ZMod AspisCircleGroupOrder.P) := by
  unfold AspisV5FriReleasedLineGeometry.storedLine16X AspisV5FriReleasedLineGeometry.storedLine16Point AspisV5FriReleasedLineGeometry.line16Point
  change AspisCircleGroupOrder.X (g^(702095360:Int)) = _
  exact circle_nat_coordinate 702095360 320696228 114856092 CirclePower702095360
theorem SecondEncoder05Double0 : doubledFactor ((word 320696228 0 0 0 0 0 0 0)) 1 = (word 761580018 0 0 0 0 0 0 0) := by
  have h : doubledFactor (320696228 : ZMod AspisCircleGroupOrder.P) 1 = 761580018 := doubled_cell _ _ (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (205692141306855967) 761580018 2147483647).mpr (by norm_num))
  have hm := congrArg (algebraMap (ZMod AspisCircleGroupOrder.P) WideExact) h
  rw [NaturalEmbedding.map_doubledFactor] at hm
  rw [show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (320696228:ZMod AspisCircleGroupOrder.P) = (word 320696228 0 0 0 0 0 0 0) from embedded_scalar_word 320696228,show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (761580018:ZMod AspisCircleGroupOrder.P) = (word 761580018 0 0 0 0 0 0 0) from embedded_scalar_word 761580018] at hm
  exact hm
theorem SecondEncoder05Double1 : doubledFactor ((word 761580018 0 0 0 0 0 0 0)) 1 = (word 284044349 0 0 0 0 0 0 0) := by
  have h : doubledFactor (761580018 : ZMod AspisCircleGroupOrder.P) 1 = 284044349 := doubled_cell _ _ (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1160008247633760647) 284044349 2147483647).mpr (by norm_num))
  have hm := congrArg (algebraMap (ZMod AspisCircleGroupOrder.P) WideExact) h
  rw [NaturalEmbedding.map_doubledFactor] at hm
  rw [show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (761580018:ZMod AspisCircleGroupOrder.P) = (word 761580018 0 0 0 0 0 0 0) from embedded_scalar_word 761580018,show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (284044349:ZMod AspisCircleGroupOrder.P) = (word 284044349 0 0 0 0 0 0 0) from embedded_scalar_word 284044349] at hm
  exact hm
theorem SecondEncoder05Double2 : doubledFactor ((word 284044349 0 0 0 0 0 0 0)) 1 = (word 1453103496 0 0 0 0 0 0 0) := by
  have h : doubledFactor (284044349 : ZMod AspisCircleGroupOrder.P) 1 = 1453103496 := doubled_cell _ _ (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (161362384397667601) 1453103496 2147483647).mpr (by norm_num))
  have hm := congrArg (algebraMap (ZMod AspisCircleGroupOrder.P) WideExact) h
  rw [NaturalEmbedding.map_doubledFactor] at hm
  rw [show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (284044349:ZMod AspisCircleGroupOrder.P) = (word 284044349 0 0 0 0 0 0 0) from embedded_scalar_word 284044349,show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (1453103496:ZMod AspisCircleGroupOrder.P) = (word 1453103496 0 0 0 0 0 0 0) from embedded_scalar_word 1453103496] at hm
  exact hm
theorem SecondEncoder05Double3 : doubledFactor ((word 1453103496 0 0 0 0 0 0 0)) 1 = (word 685640779 0 0 0 0 0 0 0) := by
  have h : doubledFactor (1453103496 : ZMod AspisCircleGroupOrder.P) 1 = 685640779 := doubled_cell _ _ (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (4223019540174844031) 685640779 2147483647).mpr (by norm_num))
  have hm := congrArg (algebraMap (ZMod AspisCircleGroupOrder.P) WideExact) h
  rw [NaturalEmbedding.map_doubledFactor] at hm
  rw [show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (1453103496:ZMod AspisCircleGroupOrder.P) = (word 1453103496 0 0 0 0 0 0 0) from embedded_scalar_word 1453103496,show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (685640779:ZMod AspisCircleGroupOrder.P) = (word 685640779 0 0 0 0 0 0 0) from embedded_scalar_word 685640779] at hm
  exact hm
theorem SecondEncoder05Double4 : doubledFactor ((word 685640779 0 0 0 0 0 0 0)) 1 = (word 527355316 0 0 0 0 0 0 0) := by
  have h : doubledFactor (685640779 : ZMod AspisCircleGroupOrder.P) 1 = 527355316 := doubled_cell _ _ (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (940206555655453681) 527355316 2147483647).mpr (by norm_num))
  have hm := congrArg (algebraMap (ZMod AspisCircleGroupOrder.P) WideExact) h
  rw [NaturalEmbedding.map_doubledFactor] at hm
  rw [show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (685640779:ZMod AspisCircleGroupOrder.P) = (word 685640779 0 0 0 0 0 0 0) from embedded_scalar_word 685640779,show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (527355316:ZMod AspisCircleGroupOrder.P) = (word 527355316 0 0 0 0 0 0 0) from embedded_scalar_word 527355316] at hm
  exact hm
theorem SecondEncoder05Double5 : doubledFactor ((word 527355316 0 0 0 0 0 0 0)) 1 = (word 392406075 0 0 0 0 0 0 0) := by
  have h : doubledFactor (527355316 : ZMod AspisCircleGroupOrder.P) 1 = 392406075 := doubled_cell _ _ (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (556207258626919711) 392406075 2147483647).mpr (by norm_num))
  have hm := congrArg (algebraMap (ZMod AspisCircleGroupOrder.P) WideExact) h
  rw [NaturalEmbedding.map_doubledFactor] at hm
  rw [show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (527355316:ZMod AspisCircleGroupOrder.P) = (word 527355316 0 0 0 0 0 0 0) from embedded_scalar_word 527355316,show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (392406075:ZMod AspisCircleGroupOrder.P) = (word 392406075 0 0 0 0 0 0 0) from embedded_scalar_word 392406075] at hm
  exact hm
theorem SecondEncoder05Twice0 : doubledFactor (word 320696228 0 0 0 0 0 0 0) 2 = (word 284044349 0 0 0 0 0 0 0) := by
  rw [show (2:Nat) = 1+1 from rfl,AspisV5FriNaturalBasisRadix4.doubledFactor_add,SecondEncoder05Double0,SecondEncoder05Double1]
theorem SecondEncoder05Twice2 : doubledFactor (word 284044349 0 0 0 0 0 0 0) 2 = (word 685640779 0 0 0 0 0 0 0) := by
  rw [show (2:Nat) = 1+1 from rfl,AspisV5FriNaturalBasisRadix4.doubledFactor_add,SecondEncoder05Double2,SecondEncoder05Double3]
theorem SecondEncoder05Twice4 : doubledFactor (word 685640779 0 0 0 0 0 0 0) 2 = (word 392406075 0 0 0 0 0 0 0) := by
  rw [show (2:Nat) = 1+1 from rfl,AspisV5FriNaturalBasisRadix4.doubledFactor_add,SecondEncoder05Double4,SecondEncoder05Double5]
theorem SecondEncoder05N2_0Even : (word 1213667367 813612957 1407149891 1066313972 1402109752 1212378485 230946242 1892204200) + (word 685640779 0 0 0 0 0 0 0) * (word 751593879 808070751 1584866399 35810466 1361495387 1063123509 215986458 1841095909) = (word 879539000 1690928568 386309676 31885894 1644263831 381125185 2017610987 1534717806) := by
  exact scalar_horner_cells 685640779 1213667367 813612957 1407149891 1066313972 1402109752 1212378485 230946242 1892204200 751593879 808070751 1584866399 35810466 1361495387 1063123509 215986458 1841095909 879539000 1690928568 386309676 31885894 1644263831 381125185 2017610987 1534717806
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (515323413902859108) 879539000 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (554046260016367986) 1690928568 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1086649033828434712) 386309676 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (24553116870906986) 31885894 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (933496759149696225) 1644263831 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (728920832096351996) 381125185 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (148089123547517024) 2017610987 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1262330435152677311) 1534717806 2147483647).mpr (by norm_num))
theorem SecondEncoder05N2_0Odd : (word 965491571 1577915901 90082722 1860944331 981936563 583530391 400888017 390354927) + (word 685640779 0 0 0 0 0 0 0) * (word 1302875526 934732730 698845500 1146617063 597313715 1779758593 1722077052 1102277409) = (word 545032523 1617187634 53948331 313637804 1924846557 1362143565 1379220143 1668436369) := by
  exact scalar_horner_cells 685640779 965491571 1577915901 90082722 1860944331 981936563 583530391 400888017 390354927 1302875526 934732730 698845500 1146617063 597313715 1779758593 1722077052 1102277409 545032523 1617187634 53948331 313637804 1924846557 1362143565 1379220143 1668436369
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (893304591552166325) 545032523 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (640890878731912571) 1617187634 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (479156973110727222) 53948331 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (786167418150956408) 313637804 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (409542641841920548) 1924846557 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1220275068719994338) 1362143565 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1180726251832191525) 1379220143 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (755766341771216538) 1668436369 2147483647).mpr (by norm_num))
theorem SecondEncoder05N2_0Join : (word 879539000 1690928568 386309676 31885894 1644263831 381125185 2017610987 1534717806) + (word 527355316 0 0 0 0 0 0 0) * (word 545032523 1617187634 53948331 313637804 1924846557 1362143565 1379220143 1668436369) = (word 1629655919 1729809446 1011103627 1990620529 287898170 1250379441 1645199625 115747891) := by
  exact scalar_horner_cells 527355316 879539000 1690928568 386309676 31885894 1644263831 381125185 2017610987 1534717806 545032523 1617187634 53948331 313637804 1924846557 1362143565 1379220143 1668436369 1629655919 1729809446 1011103627 1990620529 287898170 1250379441 1645199625 115747891
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (287425799276481268) 1629655919 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (852832497450290912) 1729809446 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (28449939528487272) 1011103627 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (165398563269851958) 1990620529 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1015078065962510843) 287898170 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (718333650539066725) 1250379441 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (727339076362941175) 1645199625 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (879858790134605410) 115747891 2147483647).mpr (by norm_num))
theorem SecondEncoder05N2_0 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨0+16*j.val,by omega⟩) (word 685640779 0 0 0 0 0 0 0) = (word 1629655919 1729809446 1011103627 1990620529 287898170 1250379441 1645199625 115747891) := by
  rw [natural_eval_four (n := 1),SecondEncoder05Double4,SecondEncoder05Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 527355316 0 0 0 0 0 0 0)*b) SecondEncoder05N2_0Even SecondEncoder05N2_0Odd) SecondEncoder05N2_0Join
theorem SecondEncoder05N2_4Even : (word 826798254 1904578664 1291927052 1994897758 289426841 727445281 869799204 1927009626) + (word 685640779 0 0 0 0 0 0 0) * (word 1427230089 1648723266 2446663 1517011596 2000549500 628428508 932028528 208088860) = (word 857257752 2092885606 596539715 870240451 764382175 1880565976 1354233615 696890734) := by
  exact scalar_horner_cells 685640779 826798254 1904578664 1291927052 1994897758 289426841 727445281 869799204 1927009626 1427230089 1648723266 2446663 1517011596 2000549500 628428508 932028528 208088860 857257752 2092885606 596539715 870240451 764382175 1880565976 1354233615 696890734
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (978567150860997585) 857257752 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1130431906360242878) 2092885606 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1677533217197529) 596539715 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1040125014428371042) 870240451 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1371658317897487341) 764382175 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (430876212498373013) 1880565976 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (639036766857942516) 1354233615 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (142674209998631566) 696890734 2147483647).mpr (by norm_num))
theorem SecondEncoder05N2_4Odd : (word 97059888 1029978200 684868367 976842103 2067396965 1332387641 1084141282 1404862811) + (word 685640779 0 0 0 0 0 0 0) * (word 1258828241 1939959230 1850357758 1336006516 73321534 1793716322 799233515 500617635) = (word 1454907751 780357731 1420498761 885109791 62647353 5715728 645893489 1885369616) := by
  exact scalar_horner_cells 685640779 97059888 1029978200 684868367 976842103 2067396965 1332387641 1084141282 1404862811 1258828241 1939959230 1850357758 1336006516 73321534 1793716322 799233515 500617635 1454907751 780357731 1420498761 885109791 62647353 5715728 645893489 1885369616
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (863103975883499627) 1454907751 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1330115158715418370) 780357731 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1268680735308681849) 1420498761 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (916020549356158067) 885109791 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (50272235756631951) 62647353 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1229845057653482479) 5715728 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (547987090911649467) 645893489 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (343243866647400476) 1885369616 2147483647).mpr (by norm_num))
theorem SecondEncoder05N2_4Join : (word 857257752 2092885606 596539715 870240451 764382175 1880565976 1354233615 696890734) + (word 527355316 0 0 0 0 0 0 0) * (word 1454907751 780357731 1420498761 885109791 62647353 5715728 645893489 1885369616) = (word 131946549 1802028051 447285332 479518318 843319208 494344942 95231809 1133672581) := by
  exact scalar_horner_cells 527355316 857257752 2092885606 596539715 870240451 764382175 1880565976 1354233615 696890734 1454907751 780357731 1420498761 885109791 62647353 5715728 645893489 1885369616 131946549 1802028051 447285332 479518318 843319208 494344942 95231809 1133672581
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (767253337636712068) 131946549 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (411525799917433602) 1802028051 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (749107573581303191) 447285332 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (466767354397739407) 479518318 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (33037415402260723) 843319208 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3014221426176024) 494344942 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (340615366348171139) 95231809 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (994259690319369390) 1133672581 2147483647).mpr (by norm_num))
theorem SecondEncoder05N2_4 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨4+16*j.val,by omega⟩) (word 685640779 0 0 0 0 0 0 0) = (word 131946549 1802028051 447285332 479518318 843319208 494344942 95231809 1133672581) := by
  rw [natural_eval_four (n := 1),SecondEncoder05Double4,SecondEncoder05Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 527355316 0 0 0 0 0 0 0)*b) SecondEncoder05N2_4Even SecondEncoder05N2_4Odd) SecondEncoder05N2_4Join
theorem SecondEncoder05N2_8Even : (word 40985726 2077261552 815186184 1221210842 1266598038 1679999064 600855812 1700107522) + (word 685640779 0 0 0 0 0 0 0) * (word 2032020984 1186504707 368739285 347985122 1258351098 1129109443 119468654 1066674864) = (word 741082749 748020947 14927419 889026258 1585015484 1582947747 451447132 279637759) := by
  exact scalar_horner_cells 685640779 40985726 2077261552 815186184 1221210842 1266598038 1679999064 600855812 1700107522 2032020984 1186504707 368739285 347985122 1258351098 1129109443 119468654 1066674864 741082749 748020947 14927419 889026258 1585015484 1582947747 451447132 279637759
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1393236450455092262) 741082749 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (813516013671908305) 748020947 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (252822691430489199) 14927419 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (238592791349700880) 889026258 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (862776828354823380) 1585015484 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (774163479754775161) 1582947747 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (81912581595497278) 451447132 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (731355786392786578) 279637759 2147483647).mpr (by norm_num))
theorem SecondEncoder05N2_8Odd : (word 304505542 569595373 1126667917 1742760777 2052679802 970299213 2121408984 1852620772) + (word 685640779 0 0 0 0 0 0 0) * (word 750890526 2056811945 1172644005 256225607 1486534926 1124832238 110081123 294948549) = (word 2136733743 1238633319 674676019 2114778323 1992840772 1995768518 250800407 672578449) := by
  exact scalar_horner_cells 685640779 304505542 569595373 1126667917 1742760777 2052679802 970299213 2121408984 1852620772 750890526 2056811945 1172644005 256225607 1486534926 1124832238 110081123 294948549 2136733743 1238633319 674676019 2114778323 1992840772 1995768518 250800407 672578449
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (514841165494865296) 2136733743 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1410234144795900528) 1238633319 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (804012550204547812) 674676019 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (175678726525988630) 2114778323 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1019228966726027156) 1992840772 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (771230852876932615) 1995768518 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (75476109048323801) 250800407 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (202228754753900443) 672578449 2147483647).mpr (by norm_num))
theorem SecondEncoder05N2_8Join : (word 741082749 748020947 14927419 889026258 1585015484 1582947747 451447132 279637759) + (word 527355316 0 0 0 0 0 0 0) * (word 2136733743 1238633319 674676019 2114778323 1992840772 1995768518 250800407 672578449) = (word 1393340506 1412605921 531412628 348443438 986570367 2116202305 384409026 637543254) := by
  exact scalar_horner_cells 527355316 741082749 748020947 14927419 889026258 1585015484 1582947747 451447132 279637759 2136733743 1238633319 674676019 2114778323 1992840772 1995768518 250800407 672578449 1393340506 1412605921 531412628 348443438 986570367 2116202305 384409026 637543254
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1126817898988710537) 1393340506 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (653199866097394751) 1412605921 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (355793985212294423) 531412628 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1115239591684641326) 348443438 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1050935176640759436) 986570367 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1052479139055689435) 2116202305 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (132260928337860744) 384409026 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (354687820786822643) 637543254 2147483647).mpr (by norm_num))
theorem SecondEncoder05N2_8 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨8+16*j.val,by omega⟩) (word 685640779 0 0 0 0 0 0 0) = (word 1393340506 1412605921 531412628 348443438 986570367 2116202305 384409026 637543254) := by
  rw [natural_eval_four (n := 1),SecondEncoder05Double4,SecondEncoder05Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 527355316 0 0 0 0 0 0 0)*b) SecondEncoder05N2_8Even SecondEncoder05N2_8Odd) SecondEncoder05N2_8Join
theorem SecondEncoder05N2_12Even : (word 791729310 1099013888 1545474896 546014370 1055382302 600854957 2017071000 1058194325) + (word 685640779 0 0 0 0 0 0 0) * (word 770888467 789102194 1194338439 133011904 1639320894 179525265 1889270345 1780791738) = (word 408889013 2011108760 1290588644 1835307207 852691341 1804735814 1558832777 1371111681) := by
  exact scalar_horner_cells 685640779 791729310 1099013888 1545474896 546014370 1055382302 600854957 2017071000 1058194325 770888467 789102194 1194338439 133011904 1639320894 179525265 1889270345 1780791738 408889013 2011108760 1290588644 1835307207 852691341 1804735814 1558832777 1371111681
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (528552569827725103) 408889013 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (541040644103783014) 2011108760 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (818887139251078877) 1290588644 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (91198386020847586) 1835307207 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1123985255848518728) 852691341 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (123089843145636392) 1804735814 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1295360793104469755) 1558832777 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1220983435537278227) 1371111681 2147483647).mpr (by norm_num))
theorem SecondEncoder05N2_12Odd : (word 878102572 1824698862 588449883 976673936 1935660151 432607327 1589278674 1719400223) + (word 685640779 0 0 0 0 0 0 0) * (word 1048225283 566912653 422006833 857647012 404532783 1625677519 1380713545 1934286288) = (word 1150961062 1357723538 333430367 882371603 1214634682 1912928417 1153935947 788535628) := by
  exact scalar_horner_cells 685640779 878102572 1824698862 588449883 976673936 1935660151 432607327 1589278674 1719400223 1048225283 566912653 422006833 857647012 404532783 1625677519 1380713545 1934286288 1150961062 1357723538 333430367 882371603 1214634682 1912928417 1153935947 788535628
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (718706000481718029) 1150961062 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (388698434852575549) 1357723538 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (289345094309892790) 333430367 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (588037766391376284) 882371603 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (277364174402818108) 1214634682 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1114630800962554628) 1912928417 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (946673512158930229) 1153935947 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1326225559032738575) 788535628 2147483647).mpr (by norm_num))
theorem SecondEncoder05N2_12Join : (word 408889013 2011108760 1290588644 1835307207 852691341 1804735814 1558832777 1371111681) + (word 527355316 0 0 0 0 0 0 0) * (word 1150961062 1357723538 333430367 882371603 1214634682 1912928417 1153935947 788535628) = (word 1993002270 1992659871 1147413507 1515591524 1045110063 39303988 1858705314 272620592) := by
  exact scalar_horner_cells 527355316 408889013 2011108760 1290588644 1835307207 852691341 1804735814 1558832777 1371111681 1150961062 1357723538 333430367 882371603 1214634682 1912928417 1153935947 788535628 1993002270 1992659871 1147413507 1515591524 1045110063 39303988 1858705314 272620592
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (606965434963594605) 1993002270 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (716002727433736768) 1992659871 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (175836277843869616) 1147413507 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (465323357364798755) 1515591524 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (640544057403360853) 1045110063 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1008792971637150586) 39303988 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (608534257532777029) 1858705314 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (415838456652310129) 272620592 2147483647).mpr (by norm_num))
theorem SecondEncoder05N2_12 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨12+16*j.val,by omega⟩) (word 685640779 0 0 0 0 0 0 0) = (word 1993002270 1992659871 1147413507 1515591524 1045110063 39303988 1858705314 272620592) := by
  rw [natural_eval_four (n := 1),SecondEncoder05Double4,SecondEncoder05Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 527355316 0 0 0 0 0 0 0)*b) SecondEncoder05N2_12Even SecondEncoder05N2_12Odd) SecondEncoder05N2_12Join
theorem SecondEncoder05N1_0Even : (word 1629655919 1729809446 1011103627 1990620529 287898170 1250379441 1645199625 115747891) + (word 284044349 0 0 0 0 0 0 0) * (word 131946549 1802028051 447285332 479518318 843319208 494344942 95231809 1133672581) = (word 509215071 144948508 630743068 174467108 1636152852 900943978 484283211 840551079) := by
  exact scalar_horner_cells 284044349 1629655919 1729809446 1011103627 1990620529 287898170 1250379441 1645199625 115747891 131946549 1802028051 447285332 479518318 843319208 494344942 95231809 1133672581 509215071 144948508 630743068 174467108 1636152852 900943978 484283211 840551079
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (37478673243157520) 509215071 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (511855886355843245) 144948508 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (127048871956292495) 630743068 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (136204470460505511) 174467108 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (239540055723453762) 1636152852 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (140415888482212199) 900943978 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (27050058836696966) 484283211 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (322013290365042660) 840551079 2147483647).mpr (by norm_num))
theorem SecondEncoder05N1_0Odd : (word 1393340506 1412605921 531412628 348443438 986570367 2116202305 384409026 637543254) + (word 284044349 0 0 0 0 0 0 0) * (word 1993002270 1992659871 1147413507 1515591524 1045110063 39303988 1858705314 272620592) = (word 507190344 1412291491 1435473313 1916301370 363279242 1809747451 1246097264 903221927) := by
  exact scalar_horner_cells 284044349 1393340506 1412605921 531412628 348443438 986570367 2116202305 384409026 637543254 1993002270 1992659871 1147413507 1515591524 1045110063 39303988 1858705314 272620592 507190344 1412291491 1435473313 1916301370 363279242 1809747451 1246097264 903221927
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (566101033731012736) 507190344 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (566003777249224900) 1412291491 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (325916323161034571) 1435473313 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (430495208132941314) 1916301370 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (296857608464754354) 363279242 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (11164077800766117) 1809747451 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (527954741282379612) 1246097264 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (77436339216177862) 903221927 2147483647).mpr (by norm_num))
theorem SecondEncoder05N1_0Join : (word 509215071 144948508 630743068 174467108 1636152852 900943978 484283211 840551079) + (word 1453103496 0 0 0 0 0 0 0) * (word 507190344 1412291491 1435473313 1916301370 363279242 1809747451 1246097264 903221927) = (word 33342189 2072945441 1749957835 538319397 585459141 649806023 413176317 1496003681) := by
  exact scalar_horner_cells 1453103496 509215071 144948508 630743068 174467108 1636152852 900943978 484283211 840551079 507190344 1412291491 1435473313 1916301370 363279242 1809747451 1246097264 903221927 33342189 2072945441 1749957835 538319397 585459141 649806023 413176317 1496003681
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (737000062513057695) 33342189 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2052205703088101044) 2072945441 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2085891290165745316) 1749957835 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2784584220311056628) 538319397 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (527882338210582884) 585459141 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2629750348826132674) 649806023 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1810708291158718155) 413176317 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1312474940628107871) 1496003681 2147483647).mpr (by norm_num))
theorem SecondEncoder05N1_0 : naturalEval (fun j : Fin 16 => FinalMessageValues ⟨0+4*j.val,by omega⟩) (word 284044349 0 0 0 0 0 0 0) = (word 33342189 2072945441 1749957835 538319397 585459141 649806023 413176317 1496003681) := by
  rw [natural_eval_four (n := 4),SecondEncoder05Double2,SecondEncoder05Twice2]
  have hl0 : laneCoefficients 4 0 (fun j : Fin 16 => FinalMessageValues ⟨0+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨0+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 0+4*(4*j.val+0) = 0+16*j.val
    omega
  rw [hl0]
  rw [SecondEncoder05N2_0]
  have hl1 : laneCoefficients 4 1 (fun j : Fin 16 => FinalMessageValues ⟨0+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨4+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 0+4*(4*j.val+1) = 4+16*j.val
    omega
  rw [hl1]
  rw [SecondEncoder05N2_4]
  have hl2 : laneCoefficients 4 2 (fun j : Fin 16 => FinalMessageValues ⟨0+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨8+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 0+4*(4*j.val+2) = 8+16*j.val
    omega
  rw [hl2]
  rw [SecondEncoder05N2_8]
  have hl3 : laneCoefficients 4 3 (fun j : Fin 16 => FinalMessageValues ⟨0+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨12+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 0+4*(4*j.val+3) = 12+16*j.val
    omega
  rw [hl3]
  rw [SecondEncoder05N2_12]
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1453103496 0 0 0 0 0 0 0)*b) SecondEncoder05N1_0Even SecondEncoder05N1_0Odd) SecondEncoder05N1_0Join
theorem SecondEncoder05N2_1Even : (word 2002895451 953660078 557004559 920382345 1892417994 1292801089 1711431510 1448758410) + (word 685640779 0 0 0 0 0 0 0) * (word 1240286347 673037698 1145852876 1041509897 748559103 1277064078 817980808 343424958) = (word 2134884124 301675116 1479780595 1083036549 1002614127 81176344 451838468 1977546661) := by
  exact scalar_horner_cells 685640779 2002895451 953660078 557004559 920382345 1892417994 1292801089 1711431510 1448758410 1240286347 673037698 1145852876 1041509897 748559103 1277064078 817980808 343424958 2134884124 301675116 1479780595 1083036549 1002614127 81176344 451838468 1977546661
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (850390899143039764) 2134884124 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (461462092506746820) 301675116 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (785643459077034963) 1479780595 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (714101658035672108) 1083036549 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (513242648400879231) 1002614127 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (875607210565637851) 81176344 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (560841000115600942) 451838468 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (235466157179920692) 1977546661 2147483647).mpr (by norm_num))
theorem SecondEncoder05N2_1Odd : (word 1472111981 135957766 700456534 1921974776 1274128909 1677442717 949319292 707987642) + (word 685640779 0 0 0 0 0 0 0) * (word 586924800 1377695922 325141626 1964622932 1501305823 1360114342 938685863 1726292752) = (word 164635488 320770754 1584458249 2089461726 1955613936 1851852686 873009758 364062890) := by
  exact scalar_horner_cells 685640779 1472111981 135957766 700456534 1921974776 1274128909 1677442717 949319292 707987642 586924800 1377695922 325141626 1964622932 1501305823 1360114342 938685863 1726292752 164635488 320770754 1584458249 2089461726 1955613936 1851852686 873009758 364062890
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (402419578558531181) 164635488 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (944604505321161004) 320770754 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (222930358436423188) 1584458249 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1347025599459718804) 2089461726 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1029356495273085026) 1955613936 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (932549858655395135) 1851852686 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (643601307292926569) 873009758 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1183616707971321450) 364062890 2147483647).mpr (by norm_num))
theorem SecondEncoder05N2_1Join : (word 2134884124 301675116 1479780595 1083036549 1002614127 81176344 451838468 1977546661) + (word 527355316 0 0 0 0 0 0 0) * (word 164635488 320770754 1584458249 2089461726 1955613936 1851852686 873009758 364062890) = (word 1737844177 286110047 1762690500 2087847314 2056572966 1614526857 1211101178 1137171933) := by
  exact scalar_horner_cells 527355316 2134884124 301675116 1479780595 1083036549 1002614127 81176344 451838468 1977546661 164635488 320770754 1584458249 2089461726 1955613936 1851852686 873009758 364062890 1737844177 286110047 1762690500 2087847314 2056572966 1614526857 1211101178 1137171933
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (86821401933938332) 1737844177 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (169160162640903380) 286110047 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (835572482069982279) 1762690500 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1101888749867671965) 2087847314 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1031303406195897903) 2056572966 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (976584358492155120) 1614526857 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (460386337253011996) 1211101178 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (191990502377369901) 1137171933 2147483647).mpr (by norm_num))
theorem SecondEncoder05N2_1 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨1+16*j.val,by omega⟩) (word 685640779 0 0 0 0 0 0 0) = (word 1737844177 286110047 1762690500 2087847314 2056572966 1614526857 1211101178 1137171933) := by
  rw [natural_eval_four (n := 1),SecondEncoder05Double4,SecondEncoder05Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 527355316 0 0 0 0 0 0 0)*b) SecondEncoder05N2_1Even SecondEncoder05N2_1Odd) SecondEncoder05N2_1Join
theorem SecondEncoder05N2_5Even : (word 701766016 1786921711 929497062 45896138 1452004862 952601227 536486153 158584055) + (word 685640779 0 0 0 0 0 0 0) * (word 1365805159 507202732 734531367 1262848629 1131543424 67322234 1552721576 1738479331) = (word 1697171307 1950925577 897956926 1142402348 524493633 1709272007 943412522 1276223102) := by
  exact scalar_horner_cells 685640779 701766016 1786921711 929497062 45896138 1452004862 952601227 536486153 158584055 1365805159 507202732 734531367 1262848629 1131543424 67322234 1552721576 1738479331 1697171307 1950925577 897956926 1142402348 524493633 1709272007 943412522 1276223102
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (936451713880744877) 1697171307 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (347758878066329939) 1950925577 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (503624659599311955) 897956926 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (865860517792538129) 1142402348 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (775832316155692158) 524493633 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (46158869916381513) 1709272007 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1064609231475233857) 943412522 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1191972322940822904) 1276223102 2147483647).mpr (by norm_num))
theorem SecondEncoder05N2_5Odd : (word 1699573066 1829985965 1037842756 1048156995 495356252 1641777978 2106411162 827264285) + (word 685640779 0 0 0 0 0 0 0) * (word 1580943388 847150595 933493053 1665921149 192178774 494935171 1063671361 2136126097) = (word 1315625957 1958972715 2000608706 421062728 400160971 1119829899 1697615918 156033294) := by
  exact scalar_horner_cells 685640779 1699573066 1829985965 1037842756 1048156995 495356252 1641777978 2106411162 827264285 1580943388 847150595 933493053 1665921149 192178774 494935171 1063671361 2136126097 1315625957 1958972715 2000608706 421062728 400160971 1119829899 1697615918 156033294
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1083959257802792318) 1315625957 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (580840995716099470) 1958972715 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (640040905087851043) 2000608706 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1142223475401092066) 421062728 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (131765604807981198) 400160971 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (339347737840716187) 1119829899 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (729296462662441381) 1697615918 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1464615162016573848) 156033294 2147483647).mpr (by norm_num))
theorem SecondEncoder05N2_5Join : (word 1697171307 1950925577 897956926 1142402348 524493633 1709272007 943412522 1276223102) + (word 527355316 0 0 0 0 0 0 0) * (word 1315625957 1958972715 2000608706 421062728 400160971 1119829899 1697615918 156033294) = (word 1695123595 536470569 1240626692 1756785098 1926631652 760906118 314484714 1319419355) := by
  exact scalar_horner_cells 527355316 1697171307 1950925577 897956926 1142402348 524493633 1709272007 943412522 1276223102 1315625957 1958972715 2000608706 421062728 400160971 1119829899 1697615918 156033294 1695123595 536470569 1240626692 1756785098 1926631652 760906118 314484714 1319419355
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (693802343988708719) 1695123595 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1033074677105128517) 536470569 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1055031637242938022) 1240626692 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (222049669122664396) 1756785098 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (211027015837065469) 1926631652 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (590548251962665091) 760906118 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (895246779826932610) 314484714 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (82284988340114006) 1319419355 2147483647).mpr (by norm_num))
theorem SecondEncoder05N2_5 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨5+16*j.val,by omega⟩) (word 685640779 0 0 0 0 0 0 0) = (word 1695123595 536470569 1240626692 1756785098 1926631652 760906118 314484714 1319419355) := by
  rw [natural_eval_four (n := 1),SecondEncoder05Double4,SecondEncoder05Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 527355316 0 0 0 0 0 0 0)*b) SecondEncoder05N2_5Even SecondEncoder05N2_5Odd) SecondEncoder05N2_5Join
theorem SecondEncoder05N2_9Even : (word 1738068416 1038636041 1981653355 1620136026 1954754734 1932749779 1253966448 1154563041) + (word 685640779 0 0 0 0 0 0 0) * (word 919343220 499620580 1936402594 675935549 1080748348 573538804 1303715547 1571772747) = (word 2084431888 1306488393 2109724292 1702757888 224230850 230167706 519682006 877869536) := by
  exact scalar_horner_cells 685640779 1738068416 1038636041 1981653355 1620136026 1954754734 1932749779 1253966448 1154563041 919343220 499620580 1936402594 675935549 1080748348 573538804 1303715547 1571772747 2084431888 1306488393 2109724292 1702757888 224230850 230167706 519682006 877869536
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (630339203267236796) 2084431888 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (342560244714267861) 1306488393 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1327676584989434081) 2109724292 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (463448977990288697) 1702757888 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (741005141180437826) 224230850 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (393241594294038095) 230167706 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (893880544493457561) 519682006 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1077671491818612954) 877869536 2147483647).mpr (by norm_num))
theorem SecondEncoder05N2_9Odd : (word 3437992 831071894 2089413953 1804944823 557041174 557859801 1525194956 653704742) + (word 685640779 0 0 0 0 0 0 0) * (word 1872533969 1705733611 332232435 260704632 1979911412 1286223411 2039816679 1787653285) = (word 959176775 774459359 274446816 1820181435 1509535294 576501837 475261030 546854901) := by
  exact scalar_horner_cells 685640779 3437992 831071894 2089413953 1804944823 557041174 557859801 1525194956 653704742 1872533969 1705733611 332232435 260704632 1979911412 1286223411 2039816679 1787653285 959176775 774459359 274446816 1820181435 1509535294 576501837 475261030 546854901
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1283885649212559843) 959176775 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1169520522643594863) 774459359 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (227792107631880818) 274446816 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (178749728778333151) 1820181435 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1357508003431711122) 1509535294 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (881887222043936970) 576501837 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1398581498331947897) 475261030 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1225687991563013757) 546854901 2147483647).mpr (by norm_num))
theorem SecondEncoder05N2_9Join : (word 2084431888 1306488393 2109724292 1702757888 224230850 230167706 519682006 877869536) + (word 527355316 0 0 0 0 0 0 0) * (word 959176775 774459359 274446816 1820181435 1509535294 576501837 475261030 546854901) = (word 1463587555 906567965 1952139302 1034339410 942670519 50693960 2010883448 472342463) := by
  exact scalar_horner_cells 527355316 2084431888 1306488393 2109724292 1702757888 224230850 230167706 519682006 877869536 959176775 774459359 274446816 1820181435 1509535294 576501837 475261030 546854901 1463587555 906567965 1952139302 1034339410 942670519 50693960 2010883448 472342463
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (505826973364417788) 1463587555 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (408415261301090837) 906567965 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (144730989486598148) 1952139302 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (959882357534516348) 1034339410 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (796061462204753754) 942670519 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (304021308655883198) 50693960 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (250631431177817486) 2010883448 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (288386840000873252) 472342463 2147483647).mpr (by norm_num))
theorem SecondEncoder05N2_9 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨9+16*j.val,by omega⟩) (word 685640779 0 0 0 0 0 0 0) = (word 1463587555 906567965 1952139302 1034339410 942670519 50693960 2010883448 472342463) := by
  rw [natural_eval_four (n := 1),SecondEncoder05Double4,SecondEncoder05Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 527355316 0 0 0 0 0 0 0)*b) SecondEncoder05N2_9Even SecondEncoder05N2_9Odd) SecondEncoder05N2_9Join
theorem SecondEncoder05N2_13Even : (word 2040755468 716815140 1477303637 773613905 1592352310 281416948 631311106 1835926509) + (word 685640779 0 0 0 0 0 0 0) * (word 1958184019 1834450816 1665574902 1894693592 1896311131 662530775 324417899 1624795963) = (word 584642615 20913086 1957095160 1613613537 235267202 1318332580 1670078131 1173476448) := by
  exact scalar_horner_cells 685640779 2040755468 716815140 1477303637 773613905 1592352310 281416948 631311106 1835926509 1958184019 1834450816 1665574902 1894693592 1896311131 662530775 324417899 1624795963 584642615 20913086 1957095160 1613613537 235267202 1318332580 1670078131 1173476448
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1342610818253266269) 584642615 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1257774287236240804) 20913086 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1141986074767432295) 1957095160 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1299079191158802073) 1613613537 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1300188242677563359) 235267202 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (454258116963890673) 1318332580 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (222434141623214427) 1670078131 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1114026371623301686) 1173476448 2147483647).mpr (by norm_num))
theorem SecondEncoder05N2_13Odd : (word 1897859934 1013484353 991383237 885856602 900455215 488174219 1228912004 1510512964) + (word 685640779 0 0 0 0 0 0 0) * (word 379945446 565465623 1186479859 1113874840 2047470627 1185494922 238835888 1128623140) = (word 1919017874 1657437600 995321338 1405836251 1391885353 260187546 910261971 1294163065) := by
  exact scalar_horner_cells 685640779 1897859934 1013484353 991383237 885856602 900455215 488174219 1228912004 1510512964 379945446 565465623 1186479859 1113874840 2047470627 1185494922 238835888 1128623140 1919017874 1657437600 995321338 1405836251 1391885353 260187546 910261971 1294163065
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (260506093470802368) 1919017874 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (387706291264924670) 1657437600 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (813498975783953398) 995321338 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (763718013891956962) 1405836251 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1403829356576353648) 1391885353 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (812823662308798457) 260187546 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (163755625530388756) 910261971 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (773830050417539024) 1294163065 2147483647).mpr (by norm_num))
theorem SecondEncoder05N2_13Join : (word 584642615 20913086 1957095160 1613613537 235267202 1318332580 1670078131 1173476448) + (word 527355316 0 0 0 0 0 0 0) * (word 1919017874 1657437600 995321338 1405836251 1391885353 260187546 910261971 1294163065) = (word 96179694 289087346 435247734 895912073 700418446 1076747468 354702913 1238046004) := by
  exact scalar_horner_cells 527355316 584642615 20913086 1957095160 1613613537 235267202 1318332580 1670078131 1173476448 1919017874 1657437600 995321338 1405836251 1391885353 260187546 910261971 1294163065 96179694 289087346 435247734 895912073 700418446 1076747468 354702913 1238046004
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1012004277937560799) 96179694 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (874058529319194686) 289087346 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (524888000679627968) 435247734 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (741375222003973853) 895912073 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (734018140402353750) 700418446 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (137211286858427116) 1076747468 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (480031491029565967) 354702913 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (682483773272079988) 1238046004 2147483647).mpr (by norm_num))
theorem SecondEncoder05N2_13 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨13+16*j.val,by omega⟩) (word 685640779 0 0 0 0 0 0 0) = (word 96179694 289087346 435247734 895912073 700418446 1076747468 354702913 1238046004) := by
  rw [natural_eval_four (n := 1),SecondEncoder05Double4,SecondEncoder05Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 527355316 0 0 0 0 0 0 0)*b) SecondEncoder05N2_13Even SecondEncoder05N2_13Odd) SecondEncoder05N2_13Join
theorem SecondEncoder05N1_1Even : (word 1737844177 286110047 1762690500 2087847314 2056572966 1614526857 1211101178 1137171933) + (word 284044349 0 0 0 0 0 0 0) * (word 1695123595 536470569 1240626692 1756785098 1926631652 760906118 314484714 1319419355) = (word 1290405031 1428739930 899627995 1371379531 631666255 228807326 1115742388 229354567) := by
  exact scalar_horner_cells 284044349 1737844177 286110047 1762690500 2087847314 2056572966 1614526857 1211101178 1137171933 1695123595 536470569 1240626692 1756785098 1926631652 760906118 314484714 1319419355 1290405031 1428739930 899627995 1371379531 631666255 228807326 1115742388 229354567
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (481490279754158832) 1290405031 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (152381433815374628) 1428739930 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (352393002843854008) 899627995 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (499004881582158516) 1371379531 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (547248835411707514) 631666255 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (216131084551954039) 228807326 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (89327607069682364) 1115742388 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (374773612886146828) 229354567 2147483647).mpr (by norm_num))
theorem SecondEncoder05N1_1Odd : (word 1463587555 906567965 1952139302 1034339410 942670519 50693960 2010883448 472342463) + (word 284044349 0 0 0 0 0 0 0) * (word 96179694 289087346 435247734 895912073 700418446 1076747468 354702913 1238046004) = (word 918180381 1489677080 462196559 486213411 1577177424 1040931570 59850909 424349414) := by
  exact scalar_horner_cells 284044349 1463587555 906567965 1952139302 1034339410 942670519 50693960 2010883448 472342463 96179694 289087346 435247734 895912073 700418446 1076747468 354702913 1238046004 918180381 1489677080 462196559 486213411 1577177424 1040931570 59850909 424349414
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (27319300032836761) 918180381 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (82113627905275719) 1489677080 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (123629661209894468) 462196559 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (254478762570864887) 486213411 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (198949902464332173) 1577177424 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (305844033636152292) 1040931570 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (100751360022372085) 59850909 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (351659971710573859) 424349414 2147483647).mpr (by norm_num))
theorem SecondEncoder05N1_1Join : (word 1290405031 1428739930 899627995 1371379531 631666255 228807326 1115742388 229354567) + (word 1453103496 0 0 0 0 0 0 0) * (word 918180381 1489677080 462196559 486213411 1577177424 1040931570 59850909 424349414) = (word 665656564 801759376 1253685622 1833790050 1494398058 779734667 392101332 1119382602) := by
  exact scalar_horner_cells 1453103496 1290405031 1428739930 899627995 1371379531 631666255 228807326 1115742388 229354567 918180381 1489677080 462196559 486213411 1577177424 1040931570 59850909 424349414 665656564 801759376 1253685622 1833790050 1494398058 779734667 392101332 1119382602
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1334211122880117007) 665656564 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2164654974287811610) 801759376 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (671619436621698259) 1253685622 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (706518408697564387) 1833790050 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2291802029258340559) 1494398058 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1512581303692576046) 779734667 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (86969566222420252) 392101332 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (616623617238305911) 1119382602 2147483647).mpr (by norm_num))
theorem SecondEncoder05N1_1 : naturalEval (fun j : Fin 16 => FinalMessageValues ⟨1+4*j.val,by omega⟩) (word 284044349 0 0 0 0 0 0 0) = (word 665656564 801759376 1253685622 1833790050 1494398058 779734667 392101332 1119382602) := by
  rw [natural_eval_four (n := 4),SecondEncoder05Double2,SecondEncoder05Twice2]
  have hl0 : laneCoefficients 4 0 (fun j : Fin 16 => FinalMessageValues ⟨1+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨1+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 1+4*(4*j.val+0) = 1+16*j.val
    omega
  rw [hl0]
  rw [SecondEncoder05N2_1]
  have hl1 : laneCoefficients 4 1 (fun j : Fin 16 => FinalMessageValues ⟨1+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨5+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 1+4*(4*j.val+1) = 5+16*j.val
    omega
  rw [hl1]
  rw [SecondEncoder05N2_5]
  have hl2 : laneCoefficients 4 2 (fun j : Fin 16 => FinalMessageValues ⟨1+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨9+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 1+4*(4*j.val+2) = 9+16*j.val
    omega
  rw [hl2]
  rw [SecondEncoder05N2_9]
  have hl3 : laneCoefficients 4 3 (fun j : Fin 16 => FinalMessageValues ⟨1+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨13+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 1+4*(4*j.val+3) = 13+16*j.val
    omega
  rw [hl3]
  rw [SecondEncoder05N2_13]
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1453103496 0 0 0 0 0 0 0)*b) SecondEncoder05N1_1Even SecondEncoder05N1_1Odd) SecondEncoder05N1_1Join
theorem SecondEncoder05N2_2Even : (word 1880912690 660280061 1186833777 297197628 922682951 1337023565 545965685 366803473) + (word 685640779 0 0 0 0 0 0 0) * (word 1211672466 2007098220 1990770429 1774169198 175930457 1287461035 641631008 1061682432) = (word 2017157256 139191031 1080691024 1645929711 1607645215 1560924529 83268071 2047106831) := by
  exact scalar_horner_cells 685640779 1880912690 660280061 1186833777 297197628 922682951 1337023565 545965685 366803473 1211672466 2007098220 1990770429 1774169198 175930457 1287461035 641631008 1061682432 2017157256 139191031 1080691024 1645929711 1607645215 1560924529 83268071 2047106831
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (830772055362003704) 2017157256 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1376148387750593441) 139191031 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1364953388936557968) 1080691024 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1216442751291722870) 1645929711 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (120625096509988954) 1607645215 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (882735788306569830) 1560924529 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (439928384701640917) 83268071 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (727932770093898001) 2047106831 2147483647).mpr (by norm_num))
theorem SecondEncoder05N2_2Odd : (word 695333426 1459316988 1376598833 2061015321 1079705427 1111491005 1442601209 1057885874) + (word 685640779 0 0 0 0 0 0 0) * (word 1729631629 1975984695 467054622 1860482885 712707596 907524256 642022818 1288910147) = (word 1471364329 389647994 2098961930 162488043 319345340 1675614373 279218473 1745818537) := by
  exact scalar_horner_cells 685640779 695333426 1459316988 1376598833 2061015321 1079705427 1111491005 1442601209 1057885874 1729631629 1975984695 467054622 1860482885 712707596 907524256 642022818 1288910147 1471364329 389647994 2098961930 162488043 319345340 1675614373 279218473 1745818537
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1185905978185932417) 1471364329 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1354815687031194393) 389647994 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (320231696240229371) 2098961930 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1275622936648582736) 162488043 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (488661392400362711) 319345340 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (622235638956726429) 1675614373 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (440197026511896431) 279218473 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (883729358307970387) 1745818537 2147483647).mpr (by norm_num))
theorem SecondEncoder05N2_2Join : (word 2017157256 139191031 1080691024 1645929711 1607645215 1560924529 83268071 2047106831) + (word 527355316 0 0 0 0 0 0 0) * (word 1471364329 389647994 2098961930 162488043 319345340 1675614373 279218473 1745818537) = (word 581967126 2012990985 308815721 1623633006 675024261 22475213 1697716503 982008278) := by
  exact scalar_horner_cells 527355316 2017157256 139191031 1080691024 1645929711 1607645215 1560924529 83268071 2047106831 1471364329 389647994 2098961930 162488043 319345340 1675614373 279218473 1745818537 581967126 2012990985 308815721 1623633006 675024261 22475213 1697716503 982008278
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (775931802688080220) 581967126 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (205482941143827135) 2012990985 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1106898732947810904) 308815721 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (85688934908416299) 1623633006 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (168408464296472655) 675024261 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (883644148728481397) 22475213 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (147247346145220539) 1697716503 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (920666688305399523) 982008278 2147483647).mpr (by norm_num))
theorem SecondEncoder05N2_2 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨2+16*j.val,by omega⟩) (word 685640779 0 0 0 0 0 0 0) = (word 581967126 2012990985 308815721 1623633006 675024261 22475213 1697716503 982008278) := by
  rw [natural_eval_four (n := 1),SecondEncoder05Double4,SecondEncoder05Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 527355316 0 0 0 0 0 0 0)*b) SecondEncoder05N2_2Even SecondEncoder05N2_2Odd) SecondEncoder05N2_2Join
theorem SecondEncoder05N2_6Even : (word 1734560868 546381972 1639882131 1252371562 893595628 1094481224 76206554 443509071) + (word 685640779 0 0 0 0 0 0 0) * (word 1400394723 422684986 1748176610 103254916 107062810 1179612014 1103261431 804441243) = (word 1360194258 778282497 648497408 288670941 1144891243 1942174497 1290124909 1038199902) := by
  exact scalar_horner_cells 685640779 1734560868 546381972 1639882131 1252371562 893595628 1094481224 76206554 443509071 1400394723 422684986 1748176610 103254916 107062810 1179612014 1103261431 804441243 1360194258 778282497 648497408 288670941 1144891243 1942174497 1290124909 1038199902
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (960167730519770085) 1360194258 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (289810063619026066) 778282497 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1198621174349861321) 648497408 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (70795782294191126) 288670941 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (73406629343924618) 1144891243 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (808790101291200130) 1942174497 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (756441027067701303) 1290124909 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (551557720953757368) 1038199902 2147483647).mpr (by norm_num))
theorem SecondEncoder05N2_6Odd : (word 654256867 1416688936 190582695 1719892130 2022121743 182689139 1423723770 1484067363) + (word 685640779 0 0 0 0 0 0 0) * (word 2026615258 1349724939 646327374 191484995 1347318141 1997866085 2125028805 1540710641) = (word 144683576 1902944845 1185903809 1110879037 954077161 668715085 572958952 382976496) := by
  exact scalar_horner_cells 685640779 654256867 1416688936 190582695 1719892130 2022121743 182689139 1423723770 1484067363 2026615258 1349724939 646327374 191484995 1347318141 1997866085 2125028805 1540710641 144683576 1902944845 1185903809 1110879037 954077161 668715085 572958952 382976496
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1389530064882662849) 144683576 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (925426460028376417) 1902944845 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (443148404388967041) 1185903809 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (131289922858503235) 1110879037 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (923776261778193582) 954077161 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1369818459039769354) 668715085 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1457006406681362865) 572958952 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1056374045592896702) 382976496 2147483647).mpr (by norm_num))
theorem SecondEncoder05N2_6Join : (word 1360194258 778282497 648497408 288670941 1144891243 1942174497 1290124909 1038199902) + (word 527355316 0 0 0 0 0 0 0) * (word 144683576 1902944845 1185903809 1110879037 954077161 668715085 572958952 382976496) = (word 557921909 414051351 1976409179 1849529245 775122515 1737586102 2036938384 1204700352) := by
  exact scalar_horner_cells 527355316 1360194258 778282497 648497408 288670941 1144891243 1942174497 1290124909 1038199902 144683576 1902944845 1185903809 1110879037 954077161 668715085 572958952 382976496 557921909 414051351 1976409179 1849529245 775122515 1737586102 2036938384 1204700352
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (76299654301684274) 557921909 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1003528080843828517) 414051351 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (625392678589296052) 1976409179 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (585827965883581633) 1849529245 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (503137663872429119) 775122515 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (352650456906316357) 1737586102 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (302152950477113741) 2036938384 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (201964692106852638) 1204700352 2147483647).mpr (by norm_num))
theorem SecondEncoder05N2_6 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨6+16*j.val,by omega⟩) (word 685640779 0 0 0 0 0 0 0) = (word 557921909 414051351 1976409179 1849529245 775122515 1737586102 2036938384 1204700352) := by
  rw [natural_eval_four (n := 1),SecondEncoder05Double4,SecondEncoder05Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 527355316 0 0 0 0 0 0 0)*b) SecondEncoder05N2_6Even SecondEncoder05N2_6Odd) SecondEncoder05N2_6Join
theorem SecondEncoder05N2_10Even : (word 81466254 1563301421 217830750 1781109876 1736384049 144298571 839653157 1077327547) + (word 685640779 0 0 0 0 0 0 0) * (word 1077550674 1865434086 1617690904 189370635 1377716938 1338708756 227398819 1443889058) = (word 1055613445 678738475 776358994 782772398 1732537131 852441852 842980515 1356365591) := by
  exact scalar_horner_cells 685640779 81466254 1563301421 217830750 1781109876 1736384049 144298571 839653157 1077327547 1077550674 1865434086 1617690904 189370635 1377716938 1338708756 227398819 1443889058 1055613445 678738475 776358994 782772398 1732537131 852441852 842980515 1356365591
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (738812683614801300) 1055613445 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1279017681461494415) 678738475 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1109154851817604966) 776358994 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (129840231482234541) 782772398 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (944618916348198751) 1732537131 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (917873314462259495) 852441852 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (155913904242493158) 842980515 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (989989219594023729) 1356365591 2147483647).mpr (by norm_num))
theorem SecondEncoder05N2_10Odd : (word 1327547215 1198723222 1626757231 1539824390 917129150 1477045477 1691691957 647484010) + (word 685640779 0 0 0 0 0 0 0) * (word 922278865 1324991809 1249854805 904317839 2113865559 1300060568 100017089 2028993762) = (word 1830950688 1869870349 721331685 1730663166 845530865 1988355397 1491334117 391793535) := by
  exact scalar_horner_cells 685640779 1327547215 1198723222 1626757231 1539824390 917129150 1477045477 1691691957 647484010 922278865 1324991809 1249854805 904317839 2113865559 1300060568 100017089 2028993762 1830950688 1869870349 721331685 1730663166 845530865 1988355397 1491334117 391793535
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (632352000781383050) 1830950688 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (908468417290102433) 1869870349 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (856951423763850326) 721331685 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (620037189135380971) 1730663166 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1449352429491159611) 845530865 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (891374542067747949) 1988355397 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (68575796506964288) 1491334117 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1391160864211304608) 391793535 2147483647).mpr (by norm_num))
theorem SecondEncoder05N2_10Join : (word 1055613445 678738475 776358994 782772398 1732537131 852441852 842980515 1356365591) + (word 527355316 0 0 0 0 0 0 0) * (word 1830950688 1869870349 721331685 1730663166 845530865 1988355397 1491334117 391793535) = (word 838139597 1529675883 1646278258 521591392 236032067 568670678 1510924920 1645763788) := by
  exact scalar_horner_cells 527355316 1055613445 678738475 776358994 782772398 1732537131 852441852 842980515 1356365591 1830950688 1869870349 721331685 1730663166 845530865 1988355397 1491334117 391793535 838139597 1529675883 1646278258 521591392 236032067 568670678 1510924920 1645763788
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (965561579706270853) 838139597 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (986086069454663759) 1529675883 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (380398099460346454) 1646278258 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (912674421578262854) 521591392 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (445895198232365471) 236032067 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1048569789557682304) 568670678 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (786462975375096487) 1510924920 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (206614404813047651) 1645763788 2147483647).mpr (by norm_num))
theorem SecondEncoder05N2_10 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨10+16*j.val,by omega⟩) (word 685640779 0 0 0 0 0 0 0) = (word 838139597 1529675883 1646278258 521591392 236032067 568670678 1510924920 1645763788) := by
  rw [natural_eval_four (n := 1),SecondEncoder05Double4,SecondEncoder05Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 527355316 0 0 0 0 0 0 0)*b) SecondEncoder05N2_10Even SecondEncoder05N2_10Odd) SecondEncoder05N2_10Join
theorem SecondEncoder05N2_14Even : (word 957752921 125264841 891846573 610486465 2109076135 49218582 372688874 8561597) + (word 685640779 0 0 0 0 0 0 0) * (word 1004505928 1022597149 1565631316 1432639353 1457205385 158525068 1613242693 976766208) = (word 1504251245 1385311271 1079946977 991171269 1354547829 2060675925 1678842972 449933180) := by
  exact scalar_horner_cells 685640779 957752921 125264841 891846573 610486465 2109076135 49218582 372688874 8561597 1004505928 1022597149 1565631316 1432639353 1457205385 158525068 1613242693 976766208 1504251245 1385311271 1079946977 991171269 1354547829 2060675925 1678842972 449933180
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (688730227941790833) 1504251245 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (701134305968803912) 1385311271 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1073460676020881737) 1079946977 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (982275962627462452) 991171269 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (999119437443471050) 1354547829 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (108691251163766554) 2060675925 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1106104977117266721) 1678842972 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (669710743762557629) 449933180 2147483647).mpr (by norm_num))
theorem SecondEncoder05N2_14Odd : (word 1592261697 61738824 1565083106 77946543 938268265 953093326 1649156379 497586824) + (word 685640779 0 0 0 0 0 0 0) * (word 854945702 941065007 1023041188 1402387984 1060180522 960615987 1540585618 1851075825) = (word 541365082 962746678 1019393433 2135419452 1824527761 1604655198 785689894 854592897) := by
  exact scalar_horner_cells 685640779 1592261697 61738824 1565083106 77946543 938268265 953093326 1649156379 497586824 854945702 941065007 1023041188 1402387984 1060180522 960615987 1540585618 1851075825 541365082 962746678 1019393433 2135419452 1824527761 1604655198 785689894 854592897
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (586185638714243555) 541365082 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (645232544550859277) 962746678 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (701438758654488558) 1019393433 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (961534389887946079) 2135419452 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (726902999922974903) 1824527761 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (658637494599627199) 1604655198 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1056288324890872801) 785689894 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1269173071138654499) 854592897 2147483647).mpr (by norm_num))
theorem SecondEncoder05N2_14Join : (word 1504251245 1385311271 1079946977 991171269 1354547829 2060675925 1678842972 449933180) + (word 527355316 0 0 0 0 0 0 0) * (word 541365082 962746678 1019393433 2135419452 1824527761 1604655198 785689894 854592897) = (word 846742831 1517593207 39560298 1497393673 118731386 1632410346 739661067 526087837) := by
  exact scalar_horner_cells 527355316 1504251245 1385311271 1079946977 991171269 1354547829 2060675925 1678842972 449933180 541365082 962746678 1019393433 2135419452 1824527761 1604655198 785689894 854592897 846742831 1517593207 39560298 1497393673 118731386 1632410346 739661067 526087837
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (285491755393727157) 846742831 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (507709579989951519) 1517593207 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (537582547067986805) 39560298 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1126124800893178101) 1497393673 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (962174415307475305) 118731386 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (846223451073008493) 1632410346 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (414337744007219476) 739661067 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (450674107698723632) 526087837 2147483647).mpr (by norm_num))
theorem SecondEncoder05N2_14 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨14+16*j.val,by omega⟩) (word 685640779 0 0 0 0 0 0 0) = (word 846742831 1517593207 39560298 1497393673 118731386 1632410346 739661067 526087837) := by
  rw [natural_eval_four (n := 1),SecondEncoder05Double4,SecondEncoder05Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 527355316 0 0 0 0 0 0 0)*b) SecondEncoder05N2_14Even SecondEncoder05N2_14Odd) SecondEncoder05N2_14Join
theorem SecondEncoder05N1_2Even : (word 581967126 2012990985 308815721 1623633006 675024261 22475213 1697716503 982008278) + (word 284044349 0 0 0 0 0 0 0) * (word 557921909 414051351 1976409179 1849529245 775122515 1737586102 2036938384 1204700352) = (word 969030277 782675186 393540521 1432135651 1220149423 203565860 848488913 1048512647) := by
  exact scalar_horner_cells 284044349 581967126 2012990985 308815721 1623633006 675024261 22475213 1697716503 982008278 557921909 414051351 1976409179 1849529245 775122515 1737586102 2036938384 1204700352 969030277 782675186 393540521 1432135651 1220149423 203565860 848488913 1048512647
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (158474566016709367) 969030277 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (117608948460356484) 782675186 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (561387858915495192) 393540521 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (525348331976119511) 1432135651 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (220169170843441996) 1220149423 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (493551513196512811) 203565860 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (578580838934108519) 848488913 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (342188328205919126) 1048512647 2147483647).mpr (by norm_num))
theorem SecondEncoder05N1_2Odd : (word 838139597 1529675883 1646278258 521591392 236032067 568670678 1510924920 1645763788) + (word 284044349 0 0 0 0 0 0 0) * (word 846742831 1517593207 39560298 1497393673 118731386 1632410346 739661067 526087837) = (word 752910520 2071793462 756315000 634767972 785100982 774961926 2014174587 761422832) := by
  exact scalar_horner_cells 284044349 838139597 1529675883 1646278258 521591392 236032067 568670678 1510924920 1645763788 846742831 1517593207 39560298 1497393673 118731386 1632410346 739661067 526087837 752910520 2071793462 756315000 634767972 785100982 774961926 2014174587 761422832
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (240512517039951616) 752910520 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (431063776058813126) 2071793462 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (11236880737934260) 756315000 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (425326211565595269) 634767972 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (33724979478269781) 785100982 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (463676934599105432) 774961926 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (210096547767585303) 2014174587 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (149432278823246901) 761422832 2147483647).mpr (by norm_num))
theorem SecondEncoder05N1_2Join : (word 969030277 782675186 393540521 1432135651 1220149423 203565860 848488913 1048512647) + (word 1453103496 0 0 0 0 0 0 0) * (word 752910520 2071793462 756315000 634767972 785100982 774961926 2014174587 761422832) = (word 477254194 1134895716 250996733 997187311 1411302010 1998030869 1568622558 1299460486) := by
  exact scalar_horner_cells 1453103496 969030277 782675186 393540521 1432135651 1220149423 203565860 848488913 1048512647 752910520 2071793462 756315000 634767972 785100982 774961926 2014174587 761422832 477254194 1134895716 250996733 997187311 1411302010 1998030869 1568622558 1299460486
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1094056909756208197) 477254194 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (3010530323404818338) 1134895716 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1099003970970780521) 250996733 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (922383560694165763) 997187311 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1140832982877382495) 1411302010 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1126099884141059156) 1998030869 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2926804134772545065) 1568622558 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1106426180161933319) 1299460486 2147483647).mpr (by norm_num))
theorem SecondEncoder05N1_2 : naturalEval (fun j : Fin 16 => FinalMessageValues ⟨2+4*j.val,by omega⟩) (word 284044349 0 0 0 0 0 0 0) = (word 477254194 1134895716 250996733 997187311 1411302010 1998030869 1568622558 1299460486) := by
  rw [natural_eval_four (n := 4),SecondEncoder05Double2,SecondEncoder05Twice2]
  have hl0 : laneCoefficients 4 0 (fun j : Fin 16 => FinalMessageValues ⟨2+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨2+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 2+4*(4*j.val+0) = 2+16*j.val
    omega
  rw [hl0]
  rw [SecondEncoder05N2_2]
  have hl1 : laneCoefficients 4 1 (fun j : Fin 16 => FinalMessageValues ⟨2+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨6+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 2+4*(4*j.val+1) = 6+16*j.val
    omega
  rw [hl1]
  rw [SecondEncoder05N2_6]
  have hl2 : laneCoefficients 4 2 (fun j : Fin 16 => FinalMessageValues ⟨2+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨10+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 2+4*(4*j.val+2) = 10+16*j.val
    omega
  rw [hl2]
  rw [SecondEncoder05N2_10]
  have hl3 : laneCoefficients 4 3 (fun j : Fin 16 => FinalMessageValues ⟨2+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨14+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 2+4*(4*j.val+3) = 14+16*j.val
    omega
  rw [hl3]
  rw [SecondEncoder05N2_14]
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1453103496 0 0 0 0 0 0 0)*b) SecondEncoder05N1_2Even SecondEncoder05N1_2Odd) SecondEncoder05N1_2Join
theorem SecondEncoder05N2_3Even : (word 1362666293 911857269 1552563394 149296628 952313246 2120128743 646266367 770823197) + (word 685640779 0 0 0 0 0 0 0) * (word 756028143 1888813554 1972575303 2070576874 666077865 1433541773 1072857355 967758545) = (word 393647450 1374068278 1997719765 1969200313 2014817194 1169257793 1955743559 1370756601) := by
  exact scalar_horner_cells 685640779 1362666293 911857269 1552563394 149296628 952313246 2120128743 646266367 770823197 756028143 1888813554 1972575303 2070576874 666077865 1433541773 1072857355 967758545 393647450 1374068278 1997719765 1969200313 2014817194 1169257793 1955743559 1370756601
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (518363726275109690) 393647450 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1295047597462175835) 1374068278 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1352478068937644431) 1997719765 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1419671941018041474) 1969200313 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (456690147185570081) 2014817194 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (982894700088889910) 1169257793 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (735594753284345912) 1955743559 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (663534723448529752) 1370756601 2147483647).mpr (by norm_num))
theorem SecondEncoder05N2_3Odd : (word 773225407 536336896 1832688748 694768904 178865529 179821784 1259195074 2106577592) + (word 685640779 0 0 0 0 0 0 0) * (word 1233431217 770320347 296381319 130711738 1626102696 179322177 1006726690 1818054735) = (word 887867417 1677893155 1944737752 596545463 1591082899 956332216 1430729057 1002779446) := by
  exact scalar_horner_cells 685640779 773225407 536336896 1832688748 694768904 178865529 179821784 1259195074 2106577592 1233431217 770320347 296381319 130711738 1626102696 179322177 1006726690 1818054735 887867417 1677893155 1944737752 596545463 1591082899 956332216 1430729057 1002779446
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (845690741240023450) 887867417 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (528163043332967209) 1677893155 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (203211120272896249) 1944737752 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (89621298561532806) 596545463 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1114922319398305713) 1591082899 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (122950597310077667) 956332216 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (690252873230886584) 1430729057 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1246532466876616157) 1002779446 2147483647).mpr (by norm_num))
theorem SecondEncoder05N2_3Join : (word 393647450 1374068278 1997719765 1969200313 2014817194 1169257793 1955743559 1370756601) + (word 527355316 0 0 0 0 0 0 0) * (word 887867417 1677893155 1944737752 596545463 1591082899 956332216 1430729057 1002779446) = (word 725104144 83430168 595041704 286229212 967574076 1874928608 2026552491 1547687390) := by
  exact scalar_horner_cells 527355316 393647450 1374068278 1997719765 1969200313 2014817194 1169257793 1955743559 1370756601 887867417 1677893155 1944737752 596545463 1591082899 956332216 1430729057 1002779446 725104144 83430168 595041704 286229212 967574076 1874928608 2026552491 1547687390
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (468221602651786222) 725104144 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (884845876343330258) 83430168 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1025567793740809397) 595041704 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (314591423117931621) 286229212 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (839066026999158278) 967574076 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (504326879138918049) 1874928608 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (754502575920360571) 2026552491 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (528821072994391537) 1547687390 2147483647).mpr (by norm_num))
theorem SecondEncoder05N2_3 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨3+16*j.val,by omega⟩) (word 685640779 0 0 0 0 0 0 0) = (word 725104144 83430168 595041704 286229212 967574076 1874928608 2026552491 1547687390) := by
  rw [natural_eval_four (n := 1),SecondEncoder05Double4,SecondEncoder05Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 527355316 0 0 0 0 0 0 0)*b) SecondEncoder05N2_3Even SecondEncoder05N2_3Odd) SecondEncoder05N2_3Join
theorem SecondEncoder05N2_7Even : (word 569767527 1427717573 1504072235 766459532 1136083084 527494939 376967863 1273957856) + (word 685640779 0 0 0 0 0 0 0) * (word 1353093512 731853579 67160740 1619860889 236269217 1263539210 832904608 769335086) = (word 524611421 479797823 1793102156 1173073316 2117632608 2039411306 534051069 1226792586) := by
  exact scalar_horner_cells 685640779 569767527 1427717573 1504072235 766459532 1136083084 527494939 376967863 1273957856 1353093512 731853579 67160740 1619860889 236269217 1263539210 832904608 769335086 524611421 479797823 1793102156 1173073316 2117632608 2039411306 534051069 1226792586
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (927736090197293375) 524611421 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (501788659447215614) 479797823 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (46048143595888695) 1793102156 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1110642682572052063) 1173073316 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (161995811133683127) 2117632608 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (866334008768939529) 2039411306 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (571073364638777495) 534051069 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (527487508951029850) 1226792586 2147483647).mpr (by norm_num))
theorem SecondEncoder05N2_7Odd : (word 588560971 1983147768 828165522 132028568 1093531756 2016444521 874627610 1900437752) + (word 685640779 0 0 0 0 0 0 0) * (word 903084279 1434180133 2016368744 570529293 939267574 739215321 923820497 911424067) = (word 1731976516 1595413247 804248915 1132439375 105108722 1599783579 660003482 1372968543) := by
  exact scalar_horner_cells 685640779 588560971 1983147768 828165522 132028568 1093531756 2016444521 874627610 1900437752 903084279 1434180133 2016368744 570529293 939267574 739215321 923820497 911424067 1731976516 1595413247 804248915 1132439375 105108722 1599783579 660003482 1372968543
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (619191409144774312) 1731976516 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (983332385599591375) 1595413247 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1382504637215577098) 804248915 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (391178149026867815) 1132439375 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (644000152220331902) 105108722 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (506836170555619580) 1599783579 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (633409006093874773) 660003482 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (624909509197665945) 1372968543 2147483647).mpr (by norm_num))
theorem SecondEncoder05N2_7Join : (word 524611421 479797823 1793102156 1173073316 2117632608 2039411306 534051069 1226792586) + (word 527355316 0 0 0 0 0 0 0) * (word 1731976516 1595413247 804248915 1132439375 105108722 1599783579 660003482 1372968543) = (word 236835869 1655232167 1714634094 2049764578 116777080 775580869 1942558226 1108266377) := by
  exact scalar_horner_cells 527355316 524611421 479797823 1793102156 1173073316 2117632608 2039411306 534051069 1226792586 1731976516 1595413247 804248915 1132439375 105108722 1599783579 660003482 1372968543 236835869 1655232167 1714634094 2049764578 116777080 775580869 1942558226 1108266377
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (913367023424370477) 236835869 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (841349657502068875) 1655232167 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (424124942505584296) 1714634094 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (597197925627040816) 2049764578 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (55429645422298760) 116777080 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (843654376874567270) 775580869 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (348056345345261381) 1942558226 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (724042261078617174) 1108266377 2147483647).mpr (by norm_num))
theorem SecondEncoder05N2_7 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨7+16*j.val,by omega⟩) (word 685640779 0 0 0 0 0 0 0) = (word 236835869 1655232167 1714634094 2049764578 116777080 775580869 1942558226 1108266377) := by
  rw [natural_eval_four (n := 1),SecondEncoder05Double4,SecondEncoder05Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 527355316 0 0 0 0 0 0 0)*b) SecondEncoder05N2_7Even SecondEncoder05N2_7Odd) SecondEncoder05N2_7Join
theorem SecondEncoder05N2_11Even : (word 1706684148 921988922 1154085551 662839737 1908473997 360723301 765506805 1449232563) + (word 685640779 0 0 0 0 0 0 0) * (word 1339962493 1073833835 520806336 1910940601 598849932 1244099351 2020040453 2037057138) = (word 1546594569 57686138 1910489010 1552707338 240280121 638776996 556069879 2057951077) := by
  exact scalar_horner_cells 685640779 1706684148 921988922 1154085551 662839737 1908473997 360723301 765506805 1449232563 1339962493 1073833835 520806336 1910940601 598849932 1244099351 2020040453 2037057138 1546594569 57686138 1910489010 1552707338 240280121 638776996 556069879 2057951077
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (918732929237986195) 1546594569 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (736264268067946387) 57686138 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (357086063077261295) 1910489010 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1310218802955207916) 1552707338 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (410595935789051025) 240280121 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (853005248533757730) 638776996 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1385022110571939692) 556069879 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1396689444415063065) 2057951077 2147483647).mpr (by norm_num))
theorem SecondEncoder05N2_11Odd : (word 181495091 1917637105 1800899294 432504816 181186600 268396836 1557560603 1348734091) + (word 685640779 0 0 0 0 0 0 0) * (word 1392561343 462937713 362938346 1686835687 79801046 1812202781 437866733 131412183) = (word 1707643519 1023777948 1570808689 1372091152 446990998 2131552148 1877442110 253076813) := by
  exact scalar_horner_cells 685640779 181495091 1917637105 1800899294 432504816 181186600 268396836 1557560603 1348734091 1392561343 462937713 362938346 1686835687 79801046 1812202781 437866733 131412183 1707643519 1023777948 1570808689 1372091152 446990998 2131552148 1877442110 253076813
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (954796844201301288) 1707643519 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (317408976087435532) 1023777948 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (248845332081310828) 1570808689 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1156563334912184989) 1372091152 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (54714851525641434) 446990998 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1242520126739203235) 2131552148 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (300219289469865610) 1877442110 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (90101552870944648) 253076813 2147483647).mpr (by norm_num))
theorem SecondEncoder05N2_11Join : (word 1546594569 57686138 1910489010 1552707338 240280121 638776996 556069879 2057951077) + (word 527355316 0 0 0 0 0 0 0) * (word 1707643519 1023777948 1570808689 1372091152 446990998 2131552148 1877442110 253076813) = (word 1997966528 667906299 1782586431 1452703193 1241308025 1566730766 203443433 1225459562) := by
  exact scalar_horner_cells 527355316 1546594569 57686138 1910489010 1552707338 240280121 638776996 556069879 2057951077 1707643519 1023777948 1570808689 1372091152 446990998 2131552148 1877442110 253076813 1997966528 667906299 1782586431 1452703193 1241308025 1566730766 203443433 1225459562
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (900534889124191573) 1997966528 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (539894743339057706) 667906299 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (828374314473629734) 1782586431 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (723579564596471370) 1452703193 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (235723079239725489) 1241308025 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1124085357217795764) 1566730766 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (990079077746826639) 203443433 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (133461404749838985) 1225459562 2147483647).mpr (by norm_num))
theorem SecondEncoder05N2_11 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨11+16*j.val,by omega⟩) (word 685640779 0 0 0 0 0 0 0) = (word 1997966528 667906299 1782586431 1452703193 1241308025 1566730766 203443433 1225459562) := by
  rw [natural_eval_four (n := 1),SecondEncoder05Double4,SecondEncoder05Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 527355316 0 0 0 0 0 0 0)*b) SecondEncoder05N2_11Even SecondEncoder05N2_11Odd) SecondEncoder05N2_11Join
theorem SecondEncoder05N2_15Even : (word 1739234899 1697759587 959978287 1273913376 1086921205 2138272825 1925879882 1533915518) + (word 685640779 0 0 0 0 0 0 0) * (word 1773492390 1851153202 1624910221 909678176 2081799927 1049870639 1464528567 94345376) = (word 1369926486 1297823208 38212648 1310633112 2045488545 881327011 1065350361 1491241319) := by
  exact scalar_horner_cells 685640779 1739234899 1697759587 959978287 1273913376 1086921205 2138272825 1925879882 1533915518 1773492390 1851153202 1624910221 909678176 2081799927 1049870639 1464528567 94345376 1369926486 1297823208 38212648 1310633112 2045488545 881327011 1065350361 1491241319
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1215978705569406709) 1369926486 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1269226125165383945) 1297823208 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1114104710691480446) 38212648 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (623712454505852480) 1310633112 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1427366924757344338) 2045488545 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (719834124911460606) 881327011 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1004140509471513575) 1065350361 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (64687038629603422) 1491241319 2147483647).mpr (by norm_num))
theorem SecondEncoder05N2_15Odd : (word 1640131817 189315871 550290793 1859592344 626169717 439822314 1890981756 859698715) + (word 685640779 0 0 0 0 0 0 0) * (word 32228253 2052381846 1573135816 1915509097 317914350 219372887 1175271043 1147703641) = (word 700652064 1033838318 1818831874 193473071 583968634 1692553321 1763367563 766906504) := by
  exact scalar_horner_cells 685640779 1640131817 189315871 550290793 1859592344 626169717 439822314 1890981756 859698715 32228253 2052381846 1573135816 1915509097 317914350 219372887 1175271043 1147703641 700652064 1033838318 1818831874 193473071 583968634 1692553321 1763367563 766906504
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (22097006132860904) 700652064 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1407196687886213905) 1033838318 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1078606066905331457) 1818831874 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1313351151308258907) 193473071 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (217975043215448367) 583968634 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (150410997573981287) 1692553321 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (805813755349644253) 1763367563 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (786912419336075054) 766906504 2147483647).mpr (by norm_num))
theorem SecondEncoder05N2_15Join : (word 1369926486 1297823208 38212648 1310633112 2045488545 881327011 1065350361 1491241319) + (word 527355316 0 0 0 0 0 0 0) * (word 700652064 1033838318 1818831874 193473071 583968634 1692553321 1763367563 766906504) = (word 247648498 946302084 905113811 1202384488 877547393 988855950 2112645759 1707916020) := by
  exact scalar_horner_cells 527355316 1369926486 1297823208 38212648 1310633112 2045488545 881327011 1065350361 1491241319 700652064 1033838318 1818831874 193473071 583968634 1692553321 1763367563 766906504 247648498 946302084 905113811 1202384488 877547393 988855950 2112645759 1707916020
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (369492591986698710) 247648498 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (545200134179621696) 946302084 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (959170657702354832) 905113811 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (102029053805328548) 1202384488 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (307958965562646889) 877547393 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (892576992324131447) 988855950 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (929921259475365269) 2112645759 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (404432223250616583) 1707916020 2147483647).mpr (by norm_num))
theorem SecondEncoder05N2_15 : naturalEval (fun j : Fin 4 => FinalMessageValues ⟨15+16*j.val,by omega⟩) (word 685640779 0 0 0 0 0 0 0) = (word 247648498 946302084 905113811 1202384488 877547393 988855950 2112645759 1707916020) := by
  rw [natural_eval_four (n := 1),SecondEncoder05Double4,SecondEncoder05Twice4]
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
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 527355316 0 0 0 0 0 0 0)*b) SecondEncoder05N2_15Even SecondEncoder05N2_15Odd) SecondEncoder05N2_15Join
theorem SecondEncoder05N1_3Even : (word 725104144 83430168 595041704 286229212 967574076 1874928608 2026552491 1547687390) + (word 284044349 0 0 0 0 0 0 0) * (word 236835869 1655232167 1714634094 2049764578 116777080 775580869 1942558226 1108266377) = (word 765246420 409441216 1443150628 1354743828 1431490168 1940012294 1401727905 1395990415) := by
  exact scalar_horner_cells 284044349 725104144 83430168 595041704 286229212 967574076 1874928608 2026552491 1547687390 236835869 1655232167 1714634094 2049764578 116777080 775580869 1942558226 1108266377 765246420 409441216 1443150628 1354743828 1431490168 1940012294 1401727905 1395990415
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (67271890955058425) 765246420 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (470159343402804451) 409441216 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (487032125598476510) 1443150628 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (582224045447498934) 1354743828 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (33169870634294996) 1431490168 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (220299364906887889) 1940012294 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (551772688725317365) 1401727905 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (314796803121240963) 1395990415 2147483647).mpr (by norm_num))
theorem SecondEncoder05N1_3Odd : (word 1997966528 667906299 1782586431 1452703193 1241308025 1566730766 203443433 1225459562) + (word 284044349 0 0 0 0 0 0 0) * (word 247648498 946302084 905113811 1202384488 877547393 988855950 2112645759 1707916020) = (word 1515962335 155770316 567575294 2037769478 925439702 1498414519 847076759 1464108743) := by
  exact scalar_horner_cells 284044349 1997966528 667906299 1782586431 1452703193 1241308025 1566730766 203443433 1225459562 247648498 946302084 905113811 1202384488 877547393 988855950 2112645759 1707916020 1515962335 155770316 567575294 2037769478 925439702 1498414519 847076759 1464108743
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (70343158393204330) 1515962335 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (268791760075029615) 155770316 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (257092464998990470) 567575294 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (341530520594361505) 2037769478 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (249262379202640182) 925439702 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (280878946139257316) 1498414519 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (600085089486209324) 847076759 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (485123895273030542) 1464108743 2147483647).mpr (by norm_num))
theorem SecondEncoder05N1_3Join : (word 765246420 409441216 1443150628 1354743828 1431490168 1940012294 1401727905 1395990415) + (word 1453103496 0 0 0 0 0 0 0) * (word 1515962335 155770316 567575294 2037769478 925439702 1498414519 847076759 1464108743) = (word 386867818 1246012694 249580459 857329796 629665214 112617556 2000921364 1517975302) := by
  exact scalar_horner_cells 1453103496 765246420 409441216 1443150628 1354743828 1431490168 1940012294 1401727905 1395990415 1515962335 155770316 567575294 2037769478 925439702 1498414519 847076759 1464108743 386867818 1246012694 249580459 857329796 629665214 112617556 2000921364 1517975302
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2202850169558069580) 386867818 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (226350391162065952) 1246012694 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (824745645397778452) 249580459 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2961089953878638916) 857329796 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1344759667744888360) 629665214 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2177351377956070718) 112617556 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1230890201284977369) 2000921364 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (2127501534373455943) 1517975302 2147483647).mpr (by norm_num))
theorem SecondEncoder05N1_3 : naturalEval (fun j : Fin 16 => FinalMessageValues ⟨3+4*j.val,by omega⟩) (word 284044349 0 0 0 0 0 0 0) = (word 386867818 1246012694 249580459 857329796 629665214 112617556 2000921364 1517975302) := by
  rw [natural_eval_four (n := 4),SecondEncoder05Double2,SecondEncoder05Twice2]
  have hl0 : laneCoefficients 4 0 (fun j : Fin 16 => FinalMessageValues ⟨3+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨3+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 3+4*(4*j.val+0) = 3+16*j.val
    omega
  rw [hl0]
  rw [SecondEncoder05N2_3]
  have hl1 : laneCoefficients 4 1 (fun j : Fin 16 => FinalMessageValues ⟨3+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨7+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 3+4*(4*j.val+1) = 7+16*j.val
    omega
  rw [hl1]
  rw [SecondEncoder05N2_7]
  have hl2 : laneCoefficients 4 2 (fun j : Fin 16 => FinalMessageValues ⟨3+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨11+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 3+4*(4*j.val+2) = 11+16*j.val
    omega
  rw [hl2]
  rw [SecondEncoder05N2_11]
  have hl3 : laneCoefficients 4 3 (fun j : Fin 16 => FinalMessageValues ⟨3+4*j.val,by omega⟩) = (fun j : Fin 4 => FinalMessageValues ⟨15+16*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 3+4*(4*j.val+3) = 15+16*j.val
    omega
  rw [hl3]
  rw [SecondEncoder05N2_15]
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 1453103496 0 0 0 0 0 0 0)*b) SecondEncoder05N1_3Even SecondEncoder05N1_3Odd) SecondEncoder05N1_3Join
theorem SecondEncoder05N0_0Even : (word 33342189 2072945441 1749957835 538319397 585459141 649806023 413176317 1496003681) + (word 320696228 0 0 0 0 0 0 0) * (word 665656564 801759376 1253685622 1833790050 1494398058 779734667 392101332 1119382602) = (word 1711402332 1219748898 507115308 440098711 711602786 2063702941 1108054882 1520263638) := by
  exact scalar_horner_cells 320696228 33342189 2072945441 1749957835 538319397 585459141 649806023 413176317 1496003681 665656564 801759376 1253685622 1833790050 1494398058 779734667 392101332 1119382602 1711402332 1219748898 507115308 440098711 711602786 2063702941 1108054882 1520263638
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (213473549251582781) 1711402332 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (257121209719779169) 1219748898 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (402052251823191651) 507115308 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (588089552517250797) 440098711 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (479247820916584365) 711602786 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (250057967197542099) 2063702941 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (125745418579352013) 1108054882 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (358981779646228937) 1520263638 2147483647).mpr (by norm_num))
theorem SecondEncoder05N0_0Odd : (word 477254194 1134895716 250996733 997187311 1411302010 1998030869 1568622558 1299460486) + (word 320696228 0 0 0 0 0 0 0) * (word 386867818 1246012694 249580459 857329796 629665214 112617556 2000921364 1517975302) = (word 964944064 2076750673 487406991 469255390 1567179012 1773365392 530375740 1488258994) := by
  exact scalar_horner_cells 320696228 477254194 1134895716 250996733 997187311 1411302010 1998030869 1568622558 1299460486 386867818 1246012694 249580459 857329796 629665214 112617556 2000921364 1517975302 964944064 2076750673 487406991 469255390 1567179012 1773365392 530375740 1488258994
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (124067050444444698) 964944064 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (399591572140813948) 2076750673 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (80039512034805385) 487406991 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (274942432726396799) 469255390 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (201931260443914802) 1567179012 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (36116027413809637) 1773365392 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (641687935528037550) 530375740 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (486808954848021342) 1488258994 2147483647).mpr (by norm_num))
theorem SecondEncoder05N0_0Join : (word 1711402332 1219748898 507115308 440098711 711602786 2063702941 1108054882 1520263638) + (word 761580018 0 0 0 0 0 0 0) * (word 964944064 2076750673 487406991 469255390 1567179012 1773365392 530375740 1488258994) = (word 1871235493 1438779094 859633452 1872893375 1453742752 292540782 305429706 1137109041) := by
  exact scalar_horner_cells 761580018 1711402332 1219748898 507115308 440098711 711602786 2063702941 1108054882 1520263638 964944064 2076750673 487406991 469255390 1567179012 1773365392 530375740 1488258994 1871235493 1438779094 859633452 1872893375 1453742752 292540782 305429706 1137109041
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (734882119341515484) 1871235493 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1581611816144601012) 1438779094 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (371199425486221146) 859633452 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (357375528802895731) 1872893375 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1193532220879785002) 1453742752 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1350559649223639997) 292540782 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (403923566724018202) 305429706 2147483647).mpr (by norm_num))
    (by norm_num; exact (ZMod.intCast_eq_intCast_iff' (1133428312959445530) 1137109041 2147483647).mpr (by norm_num))
theorem SecondEncoder05N0_0 : naturalEval (fun j : Fin 64 => FinalMessageValues ⟨0+1*j.val,by omega⟩) (word 320696228 0 0 0 0 0 0 0) = (word 1871235493 1438779094 859633452 1872893375 1453742752 292540782 305429706 1137109041) := by
  rw [natural_eval_four (n := 16),SecondEncoder05Double0,SecondEncoder05Twice0]
  have hl0 : laneCoefficients 16 0 (fun j : Fin 64 => FinalMessageValues ⟨0+1*j.val,by omega⟩) = (fun j : Fin 16 => FinalMessageValues ⟨0+4*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 0+1*(4*j.val+0) = 0+4*j.val
    omega
  rw [hl0]
  rw [SecondEncoder05N1_0]
  have hl1 : laneCoefficients 16 1 (fun j : Fin 64 => FinalMessageValues ⟨0+1*j.val,by omega⟩) = (fun j : Fin 16 => FinalMessageValues ⟨1+4*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 0+1*(4*j.val+1) = 1+4*j.val
    omega
  rw [hl1]
  rw [SecondEncoder05N1_1]
  have hl2 : laneCoefficients 16 2 (fun j : Fin 64 => FinalMessageValues ⟨0+1*j.val,by omega⟩) = (fun j : Fin 16 => FinalMessageValues ⟨2+4*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 0+1*(4*j.val+2) = 2+4*j.val
    omega
  rw [hl2]
  rw [SecondEncoder05N1_2]
  have hl3 : laneCoefficients 16 3 (fun j : Fin 64 => FinalMessageValues ⟨0+1*j.val,by omega⟩) = (fun j : Fin 16 => FinalMessageValues ⟨3+4*j.val,by omega⟩) := by
    funext j
    apply congrArg FinalMessageValues
    apply Fin.ext
    change 0+1*(4*j.val+3) = 3+4*j.val
    omega
  rw [hl3]
  rw [SecondEncoder05N1_3]
  exact Eq.trans (congrArg₂ (fun a b : WideExact => a + (word 761580018 0 0 0 0 0 0 0)*b) SecondEncoder05N0_0Even SecondEncoder05N0_0Odd) SecondEncoder05N0_0Join
theorem SecondEncoder05Actual : ConcreteProjection.secondEncoder FinalMessageValues
    (parentIndex (pinnedQueries ⟨5,by omega⟩)) = Second05Value := by
  unfold ConcreteProjection.secondEncoder
  change naturalEval FinalMessageValues (algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (AspisV5FriReleasedLineGeometry.storedLine16X ⟨19914,by omega⟩)) = _
  rw [SecondEncoder05X]
  rw [show algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (320696228:ZMod AspisCircleGroupOrder.P) = (word 320696228 0 0 0 0 0 0 0) from embedded_scalar_word 320696228,Second05Value]
  simpa only [Nat.one_mul,Nat.zero_add] using SecondEncoder05N0_0
#print axioms SecondEncoder05X
#print axioms SecondEncoder05Actual
end AspisRefine.PinnedArithmetic
